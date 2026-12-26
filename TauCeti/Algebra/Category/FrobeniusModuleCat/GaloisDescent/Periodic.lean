/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.Equivalence
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Exact
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Frobenius modules with a scalar power of Frobenius, and change of the period

Let `F` be the Frobenius of a linearized Frobenius module over `(S, σ)`. For `a : S` and `d : ℕ`
consider the condition `a F ^ d = 1`. For `S = ℚ_(p^d)`, its Frobenius `σ` and `a = p ^ c`, these
are the coefficient data `p ^ c F ^ d = 1` of an isogeny `(c, d)`-local system over a point, which
is pure of slope determined by `c / d`.

The pairs `(c, d)` and `(e c, e d)` give the same slope. This file proves that they give equivalent
categories. Let `L/K` be a cyclic extension of degree `e` with compatible automorphisms `σ` and `τ`,
and let `τ ^ d` generate its Galois group. If `σ c = c`, extension of scalars is an equivalence from
the modules over `(K, σ)` with `c F ^ d = 1` to the modules over `(L, τ)` with
`c ^ e F ^ (d e) = 1`.

The reason is that `U = c F ^ d` is semilinear for the generator `τ ^ d` and commutes with `F`. The
condition `c ^ e F ^ (d e) = 1` says that `U ^ e = 1`, so that `U` is Galois descent data. A map
that commutes with `F` commutes with `U`, so every horizontal map is equivariant.

## Main declarations

* `TauCeti.FrobeniusModuleCat.isPeriodic σ a d`: the modules with `a F ^ d = 1`.
* `TauCeti.FrobeniusModuleCat.isPeriodic_le_isPeriodic_pow`: they satisfy `a ^ e F ^ (d e) = 1`.
* `TauCeti.FrobeniusModuleCat.extendScalarsPeriodic`: extension of scalars between these
  subcategories, and `TauCeti.FrobeniusModuleCat.isEquivalence_extendScalarsPeriodic`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 8.5.7.
-/

public section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

section CommRing

variable {S : Type u} [CommRing S] {σ : S →+* S}

variable (σ) in
/-- The linearized Frobenius modules whose Frobenius `F` satisfies `a F ^ d = 1`. -/
def isPeriodic (a : S) (d : ℕ) : ObjectProperty (FrobeniusModuleCat σ) :=
  fun M ↦ ∀ m : M.carrier, a • M.frobenius^[d] m = m

theorem isPeriodic_iff {a : S} {d : ℕ} {M : FrobeniusModuleCat σ} :
    isPeriodic σ a d M ↔ ∀ m : M.carrier, a • M.frobenius^[d] m = m :=
  Iff.rfl

variable (M : FrobeniusModuleCat σ)

variable {a : S} (ha : σ a = a)
include ha

/-- The operator `a F ^ d` commutes with `F` if `σ a = a`. -/
private theorem commute_smul_iterate_frobenius (d : ℕ) :
    Function.Commute (fun m : M.carrier ↦ a • M.frobenius^[d] m) M.frobenius := fun m ↦ by
  simp only [map_smulₛₗ, ha, (Function.Commute.iterate_self M.frobenius d) m]

/-- The iterates of the operator `a F ^ d` if `σ a = a`. -/
private theorem iterate_smul_iterate_frobenius (d e : ℕ) (m : M.carrier) :
    (fun m : M.carrier ↦ a • M.frobenius^[d] m)^[e] m = a ^ e • M.frobenius^[d * e] m := by
  have ha' : ((σ ^ d : S →+* S) : S →* S) a = a := by
    simpa only [MonoidHom.coe_ofClass, RingHom.coe_pow] using Function.iterate_fixed ha d
  have hF (s : S) (m : M.carrier) :
      M.frobenius^[d] (s • m) = ((σ ^ d : S →+* S) : S →* S) s • M.frobenius^[d] m := by
    simpa only [MonoidHom.coe_ofClass, RingHom.coe_pow] using
      iterate_map_smulₛₗ M.frobenius d s m
  rw [Function.iterate_mul, ← MonoidHom.twistedNorm_eq_pow_of_apply_eq_self _ ha' e]
  exact MonoidHom.iterate_smul_apply_eq_twistedNorm_smul _ hF a e m

/-- If `a F ^ d = 1` and `σ a = a`, then `a ^ e F ^ (d e) = 1`. -/
theorem isPeriodic_le_isPeriodic_pow (d e : ℕ) : isPeriodic σ a d ≤ isPeriodic σ (a ^ e) (d * e) :=
  fun M hM m ↦ by
    rw [← M.iterate_smul_iterate_frobenius ha]
    have hm : Function.IsFixedPt (fun m : M.carrier ↦ a • M.frobenius^[d] m) m := hM m
    exact hm.iterate e

end CommRing

section Field

private theorem representation_pow_apply {k G V : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) (g : G) (n : ℕ) (v : V) :
    ρ (g ^ n) v = (ρ g)^[n] v := by
  rw [map_pow, pow_apply_eq_iterate]

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] [Finite G] [IsGaloisGroup G K L]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  {g₀ : G} (hg : ∀ g, g ∈ Subgroup.zpowers g₀) {d : ℕ} (hd : ∀ a : L, g₀ • a = τ^[d] a)
  {c : K} (hc : σ c = c)

include hg in
omit [IsGaloisGroup G K L] [MulSemiringAction G L] in
private theorem exists_pow_eq (g : G) : ∃ n : ℕ, g₀ ^ n = g :=
  mem_powers_iff_mem_zpowers.2 (hg g)

include hg hd in
omit [IsGaloisGroup G K L] in
private theorem smul_apply_eq (g : G) (a : L) : MulEquiv.refl G g • τ a = τ (g • a) := by
  obtain ⟨n, rfl⟩ := exists_pow_eq hg g
  have hτ : Function.Commute (g₀ • · : L → L) τ := fun a ↦ by
    simp only [hd, (Function.Commute.iterate_self τ d) a]
  simpa only [MulEquiv.refl_apply, smul_iterate_apply] using hτ.iterate_left n a

include h hc in
private theorem apply_algebraMap_eq : (τ : L →+* L) (algebraMap K L c) = algebraMap K L c :=
  (RingHom.congr_fun h c).symm.trans (congrArg (algebraMap K L) hc)

variable (M : FrobeniusModuleCat (τ : L →+* L))

/-- The operator `c F ^ d`, semilinear for the action of the generator `g₀`. -/
private noncomputable def periodicSemilinearMap (c : K) :
    M.carrier →ₛₗ[MulSemiringAction.toRingHom G L g₀] M.carrier :=
  algebraMap K L c • M.frobenius.semilinearIterate (n := d)
    (τ := MulSemiringAction.toRingHom G L g₀) (funext fun a ↦ (hd a).symm)

omit [Finite G] [IsGaloisGroup G K L] in
private theorem coe_periodicSemilinearMap (c : K) :
    ⇑(periodicSemilinearMap hd M c) = fun m ↦ algebraMap K L c • M.frobenius^[d] m := by
  rw [periodicSemilinearMap, LinearMap.coe_smul, LinearMap.coe_semilinearIterate]
  rfl

include hd in
omit [Finite G] [IsGaloisGroup G K L] in
/-- The iterates of `c F ^ d` are semilinear for the powers of `g₀`. -/
private theorem iterate_smul_iterate_frobenius_smul (c : K) (n : ℕ) (a : L) (m : M.carrier) :
    (fun m : M.carrier ↦ algebraMap K L c • M.frobenius^[d] m)^[n] (a • m) =
      (g₀ ^ n • a) • (fun m : M.carrier ↦ algebraMap K L c • M.frobenius^[d] m)^[n] m := by
  rw [← coe_periodicSemilinearMap hd M c, ← smul_iterate_apply]
  exact iterate_map_smulₛₗ (periodicSemilinearMap hd M c) n a m

/-- The operator `c F ^ d` as a linear map over `K`. -/
private noncomputable def periodicOperator (c : K) :
    Module.End K ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :=
  letI := Module.restrictScalars K L M.carrier
  haveI := IsScalarTower.restrictScalars K L M.carrier
  (periodicSemilinearMap hd M c).toLinearMapOfMapAlgebraMap (F := K) (smul_algebraMap g₀)

omit [Finite G] in
private theorem coe_periodicOperator (c : K) :
    (periodicOperator hd M c : M.carrier → M.carrier) =
      fun m ↦ algebraMap K L c • M.frobenius^[d] m := by
  let := Module.restrictScalars K L M.carrier
  have := IsScalarTower.restrictScalars K L M.carrier
  exact (LinearMap.coe_toLinearMapOfMapAlgebraMap (F := K) (periodicSemilinearMap hd M c)
    (smul_algebraMap g₀)).trans (coe_periodicSemilinearMap hd M c)

variable {M} (hM : isPeriodic (τ : L →+* L) (algebraMap K L c ^ Nat.card G) (d * Nat.card G) M)

include h hc hM in
omit [Finite G] in
private theorem periodicOperator_pow_card : periodicOperator hd M c ^ Nat.card G = 1 :=
  LinearMap.ext fun v ↦ (pow_apply_eq_iterate _ _ v).trans <|
    (congrArg (·^[Nat.card G] (v : M.carrier)) (coe_periodicOperator hd M c)).trans <|
    (M.iterate_smul_iterate_frobenius (apply_algebraMap_eq h hc) d (Nat.card G) v).trans (hM v)

/-- The representation in which the generator `g₀` acts by `c F ^ d`. -/
private noncomputable def periodicRepresentation :
    Representation K G ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :=
  (Units.coeHom _).comp <| monoidHomOfForallMemZpowers hg
    (g' := Units.ofPowEqOne _ _ (periodicOperator_pow_card h hd hc hM) Nat.card_pos.ne') <| by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg]
      exact orderOf_dvd_of_pow_eq_one (Units.pow_ofPowEqOne _ _)

private theorem periodicRepresentation_pow (n : ℕ)
    (v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :
    periodicRepresentation h hg hd hc hM (g₀ ^ n) v =
      (fun m : M.carrier ↦ algebraMap K L c • M.frobenius^[d] m)^[n] v := by
  have h₀ : periodicRepresentation h hg hd hc hM g₀ = periodicOperator hd M c := by
    rw [periodicRepresentation, MonoidHom.comp_apply, monoidHomOfForallMemZpowers_apply_gen]
    rfl
  rw [map_pow, h₀, pow_apply_eq_iterate]
  exact congrArg (·^[n] (v : M.carrier)) (coe_periodicOperator hd M c)

/-- Galois descent data on a module over `L` with `c ^ e F ^ (d e) = 1`: the generator acts by
`c F ^ d`. -/
private noncomputable def periodicDescentData : GaloisDescentData G K (MulEquiv.refl G) M where
  representation := periodicRepresentation h hg hd hc hM
  map_smul g a v := by
    obtain ⟨n, rfl⟩ := exists_pow_eq hg g
    exact (periodicRepresentation_pow h hg hd hc hM n _).trans
      ((iterate_smul_iterate_frobenius_smul hd M c n a v).trans
        (congrArg _ (periodicRepresentation_pow h hg hd hc hM n v).symm))
  representation_frobenius g v := by
    obtain ⟨n, rfl⟩ := exists_pow_eq hg g
    exact (periodicRepresentation_pow h hg hd hc hM n _).trans
      (((M.commute_smul_iterate_frobenius (apply_algebraMap_eq h hc) d).iterate_left n v).trans
        (congrArg M.frobenius (periodicRepresentation_pow h hg hd hc hM n v).symm))

/-- The descended module satisfies `c F ^ d = 1`. -/
private theorem isPeriodic_descend :
    isPeriodic (σ : K →+* K) c d ((periodicDescentData h hg hd hc hM).descend h) := fun x ↦ by
  let D := periodicDescentData h hg hd hc hM
  have hx : (((D.descend h).frobenius^[d] x).val : M.carrier) = M.frobenius^[d] x.val :=
    Function.Semiconj.iterate_right (f := fun y : (D.descend h).carrier ↦ (y.val : M.carrier))
      (D.descend_frobenius_val h) d x
  refine Subtype.ext ((congrArg (algebraMap K L c • ·) hx).trans ?_)
  have := (periodicRepresentation_pow h hg hd hc hM 1 x.val).symm.trans
    ((congrArg (periodicRepresentation h hg hd hc hM · x.val) (pow_one g₀)).trans (x.property g₀))
  exact this

omit [Finite G] in
include hd in
/-- On the scalar extension of a module with `c F ^ d = 1`, the generator acts by `c F ^ d`. -/
private theorem smul_iterate_frobenius_extendScalars
    (hτ : ∀ (g : G) (a : L), MulEquiv.refl G g • τ a = τ (g • a))
    {V : FrobeniusModuleCat (σ : K →+* K)} (hV : isPeriodic (σ : K →+* K) c d V)
    (v : ((extendScalars (algebraMap K L) h).obj V).carrier) :
    algebraMap K L c • ((extendScalars (algebraMap K L) h).obj V).frobenius^[d] v =
      (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V hτ).representation g₀ v := by
  let E := (extendScalars (algebraMap K L) h).obj V
  let ρ := (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V hτ).representation g₀
  have hF (s : L) (m : V.carrier) : E.frobenius^[d] (s ⊗ₜ[K,algebraMap K L] m) =
      τ^[d] s ⊗ₜ[K,algebraMap K L] V.frobenius^[d] m :=
    (congrArg E.frobenius^[d] (ModuleCat.ExtendScalars.smul_one_tmul _ s m).symm).trans <|
      (iterate_map_smulₛₗ E.frobenius d s _).trans <|
      (congrArg (τ^[d] s • ·) (extendScalars_frobenius_iterate_tmul_one _ h V d m)).trans
        (ModuleCat.ExtendScalars.smul_one_tmul _ _ _)
  refine TensorProduct.inductionOn
    (motive := fun v ↦ algebraMap K L c • E.frobenius^[d] v = ρ v) v (fun s m ↦ ?_)
    fun x y hx hy ↦ ?_
  · refine (congrArg (algebraMap K L c • ·) (hF s m)).trans ?_
    refine Eq.trans ?_
      (GaloisDescentData.ofExtendScalars_representation_tmul G _ h V hτ g₀ s m).symm
    refine Eq.trans ?_ (congrArg₂ (fun (s : L) (m : V.carrier) ↦ s ⊗ₜ[K,algebraMap K L] m)
      (hd s).symm (hV m))
    exact TensorProduct.smul_tmul (R := K) (R' := K)
      (M := (ModuleCat.restrictScalars (algebraMap K L)).obj (ModuleCat.of L L)) (N := V.carrier)
      c (τ^[d] s) (V.frobenius^[d] m)
  · refine ((congrArg (algebraMap K L c • ·) (iterate_map_add E.frobenius d x y)).trans
      (smul_add _ _ _)).trans ?_
    exact (congrArg₂ (· + ·) hx hy).trans (map_add ρ x y).symm

include hg hd hc in
/-- The scalar extension of a module with `c F ^ d = 1` satisfies `c ^ e F ^ (d e) = 1`. -/
theorem isPeriodic_extendScalars_obj {V : FrobeniusModuleCat (σ : K →+* K)}
    (hV : isPeriodic (σ : K →+* K) c d V) :
    isPeriodic (τ : L →+* L) (algebraMap K L c ^ Nat.card G) (d * Nat.card G)
      ((extendScalars (algebraMap K L) h).obj V) := fun v ↦ by
  let D := GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V (smul_apply_eq hg hd)
  refine (iterate_smul_iterate_frobenius _ (apply_algebraMap_eq h hc) d _ v).symm.trans ?_
  refine (congrArg (·^[Nat.card G] v)
    (funext (smul_iterate_frobenius_extendScalars h hd (smul_apply_eq hg hd) hV))).trans ?_
  refine (representation_pow_apply D.representation g₀ _ v).symm.trans ?_
  rw [pow_card_eq_one', map_one]
  rfl

/-- Extension of scalars from the modules over `K` with `c F ^ d = 1` to the modules over `L` with
`c ^ e F ^ (d e) = 1`, where `e` is the order of the cyclic Galois group. -/
noncomputable def extendScalarsPeriodic :
    (isPeriodic (σ : K →+* K) c d).FullSubcategory ⥤
      (isPeriodic (τ : L →+* L) (algebraMap K L c ^ Nat.card G) (d * Nat.card G)).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ extendScalars (algebraMap K L) h)
    fun V ↦ isPeriodic_extendScalars_obj h hg hd hc V.property

include hg hd in
/-- A map between scalar extensions of modules with `c F ^ d = 1` is equivariant for the action on
the scalars, because it commutes with `c F ^ d`. -/
private theorem isEquivariant_of_isPeriodic
    (hτ : ∀ (g : G) (a : L), MulEquiv.refl G g • τ a = τ (g • a))
    {V W : FrobeniusModuleCat (σ : K →+* K)} (hV : isPeriodic (σ : K →+* K) c d V)
    (hW : isPeriodic (σ : K →+* K) c d W)
    (f : (extendScalars (algebraMap K L) h).obj V ⟶ (extendScalars (algebraMap K L) h).obj W) :
    (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V hτ).IsEquivariant
      (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h W hτ) f := by
  rw [GaloisDescentData.isEquivariant_iff]
  intro g v
  obtain ⟨n, rfl⟩ := exists_pow_eq hg g
  refine (representation_pow_apply _ g₀ n _).trans <| Eq.trans ?_
    (congrArg f.hom.f (representation_pow_apply _ g₀ n v).symm)
  refine ((Function.Semiconj.iterate_right (f := f.hom.f) (fun v ↦ ?_) n) v).symm
  refine (congrArg f.hom.f (smul_iterate_frobenius_extendScalars h hd hτ hV v).symm).trans <|
    Eq.trans ?_ (smul_iterate_frobenius_extendScalars h hd hτ hW (f.hom.f v))
  exact (map_smul f.hom.f.hom _ _).trans (congrArg (algebraMap K L c • ·)
    ((Function.Semiconj.iterate_right (f := f.hom.f) (map_frobenius f) d) v))

/-- **Change of the period.** Let `L/K` be cyclic of degree `e`, and let `τ ^ d` generate its Galois
group. Extension of scalars is an equivalence from the modules over `K` with `c F ^ d = 1` to the
modules over `L` with `c ^ e F ^ (d e) = 1`. -/
theorem isEquivalence_extendScalarsPeriodic :
    (extendScalarsPeriodic h hg hd hc).IsEquivalence where
  faithful := by
    have := faithful_extendScalars_of_faithfullyFlat (f := algebraMap K L) (h := h)
      (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
    unfold extendScalarsPeriodic
    infer_instance
  full :=
    ⟨fun {V W} f ↦ by
      have hτ := smul_apply_eq (τ := τ) hg hd
      let F : (GaloisDescentCat.extendScalarsFunctor h hτ).obj V.obj ⟶
          (GaloisDescentCat.extendScalarsFunctor h hτ).obj W.obj :=
        ⟨f.hom, isEquivariant_of_isPeriodic h hg hd hτ V.property W.property f.hom⟩
      refine ⟨ObjectProperty.homMk ((galoisDescentEquivalence h hτ).functor.preimage F), ?_⟩
      exact ObjectProperty.hom_ext _
        (congrArg GaloisDescentCat.Hom.hom
          ((galoisDescentEquivalence h hτ).functor.map_preimage F))⟩
  essSurj :=
    ⟨fun M ↦ ⟨⟨_, isPeriodic_descend h hg hd hc M.property⟩,
      ⟨ObjectProperty.isoMk _ ((periodicDescentData h hg hd hc M.property).descendIso h)⟩⟩⟩

end Field

end TauCeti.FrobeniusModuleCat
