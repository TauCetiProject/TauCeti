/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Periodic
public import TauCeti.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Exact
import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.Equivalence
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Change of the period for Frobenius modules with a scalar power of Frobenius

Let `F` be the Frobenius of a linearized Frobenius module over `(K, σ)`, and let `c : K` and
`d : ℕ`. For `K = ℚ_(p^d)`, its Frobenius `σ` and `c = p ^ k`, the condition `c F ^ d = 1` gives the
coefficient data of an isogeny `(k, d)`-local system over a point, which is pure of slope determined
by `k / d`.

The pairs `(k, d)` and `(e k, e d)` give the same slope, and `p ^ (e k) = c ^ e`. This file proves
that they give equivalent categories. Let `L/K` be a cyclic extension of degree `e` with compatible
automorphisms `σ` and `τ`, and let `τ ^ d` generate its Galois group. If `σ c = c`, extension of
scalars is an equivalence from the modules over `(K, σ)` with `c F ^ d = 1` to the modules over
`(L, τ)` with `c ^ e F ^ (d e) = 1`.

The reason is that `U = c F ^ d` is semilinear for the generator `τ ^ d` and commutes with `F`. The
condition `c ^ e F ^ (d e) = 1` says that `U ^ e = 1`, so that `U` is Galois descent data. A map
that commutes with `F` commutes with `U`, so every morphism of Frobenius modules between two scalar
extensions is equivariant.

## Main declarations

* `TauCeti.FrobeniusModuleCat.isEquivalence_extendScalarsPeriodic`: for compatible automorphisms
  `σ` and `τ`, a generator `τ ^ d` of the Galois group and `σ c = c`, the functor
  `TauCeti.FrobeniusModuleCat.extendScalarsPeriodic` is an equivalence.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 8.5.7.
-/

public section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  {g₀ : G} (hg : ∀ g, g ∈ Subgroup.zpowers g₀) {d : ℕ} (hd : ∀ a : L, g₀ • a = τ^[d] a)
  {c : K} (hc : σ c = c)

section Operator

variable (M : FrobeniusModuleCat (τ : L →+* L))

/-- The operator `c F ^ d`, semilinear for the action of the generator `g₀`. -/
private noncomputable def periodicSemilinearMap (c : K) :
    M.carrier →ₛₗ[MulSemiringAction.toRingHom G L g₀] M.carrier :=
  algebraMap K L c • M.frobenius.semilinearIterate (n := d)
    (τ := MulSemiringAction.toRingHom G L g₀) (funext fun a ↦ (hd a).symm)

private theorem coe_periodicSemilinearMap (c : K) :
    ⇑(periodicSemilinearMap hd M c) = algebraMap K L c • M.frobenius^[d] := by
  rw [periodicSemilinearMap, LinearMap.coe_smul, LinearMap.coe_semilinearIterate]

/-- The iterates of `c F ^ d` are semilinear for the powers of `g₀`. -/
private theorem iterate_periodicSemilinearMap_smul (c : K) (n : ℕ) (a : L) (m : M.carrier) :
    (periodicSemilinearMap hd M c)^[n] (a • m) =
      (g₀ ^ n • a) • (periodicSemilinearMap hd M c)^[n] m := by
  rw [iterate_map_smulₛₗ, ← smul_iterate_apply,
    funext (MulSemiringAction.toRingHom_apply G L g₀)]

variable [IsGaloisGroup G K L]

/-- The operator `c F ^ d` as a linear map over `K`. -/
private noncomputable def periodicOperator (c : K) :
    Module.End K ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :=
  letI := Module.restrictScalars K L M.carrier
  haveI := IsScalarTower.restrictScalars K L M.carrier
  (periodicSemilinearMap hd M c).toLinearMapOfMapAlgebraMap (F := K) (smul_algebraMap g₀)

/-- `periodicOperator` and `periodicSemilinearMap` have the same underlying function. -/
private theorem coe_periodicOperator (c : K) :
    (periodicOperator hd M c : M.carrier → M.carrier) = periodicSemilinearMap hd M c :=
  let := Module.restrictScalars K L M.carrier
  have := IsScalarTower.restrictScalars K L M.carrier
  LinearMap.coe_toLinearMapOfMapAlgebraMap (F := K) (periodicSemilinearMap hd M c)
    (smul_algebraMap g₀)

/-- The powers of `periodicOperator` are the iterates of `periodicSemilinearMap`. -/
private theorem periodicOperator_pow_apply (c : K) (n : ℕ) (v : M.carrier) :
    (periodicOperator hd M c ^ n) v = (periodicSemilinearMap hd M c)^[n] v :=
  (pow_apply_eq_iterate _ n v).trans (congrArg (·^[n] v) (coe_periodicOperator hd M c))

end Operator

section Generator

variable [Finite G]

include hg in
omit [MulSemiringAction G L] in
private theorem exists_pow_eq (g : G) : ∃ n : ℕ, g₀ ^ n = g :=
  mem_powers_iff_mem_zpowers.2 (hg g)

include hg hd in
private theorem smul_apply_eq (g : G) (a : L) : MulEquiv.refl G g • τ a = τ (g • a) := by
  obtain ⟨n, rfl⟩ := exists_pow_eq hg g
  have hτ : Function.Commute (g₀ • · : L → L) τ := fun a ↦ by
    simp only [hd, (Function.Commute.iterate_self τ d) a]
  simpa only [MulEquiv.refl_apply, smul_iterate_apply] using hτ.iterate_left n a

end Generator

include h hc in
private theorem apply_algebraMap_eq : (τ : L →+* L) (algebraMap K L c) = algebraMap K L c :=
  (RingHom.congr_fun h c).symm.trans (congrArg (algebraMap K L) hc)

variable [IsGaloisGroup G K L]

section DescentData

variable {M : FrobeniusModuleCat (τ : L →+* L)}
  (hM : isPeriodic (τ : L →+* L) (algebraMap K L c ^ Nat.card G) (d * Nat.card G) M)

omit [IsGaloisGroup G K L] in
include h hc hM in
/-- If `c ^ e F ^ (d e) = 1`, then the `e`-th iterate of `c F ^ d` is the identity. -/
private theorem iterate_periodicSemilinearMap_card (m : M.carrier) :
    (periodicSemilinearMap hd M c)^[Nat.card G] m = m := by
  rw [coe_periodicSemilinearMap, M.iterate_smul_iterate_frobenius
    (Function.iterate_fixed (apply_algebraMap_eq h hc) d)]
  exact isPeriodic_iff.1 hM m

include h hc hM in
private theorem periodicOperator_pow_card : periodicOperator hd M c ^ Nat.card G = 1 :=
  LinearMap.ext fun v ↦ (periodicOperator_pow_apply hd M c _ v).trans
    (iterate_periodicSemilinearMap_card h hd hc hM v)

variable [Finite G]

/-- The representation in which the generator `g₀` acts by `c F ^ d`. -/
private noncomputable def periodicRepresentation :
    Representation K G ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :=
  (Units.coeHom _).comp <| monoidHomOfForallMemZpowers hg
    (g' := Units.ofPowEqOne _ _ (periodicOperator_pow_card h hd hc hM) Nat.card_pos.ne') <| by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg]
      exact orderOf_dvd_of_pow_eq_one (Units.pow_ofPowEqOne _ _)

/-- The generator `g₀` acts by `c F ^ d`. -/
private theorem periodicRepresentation_gen :
    periodicRepresentation h hg hd hc hM g₀ = periodicOperator hd M c := by
  rw [periodicRepresentation, MonoidHom.comp_apply, monoidHomOfForallMemZpowers_apply_gen,
    Units.coeHom_apply, Units.val_ofPowEqOne]

/-- The power `g₀ ^ n` acts by the `n`-th iterate of `c F ^ d`. -/
private theorem periodicRepresentation_pow (n : ℕ) (v : M.carrier) :
    periodicRepresentation h hg hd hc hM (g₀ ^ n) v = (periodicSemilinearMap hd M c)^[n] v := by
  rw [map_pow, periodicRepresentation_gen]
  exact periodicOperator_pow_apply hd M c n v

/-- Galois descent data on a module over `L` with `c ^ e F ^ (d e) = 1`: the generator acts by
`c F ^ d`. -/
private noncomputable def periodicDescentData : GaloisDescentData G K (MulEquiv.refl G) M where
  representation := periodicRepresentation h hg hd hc hM
  -- The representation is on the restriction of scalars of `M.carrier`, which is `M.carrier` only
  -- after unfolding `ModuleCat.restrictScalars`, so `hρ` is applied with `Eq.trans`, not `rw`.
  map_smul g a v := by
    obtain ⟨n, rfl⟩ := exists_pow_eq hg g
    have hρ := periodicRepresentation_pow h hg hd hc hM n
    have hU := iterate_periodicSemilinearMap_smul hd M c n a v
    exact (hρ _).trans (hU.trans (congrArg ((g₀ ^ n • a) • ·) (hρ v).symm))
  representation_frobenius g v := by
    obtain ⟨n, rfl⟩ := exists_pow_eq hg g
    have hρ := periodicRepresentation_pow h hg hd hc hM n
    have hU : Function.Commute (periodicSemilinearMap hd M c) M.frobenius := by
      rw [coe_periodicSemilinearMap]
      exact M.commute_smul_iterate_frobenius (apply_algebraMap_eq h hc) d
    exact (hρ _).trans ((hU.iterate_left n v).trans (congrArg M.frobenius (hρ v).symm))

/-- The descended module satisfies `c F ^ d = 1`. -/
private theorem isPeriodic_descend :
    isPeriodic (σ : K →+* K) c d ((periodicDescentData h hg hd hc hM).descend h) := by
  refine isPeriodic_iff.2 fun x ↦ ?_
  let D := periodicDescentData h hg hd hc hM
  have hF : Function.Semiconj (fun y : (D.descend h).carrier ↦ (y.val : M.carrier))
      (D.descend h).frobenius M.frobenius := D.descend_frobenius_val h
  have hU : periodicOperator hd M c x.val = x.val := by
    rw [← periodicRepresentation_gen h hg hd hc hM]
    exact (Representation.mem_invariants _ _).1 x.property g₀
  have hx : algebraMap K L c • M.frobenius^[d] x.val = x.val :=
    (congrFun ((coe_periodicOperator hd M c).trans (coe_periodicSemilinearMap hd M c))
      x.val).symm.trans hU
  exact Subtype.ext ((congrArg (algebraMap K L c • ·) (hF.iterate_right d x)).trans hx)

end DescentData

include hd in
/-- On the scalar extension of a module with `c F ^ d = 1`, the generator acts by `c F ^ d`. -/
private theorem ofExtendScalars_representation_gen
    (hτ : ∀ (g : G) (a : L), MulEquiv.refl G g • τ a = τ (g • a))
    {V : FrobeniusModuleCat (σ : K →+* K)} (hV : isPeriodic (σ : K →+* K) c d V)
    (v : ((extendScalars (algebraMap K L) h).obj V).carrier) :
    (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V hτ).representation g₀ v =
      (algebraMap K L c • ((extendScalars (algebraMap K L) h).obj V).frobenius^[d]) v := by
  let D := GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V hτ
  let E := (extendScalars (algebraMap K L) h).obj V
  -- Both operators are semilinear for `g₀`, and they fix the generators `1 ⊗ m`.
  have hE (m : V.carrier) (x : E.carrier) (hx : x = (1 : L) ⊗ₜ[K,algebraMap K L] m) :
      D.semilinearMap g₀ x = periodicSemilinearMap hd E c x := by
    have hρ : D.representation g₀ x = x :=
      (congrArg (D.representation g₀ ·) hx).trans <|
        (GaloisDescentData.ofExtendScalars_representation_tmul G _ h V hτ g₀ 1 m).trans <|
          (congrArg (· ⊗ₜ[K,algebraMap K L] m) (smul_one g₀)).trans hx.symm
    have hF : algebraMap K L c • E.frobenius^[d] x = x :=
      (congrArg (algebraMap K L c • E.frobenius^[d] ·) hx).trans <|
        (smul_extendScalars_frobenius_iterate_tmul_one _ h V c d m).trans <|
          (congrArg ((1 : L) ⊗ₜ[K,algebraMap K L] ·) (isPeriodic_iff.1 hV m)).trans hx.symm
    rw [D.semilinearMap_apply, coe_periodicSemilinearMap]
    exact hρ.trans hF.symm
  have hD : D.semilinearMap g₀ = periodicSemilinearMap hd E c :=
    LinearMap.ext_on_range
      (ModuleCat.ExtendScalars.span_range_oneTmul (algebraMap K L) V.carrier) fun m ↦
        hE m _ (ModuleCat.ExtendScalars.oneTmul_apply (algebraMap K L) V.carrier m)
  exact (D.semilinearMap_apply g₀ v).symm.trans <| (LinearMap.congr_fun hD v).trans <|
    congrFun (coe_periodicSemilinearMap hd E c) v

include hg hd in
/-- A morphism between scalar extensions of modules with `c F ^ d = 1` is equivariant for the action
on the scalars, because it commutes with `c F ^ d`. -/
private theorem isEquivariant_of_isPeriodic [Finite G]
    (hτ : ∀ (g : G) (a : L), MulEquiv.refl G g • τ a = τ (g • a))
    {V W : FrobeniusModuleCat (σ : K →+* K)} (hV : isPeriodic (σ : K →+* K) c d V)
    (hW : isPeriodic (σ : K →+* K) c d W)
    (f : (extendScalars (algebraMap K L) h).obj V ⟶ (extendScalars (algebraMap K L) h).obj W) :
    (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V hτ).IsEquivariant
      (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h W hτ) f := by
  rw [GaloisDescentData.isEquivariant_iff]
  intro g v
  obtain ⟨n, rfl⟩ := exists_pow_eq hg g
  have hf : Function.Semiconj f.hom.f
      ((GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V hτ).representation g₀)
      ((GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h W hτ).representation g₀) :=
    fun v ↦ by
      rw [ofExtendScalars_representation_gen h hd hτ hV,
        ofExtendScalars_representation_gen h hd hτ hW]
      exact semiconj_smul_iterate_frobenius f (algebraMap K L c) d v
  rw [map_pow, map_pow]
  exact (pow_apply_eq_iterate _ n _).trans <| (hf.iterate_right n v).symm.trans <|
    congrArg f.hom.f (pow_apply_eq_iterate _ n v).symm

include hg in
/-- **Change of the period.** Let `L/K` be a Galois extension of fields with cyclic Galois group of
order `e`, let `σ` and `τ` be compatible automorphisms of `K` and `L`, and let `τ ^ d` generate the
Galois group. If `σ c = c`, extension of scalars is an equivalence from the modules over `K` with
`c F ^ d = 1` to the modules over `L` with `c ^ e F ^ (d e) = 1`. -/
theorem isEquivalence_extendScalarsPeriodic [Finite G] :
    (extendScalarsPeriodic (algebraMap K L) h
      (Function.iterate_fixed (f := (σ : K →+* K)) hc d)
      (MulAction.iterate_mul_card_eq_id_of_smul_eq_iterate
        (f := (τ : L →+* L)) hd)).IsEquivalence where
  faithful :=
    have := faithful_extendScalars_of_faithfullyFlat (f := algebraMap K L) (h := h)
      (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
    ⟨fun {V W} a b hab ↦ ObjectProperty.hom_ext _ <|
      (extendScalars (algebraMap K L) h).map_injective <|
        (extendScalarsPeriodic_map_hom _ h _ _ a).symm.trans <|
          (congrArg (·.hom) hab).trans (extendScalarsPeriodic_map_hom _ h _ _ b)⟩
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

end TauCeti.FrobeniusModuleCat
