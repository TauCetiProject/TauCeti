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
import TauCeti.RepresentationTheory.Cyclic.Operator
import TauCeti.RepresentationTheory.Intertwining

/-!
# Change of the period for Frobenius modules with a scalar power of Frobenius

Let `F` be the Frobenius of a linearized Frobenius module over `(K, σ)`, and let `c : K` and
`d : ℕ`. For `K = ℚ_(p^d)`, its Frobenius `σ` and `c = p ^ k`, the finite-dimensional
modules with `c F ^ d = 1` are the coefficient data of the isogeny `(k, d)`-local systems over a
point, which are pure of slope determined by `k / d`. This file needs no finiteness condition.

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

/- The operators below act on the restriction of scalars
`(ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier`. This carrier is `M.carrier` by
definition, but not at reducible transparency. So `rw` does not find the terms, and the steps are
applied by unification and chained with `Eq.trans`. The proofs that need this refer to
"the restricted carrier". -/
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

variable [IsGaloisGroup G K L]

/-- The operator `c F ^ d` as a linear map over `K`. -/
private noncomputable def periodicOperator (c : K) :
    Module.End K ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :=
  letI := Module.restrictScalars K L M.carrier
  haveI := IsScalarTower.restrictScalars K L M.carrier
  (periodicSemilinearMap hd M c).toLinearMapOfMapAlgebraMap (F := K) (smul_algebraMap g₀)

private theorem coe_periodicOperator (c : K) :
    (periodicOperator hd M c : M.carrier → M.carrier) = algebraMap K L c • M.frobenius^[d] :=
  -- The restricted carrier is `M.carrier` by definition; the module structure over `K` is the same.
  let := Module.restrictScalars K L M.carrier
  have := IsScalarTower.restrictScalars K L M.carrier
  (LinearMap.coe_toLinearMapOfMapAlgebraMap (F := K) (periodicSemilinearMap hd M c)
    (smul_algebraMap g₀)).trans (coe_periodicSemilinearMap hd M c)

end Operator

include h hc in
private theorem apply_algebraMap_eq : (τ : L →+* L) (algebraMap K L c) = algebraMap K L c :=
  (RingHom.congr_fun h c).symm.trans (congrArg (algebraMap K L) hc)

variable [IsGaloisGroup G K L]

section DescentData

variable {M : FrobeniusModuleCat (τ : L →+* L)}
  (hM : isPeriodic (τ : L →+* L) (algebraMap K L c ^ Nat.card G) (d * Nat.card G) M)

include h hg hc hM in
/-- If `c ^ e F ^ (d e) = 1`, then the `e`-th power of `c F ^ d` is the identity. -/
private theorem periodicOperator_pow_orderOf : periodicOperator hd M c ^ orderOf g₀ = 1 :=
  LinearMap.ext fun v ↦ by
    have hU (m : M.carrier) : (algebraMap K L c • M.frobenius^[d])^[orderOf g₀] m = m := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg,
        M.iterate_smul_iterate_frobenius (Function.iterate_fixed (apply_algebraMap_eq h hc) d)]
      exact isPeriodic_iff.1 hM m
    -- `v` is in the restricted carrier, and `hU` is about `M.carrier`: the steps are chained.
    exact (pow_apply_eq_iterate _ _ v).trans <|
      (congrArg (·^[orderOf g₀] v) (coe_periodicOperator hd M c)).trans <|
        (hU v).trans (one_apply_eq_self v).symm

variable [Finite G]

/-- Galois descent data on a module over `L` with `c ^ e F ^ (d e) = 1`: the generator acts by
`c F ^ d`. -/
private noncomputable def periodicDescentData : GaloisDescentData G K (MulEquiv.refl G) M where
  representation :=
    Representation.ofForallMemZpowers hg (periodicOperator_pow_orderOf h hg hd hc hM)
  -- The representation is on the restriction of scalars of `M.carrier`, which is `M.carrier` only
  -- after unfolding `ModuleCat.restrictScalars`. So the module structure over `L` is given by hand.
  map_smul :=
    letI : Module L ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :=
      inferInstanceAs (Module L M.carrier)
    Representation.ofForallMemZpowers_apply_smul hg _ fun a v ↦ by
      have hU := congrFun
        ((coe_periodicOperator hd M c).trans (coe_periodicSemilinearMap hd M c).symm)
      have hS (m : M.carrier) : periodicSemilinearMap hd M c (a • m) =
          (g₀ • a) • periodicSemilinearMap hd M c m := by
        rw [map_smulₛₗ, MulSemiringAction.toRingHom_apply]
      exact (hU _).trans ((hS v).trans (congrArg ((g₀ • a) • ·) (hU v).symm))
  representation_frobenius g v := by
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg g))
    have hρ := Representation.ofForallMemZpowers_apply_gen_pow hg
      (periodicOperator_pow_orderOf h hg hd hc hM) n
    have hU : Function.Commute (periodicOperator hd M c) M.frobenius := by
      rw [coe_periodicOperator]
      exact M.commute_smul_iterate_frobenius (apply_algebraMap_eq h hc) d
    -- The representation acts on the restricted carrier, `M.frobenius` on `M.carrier`.
    exact (hρ _).trans ((hU.iterate_left n v).trans (congrArg M.frobenius (hρ v).symm))

/-- The descended module satisfies `c F ^ d = 1`. -/
private theorem isPeriodic_descend :
    isPeriodic (σ : K →+* K) c d ((periodicDescentData h hg hd hc hM).descend h) := by
  refine isPeriodic_iff.2 fun x ↦ Subtype.ext ?_
  let D := periodicDescentData h hg hd hc hM
  -- The scalar `c` acts on the descended module as `algebraMap K L c` acts on `M`.
  have hs (y : (D.descend h).carrier) : (c • y).val = algebraMap K L c • (y.val : M.carrier) :=
    (Submodule.coe_smul c y).trans (ModuleCat.restrictScalars.smul_def (algebraMap K L) c y.val)
  have hF : Function.Semiconj (fun y : (D.descend h).carrier ↦ (y.val : M.carrier))
      (D.descend h).frobenius M.frobenius := D.descend_frobenius_val h
  have hU : periodicOperator hd M c x.val = x.val := by
    rw [← Representation.ofForallMemZpowers_apply_gen hg
      (periodicOperator_pow_orderOf h hg hd hc hM)]
    exact (Representation.mem_invariants _ _).1 x.property g₀
  -- `periodicOperator` acts on the restricted carrier, so the steps are chained.
  exact (hs _).trans <| (congrArg (algebraMap K L c • ·) (hF.iterate_right d x)).trans <|
    (congrFun (coe_periodicOperator hd M c) x.val).symm.trans hU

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
  have hρ (m : V.carrier) :
      D.representation g₀ ((1 : L) ⊗ₜ[K,algebraMap K L] m) = (1 : L) ⊗ₜ[K,algebraMap K L] m :=
    (GaloisDescentData.ofExtendScalars_representation_tmul G _ h V hτ g₀ 1 m).trans <|
      congrArg (· ⊗ₜ[K,algebraMap K L] m) (smul_one g₀)
  have hF (m : V.carrier) : algebraMap K L c • E.frobenius^[d] ((1 : L) ⊗ₜ[K,algebraMap K L] m) =
      (1 : L) ⊗ₜ[K,algebraMap K L] m :=
    (smul_extendScalars_frobenius_iterate_tmul_one _ h V c d m).trans <|
      congrArg ((1 : L) ⊗ₜ[K,algebraMap K L] ·) (isPeriodic_iff.1 hV m)
  have hD : D.semilinearMap g₀ = periodicSemilinearMap hd E c :=
    LinearMap.ext_on_range
      (ModuleCat.ExtendScalars.span_range_oneTmul (algebraMap K L) V.carrier) fun m ↦ by
        rw [ModuleCat.ExtendScalars.oneTmul_apply]
        exact (D.semilinearMap_apply g₀ _).trans <| (hρ m).trans <| (hF m).symm.trans
          (congrFun (coe_periodicSemilinearMap hd E c) _).symm
  -- `D.representation` acts on the restricted carrier, so the steps are chained.
  exact (D.semilinearMap_apply g₀ v).symm.trans <| (LinearMap.congr_fun hD v).trans <|
    congrFun (coe_periodicSemilinearMap hd E c) v

include hg hd in
/-- A morphism between scalar extensions of modules with `c F ^ d = 1` is equivariant for the action
on the scalars, because it commutes with `c F ^ d`. -/
private theorem isEquivariant_of_isPeriodic
    (hτ : ∀ (g : G) (a : L), MulEquiv.refl G g • τ a = τ (g • a))
    {V W : FrobeniusModuleCat (σ : K →+* K)} (hV : isPeriodic (σ : K →+* K) c d V)
    (hW : isPeriodic (σ : K →+* K) c d W)
    (f : (extendScalars (algebraMap K L) h).obj V ⟶ (extendScalars (algebraMap K L) h).obj W) :
    (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V hτ).IsEquivariant
      (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h W hτ) f := by
  rw [GaloisDescentData.isEquivariant_iff]
  have hg' : Subgroup.closure {g₀} = ⊤ := by
    rw [← Subgroup.zpowers_eq_closure]
    exact (Subgroup.eq_top_iff' _).2 hg
  -- It is enough to test the generator `g₀`, which acts by `c F ^ d`.
  have hf := (Representation.isIntertwiningMap_iff_of_closure_eq_top
    (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V hτ).representation
    (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h W hτ).representation hg'
    ((ModuleCat.restrictScalars (algebraMap K L)).map f.hom.f).hom).2 fun g hg v ↦ by
      obtain rfl := Set.mem_singleton_iff.1 hg
      -- The representations act on the restricted carriers, `f` is a map of the carriers over `L`.
      exact (congrArg f.hom.f (ofExtendScalars_representation_gen h hd hτ hV v)).trans <|
        (semiconj_smul_iterate_frobenius f (algebraMap K L c) d v).trans
          (ofExtendScalars_representation_gen h hd hτ hW (f.hom.f v)).symm
  exact fun g v ↦ (hf.isIntertwining g v).symm

include hg hc in
/-- **Change of the period.** Let `L/K` be a Galois extension of fields with cyclic Galois group of
order `e`, let `σ` and `τ` be compatible automorphisms of `K` and `L`, and let `τ ^ d` generate the
Galois group. If `σ c = c`, extension of scalars is an equivalence from the modules over `K` with
`c F ^ d = 1` to the modules over `L` with `c ^ e F ^ (d e) = 1`. -/
theorem isEquivalence_extendScalarsPeriodic [Finite G] :
    (extendScalarsPeriodic (algebraMap K L) h c
      (MulAction.iterate_mul_card_eq_id_of_smul_eq_iterate
        (f := (τ : L →+* L)) hd)).IsEquivalence where
  -- The instance for `ObjectProperty.lift` does not apply here: the proof that the lift is well
  -- defined has the expected type only after unfolding the composite functor.
  faithful := Functor.Faithful.of_comp_iso <| ObjectProperty.liftCompιIso _
    ((isPeriodic (σ : K →+* K) c d).ι ⋙ extendScalars (algebraMap K L) h) _
  full :=
    ⟨fun {V W} f ↦ by
      have hτ (g : G) (a : L) : MulEquiv.refl G g • τ a = τ (g • a) :=
        MulAction.smul_apply_eq_apply_smul_of_mem_zpowers (hg g) hd a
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
