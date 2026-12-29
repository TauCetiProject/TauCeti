/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Periodic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.ExtendScalars
public import TauCeti.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Exact
import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.Equivalence
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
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

The descent data and the equivariance need only commutative rings `K` and `L` and an action of a
finite cyclic group on `L` that fixes the image of `K`. The descent data do not use `σ`: they exist
for `a F ^ d` with any scalar `a : L` such that `τ a = a`. The comparison on scalar extensions holds
for an endomorphism `σ`. The descended module needs an automorphism `σ`, as
`TauCeti.FrobeniusModuleCat.GaloisDescentData.descend` does, and the equivalence needs also a Galois
extension of fields, as `TauCeti.FrobeniusModuleCat.galoisDescentEquivalence` does.

## Main declarations

* `TauCeti.FrobeniusModuleCat.periodicDescentData`: for `a : L` with `τ a = a`, the Galois descent
  data on a module over `L` with `a ^ e F ^ (d e) = 1`, in which the generator acts by `a F ^ d`
  (`TauCeti.FrobeniusModuleCat.periodicDescentData_representation_gen`).
* `TauCeti.FrobeniusModuleCat.isPeriodic_descend`: if `a` is the image of `c : K`, the descended
  module satisfies `c F ^ d = 1`.
* `TauCeti.FrobeniusModuleCat.GaloisDescentData.ofExtendScalars_representation_of_isPeriodic`: on
  the scalar extension of a module with `c F ^ d = 1`, the generator acts by `c F ^ d`.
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

section CommRing

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}
  {g₀ : G} (hg : ∀ g, g ∈ Subgroup.zpowers g₀) {d : ℕ} (hd : ∀ x : L, g₀ • x = τ^[d] x)

include hg hd in
/-- The automorphism `τ` commutes with the action of `G`, because the generator acts as `τ ^ d`.
This is the compatibility in `galoisDescentEquivalence` for the identity automorphism of `G`. -/
private theorem refl_smul_apply (g : G) (a : L) : MulEquiv.refl G g • τ a = τ (g • a) := by
  rw [MulEquiv.refl_apply]
  exact (MulAction.apply_smul_eq_of_smul_eq_iterate_of_mem_zpowers hd (hg g) a).symm

/- The operators below act on the restriction of scalars
`(ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier`. This carrier is `M.carrier` by
definition, but not at reducible transparency. So `rw` does not find the terms, and the steps are
applied by unification and chained with `Eq.trans`. The proofs that need this refer to
"the restricted carrier". -/
section Operator

variable (M : FrobeniusModuleCat (τ : L →+* L))

/-- The operator `a F ^ d`, semilinear for the action of the generator `g₀`. -/
private noncomputable def periodicSemilinearMap (a : L) :
    M.carrier →ₛₗ[MulSemiringAction.toRingHom G L g₀] M.carrier :=
  a • M.frobenius.semilinearIterate (n := d)
    (τ := MulSemiringAction.toRingHom G L g₀) (funext fun x ↦ by
      rw [MulSemiringAction.toRingHom_apply, hd x, RingHom.coe_coe])

private theorem coe_periodicSemilinearMap (a : L) :
    ⇑(periodicSemilinearMap hd M a) = a • M.frobenius^[d] := by
  rw [periodicSemilinearMap, LinearMap.coe_smul, LinearMap.coe_semilinearIterate]

variable (K) [SMulCommClass G K L]

/-- The operator `a F ^ d` as a linear map over `K`. -/
private noncomputable def periodicOperator (a : L) :
    Module.End K ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :=
  ModuleCat.restrictScalarsLinearMap (algebraMap K L) (algebraMap K L)
    (periodicSemilinearMap hd M a) fun x ↦
      (MulSemiringAction.toRingHom_apply G L g₀ _).trans (smul_algebraMap g₀ x)

private theorem coe_periodicOperator (a : L) :
    (periodicOperator K hd M a : M.carrier → M.carrier) = a • M.frobenius^[d] :=
  funext fun v ↦ (ModuleCat.restrictScalarsLinearMap_apply _ _ _ _ v).trans
    (congrFun (coe_periodicSemilinearMap hd M a) v)

end Operator

variable [SMulCommClass G K L]

section DescentData

variable {M : FrobeniusModuleCat (τ : L →+* L)}

section Scalar

variable (K) {a : L} (ha : τ a = a)
  (hM : isPeriodic (τ : L →+* L) (a ^ Nat.card G) (d * Nat.card G) M)

include hg hM in
/-- If `a ^ e F ^ (d e) = 1` and `τ ^ d` fixes `a`, then the `e`-th power of `a F ^ d` is the
identity. -/
private theorem periodicOperator_pow_orderOf (hfix : τ^[d] a = a) :
    periodicOperator K hd M a ^ orderOf g₀ = 1 :=
  LinearMap.ext fun v ↦ by
    have hU (m : M.carrier) : (a • M.frobenius^[d])^[orderOf g₀] m = m := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, M.iterate_smul_iterate_frobenius hfix]
      exact isPeriodic_iff.1 hM m
    -- `v` is in the restricted carrier, and `hU` is about `M.carrier`: the steps are chained.
    exact (pow_apply_eq_iterate _ _ v).trans <|
      (congrArg (·^[orderOf g₀] v) (coe_periodicOperator K hd M a)).trans <|
        (hU v).trans (one_apply_eq_self v).symm

variable [Finite G]

open scoped ModuleCat.RestrictedAction in
/-- Galois descent data on a module over `L` with `a ^ e F ^ (d e) = 1`, where `e` is the order of
`G` and `τ a = a`. Here `g₀` generates `G` and acts on `L` as `τ ^ d`. The generator `g₀` acts on
the module by `a F ^ d`. -/
noncomputable def periodicDescentData : GaloisDescentData G K (MulEquiv.refl G) M where
  representation := Representation.ofForallMemZpowers hg
    (periodicOperator_pow_orderOf K hg hd hM (Function.iterate_fixed ha d))
  map_smul :=
    Representation.ofForallMemZpowers_apply_smul hg _ fun x v ↦ by
      -- `v` is in the restricted carrier, so the steps are chained.
      have hU := congrFun
        ((coe_periodicOperator K hd M a).trans (coe_periodicSemilinearMap hd M a).symm)
      have hS (m : M.carrier) : periodicSemilinearMap hd M a (x • m) =
          (g₀ • x) • periodicSemilinearMap hd M a m := by
        rw [map_smulₛₗ, MulSemiringAction.toRingHom_apply]
      exact (hU _).trans ((hS v).trans (congrArg ((g₀ • x) • ·) (hU v).symm))
  representation_frobenius g v := by
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg g))
    have hρ := Representation.ofForallMemZpowers_apply_gen_pow hg
      (periodicOperator_pow_orderOf K hg hd hM (Function.iterate_fixed ha d)) n
    -- The representation acts on the restricted carrier, `M.frobenius` on `M.carrier`.
    have hU : Function.Commute (periodicOperator K hd M a) M.frobenius := by
      rw [coe_periodicOperator]
      exact M.commute_smul_iterate_frobenius (by rwa [RingHom.coe_coe]) d
    exact (hρ _).trans ((hU.iterate_left n v).trans (congrArg M.frobenius (hρ v).symm))

/-- The representation of `periodicDescentData` is the one in which `g₀` acts by `a F ^ d`. -/
private theorem periodicDescentData_representation :
    (periodicDescentData K hg hd ha hM).representation =
      Representation.ofForallMemZpowers hg
        (periodicOperator_pow_orderOf K hg hd hM (Function.iterate_fixed ha d)) :=
  (rfl)

/-- In `periodicDescentData`, the generator `g₀` acts by `a F ^ d`. -/
@[simp]
theorem periodicDescentData_representation_gen (v : M.carrier) :
    (periodicDescentData K hg hd ha hM).representation g₀ v = (a • M.frobenius^[d]) v := by
  have hρ : (periodicDescentData K hg hd ha hM).representation g₀ = periodicOperator K hd M a := by
    rw [periodicDescentData_representation, Representation.ofForallMemZpowers_apply_gen]
  -- The representation acts on the restricted carrier, so the steps are chained.
  exact (LinearMap.congr_fun hρ v).trans (congrFun (coe_periodicOperator K hd M a) v)

end Scalar

variable [Finite G] {σ : K ≃+* K}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  {c : K} (hc : τ (algebraMap K L c) = algebraMap K L c)
  (hM : isPeriodic (τ : L →+* L) (algebraMap K L c ^ Nat.card G) (d * Nat.card G) M)

/-- If `τ` fixes the image of `c : K` in `L`, the module that descends from a module over `L` with
`c ^ e F ^ (d e) = 1` satisfies `c F ^ d = 1`. -/
theorem isPeriodic_descend :
    isPeriodic (σ : K →+* K) c d ((periodicDescentData K hg hd hc hM).descend h) := by
  -- The carrier of the descended module is the submodule of the invariants, by definition.
  refine isPeriodic_iff.2 fun x ↦ Subtype.ext ?_
  let D := periodicDescentData K hg hd hc hM
  -- The scalar `c` acts on the descended module as `algebraMap K L c` acts on `M`.
  have hs (y : (D.descend h).carrier) : (c • y).val = algebraMap K L c • (y.val : M.carrier) :=
    (Submodule.coe_smul c y).trans (ModuleCat.restrictScalars.smul_def (algebraMap K L) c y.val)
  have hF : Function.Semiconj (fun y : (D.descend h).carrier ↦ (y.val : M.carrier))
      (D.descend h).frobenius M.frobenius := D.descend_frobenius_val h
  have hU : (algebraMap K L c • M.frobenius^[d]) x.val = x.val :=
    (periodicDescentData_representation_gen K hg hd hc hM x.val).symm.trans
      ((Representation.mem_invariants _ _).1 x.property g₀)
  exact (hs _).trans <| (congrArg (algebraMap K L c • ·) (hF.iterate_right d x)).trans hU

end DescentData

section ExtendScalars

variable {σ : K →+* K} (h : (algebraMap K L).comp σ = (τ : L →+* L).comp (algebraMap K L)) {c : K}

include hd in
/-- On the scalar extension of a module with `c F ^ d = 1`, a group element `g₀` that acts on `L`
as `τ ^ d` acts by `c F ^ d`. -/
theorem GaloisDescentData.ofExtendScalars_representation_of_isPeriodic {γ : G ≃* G}
    (hτ : ∀ (g : G) (a : L), γ g • (τ : L →+* L) a = (τ : L →+* L) (g • a))
    {V : FrobeniusModuleCat σ} (hV : isPeriodic σ c d V)
    (v : ((extendScalars (algebraMap K L) h).obj V).carrier) :
    (GaloisDescentData.ofExtendScalars G γ h V hτ).representation g₀ v =
      (algebraMap K L c • ((extendScalars (algebraMap K L) h).obj V).frobenius^[d]) v := by
  let D := GaloisDescentData.ofExtendScalars G γ h V hτ
  let E := (extendScalars (algebraMap K L) h).obj V
  -- Both operators are semilinear for `g₀`, and they fix the generators `1 ⊗ m`.
  have hρ (m : V.carrier) :
      D.representation g₀ ((1 : L) ⊗ₜ[K,algebraMap K L] m) = (1 : L) ⊗ₜ[K,algebraMap K L] m :=
    (GaloisDescentData.ofExtendScalars_representation_tmul G γ h V hτ g₀ 1 m).trans <|
      congrArg (· ⊗ₜ[K,algebraMap K L] m) (smul_one g₀)
  have hF (m : V.carrier) : algebraMap K L c • E.frobenius^[d] ((1 : L) ⊗ₜ[K,algebraMap K L] m) =
      (1 : L) ⊗ₜ[K,algebraMap K L] m :=
    (smul_extendScalars_frobenius_iterate_tmul_one _ h V c d m).trans <|
      congrArg ((1 : L) ⊗ₜ[K,algebraMap K L] ·) (isPeriodic_iff.1 hV m)
  have hD : D.semilinearMap g₀ = periodicSemilinearMap hd E (algebraMap K L c) :=
    LinearMap.ext_on_range
      (ModuleCat.ExtendScalars.span_range_oneTmul (algebraMap K L) V.carrier) fun m ↦ by
        rw [ModuleCat.ExtendScalars.oneTmul_apply]
        exact (D.semilinearMap_apply g₀ _).trans <| (hρ m).trans <| (hF m).symm.trans
          (congrFun (coe_periodicSemilinearMap hd E (algebraMap K L c)) _).symm
  -- `D.representation` acts on the restricted carrier, so the steps are chained.
  exact (D.semilinearMap_apply g₀ v).symm.trans <| (LinearMap.congr_fun hD v).trans <|
    congrFun (coe_periodicSemilinearMap hd E (algebraMap K L c)) v

/-- A morphism between scalar extensions of modules with `c F ^ d = 1` is equivariant for the action
on the scalars, because it commutes with `c F ^ d`. -/
private theorem isEquivariant_of_isPeriodic
    {V W : FrobeniusModuleCat σ} (hV : isPeriodic σ c d V)
    (hW : isPeriodic σ c d W)
    (f : (extendScalars (algebraMap K L) h).obj V ⟶ (extendScalars (algebraMap K L) h).obj W) :
    (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V
      (refl_smul_apply hg hd)).IsEquivariant
      (GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h W (refl_smul_apply hg hd)) f := by
  let D := GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h V (refl_smul_apply hg hd)
  let E := GaloisDescentData.ofExtendScalars G (MulEquiv.refl G) h W (refl_smul_apply hg hd)
  have hg' : Subgroup.closure {g₀} = ⊤ :=
    (Subgroup.zpowers_eq_closure g₀).symm.trans ((Subgroup.eq_top_iff' _).2 hg)
  rw [GaloisDescentData.isEquivariant_iff]
  -- It is enough to test the generator `g₀`, which acts by `c F ^ d`. The representations act on
  -- the restricted carriers. There the restricted morphism is `f.hom.f`, by `hr`.
  have hr := ModuleCat.restrictScalars.map_apply (algebraMap K L) f.hom.f
  have hf := (Representation.isIntertwiningMap_iff_of_closure_eq_top D.representation
    E.representation hg'
    ((ModuleCat.restrictScalars (algebraMap K L)).map f.hom.f).hom).2 fun g hg₀ v ↦ by
      rw [Set.mem_singleton_iff.1 hg₀]
      exact (hr _).trans <|
        (congrArg f.hom.f (GaloisDescentData.ofExtendScalars_representation_of_isPeriodic hd h
          (refl_smul_apply hg hd) hV v)).trans <|
          (semiconj_smul_iterate_frobenius f (algebraMap K L c) d v).trans <|
            (GaloisDescentData.ofExtendScalars_representation_of_isPeriodic hd h
              (refl_smul_apply hg hd) hW (f.hom.f v)).symm.trans
              (congrArg (E.representation g₀) (hr v)).symm
  exact fun g v ↦ (congrArg (E.representation g) (hr v)).symm.trans <|
    (hf.isIntertwining g v).symm.trans (hr _)

end ExtendScalars

end CommRing

section Field

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L]
  {σ : K ≃+* K} {τ : L ≃+* L}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  {g₀ : G} (hg : ∀ g, g ∈ Subgroup.zpowers g₀) {d : ℕ} (hd : ∀ x : L, g₀ • x = τ^[d] x)
  {c : K} (hc : σ c = c)

include hg hc in
/-- **Change of the period.** Let `L/K` be a Galois extension of fields with cyclic Galois group of
order `e`, let `σ` and `τ` be compatible automorphisms of `K` and `L`, and let `τ ^ d` generate the
Galois group. If `σ c = c`, extension of scalars is an equivalence from the modules over `K` with
`c F ^ d = 1` to the modules over `L` with `c ^ e F ^ (d e) = 1`. -/
theorem isEquivalence_extendScalarsPeriodic :
    (extendScalarsPeriodic (algebraMap K L) h c
      (MulAction.iterate_mul_eq_id_of_smul_eq_iterate
        (f := (τ : L →+* L)) hd pow_card_eq_one')).IsEquivalence where
  -- The instance for `ObjectProperty.lift` does not apply here: the proof that the lift is well
  -- defined has the expected type only after unfolding the composite functor.
  faithful := Functor.Faithful.of_comp_iso <| ObjectProperty.liftCompιIso _
    ((isPeriodic (σ : K →+* K) c d).ι ⋙ extendScalars (algebraMap K L) h) _
  full :=
    ⟨fun {V W} f ↦ by
      let D := GaloisDescentCat.extendScalarsFunctor h (refl_smul_apply hg hd)
      have : D.IsEquivalence := by
        unfold D
        rw [← galoisDescentEquivalence_functor]
        infer_instance
      -- By `extendScalarsPeriodic_obj_obj` and `extendScalarsFunctor_obj_obj`, which hold by
      -- definition, `f.hom` is a morphism from `(D.obj V.obj).obj` to `(D.obj W.obj).obj`.
      let F : D.obj V.obj ⟶ D.obj W.obj :=
        ⟨f.hom, isEquivariant_of_isPeriodic hg hd h V.property W.property f.hom⟩
      refine ⟨ObjectProperty.homMk (D.preimage F), ObjectProperty.hom_ext _ ?_⟩
      exact (extendScalarsPeriodic_map_hom _ h c _ _).trans <|
        (GaloisDescentCat.extendScalarsFunctor_map_hom h (refl_smul_apply hg hd) _).symm.trans <|
          congrArg GaloisDescentCat.Hom.hom (D.map_preimage F)⟩
  essSurj :=
    ⟨fun M ↦ by
      have hτc : τ (algebraMap K L c) = algebraMap K L c := by
        simpa only [RingHom.comp_apply, RingHom.coe_coe, hc] using (RingHom.congr_fun h c).symm
      -- The isomorphism is one of the underlying modules, by `extendScalarsPeriodic_obj_obj`.
      exact ⟨⟨_, isPeriodic_descend hg hd h hτc M.property⟩,
        ⟨ObjectProperty.isoMk _ ((periodicDescentData K hg hd hτc M.property).descendIso h)⟩⟩⟩

end Field

end TauCeti.FrobeniusModuleCat
