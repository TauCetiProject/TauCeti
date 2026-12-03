/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.LinearAlgebra.End.FamilyInvariant
import Mathlib.Topology.Algebra.Monoid

/-!
# Diagonal scalar endomorphisms of an internal direct sum

Given an internal direct sum `hV : DirectSum.IsInternal V` of submodules `V : ι → Submodule R M`
over a commutative semiring `R`, every `t : ι → R` defines an endomorphism acting as `t i • ·` on
`V i`, giving `DirectSum.IsInternal.diagonalAlgHom hV : (ι → R) →ₐ[R] Module.End R M` whose
commutant is `Submodule.familyInvariant V`. An independent family `V` restricts to an internal
direct sum on any `W ≤ ⨆ i, V i ⊓ W`, and evaluation of `hV.diagonalAlgHom t x` is continuous in
`t : ι → R`, so sets cut out by closed target conditions are closed.

## Main definitions and results

* `iSupIndep.isInternal_comap_subtype`: restricts an independent family to `W ≤ ⨆ i, V i ⊓ W`.
* `DirectSum.IsInternal.end_ext`: endomorphisms agreeing on every summand `V i` are equal.
* `DirectSum.IsInternal.diagonalAlgHom`, `DirectSum.IsInternal.diagonalAlgHom_apply_of_mem`,
  `DirectSum.IsInternal.diagonalAlgHom_single_one_mem`,
  `DirectSum.IsInternal.diagonalAlgHom_injective`: the diagonal algebra homomorphism, its action
  on summands, coordinate projections, and injectivity.
* `DirectSum.IsInternal.forall_commute_diagonalAlgHom_iff`: commutant is `familyInvariant V`.
* `DirectSum.IsInternal.continuous_map_diagonalAlgHom_apply`,
  `DirectSum.IsInternal.isClosed_setOf_forall_map_diagonalAlgHom_mem`: continuity of evaluation and
  closedness of subsets cut out by closed target conditions.

## Provenance

Adapted from `New.Patching.BaseLevel.diagOp`, `formEnd_ext`, `systemAction`,
`isClosed_heckeAlgebra`, and `localOperators.commute_heckeAction` in
`src/Lib/GaloisRep/TaylorWiles.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Submodule

section SubmoduleRestriction
variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [DecidableEq ι]

/-- An independent family `V` restricts to an internal direct sum on any `W ≤ ⨆ i, V i ⊓ W`. -/
theorem iSupIndep.isInternal_comap_subtype {V : ι → Submodule R M} (hV : iSupIndep V)
    {W : Submodule R M} (hW : W ≤ ⨆ i, V i ⊓ W) :
    DirectSum.IsInternal fun i ↦ (V i).comap W.subtype := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.mpr fun i ↦ disjoint_iff.mpr (le_antisymm (fun x hx ↦ ?_) bot_le), ?_⟩
  · have hle : (⨆ j ≠ i, (V j).comap W.subtype).map W.subtype ≤ ⨆ j ≠ i, V j := by
      simp only [Submodule.map_iSup, iSup_le_iff]
      exact fun j hj ↦ le_iSup₂_of_le j hj (Submodule.map_comap_le W.subtype (V j))
    have hmap : (x : M) ∈ V i ⊓ ⨆ j ≠ i, V j := ⟨hx.left, hle ⟨x, hx.right, rfl⟩⟩
    rw [(iSupIndep_def.mp hV i).eq_bot] at hmap; exact Subtype.ext hmap
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    have hle : ⨆ i, V i ⊓ W ≤ (⨆ i, (V i).comap W.subtype).map W.subtype := by
      rw [Submodule.map_iSup]
      exact iSup_mono fun i y hy ↦ ⟨⟨y, hy.right⟩, hy.left, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle (hW x.property)
    rwa [← Subtype.ext hyx]
end SubmoduleRestriction

namespace DirectSum.IsInternal

section Algebra
variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  {V : ι → Submodule R M}

/-- Two endomorphisms of `M` are equal if they agree on every summand of an internal direct sum. -/
theorem end_ext (hV : DirectSum.IsInternal V) {f g : Module.End R M}
    (h : ∀ i, ∀ v ∈ V i, f v = g v) : f = g :=
  LinearMap.ext fun x ↦ by
    induction (hV.submodule_iSup_eq_top.symm ▸ trivial : x ∈ ⨆ i, V i)
      using Submodule.iSup_induction' with
    | mem i y hy => exact h i y hy
    | zero => simp
    | add _ _ _ _ hy hz => simp [hy, hz]

/-- The `R`-algebra homomorphism `(ι → R) →ₐ[R] Module.End R M` acting as `t i • ·` on `V i`. -/
noncomputable def diagonalAlgHom (hV : DirectSum.IsInternal V) : (ι → R) →ₐ[R] Module.End R M :=
  let e : (⨁ i, V i) ≃ₗ[R] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV
  have he_symm {i : ι} {v : M} (hv : v ∈ V i) :
      e.symm v = DirectSum.lof R ι (fun j ↦ V j) i ⟨v, hv⟩ :=
    e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of V i ⟨v, hv⟩).symm
  { toFun t := DirectSum.toModule R ι M (fun i ↦ t i • (V i).subtype) ∘ₗ e.symm.toLinearMap
    map_one' := hV.end_ext fun i v hv ↦ by simp [he_symm hv]
    map_mul' := fun s t ↦ hV.end_ext fun i v hv ↦ by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        mul_apply_eq_comp, Pi.mul_apply, he_symm hv, DirectSum.toModule_lof,
        LinearMap.smul_apply, Submodule.coe_subtype, map_smul, mul_smul]
      exact smul_comm (s i) (t i) v
    map_zero' := hV.end_ext fun i v hv ↦ by simp [he_symm hv]
    map_add' := fun s t ↦ hV.end_ext fun i v hv ↦ by simp [he_symm hv, add_smul]
    commutes' := fun r ↦ hV.end_ext fun i v hv ↦ by simp [he_symm hv, Module.algebraMap_end_apply] }

/-- On the summand `V i`, `hV.diagonalAlgHom t` acts as scalar multiplication by `t i`. -/
theorem diagonalAlgHom_apply_of_mem (hV : DirectSum.IsInternal V) (t : ι → R) {i : ι} {v : M}
    (hv : v ∈ V i) : hV.diagonalAlgHom t v = t i • v := by
  have he : (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV).symm v =
      DirectSum.lof R ι (fun j ↦ V j) i ⟨v, hv⟩ :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV).symm_apply_eq.mpr
      (DirectSum.coeLinearMap_of V i ⟨v, hv⟩).symm
  simp [diagonalAlgHom, he]

/-- The diagonal projection `hV.diagonalAlgHom (Pi.single i 1)` maps `M` into `V i`. -/
theorem diagonalAlgHom_single_one_mem (hV : DirectSum.IsInternal V) (i : ι) (x : M) :
    hV.diagonalAlgHom (Pi.single i 1) x ∈ V i := by
  induction (hV.submodule_iSup_eq_top.symm ▸ trivial : x ∈ ⨆ j, V j)
    using Submodule.iSup_induction' with
  | mem j y hy =>
    rw [hV.diagonalAlgHom_apply_of_mem _ hy]
    by_cases hji : j = i
    · subst hji; simpa using hy
    · simp [Pi.single_eq_of_ne hji]
  | zero => simp
  | add _ _ _ _ hy hz => simp [add_mem hy hz]

/-- If no two distinct scalars agree on any summand `V i`, then `hV.diagonalAlgHom` is injective. -/
theorem diagonalAlgHom_injective (hV : DirectSum.IsInternal V)
    (h_faith : ∀ i, ∀ r s : R, (∀ v ∈ V i, r • v = s • v) → r = s) :
    Function.Injective hV.diagonalAlgHom := fun s t hst ↦
  funext fun i ↦ h_faith i (s i) (t i) fun v hv ↦ by
    simpa [hV.diagonalAlgHom_apply_of_mem _ hv] using LinearMap.congr_fun hst v

/-- An endomorphism commutes with every diagonal operator iff it lies in
`Submodule.familyInvariant V`. -/
theorem forall_commute_diagonalAlgHom_iff (hV : DirectSum.IsInternal V) (f : Module.End R M) :
    (∀ t : ι → R, Commute (hV.diagonalAlgHom t) f) ↔ f ∈ Submodule.familyInvariant V := by
  rw [Submodule.mem_familyInvariant]
  refine ⟨fun h i v hv ↦ ?_, fun h t ↦ hV.end_ext fun i v hv ↦ ?_⟩
  · have hproj : hV.diagonalAlgHom (Pi.single i 1) (f v) = f v := by
      simpa [mul_apply_eq_comp, hV.diagonalAlgHom_apply_of_mem _ hv] using
        LinearMap.congr_fun (h (Pi.single i 1)).eq v
    exact hproj ▸ hV.diagonalAlgHom_single_one_mem i (f v)
  · simp [mul_apply_eq_comp, hV.diagonalAlgHom_apply_of_mem _ hv,
      hV.diagonalAlgHom_apply_of_mem _ (h i v hv), map_smul]
end Algebra

section Topology
variable {R R' M β ι : Type*} [CommSemiring R] [Semiring R']
  [AddCommMonoid M] [Module R M] [AddCommMonoid β] [Module R' β]
  [TopologicalSpace R] [TopologicalSpace R'] [TopologicalSpace β]
  [ContinuousAdd β] [ContinuousSMul R' β] {V : ι → Submodule R M} [DecidableEq ι]

/-- For `x : M` and `φ : M →ₛₗ[σ] β` along a continuous `σ : R →+* R'`, the map
`t ↦ φ (hV.diagonalAlgHom t x)` is continuous on `ι → R`. -/
theorem continuous_map_diagonalAlgHom_apply (hV : DirectSum.IsInternal V)
    {σ : R →+* R'} (hσ : Continuous σ) (φ : M →ₛₗ[σ] β) (x : M) :
    Continuous fun t : ι → R ↦ φ (hV.diagonalAlgHom t x) := by
  induction (hV.submodule_iSup_eq_top.symm ▸ trivial : x ∈ ⨆ i, V i)
    using Submodule.iSup_induction' with
  | mem i y hy =>
    have hfun : (fun t : ι → R ↦ φ (hV.diagonalAlgHom t y)) = fun t ↦ σ (t i) • φ y :=
      funext fun t ↦ by rw [hV.diagonalAlgHom_apply_of_mem _ hy, map_smulₛₗ]
    exact hfun ▸ (hσ.comp (continuous_apply i)).smul continuous_const
  | zero => simpa using continuous_const
  | add _ _ _ _ hy hz => simp_rw [map_add]; exact hy.add hz

/-- For semilinear maps `φ a : M →ₛₗ[σ] β` along continuous `σ` and closed sets `C a ⊆ β`,
`{t | ∀ x ∈ S, ∀ a, φ a (hV.diagonalAlgHom t x) ∈ C a}` is closed in `ι → R`. -/
theorem isClosed_setOf_forall_map_diagonalAlgHom_mem (hV : DirectSum.IsInternal V)
    {σ : R →+* R'} (hσ : Continuous σ) {α : Type*} (φ : α → M →ₛₗ[σ] β)
    (C : α → Set β) (hC : ∀ a, IsClosed (C a)) (S : Set M) :
    IsClosed {t : ι → R | ∀ x ∈ S, ∀ a : α, φ a (hV.diagonalAlgHom t x) ∈ C a} := by
  have hset : {t : ι → R | ∀ x ∈ S, ∀ a : α, φ a (hV.diagonalAlgHom t x) ∈ C a} =
      ⋂ x ∈ S, ⋂ a : α, (fun t : ι → R ↦ φ a (hV.diagonalAlgHom t x)) ⁻¹' C a := by ext t; simp
  exact hset ▸ isClosed_biInter fun x _ ↦ isClosed_iInter fun a ↦
    (hC a).preimage (hV.continuous_map_diagonalAlgHom_apply hσ (φ a) x)
end Topology

end DirectSum.IsInternal
