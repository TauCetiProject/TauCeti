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
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.LinearMap.EqOn

/-!
# Diagonal scalar endomorphisms of an internal direct sum

Given an internal direct sum `hV : DirectSum.IsInternal V` of submodules `V : ι → Submodule R M`
over a commutative semiring `R`, every `t : ι → R` defines an endomorphism `hV.diagonalEnd t`
acting as `t i • ·` on `V i`, assembling into
`DirectSum.IsInternal.diagonalAlgHom hV : (ι → R) →ₐ[R] Module.End R M` whose commutant is
`Submodule.familyInvariant V`. For any semilinear `φ : M →ₛₗ[σ] β` along a continuous ring hom `σ`
into a topological module `β`, `t ↦ φ (hV.diagonalAlgHom t x)` is continuous, so sets cut out by
closed conditions on such images are closed.

## Main definitions and results

* `DirectSum.IsInternal.diagonalEnd`, `DirectSum.IsInternal.diagonalEnd_apply_of_mem`: the
  underlying diagonal endomorphism and its action on each summand `V i`.
* `DirectSum.IsInternal.diagonalAlgHom`, `DirectSum.IsInternal.diagonalAlgHom_apply_of_mem`,
  `DirectSum.IsInternal.diagonalAlgHom_single_one_mem`,
  `DirectSum.IsInternal.diagonalAlgHom_injective`: the diagonal algebra homomorphism, its action
  on summands, coordinate projections, and injectivity.
* `DirectSum.IsInternal.forall_commute_diagonalAlgHom_iff`: commutant is `familyInvariant V`.
* `DirectSum.IsInternal.continuous_map_diagonalAlgHom_apply`,
  `DirectSum.IsInternal.isClosed_setOf_forall_map_diagonalAlgHom_mem`: continuity of evaluation
  after a semilinear map and closedness of subsets cut out by closed target conditions.

## Provenance

Adapted from `New.Patching.BaseLevel.diagOp`, `formEnd_ext`, `systemAction`,
`isClosed_heckeAlgebra`, and `localOperators.commute_heckeAction` in
`src/Lib/GaloisRep/TaylorWiles.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Submodule

namespace DirectSum.IsInternal

section Algebra
variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  {V : ι → Submodule R M}

/-- The diagonal endomorphism of `M` acting as `t i • ·` on each summand `V i`. -/
noncomputable def diagonalEnd (hV : DirectSum.IsInternal V) (t : ι → R) : Module.End R M :=
  DirectSum.toModule R ι M (fun i ↦ t i • (V i).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hV).symm.toLinearMap

/-- On the summand `V i`, `hV.diagonalEnd t` acts as scalar multiplication by `t i`. -/
@[simp]
theorem diagonalEnd_apply_of_mem (hV : DirectSum.IsInternal V) (t : ι → R) {i : ι} {v : M}
    (hv : v ∈ V i) : hV.diagonalEnd t v = t i • v := by
  simp [diagonalEnd, hV.ofBijective_coeLinearMap_symm_of_mem hv]

/-- The `R`-algebra homomorphism `(ι → R) →ₐ[R] Module.End R M` acting as `t i • ·` on `V i`. -/
noncomputable def diagonalAlgHom (hV : DirectSum.IsInternal V) : (ι → R) →ₐ[R] Module.End R M where
  toFun := hV.diagonalEnd
  map_one' := LinearMap.ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.diagonalEnd_apply_of_mem _ hv]
  map_mul' s t := LinearMap.ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp only [mul_apply_eq_comp, Pi.mul_apply, hV.diagonalEnd_apply_of_mem _ hv,
      map_smul, mul_smul]
    exact smul_comm (s i) (t i) v
  map_zero' := LinearMap.ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.diagonalEnd_apply_of_mem _ hv]
  map_add' s t := LinearMap.ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.diagonalEnd_apply_of_mem _ hv, add_smul]
  commutes' r := LinearMap.ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ by
    simp [hV.diagonalEnd_apply_of_mem _ hv, Module.algebraMap_end_apply]

/-- On the summand `V i`, `hV.diagonalAlgHom t` acts as scalar multiplication by `t i`. -/
theorem diagonalAlgHom_apply_of_mem (hV : DirectSum.IsInternal V) (t : ι → R) {i : ι} {v : M}
    (hv : v ∈ V i) : hV.diagonalAlgHom t v = t i • v :=
  hV.diagonalEnd_apply_of_mem t hv

/-- The diagonal projection `hV.diagonalAlgHom (Pi.single i 1)` maps `M` into `V i`. -/
theorem diagonalAlgHom_single_one_mem (hV : DirectSum.IsInternal V) (i : ι) (x : M) :
    hV.diagonalAlgHom (Pi.single i 1) x ∈ V i := by
  induction x using hV.induction with
  | mem j y hy =>
    rw [hV.diagonalAlgHom_apply_of_mem _ hy]
    by_cases hji : j = i
    · subst hji; simpa using hy
    · simp [Pi.single_eq_of_ne hji]
  | zero => simp
  | add _ _ hy hz => simp [add_mem hy hz]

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
  refine ⟨fun h i v hv ↦ ?_, fun h t ↦
    LinearMap.ext_of_iSup_eq_top hV.submodule_iSup_eq_top fun i v hv ↦ ?_⟩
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
  induction x using hV.induction with
  | mem i y hy =>
    have hfun : (fun t : ι → R ↦ φ (hV.diagonalAlgHom t y)) = fun t ↦ σ (t i) • φ y :=
      funext fun t ↦ by rw [hV.diagonalAlgHom_apply_of_mem _ hy, map_smulₛₗ]
    rw [hfun]
    exact (hσ.comp (continuous_apply i)).smul continuous_const
  | zero => simpa using continuous_const
  | add _ _ hy hz => simp_rw [map_add]; exact hy.add hz

/-- For semilinear maps `φ a : M →ₛₗ[σ] β` along continuous `σ` and closed sets `C a ⊆ β`,
`{t | ∀ x ∈ S, ∀ a, φ a (hV.diagonalAlgHom t x) ∈ C a}` is closed in `ι → R`. -/
theorem isClosed_setOf_forall_map_diagonalAlgHom_mem (hV : DirectSum.IsInternal V)
    {σ : R →+* R'} (hσ : Continuous σ) {α : Type*} (φ : α → M →ₛₗ[σ] β)
    (C : α → Set β) (hC : ∀ a, IsClosed (C a)) (S : Set M) :
    IsClosed {t : ι → R | ∀ x ∈ S, ∀ a : α, φ a (hV.diagonalAlgHom t x) ∈ C a} := by
  have hset : {t : ι → R | ∀ x ∈ S, ∀ a : α, φ a (hV.diagonalAlgHom t x) ∈ C a} =
      ⋂ x ∈ S, ⋂ a : α, (fun t : ι → R ↦ φ a (hV.diagonalAlgHom t x)) ⁻¹' C a := by ext t; simp
  rw [hset]
  exact isClosed_biInter fun x _ ↦ isClosed_iInter fun a ↦
    (hC a).preimage (hV.continuous_map_diagonalAlgHom_apply hσ (φ a) x)
end Topology

end DirectSum.IsInternal
