/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.PositivePart
public import TauCeti.Algebra.Module.Projective.Reduction.Lift

/-!
# Projectivity of the fibre of a graded module

Let `A` be an augmented graded algebra over `k`, with augmentation removing its positive
part. A surjective `k`-linear map `q : M → Q` with kernel `A₊ M` exhibits `Q` as the
augmentation fibre of `M`. If `M` is projective over `A`, then `Q` is projective over `k`.
No projectivity over `k` is required of `A` or `M`, and no boundedness or finite generation
is needed. This supplies the projective fibre used to extend graded projective modules
from their augmentation fibres.

The scalar compatibility of `q` follows from its kernel, rather than being additional data.
The projectivity statement reuses `TauCeti.projective_of_reduction` after identifying
the positive-degree action with the action of the augmentation ideal.
-/

public section

namespace LinearMap

variable {k A M Q : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup Q] [Module k Q]

/-- A map with kernel `A₊ M` intertwines the `A`-action with the augmentation when the
augmentation removes the positive-degree part. -/
theorem map_smul_of_ker_eq_positive_smul_top (q : M →ₗ[k] Q)
    (𝒜 : ℤ → Submodule k A) (ε : A →ₐ[k] k)
    (hqker : ker q = TauCeti.positivePart 𝒜 • (⊤ : Submodule k M))
    (hε : ∀ a, a - algebraMap k A (ε a) ∈ TauCeti.positivePart 𝒜) (a : A) (x : M) :
    q (a • x) = ε a • q x := by
  have h : (a - algebraMap k A (ε a)) • x ∈ ker q :=
    hqker ▸ Submodule.smul_mem_smul (hε a) Submodule.mem_top
  simpa [mem_ker, sub_smul, sub_eq_zero] using h

end LinearMap

namespace TauCeti

variable {k A M Q : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup Q] [Module k Q]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- The augmentation fibre of a projective module is projective over the coefficient ring.
The fibre is specified by a surjective map with kernel the positive-degree action. -/
theorem projective_of_ker_eq_positive_smul_top [Module.Projective A M]
    (ε : A →ₐ[k] k) (q : M →ₗ[k] Q) (hsurj : Function.Surjective q)
    (hqker : LinearMap.ker q = positivePart 𝒜 • (⊤ : Submodule k M))
    (hε : ∀ a, a - algebraMap k A (ε a) ∈ positivePart 𝒜) : Module.Projective k Q := by
  have hεzero : ∀ a ∈ positivePart 𝒜, ε a = 0 := by
    intro a ha
    have hc : algebraMap k A (ε a) ∈ positivePart 𝒜 := by
      simpa only [sub_sub_cancel] using sub_mem ha (hε a)
    have hzero := (mem_positivePart_iff.mp hc) 0 le_rfl
    rw [DirectSum.decompose_of_mem_same 𝒜 (by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem (𝒜 0) _ (SetLike.one_mem_graded 𝒜))] at hzero
    simpa using congrArg ε hzero
  let π : M →ₛₗ[ε.toRingHom] Q :=
    { toFun := fun x => q x
      map_add' := q.map_add
      map_smul' := q.map_smul_of_ker_eq_positive_smul_top 𝒜 ε hqker hε }
  apply projective_of_reduction (f := π)
    (fun c => ⟨algebraMap k A c, by simp⟩) hsurj
  intro x
  constructor
  · intro hx
    have hx' : x ∈ positivePart 𝒜 • (⊤ : Submodule k M) :=
      hqker ▸ (LinearMap.mem_ker.mpr hx)
    refine Submodule.smul_induction_on hx' (fun a ha y _ => ?_)
      (fun y z hy hz => add_mem hy hz)
    exact Submodule.smul_mem_smul (hεzero a ha) Submodule.mem_top
  · intro hx
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_)
      (fun y z hy hz => by simp only [map_add, hy, hz, add_zero])
    rw [π.map_smulₛₗ, RingHom.mem_ker.mp ha, zero_smul]

end TauCeti
