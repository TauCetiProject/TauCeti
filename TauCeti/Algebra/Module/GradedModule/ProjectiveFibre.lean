/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.RingTheory.GradedAlgebra.PositivePart
public import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Module.Projective.Reduction.Lift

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

namespace TauCeti

variable {k A M Q : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup Q] [Module k Q]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- The augmentation fibre of a projective module is projective over the coefficient ring.
The fibre is specified by a surjective map with kernel the positive-degree action. -/
theorem projective_of_ker_eq_positivePart_smul_top [Module.Projective A M]
    (ε : A →ₐ[k] k) (q : M →ₗ[k] Q) (hsurj : Function.Surjective q)
    (hqker : LinearMap.ker q = positivePart 𝒜 • (⊤ : Submodule k M))
    (hε : ∀ a, a - algebraMap k A (ε a) ∈ positivePart 𝒜) : Module.Projective k Q := by
  have hεzero : ∀ a ∈ positivePart 𝒜, ε a = 0 := by
    intro a ha
    have hc : algebraMap k A (ε a) ∈ positivePart 𝒜 := by
      simpa only [sub_sub_cancel] using sub_mem ha (hε a)
    simpa using congrArg ε (algebraMap_eq_zero_of_mem_positivePart hc)
  let π : M →ₛₗ[(ε : A →+* k)] Q :=
    { toFun := fun x => q x
      map_add' := q.map_add
      map_smul' := fun a x => by
        rw [AlgHom.coe_toRingHom]
        exact q.map_smul_of_smul_top_le_ker _ hqker.ge (hε a) x }
  apply projective_of_reduction (f := π)
    (by simpa only [AlgHom.coe_toRingHom] using ε.augmentation_surjective) hsurj
  intro x
  constructor
  · intro hx
    have hx' : x ∈ positivePart 𝒜 • (⊤ : Submodule k M) :=
      hqker ▸ (LinearMap.mem_ker.mpr hx)
    have hle : positivePart 𝒜 • (⊤ : Submodule k M) ≤
        (RingHom.ker (ε : A →+* k) • (⊤ : Submodule A M)).restrictScalars k :=
      Submodule.smul_le.mpr fun a ha y _ => by
        rw [Submodule.restrictScalars_mem]
        refine Submodule.smul_mem_smul (RingHom.mem_ker.mpr ?_) Submodule.mem_top
        rw [AlgHom.coe_toRingHom]
        exact hεzero a ha
    exact hle hx'
  · intro hx
    exact π.map_eq_zero_of_mem_ker_smul_top hx

end TauCeti
