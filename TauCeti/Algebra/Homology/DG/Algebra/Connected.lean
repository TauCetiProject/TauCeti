/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology
import TauCeti.Algebra.GradedFunLike
import TauCeti.Algebra.Homology.DG.Module.Right.Defs

/-!
# Cohomological connectedness of differential graded algebras

The connectedness condition for Sullivan models is that the unit induce an isomorphism
`R ≃ₐ[R] H⁰(A)`, not that every degree-zero cochain be a scalar. For instance, polynomial
forms on the interval have nonconstant functions in degree zero.

* `TauCeti.IsDGAlgebra.IsCohomologicallyConnected` uses the degree-zero part of the native
  cohomology algebra, without imposing any support or commutativity condition on `A`.
* `TauCeti.IsDGAlgebra.isCohomologicallyConnected_iff_forall_cycles`: connectedness means that
  every degree-zero cycle is cohomologous to a unique scalar.
* `TauCeti.IsDGAlgebra.isCohomologicallyConnected_iff_of_le_ker`: if the differential vanishes
  on `A⁻¹`, connectedness means that every degree-zero cycle is itself a unique scalar.
* `TauCeti.DGAlgHom.isCohomologicallyConnected_iff_of_bijective_cohomologyMap` gives invariance
  under quasi-isomorphisms. In fact only the map on degree-zero cohomology matters.

## References

* J. W. Morgan, *The algebraic topology of smooth algebraic varieties*, §5.
-/

public section

namespace TauCeti

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {d : A →ₗ[R] A} {dB : B →ₗ[R] B}

namespace IsDGAlgebra

/-- A DG algebra is **cohomologically connected** if its scalar map `R → H⁰(A)` is bijective. -/
def IsCohomologicallyConnected (h : IsDGAlgebra 𝒜 d) : Prop :=
  Function.Bijective (algebraMap R (h.cohomologyGrading 0))

theorem isCohomologicallyConnected_def (h : IsDGAlgebra 𝒜 d) :
    h.IsCohomologicallyConnected ↔ Function.Bijective (algebraMap R (h.cohomologyGrading 0)) :=
  Iff.rfl

/-- The canonical identification of the ground ring with degree-zero cohomology. -/
noncomputable def IsCohomologicallyConnected.algEquiv {h : IsDGAlgebra 𝒜 d}
    (hc : h.IsCohomologicallyConnected) : R ≃ₐ[R] h.cohomologyGrading 0 :=
  AlgEquiv.ofBijective (Algebra.ofId R _) (h.isCohomologicallyConnected_def.mp hc)

/-- The underlying function of the canonical equivalence is the scalar map into `H⁰(A)`. -/
@[simp]
theorem IsCohomologicallyConnected.coe_algEquiv {h : IsDGAlgebra 𝒜 d}
    (hc : h.IsCohomologicallyConnected) : ⇑hc.algEquiv = algebraMap R (h.cohomologyGrading 0) :=
  funext hc.algEquiv.commutes

/-- A module identification of `H⁰(A)` with the ground ring suffices: the unit then gives
an algebra identification, regardless of which linear equivalence was supplied. -/
theorem isCohomologicallyConnected_iff_nonempty_linearEquiv (h : IsDGAlgebra 𝒜 d) :
    h.IsCohomologicallyConnected ↔ Nonempty (R ≃ₗ[R] h.cohomologyGrading 0) :=
  ⟨fun hc ↦ ⟨hc.algEquiv.toLinearEquiv⟩, fun ⟨e⟩ ↦
    h.isCohomologicallyConnected_def.mpr (bijective_algebraMap_of_linearEquiv e)⟩

/-- Connectedness means that each degree-zero cycle is cohomologous to a unique scalar.
Uniqueness is for the scalar, not for a primitive of the difference. -/
theorem isCohomologicallyConnected_iff_forall_cycles (h : IsDGAlgebra 𝒜 d) :
    h.IsCohomologicallyConnected ↔
      ∀ a ∈ 𝒜 0, d a = 0 → ∃! r : R, algebraMap R A r - a ∈ LinearMap.range d := by
  rw [h.isCohomologicallyConnected_def, Function.bijective_iff_existsUnique]
  simp only [Subtype.forall, Subtype.ext_iff, SetLike.GradeZero.coe_algebraMap]
  constructor
  · intro H a ha hd
    let z : h.cycles := ⟨a, h.mem_cycles.mpr hd⟩
    exact (existsUnique_congr fun r ↦ h.algebraMap_eq_quotientMk_iff r z).mp
      (H _ (h.mem_cohomologyGrading.mpr ⟨z, ha, rfl⟩))
  · intro H c hc
    obtain ⟨z, hz, rfl⟩ := h.mem_cohomologyGrading.mp hc
    exact (existsUnique_congr fun r ↦ h.algebraMap_eq_quotientMk_iff r z).mpr
      (H z hz (h.mem_cycles.mp z.property))

/-- If the differential vanishes on `A⁻¹`, connectedness says exactly that every closed element
of `A⁰` is a unique scalar. This applies in particular to nonnegatively graded DG algebras. -/
theorem isCohomologicallyConnected_iff_of_le_ker (h : IsDGAlgebra 𝒜 d)
    (hneg : 𝒜 (-1) ≤ LinearMap.ker d) :
    h.IsCohomologicallyConnected ↔
      ∀ a ∈ 𝒜 0, d a = 0 → ∃! r : R, algebraMap R A r = a := by
  rw [h.isCohomologicallyConnected_iff_forall_cycles]
  refine forall_congr' fun a ↦ forall_congr' fun ha ↦ forall_congr' fun _ ↦
    existsUnique_congr fun r ↦ ?_
  constructor
  · intro hb
    obtain ⟨y, hy, he⟩ := h.isDGRightModule.exists_mem_and_map_eq_of_mem_range
      (Submodule.sub_mem _ (SetLike.algebraMap_mem_graded 𝒜 r) ha) hb
    exact sub_eq_zero.mp (he.symm.trans (LinearMap.mem_ker.mp (hneg (by simpa using hy))))
  · intro hr
    rw [hr, sub_self]
    exact zero_mem _

/-- If the differential vanishes on `A⁻¹` and the scalar map identifies `R` with `A⁰`,
then the DG algebra is cohomologically connected. -/
theorem isCohomologicallyConnected_of_bijective_algebraMap (h : IsDGAlgebra 𝒜 d)
    (hneg : 𝒜 (-1) ≤ LinearMap.ker d) (h0 : Function.Bijective (algebraMap R (𝒜 0))) :
    h.IsCohomologicallyConnected := by
  refine (h.isCohomologicallyConnected_iff_of_le_ker hneg).mpr fun a ha _ ↦ ?_
  simpa only [Subtype.ext_iff, SetLike.GradeZero.coe_algebraMap] using h0.existsUnique ⟨a, ha⟩

/-- For the zero differential, connectedness reduces to the scalar map onto `A⁰` being
bijective. -/
theorem isCohomologicallyConnected_zero_iff (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] :
    (isDGAlgebra_zero 𝒜).IsCohomologicallyConnected ↔ Function.Bijective (algebraMap R (𝒜 0)) := by
  refine ⟨fun hc ↦ ?_, isCohomologicallyConnected_of_bijective_algebraMap _ (by simp)⟩
  rw [isCohomologicallyConnected_iff_of_le_ker _ (by simp)] at hc
  simpa [Function.bijective_iff_existsUnique, Subtype.forall, Subtype.ext_iff] using hc

/-- The base ring, concentrated in degree zero, is cohomologically connected. -/
@[simp]
theorem isCohomologicallyConnected_trivialGrading (R : Type*) [CommRing R] :
    (isDGAlgebra_trivialGrading R).IsCohomologicallyConnected := by
  apply isCohomologicallyConnected_of_bijective_algebraMap _ (by simp)
  simp [Function.bijective_iff_existsUnique, Subtype.ext_iff]

end IsDGAlgebra

namespace DGAlgHom

variable {hA : IsDGAlgebra 𝒜 d} {hB : IsDGAlgebra ℬ dB}

/-- A DG map inducing a bijection on `H⁰` preserves and reflects cohomological connectedness. -/
theorem isCohomologicallyConnected_iff_of_bijOn (f : DGAlgHom hA hB)
    (hf : Set.BijOn f.cohomologyMap (hA.cohomologyGrading 0) (hB.cohomologyGrading 0)) :
    hA.IsCohomologicallyConnected ↔ hB.IsCohomologicallyConnected := by
  rw [hA.isCohomologicallyConnected_def, hB.isCohomologicallyConnected_def,
    ← hf.bijective.of_comp_iff' (algebraMap R (hA.cohomologyGrading 0))]
  refine iff_of_eq (congrArg Function.Bijective ?_)
  funext r
  apply Subtype.ext
  simp only [Function.comp_apply, Set.MapsTo.val_restrict_apply, SetLike.GradeZero.coe_algebraMap,
    GradedAlgHom.commutes]

/-- Quasi-isomorphic DG algebras have the same cohomological connectedness condition. -/
theorem isCohomologicallyConnected_iff_of_bijective_cohomologyMap (f : DGAlgHom hA hB)
    (hf : Function.Bijective f.cohomologyMap) :
    hA.IsCohomologicallyConnected ↔ hB.IsCohomologicallyConnected := by
  apply f.isCohomologicallyConnected_iff_of_bijOn
  exact (Equiv.ofBijective _ hf).bijOn fun _ ↦ Graded.map_mem_iff_of_injective _ hf.injective

end DGAlgHom

end TauCeti
