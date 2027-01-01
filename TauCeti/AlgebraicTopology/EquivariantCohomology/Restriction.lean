/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EquivariantCohomology.Torus.Borel
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Associated.Map

/-!
# Restriction in the equivariant cohomology of torus spaces

Let `j : A → M` be a continuous equivariant map of spaces with an action of the torus
`T = (S¹)^ι`, and let `k` be a field. Suppose that the homology of `A` is finite-dimensional, and
that every class of `A` is the restriction of a class of `ET ×_T M` along `v ↦ [p, j v]`. This
holds, for instance, if `M` is equivariantly formal and `H^*(M; k) → H^*(A; k)` is surjective. Then
`H_T^*(M; k) → H_T^*(A; k)` is surjective. Indeed the lifts to `ET ×_T M` of a basis of
`H^*(A; k)` restrict to Leray–Hirsch classes of `ET ×_T A`, and the restriction map is linear over
the cohomology of the base. The Leray–Hirsch theorem is applied at a finite stage of the Borel
construction, whose base is compact.

Together with `TauCeti.shortExact_singularCohomology_borelPair`, this splits the equivariant
exact sequences of pairs of invariant subsets.

## Main results

* `TauCeti.EquivariantCohomology.surjective_singularCohomologyMap_borelConstruction_totalSpaceMap`:
  the criterion for surjectivity of restriction in the equivariant cohomology of torus spaces.

## References

* A. Borel et al., *Seminar on transformation groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Metric
open TauCeti.AssociatedBundle TauCeti.ComplexProjectiveSpace

universe u

namespace TauCeti.EquivariantCohomology

variable {ι : Type u} [Finite ι]
  {M : Type u} [TopologicalSpace M] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  {A : Type u} [TopologicalSpace A] [MulAction (ι → sphere (0 : ℂ) 1) A]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) A]
  {k : Type u} [Field k] {m : ℕ}
  (hA : ∀ d ≤ m, Module.Finite k
    (((singularHomologyFunctor (ModuleCat.{u} k) d).obj (ModuleCat.of k k)).obj (TopCat.of A)))
  (p : TotalSpace (ι → sphere (0 : ℂ) 1) (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)))

include hA

/-- **Restriction to an equivariant subspace is surjective when its classes extend.** Let
`j : A → M` be a continuous equivariant map of torus spaces, and let `k` be a field over which the
homology of `A` is finite-dimensional in degrees up to `m`. If every class of `A` of degree at most
`m` is the restriction along `v ↦ [p, j v]` of a class of `ET ×_T M`, then
`H_T^m(M; k) → H_T^m(A; k)` is surjective. For instance this holds when `M` is equivariantly formal
and `H^*(M; k) → H^*(A; k)` is surjective. -/
theorem surjective_singularCohomologyMap_borelConstruction_totalSpaceMap
    (j : A →[ι → sphere (0 : ℂ) 1] M)
    (hj : Continuous j)
    (h : ∀ d ≤ m, Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) (TopCat.ofHom
        ((fiberInclusion (ι → sphere (0 : ℂ) 1) M p).comp ⟨j, hj⟩)) d)) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom
        ⟨totalSpaceMap (P := MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) j,
          continuous_totalSpaceMap j hj⟩) m) := by
  -- Compare with the stage `n = m`, whose base is compact.
  obtain ⟨x⟩ : Nonempty (ι → sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :=
    ⟨fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let J := TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι m)) j,
    continuous_totalSpaceMap j hj⟩
  have hstage : Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) J m) := by
    refine AssociatedBundle.surjective_singularCohomologyMap_totalSpaceMap hA
      ((MapFiber.totalSpaceHomeomorph (ι → sphere (0 : ℂ) 1) (torusModelProj ι m)).symm x) j hj
      fun d hd ↦ ?_
    have hd' := h d hd
    rw [TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp,
      singularCohomologyMap_fiberInclusion_eq_comp d p x, Category.assoc] at hd'
    rw [← torusBorelFiberInclusion_eq_fiberInclusion, TopCat.ofHom_comp,
      TopCat.singularCohomologyMap_comp]
    exact Function.Surjective.of_comp hd'
  have hnat : J ≫ TopCat.ofHom (torusBorelToMilnor ι m M) =
      TopCat.ofHom (torusBorelToMilnor ι m A) ≫ TopCat.ofHom
        ⟨totalSpaceMap (P := MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) j,
          continuous_totalSpaceMap j hj⟩ :=
    TopCat.ext fun z ↦ torusBorelToMilnor_totalSpaceMap j z
  have hM := isIso_singularCohomologyMap_torusBorelToMilnor ι M k k (ModuleCat.of k k)
    (n := m) (m := m) (by omega)
  have hA' := isIso_singularCohomologyMap_torusBorelToMilnor ι A k k (ModuleCat.of k k)
    (n := m) (m := m) (by omega)
  have key := congrArg (fun f ↦ TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) f m) hnat
  simp only [TopCat.singularCohomologyMap_comp] at key
  rw [← ModuleCat.epi_iff_surjective] at hstage ⊢
  rw [← epi_comp_iff_of_isIso _ (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k k) (TopCat.ofHom (torusBorelToMilnor ι m A)) m), ← key]
  infer_instance

end TauCeti.EquivariantCohomology
