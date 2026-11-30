/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
import TauCeti.CategoryTheory.Linear.Int
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-!
# Codimension-one homology of a closed oriented manifold

For a closed oriented manifold, capping with its fundamental class identifies first cohomology
with codimension-one homology
(`TauCeti.HomologicalOrientation.bijective_singularCapAddHom_fundamentalClass`).
If first integral homology vanishes, then first cohomology vanishes for every abelian coefficient
group by `TopCat.isZero_singularCohomology_succ_of_projective_homology`.

For a simply connected manifold,
`TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace` supplies the orientation and
`TauCeti.isZero_singularHomologyFunctor_ulift_of_subsingleton_homotopyGroup` gives the vanishing
of first integral homology. The manifold and coefficients live in universe zero. In the simply
connected case the chart model may live in any universe.

## References

* A. Hatcher, *Algebraic Topology*, Theorems 3.2 and 3.30.
-/

public section

open AlgebraicTopology CategoryTheory Limits Module

namespace TauCeti

/-- On a closed oriented manifold with vanishing first integral homology, codimension-one
homology vanishes with every abelian coefficient group. -/
theorem HomologicalOrientation.isZero_singularHomology_codim_one_of_isZero
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {q : ℕ} (o : HomologicalOrientation M E (q + 1)) (hd : finrank ℝ E = q + 1)
    (L : ModuleCat ℤ) (h₁ : IsZero (((singularHomologyFunctor (ModuleCat ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) :
    IsZero (((singularHomologyFunctor (ModuleCat ℤ) q).obj L).obj (TopCat.of M)) := by
  have hc := (TopCat.of M).isZero_singularCohomology_succ_of_projective_homology
    (ModuleCat.of ℤ (ULift.{0} ℤ)) L 0 h₁
  rw [ModuleCat.isZero_iff_subsingleton]
  refine @Function.Surjective.subsingleton _ _ _ ?_
    (o.bijective_singularCapAddHom_fundamentalClass hd L 1 q (Nat.add_comm ..)).2
  -- The two cohomology constructions use the module and preadditive ℤ-linear structures.
  convert ModuleCat.subsingleton_of_isZero hc using 2
  congr 1
  exact Subsingleton.elim _ _

/-- The codimension-one singular homology of a closed simply connected manifold without
boundary vanishes with abelian coefficients. Both the manifold and coefficient group live in
universe zero. -/
theorem isZero_singularHomology_codim_one_of_simplyConnectedSpace
    {M : Type} {E : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    {q : ℕ} (hd : finrank ℝ E = q + 1) (L : ModuleCat ℤ) :
    IsZero (((singularHomologyFunctor (ModuleCat ℤ) q).obj L).obj (TopCat.of M)) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let F := Fin (q + 1) → ℝ
  have hF : finrank ℝ F = q + 1 := by simp [F]
  let : ChartedSpace F M := ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := E) M (hd.trans hF.symm)
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := M) hF
  have h₁ := isZero_singularHomologyFunctor_ulift_of_subsingleton_homotopyGroup
    (X := TopCat.of M) (fun _ ↦ subsingleton_homotopyGroup_of_lt_two x) ℤ one_ne_zero
    (by decide : 1 < 2)
  exact o.isZero_singularHomology_codim_one_of_isZero hF L h₁

end TauCeti
