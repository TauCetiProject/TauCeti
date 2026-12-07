/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.Basic
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Topology

/-!
# Continuity of componentwise torsion read in a topological field

Let `f : A →+* Q` be a ring homomorphism from a topological ring into a reduced Artinian ring, and
`g : Q →+* K` a ring homomorphism into a topological field, such as the embedding
`TauCeti.NovikovSeries.splitFractionReduction` of the total ring of fractions of a Novikov ring
into a product of Novikov fields followed by evaluation at one component. Read through `g`, the
componentwise torsion `HomologicalComplex.componentwiseReidemeisterTorsion` is continuous when
`g ∘ f` is continuous and the limiting base change has a nonvanishing square-minor chart
(`HomologicalComplex.tendsto_map_componentwiseReidemeisterTorsion`), and so is the componentwise
torsion of based two-periodic complexes
(`HomologicalComplex.tendsto_map_componentwiseParityTorsion`).
This is the continuity of torsion over a topological field
(`HomologicalComplex.tendsto_reidemeisterTorsion_of_det_torsionMinor_ne_zero`) applied to the
coordinate base change along `g ∘ f`, which computes the image under `g` of the componentwise
torsion (`HomologicalComplex.map_componentwiseReidemeisterTorsion`).

## Main results

* `HomologicalComplex.tendsto_map_componentwiseReidemeisterTorsion`,
  `HomologicalComplex.tendsto_map_componentwiseParityTorsion`: continuity of the componentwise
  torsion read in a topological field, on a nonvanishing square-minor chart.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2.1, Lemma 2.8 (cutoff continuity of torsion, which these results serve).
-/

public section

open CategoryTheory Module Filter Topology

namespace HomologicalComplex

variable {A : Type*} [CommRing A] [TopologicalSpace A] {Q : Type*} [CommRing Q] [IsArtinianRing Q]
  [IsReduced Q] {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [T1Space K] [ContinuousInv₀ K] {f : A →+* Q} {g : Q →+* K} {α : Type*} {l : Filter α}

/-- **Continuity of the componentwise torsion read in a topological field.** Let `g : Q →+* K` be
a ring homomorphism into a topological field such that `g ∘ f : A → K` is continuous, for
instance the embedding of a total ring of fractions into a product of Novikov fields followed by
a coordinate evaluation. If the matrices of the differentials of bounded based complexes over `A`
converge, and the limiting coordinate base change along `g ∘ f` has a nonvanishing square-minor
chart, then the images under `g` of the componentwise torsions converge to the image of the
limiting one. Components on which the limiting complex is not acyclic are not covered: there the
torsion need not be continuous. -/
theorem tendsto_map_componentwiseReidemeisterTorsion (hgf : Continuous (g.comp f))
    {n q p : ℤ → ℕ} {hn : ∀ i, n i = q i + p i} {hpq : ∀ j, p (j + 1) = q j}
    {C : α → ChainComplex (ModuleCat A) ℤ} {C₀ : ChainComplex (ModuleCat A) ℤ}
    {c : ∀ a i, Basis (Fin (n i)) A ((C a).X i)} {c₀ : ∀ i, Basis (Fin (n i)) A (C₀.X i)}
    (hfin : {i | n i ≠ 0}.Finite)
    (hd : ∀ j r k, Tendsto
      (fun a ↦ LinearMap.toMatrix (c a (j + 1)) (c a j) ((C a).d (j + 1) j).hom r k)
      l (𝓝 (LinearMap.toMatrix (c₀ (j + 1)) (c₀ j) (C₀.d (j + 1) j).hom r k)))
    (hA : ∀ j, (torsionMinor (C₀.matrixBaseChangeBasis c₀ (g.comp f)) hn hpq j).det ≠ 0) :
    Tendsto (fun a ↦ g ((C a).componentwiseReidemeisterTorsion (c a) f)) l
      (𝓝 (g (C₀.componentwiseReidemeisterTorsion c₀ f))) := by
  simp only [map_componentwiseReidemeisterTorsion,
    componentwiseReidemeisterTorsion_eq_reidemeisterTorsion_matrixBaseChange]
  refine tendsto_reidemeisterTorsion_of_det_torsionMinor_ne_zero hfin (fun j r k ↦ ?_) hA
  simp only [toMatrix_matrixBaseChange_d, Matrix.map_apply]
  exact (hgf.tendsto _).comp (hd j r k)

/-- **Continuity of the componentwise torsion of two-periodic complexes read in a topological
field.** Let `g : Q →+* K` be a ring homomorphism into a topological field such that
`g ∘ f : A → K` is continuous. If the matrices of the two differentials of based two-periodic
complexes over `A` converge, and the limiting coordinate base change along `g ∘ f` has a
nonvanishing square-minor chart, then the images under `g` of the componentwise torsions converge
to the image of the limiting one. -/
theorem tendsto_map_componentwiseParityTorsion (hgf : Continuous (g.comp f))
    {n q p : ZMod 2 → ℕ} {hn : ∀ i, n i = q i + p i} {hpq : ∀ i, p (i + 1) = q i}
    {C : α → HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
    {C₀ : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))}
    {c : ∀ a i, Basis (Fin (n i)) A ((C a).X i)} {c₀ : ∀ i, Basis (Fin (n i)) A (C₀.X i)}
    (hd : ∀ i r k, Tendsto
      (fun a ↦ LinearMap.toMatrix (c a (i + 1)) (c a i) ((C a).d (i + 1) i).hom r k)
      l (𝓝 (LinearMap.toMatrix (c₀ (i + 1)) (c₀ i) (C₀.d (i + 1) i).hom r k)))
    (hA : ∀ i, (parityTorsionMinor (C₀.matrixBaseChangeBasis c₀ (g.comp f)) hn hpq i).det ≠ 0) :
    Tendsto (fun a ↦ g ((C a).componentwiseParityTorsion (c a) f)) l
      (𝓝 (g (C₀.componentwiseParityTorsion c₀ f))) := by
  simp only [map_componentwiseParityTorsion,
    componentwiseParityTorsion_eq_parityTorsion_matrixBaseChange]
  refine tendsto_parityTorsion_of_det_parityTorsionMinor_ne_zero (fun i r k ↦ ?_) hA
  simp only [toMatrix_matrixBaseChange_d, Matrix.map_apply]
  exact (hgf.tendsto _).comp (hd i r k)

end HomologicalComplex
