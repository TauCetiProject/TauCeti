/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.AttachedToBase
public import TauCeti.Geometry.Manifold.Morse.Cell.Attachment
public import TauCeti.Geometry.Manifold.Morse.RelCWComplex

/-!
# The homology of a Serre fibration across a critical level of a Morse function

Let `f` be a Morse function on a manifold `M`, `c` a value with a compact band
`f⁻¹[c - δ, c + δ]`, and `p : E ⟶ M` a Serre fibration. For a small width `ε > 0`, the relative
homology of the part of `E` over the upper sublevel `M_{c+ε} = {f ≤ c + ε}`, modulo the part over
the lower sublevel `M_{c-ε}`, is the sum over the critical points `x` on the level `c` of the
homology of the fibres `p⁻¹(x)`, each shifted by the Morse index:

`Hₖ(p⁻¹(M_{c+ε}), p⁻¹(M_{c-ε}); R) ≅ ⨁_{ind x ≤ k} Hₖ₋ind x(p⁻¹(x); R)`

(`TauCeti.IsMorse.exists_singularHomology_preimageSublevelPair_iso_sigma`). For the
identity fibration this is `TauCeti.IsMorse.exists_singularHomology_sublevelPair_iso_sigma`.

These groups are the first page of the spectral sequence of the filtration of `E` by the preimages
of the sublevels of `f`. Comparing that page with the index filtration of the DG Morse complex
with coefficients in the chains on the fibre is the Morse-theoretic route to the fibration theorem
of Barraud, Damian, Humilière and Oancea, which identifies the DG Morse homology of the base with
the homology of the total space.

The proof attaches to `M_{c-ε}` one disc for each critical point on the level, in its Morse
chart, to form a finite relative CW complex `C` all of whose cells are attached along the base
(`TauCeti.morseRelCWComplex`), with the critical point as the centre of its cell. The upper
sublevel deforms onto `C` relative to `C`
(`TauCeti.IsMorse.exists_sublevel_union_cells_deformation`), so the pair
`(p⁻¹(M_{c+ε}), p⁻¹(C))` has no relative homology
(`TauCeti.TopCat.isZero_singularHomology_preimage_of_homotopyRel`), and the homology of
`(p⁻¹(C), p⁻¹(M_{c-ε}))` splits over the cells
(`TauCeti.TopCat.preimageComplexBasePairSingularHomologyIsoSigma`).

## Main results

* `TauCeti.IsMorse.exists_singularHomology_preimageSublevelPair_iso_sigma`: the relative
  homology of a Serre fibration across a critical level is the sum of the homology of the fibres
  over the critical points, shifted by their indices.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (the fibration theorem).
-/

public section

noncomputable section

open CategoryTheory Function Limits Metric Set Topology Topology.RelCWComplex
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {F H : Type*} {M : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ F]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {c δ : ℝ}

variable {E : _root_.TopCat.{u}} {p : E ⟶ _root_.TopCat.of M}

variable (p f) in
/-- The pair `(p⁻¹(M_b), p⁻¹(M_a))` of the parts of `E` over the sublevels `M_b = {f ≤ b}` and
`M_a = {f ≤ a}`, for `a ≤ b`. -/
abbrev preimageSublevelPair {a b : ℝ} (hab : a ≤ b) : TopPair.{u} :=
  TopPair.ofInclusion (X := E) (preimage_mono (f := p) (sublevel_mono f hab))

/-- **The homology of a Serre fibration across a critical level of a Morse function.** Let `f` be
a Morse function, `c` a value with a compact band `f⁻¹[c - δ, c + δ]`, and `p : E ⟶ M` a Serre
fibration. For some `0 < ε ≤ δ` and every degree `k`,

`Hₖ(p⁻¹(M_{c+ε}), p⁻¹(M_{c-ε}); R) ≅ ⨁_{ind x ≤ k} Hₖ₋ind x(p⁻¹(x); R)`,

the sum running over the critical points `x` of `f` on the level `c` of Morse index at most `k`.
The summand of `x` is the image of the part of `E` over the cell of `x` in its Morse chart. -/
theorem IsMorse.exists_singularHomology_preimageSublevelPair_iso_sigma
    (hf : IsMorse I f) (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ)))
    (hp : TopCat.serreFibrations p) (R : Type u) [Ring R] :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧ ∀ k : ℕ,
      Nonempty ((preimageSublevelPair f p (a := c - ε) (b := c + ε) (by linarith)).singularHomology
          (ModuleCat.of R R) k ≅
        ∐ fun x : {x : ↥(criticalPoints I f ∩ f ⁻¹' {c}) // manifoldMorseIndex I f x ≤ k} ↦
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R)
            (k - manifoldMorseIndex I f x)).obj (ModuleCat.of R R)).obj
              (_root_.TopCat.of (p ⁻¹' {(x : M)} : Set E))) := by
  obtain ⟨ε, hε, hεδ, ψ, hψ, hψp, h⟩ := hf.exists_sublevel_union_cells_deformation hδ hcompact
  have : Finite ↥(criticalPoints I f ∩ f ⁻¹' {c}) :=
    (hf.finite_criticalPoints_inter_level hδ.le hcompact).to_subtype
  obtain ⟨r, -, ⟨G⟩⟩ := h ε hε le_rfl
  refine ⟨ε, hε, hεδ, fun k ↦ ?_⟩
  -- The lower sublevel with the cells of the critical points attached.
  have hball (x : ↥(criticalPoints I f ∩ f ⁻¹' {c})) : closedBall 0 √ε ⊆ (ψ x).target :=
    (closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))).trans (hψp x).2.2.1
  let φ := fun x ↦ (ψ x).toOpenPartialHomeomorph
  let := morseRelCWComplex hf.contMDiff.continuous φ hψ (fun x ↦ manifoldMorseIndex I f x)
    (fun _ ↦ manifoldMorseIndex_le_finrank) hε hball fun x ↦ (hψp x).2.2.2
  have := finite_morseRelCWComplex hf.contMDiff.continuous φ hψ
    (fun x ↦ manifoldMorseIndex I f x) (fun _ ↦ manifoldMorseIndex_le_finrank) hε hball
    fun x ↦ (hψp x).2.2.2
  have hCε := sublevel_union_cells_subset_sublevel φ (fun _ ↦ manifoldMorseIndex_le_finrank) hε
    hball fun x ↦ (hψp x).2.2.2
  -- The upper sublevel deforms onto `C`, so `(p⁻¹(M_{c+ε}), p⁻¹(C))` is acyclic.
  have hacyclic (m : ℕ) : IsZero ((TopPair.ofInclusion (X := E) (preimage_mono (f := p) hCε)
      ).singularHomology (ModuleCat.of R R) m) :=
    TopCat.isZero_singularHomology_preimage_of_homotopyRel hp hCε (G.symm.cast rfl rfl)
      (fun x ↦ (r x).property.2) (ModuleCat.of R R) m
  have hincl := TopTriple.isIso_singularHomologyMap_innerToTotal_of_isZero
    (TopTriple.ofInclusions (X := E) (preimage_mono (f := p) base_subset_complex)
      (preimage_mono (f := p) hCε)) (ModuleCat.of R R) k (hacyclic k) (hacyclic (k + 1))
  -- The homology of `(p⁻¹(C), p⁻¹(M_{c-ε}))` splits over the cells, whose centres are the
  -- critical points.
  let eC := morseRelCWComplexCellEquiv hf.contMDiff.continuous φ hψ
    (fun x ↦ manifoldMorseIndex I f x) (fun _ ↦ manifoldMorseIndex_le_finrank) hε hball
    fun x ↦ (hψp x).2.2.2
  have hcentre (x : ↥(criticalPoints I f ∩ f ⁻¹' {c})) :
      map (manifoldMorseIndex I f x) ((eC _).symm ⟨x, rfl⟩) 0 = (x : M) := by
    -- The cell of `x` is that of its chart `ψ x`, whose centre `(ψ x)⁻¹ 0` is `x`.
    refine (map_morseRelCWComplex_zero hf.contMDiff.continuous φ hψ _ _ hε hball _ _ _).trans ?_
    simp only [eC, Equiv.apply_symm_apply]
    exact (congrArg (ψ x).toOpenPartialHomeomorph.symm (hψp x).2.1.symm).trans
      ((ψ x).toOpenPartialHomeomorph.left_inv (hψp x).1)
  refine ⟨(@asIso _ _ _ _ _ hincl).symm ≪≫
    TopCat.preimageComplexBasePairSingularHomologyIsoSigma hp R
      (cellFrontier_morseRelCWComplex_subset _ φ hψ _ _ hε hball _) k ≪≫
    (Sigma.whiskerEquiv (Equiv.subtypeEquiv ((Equiv.sigmaCongrRight eC).trans
        (Equiv.sigmaFiberEquiv fun x : ↥(criticalPoints I f ∩ f ⁻¹' {c}) ↦
          manifoldMorseIndex I f x)) fun c ↦ by
          rw [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply,
            (eC c.fst c.snd).property]).symm
      fun x ↦ eqToIso (congrArg (fun b : M ↦ ((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{u} R) (k - manifoldMorseIndex I f x)).obj (ModuleCat.of R R)).obj
          (_root_.TopCat.of (p ⁻¹' {b} : Set E))) (hcentre x))).symm⟩

end TauCeti
