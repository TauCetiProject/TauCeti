/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.AttachedToBase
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

By Milnor's cell attachment theorem in CW form
(`TauCeti.IsMorse.exists_relCWComplex_sublevel_deformation`), attaching to `M_{c-ε}` one disc for
each critical point on the level, in its Morse chart, gives a finite relative CW complex `C` all
of whose cells are attached along the base, with the critical point as the centre of its cell,
onto which the upper sublevel deforms relative to `C`. So the pair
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

the sum running over the critical points `x` of `f` on the level `c` of Morse index at most `k`. -/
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
  obtain ⟨ε, hε, hεδ, C, _, _, hC, hcell, hfront, r, -, ⟨G⟩⟩ :=
    hf.exists_relCWComplex_sublevel_deformation hδ hcompact
  refine ⟨ε, hε, hεδ, fun k ↦ ?_⟩
  -- The upper sublevel deforms onto `C`, so `(p⁻¹(M_{c+ε}), p⁻¹(C))` is acyclic.
  have hacyclic (m : ℕ) : IsZero ((TopPair.ofInclusion (X := E) (preimage_mono (f := p) hC)
      ).singularHomology (ModuleCat.of R R) m) :=
    TopCat.isZero_singularHomology_preimage_of_homotopyRel hp hC G.symm (fun x ↦ (r x).property)
      (ModuleCat.of R R) m
  have hincl := TopTriple.isIso_singularHomologyMap_innerToTotal_of_isZero
    (TopTriple.ofInclusions (X := E) (preimage_mono (f := p) base_subset_complex)
      (preimage_mono (f := p) hC)) (ModuleCat.of R R) k (hacyclic k) (hacyclic (k + 1))
  -- The homology of `(p⁻¹(C), p⁻¹(M_{c-ε}))` splits over the cells, whose centres are the
  -- critical points.
  let eC m := (hcell m).choose
  have hcentre (x : ↥(criticalPoints I f ∩ f ⁻¹' {c})) :
      map (manifoldMorseIndex I f x) ((eC _).symm ⟨x, rfl⟩) 0 = (x : M) := by
    rw [(hcell _).choose_spec, Equiv.apply_symm_apply]
  refine ⟨(@asIso _ _ _ _ _ hincl).symm ≪≫
    TopCat.preimageComplexBasePairSingularHomologyIsoSigma hp R hfront k ≪≫
    (Sigma.whiskerEquiv (Equiv.subtypeEquiv ((Equiv.sigmaCongrRight eC).trans
        (Equiv.sigmaFiberEquiv fun x : ↥(criticalPoints I f ∩ f ⁻¹' {c}) ↦
          manifoldMorseIndex I f x)) fun c ↦ by
          rw [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply,
            (eC c.fst c.snd).property]).symm
      fun x ↦ eqToIso (congrArg (fun b : M ↦ ((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{u} R) (k - manifoldMorseIndex I f x)).obj (ModuleCat.of R R)).obj
          (_root_.TopCat.of (p ⁻¹' {b} : Set E))) (hcentre x))).symm⟩

end TauCeti
