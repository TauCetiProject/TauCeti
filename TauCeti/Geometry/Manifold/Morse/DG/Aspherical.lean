/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Aspherical
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Count
import TauCeti.Geometry.Manifold.Morse.DG.DegreeZero
import TauCeti.Geometry.Manifold.Morse.DG.SignedMorseComplex

/-!
# The fibration comparison of the DG Morse complex over an aspherical space

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient, `θ : M → Y` a map sending every critical point to `y₀`, and `m` the
Barraud–Cornea cocycle of a twisting chain system, over the chains `C_*(Ω_{y₀} Y)` on the Moore
loops at `y₀`. Brown's theorem makes the Morse fibration comparison of a map `p : Z → Y` a
quasi-isomorphism, when the end points of its Moore-path replacement lie in a CW complex `W ⊆ Y`
containing the path component of `y₀`, as soon as the path-loop fibration has the homology of a
point (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq`).
When a critical point `q` lies below all the others, this reduces to a statement about the DG
Morse complex with coefficients in the loop chains themselves: its cycles whose coefficient at `q`
has augmentation zero are boundaries (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_augmentation`).

When `Y` is aspherical, `π_(n + 2)(Y, y₀) = 0` for every `n`, the loop chains are quasi-isomorphic
to the group ring `R[π₁(Y, y₀)]` through the degree-zero truncation, and so is the DG Morse complex
with coefficients in the loop chains to the twisted complex over the group ring of the truncated
cocycle (in the namespace `TauCeti.TwistingCocycle`,
`exists_twistedDifferential_eq_of_map_loopChainToGroupAlgebraDGAlgHom`).
That complex is the module of functions from the critical points to `R[π₁(Y, y₀)]` with the
differential `(D v) y = Σ_x v x * T (m x y)`, where `T` is the truncation; the entries
`T (m x y)` vanish unless `ind x - ind y = 1`, since the truncation kills the chains of positive
dimension. So over an
aspherical space the path-loop hypothesis, and with it the fibration theorem, reduce to the
statement that the cycles of this complex over the group ring whose coefficient at `q` has
augmentation zero are boundaries (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_groupAlgebra`). For a
closed aspherical manifold `Y = M` and `θ` homotopic to the identity and sending every critical
point to `y₀`, that statement is the acyclicity, away from the minimum, of the Morse complex of the
contractible universal cover; it is not proved here.

The two hypotheses at `q` hold for the Morse index and the mod-two chain systems as soon as `q` is
the only critical point of index `0`: then every critical point of index `1` has two trajectories
to `q`, so with coefficients in which `2 = 0` and every trajectory weighted `1` the entries `m x q`
have augmentation zero, and the Latour cell of `q` is a point, whose fundamental chains have unit
augmentation. So with the Morse index as grading, coefficients in which `2 = 0`, and chain systems
giving every trajectory into `q` the coefficient `1` and the cell of `q` a fundamental chain, the
fibration comparison over an aspherical space is a quasi-isomorphism as soon as the twisted complex
over the group ring is acyclic away from `q` (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_unique_index_zero`).

Over an arbitrary commutative ring, the same holds with the orientation signs of the trajectories
in place of `1`, as for the oriented fundamental chains of the trajectory spaces: the two
trajectories from a critical point of index `1` to `q` carry opposite signs, so the integral Morse
boundary never reaches `q` and the entries `m x q` again have augmentation zero (in the namespace
`TauCeti.IsAdaptedPseudoGradient`,
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_trajectorySign`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_groupAlgebra`: over an
  aspherical space, the path-loop hypothesis of the Morse Brown model from the twisted complex
  over the group ring.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_groupAlgebra`: over an
  aspherical space, the Morse fibration comparison of a map whose Moore-path replacement ends in a
  CW complex containing the path component of `y₀` is a quasi-isomorphism, given a critical point
  `q` of minimal index whose Latour cell carries a chain of unit augmentation and at which every
  entry of the cocycle has augmentation zero, as soon as the twisted complex over the group ring is
  acyclic away from `q`.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_unique_index_zero`:
  the same with the Morse index as grading and coefficients in which `2 = 0`, when `q` is the only
  critical point of index `0`, every trajectory into `q` has the coefficient `1` and the cell of `q`
  carries a fundamental chain; only the acyclicity of the twisted complex over the group ring
  remains as a hypothesis.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_trajectorySign`: the
  same over every commutative ring, when every trajectory into `q` has its orientation sign as
  coefficient.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

section PathLoop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type u} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

/-- **The path-loop hypothesis of the Morse Brown model over an aspherical space, from the group
ring.** Suppose that `π_(n + 2)(Y, y₀)` vanishes for every `n`. Let `q` be a critical point with
`ind q < ind x` for every other critical point `x`, whose Latour cell carries a chain of unit
augmentation, and suppose that every entry `m x q` of the Barraud–Cornea cocycle ending at `q` has
augmentation zero. If every cycle `v` of the twisted complex over `R[π₁(Y, y₀)]` of the truncated
cocycle whose coefficient at `q` has augmentation zero is a boundary, then the augmentation
`u ↦ ε(g(u))` of the evaluated Latour cells is a quasi-isomorphism from the DG Morse complex with
coefficients in the loop chains onto the ground ring. This is the hypothesis `hε` of
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. -/
theorem exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_groupAlgebra
    (hY : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y y₀)) {q : criticalPoints 𝓘(ℝ, E) f}
    (hq : ∀ x, x ≠ q → ind q < ind x)
    (hm : ∀ x, loopChainAugmentation Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x q) = 0)
    (hΓ : IsUnit (NormalizedCubicalChain.augment _ R (Γ.chain q 0)))
    (hres : ∀ v : criticalPoints 𝓘(ℝ, E) f → MonoidAlgebra R (FundamentalGroup Y y₀),
      twistedDifferential
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
            (loopChainToGroupAlgebraDGAlgHom Y y₀ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y y₀))) 0 v = 0 →
        MonoidAlgebra.augmentation R (FundamentalGroup Y y₀) (v q) = 0 →
        ∃ w, twistedDifferential
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
            (loopChainToGroupAlgebraDGAlgHom Y y₀ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y y₀))) 0 w = v)
    (u : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R)
    (w : Bimodule (loopChainAugmentation Y y₀ R).toGradedAlgHom.toAlgHom)
    (hu : rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
      (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
      (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0)
    (hw : Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
        (pathFromChainAugmentationHom Y y₀ K R ∘
          Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u =
      (loopChainAugmentation Y y₀ R).bimoduleDifferential w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u' +
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w := by
  set m := hX.barraudCorneaCocycle hf hdense hθ hc S
  set φ := loopChainToGroupAlgebraDGAlgHom Y y₀ R
  refine hX.exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_augmentation h hf
    hc hdense hθ K Γ hq hm hΓ (fun v hv hεv ↦ ?_) u w hu hw
  -- The truncation of a cycle whose coefficient at `q` has augmentation zero is such a cycle of
  -- the twisted complex over the group ring, hence a boundary there.
  obtain ⟨v', hv'⟩ := hres (φ ∘ v)
    (by rw [TwistingCocycle.twistedDifferential_map_comp, hv]; exact funext fun _ ↦ map_zero φ)
    (by rw [Function.comp_apply, loopChainToGroupAlgebraDGAlgHom_apply,
      augmentation_loopChainToGroupAlgebra, hεv])
  exact m.exists_twistedDifferential_eq_of_map_loopChainToGroupAlgebraDGAlgHom R hY hv
    (hv'.trans (funext fun x ↦ loopChainToGroupAlgebraDGAlgHom_apply (v x)))

end PathLoop

section Brown

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] [T2Space Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S) {W : Set Y} [CWComplex W]

/-- **Brown's theorem for the Morse fibration comparison over an aspherical space.** Suppose that
`π_(n + 2)(Y, y₀)` vanishes for every `n`, that `q` is a critical point with `ind q < ind x` for
every other critical point `x`, whose Latour cell carries a chain of unit augmentation, that every
entry `m x q` of the Barraud–Cornea cocycle ending at `q` has augmentation zero, and that every
cycle of the twisted complex over `R[π₁(Y, y₀)]` of the truncated cocycle whose coefficient at `q`
has augmentation zero is a boundary. Let `W ⊆ Y` be a CW complex containing the path component of
`y₀`, with Moore paths `τ` from `y₀` to the centres of its cells, and `p : Z → Y` a map whose
Moore-path replacement has its end points in `W`. Then the Morse fibration comparison of `p` is a
quasi-isomorphism: every relative cycle `(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a relative
boundary `(D u', Ψ u' + ∂ w')`. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_groupAlgebra
    (hY : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y y₀)) {q : criticalPoints 𝓘(ℝ, E) f}
    (hq : ∀ x, x ≠ q → ind q < ind x)
    (hm : ∀ x, loopChainAugmentation Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x q) = 0)
    (hΓ : IsUnit (NormalizedCubicalChain.augment _ R (Γ.chain q 0)))
    (hres : ∀ v : criticalPoints 𝓘(ℝ, E) f → MonoidAlgebra R (FundamentalGroup Y y₀),
      twistedDifferential
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
            (loopChainToGroupAlgebraDGAlgHom Y y₀ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y y₀))) 0 v = 0 →
        MonoidAlgebra.augmentation R (FundamentalGroup Y y₀) (v q) = 0 →
        ∃ w, twistedDifferential
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
            (loopChainToGroupAlgebraDGAlgHom Y y₀ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y y₀))) 0 w = v)
    (τ : ∀ (n : ℕ) (j : cell W n), MoorePathBetween Y y₀ (map n j 0)) (hW : pathComponent y₀ ⊆ W)
    {Z : Type} [TopologicalSpace Z] {p : C(Z, Y)}
    (hpW : range (MooreReplacement.endpoint p) ⊆ W)
    (u : criticalPoints 𝓘(ℝ, E) f →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R)
    (w : cubicalChainModule (MooreReplacement p) K R)
    (hu : (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
        (MooreLoopSpace Y y₀) R) u = 0)
    (hw : hX.morseFibrationComparison h hf hc hdense hθ K Γ p u =
      cubicalChainModuleDifferential (MooreReplacement p) K R w) :
    ∃ u' w', (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
          (MooreLoopSpace Y y₀) R) u' = u ∧
      hX.morseFibrationComparison h hf hc hdense hθ K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w :=
  hX.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq h hf hc hdense hθ K Γ
    (hX.exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_groupAlgebra h hf hc
      hdense hθ K Γ hY hq hm hΓ hres) τ hW hpW u w hu hw

end Brown


section UniqueMinimum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] [T2Space Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S) {W : Set Y} [CWComplex W]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] in
/-- If the Morse index of a critical point `q` is smaller than that of every other critical point,
then every critical point of index `0` is `q`. -/
private theorem eq_of_manifoldMorseIndex_eq_zero {q : criticalPoints 𝓘(ℝ, E) f}
    (hq : ∀ x, x ≠ q → manifoldMorseIndex 𝓘(ℝ, E) f q < manifoldMorseIndex 𝓘(ℝ, E) f x)
    (y : M) (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0) (hy0 : manifoldMorseIndex 𝓘(ℝ, E) f y = 0) :
    y = q := by
  by_contra hyq
  have := hq ⟨y, mem_criticalPoints_iff_mfderiv_eq_zero.2 hy⟩ fun h ↦ hyq (congrArg Subtype.val h)
  rw [hy0] at this
  omega

/-- **Brown's theorem for the Morse fibration comparison over an aspherical space, at a unique
minimum and modulo two.** Suppose that `π_(n + 2)(Y, y₀)` vanishes for every `n`, that the index of
the twisting chain system `S` is the Morse index, that `2 = 0` in `R`, and that `q` is a critical
point with `ind q < ind x` for every other critical point `x`, so that `q` is the only critical
point of index `0`. Let the chain of `S` give every trajectory into `q` from a critical point of
index `1` the coefficient `1`, and let the chain of the Latour cell of `q` in `Γ` represent a
fundamental class `μ` of the cell relative to its boundary, as the mod-two representing chain
systems do. If every cycle of the twisted complex over `R[π₁(Y, y₀)]` of the truncated cocycle whose
coefficient at `q` has augmentation zero is a boundary, then for every map `p : Z → Y` whose
Moore-path replacement has its end points in a CW complex `W ⊆ Y` containing the path component of
`y₀`, the Morse fibration comparison of `p` is a quasi-isomorphism: every relative cycle `(u, w)`,
with `D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_unique_index_zero
    (hY : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y y₀)) {q : criticalPoints 𝓘(ℝ, E) f}
    (hq : ∀ x, x ≠ q → ind q < ind x) (hind : ∀ x, ind x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    (h2 : (2 : R) = 0)
    (hS : ∀ x : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 →
      ∀ w, NormalizedCubicalChain.zeroEquiv _ R (S.chain x q 0) w = 1)
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c q))
      (hX.morseLatourCellBoundary c q)).cubicalChainComplex R).homology 0}
    (hμ : IsFundamentalClassRel μ) (hΓ : IsRepresentingChain (Γ.chain q) μ)
    (hres : ∀ v : criticalPoints 𝓘(ℝ, E) f → MonoidAlgebra R (FundamentalGroup Y y₀),
      twistedDifferential
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
            (loopChainToGroupAlgebraDGAlgHom Y y₀ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y y₀))) 0 v = 0 →
        MonoidAlgebra.augmentation R (FundamentalGroup Y y₀) (v q) = 0 →
        ∃ w, twistedDifferential
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
            (loopChainToGroupAlgebraDGAlgHom Y y₀ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y y₀))) 0 w = v)
    (τ : ∀ (n : ℕ) (j : cell W n), MoorePathBetween Y y₀ (map n j 0)) (hW : pathComponent y₀ ⊆ W)
    {Z : Type} [TopologicalSpace Z] {p : C(Z, Y)}
    (hpW : range (MooreReplacement.endpoint p) ⊆ W)
    (u : criticalPoints 𝓘(ℝ, E) f →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R)
    (w : cubicalChainModule (MooreReplacement p) K R)
    (hu : (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
        (MooreLoopSpace Y y₀) R) u = 0)
    (hw : hX.morseFibrationComparison h hf hc hdense hθ K Γ p u =
      cubicalChainModuleDifferential (MooreReplacement p) K R w) :
    ∃ u' w', (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
          (MooreLoopSpace Y y₀) R) u' = u ∧
      hX.morseFibrationComparison h hf hc hdense hθ K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w := by
  -- Every critical point other than `q` has positive index, so `q` is the only one of index `0`.
  have huniq := eq_of_manifoldMorseIndex_eq_zero fun x hx ↦ by
    have := hq x hx
    rw [hind, hind] at this
    exact_mod_cast this
  exact hX.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_groupAlgebra h
    hf hc hdense hθ K Γ hY hq
    (h.loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero hf hdense hθ hc
      hind h2 S huniq hS)
    (h.isUnit_augment_of_isFundamentalClassRel_morseLatourCell hf hc
      (manifoldMorseIndex_eq_zero_of_unique_index_zero (hf.contMDiff.of_le (by simp)) huniq) hμ hΓ)
    hres τ hW hpW u w hu hw

end UniqueMinimum

section UniqueMinimumSigned

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type} [TopologicalSpace Y] [T2Space Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) R}
  (𝔬 : MorseOrientation f X)
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S) {W : Set Y} [CWComplex W]

/-- **Brown's theorem for the Morse fibration comparison over an aspherical space, at a unique
minimum and with signs.** Suppose that `π_(n + 2)(Y, y₀)` vanishes for every `n`, that the
twisting chain system `S`, with coefficients in any commutative ring `R`, is graded by the Morse
index, and that `q` is a critical point of smaller Morse index than every other, so that `q` is the
only critical point of index `0`. Let the chain of `S` give every trajectory into `q` from a
critical point of index `1` its sign for the orientations `𝔬` of the unstable manifolds, as the
oriented fundamental chains of the trajectory spaces do, and let the chain of the Latour cell of
`q` in `Γ` represent a fundamental class `μ` of the cell relative to its boundary. If every cycle of
the twisted complex over `R[π₁(Y, y₀)]` of the truncated cocycle whose coefficient at `q` has
augmentation zero is a boundary, then for every map `p : Z → Y` whose Moore-path replacement has
its end points in a CW complex `W ⊆ Y` containing the path component of `y₀`, the Morse fibration
comparison of `p` is a quasi-isomorphism: every relative cycle `(u, w)`, with `D u = 0` and
`Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. This is the integral form of
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_unique_index_zero`,
which weights every trajectory into `q` with `1` and needs `2 = 0` in `R`. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_trajectorySign
    (hY : ∀ n : ℕ, Subsingleton (π_ (n + 2) Y y₀)) {q : criticalPoints 𝓘(ℝ, E) f}
    (hq : ∀ x, x ≠ q → manifoldMorseIndex 𝓘(ℝ, E) f q < manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hS : ∀ (x : criticalPoints 𝓘(ℝ, E) f)
      (hxq : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
      (w : hX.morseBrokenTrajectorySpace c x q),
      NormalizedCubicalChain.zeroEquiv _ R (S.chain x q 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart q) (𝔬.orientation x) (𝔬.orientation q) hxq
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x q) hxq w))
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c q))
      (hX.morseLatourCellBoundary c q)).cubicalChainComplex R).homology 0}
    (hμ : IsFundamentalClassRel μ) (hΓ : IsRepresentingChain (Γ.chain q) μ)
    (hres : ∀ v : criticalPoints 𝓘(ℝ, E) f → MonoidAlgebra R (FundamentalGroup Y y₀),
      twistedDifferential
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
            (loopChainToGroupAlgebraDGAlgHom Y y₀ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y y₀))) 0 v = 0 →
        MonoidAlgebra.augmentation R (FundamentalGroup Y y₀) (v q) = 0 →
        ∃ w, twistedDifferential
          ((hX.barraudCorneaCocycle hf hdense hθ hc S).map
            (loopChainToGroupAlgebraDGAlgHom Y y₀ R)).m
          (trivialGrading R (MonoidAlgebra R (FundamentalGroup Y y₀))) 0 w = v)
    (τ : ∀ (n : ℕ) (j : cell W n), MoorePathBetween Y y₀ (map n j 0)) (hW : pathComponent y₀ ⊆ W)
    {Z : Type} [TopologicalSpace Z] {p : C(Z, Y)}
    (hpW : range (MooreReplacement.endpoint p) ⊆ W)
    (u : criticalPoints 𝓘(ℝ, E) f →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R)
    (w : cubicalChainModule (MooreReplacement p) K R)
    (hu : (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
        (MooreLoopSpace Y y₀) R) u = 0)
    (hw : hX.morseFibrationComparison h hf hc hdense hθ K Γ p u =
      cubicalChainModuleDifferential (MooreReplacement p) K R w) :
    ∃ u' w', (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
          (MooreLoopSpace Y y₀) R) u' = u ∧
      hX.morseFibrationComparison h hf hc hdense hθ K Γ p u' +
        cubicalChainModuleDifferential (MooreReplacement p) K R w' = w := by
  -- Every critical point other than `q` has positive index, so `q` is the only one of index `0`.
  have huniq := eq_of_manifoldMorseIndex_eq_zero hq
  exact hX.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_of_groupAlgebra h
    hf hc hdense hθ K Γ hY (fun x hx ↦ Nat.cast_lt.2 (hq x hx))
    (h.loopChainAugmentation_barraudCorneaCocycle_m_eq_zero_of_unique_index_zero_of_trajectorySign
      hf hdense hθ hc S 𝔬 huniq hS)
    (h.isUnit_augment_of_isFundamentalClassRel_morseLatourCell hf hc
      (manifoldMorseIndex_eq_zero_of_unique_index_zero (hf.contMDiff.of_le (by simp)) huniq) hμ hΓ)
    hres τ hW hpW u w hu hw

end UniqueMinimumSigned

end IsAdaptedPseudoGradient

end TauCeti
