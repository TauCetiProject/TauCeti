/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Independence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.DerivedTensor
public import TauCeti.Geometry.Manifold.Morse.DG.CellEvaluation

/-!
# The fibration comparison of the DG Morse complex

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient `X`, and `θ : M → Y` a map sending every critical point to one point `y₀`. A
twisting chain system `S` on the compactified trajectory spaces gives the Barraud–Cornea cocycle
`m` over the chains `C_*(Ω_{y₀} Y)` on the Moore loops at `y₀`
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`), and a cell chain system `Γ` over `S` on
the Latour cells, the compactified unstable manifolds, evaluated into the Moore paths starting at
`y₀`, gives chains `g(x) = e_*(σ x)` of the based path space solving its cocycle equation
(`TauCeti.IsAdaptedPseudoGradient.linearCombination_evaluatedChain_morseCellEvaluation`).

For a map `p : Z → Y`, the DG local system of `p` at `y₀` is the chain module `C_*(F'_{y₀})` of the
fibre of the Moore-path replacement `Z' = {(z, γ) | γ starts at p z}` of `p`
(`TauCeti.fibrationLocalSystem`), and the twisted complex of `m` with coefficients in it, written on
finitely supported coefficient vectors, is the DG Morse complex `C_*(F'_{y₀}) ⊗ ⟨Crit f⟩`
(`TauCeti.IsAdaptedPseudoGradient.dgMorseComplex`). Appending the evaluated Latour
cells to the points of the fibre gives the **fibration comparison** of Barraud, Damian, Humilière
and Oancea (`TauCeti.IsAdaptedPseudoGradient.morseFibrationComparison`)

`Ψ : C_*(F'_{y₀}) ⊗ ⟨Crit f⟩ → C_*(Z')`,  `σ ⊗ x ↦ append_*(σ × g(x))`,

a chain map (`TauCeti.IsAdaptedPseudoGradient.morseFibrationComparison_coefficientDifferential`)
natural in maps over `Y` (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`cubicalChainModuleLinearMap_proj_morseFibrationComparison_mapRange`).
The fibration theorem of Barraud, Damian, Humilière and Oancea (their Theorem 7.2.1) says that for
`Y = M` and `θ` homotopic to the identity, `Ψ` is a quasi-isomorphism for every Hurewicz fibration
`p`, so that the DG Morse homology of `M` with coefficients in the chains on the fibre is the
homology of the total space `Z' ≃ Z`. That theorem is not proved here.

Following Brown, this reduces to the path-loop fibration. The Barraud–Cornea cocycle is a
twisting cocycle on the finitely many critical points, so its free module
`K_m = ⟨Crit f⟩ ⊗ C_*(Ω_{y₀} Y)` is semi-free
(`TauCeti.TwistingCocycle.wellFounded_mem_support_toRowFinite`). Suppose that the
DG Morse complex with coefficients in the loop chains themselves, the DG local system of the
path-loop fibration `Ω_{y₀} Y → P_{y₀} Y → Y`, has the homology of the contractible total space
`P_{y₀} Y`: the augmentation `u ↦ ε(g(u))` is a quasi-isomorphism from `K_m` onto the ground ring.
Since `P_{y₀} Y` is contractible, `g : K_m → C_*(P_{y₀} Y)` is then a quasi-isomorphism
(`TauCeti.exists_differential_eq_and_linearCombination_add_eq_of_augmentation`), so the
Barraud–Cornea cocycle with the evaluated Latour cells is a Brown model
(`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`) whose fibration comparison is `Ψ`
(`TauCeti.IsAdaptedPseudoGradient.fibrationComparison_morseBrownModel`). Brown's theorem for every
Brown model then makes `Ψ` a quasi-isomorphism for every map `p` whose Moore-path replacement has
its end points in a CW complex containing the path component of `y₀` (in the namespace
`TauCeti.IsAdaptedPseudoGradient`,
`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseFibrationComparison`: the map `C_*(F'_{y₀}) ⊗ ⟨Crit f⟩ → C_*(Z')`,
  `σ ⊗ x ↦ append_*(σ × g(x))`.
* `morseBrownModel`: the Barraud–Cornea cocycle with the evaluated Latour cells, as a Brown model,
  when the path-loop fibration has the homology of a point.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseFibrationComparison_coefficientDifferential`: the comparison commutes with the
  differentials.
* `cubicalChainModuleLinearMap_proj_morseFibrationComparison_mapRange`: followed by the
  projection to `Z`, it is natural in maps over `Y`.
* `fibrationComparison_morseBrownModel`: the fibration comparison of the Brown model is the Morse
  fibration comparison.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq`: when the path-loop
  fibration has the homology of a point, the Morse fibration comparison is a quasi-isomorphism for
  every map whose Moore-path replacement ends in a CW complex containing the path component of
  `y₀`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*} [Countable ι]
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {Y : Type u} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
  (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
  {R : Type*} [CommRing R] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {ind : criticalPoints 𝓘(ℝ, E) f → ℤ}
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

/-! ### The fibration comparison -/

/-- The **fibration comparison** of the DG Morse complex, for a cell chain system `Γ` on the Latour
cells and a map `p : Z → Y`: the map `C_*(F'_{y₀}) ⊗ ⟨Crit f⟩ → C_*(Z')` from the DG Morse complex
with coefficients in the DG local system `C_*(F'_{y₀})` of `p`, written on finitely supported
coefficient vectors, to the chains on the total space `Z'` of the Moore-path replacement of `p`. A
coefficient `σ` at the critical point `x` goes to the push-forward, along appending paths from `y₀`
to the points of the fibre, of the cross product of `σ` with the evaluation into the Moore paths
from `y₀` of the chain of the Latour cell of `x`. -/
def morseFibrationComparison {Z : Type u} [TopologicalSpace Z] (p : C(Z, Y)) :
    (criticalPoints 𝓘(ℝ, E) f →₀
        cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) →ₗ[R]
      cubicalChainModule (MooreReplacement p) K R :=
  coefficientPairing (Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K)
    (MooreReplacement.Fiber.appendFromMap p y₀)

/-- The fibration comparison is the pairing of coefficient vectors with the evaluated Latour cells
along appending paths from `y₀` to the points of the fibre. -/
theorem morseFibrationComparison_def {Z : Type u} [TopologicalSpace Z] (p : C(Z, Y)) :
    hX.morseFibrationComparison h hf hc hdense hθ K Γ p =
      coefficientPairing (Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K)
        (MooreReplacement.Fiber.appendFromMap p y₀) :=
  (rfl)

/-- The comparison of a coefficient `σ` at a single critical point `x` appends the evaluated chain
of the Latour cell of `x` to `σ`. -/
@[simp]
theorem morseFibrationComparison_single {Z : Type u} [TopologicalSpace Z] (p : C(Z, Y))
    (x : criticalPoints 𝓘(ℝ, E) f)
    (σ : cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) :
    hX.morseFibrationComparison h hf hc hdense hθ K Γ p (Finsupp.single x σ) =
      cubicalChainPairing (MooreLoopSpace Y y₀) K R (MooreReplacement.Fiber.appendFromMap p y₀) σ
        (Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K x) :=
  coefficientPairing_single _ _ x σ

/-- **The fibration comparison commutes with the differentials**: it sends the differential of the
DG Morse complex, the twisted differential of the Barraud–Cornea cocycle with coefficients in the
DG local system `C_*(F'_{y₀})` of `p`, to the boundary of chains on the total space of the
Moore-path replacement of `p`. -/
theorem morseFibrationComparison_coefficientDifferential {Z : Type u} [TopologicalSpace Z]
    (p : C(Z, Y))
    (u : criticalPoints 𝓘(ℝ, E) f →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) :
    hX.morseFibrationComparison h hf hc hdense hθ K Γ p
        ((hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.coefficientDifferential
          (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p y₀)
            (MooreLoopSpace Y y₀) R) u) =
      cubicalChainModuleDifferential (MooreReplacement p) K R
        (hX.morseFibrationComparison h hf hc hdense hθ K Γ p u) :=
  coefficientPairing_coefficientDifferential _
    (hX.linearCombination_evaluatedChain_morseCellEvaluation h hf hc hdense hθ Γ)
    MooreReplacement.Fiber.appendFromMap_op_smul u

/-- **Naturality of the fibration comparison in maps over `Y`.** Let `g : Z → Z''` be a map over
`Y`, from `p` to `p''`. Followed by the projections of the total spaces of the replacements to
`Z''` and to `Z`, the comparison of `p''` on the coefficients pushed forward along the induced map
of fibres (the map `TauCeti.fibrationLocalSystemMap` of DG local systems) is the push-forward
along `g` of the comparison of `p`. -/
theorem cubicalChainModuleLinearMap_proj_morseFibrationComparison_mapRange {Z Z'' : Type u}
    [TopologicalSpace Z] [TopologicalSpace Z''] {p : C(Z, Y)} {p'' : C(Z'', Y)} (g : C(Z, Z''))
    (hg : p''.comp g = p)
    (u : criticalPoints 𝓘(ℝ, E) f →₀
      cubicalChainModule (MooreReplacement.Fiber p y₀) (MooreLoopSpace Y y₀) R) :
    cubicalChainModuleLinearMap (G' := K) R (MooreReplacement.proj p'')
        (hX.morseFibrationComparison h hf hc hdense hθ K Γ p''
          (Finsupp.mapRange.linearMap
            (cubicalChainModuleLinearMap R (MooreReplacement.Fiber.map g hg)) u)) =
      cubicalChainModuleLinearMap R g
        (cubicalChainModuleLinearMap (G' := K) R (MooreReplacement.proj p)
          (hX.morseFibrationComparison h hf hc hdense hθ K Γ p u)) := by
  rw [morseFibrationComparison_def, morseFibrationComparison_def]
  exact cubicalChainModuleLinearMap_proj_coefficientPairing_appendFromMap_mapRange _ g hg u

/-! ### The Brown model of a Morse function -/

variable
  (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R) (pathFromChainAugmentationHom Y y₀ K R ∘
          Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R) (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)

/-- **The Brown model of a Morse function.** The Barraud–Cornea cocycle of `S`, with the
evaluations into the Moore paths from `y₀` of the chains of a cell chain system `Γ` on the Latour
cells, is a Brown model at `y₀` as soon as the path-loop fibration has the homology of a point: the
hypothesis `hε` says that the augmentation `u ↦ ε(g(u))` of the evaluated cells is a
quasi-isomorphism from the free module `K_m`, the DG Morse complex with coefficients in the loop
chains, onto the ground ring. -/
def morseBrownModel : BrownModel Y y₀ K R (criticalPoints 𝓘(ℝ, E) f) ind where
  cocycle := (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite
  wellFounded := TwistingCocycle.wellFounded_mem_support_toRowFinite _
  comparison := Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K
  comparison_mem := Γ.evaluatedChain_mem
  linearCombination_comparison_m :=
    hX.linearCombination_evaluatedChain_morseCellEvaluation h hf hc hdense hθ Γ
  exists_differential_eq_and_linearCombination_add_eq :=
    exists_differential_eq_and_linearCombination_add_eq_of_augmentation _
      (hX.linearCombination_evaluatedChain_morseCellEvaluation h hf hc hdense hθ Γ) hε

/-- The cocycle of the Brown model of a Morse function is the Barraud–Cornea cocycle. -/
@[simp]
theorem morseBrownModel_cocycle :
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε).cocycle =
      (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite :=
  (rfl)

/-- A critical point goes to the evaluation of the chain of its Latour cell. -/
@[simp]
theorem morseBrownModel_comparison :
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε).comparison =
      Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K :=
  (rfl)

/-- **The fibration comparison of the Brown model of a Morse function is the Morse fibration
comparison**: both append the evaluated Latour cells to the points of the fibre. -/
@[simp]
theorem fibrationComparison_morseBrownModel {Z : Type u} [TopologicalSpace Z] (p : C(Z, Y)) :
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε).fibrationComparison p =
      hX.morseFibrationComparison h hf hc hdense hθ K Γ p := by
  rw [BrownModel.fibrationComparison_def, morseBrownModel_comparison,
    morseFibrationComparison_def]

end IsAdaptedPseudoGradient

/-! ### Brown's theorem for the Morse fibration comparison -/

namespace IsAdaptedPseudoGradient

open Topology Topology.RelCWComplex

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

/-- **Brown's theorem for the Morse fibration comparison.** Suppose that the path-loop fibration
has the homology of a point (the hypothesis `hε` of
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`). Let `W ⊆ Y` be a CW complex containing the
path component of `y₀`, with Moore paths `τ` from `y₀` to the centres of its cells, and `p : Z → Y`
a map whose Moore-path replacement has its end points in `W`. Then the Morse fibration comparison
of `p` is a quasi-isomorphism: every relative cycle `(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a
relative boundary `(D u', Ψ u' + ∂ w')`. So the DG Morse complex with coefficients in the DG local
system of `p` computes the homology of the total space. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq
    (hε : ∀ u w, rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
        (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
        (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u = 0 →
      Finsupp.linearCombination (loopChainAlgebra Y y₀ R) (pathFromChainAugmentationHom Y y₀ K R ∘
          Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u =
        (loopChainAugmentation Y y₀ R).bimoduleDifferential w →
      ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra Y y₀ R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R)
          (hX.barraudCorneaCocycle hf hdense hθ hc S).toRowFinite.m u' = u ∧
        Finsupp.linearCombination (loopChainAlgebra Y y₀ R) (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) u' +
          (loopChainAugmentation Y y₀ R).bimoduleDifferential w' = w)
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
  rw [← hX.fibrationComparison_morseBrownModel h hf hc hdense hθ K Γ hε] at hw ⊢
  exact BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε) τ hW hpW u w hu hw

end IsAdaptedPseudoGradient

end TauCeti
