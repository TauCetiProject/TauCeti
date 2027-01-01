/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Augmentation
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Independence
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.DerivedTensor
public import TauCeti.Geometry.Manifold.Morse.DG.Cell.Evaluation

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
`Y = M`, `θ` homotopic to the identity and every Hurewicz fibration `p`, a chain map to the chains
on the total space induces an isomorphism from the index spectral sequence to the Serre spectral
sequence. In particular it is a quasi-isomorphism, so that the DG Morse homology of `M` with
coefficients in the chains on the fibre is the homology of the total space `Z' ≃ Z`. This file
reduces the quasi-isomorphism part, for the map `Ψ`, to a statement about the path-loop fibration;
over every commutative ring, the natural quasi-isomorphisms over a closed connected manifold are
`TauCeti.IsMorse.exists_quasiIso_dgMorseComplex_naturality`, in
`TauCeti.Geometry.Manifold.Morse.DG.Fibration.Homology`. The spectral sequences are compared
separately, from `E²` on, in `TauCeti.Geometry.Manifold.Morse.DG.Fibration.SpectralSequence`.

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

The hypothesis on the path-loop fibration reduces to a statement about the DG Morse complex alone
when some critical point `q` lies below all the others, `ind q < ind x` for `x ≠ q`, and its Latour
cell, a point, carries a chain of unit augmentation. The evaluated cells of the other critical
points then have positive degree, so `ε(g(u))` only sees the coefficient of `u` at `q`. If the
entries `m x q` of the cocycle have augmentation zero and every cycle of `K_m` whose coefficient at
`q` has augmentation zero is a boundary, the augmentation `u ↦ ε(g(u))` is a quasi-isomorphism
(`exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_augmentation`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`). The circle and the spheres are the examples
(`TauCeti.Geometry.Manifold.Morse.DG.Circle.Fibration`,
`TauCeti.Geometry.Manifold.Morse.DG.Sphere.Fibration`).

Over a general base, when `θ` is a weak homotopy equivalence, the hypothesis reduces to a condition
at each critical level of `f` (`TauCeti.Geometry.Manifold.Morse.DG.CriticalLevel.Basic`), which
holds for chains representing fundamental classes of the Latour cells
(`TauCeti.Geometry.Manifold.Morse.DG.CriticalLevel.Representing`). For such chains the fibration
theorem holds over every base (`TauCeti.Geometry.Manifold.Morse.DG.Fibration.Representing`).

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
* `exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_augmentation`: the
  hypothesis on the path-loop fibration, from a critical point of minimal index at which the cycles
  with augmentation zero are boundaries.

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

/-- The cocycle of the Morse Brown model is one-sided: its entries vanish from a critical point to
one of the same or a higher index. -/
theorem morseBrownModel_cocycle_m_eq_zero {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : ind x ≤ ind y) : (hX.morseBrownModel h hf hc hdense hθ K Γ hε).cocycle.m x y = 0 := by
  rw [morseBrownModel_cocycle, TwistingCocycle.toRowFinite_m]
  exact (hX.barraudCorneaCocycle hf hdense hθ hc S).m_eq_zero_of_le hxy

/-- **The fibration comparison of the Brown model of a Morse function is the Morse fibration
comparison**: both append the evaluated Latour cells to the points of the fibre. -/
@[simp]
theorem fibrationComparison_morseBrownModel {Z : Type u} [TopologicalSpace Z] (p : C(Z, Y)) :
    (hX.morseBrownModel h hf hc hdense hθ K Γ hε).fibrationComparison p =
      hX.morseFibrationComparison h hf hc hdense hθ K Γ p := by
  rw [BrownModel.fibrationComparison_def, morseBrownModel_comparison,
    morseFibrationComparison_def]

/-! ### The path-loop hypothesis from a critical point of minimal index -/

/-- Over a nontrivial ring, the evaluated Latour cell of a critical point `x` has augmentation zero
when `ind q < ind x` and the cell of `q` has unit augmentation: the evaluated cell of `x` has degree
`-ind x`, and a unit augmentation at `q` forces `ind q = 0`. -/
private theorem cubicalChainModuleAugmentation_evaluatedChain_eq_zero_of_lt
    {q x : criticalPoints 𝓘(ℝ, E) f} (hqx : ind q < ind x)
    (hΓ : IsUnit (NormalizedCubicalChain.augment _ R (Γ.chain q 0))) :
    cubicalChainModuleAugmentation (MoorePathFrom Y y₀) K R
      (Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K x) = 0 := by
  have hev (z : criticalPoints 𝓘(ℝ, E) f) :=
    Γ.evaluatedChain_mem (e := hX.morseCellEvaluation h hf hc hdense hθ) (K := K) z
  rcases (mem_trivialGrading_iff R R).1 (cubicalChainModuleAugmentation_mem (hev x)) with hx | hx
  · -- If `ind x = 0`, then `ind q < 0`, the augmentation at `q` vanishes, and the ring is trivial
    -- since it is a unit.
    have hq := cubicalChainModuleAugmentation_eq_zero_of_mem (by omega) (hev q)
    rw [CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain] at hq
    rw [hq, isUnit_zero_iff] at hΓ
    have : Subsingleton R := subsingleton_of_zero_eq_one hΓ
    exact Subsingleton.elim _ _
  · exact hx

/-- The augmentation of the image of `v` in the chains on the based path space only sees the
coefficient of `v` at `q`, when the other critical points have index above `ind q`: their evaluated
cells have augmentation zero. -/
private theorem bimoduleOf_symm_linearCombination_evaluatedChain_of_lt
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : ∀ x, x ≠ q → ind q < ind x)
    (hΓ : IsUnit (NormalizedCubicalChain.augment _ R (Γ.chain q 0)))
    (v : criticalPoints 𝓘(ℝ, E) f →₀ loopChainAlgebra Y y₀ R) :
    (Bimodule.of (loopChainAugmentation Y y₀ R).toGradedAlgHom.toAlgHom).symm
        (Finsupp.linearCombination (loopChainAlgebra Y y₀ R)
          (pathFromChainAugmentationHom Y y₀ K R ∘
            Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K) v) =
      loopChainAugmentation Y y₀ R (v q) * NormalizedCubicalChain.augment _ R (Γ.chain q 0) := by
  classical
  rw [← Finsupp.apply_linearCombination, bimoduleOf_symm_pathFromChainAugmentationHom,
    Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum,
    Finset.sum_eq_single q (fun x _ hx ↦ ?_) (by simp)]
  · rw [cubicalChainModuleAugmentation_smul,
      CellChainSystem.cubicalChainModuleAugmentation_evaluatedChain, loopChainAugmentation_def]
  · rw [cubicalChainModuleAugmentation_smul,
      hX.cubicalChainModuleAugmentation_evaluatedChain_eq_zero_of_lt h hf hc hdense hθ K Γ
        (hq x hx) hΓ, mul_zero]

/-- **The path-loop hypothesis of the Morse Brown model from a critical point of minimal index.**
Let `q` be a critical point with `ind q < ind x` for every other critical point `x`, whose Latour
cell carries a chain of unit augmentation, as the point `{q}` carrying its fundamental class does,
and suppose that every entry `m x q` of the Barraud–Cornea cocycle ending at `q` has augmentation
zero. If every cycle `u` of the DG Morse complex with coefficients in the loop chains
`C_*(Ω_{y₀} Y)` whose coefficient of `q` has augmentation zero is a boundary, then the augmentation
`u ↦ ε(g(u))` of the evaluated Latour cells is a quasi-isomorphism from that complex onto the
ground ring: every relative cycle `(u, w)` is a relative boundary. This is the hypothesis `hε` of
`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. -/
theorem exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_augmentation
    {q : criticalPoints 𝓘(ℝ, E) f}
    (hq : ∀ x, x ≠ q → ind q < ind x)
    (hm : ∀ x, loopChainAugmentation Y y₀ R ((hX.barraudCorneaCocycle hf hdense hθ hc S).m x q) = 0)
    (hΓ : IsUnit (NormalizedCubicalChain.augment _ R (Γ.chain q 0)))
    (hres : ∀ u : criticalPoints 𝓘(ℝ, E) f → loopChainAlgebra Y y₀ R,
      twistedDifferential (hX.barraudCorneaCocycle hf hdense hθ hc S).m
          (cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (cubicalChainDifferential (MooreLoopSpace Y y₀) R) u = 0 →
        loopChainAugmentation Y y₀ R (u q) = 0 →
        ∃ v, twistedDifferential (hX.barraudCorneaCocycle hf hdense hθ hc S).m
          (cubicalChainGrading (MooreLoopSpace Y y₀) R)
          (cubicalChainDifferential (MooreLoopSpace Y y₀) R) v = u)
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
  classical
  set A := loopChainAlgebra Y y₀ R
  set m := hX.barraudCorneaCocycle hf hdense hθ hc S
  set e := Γ.evaluatedChain (hX.morseCellEvaluation h hf hc hdense hθ) K
  set D := rowFiniteTwistedDifferential (R := R) (A := A)
    (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
    (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R) m.toRowFinite.m
  set g :=
    (Finsupp.linearCombination A (pathFromChainAugmentationHom Y y₀ K R ∘ e)).restrictScalars R
  set εe := (Bimodule.of (loopChainAugmentation Y y₀ R).toGradedAlgHom.toAlgHom).symm
  set a := NormalizedCubicalChain.augment _ R (Γ.chain q 0)
  have hd := (loopChainAugmentation Y y₀ R).bimoduleDifferential_eq_zero rfl
  -- On functions, `D` is the twisted differential of the Barraud–Cornea cocycle.
  have hcoe (v : criticalPoints 𝓘(ℝ, E) f →₀ A) : Finsupp.linearEquivFunOnFinite R A _ v = ⇑v :=
    funext (Finsupp.linearEquivFunOnFinite_apply R A _ v)
  have hD v := linearEquivFunOnFinite_rowFiniteTwistedDifferential (R := R) (A := A)
    (𝒜 := cubicalChainGrading (MooreLoopSpace Y y₀) R)
    (d := cubicalChainDifferential (MooreLoopSpace Y y₀) R) m.toRowFinite.m v
  simp only [TwistingCocycle.toRowFinite_m, hcoe] at hD
  -- The augmentation of the image of `v` only sees its coefficient at `q`.
  have hεg (v : criticalPoints 𝓘(ℝ, E) f →₀ A) :
      εe (g v) = loopChainAugmentation Y y₀ R (v q) * a :=
    hX.bimoduleOf_symm_linearCombination_evaluatedChain_of_lt h hf hc hdense hθ K Γ hq hΓ v
  -- The cycle `1 ⊗ q`.
  have hs : D (Finsupp.single q 1) = 0 := DFunLike.coe_injective <| by
    rw [hD, Finsupp.coe_single,
      TwistingCocycle.twistedDifferential_single_one_of_forall_le (m := m)
        (loopChain_isDGAlgebra Y y₀ R) (fun z ↦ by
          rcases eq_or_ne z q with rfl | hz
          · exact le_rfl
          · exact (hq z hz).le),
      FunLike.coe_zero]
  refine exists_differential_eq_and_add_eq_of_augmentation (dM := D)
    (dN := (loopChainAugmentation Y y₀ R).bimoduleDifferential) (f := g)
    (εM := εe.toLinearMap ∘ₗ g) (εN := εe.toLinearMap) (fun v ↦ ?_) (fun _ ↦ rfl)
    (fun _ ↦ by simp [hd]) (s := (↑hΓ.unit⁻¹ : R) • Finsupp.single q 1)
    (by rw [map_smul, hs, smul_zero]) ?_ (fun {v} hv hεv ↦ ?_) (fun {v} _ hεv ↦ ⟨0, ?_⟩) hu hw
  · -- `g` sends twisted boundaries to zero, since their augmentation vanishes at `q`.
    rw [hd, LinearMap.zero_apply]
    refine εe.injective ?_
    rw [hεg, map_zero, congrFun (hD v) q,
      TwistingCocycle.augmentation_twistedDifferential_apply_eq_zero _ m hm, zero_mul]
  · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_smul, map_smul, hεg,
      Finsupp.single_eq_same, map_one, one_mul, smul_eq_mul, IsUnit.val_inv_mul]
  · -- A cycle whose augmentation vanishes at `q` is a boundary.
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hεg, hΓ.mul_left_eq_zero] at hεv
    obtain ⟨v', hv'⟩ := hres _ (by rw [← hD, hv, FunLike.coe_zero]) hεv
    refine ⟨(Finsupp.linearEquivFunOnFinite R A _).symm v', DFunLike.coe_injective ?_⟩
    rw [hD, Finsupp.linearEquivFunOnFinite_symm_apply, hv']
  · rw [hd, LinearMap.zero_apply]
    exact (εe.injective (by rw [← LinearEquiv.coe_toLinearMap, hεv, map_zero])).symm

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
