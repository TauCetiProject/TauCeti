/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Manifold
import TauCeti.Geometry.Manifold.DeRham.DegreeZero

/-!
# De Rham Betti numbers

Let `M` be a Hausdorff `σ`-compact smooth manifold. The de Rham theorem (`TauCeti.deRhamEquiv`)
identifies the de Rham cohomology `Hⁱ_dR(M)` with the singular cohomology `Hⁱ(M; ℝ)`, which is the
dual of `Hᵢ(M; ℝ)` (`TopCat.finrank_singularCohomology`). So the de Rham Betti numbers are the real
singular Betti numbers, as values of `Module.finrank`
(`ModelWithCorners.finrank_deRhamCohomology_eq_finrank_singularHomology`):

`finrank Hⁱ_dR(M) = finrank Hᵢ(M; ℝ)`.

If `Hᵢ(M; ℝ)` is finite-dimensional, this is an equality of dimensions. Otherwise `Hⁱ_dR(M)` is
infinite-dimensional too, and both `finrank`s are `0`; the dimensions themselves then differ,
since an infinite-dimensional space has smaller dimension than its dual.

**Closed oriented manifolds.** Let `M` be a compact Hausdorff smooth manifold without
boundary, of dimension `n + 1`, with a smooth orientation `o`. Poincaré duality over the field `ℝ`
(`TauCeti.HomologicalOrientation.bijective_singularCapLinearMap_fundamentalClassOver`, for the
homological orientation `TauCeti.Manifold.Orientation.toHomologicalOrientation` of `o`) identifies
`Hᵖ(M; ℝ)` with the singular homology `H_q(M; ℝ)` for `p + q = n + 1`. So the de Rham Betti
numbers are also the real singular Betti numbers of the dual degree
(`TauCeti.Manifold.Orientation.finrank_deRhamCohomology_eq_finrank_singularHomology`):

`dim Hᵖ_dR(M) = dim H_q(M; ℝ)`,  `p + q = n + 1`.

**Closed oriented surfaces.** If `M` is moreover a connected surface, then `M` has finite CW type
(`TauCeti.FiniteCWType.of_isManifold`), its Euler characteristic is
`χ(M) = 1 - dim H₁(M; ℝ) + dim H₂(M; ℝ)` (`TauCeti.eulerChar_eq_one_sub_finrank_add_finrank`), and
`χ(M) = 2 - 2g` for its topological genus `g = TauCeti.RiemannSurface.genus M`
(`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus`). Duality gives
`dim H₂(M; ℝ) = dim H⁰_dR(M) = 1` (`TauCeti.finrank_deRhamCohomology_zero`) and
`dim H₁(M; ℝ) = dim H¹_dR(M)`. Hence the first de Rham Betti number of a closed connected oriented
surface is twice its genus
(`TauCeti.Manifold.Orientation.finrank_deRhamCohomology_one_eq_two_mul_genus`):

`dim H¹_dR(M) = 2g`.

Together with `dim H⁰_dR(M) = 1` and `dim H²_dR(M) = 1`
(`TauCeti.finrank_deRhamCohomology_top`), this is the de Rham cohomology of a closed oriented
surface of genus `g`. It is the dimension count behind the moduli torus of flat `U(1)`-connections
over the surface, `H¹_dR(M) / 2π H¹(M; ℤ) ≅ (ℝ / 2πℤ)^(2g)`.

## Main results

* `ModelWithCorners.finrank_deRhamCohomology_eq_finrank_singularHomology`: on a Hausdorff
  `σ`-compact smooth manifold, `finrank Hⁱ_dR(M) = finrank Hᵢ(M; ℝ)`. Both are `0` when these spaces
  are infinite-dimensional.
* `TauCeti.Manifold.Orientation.finrank_deRhamCohomology_eq_finrank_singularHomology`: on a closed
  oriented manifold of dimension `n + 1`, `dim Hᵖ_dR(M) = dim H_q(M; ℝ)` for `p + q = n + 1`.
* `TauCeti.Manifold.Orientation.finrank_deRhamCohomology_one_eq_two_mul_genus`: on a closed
  connected oriented surface of genus `g`, `dim H¹_dR(M) = 2g`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §5 (the Mayer–Vietoris argument and Poincaré duality).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 2.44 and §3.3.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti

section

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

variable (I M) in
/-- **De Rham Betti numbers are real singular Betti numbers.** On a Hausdorff `σ`-compact smooth
manifold `M` modelled on a finite-dimensional real model with corners,
`finrank Hⁱ_dR(M) = finrank Hᵢ(M; ℝ)`: the de Rham theorem identifies `Hⁱ_dR(M)` with `Hⁱ(M; ℝ)`,
which by the universal coefficient theorem over a field is the dual of `Hᵢ(M; ℝ)`. Both sides are
`0` when the cohomology is infinite-dimensional. -/
theorem _root_.ModelWithCorners.finrank_deRhamCohomology_eq_finrank_singularHomology
    [SigmaCompactSpace M] (i : ℕ) :
    finrank ℝ (deRhamCohomology I M i) =
      finrank ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj
        (TopCat.of M)) :=
  (deRhamEquiv I M i).finrank_eq.trans (TopCat.finrank_singularCohomology _ i)

end

namespace Manifold.Orientation

variable {M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **De Rham Betti numbers are real singular Betti numbers of the dual degree.** On a compact
Hausdorff smooth manifold `M` without boundary of dimension `n + 1` with an orientation,
`dim Hᵖ_dR(M) = dim H_q(M; ℝ)` whenever `p + q = n + 1`: the de Rham theorem identifies `Hᵖ_dR(M)`
with `Hᵖ(M; ℝ)`, and capping with the real fundamental class identifies that with `H_q(M; ℝ)`. -/
theorem finrank_deRhamCohomology_eq_finrank_singularHomology {n : ℕ}
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1))) (hn : finrank ℝ E = n + 1)
    {p q : ℕ} (h : p + q = n + 1) :
    finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M p) =
      finrank ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj (ModuleCat.of ℝ ℝ)).obj
        (TopCat.of M)) :=
  (deRhamEquiv 𝓘(ℝ, E) M p).finrank_eq.trans (LinearEquiv.ofBijective _
    ((o.toHomologicalOrientation hn).bijective_singularCapLinearMap_fundamentalClassOver hn ℝ
      h)).finrank_eq

/-- **The first Betti number of a closed oriented surface is twice its genus.** A compact
connected Hausdorff smooth surface `M` without boundary with an orientation has
`dim H¹_dR(M) = 2g`, for its topological genus `g = TauCeti.RiemannSurface.genus M`. The finite CW
type of `M`, through which the genus is defined, is that of `TauCeti.FiniteCWType.of_isManifold`;
since `TauCeti.FiniteCWType` is a proposition, any other instance gives the same statement. -/
theorem finrank_deRhamCohomology_one_eq_two_mul_genus [ConnectedSpace M]
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)) (hn : finrank ℝ E = 2) :
    haveI := FiniteCWType.of_isManifold M 𝓘(ℝ, E)
    finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M 1) = 2 * RiemannSurface.genus M := by
  have := FiniteCWType.of_isManifold M 𝓘(ℝ, E)
  -- By duality, `b₁ = dim H¹_dR(M)` and `b₂ = dim H⁰_dR(M) = 1`, and the Euler characteristic
  -- `1 - b₁ + b₂` is `2 - 2g`.
  have h₁ := o.finrank_deRhamCohomology_eq_finrank_singularHomology (n := 1) hn
    (p := 1) (q := 1) rfl
  have h₂ := o.finrank_deRhamCohomology_eq_finrank_singularHomology (n := 1) hn
    (p := 0) (q := 2) rfl
  rw [finrank_deRhamCohomology_zero (I := 𝓘(ℝ, E)) M] at h₂
  have hχ := eulerChar_eq_one_sub_finrank_add_finrank M ℝ hn
  rw [(o.toHomologicalOrientation (n := 1) hn).eulerChar_eq_two_sub_two_mul_genus hn, ← h₁,
    ← h₂] at hχ
  omega

end Manifold.Orientation

end TauCeti
