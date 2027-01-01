/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.SliceMeasure
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normal.Embedding
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normal.Bound

/-!
# Slices of the cutoff current by the normal discs of an embedded curve

Let `f : S → X` be an embedding of a compact manifold with `j`-invariant tangent spaces and real
codimension two into an almost complex manifold `(X, j)` with a continuous Riemannian metric for
which `j` is orthogonal along `f`, for instance a compact embedded pseudoholomorphic curve in an
almost complex four-manifold with a compatible metric. Let `Ψ` be a tube of pseudoholomorphic normal
discs of radius `R` around it
(`TauCeti.SmoothEmbedding.IsNormalDiscTube`). A unit normal class `s` at `x ∈ S` and a scale `a > 0`
give the dilated normal disc `w ↦ Ψ(a w s)`.

Let `(W, J, ∇)` be a Hermitian line over `X` with curvature `i F_∇ = -φ`, let `α` be a smooth
section of it, and let `Θ` be its cutoff current. Suppose that on the tube `φ(v, j v) ≤ B |v|²` with
`B ≥ 0` and `|∂bar_∇ α| ≤ D`, and that the cutoff satisfies `0 ≤ χ ≤ 1` and `0 ≤ χ' ≤ K`. If the
dilated normal disc `w ↦ Ψ(a w s)` maps an annulus `r ≤ |w| < b` into the region where `χ = 1` near
`|α|²`, then the slice of `Θ` by it on the closed disc of radius `r` has integer mass `m`, negative
mass at most `(B + 2 K D²) L² (a r)² / 2`, and `k`-th moment at most
`(m + (B + 2 K D²) L² (a r)²) rᵏ`, where `L` bounds the derivatives of the normal discs. The
constant `L` depends only on the tube and on an upper bound smaller than `R` for the radii `a r`: it
is the same for all points `x`, all directions `s`, all scales `a` and all Hermitian lines and
sections. The integer `m` may depend on the disc.

In Taubes's proof that Seiberg–Witten solutions concentrate on pseudoholomorphic curves, `φ` and `α`
come from a solution at large parameter and `B` and `D` are bounds independent of the parameter; the
slices are then positive measures of integer mass up to an error `O(a²)`. Those bounds are
hypotheses here; `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.NormalSlice` supplies
them for solutions on a closed symplectic four-manifold.

## Main results

* `TauCeti.SmoothEmbedding.IsNormalDiscTube.exists_forall_exists_int_sliceMeasure`: mass, negative
  mass and moments of the slices by dilated normal discs, with a constant uniform over the tube.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Bundle Filter MeasureTheory Metric Module Set TauCeti.SeibergWitten Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding.IsNormalDiscTube

variable {E V P H G S X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G} [I'.Boundaryless]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [CompactSpace S]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold I' ∞ X] [T2Space X]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' 0 V (fun y : X ↦ TangentSpace I' y)]
  {f : SmoothEmbedding I I' ∞ S X} {j : SmoothAlmostComplexStructure I' X}
  {hn : (∞ : ℕ∞ω) ≠ 0} {hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E}
  {hj : ∀ x, MapsTo (j (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn)}

/-- The complex structure `j_N` induced by `j` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn j hdim hj)

/-- **Mass, negative mass and moments of the slices by normal discs.** Let `Ψ` be a tube of
pseudoholomorphic normal discs of radius `R` around a compact embedded submanifold, for a
continuous metric for which `j` is orthogonal along the submanifold, and let `R' < R`. There is a
constant `L ≥ 0`, depending only on the tube and `R'`, with the following property. Let `α` be a
smooth section of a Hermitian line with curvature `i F_∇ = -φ`, with `φ(v, j v) ≤ B |v|²` for some
`B ≥ 0` and `|∂bar_∇ α| ≤ D` on the tube, and let the cutoff `χ` vanish near `0` with
`0 ≤ χ ≤ 1` and `0 ≤ χ' ≤ K` on `[0, ∞)`. Let `s` be a unit normal class at `x`, and let `a > 0` and
`0 < r < b` satisfy `a r ≤ R'` and `a b ≤ R`. If the dilated disc `w ↦ Ψ(a w s)` maps the annulus
`r ≤ |w| < b` into the region where `χ = 1` near `|α|²`, then the normalized slice of the cutoff
current on the closed disc of radius `r` has

* mass an integer `m`;
* negative mass at most `(B + 2 K D²) L² (a r)² / 2`;
* `k`-th moment at most `(m + (B + 2 K D²) L² (a r)²) rᵏ`. -/
theorem exists_forall_exists_int_sliceMeasure
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X} {R : ℝ}
    (h : IsNormalDiscTube f j hn hdim hj Ψ R)
    (hjg : ∀ x (u v : TangentSpace I' (f x)), inner ℝ (j (f x) u) (j (f x) v) = inner ℝ u v)
    {R' : ℝ} (hR' : R' < R) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {W : X → Type*} [TopologicalSpace (TotalSpace F W)]
      [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
      [FiberBundle F W] [VectorBundle ℝ F W] [ContMDiffVectorBundle ∞ F W I']
      [IsContMDiffRiemannianBundle I' ∞ F W]
      (cov : CovariantDerivative I' F W) [cov.ContMDiffCovariantDerivative ∞]
      {J : Π y : X, W y →L[ℝ] W y} {α : Π y : X, W y} {χ : ℝ → ℝ} {B K D : ℝ},
      cov.IsHermitianLine J → CMDiff ∞ (T% α) → ContDiff ℝ ∞ χ → χ =ᶠ[𝓝 0] 0 →
      (∀ t, 0 ≤ t → χ t ∈ Icc 0 1) → (∀ t, 0 ≤ t → deriv χ t ∈ Icc 0 K) → 0 ≤ B →
      (∀ y ∈ Ψ '' f.normalDiscBundle j hn hdim hj R, ∀ v : TangentSpace I' y,
        cov.lineCurvatureForm J y ![v, j y v] ≤ B * ‖v‖ ^ 2) →
      (∀ y ∈ Ψ '' f.normalDiscBundle j hn hdim hj R, ‖cov.covariantDBar J j α y‖ ≤ D) →
      ∀ x (s : (JN).Fiber x), ‖f.normalRepresentative x hn ((JN).fiberEquiv x s)‖ = 1 →
      ∀ {a r b : ℝ}, 0 < a → 0 < r → r < b → a * r ≤ R' → a * b ≤ R →
      (∀ w ∈ ball (0 : ℂ) b, r ≤ ‖w‖ → χ =ᶠ[𝓝 (‖α (Ψ ⟨x, (a • w) • s⟩)‖ ^ 2)] 1) →
      let ρ := cov.sliceDensity J χ α fun w ↦ Ψ ⟨x, (a • w) • s⟩
      ∃ m : ℤ, (posSliceMeasure ρ r).real univ - (negSliceMeasure ρ r).real univ = m ∧
        (negSliceMeasure ρ r).real univ ≤ (B + 2 * K * D ^ 2) * L ^ 2 * (a * r) ^ 2 / 2 ∧
        ∀ k : ℕ, ‖∫ w, w ^ k ∂posSliceMeasure ρ r - ∫ w, w ^ k ∂negSliceMeasure ρ r‖ ≤
          (m + (B + 2 * K * D ^ 2) * L ^ 2 * (a * r) ^ 2) * r ^ k := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  obtain ⟨L, hL₀, hL⟩ := h.exists_forall_norm_mfderiv_smul_le hjg hR'
  refine ⟨L, hL₀, ?_⟩
  intro F _ _ _ W _ _ _ _ _ _ _ cov _ J α χ B K D hcov hα hχ hχ₀ hχ₁ hχ' hB hf hD x s hs a r b ha
    hr hrb hrR hbR hvac
  have hmem (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      Ψ ⟨x, z • s⟩ ∈ Ψ '' f.normalDiscBundle j hn hdim hj R :=
    ⟨_, (mk_smul_mem_normalDiscBundle_iff (hjg x) hs).2 hz, rfl⟩
  exact hcov.exists_int_sliceMeasure_comp_smul hα hχ hχ₀ (h.contMDiffOn_smul (hjg x) hs)
    (h.isPseudoholomorphicAt_smul x s hs) (hL x s hs) (fun _ _ ↦ hχ₁ _ (sq_nonneg _))
    (fun _ _ ↦ hχ' _ (sq_nonneg _)) hB
    (fun z hz ↦ hf _ (hmem z hz) _) (fun z hz ↦ hD _ (hmem z hz)) ha hr hrb hrR hbR hvac

end TauCeti.SmoothEmbedding.IsNormalDiscTube
