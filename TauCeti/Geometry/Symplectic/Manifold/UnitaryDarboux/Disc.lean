/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Symplectic.Manifold.UnitaryDarboux
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.Topology.PartialHomeomorph.Contractible

/-!
# Nearly pseudoholomorphic discs through nearby points

Let `M` be a Riemannian manifold with an orthogonal almost complex structure `J` whose Kähler form
is closed, and let `K ⊆ M` be compact. Any two points of `M` at distance at most `R σ`, the first in
`K` and with `σ` small, lie on a disc of size `σ` whose differential fails to be complex linear only
by `O(σ²)` (`TauCeti.exists_forall_exists_disc_norm_mfderiv_sub_le`). The constants depend only on
`M`, `J`, `K` and `R`. On a closed manifold one takes `K = M`.

The discs are the complex lines `s + i t ↦ e⁻¹(s p + t J₀ p)` in unitary Darboux charts `e`, in
which `J` differs from the constant structure `J₀` by `O(‖x‖)` at `x`. So no pseudoholomorphic
curves have to be constructed. Restricting a section or a function on `M` to these discs reduces
questions at the scale `σ` to functions of one complex variable, with an error of higher order.

## Main results

* `TauCeti.exists_forall_exists_disc_norm_mfderiv_sub_le`: nearly pseudoholomorphic discs through
  nearby points.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4.
-/

public section

open Bundle Complex Metric Module Set
open scoped ContDiff Manifold NNReal RealInnerProductSpace

noncomputable section

namespace TauCeti

/-! ### Discs in a unitary Darboux chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {J₀ : AlmostComplexStructure W}
  {e : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞} {S : W → W →L[ℝ] W}

/-- The real-linear map `s + i t ↦ s p + t J₀ p` onto the complex line through `p`. -/
private def lineMap₀ (J₀ : AlmostComplexStructure W) (p : W) : ℂ →L[ℝ] W :=
  reCLM.smulRight p + imCLM.smulRight (J₀ p)

private theorem lineMap₀_apply (p : W) (w : ℂ) : lineMap₀ J₀ p w = w.re • p + w.im • J₀ p := by
  simp [lineMap₀]

private theorem norm_lineMap₀ (hJ₀ : ∀ u v, ⟪J₀ u, J₀ v⟫ = ⟪u, v⟫) (p : W) (w : ℂ) :
    ‖lineMap₀ J₀ p w‖ = ‖w‖ * ‖p‖ := by
  let := J₀.complexInnerProductSpace (AlmostComplexStructure.norm_apply hJ₀)
  rw [lineMap₀_apply,
    ← J₀.complexInnerProductSpace_smul_def (AlmostComplexStructure.norm_apply hJ₀)]
  exact norm_smul w p

/-- A linear map `A` near the identity carries the complex line through `p` to a nearly complex
line. -/
private theorem norm_apply_lineMap₀_le (hJ₀ : ∀ u v, ⟪J₀ u, J₀ v⟫ = ⟪u, v⟫) {A : W →L[ℝ] W} {a : ℝ}
    (hA : ‖A - 1‖ ≤ a) (p : W) :
    (∀ ξ, ‖A (lineMap₀ J₀ p ξ)‖ ≤ (1 + a) * ‖p‖ * ‖ξ‖) ∧
      ‖A (lineMap₀ J₀ p Complex.I) - J₀ (A (lineMap₀ J₀ p 1))‖ ≤ 2 * a * ‖p‖ := by
  have hA₀ (u : W) : (A - 1) u = A u - u := rfl
  have hA₁ (u : W) : ‖(A - 1) u‖ ≤ a * ‖u‖ := (A - 1).le_of_opNorm_le hA u
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · calc ‖A (lineMap₀ J₀ p ξ)‖ = ‖lineMap₀ J₀ p ξ + (A - 1) (lineMap₀ J₀ p ξ)‖ := by
          rw [hA₀, add_sub_cancel]
      _ ≤ ‖lineMap₀ J₀ p ξ‖ + a * ‖lineMap₀ J₀ p ξ‖ :=
          (norm_add_le _ _).trans (by gcongr; exact hA₁ _)
      _ = _ := by rw [norm_lineMap₀ hJ₀]; ring
  · have h1 : lineMap₀ J₀ p 1 = p := by simp [lineMap₀_apply]
    have hI : lineMap₀ J₀ p Complex.I = J₀ p := by simp [lineMap₀_apply]
    calc ‖A (lineMap₀ J₀ p Complex.I) - J₀ (A (lineMap₀ J₀ p 1))‖
        = ‖(A - 1) (J₀ p) - J₀ ((A - 1) p)‖ := by
          rw [h1, hI, hA₀, hA₀, map_sub]
          congr 1
          abel
      _ ≤ a * ‖p‖ + a * ‖p‖ :=
          (norm_sub_le _ _).trans (add_le_add ((hA₁ _).trans_eq
            (by rw [AlmostComplexStructure.norm_apply hJ₀]))
            ((AlmostComplexStructure.norm_apply hJ₀ _).trans_le (hA₁ _)))
      _ = _ := by ring

/-- **Complex lines in a unitary Darboux chart are nearly `J`-holomorphic.** Let `e` be a unitary
Darboux chart with coframe `S`, `‖S x - 1‖ ≤ L ‖x‖`, and let `D(s + i t) = e⁻¹(s p + t J₀ p)`. At
every `w` with `‖w‖ ≤ 2`, if the target contains the ball of radius `R > 2 ‖p‖`, then `dD` has norm
at most `(1 + L R) ‖p‖`, and `dD(i) - J dD(1)` has norm at most `4 L ‖p‖²`. -/
private theorem norm_mfderiv_symm_comp_lineMap₀_le
    (h : SmoothTwoForm.IsUnitaryDarbouxChart form J J₀ e S)
    (hg : ∀ (x : M) (u w : TangentSpace I x), ⟪u, w⟫ = form.eval₂ x u (J x w))
    (hJ₀ : ∀ u v, ⟪J₀ u, J₀ v⟫ = ⟪u, v⟫) {R : ℝ} {L : ℝ≥0} (hRe : ball 0 R ⊆ e.target)
    (hS : ∀ x ∈ e.target, ‖S x - 1‖ ≤ L * ‖x‖) {p : W} {w : ℂ} (hw : ‖w‖ ≤ 2)
    (hpR : 2 * ‖p‖ < R) :
    (∀ ξ : ℂ, ‖mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ e.symm (lineMap₀ J₀ p w)) w ξ‖ ≤
      (1 + L * R) * ‖p‖ * ‖ξ‖) ∧
    ‖mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ e.symm (lineMap₀ J₀ p w)) w Complex.I -
      J _ (mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ e.symm (lineMap₀ J₀ p w)) w (1 : ℂ))‖ ≤
      4 * L * ‖p‖ ^ 2 := by
  set x := lineMap₀ J₀ p w
  have hx : ‖x‖ ≤ 2 * ‖p‖ := (norm_lineMap₀ hJ₀ p w).trans_le (by gcongr)
  have hxt : x ∈ e.target := hRe (mem_ball_zero_iff.2 (hx.trans_lt hpR))
  have hy : e.symm x ∈ e.source := e.map_target hxt
  have hxy : e (e.symm x) = x := e.right_inv hxt
  obtain ⟨T, hT, hTJ⟩ := h.exists_linearIsometryEquiv hg hy
  -- Through the isometry `T`, the differential of the disc is `S x` after the linear disc.
  have hTd (ξ : ℂ) : T (mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ e.symm (lineMap₀ J₀ p w)) w ξ) =
      S x (lineMap₀ J₀ p ξ) := by
    have hchain : mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ e.symm (lineMap₀ J₀ p w)) w ξ =
        mfderiv 𝓘(ℝ, W) I e.symm x (lineMap₀ J₀ p ξ) := by
      have h := mfderiv_comp_apply w (e.symm.mdifferentiableAt (by simp) hxt)
        (lineMap₀ J₀ p).differentiableAt.mdifferentiableAt ξ
      rwa [mfderiv_eq_fderiv, (lineMap₀ J₀ p).fderiv] at h
    have hdd (v : W) : mvfderiv I e (e.symm x) (mfderiv 𝓘(ℝ, W) I e.symm x v) = v := by
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
      exact e.mfderiv_apply_mfderiv_symm_apply (by simp) hxt v
    rw [hT, hxy, hchain, hdd]
  obtain ⟨h₁, h₂⟩ := norm_apply_lineMap₀_le hJ₀ (hS x hxt) p
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · rw [← T.norm_map, hTd]
    refine (h₁ ξ).trans ?_
    gcongr
    exact (hx.trans_lt hpR).le
  · rw [← T.norm_map, map_sub, hTJ, hTd, hTd]
    calc _ ≤ 2 * (L * ‖x‖) * ‖p‖ := h₂
      _ ≤ 2 * (L * (2 * ‖p‖)) * ‖p‖ := by gcongr
      _ = _ := by ring

end Chart

/-! ### Discs centred in a compact set -/

section Global

/-- Euclidean space of the dimension of an almost complex manifold carries an orthogonal complex
structure, since this dimension is even. -/
private theorem exists_almostComplexStructure_inner_apply_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (J : SmoothAlmostComplexStructure I M) (x : M) :
    ∃ J₀ : AlmostComplexStructure (EuclideanSpace ℝ (Fin (finrank ℝ E))),
      ∀ u v, ⟪J₀ u, J₀ v⟫ = ⟪u, v⟫ := by
  have hE : Even (finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E)))) := by
    rw [finrank_euclideanSpace_fin, ← finrank_tangentSpace (I := I) (x := x)]
    exact (J.almostComplexStructureAt x).even_finrank_real
  obtain ⟨J₀, hJ₀⟩ := AlmostComplexStructure.exists_forall_norm_apply_eq hE
  exact ⟨J₀, AlmostComplexStructure.inner_apply_apply_of_norm_apply hJ₀⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {J : SmoothAlmostComplexStructure I M}
  (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
  (hω : (J.kahlerTwoForm hJ).IsClosed)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

include hω

/-- **Nearly pseudoholomorphic discs through nearby points.** Let `M` be a Riemannian manifold with
an orthogonal almost complex structure `J` with closed Kähler form, `K` a compact subset of `M`, and
fix `R ≥ 0`. There are constants `C` and `σ₀ > 0` such that for `0 < σ ≤ σ₀` any two points `z ∈ K`
and `y ∈ M` at distance at most `R σ` lie on a smooth disc `D`, `D 0 = z` and `D 1 = y`, defined on
`|w| < 2`, with `dist (D w) z ≤ C σ |w|`, `‖dD‖ ≤ C σ` and `‖dD(i) - J dD(1)‖ ≤ C σ²`. The image of
the disc lies in a compact contractible subset of `M`.

The discs are complex lines through `z` in unitary Darboux charts. -/
theorem exists_forall_exists_disc_norm_mfderiv_sub_le {K : Set M} (hK : IsCompact K) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∃ σ₀ > 0, ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ z ∈ K, ∀ y ∈ closedBall z (R * σ),
      ∃ (D : ℂ → M) (Q : Set M), D 0 = z ∧ D 1 = y ∧ ContMDiffOn 𝓘(ℝ, ℂ) I ∞ D (ball 0 2) ∧
        IsCompact Q ∧ ContractibleSpace Q ∧ MapsTo D (ball 0 2) Q ∧ ∀ w ∈ ball 0 2,
          dist (D w) z ≤ C * σ * ‖w‖ ∧ (∀ ξ : ℂ, ‖mfderiv 𝓘(ℝ, ℂ) I D w ξ‖ ≤ C * σ * ‖ξ‖) ∧
            ‖mfderiv 𝓘(ℝ, ℂ) I D w Complex.I - J (D w) (mfderiv 𝓘(ℝ, ℂ) I D w (1 : ℂ))‖ ≤
              C * σ ^ 2 := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, le_rfl, 1, one_pos, fun _ _ _ z ↦ isEmptyElim z⟩
  obtain ⟨J₀, hJ₀⟩ := exists_almostComplexStructure_inner_apply_apply J x₀
  have hsymp : SmoothTwoForm.IsSymplectic (J.kahlerTwoForm hJ) :=
    ⟨hω, (J.compatible_kahlerTwoForm hJ).isNondegenerate⟩
  obtain ⟨R₁, hR₁, ρ₁, hρ₁, L, Λ, hchart⟩ := hsymp.exists_forall_isUnitaryDarbouxChart
    (J.compatible_kahlerTwoForm hJ) hJ₀ finrank_euclideanSpace_fin hK
  -- In the chart, the points at distance `R σ` lie within `P σ` of the origin.
  set P : ℝ := Λ * R
  have : 0 ≤ P := by positivity
  refine ⟨Λ * P + (1 + L * R₁) * P + 4 * L * P ^ 2, by positivity,
    min (ρ₁ / (R + 1)) (R₁ / (4 * P + 1)), by positivity, fun σ hσ hσ₀ z hz y hy ↦ ?_⟩
  have hσ₁ := (le_div_iff₀ (by positivity)).1 (hσ₀.trans (min_le_left _ _))
  have hσ₂ := (le_div_iff₀ (by positivity)).1 (hσ₀.trans (min_le_right _ _))
  obtain ⟨e, S, h, hze, hz₀, hRe, hρe, he, he', hS⟩ := hchart z hz
  have hye : y ∈ e.source := hρe (closedBall_subset_closedBall (by linarith) hy)
  have hp : ‖e y‖ ≤ P * σ := by
    have h₁ := he.dist_le_mul y hye z hze
    rw [hz₀, dist_zero_right] at h₁
    exact h₁.trans ((mul_le_mul_of_nonneg_left hy Λ.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)
  have hRe' := (closedBall_subset_ball (half_lt_self hR₁)).trans hRe
  have hsymm₀ : e.symm 0 = z := hz₀ ▸ e.left_inv hze
  have hℓ {w : ℂ} (hw : w ∈ ball 0 2) : lineMap₀ J₀ (e y) w ∈ closedBall 0 (R₁ / 2) := by
    rw [mem_closedBall_zero_iff, norm_lineMap₀ hJ₀]
    nlinarith [mem_ball_zero_iff.1 hw, norm_nonneg w, norm_nonneg (e y)]
  have := contractibleSpace_closedBall (x := (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))))
    (half_pos hR₁).le
  refine ⟨fun w ↦ e.symm (lineMap₀ J₀ (e y) w), _, by simpa using hsymm₀,
    by simpa [lineMap₀_apply] using e.left_inv hye,
    e.symm.contMDiffOn.comp (lineMap₀ J₀ (e y)).contDiff.contMDiff.contMDiffOn
      fun w hw ↦ hRe' (hℓ hw), (isCompact_closedBall _ _).image_of_continuousOn
        (e.symm.contMDiffOn.continuousOn.mono hRe'),
    e.symm.toOpenPartialHomeomorph.contractibleSpace_image hRe', fun w hw ↦ ⟨_, hℓ hw, rfl⟩,
    fun w hw ↦ ?_⟩
  obtain ⟨hd, hdJ⟩ := norm_mfderiv_symm_comp_lineMap₀_le h (J.inner_eq_eval₂_kahlerTwoForm hJ) hJ₀
    hRe hS (p := e y) (mem_ball_zero_iff.1 hw).le (by linarith)
  refine ⟨?_, fun ξ ↦ (hd ξ).trans ?_, hdJ.trans ?_⟩
  · have h₁ := he'.dist_le_mul _ (hRe' (hℓ hw)) _ (hRe' (mem_closedBall_self (by positivity)))
    rw [hsymm₀, dist_zero_right, norm_lineMap₀ hJ₀] at h₁
    calc _ ≤ Λ * (P * σ * ‖w‖) := h₁.trans (by rw [mul_comm ‖w‖]; gcongr)
      _ = Λ * P * σ * ‖w‖ := by ring
      _ ≤ _ := by gcongr; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  · calc _ ≤ (1 + L * R₁) * (P * σ) * ‖ξ‖ := by gcongr
      _ = (1 + L * R₁) * P * σ * ‖ξ‖ := by ring
      _ ≤ _ := by gcongr; rw [add_right_comm]; exact le_add_of_nonneg_left (by positivity)
  · calc _ ≤ 4 * L * (P * σ) ^ 2 := by gcongr
      _ = 4 * L * P ^ 2 * σ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end Global

end TauCeti
