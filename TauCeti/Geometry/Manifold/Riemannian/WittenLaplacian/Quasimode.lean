/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.HarmonicOscillator
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Isometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.WittenLaplacian.Quasimode
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic

/-!
# Quasimodes of the Witten Laplacian in isometric Morse charts

Let `f` be a smooth function on an oriented Riemannian manifold `M` of dimension `n`, and
`Δ_t = Δ + t K_f + t² |df|²` its Witten Laplacian (`TauCeti.wittenLaplacian`). In Witten's
analytic proof of the Morse inequalities, the number of eigenvalues of `Δ_t` on `k`-forms that
stay bounded, or even tend to zero, as `t → ∞` is compared with the number of critical points of
`f` of Morse index `k`. This file proves the lower bound for that count, in the form of a
statement about the quadratic form of `Δ_t` on compactly supported smooth forms: near each critical
point of index `k` there is a *quasimode*, a nonzero compactly supported `k`-form whose energy
`∫_M ⟨Δ_t α, α⟩ vol` is an arbitrarily small multiple of its squared norm `∫_M |α|² vol` for all
large `t`, and quasimodes at different critical points span a space of that dimension.

We work, as for the gap above the low-lying spectrum, near critical points at which the metric is
Euclidean and `f` is a nondegenerate quadratic form. An *isometric Morse chart* is an
orientation-preserving local Riemannian isometry `φ : U → M` which is an open embedding, from an
open subset `U` of a Euclidean space `V` with its standard metric, in which `f ∘ φ` is the
quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2` for an orthonormal basis `(eᵢ)` of `V`, with every
`aᵢ ≠ 0`; its Morse index is `#{i | aᵢ < 0}`.

* **On `V`.** If `f` is the quadratic model on a ball `B(p, r)`, the cut-off Gaussian ground state
  `θ(x) π^{-n/4} e^{-t ∑ᵢ |aᵢ| ⟨eᵢ, x - p⟩² / 2} e^{s₀}` of the harmonic-oscillator model, where
  `θ` is a bump function equal to `1` near `p` and supported in `B(p, r)` and `e^{s₀}` is the
  coframe form of the index set `s₀ = {i | aᵢ < 0}`, is a quasimode in the degree of the Morse
  index
  (`OrthonormalBasis.eventually_exists_integralTopForm_inner_wittenLaplacian_model_le`). Its
  coordinate form is the coordinate quasimode of
  `TauCeti.exists_forall_integral_sum_euclideanWittenLaplacian_smul_mul_le`, and the quadratic form
  of `Δ_t` and the `L²` norm are read in coordinates by
  `OrthonormalBasis.integralTopForm_inner_wittenLaplacian_model_eq_integral`.
* **In an isometric Morse chart.** The quasimode on `V`, restricted to `U` and transported to `M`
  along `φ` (`TauCeti.compactlySupportedForms.exists_mpullback_eq_of_isLocalDiffeomorph`), is a
  quasimode on `M` supported in the image of `φ`
  (`TauCeti.IsLocalRiemannianIsometry.eventually_exists_integralTopForm_inner_wittenLaplacian_le`):
  both the quadratic form of `Δ_t` and the `L²` norm are transported along `φ` and along the
  inclusion of `U` in `V`
  (`TauCeti.IsLocalRiemannianIsometry.integralTopForm_inner_wittenLaplacian_mpullback`).
* **Several charts.** Quasimodes in isometric Morse charts of index `k` with pairwise disjoint
  images have pairwise disjoint supports. Since `Δ_t` is a local operator they are orthogonal for
  both quadratic forms, so they span a space of dimension the number of charts on which the
  quadratic form of `Δ_t` is at most `ε` times the squared norm, for all large `t`
  (`TauCeti.eventually_exists_finrank_eq_integralTopForm_inner_wittenLaplacian_le`).

By min-max, for a self-adjoint realization of `Δ_t` whose quadratic form extends this one, the
dimension count is a lower bound on the number of eigenvalues of `Δ_t` at most `ε` in degree `k`.
The complementary bound, in the degrees that are not Morse indices, rests on the
harmonic-oscillator gap
(`OrthonormalBasis.two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model`).
As in the Euclidean statement, these are statements about the quadratic form on compactly supported
smooth forms, and the given charts need not exhaust the critical points of `f`.

## Main results

* `OrthonormalBasis.eventually_exists_integralTopForm_inner_wittenLaplacian_model_le`: a quasimode
  of the Witten Laplacian of a Euclidean space near a nondegenerate quadratic critical point.
* `TauCeti.IsLocalRiemannianIsometry.eventually_exists_integralTopForm_inner_wittenLaplacian_le`:
  a quasimode supported in an isometric Morse chart.
* `TauCeti.eventually_exists_finrank_eq_integralTopForm_inner_wittenLaplacian_le`: a space of
  quasimodes whose dimension is the number of given isometric Morse charts of index `k` with
  pairwise disjoint images.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (the upper bound on the low-lying eigenvalues by cut-off harmonic-oscillator ground
  states).
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle Filter Function Metric Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace OrthonormalBasis

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k l : ℕ} [Fact (finrank ℝ V = n)] {ι : Type*} [Fintype ι] [LinearOrder ι]
  (b : OrthonormalBasis ι ℝ V) (o : Orientation ℝ V (Fin n))

/-- The coordinate quasimode at a nondegenerate quadratic critical point on `V`: a smooth bump
function `θ` on `V`, supported in the closed ball of radius `r / 2` around `p`, such that in the
coordinates of `b`, for all large `t`, the cut-off ground state `θ Ψ_t`, with
`Ψ_t = Ψ_{0, s₀}(· - p)` and `s₀ = {i | aᵢ < 0}`, is nonzero in `L²` and has energy at most `ε`
times its squared norm. -/
private theorem exists_contDiff_forall_integral_sum_euclideanWittenLaplacian_le {f : V → ℝ}
    {a : ι → ℝ} {p : V} {f₀ r : ℝ} (hr : 0 < r)
    (hf : EqOn f (fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p))) (ball p r))
    (ha : ∀ i, a i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : V → ℝ, ContDiff ℝ ∞ θ ∧ tsupport θ ⊆ closedBall p (r / 2) ∧ ∃ T, ∀ t, T ≤ t →
      0 < ∫ y, ∑ s, ((fun z ↦ θ (b.toBasis.equivFunL.symm z)) • fun z ↦
          diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
            (z - b.toBasis.equivFunL p)) y s *
        ((fun z ↦ θ (b.toBasis.equivFunL.symm z)) • fun z ↦
          diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
            (z - b.toBasis.equivFunL p)) y s ∧
      ∫ y, ∑ s, euclideanWittenLaplacian (fun z ↦ f (b.toBasis.equivFunL.symm z)) t
          ((fun z ↦ θ (b.toBasis.equivFunL.symm z)) • fun z ↦ diagonalQuadraticWittenEigenform
            a t 0 (Finset.univ.filter fun i ↦ a i < 0) (z - b.toBasis.equivFunL p)) y s *
        ((fun z ↦ θ (b.toBasis.equivFunL.symm z)) • fun z ↦ diagonalQuadraticWittenEigenform
          a t 0 (Finset.univ.filter fun i ↦ a i < 0) (z - b.toBasis.equivFunL p)) y s ≤
      ε * ∫ y, ∑ s, ((fun z ↦ θ (b.toBasis.equivFunL.symm z)) • fun z ↦
        diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (z - b.toBasis.equivFunL p)) y s ^ 2 := by
  set s₀ : Finset ι := Finset.univ.filter fun i ↦ a i < 0
  -- A bump function `θ`, equal to `1` on the closed ball of radius `r / 4` around `p` and
  -- supported in that of radius `r / 2`; in coordinates it is `1` on a ball around `p`.
  let θ : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hθp : b.toBasis.equivFunL.symm ⁻¹' closedBall p θ.rIn ∈ 𝓝 (b.toBasis.equivFunL p) :=
    b.toBasis.equivFunL.symm.continuous.continuousAt.preimage_mem_nhds (by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact closedBall_mem_nhds p θ.rIn_pos)
  obtain ⟨ρ, hρ, hρθ⟩ := Metric.mem_nhds_iff.1 hθp
  -- Where `θ` does not vanish, the coordinate function is the translated quadratic model.
  have hfθ : ∀ y, θ (b.toBasis.equivFunL.symm y) ≠ 0 →
      (fun z ↦ f (b.toBasis.equivFunL.symm z)) =ᶠ[𝓝 y]
        fun z ↦ f₀ + diagonalQuadratic a (z - b.toBasis.equivFunL p) := by
    intro y hy
    have hyr : b.toBasis.equivFunL.symm y ∈ ball p r :=
      ball_subset_ball (show r / 2 ≤ r by linarith) (θ.support_eq ▸ Function.mem_support.2 hy)
    filter_upwards [b.toBasis.equivFunL.symm.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds hyr)] with z hz
    rw [hf hz]
    simp only [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  have hθc := θ.hasCompactSupport.comp_homeomorph b.toBasis.equivFunL.symm.toHomeomorph
  obtain ⟨T, hT⟩ := exists_forall_integral_sum_euclideanWittenLaplacian_smul_mul_le ha hρ
    (θ := fun y ↦ θ (b.toBasis.equivFunL.symm y))
    (θ.contDiff.comp b.toBasis.equivFunL.symm.contDiff) hθc
    (fun y hy ↦ θ.one_of_mem_closedBall (hρθ hy)) hfθ hε
  refine ⟨θ, θ.contDiff, θ.tsupport_eq.le, max T 0, fun t ht ↦
    ⟨?_, hT t (le_of_max_le_left ht)⟩⟩
  -- The integrand `∑ₛ G(y)ₛ²`, for the cut-off ground state `G`, is continuous, compactly
  -- supported, nonnegative, and positive at the coordinates of `p`, where `G = Ψ_{0, s₀}(0) ≠ 0`.
  set G : (ι → ℝ) → Finset ι → ℝ := (fun z ↦ θ (b.toBasis.equivFunL.symm z)) • fun z ↦
    diagonalQuadraticWittenEigenform a t 0 s₀ (z - b.toBasis.equivFunL p)
  have hG : Continuous G := ((θ.contDiff (n := 0)).comp b.toBasis.equivFunL.symm.contDiff).smul
    ((contDiff_diagonalQuadraticWittenEigenform a t 0 s₀).comp
      (contDiff_id.sub contDiff_const)) |>.continuous
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := b.toBasis.equivFunL p)
    (continuous_finsetSum _ fun s _ ↦ ((continuous_apply s).comp hG).mul
      ((continuous_apply s).comp hG)) (hθc.mono fun y hy h ↦ hy ?_)
    (fun y ↦ Finset.sum_nonneg fun s _ ↦ mul_self_nonneg _) ?_
  · have hθy : θ (b.toBasis.equivFunL.symm y) = 0 := h
    simp only [G, Pi.smul_apply', hθy, zero_smul, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  · have hG0 : G (b.toBasis.equivFunL p) s₀ ≠ 0 := by
      simp only [G, Pi.smul_apply', ContinuousLinearEquiv.symm_apply_apply,
        θ.one_of_mem_closedBall (mem_closedBall_self θ.rIn_pos.le), sub_self,
        diagonalQuadraticWittenEigenform_zero_apply a (le_of_max_le_right ht), Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, mul_one, one_mul]
      positivity
    exact fun h0 ↦ hG0 (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      mul_self_nonneg _).1 h0 s₀ (Finset.mem_univ _)))

/-- A smooth function `g` times the coframe form `e^s` of an index set `s` of cardinality `k` is a
smooth `k`-form on `V`, supported in the support of `g`, with coordinates `g(x) e^s` at `x`. -/
private theorem exists_smoothForm_alternatingFormCoeffs_eq_smul_single {s : Finset ι}
    (hs : s.card = k) {g : V → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ β : SmoothForm 𝓘(ℝ, V) V ℝ k,
      _root_.tsupport (α := V [⋀^Fin k]→L[ℝ] ℝ) β.val ⊆ tsupport g ∧
        ∀ x, b.alternatingFormCoeffs k (β.val x) = g x • Pi.single s 1 := by
  obtain ⟨η, hη⟩ := b.exists_alternatingFormCoeffs_eq_single hs
  exact ⟨⟨fun x ↦ g x • η,
    (isSmoothForm_modelSpace_iff.2 (hg.smul contDiff_const)).mem_smoothBundleForms⟩,
    tsupport_smul_subset_left _ _, fun x ↦ by rw [← hη, ← map_smul]⟩

/-- **A quasimode of the Witten Laplacian of a Euclidean space.** Let `f` be, on the ball
`B(p, r)`, the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2` in the orthonormal basis `(eᵢ)`, with
every `aᵢ ≠ 0`, and let `k = #{i | aᵢ < 0}` be its Morse index. For every `ε > 0`, for all large
`t` there is a compactly supported smooth `k`-form `β` on `V`, supported in `B(p, r)`, with
`∫_V |β|² vol > 0` and `∫_V ⟨Δ_t β, β⟩ vol ≤ ε ∫_V |β|² vol`, for the Witten Laplacian `Δ_t` of
`V` with the constant orientation `o` and the standard Riemannian metric. The form `β` is the
Gaussian ground state of the harmonic-oscillator model cut off by a bump function. -/
theorem eventually_exists_integralTopForm_inner_wittenLaplacian_model_le
    {f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} {a : ι → ℝ} {p : V} {f₀ r : ℝ} (hr : 0 < r)
    (hf : EqOn f (fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p))) (ball p r))
    (ha : ∀ i, a i ≠ 0) (hkl : k + l = n) (hk : (Finset.univ.filter fun i ↦ a i < 0).card = k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∃ β ∈ compactlySupportedForms 𝓘(ℝ, V) V k,
      _root_.tsupport (α := V [⋀^Fin k]→L[ℝ] ℝ) β.val ⊆ ball p r ∧
      0 < integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (β.val x) (β.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) ∧
      integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k
          ((wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl β).val x)
          (β.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) ≤
        ε * integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
          ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
          (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (β.val x) (β.val x) •
            riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
              ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) := by
  set s₀ : Finset ι := Finset.univ.filter fun i ↦ a i < 0
  obtain ⟨θ, hθ, hθp, T, hT⟩ :=
    b.exists_contDiff_forall_integral_sum_euclideanWittenLaplacian_le hr hf ha hε
  filter_upwards [eventually_ge_atTop T] with t hTt
  -- The cut-off ground state `F = θ Ψ_t`, with `Ψ_t = Ψ_{0, s₀}(· - p)` in coordinates, is a
  -- multiple of the constant coordinate vector of `s₀`. It is the coordinate form of `β`.
  set Ψ : (ι → ℝ) → Finset ι → ℝ :=
    fun y ↦ diagonalQuadraticWittenEigenform a t 0 s₀ (y - b.toBasis.equivFunL p)
  have hΨ (y) : Ψ y = Ψ y s₀ • Pi.single s₀ 1 := by simp [Ψ, diagonalQuadraticWittenEigenform_apply]
  have hΨc : ContDiff ℝ ∞ Ψ :=
    (contDiff_diagonalQuadraticWittenEigenform a t 0 s₀).comp (contDiff_id.sub contDiff_const)
  set F : (ι → ℝ) → Finset ι → ℝ := (fun y ↦ θ (b.toBasis.equivFunL.symm y)) • Ψ
  obtain ⟨β, hβθ, hβc⟩ := b.exists_smoothForm_alternatingFormCoeffs_eq_smul_single hk
    (hθ.mul ((contDiff_apply ℝ (fun _ : Finset ι ↦ ℝ) s₀).comp
      (hΨc.comp b.toBasis.equivFunL.contDiff)))
  replace hβθ := hβθ.trans (tsupport_mul_subset_left.trans hθp)
  have hβ : β ∈ compactlySupportedForms 𝓘(ℝ, V) V k := by
    rw [mem_compactlySupportedForms]
    exact (isCompact_closedBall p (r / 2)).of_isClosed_subset (isClosed_tsupport _) hβθ
  have hcoeff (y) : b.alternatingFormCoeffs k (β.val (b.toBasis.equivFunL.symm y)) = F y := by
    simp only [hβc, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, F,
      Pi.smul_apply']
    conv_rhs => rw [hΨ y]
    rw [smul_smul]
  have hQ := b.integralTopForm_inner_wittenLaplacian_model_eq_integral o f t hkl hβ
  have hN := b.integralTopForm_alternatingFormInner_model_eq_integral o hβ (β := β)
  rw [funext hcoeff] at hQ
  simp only [hcoeff] at hQ hN
  refine ⟨β, hβ, hβθ.trans (closedBall_subset_ball (by linarith)), ?_, ?_⟩
  · rw [hN]
    exact (hT t hTt).1
  · rw [hQ, hN]
    refine (hT t hTt).2.trans_eq ?_
    simp only [sq]
    rfl

end OrthonormalBasis

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

/-- Nonzero smooth forms with pairwise disjoint topological supports are linearly independent. -/
private theorem linearIndependent_of_pairwise_disjoint_tsupport [IsManifold I 1 M] {P : Type*}
    [Finite P] {α : P → SmoothForm I M ℝ k}
    (hα : Pairwise (Disjoint on fun j ↦ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (α j).val))
    (hne : ∀ j, α j ≠ 0) : LinearIndependent ℝ α := by
  have := Fintype.ofFinite P
  refine Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x, (α j).val x ≠ 0 := by
    by_contra! h
    exact hne j (Subtype.ext (funext h))
  -- At a point where `αⱼ` does not vanish, every other `αᵢ` vanishes.
  have hgx := congrArg (fun A : SmoothForm I M ℝ k ↦ A.val x) hg
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ZeroMemClass.coe_zero, Pi.zero_apply] at hgx
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [show (α i).val x = 0 from image_eq_zero_of_notMem_tsupport
        (Set.disjoint_right.1 (hα hij) (subset_tsupport _ hx)), smul_zero]) (by simp)] at hgx
  exact (smul_eq_zero.1 hgx).resolve_right hx

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- For forms `αⱼ` with pairwise disjoint topological supports and forms `βⱼ` supported in them,
the pointwise inner product of `∑ⱼ cⱼ βⱼ` and `∑ⱼ cⱼ αⱼ` is `∑ⱼ cⱼ² ⟨βⱼ, αⱼ⟩`. -/
private theorem alternatingFormInner_sum_smul_sum_smul {P : Type*} [Fintype P]
    {α β : P → RoughForm I M ℝ k}
    (hα : Pairwise (Disjoint on fun j ↦ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (α j)))
    (hβ : ∀ j, _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (β j) ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (α j))
    (c : P → ℝ) (x : M) :
    alternatingFormInner (TangentSpace I x) k (∑ j, c j • β j x) (∑ j, c j • α j x) =
      ∑ j, c j ^ 2 * alternatingFormInner (TangentSpace I x) k (β j x) (α j x) := by
  classical
  -- If `x` lies in the support of `αᵢ`, the other `αⱼ` and `βⱼ` vanish at `x`.
  have h0 : ∀ i j, i ≠ j → x ∈ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (α i) →
      α j x = 0 ∧ β j x = 0 := fun i j hij hx ↦
    have hx' : x ∉ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (α j) :=
      Set.disjoint_left.1 (hα hij) hx
    ⟨image_eq_zero_of_notMem_tsupport hx', image_eq_zero_of_notMem_tsupport fun h ↦ hx' (hβ j h)⟩
  by_cases hx : ∃ i, x ∈ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (α i)
  · obtain ⟨i, hi⟩ := hx
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [(h0 i j (Ne.symm hj) hi).2, smul_zero])
        (by simp),
      Finset.sum_eq_single i (fun j _ hj ↦ by rw [(h0 i j (Ne.symm hj) hi).1, smul_zero])
        (by simp),
      Finset.sum_eq_single i (fun j _ hj ↦ by rw [(h0 i j (Ne.symm hj) hi).1, map_zero, mul_zero])
        (by simp)]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  · simp only [not_exists] at hx
    have hαx (j : P) : α j x = 0 := image_eq_zero_of_notMem_tsupport (hx j)
    have hβx (j : P) : β j x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx j (hβ j h)
    simp [hαx, hβx]

variable [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n l : ℕ} [Fact (finrank ℝ V = n)] {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace IsLocalRiemannianIsometry

omit [T2Space M] [Fact (finrank ℝ V = n)] in
/-- Transport along an isometric chart `φ : U → M`: if a form `α` on `M` supported in the image
of `φ` and a form `β` on `V` supported in `U` restrict to the same form on `U`, and `f ∘ φ` is the
restriction of `g` to `U`, then `α` and `β` have the same `L²` norm, and the Witten Laplacians of
`f` and `g` have the same quadratic form at `α` and `β`. -/
private theorem integralTopForm_inner_eq_and_integralTopForm_inner_wittenLaplacian_eq
    {U : Opens V} {φ : U → M} (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ)
    (hφ' : Topology.IsOpenEmbedding φ) (o : Manifold.Orientation I M (Fin n))
    (oV : Manifold.Orientation 𝓘(ℝ, V) V (Fin n))
    (ho : ∀ x, (oV.restrict U).IsOrientationPreservingAt o φ x) {f : C^∞⟮I, M; ℝ⟯}
    {g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯}
    (hfg : f.comp ⟨φ, hφ.contMDiff⟩ = g.comp ⟨Subtype.val, contMDiff_subtypeVal⟩)
    (t : ℝ) (hkl : k + l = n) {α : SmoothForm I M ℝ k} {β : SmoothForm 𝓘(ℝ, V) V ℝ k}
    (hα : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ range φ)
    (hβ : _root_.tsupport (α := V [⋀^Fin k]→L[ℝ] ℝ) β.val ⊆ U)
    (hαβ : SmoothForm.mpullback φ hφ.contMDiff α =
      SmoothForm.mpullback (Subtype.val : U → V) contMDiff_subtypeVal β) :
    integralTopForm o (fun x ↦
      alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) • riemannianVolumeForm o x) =
      integralTopForm oV (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (β.val x) (β.val x) •
          riemannianVolumeForm oV x) ∧
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
      ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) =
      integralTopForm oV (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k
        ((wittenLaplacian oV g t hkl β).val x) (β.val x) • riemannianVolumeForm oV x) := by
  have hι := IsLocalRiemannianIsometry.subtype_val (I := 𝓘(ℝ, V)) U
  have hιo := oV.isOrientationPreservingAt_restrict U
  -- The top forms `⟨A, α⟩ vol` on `M` are supported in the image of `φ`.
  have hsupp (A : RoughForm I M ℝ k) :
      _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) (fun x ↦
        alternatingFormInner (TangentSpace I x) k (A x) (α.val x) • riemannianVolumeForm o x) ⊆
        range φ := by
    simp_rw [alternatingFormInner_comm (A _)]
    exact (RoughForm.tsupport_inner_smul_riemannianVolumeForm_subset o α.val A).trans hα
  -- The top forms `⟨A, β⟩ vol` on `V` are supported in `U`.
  have hsuppβ (A : RoughForm 𝓘(ℝ, V) V ℝ k) :
      _root_.tsupport (α := V [⋀^Fin n]→L[ℝ] ℝ) (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (A x) (β.val x) •
          riemannianVolumeForm oV x) ⊆ range (Subtype.val : U → V) := by
    simp_rw [alternatingFormInner_comm (A _)]
    exact (RoughForm.tsupport_inner_smul_riemannianVolumeForm_subset oV β.val A).trans
      fun x hx ↦ ⟨⟨x, hβ hx⟩, rfl⟩
  -- Transport both integrals from `M` to `U` along `φ`, and then from `U` to `V`.
  refine ⟨?_, ?_⟩
  · rw [← hφ.integralTopForm_inner_mpullback hφ' ho (hsupp _),
      ← SmoothForm.coe_mpullback φ hφ.contMDiff α, hαβ, SmoothForm.coe_mpullback,
      hι.integralTopForm_inner_mpullback U.isOpenEmbedding' hιo (hsuppβ _)]
  · rw [← hφ.integralTopForm_inner_wittenLaplacian_mpullback hφ' ho f t hkl (hsupp _), hfg, hαβ,
      hι.integralTopForm_inner_wittenLaplacian_mpullback U.isOpenEmbedding' hιo g t hkl
        (hsuppβ _)]

/-- **A quasimode of the Witten Laplacian in an isometric Morse chart.** Let `φ : U → M` be an
orientation-preserving local Riemannian isometry which is an open embedding, from an open subset
`U` of a Euclidean space `V` (with its standard metric and the constant orientation `oV`) into a
Hausdorff manifold, in which `f ∘ φ` is the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2` in an
orthonormal basis `(eᵢ)` of `V`, with `p ∈ U` and every `aᵢ ≠ 0`, and let `k = #{i | aᵢ < 0}` be
its Morse index. For every `ε > 0`, for all large `t` there is a compactly supported smooth
`k`-form `α` on `M`, supported in the image of `φ`, with `∫_M |α|² vol > 0` and
`∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`. -/
theorem eventually_exists_integralTopForm_inner_wittenLaplacian_le
    {U : Opens V} {φ : U → M} (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ)
    (hφ' : Topology.IsOpenEmbedding φ) (o : Manifold.Orientation I M (Fin n))
    (oV : Orientation ℝ V (Fin n))
    (ho : ∀ x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict U)
        |>.IsOrientationPreservingAt o φ x)
    (b : OrthonormalBasis ι ℝ V) {f : C^∞⟮I, M; ℝ⟯} {a : ι → ℝ} {p : V} {f₀ : ℝ}
    (hf : ∀ y : U, f (φ y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - p)))
    (hp : p ∈ U) (ha : ∀ i, a i ≠ 0) (hkl : k + l = n)
    (hk : (Finset.univ.filter fun i ↦ a i < 0).card = k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∃ α ∈ compactlySupportedForms I M k,
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ range φ ∧
      0 < integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
          riemannianVolumeForm o x) ∧
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
        ε * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 U.isOpen p hp
  -- The quadratic model, as a smooth function on `V`; `f ∘ φ` is its restriction to `U`.
  let g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯ := ⟨fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p)),
    (contDiff_const.add ((contDiff_diagonalQuadratic a).comp
      (b.toBasis.equivFunL.contDiff.comp (contDiff_id.sub contDiff_const)))).contMDiff⟩
  have hfg : f.comp ⟨φ, hφ.contMDiff⟩ = g.comp ⟨Subtype.val, contMDiff_subtypeVal⟩ := by
    ext y
    exact hf y
  -- `φ` is an injective local diffeomorphism, along which forms on `U` are transported to `M`.
  have hφd : IsLocalDiffeomorph 𝓘(ℝ, V) I ∞ φ :=
    isLocalDiffeomorph_of_mfderiv_eq hφ.contMDiff (by simp) hφ.isInvertible_mfderiv
  filter_upwards [b.eventually_exists_integralTopForm_inner_wittenLaplacian_model_le oV (f := g)
    hr (fun _ _ ↦ rfl) ha hkl hk hε] with t ⟨β, hβ, hβr, hβpos, hβle⟩
  -- Restrict the quasimode `β` on `V` to `U` and transport it to `M` along `φ`.
  obtain ⟨α, hα, hαφ, hαβ⟩ := compactlySupportedForms.exists_mpullback_eq_of_isLocalDiffeomorph hφd
    hφ'.injective (SmoothForm.mpullback_subtypeVal_mem_compactlySupportedForms
      ((mem_compactlySupportedForms 𝓘(ℝ, V)).1 hβ) (hβr.trans hrU))
  obtain ⟨hN, hQ⟩ := integralTopForm_inner_eq_and_integralTopForm_inner_wittenLaplacian_eq hφ hφ' o
    _ ho hfg t hkl hαφ (hβr.trans hrU) hαβ
  exact ⟨α, hα, hαφ, hN ▸ hβpos, hQ ▸ hN ▸ hβle⟩

end IsLocalRiemannianIsometry

/-- **A space of quasimodes of the Witten Laplacian.** Let `φⱼ : Uⱼ → M`, for `j` in a finite
type `P`, be isometric Morse charts of Morse index `k` with pairwise disjoint images in a Hausdorff
manifold `M`: orientation-preserving local Riemannian isometries which are open embeddings, from
open subsets `Uⱼ` of a Euclidean space `V`, in which `f ∘ φⱼ` is the quadratic model
`f₀ⱼ + ∑ᵢ aⱼᵢ ⟨eⱼᵢ, y - xⱼ⟩² / 2`, with `xⱼ ∈ Uⱼ`, every `aⱼᵢ ≠ 0` and `#{i | aⱼᵢ < 0} = k`.
For every `ε > 0`, for all large `t` there is a space of compactly supported smooth `k`-forms of
dimension `#P` on which `∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`. -/
theorem eventually_exists_finrank_eq_integralTopForm_inner_wittenLaplacian_le
    (o : Manifold.Orientation I M (Fin n)) (oV : Orientation ℝ V (Fin n)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + l = n) {P : Type*} [Fintype P] {U : P → Opens V} {φ : (j : P) → U j → M}
    (hφ : ∀ j, IsLocalRiemannianIsometry 𝓘(ℝ, V) I (φ j))
    (hφ' : ∀ j, Topology.IsOpenEmbedding (φ j))
    (ho : ∀ j x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict (U j))
        |>.IsOrientationPreservingAt o (φ j) x)
    (hdisj : Pairwise (Disjoint on fun j ↦ range (φ j)))
    (b : P → OrthonormalBasis ι ℝ V) {a : P → ι → ℝ} {x₀ : P → V} {f₀ : P → ℝ}
    (hf : ∀ j (y : U j),
      f (φ j y) = f₀ j + diagonalQuadratic (a j) ((b j).toBasis.equivFunL ((y : V) - x₀ j)))
    (hx₀ : ∀ j, x₀ j ∈ U j) (ha : ∀ j i, a j i ≠ 0)
    (hk : ∀ j, (Finset.univ.filter fun i ↦ a j i < 0).card = k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∃ W : Submodule ℝ (SmoothForm I M ℝ k), finrank ℝ W = Fintype.card P ∧
      W ≤ compactlySupportedForms I M k ∧ ∀ α ∈ W,
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
            ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
          ε * integralTopForm o (fun x ↦
            alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
              riemannianVolumeForm o x) := by
  filter_upwards [eventually_all.2 fun j ↦
    (hφ j).eventually_exists_integralTopForm_inner_wittenLaplacian_le (hφ' j) o oV (ho j) (b j)
      (hf j) (hx₀ j) (ha j) hkl (hk j) hε] with t ht
  choose α hα hαφ hαpos hαle using ht
  have hαT : Pairwise (Disjoint on fun j ↦ _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (α j).val) :=
    fun i j hij ↦ (hdisj hij).mono (hαφ i) (hαφ j)
  have hval (c : P → ℝ) (x : M) : (∑ j, c j • α j).val x = ∑ j, c j • (α j).val x := by
    simp [Finset.sum_apply]
  -- Each quasimode is nonzero, so by their disjoint supports they are linearly independent.
  have hli : LinearIndependent ℝ α := linearIndependent_of_pairwise_disjoint_tsupport hαT
    fun j h ↦ (hαpos j).ne' (by
      simp only [h, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, zero_smul]
      exact integralTopForm_zero o)
  refine ⟨Submodule.span ℝ (range α), finrank_span_eq_card hli,
    Submodule.span_le.2 (range_subset_iff.2 hα), fun A hA ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hA
  -- The quasimodes are orthogonal for both quadratic forms, since `Δ_t` preserves supports.
  have hsplit (β : P → SmoothForm I M ℝ k)
      (hβ : ∀ j, _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (β j).val ⊆
        _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (α j).val) :
      (fun x ↦ alternatingFormInner (TangentSpace I x) k (∑ j, c j • (β j).val x)
          (∑ j, c j • (α j).val x) • riemannianVolumeForm o x) =
        ∑ j, c j ^ 2 • fun x ↦ alternatingFormInner (TangentSpace I x) k ((β j).val x)
          ((α j).val x) • riemannianVolumeForm o x := by
    funext x
    simp only [alternatingFormInner_sum_smul_sum_smul hαT hβ, Finset.sum_smul, Finset.sum_apply,
      Pi.smul_apply, mul_smul]
  have hΔ (x : M) : (wittenLaplacian o f t hkl (∑ j, c j • α j)).val x =
      ∑ j, c j • (wittenLaplacian o f t hkl (α j)).val x := by
    simp [map_sum, Finset.sum_apply]
  -- Top forms `⟨A, B⟩ vol` with `A` compactly supported are integrable.
  have hint {A : SmoothForm I M ℝ k} (hA : A ∈ compactlySupportedForms I M k)
      (B : SmoothForm I M ℝ k) : IntegrableTopForm (fun x ↦
        alternatingFormInner (TangentSpace I x) k (A.val x) (B.val x) • riemannianVolumeForm o x) :=
    (SmoothForm.isSmoothForm_inner_smul_riemannianVolumeForm o hkl A B).integrableTopForm
      (RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o A.val B.val
        ((mem_compactlySupportedForms I).1 hA))
      (Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm))
  simp only [hΔ, hval]
  rw [hsplit _ fun j ↦ tsupport_wittenLaplacian_subset o f t hkl (α j),
    hsplit α fun _ ↦ subset_rfl,
    integralTopForm_sum o _ _ fun j _ ↦
      (hint (wittenLaplacian_mem_compactlySupportedForms o f t hkl (hα j)) _).smul _,
    integralTopForm_sum o _ _ fun j _ ↦ (hint (hα j) _).smul _,
    Finset.mul_sum]
  simp only [integralTopForm_smul, mul_left_comm ε]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hαle j) (sq_nonneg _)

end TauCeti
