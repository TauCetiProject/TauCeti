/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WittenLaplacian.Quasimode
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.HarmonicOscillator
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral
import TauCeti.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Topology.Algebra.Support

/-!
# Quasimodes of the Witten Laplacian in isometric Morse charts

Let `f` be a smooth function on an oriented Riemannian manifold `M` of dimension `n`, and
`Δ_t = Δ + t K_f + t² |df|²` its Witten Laplacian (`TauCeti.wittenLaplacian`). Witten's analytic
proof of the Morse inequalities compares, for large `t`, the number of low-lying eigenvalues of
`Δ_t` in degree `m` with the number of critical points of `f` of Morse index `m`. This file proves
the lower bound, in the form of a statement about the quadratic form of `Δ_t` on compactly
supported smooth forms: near critical points where the metric is Euclidean and `f` is a
nondegenerate quadratic model, the cut-off ground states of the harmonic-oscillator models span,
in degree `m`, a space of dimension the number of these critical points of index `m`, on which
`∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`, for any `ε > 0` and all large `t`. The linear-in-`t` gap
in the other degrees is
`TauCeti.eventually_forall_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`.

An *isometric Morse chart* is, as in `TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Gap`,
an orientation-preserving local Riemannian isometry `φ : U → M` which is an open embedding, from an
open subset `U` of a Euclidean space `V`, in which `f ∘ φ` is the quadratic model
`f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2` for an orthonormal basis `(eᵢ)` of `V`. Its Morse index is the
number of negative `aᵢ`.

* **On a Euclidean space.** In the linear coordinates of `(eᵢ)`, the Gaussian ground state of the
  model, cut off near `p`, is a quasimode of the coordinate Witten Laplacian
  (`TauCeti.exists_forall_integral_sum_euclideanWittenLaplacian_smul_mul_le`). It is the coordinate
  form of the form `θ Ψ_t e^{s₀}` on `V`, where `e^{s₀}` is the constant form of the coframe with
  the multi-index `s₀ = {i | aᵢ < 0}` (`OrthonormalBasis.exists_alternatingFormCoeffs_eq_single`).
  Reading the quadratic form of the Witten Laplacian of `V` in coordinates
  (`OrthonormalBasis.integralTopForm_inner_wittenLaplacian_model_eq_integral`) shows that this form
  is a quasimode of `Δ_t` on `V`, supported near `p` and nonzero at `p` (in the namespace
  `OrthonormalBasis`, `exists_forall_exists_integralTopForm_inner_wittenLaplacian_model_le`).
* **In an isometric Morse chart.** The quasimode on `V`, supported in `U`, is transplanted to `M`
  along `φ` (`TauCeti.compactlySupportedForms.exists_mpullback_eq_of_isLocalDiffeomorph`). Both
  integrals are transported along `φ` and along the inclusion of `U` in `V`
  (`TauCeti.IsLocalRiemannianIsometry.integralTopForm_inner_wittenLaplacian_mpullback`), so the
  transplanted form is a quasimode of `Δ_t` on `M`, supported in the image of `φ` (in the
  namespace `TauCeti.IsLocalRiemannianIsometry`,
  `exists_forall_exists_integralTopForm_inner_wittenLaplacian_le`).
* **Forms with disjoint supports.** `Δ_t` is a local operator, so it does not mix forms with
  disjoint supports (`TauCeti.alternatingFormInner_wittenLaplacian_sum_smul_of_notMem_tsupport`),
  and the span of linearly independent quasimodes with disjoint supports is a space of the same
  dimension on which the quadratic form of `Δ_t` is small
  (`TauCeti.exists_finrank_eq_forall_integralTopForm_inner_wittenLaplacian_le`).
* **The low-energy space.** For finitely many isometric Morse charts with pairwise disjoint images,
  the quasimodes at the charts of index `m` have disjoint supports. They are linearly independent,
  since each one is nonzero at the centre of its chart, where the others vanish. Their span is the
  required space
  (`TauCeti.eventually_exists_finrank_eq_forall_integralTopForm_inner_wittenLaplacian_le`).

As in the Euclidean statement
`TauCeti.exists_forall_exists_finrank_eq_forall_integral_sum_euclideanWittenLaplacian_mul_le`,
this is a statement about the quadratic form on compactly supported smooth forms. For a self-adjoint
realization of `Δ_t` whose quadratic form extends this one, min-max turns it into a lower bound on
the number of eigenvalues at most `ε` in degree `m`. Critical points of `f` outside the given
charts, if any, are not counted.

## Main results

* `exists_forall_exists_integralTopForm_inner_wittenLaplacian_model_le` (in the
  `OrthonormalBasis` namespace): a quasimode of the Witten Laplacian of a Euclidean space at a
  nondegenerate quadratic critical point.
* `exists_forall_exists_integralTopForm_inner_wittenLaplacian_le` (in the
  `TauCeti.IsLocalRiemannianIsometry` namespace): a quasimode of the Witten Laplacian of `M`,
  supported in an isometric Morse chart.
* `TauCeti.exists_finrank_eq_forall_integralTopForm_inner_wittenLaplacian_le`: the span of
  quasimodes with disjoint supports.
* `TauCeti.eventually_exists_finrank_eq_forall_integralTopForm_inner_wittenLaplacian_le`: in
  degree `m`, the quadratic form of `Δ_t` is at most `ε` times the squared `L²` norm on a space of
  compactly supported smooth forms whose dimension is the number of charts of Morse index `m`.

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

open Bundle Filter Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n m l : ℕ} [Fact (finrank ℝ V = n)] {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace TauCeti

/-- The pointwise inner product of forms scales by the square of a common scalar. -/
private theorem alternatingFormInner_smul_smul {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (c : ℝ) (A B : W [⋀^Fin m]→L[ℝ] ℝ) :
    alternatingFormInner W m (c • A) (c • B) = c ^ 2 * alternatingFormInner W m A B := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end TauCeti

namespace OrthonormalBasis

open TauCeti

variable (b : OrthonormalBasis ι ℝ V) (o : _root_.Orientation ℝ V (Fin n))

/-- For `t ≥ 0`, a smooth compactly supported cutoff `θ` times the translated ground state
`Ψ_{0,s₀}(y - y₀)` of the harmonic-oscillator model, read in the coordinates of `b`, is the
coordinate form of a compactly supported smooth form on `V`, nonzero wherever `θ` is. -/
private theorem exists_smoothForm_alternatingFormCoeffs_eq_smul {a : ι → ℝ}
    {θ : (ι → ℝ) → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) {t : ℝ} (ht : 0 ≤ t)
    (y₀ : ι → ℝ) (hm : (Finset.univ.filter fun i ↦ a i < 0).card = m) :
    ∃ β ∈ compactlySupportedForms 𝓘(ℝ, V) V m,
      _root_.tsupport (α := V [⋀^Fin m]→L[ℝ] ℝ) β.val ⊆
        b.toBasis.equivFunL ⁻¹' tsupport θ ∧
      (∀ x, θ (b.toBasis.equivFunL x) ≠ 0 → β.val x ≠ 0) ∧
      (fun z ↦ b.alternatingFormCoeffs m (β.val (b.toBasis.equivFunL.symm z))) =
        θ • fun y ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
          (y - y₀) := by
  set e := b.toBasis.equivFunL
  set s₀ := Finset.univ.filter fun i ↦ a i < 0
  -- A coefficient times the constant form `e^{s₀}` of the coframe.
  obtain ⟨η, hη⟩ := b.exists_alternatingFormCoeffs_eq_single hm
  set Ψ : (ι → ℝ) → Finset ι → ℝ := fun y ↦ diagonalQuadraticWittenEigenform a t 0 s₀ (y - y₀)
  set g : V → ℝ := fun x ↦ θ (e x) * Ψ (e x) s₀
  have hg : ContDiff ℝ ∞ g := (hθ.comp e.contDiff).mul (contDiff_pi.1
    (((contDiff_diagonalQuadraticWittenEigenform a t 0 s₀).comp
      (contDiff_id.sub contDiff_const)).comp e.contDiff) s₀)
  have hgc : HasCompactSupport g := (hθc.comp_homeomorph e.toHomeomorph).mul_right
  let β : SmoothForm 𝓘(ℝ, V) V ℝ m := ⟨(fun x ↦ g x • η : RoughForm 𝓘(ℝ, V) V ℝ m),
    (isSmoothForm_modelSpace_iff.2 (hg.smul contDiff_const)).mem_smoothBundleForms⟩
  refine ⟨β, (mem_compactlySupportedForms _).2 (hgc.smul_right (f' := fun _ ↦ η)),
    (tsupport_smul_subset_left _ _).trans ((tsupport_mul_subset_left).trans
      (tsupport_comp_eq_preimage θ e.toHomeomorph).subset), fun x hx ↦ ?_, funext fun z ↦ ?_⟩
  · -- The ground state is positive, and `η ≠ 0` since its coordinates are not.
    have hη₀ : η ≠ 0 := by
      rintro rfl
      simpa using congrFun hη s₀
    obtain ⟨c, hc, hcΨ⟩ := exists_pos_diagonalQuadraticWittenEigenform_sub_eq_smul a y₀ ht s₀ (e x)
    refine smul_ne_zero (mul_ne_zero hx ?_) hη₀
    simpa [Ψ, hcΨ] using hc.ne'
  · -- The ground state is its `s₀`-component times `dx^{s₀}`.
    have hΨ : Ψ z = Ψ z s₀ • Pi.single s₀ 1 := by
      obtain ⟨c, -, hcΨ⟩ := exists_pos_diagonalQuadraticWittenEigenform_sub_eq_smul a y₀ ht s₀ z
      simp [Ψ, hcΨ]
    simp only [β, g, map_smul, hη, ContinuousLinearEquiv.apply_symm_apply, Pi.smul_apply']
    conv_rhs => rw [hΨ]
    exact (smul_smul _ _ _).symm

/-- **A quasimode of the Witten Laplacian of a Euclidean space.** Let `f` be, on an open set `U`
containing `p`, the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, x - p⟩² / 2` in the orthonormal basis `(eᵢ)`,
with every `aᵢ ≠ 0`, and let `m = #{i | aᵢ < 0}` be its Morse index at `p`. Then for every `ε > 0`
and all large `t` there is a compactly supported smooth `m`-form `β` on `V`, supported in `U` and
nonzero at `p`, with `∫_V ⟨Δ_t β, β⟩ vol ≤ ε ∫_V |β|² vol`, for the Witten Laplacian `Δ_t` of `V`
with the constant orientation `o` and the standard Riemannian metric.

The form `β` is the Gaussian ground state of the model, cut off near `p`. -/
theorem exists_forall_exists_integralTopForm_inner_wittenLaplacian_model_le
    {f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} {a : ι → ℝ} {p : V} {f₀ : ℝ} {U : Set V} (hU : IsOpen U)
    (hpU : p ∈ U) (hf : ∀ x ∈ U, f x = f₀ + diagonalQuadratic a (b.toBasis.equivFunL (x - p)))
    (ha : ∀ i, a i ≠ 0) (hm : (Finset.univ.filter fun i ↦ a i < 0).card = m) (hml : m + l = n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ t, T ≤ t → ∃ β ∈ compactlySupportedForms 𝓘(ℝ, V) V m,
      _root_.tsupport (α := V [⋀^Fin m]→L[ℝ] ℝ) β.val ⊆ U ∧ β.val p ≠ 0 ∧
      integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
          ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
          (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) m
            ((wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
              ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hml β).val x)
            (β.val x) •
            riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
              ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) ≤
        ε * integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
          ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
          (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) m (β.val x) (β.val x) •
            riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
              ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) := by
  set e := b.toBasis.equivFunL
  -- A ball around `e p` in the coordinates of `b` whose preimage lies in `U`.
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hU.preimage e.symm.continuous) (e p)
    (by simpa using hpU)
  -- A cutoff equal to `1` near `e p`, supported in that ball.
  let θ : ContDiffBump (e p) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hθr : tsupport θ ⊆ Metric.ball (e p) r := by
    rw [θ.tsupport_eq]
    exact Metric.closedBall_subset_ball (show r / 2 < r by linarith)
  -- Near the support of `θ`, the coordinate function of `f` is the translated diagonal model.
  have hfθ : ∀ y, θ y ≠ 0 → (fun z ↦ f (e.symm z)) =ᶠ[𝓝 y]
      fun z ↦ f₀ + diagonalQuadratic a (z - e p) := fun y hy ↦ by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hθr (subset_tsupport _ hy))] with z hz
    rw [hf _ (hrU hz), map_sub, ContinuousLinearEquiv.apply_symm_apply]
  -- The cut-off ground state is a quasimode of the coordinate Witten Laplacian.
  obtain ⟨T, hT⟩ := exists_forall_integral_sum_euclideanWittenLaplacian_smul_mul_le ha
    (by positivity : 0 < r / 4) θ.contDiff θ.hasCompactSupport
    (fun y hy ↦ θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)) hfθ hε
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  -- The form on `V` whose coordinate form is the cut-off ground state.
  obtain ⟨β, hβ, hβθ, hβ0, hcoef⟩ := b.exists_smoothForm_alternatingFormCoeffs_eq_smul θ.contDiff
    θ.hasCompactSupport ((le_max_right _ _).trans ht) (e p) hm
  refine ⟨β, hβ, hβθ.trans fun x hx ↦ by simpa [e] using hrU (hθr hx), hβ0 p ?_, ?_⟩
  · -- At `p`, the cutoff is `1`.
    rw [θ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
    exact one_ne_zero
  · -- Read both integrals in the coordinates of `b`.
    rw [b.integralTopForm_inner_wittenLaplacian_model_eq_integral o f t hml hβ,
      b.integralTopForm_alternatingFormInner_model_eq_integral o hβ]
    have h := hT t ((le_max_left _ _).trans ht)
    rw [← hcoef] at h
    simp only [sq] at h
    exact h

end OrthonormalBasis

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

namespace IsLocalRiemannianIsometry

/-- **A quasimode of the Witten Laplacian in an isometric Morse chart.** Let `φ : U → M` be an
orientation-preserving local Riemannian isometry which is an open embedding into a Hausdorff
manifold, from an open subset `U` of a Euclidean space `V` (with its standard metric and the
constant orientation `oV`), in which `f ∘ φ` is the quadratic model
`f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - p⟩² / 2` in an orthonormal basis `(eᵢ)` of `V`, with `p ∈ U` and every
`aᵢ ≠ 0`. Let `m = #{i | aᵢ < 0}` be the Morse index of `f` at `φ p`. Then for every `ε > 0` and
all large `t` there is a compactly supported smooth `m`-form `α` on `M`, supported in the image of
`φ` and nonzero at `φ p`, with `∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`. -/
theorem exists_forall_exists_integralTopForm_inner_wittenLaplacian_le [T2Space M]
    {U : Opens V} {φ : U → M} (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ)
    (hφ' : Topology.IsOpenEmbedding φ) (o : Manifold.Orientation I M (Fin n))
    (oV : Orientation ℝ V (Fin n))
    (ho : ∀ x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict U)
        |>.IsOrientationPreservingAt o φ x)
    (b : OrthonormalBasis ι ℝ V) {f : C^∞⟮I, M; ℝ⟯} {a : ι → ℝ} {p : V} {f₀ : ℝ} (hpU : p ∈ U)
    (hf : ∀ y : U, f (φ y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - p)))
    (ha : ∀ i, a i ≠ 0) (hm : (Finset.univ.filter fun i ↦ a i < 0).card = m) (hml : m + l = n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ t, T ≤ t → ∃ α ∈ compactlySupportedForms I M m,
      _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) α.val ⊆ range φ ∧ α.val (φ ⟨p, hpU⟩) ≠ 0 ∧
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) m
          ((wittenLaplacian o f t hml α).val x) (α.val x) • riemannianVolumeForm o x) ≤
        ε * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace I x) m (α.val x) (α.val x) •
            riemannianVolumeForm o x) := by
  set oV' := Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
    ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)
  -- The quadratic model, as a smooth function on `V`; `f ∘ φ` is its restriction to `U`.
  let g : C^∞⟮𝓘(ℝ, V), V; ℝ⟯ := ⟨fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p)),
    (contDiff_const.add ((contDiff_diagonalQuadratic a).comp
      (b.toBasis.equivFunL.contDiff.comp (contDiff_id.sub contDiff_const)))).contMDiff⟩
  have hfg : f.comp ⟨φ, hφ.contMDiff⟩ = g.comp ⟨Subtype.val, contMDiff_subtypeVal⟩ := by
    ext y
    exact hf y
  -- A quasimode `β` on `V`, supported in `U`.
  obtain ⟨T, hT⟩ := b.exists_forall_exists_integralTopForm_inner_wittenLaplacian_model_le oV
    (f := g) U.isOpen hpU (fun _ _ ↦ rfl) ha hm hml hε
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨β, hβ, hβU, hβp, hβε⟩ := hT t ht
  -- Its restriction to `U`, transplanted to `M` along `φ`.
  obtain ⟨α, hα, hαφ, hαβ⟩ := compactlySupportedForms.exists_mpullback_eq_of_isLocalDiffeomorph
    (hφ.isLocalDiffeomorph (n := ∞) (by simp) le_rfl) hφ'.injective
    (SmoothForm.mpullback_subtypeVal_mem_compactlySupportedForms (U := U)
      ((mem_compactlySupportedForms _).1 hβ) hβU)
  -- The top forms `⟨A, α⟩ vol` on `M` are supported in the image of `φ`.
  have hsupp (A : RoughForm I M ℝ m) :
      _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) (fun x ↦
        alternatingFormInner (TangentSpace I x) m (A x) (α.val x) • riemannianVolumeForm o x) ⊆
        range φ := by
    simp_rw [alternatingFormInner_comm (A _)]
    exact (RoughForm.tsupport_inner_smul_riemannianVolumeForm_subset o α.val A).trans hαφ
  -- The top forms `⟨A, β⟩ vol` on `V` are supported in `U`.
  have hsuppβ (A : RoughForm 𝓘(ℝ, V) V ℝ m) :
      _root_.tsupport (α := V [⋀^Fin n]→L[ℝ] ℝ) (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) m (A x) (β.val x) •
          riemannianVolumeForm oV' x) ⊆ range (Subtype.val : U → V) := by
    simp_rw [alternatingFormInner_comm (A _)]
    exact (RoughForm.tsupport_inner_smul_riemannianVolumeForm_subset oV' β.val A).trans
      fun x hx ↦ ⟨⟨x, hβU hx⟩, rfl⟩
  have hι := IsLocalRiemannianIsometry.subtype_val (I := 𝓘(ℝ, V)) U
  have hιo := oV'.isOrientationPreservingAt_restrict U
  refine ⟨α, hα, hαφ, ?_, ?_⟩
  · -- Pulled back to `U`, `α` is the restriction of `β`, which does not vanish at `p`.
    intro h0
    refine hβp ((mpullback_apply_eq_mpullback_apply_iff (η := 0)
      (hι.mfderiv_surjective ⟨p, hpU⟩)).1 ?_)
    rw [← SmoothForm.coe_mpullback Subtype.val contMDiff_subtypeVal β, ← hαβ,
      SmoothForm.coe_mpullback]
    exact (mpullback_apply_eq_zero h0).trans (mpullback_apply_eq_zero rfl).symm
  · -- Transport both integrals from `M` to `U` along `φ`, and then from `U` to `V`.
    rw [← hφ.integralTopForm_inner_wittenLaplacian_mpullback hφ' ho f t hml (hsupp _),
      ← hφ.integralTopForm_inner_mpullback hφ' ho (hsupp _), hfg,
      ← SmoothForm.coe_mpullback φ hφ.contMDiff α, hαβ,
      hι.integralTopForm_inner_wittenLaplacian_mpullback U.isOpenEmbedding' hιo g t hml (hsuppβ _),
      SmoothForm.coe_mpullback,
      hι.integralTopForm_inner_mpullback U.isOpenEmbedding' hιo (hsuppβ _)]
    exact hβε

end IsLocalRiemannianIsometry

/-! ### Forms with disjoint supports -/

section Disjoint

variable {κ : Type*} [Fintype κ] {α : κ → SmoothForm I M ℝ m}

/-- **The Witten Laplacian does not mix forms with disjoint supports.** If `x` lies in the
topological support of at most one of the forms `α j`, the pointwise energy of `∑ⱼ cⱼ αⱼ` at `x`
is `∑ⱼ cⱼ²` times the pointwise energies of the `α j`, since `Δ_t` is a local operator. -/
theorem alternatingFormInner_wittenLaplacian_sum_smul_of_notMem_tsupport
    (o : Manifold.Orientation I M (Fin n)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hml : m + l = n)
    (c : κ → ℝ) {x : M}
    (hα : ∀ i j, i ≠ j → x ∈ _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) (α i).val →
      x ∉ _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) (α j).val) :
    alternatingFormInner (TangentSpace I x) m
        ((wittenLaplacian o f t hml (∑ j, c j • α j)).val x) ((∑ j, c j • α j).val x) =
      ∑ j, c j ^ 2 * alternatingFormInner (TangentSpace I x) m
        ((wittenLaplacian o f t hml (α j)).val x) ((α j).val x) := by
  -- Pair each form with its Witten Laplacian; the pair vanishes off the support of the form.
  let v (j : κ) : M → (E [⋀^Fin m]→L[ℝ] ℝ) × (E [⋀^Fin m]→L[ℝ] ℝ) :=
    fun y ↦ ((wittenLaplacian o f t hml (α j)).val y, (α j).val y)
  have hv (j : κ) : _root_.tsupport (v j) ⊆ _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ)
      (α j).val := by
    refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _)
    by_contra hyα
    have h₂ : (α j).val y = 0 := image_eq_zero_of_notMem_tsupport hyα
    have h₁ : (wittenLaplacian o f t hml (α j)).val y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hyα (tsupport_wittenLaplacian_subset o f t hml (α j) h)
    exact hy (Prod.ext h₁ h₂)
  have hsum : (∑ j, c j • v j) x =
      ((wittenLaplacian o f t hml (∑ j, c j • α j)).val x, (∑ j, c j • α j).val x) := by
    refine Prod.ext ?_ ?_ <;> simp [v, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum] <;> rfl
  have h := apply_sum_smul_eq_sum_sq_mul_of_notMem_tsupport (v := v) (x := x)
    (fun ψ ↦ alternatingFormInner (TangentSpace I x) m (ψ x).1 (ψ x).2)
    (fun a ψ ↦ alternatingFormInner_smul_smul (W := TangentSpace I x) a (ψ x).1 (ψ x).2)
    (fun ψ ψ' h ↦ by rw [h.eq_of_nhds]) c
    (fun i j hij hi hj ↦ hα i j hij (hv i hi) (hv j hj))
  rw [hsum] at h
  exact h

/-- **The span of forms with disjoint supports.** Let `α j` be linearly independent compactly
supported smooth `m`-forms with pairwise disjoint supports, on each of which the quadratic form of
the Witten Laplacian `Δ_t` is at most `ε` times the squared `L²` norm. Then their span has
dimension the number of the `α j`, and on every element of it the quadratic form is at most `ε`
times the squared `L²` norm. -/
theorem exists_finrank_eq_forall_integralTopForm_inner_wittenLaplacian_le
    (o : Manifold.Orientation I M (Fin n)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hml : m + l = n)
    {ε : ℝ} (hli : LinearIndependent ℝ α) (hαc : ∀ j, α j ∈ compactlySupportedForms I M m)
    (hdisj : ∀ x i j, i ≠ j → x ∈ _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) (α i).val →
      x ∉ _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) (α j).val)
    (hq : ∀ j, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) m
        ((wittenLaplacian o f t hml (α j)).val x) ((α j).val x) • riemannianVolumeForm o x) ≤
      ε * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) m ((α j).val x) ((α j).val x) •
          riemannianVolumeForm o x)) :
    ∃ W : Submodule ℝ (SmoothForm I M ℝ m), W ≤ compactlySupportedForms I M m ∧
      finrank ℝ W = Fintype.card κ ∧
      ∀ β ∈ W, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) m
          ((wittenLaplacian o f t hml β).val x) (β.val x) • riemannianVolumeForm o x) ≤
        ε * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace I x) m (β.val x) (β.val x) •
            riemannianVolumeForm o x) := by
  refine ⟨Submodule.span ℝ (range α), Submodule.span_le.2 (range_subset_iff.2 hαc),
    finrank_span_eq_card hli, fun β hβ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hβ
  -- At each point at most one `α j` is nonzero, so the squared norm splits like the energy.
  have hN (x : M) : alternatingFormInner (TangentSpace I x) m
      ((∑ j, k j • α j).val x) ((∑ j, k j • α j).val x) =
      ∑ j, k j ^ 2 * alternatingFormInner (TangentSpace I x) m ((α j).val x) ((α j).val x) := by
    have h := apply_sum_smul_eq_sum_sq_mul_of_notMem_tsupport
      (v := fun j ↦ ((α j).val : M → E [⋀^Fin m]→L[ℝ] ℝ)) (x := x)
      (fun ψ ↦ alternatingFormInner (TangentSpace I x) m (ψ x) (ψ x))
      (fun a ψ ↦ alternatingFormInner_smul_smul (W := TangentSpace I x) a (ψ x) (ψ x))
      (fun ψ ψ' h ↦ by rw [h.eq_of_nhds]) k (hdisj x)
    have hsum : (∑ j, k j • α j).val x = (∑ j, k j • fun y ↦ (α j).val y) x := by
      simp [Finset.sum_apply]
    rw [hsum]
    exact h
  -- Integrate the two pointwise identities.
  have hint (j : κ) {A : SmoothForm I M ℝ m} (hA : A ∈ compactlySupportedForms I M m) :=
    SmoothForm.integrableTopForm_mul_inner_smul_riemannianVolumeForm o hA (α j)
      (h := fun _ ↦ k j ^ 2) continuous_const
  have hE' : (fun x ↦ alternatingFormInner (TangentSpace I x) m
      ((wittenLaplacian o f t hml (∑ j, k j • α j)).val x) ((∑ j, k j • α j).val x) •
        riemannianVolumeForm o x) =
      ∑ j, fun x ↦ (k j ^ 2 * alternatingFormInner (TangentSpace I x) m
        ((wittenLaplacian o f t hml (α j)).val x) ((α j).val x)) • riemannianVolumeForm o x :=
    funext fun x ↦ by
      rw [alternatingFormInner_wittenLaplacian_sum_smul_of_notMem_tsupport o f t hml k
        (hdisj x), Finset.sum_apply, Finset.sum_smul]
  have hN' : (fun x ↦ alternatingFormInner (TangentSpace I x) m
      ((∑ j, k j • α j).val x) ((∑ j, k j • α j).val x) • riemannianVolumeForm o x) =
      ∑ j, fun x ↦ (k j ^ 2 * alternatingFormInner (TangentSpace I x) m
        ((α j).val x) ((α j).val x)) • riemannianVolumeForm o x :=
    funext fun x ↦ by rw [hN x, Finset.sum_apply, Finset.sum_smul]
  rw [hE', hN', integralTopForm_sum o _ _ fun j _ ↦
      hint j (wittenLaplacian_mem_compactlySupportedForms o f t hml (hαc j)),
    integralTopForm_sum o _ _ fun j _ ↦ hint j (hαc j), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [integralTopForm_mul_smul_riemannianVolumeForm, integralTopForm_mul_smul_riemannianVolumeForm,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hq j) (sq_nonneg _)

end Disjoint

/-! ### The low-energy space -/

/-- **Quasimodes in isometric Morse charts span a low-energy space.** Let `f` be a smooth function
on an oriented, Hausdorff Riemannian manifold `M` of dimension `n`, and let `φₚ : Uₚ → M`,
indexed by a finite type, be isometric Morse charts with pairwise disjoint images: each is an
orientation-preserving local Riemannian isometry and open embedding from an open subset `Uₚ` of a
Euclidean space `V`, in which `f ∘ φₚ` is the quadratic model `f₀ₚ + ∑ᵢ aₚᵢ ⟨eₚᵢ, y - pₚ⟩² / 2`,
with `pₚ ∈ Uₚ` and every `aₚᵢ ≠ 0`. Then for every degree `m`, every `ε > 0` and all large `t`,
there is a space of compactly supported smooth `m`-forms on `M`, whose dimension is the number of
charts of Morse index `#{i | aₚᵢ < 0} = m`, on which `∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`.

For a self-adjoint realization of `Δ_t` whose quadratic form extends this one, min-max turns this
into a lower bound on the number of eigenvalues at most `ε` in degree `m`. -/
theorem eventually_exists_finrank_eq_forall_integralTopForm_inner_wittenLaplacian_le [T2Space M]
    (o : Manifold.Orientation I M (Fin n)) (oV : Orientation ℝ V (Fin n))
    (f : C^∞⟮I, M; ℝ⟯) (hml : m + l = n) {P : Type*} [Fintype P]
    {U : P → Opens V} {φ : (p : P) → U p → M}
    (hφ : ∀ p, IsLocalRiemannianIsometry 𝓘(ℝ, V) I (φ p))
    (hφ' : ∀ p, Topology.IsOpenEmbedding (φ p))
    (ho : ∀ p x, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
      ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict (U p))
        |>.IsOrientationPreservingAt o (φ p) x)
    (b : P → OrthonormalBasis ι ℝ V) {a : P → ι → ℝ} {x₀ : P → V} {f₀ : P → ℝ}
    (hx₀ : ∀ p, x₀ p ∈ U p)
    (hf : ∀ p (y : U p),
      f (φ p y) = f₀ p + diagonalQuadratic (a p) ((b p).toBasis.equivFunL ((y : V) - x₀ p)))
    (ha : ∀ p i, a p i ≠ 0) (hdisj : Pairwise fun p q ↦ Disjoint (range (φ p)) (range (φ q)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∃ W : Submodule ℝ (SmoothForm I M ℝ m), W ≤ compactlySupportedForms I M m ∧
      finrank ℝ W =
        (Finset.univ.filter fun p ↦ (Finset.univ.filter fun i ↦ a p i < 0).card = m).card ∧
      ∀ α ∈ W, integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) m
          ((wittenLaplacian o f t hml α).val x) (α.val x) • riemannianVolumeForm o x) ≤
        ε * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace I x) m (α.val x) (α.val x) •
            riemannianVolumeForm o x) := by
  -- A quasimode at each chart of index `m`, for all large `t`.
  let Pm := {p : P // (Finset.univ.filter fun i ↦ a p i < 0).card = m}
  choose T hT using fun p : Pm ↦
    (hφ p).exists_forall_exists_integralTopForm_inner_wittenLaplacian_le (hφ' p) o oV (ho p) (b p)
      (hx₀ p) (hf p) (ha p) p.property hml hε
  filter_upwards [eventually_all.2 fun p : Pm ↦ eventually_ge_atTop (T p)] with t ht
  choose α hα hαφ hα0 hαε using fun p : Pm ↦ hT p t (ht p)
  -- The quasimodes have disjoint supports, in the disjoint images of their charts.
  have hdisj' (p q : Pm) (hpq : p ≠ q) (x : M) (hp : x ∈ range (φ p)) : x ∉ range (φ q) :=
    Set.disjoint_left.1 (hdisj (Subtype.coe_injective.ne hpq)) hp
  -- They are linearly independent: each is nonzero at the centre of its chart, where the others
  -- vanish.
  set c : Pm → M := fun p ↦ φ p ⟨x₀ p, hx₀ p⟩
  choose w hw using fun p : Pm ↦ DFunLike.ne_iff.1 (hα0 p)
  let ev (q : Pm) : Dual ℝ (SmoothForm I M ℝ m) :=
    { toFun := fun β ↦ β.val (c q) (w q)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hli : LinearIndependent ℝ α := .of_pairwise_dual_eq_zero_ne_zero α ev
    (fun q p hqp ↦ by
      have : c q ∉ _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) (α p).val := fun h ↦
        hdisj' q p hqp _ (mem_range_self _) (hαφ p h)
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, image_eq_zero_of_notMem_tsupport this]
      rfl) hw
  obtain ⟨W, hW, hWr, hWq⟩ := exists_finrank_eq_forall_integralTopForm_inner_wittenLaplacian_le o f
    t hml hli hα (fun x p q hpq hp hq ↦ hdisj' p q hpq x (hαφ p hp) (hαφ q hq)) hαε
  exact ⟨W, hW, hWr.trans (Fintype.card_subtype _), hWq⟩

end TauCeti
