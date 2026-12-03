/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger.Rayleigh
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.StrongElliptic
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Abs
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Lowest smooth Schrödinger eigenfunction

On a nonempty closed smooth Riemannian manifold a smooth real potential has a smooth eigenfunction
at the bottom of its Rayleigh quotient
(`TauCeti.Manifold.exists_lowest_smoothSchrodingerEigenpair`). The weak minimum is attained by
compact embedding, and elliptic regularity applies with the eigenvalue absorbed into the
potential.

On a closed connected manifold the lowest eigenvalue `μ` of `Δ⁺ + q`, `Δ⁺ = -Δ`, is simple and
has an eigenfunction which is positive everywhere
(`TauCeti.Manifold.exists_pos_eigenfunction_neg_laplaceBeltrami_add`). If `g` is an eigenfunction
for `μ`, then `|g|` lies in `H¹(M)` with the same Rayleigh quotient
(`TauCeti.Manifold.SobolevH1.exists_toLp_eq_abs_and_dirichletForm_le`), so it is again a weak, hence
smooth, eigenfunction. Since `Δ|g| = (q - μ) |g|`, the strong maximum principle
`TauCeti.Manifold.pos_of_laplaceBeltrami_le_mul` makes `|g|` positive everywhere unless `g = 0`.
Applied to `v - t φ`, with `t` chosen so that it vanishes at one point, this gives simplicity.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society (2010),
  §6.5.1 (the principal eigenvalue of a symmetric elliptic operator).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.38.
-/

public section

open Bundle MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti.Manifold

open SobolevH1

attribute [local instance] SobolevH1.instIsContinuousRiemannianBundleOfContMDiffInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem exists_ofSmooth_of_weakSchrodingerEigenfunction {V : M → ℝ}
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (pV : Lp ℝ ∞ (riemannianVolume I M))
    (hrepV : pV =ᵐ[riemannianVolume I M] V)
    {lam : ℝ} {w : SobolevH1 I M}
    (hw : ∀ v, dirichletForm w v + potentialForm pV w v = lam * ⟪toLp w, toLp v⟫_ℝ) :
    ∃ u : C^∞⟮I, M; ℝ⟯, w = ofSmooth u ∧
      ∀ x, -laplaceBeltrami I u x + V x * u x = lam * u x := by
  have heq (φ : C^∞⟮I, M; ℝ⟯) :
      dirichletForm w (ofSmooth φ) + ∫ x, (V x - lam) * toLp w x * φ x ∂riemannianVolume I M =
        ∫ x, (0 : ℝ) * φ x ∂riemannianVolume I M := by
    have h := hw (ofSmooth φ)
    rw [potentialForm_ofSmooth_right, inner_toLp_ofSmooth_right] at h
    have hrep : ∫ x, pV x * toLp w x * φ x ∂riemannianVolume I M =
        ∫ x, V x * toLp w x * φ x ∂riemannianVolume I M :=
      integral_congr_ae (hrepV.mono fun x hx ↦ by
        dsimp only
        rw [hx])
    rw [hrep] at h
    have hL2 (f : M → ℝ) (hf : Continuous f) :
        Integrable (fun x ↦ toLp w x * f x) (riemannianVolume I M) :=
      (Lp.memLp (toLp w)).integrable_mul
        (hf.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace f))
    have hVint : Integrable (fun x ↦ V x * toLp w x * φ x) (riemannianVolume I M) := by
      simpa only [Pi.mul_apply, mul_assoc, mul_left_comm] using
        hL2 (V * φ) (hV.continuous.mul (map_continuous φ))
    have hφint : Integrable (fun x ↦ lam * toLp w x * φ x) (riemannianVolume I M) := by
      simpa only [mul_assoc] using (hL2 φ (map_continuous φ)).const_mul lam
    simp only [sub_mul, zero_mul, integral_zero]
    rw [integral_sub hVint hφint]
    simp only [mul_assoc lam, integral_const_mul]
    linarith
  obtain ⟨u, hu, hΔ⟩ :=
    exists_eq_ofSmooth_and_neg_laplaceBeltrami_add_mul_eq_of_dirichletForm_add_eq
      (hV.sub contMDiff_const) contMDiff_const heq
  refine ⟨u, hu, fun x ↦ ?_⟩
  have h := hΔ x
  simp only [sub_mul] at h
  linarith

omit [I.Boundaryless] [T2Space M] in
private theorem integral_sq_eq_norm_toLp_ofSmooth_sq (v : C^∞⟮I, M; ℝ⟯) :
    (∫ x, v x ^ 2 ∂riemannianVolume I M) = ‖toLp (ofSmooth v)‖ ^ 2 :=
  (integral_congr_ae ((toLp_ofSmooth_ae_eq v).mono fun _ hx ↦ by rw [hx])).symm.trans
    (integral_toLp_sq_eq_norm_sq _)

omit [I.Boundaryless] [T2Space M] in
private theorem dirichletForm_add_potentialForm_ofSmooth_self {V : M → ℝ} (hV : Continuous V)
    (pV : Lp ℝ ∞ (riemannianVolume I M)) (hrepV : pV =ᵐ[riemannianVolume I M] V)
    (v : C^∞⟮I, M; ℝ⟯) :
    dirichletForm (ofSmooth v) (ofSmooth v) + potentialForm pV (ofSmooth v) (ofSmooth v) =
      ∫ x, ‖mgradient I v x‖ ^ 2 + V x * v x ^ 2 ∂riemannianVolume I M := by
  rw [dirichletForm_ofSmooth, potentialForm_ofSmooth, integral_add]
  · simp only [real_inner_self_eq_norm_sq]
    congr 1
    exact integral_congr_ae (hrepV.mono fun x hx ↦ by
      dsimp only
      rw [hx, pow_two, mul_assoc])
  · have hgrad := (continuous_norm_mgradient (v.contMDiff.of_le (by simp))).pow 2
    exact hgrad.integrable_of_compactSpace
  · exact (hV.mul ((map_continuous v).pow 2)).integrable_of_compactSpace

/-- A smooth real potential has a nonzero smooth eigenfunction attaining the lowest Rayleigh
bound on a nonempty closed manifold. -/
theorem exists_lowest_smoothSchrodingerEigenpair [Nonempty M]
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) ∞ V) :
    ∃ (lam : ℝ) (u : C^∞⟮I, M; ℝ⟯), u ≠ 0 ∧
      (∀ x, -laplaceBeltrami I u x + V x * u x = lam * u x) ∧
      (lam * (∫ x, u x ^ 2 ∂riemannianVolume I M) =
        ∫ x, ‖mgradient I u x‖ ^ 2 + V x * u x ^ 2 ∂riemannianVolume I M) ∧
      ∀ v : C^∞⟮I, M; ℝ⟯,
        lam * (∫ x, v x ^ 2 ∂riemannianVolume I M) ≤
          ∫ x, ‖mgradient I v x‖ ^ 2 + V x * v x ^ 2 ∂riemannianVolume I M := by
  have hmem := hV.continuous.memLp_top_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace V) (riemannianVolume I M)
  let pV := hmem.toLp V
  have hrep : pV =ᵐ[riemannianVolume I M] V := hmem.coeFn_toLp
  obtain ⟨lam, w, hw₀, hw, hbound⟩ := exists_lowest_weakSchrodingerEigenpair pV
  obtain ⟨u, hu, hΔ⟩ := exists_ofSmooth_of_weakSchrodingerEigenfunction hV pV hrep hw
  refine ⟨lam, u, fun hu₀ ↦ hw₀ (by rw [hu, hu₀, map_zero]), hΔ, ?_, fun v ↦ ?_⟩
  · have h := hw w
    rw [hu, real_inner_self_eq_norm_sq, dirichletForm_add_potentialForm_ofSmooth_self
      hV.continuous pV hrep u, ← integral_sq_eq_norm_toLp_ofSmooth_sq u] at h
    exact h.symm
  · rw [integral_sq_eq_norm_toLp_ofSmooth_sq,
      ← dirichletForm_add_potentialForm_ofSmooth_self hV.continuous pV hrep]
    exact hbound (ofSmooth v)

/-! ### The principal eigenfunction -/

/-- A smooth eigenfunction `-Δg + V g = μ g` satisfies the weak eigenvalue equation against every
element of `H¹(M)`. -/
private theorem dirichletForm_add_potentialForm_ofSmooth_eq_mul_inner {V : M → ℝ}
    (hV : Continuous V) (pV : Lp ℝ ∞ (riemannianVolume I M))
    (hrepV : pV =ᵐ[riemannianVolume I M] V) {μ : ℝ} {g : C^∞⟮I, M; ℝ⟯}
    (hg : ∀ x, -laplaceBeltrami I g x + V x * g x = μ * g x) (z : SobolevH1 I M) :
    dirichletForm z (ofSmooth g) + potentialForm pV z (ofSmooth g) =
      μ * ⟪toLp z, toLp (ofSmooth g)⟫_ℝ := by
  have hL2 (f : M → ℝ) (hf : Continuous f) :
      Integrable (fun x ↦ toLp z x * f x) (riemannianVolume I M) :=
    (Lp.memLp (toLp z)).integrable_mul
      (hf.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace f))
  have hP : ∫ x, pV x * toLp z x * g x ∂riemannianVolume I M =
      ∫ x, toLp z x * (V x * g x) ∂riemannianVolume I M :=
    integral_congr_ae (hrepV.mono fun x hx ↦ by
      dsimp only
      rw [hx]
      ring)
  rw [dirichletForm_ofSmooth_right, potentialForm_ofSmooth_right, inner_toLp_ofSmooth_right, hP,
    ← integral_add (hL2 (fun x ↦ -laplaceBeltrami I g x)
      (continuous_laplaceBeltrami (g.contMDiff.of_le (by simp))).neg)
      (hL2 (fun x ↦ V x * g x) (hV.mul (map_continuous g))), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  linear_combination toLp z x * hg x

omit [I.Boundaryless] [T2Space M] in
/-- A minimizer of the Rayleigh quotient of `D + P_V` is a weak eigenfunction: the quadratic
`t ↦ (D + P_V)(w + t v, w + t v) - μ ‖w + t v‖²` is nonnegative and vanishes at `t = 0`. -/
private theorem dirichletForm_add_potentialForm_eq_mul_inner_of_eq
    (pV : Lp ℝ ∞ (riemannianVolume I M)) {μ : ℝ}
    (hμ : ∀ w : SobolevH1 I M, μ * ‖toLp w‖ ^ 2 ≤ dirichletForm w w + potentialForm pV w w)
    {w : SobolevH1 I M} (hw : dirichletForm w w + potentialForm pV w w = μ * ‖toLp w‖ ^ 2)
    (v : SobolevH1 I M) :
    dirichletForm w v + potentialForm pV w v = μ * ⟪toLp w, toLp v⟫_ℝ := by
  set a := dirichletForm v v + potentialForm pV v v - μ * ‖toLp v‖ ^ 2
  set b := 2 * (dirichletForm w v + potentialForm pV w v - μ * ⟪toLp w, toLp v⟫_ℝ)
  have hquad (t : ℝ) : 0 ≤ a * (t * t) + b * t + 0 := by
    have h := hμ (w + t • v)
    rw [← real_inner_self_eq_norm_sq] at h hw
    simp only [a, b, ← real_inner_self_eq_norm_sq, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (toLp v), dirichletForm_comm v w, potentialForm_comm pV v w] at h ⊢
    nlinarith [h, hw]
  have hb : b = 0 := by
    have h := discrim_le_zero hquad
    rw [discrim, mul_zero, sub_zero] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg b))
  simp only [b, mul_eq_zero, two_ne_zero, false_or, sub_eq_zero] at hb
  exact hb

/-- At the lowest eigenvalue `μ` of `Δ⁺ + V`, the absolute value of a smooth eigenfunction is a
smooth eigenfunction, and on a preconnected manifold it is positive everywhere unless the
eigenfunction vanishes identically. -/
private theorem exists_abs_eigenfunction [PreconnectedSpace M] {V : M → ℝ}
    (hV : ContMDiff I 𝓘(ℝ) ∞ V) (pV : Lp ℝ ∞ (riemannianVolume I M))
    (hrepV : pV =ᵐ[riemannianVolume I M] V) {μ : ℝ}
    (hμ : ∀ w : SobolevH1 I M, μ * ‖toLp w‖ ^ 2 ≤ dirichletForm w w + potentialForm pV w w)
    {g : C^∞⟮I, M; ℝ⟯} (hg : ∀ x, -laplaceBeltrami I g x + V x * g x = μ * g x) :
    ∃ ψ : C^∞⟮I, M; ℝ⟯, (∀ x, ψ x = |g x|) ∧
      (∀ x, -laplaceBeltrami I ψ x + V x * ψ x = μ * ψ x) ∧ ((∃ p, g p ≠ 0) → ∀ x, 0 < ψ x) := by
  -- `|g|` lies in `H¹(M)` with no larger Rayleigh quotient, so it attains the lowest one.
  obtain ⟨w', hw', hD⟩ := exists_toLp_eq_abs_and_dirichletForm_le (ofSmooth g)
  have habs := hw' ▸ Lp.coeFn_abs (toLp (ofSmooth g))
  have hP : potentialForm pV w' w' = potentialForm pV (ofSmooth g) (ofSmooth g) := by
    rw [potentialForm_apply, potentialForm_apply]
    exact integral_congr_ae (habs.mono fun x hx ↦ by
      dsimp only
      rw [hx, mul_assoc, mul_assoc, abs_mul_abs_self])
  have hE := dirichletForm_add_potentialForm_ofSmooth_eq_mul_inner hV.continuous pV hrepV hg
    (ofSmooth g)
  rw [real_inner_self_eq_norm_sq] at hE
  have hN : ‖toLp w'‖ = ‖toLp (ofSmooth g)‖ := by rw [hw', norm_abs_eq_norm]
  have hmin : dirichletForm w' w' + potentialForm pV w' w' = μ * ‖toLp w'‖ ^ 2 :=
    le_antisymm (by rw [hP, hN, ← hE]; linarith) (hμ w')
  -- Hence `|g|` is a weak, and by elliptic regularity a smooth, eigenfunction.
  obtain ⟨ψ, rfl, hψ⟩ := exists_ofSmooth_of_weakSchrodingerEigenfunction hV pV hrepV
    (dirichletForm_add_potentialForm_eq_mul_inner_of_eq pV hμ hmin)
  have hψg : (ψ : M → ℝ) = fun x ↦ |g x| :=
    ((map_continuous ψ).ae_eq_iff_eq (riemannianVolume I M)
      (map_continuous g).abs).1 ((toLp_ofSmooth_ae_eq ψ).symm.trans
        (habs.trans ((toLp_ofSmooth_ae_eq g).mono fun x hx ↦ by simp only [hx])))
  refine ⟨ψ, congrFun hψg, hψ, fun ⟨p, hp⟩ ↦ ?_⟩
  -- The strong maximum principle for `Δψ = (V - μ) ψ` with `ψ ≥ 0`.
  exact pos_of_laplaceBeltrami_le_mul (c := fun x ↦ V x - μ) (ψ.contMDiff.of_le (by simp))
    (hV.continuous.sub continuous_const) (fun x ↦ by rw [hψg]; exact abs_nonneg _)
    (fun x ↦ by linarith [hψ x]) (p := p) (by rw [hψg]; exact abs_pos.2 hp)

/-- **The principal eigenfunction of a Schrödinger operator.** On a closed connected Riemannian
manifold `M`, let `q` be a smooth potential. The lowest eigenvalue `μ` of `Δ⁺ + q`, where
`Δ⁺ = -Δ`, has a smooth eigenfunction `φ` which is positive everywhere, every smooth eigenfunction
for `μ` is a multiple of `φ`, and `μ` is the least Rayleigh quotient
`(∫ ‖∇u‖² + q u²) / ∫ u²` of the smooth functions `u`. -/
theorem exists_pos_eigenfunction_neg_laplaceBeltrami_add [ConnectedSpace M] {q : M → ℝ}
    (hq : ContMDiff I 𝓘(ℝ) ∞ q) :
    ∃ (μ : ℝ) (φ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ φ ∧ (∀ x, 0 < φ x) ∧
      (∀ x, -laplaceBeltrami I φ x + q x * φ x = μ * φ x) ∧
      (∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u →
        (∀ x, -laplaceBeltrami I u x + q x * u x = μ * u x) → ∃ c : ℝ, u = c • φ) ∧
      ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u →
        μ * ∫ x, u x ^ 2 ∂riemannianVolume I M ≤
          ∫ x, ‖mgradient I u x‖ ^ 2 + q x * u x ^ 2 ∂riemannianVolume I M := by
  have hmem := hq.continuous.memLp_top_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace q) (riemannianVolume I M)
  set pV := hmem.toLp q
  have hrep : pV =ᵐ[riemannianVolume I M] q := hmem.coeFn_toLp
  obtain ⟨μ, w, hw₀, hw, hμ⟩ := exists_lowest_weakSchrodingerEigenpair pV
  obtain ⟨u, rfl, hu⟩ := exists_ofSmooth_of_weakSchrodingerEigenfunction hq pV hrep hw
  have hu₀ : ∃ p, u p ≠ 0 := by
    by_contra! h
    exact hw₀ (by rw [show u = 0 from ContMDiffMap.ext h, map_zero])
  obtain ⟨φ, -, hφ, hφpos⟩ := exists_abs_eigenfunction hq pV hrep hμ hu
  refine ⟨μ, φ, φ.contMDiff, hφpos hu₀, hφ, fun v hv hvμ ↦ ?_, fun v hv ↦ ?_⟩
  · -- `v - t φ` vanishes at a point, so by positivity of eigenfunctions it vanishes everywhere.
    obtain ⟨p⟩ := ‹ConnectedSpace M›.toNonempty
    set t := v p / φ p
    let g : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ v x - t * φ x, hv.sub (contMDiff_const.mul φ.contMDiff)⟩
    have hg (x : M) : -laplaceBeltrami I g x + q x * g x = μ * g x := by
      have hφ2 : ContMDiff I 𝓘(ℝ) 2 (t • (φ : M → ℝ)) :=
        contMDiff_const.mul (φ.contMDiff.of_le (by simp))
      have hΔ : laplaceBeltrami I (fun x ↦ v x - t * φ x) x =
          laplaceBeltrami I v x - t * laplaceBeltrami I φ x := by
        rw [← laplaceBeltrami_smul I t (φ.contMDiff.of_le (by simp)),
          ← laplaceBeltrami_sub I (hv.of_le (by simp)) hφ2]
        rfl
      simp only [g, ContMDiffMap.coeFn_mk]
      rw [hΔ]
      linear_combination hvμ x - t * hφ x
    obtain ⟨χ, hχ, -, hχpos⟩ := exists_abs_eigenfunction hq pV hrep hμ hg
    have hgp : g p = 0 := by
      simp only [g, ContMDiffMap.coeFn_mk, t, div_mul_cancel₀ _ (hφpos hu₀ p).ne', sub_self]
    refine ⟨t, funext fun x ↦ ?_⟩
    by_contra hx
    have h := hχpos ⟨x, by simpa [g, sub_eq_zero] using hx⟩ p
    rw [hχ, hgp, abs_zero] at h
    exact lt_irrefl 0 h
  · let v' : C^∞⟮I, M; ℝ⟯ := ⟨v, hv⟩
    have h1 : ∫ x, v x ^ 2 ∂riemannianVolume I M = ‖toLp (ofSmooth v')‖ ^ 2 :=
      integral_sq_eq_norm_toLp_ofSmooth_sq v'
    have h2 : dirichletForm (ofSmooth v') (ofSmooth v') +
        potentialForm pV (ofSmooth v') (ofSmooth v') =
          ∫ x, ‖mgradient I v x‖ ^ 2 + q x * v x ^ 2 ∂riemannianVolume I M :=
      dirichletForm_add_potentialForm_ofSmooth_self hq.continuous pV hrep v'
    rw [h1, ← h2]
    exact hμ _

end TauCeti.Manifold
