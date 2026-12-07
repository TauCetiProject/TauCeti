/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Extending local diffeomorphisms to global ones

A map `f` that is `C^k` (`k ≥ 1`) on an open set `U` of a finite-dimensional real normed space
agrees, near any point `x₀ ∈ U`, with a map `g` that is `C^k` on the whole space and whose
derivative stays uniformly close to `f'(x₀)`
(`ContDiffOn.exists_contDiff_eventuallyEq_norm_fderiv_sub_le`). The map `g` is the affine
approximation of `f` at `x₀` plus the deviation `f(x) - f(x₀) - f'(x₀)(x - x₀)` multiplied by a
cutoff supported in a ball of radius `r` around `x₀`. On that ball the deviation has derivative at
most `δ` and size at most `δ r`, while the cutoff has derivative at most a multiple of `r⁻¹`, so
both terms of the derivative of the product are at most a multiple of `δ`, whatever `r` is.

When `f'(x₀)` is invertible and the derivative of `g` stays within `‖f'(x₀)⁻¹‖⁻¹ / 2` of it, `g`
approximates the linear equivalence `f'(x₀)` on the whole space, so it is a homeomorphism
(`ContDiffOn.exists_homeomorph_eventuallyEq_nnNorm_fderiv_sub_le`). Its derivatives and its averaged
derivatives `hadamardFactor` are then all invertible, so an open partial homeomorphism that is `C^k`
with `C^k` inverse agrees near each point of its source with such a global homeomorphism
(`OpenPartialHomeomorph.exists_eqOn_homeomorph_isUnit_hadamardFactor`). This replaces a local
diffeomorphism near a point by a global diffeomorphism all of whose derivatives are invertible, for
instance to apply a change of variables stated for diffeomorphisms of the whole space to the
transition maps of the charts of a manifold.

The same construction applies to a family `f (·, p)` of maps that is `C^k` jointly in the point
and a parameter `p` in a finite-dimensional space: near `(x₀, p₀)` it agrees with a family of
homeomorphisms `g p`, `C^k` jointly in `(x, p)`, whose derivatives all stay within
`‖A⁻¹‖⁻¹ / 2` of the partial derivative `A` of `f (·, p₀)` at `x₀`
(`ContDiffOn.exists_homeomorph_family_eventuallyEq_nnNorm_fderiv_sub_le`). Their inverses are
jointly continuous, since maps approximating one linear equivalence are uniformly antilipschitz
(`TauCeti.continuous_symm_of_forall_approximatesLinearOn`). This reads families of local changes of
coordinates, such as the chart transition maps of a smooth group action, as families of global
diffeomorphisms.

Mathlib's
`ApproximatesLinearOn.exists_homeomorph_extension` extends a map approximating a linear equivalence
to a homeomorphism by a Lipschitz extension; the cutoff construction here keeps the extension `C^k`.
-/

public section

open Set Filter Topology Metric
open scoped NNReal ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] in
/-- The derivative of `χ • h` for a cutoff `χ` supported in a ball around `x₀`, with values in
`[0, 1]` and derivative at most `C`, and a map `h` vanishing at `x₀` whose derivative on the ball
is at most `δ`: on the ball `‖h‖ ≤ δ r`, so the derivative is at most `δ + C δ r`. -/
private theorem norm_fderiv_smul_le {χ : E → ℝ} {χ' : E → E →L[ℝ] ℝ} {h : E → F}
    {h' : E → E →L[ℝ] F} {x₀ : E} {r δ C : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hχd : ∀ x, HasFDerivAt χ (χ' x) x) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχ' : ∀ x, ‖χ' x‖ ≤ C)
    (hχs : tsupport χ ⊆ ball x₀ r) (hhd : ∀ x ∈ ball x₀ r, HasFDerivAt h (h' x) x)
    (hh' : ∀ x ∈ ball x₀ r, ‖h' x‖ ≤ δ) (hh0 : h x₀ = 0) (x : E) :
    ‖fderiv ℝ (fun y ↦ χ y • h y) x‖ ≤ δ + C * (δ * r) := by
  by_cases hx : x ∈ ball x₀ r
  · have hhx : ‖h x‖ ≤ δ * r := by
      have hmv := (convex_ball x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y hy ↦ (hhd y hy).hasFDerivWithinAt) hh' (mem_ball_self (pos_of_mem_ball hx)) hx
      rw [hh0, sub_zero] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hx).le hδ)
    have hd : HasFDerivAt (fun y ↦ χ y • h y) (χ x • h' x + (χ' x).smulRight (h x)) x :=
      (hχd x).smul (hhd x hx)
    rw [hd.fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs,
      abs_of_nonneg (hχ01 x).1]
    gcongr
    · calc χ x * ‖h' x‖ ≤ 1 * δ := mul_le_mul (hχ01 x).2 (hh' x hx) (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ
    · exact hχ' x
  · have h0 : (fun y ↦ χ y • h y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ hx (hχs h')] with y hy
      simp [hy]
    rw [h0.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
    positivity

/-- **Extending a map with almost constant derivative near a point.** A map `f` that is `C^k`
(`k ≥ 1`) on an open set `U` agrees near any point `x₀ ∈ U` with a map `g`, `C^k` on the whole
space, whose derivative stays within `ε` of `f'(x₀)` everywhere. -/
theorem ContDiffOn.exists_contDiff_eventuallyEq_norm_fderiv_sub_le {f : E → F} {U : Set E}
    {k : ℕ∞} (hf : ContDiffOn ℝ k f U) (hU : IsOpen U) (hk : 1 ≤ k) {x₀ : E} (hx₀ : x₀ ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ k g ∧ g =ᶠ[𝓝 x₀] f ∧ ∀ x, ‖fderiv ℝ g x - fderiv ℝ f x₀‖ ≤ ε := by
  obtain ⟨C, hC0, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
  set A := fderiv ℝ f x₀
  set δ := ε / (1 + 4 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hk).ne'
  -- A ball around `x₀` inside `U` on which the derivative of `f` is within `δ` of `A`.
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1
    ((hf.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast hk)).isOpen_inter_preimage hU
      (isOpen_lt (continuous_norm.comp (continuous_sub_right A))
        (continuous_const : Continuous fun _ : E →L[ℝ] F ↦ δ))) x₀
    ⟨hx₀, by simp only [mem_preimage, mem_ofPred_eq, Function.comp_apply, A, sub_self, norm_zero]
             exact hδ⟩
  -- A cutoff equal to `1` near `x₀`, supported in that ball, with derivative at most `4 C / r`.
  obtain ⟨χ, χ', hχ, hχ01, hχ1, hχ0, hχd, hχ'b, -, -⟩ := hcut x₀ (r / 4) (by positivity)
  have hχs : tsupport χ ⊆ ball x₀ r := by
    refine (closure_minimal (fun x hx ↦ ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith : 2 * (r / 4) < r))
    by_contra h
    exact hx (hχ0 x (not_le.1 h))
  -- The deviation `h` of `f` from its affine approximation at `x₀`, cut off by `χ`.
  set h : E → F := fun x ↦ f x - f x₀ - A (x - x₀)
  have hhd : ∀ x ∈ U, HasFDerivAt h (fderiv ℝ f x - A) x := fun x hx ↦
    ((((hf.differentiableOn hk' x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt.sub_const
      (f x₀)).sub (A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀))).congr_fderiv
      (by simp)
  have hχh : ContDiff ℝ k fun x ↦ χ x • h x :=
    ((hf.sub contDiffOn_const).sub (A.contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffOn).contDiff_smul_of_tsupport_subset hU
      (hχ k).contDiffOn (hχs.trans fun y hy ↦ (hrU hy).1)
  refine ⟨fun x ↦ f x₀ + A (x - x₀) + χ x • h x,
    (contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))).add hχh, ?_,
    fun x ↦ ?_⟩
  · filter_upwards [closedBall_mem_nhds x₀ (by positivity : 0 < r / 4)] with x hx
    simp [h, hχ1 x hx]
  -- The derivative of the extension is `A` plus that of `χ • h`.
  have hgd : HasFDerivAt (fun x ↦ f x₀ + A (x - x₀) + χ x • h x)
      (A + fderiv ℝ (fun x ↦ χ x • h x) x) x :=
    (((hasFDerivAt_const (f x₀) x).add (A.hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const x₀))).add (hχh.differentiable hk' x).hasFDerivAt).congr_fderiv
      (by simp)
  rw [hgd.fderiv, add_sub_cancel_left]
  refine (norm_fderiv_smul_le hr.le hδ.le (by positivity) hχd hχ01 hχ'b hχs
    (fun y hy ↦ hhd y (hrU hy).1) (fun y hy ↦ (hrU hy).2.le) (by simp [h]) x).trans_eq ?_
  field_simp
  simp only [δ]
  field_simp

/-- **A local diffeomorphism agrees near a point with a global homeomorphism.** A map `f : E → F`
that is `C^k` (`k ≥ 1`) on an open set `U`, with invertible derivative `A` at `x₀ ∈ U`, agrees near
`x₀` with a homeomorphism `g : E ≃ₜ F` that is `C^k` and whose derivative stays within
`‖A⁻¹‖⁻¹ / 2` of `A` everywhere. In particular every derivative of `g` is invertible
(`ContinuousLinearMap.isInvertible_of_norm_sub_le_half`). -/
theorem ContDiffOn.exists_homeomorph_eventuallyEq_nnNorm_fderiv_sub_le {f : E → F} {U : Set E}
    {k : ℕ∞} (hf : ContDiffOn ℝ k f U) (hU : IsOpen U) (hk : 1 ≤ k) {x₀ : E} (hx₀ : x₀ ∈ U)
    {A : E ≃L[ℝ] F} (hA : fderiv ℝ f x₀ = A) :
    ∃ g : E ≃ₜ F, ContDiff ℝ k g ∧ ⇑g =ᶠ[𝓝 x₀] f ∧
      ∀ x, ‖fderiv ℝ g x - A‖₊ ≤ ‖(A.symm : F →L[ℝ] E)‖₊⁻¹ / 2 := by
  rcases A.subsingleton_or_nnNorm_symm_pos with hE | hpos
  · have : Subsingleton F := A.toEquiv.symm.subsingleton
    refine ⟨A.toHomeomorph, A.contDiff, .of_forall fun x ↦ Subsingleton.elim _ _, fun x ↦ ?_⟩
    rw [Subsingleton.elim (fderiv ℝ _ x - _) 0, nnNorm_zero]
    exact zero_le
  set c : ℝ≥0 := ‖(A.symm : F →L[ℝ] E)‖₊⁻¹ / 2
  obtain ⟨g, hg, hgf, hgd⟩ := hf.exists_contDiff_eventuallyEq_norm_fderiv_sub_le hU hk hx₀
    (ε := c) (NNReal.coe_pos.2 (half_pos (inv_pos.2 hpos)))
  rw [hA] at hgd
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hk).ne'
  have happrox : ApproximatesLinearOn g (A : E →L[ℝ] F) univ c :=
    convex_univ.approximatesLinearOn_of_nnnorm_fderiv_sub_le
      (fun x _ ↦ hg.differentiable hk' x) fun x _ ↦ by exact_mod_cast hgd x
  exact ⟨happrox.toHomeomorph g (.inr (NNReal.half_lt_self (inv_pos.2 hpos).ne')), hg, hgf,
    fun x ↦ by exact_mod_cast hgd x⟩

/-- A `C^k` map (`k ≥ 1`) whose derivative stays within `‖A⁻¹‖⁻¹ / 2` of a linear equivalence `A`
everywhere has invertible derivatives and invertible Hadamard factors `∫₀¹ Dg(y + t (x - y)) dt`. -/
private theorem ContDiff.isUnit_fderiv_and_hadamardFactor_of_nnNorm_fderiv_sub_le {g : E → E}
    {k : ℕ∞} (hg : ContDiff ℝ k g) (hk : 1 ≤ k) {A : E ≃L[ℝ] E}
    (hgd : ∀ x, ‖fderiv ℝ g x - A‖₊ ≤ ‖(A.symm : E →L[ℝ] E)‖₊⁻¹ / 2) :
    (∀ y, IsUnit (fderiv ℝ g y)) ∧ ∀ x y, IsUnit (hadamardFactor g y x) := by
  refine ⟨fun y ↦ ?_, fun x y ↦ ?_⟩
  · exact ContinuousLinearMap.isInvertible_iff_isUnit.1
      (ContinuousLinearMap.isInvertible_of_norm_sub_le_half A (hgd y))
  · refine ContinuousLinearMap.isInvertible_iff_isUnit.1
      (ContinuousLinearMap.isInvertible_of_norm_sub_le_half A ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hk).ne'
    exact norm_hadamardFactor_sub_le (hg.continuous_fderiv (by exact_mod_cast hk')).continuousOn
      fun z _ ↦ by exact_mod_cast hgd z

/-- **A local diffeomorphism agrees near each point with a global diffeomorphism with invertible
averaged derivatives.** Near each point `x₀` of its source, an open partial homeomorphism `κ` of a
finite-dimensional real normed space that is `C^k` (`k ≥ 1`) with `C^k` inverse agrees, on an open
neighbourhood `N` of `x₀` in its source, with a `C^k` homeomorphism `κ'` of the whole space all of
whose derivatives and Hadamard factors `∫₀¹ Dκ'(y + t (x - y)) dt` are invertible. -/
theorem OpenPartialHomeomorph.exists_eqOn_homeomorph_isUnit_hadamardFactor
    (κ : OpenPartialHomeomorph E E) {k : ℕ∞} (hκ : ContDiffOn ℝ k κ κ.source)
    (hκ' : ContDiffOn ℝ k κ.symm κ.target) (hk : 1 ≤ k) {x₀ : E} (hx₀ : x₀ ∈ κ.source) :
    ∃ N : Set E, IsOpen N ∧ x₀ ∈ N ∧ N ⊆ κ.source ∧
      ∃ κ' : E ≃ₜ E, ContDiff ℝ k κ' ∧ (∀ y, IsUnit (fderiv ℝ κ' y)) ∧
        (∀ x y, IsUnit (hadamardFactor κ' y x)) ∧ EqOn κ' κ N := by
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hk).ne'
  obtain ⟨A, hA⟩ := κ.isInvertible_fderiv_of_contDiffOn hκ hκ' hk' hx₀
  obtain ⟨κ', hκ'c, hκ'κ, hκ'd⟩ := hκ.exists_homeomorph_eventuallyEq_nnNorm_fderiv_sub_le
    κ.open_source hk hx₀ hA.symm
  obtain ⟨N, hN, hNo, hx₀N⟩ := _root_.eventually_nhds_iff.1 (hκ'κ.and (κ.open_source.mem_nhds hx₀))
  obtain ⟨hκ'u, hκ'Φ⟩ := hκ'c.isUnit_fderiv_and_hadamardFactor_of_nnNorm_fderiv_sub_le hk hκ'd
  exact ⟨N, hNo, hx₀N, fun y hy ↦ (hN y hy).2, κ', hκ'c, hκ'u, hκ'Φ, fun y hy ↦ (hN y hy).1⟩

/-! ### Families of local diffeomorphisms -/

namespace TauCeti

omit [FiniteDimensional ℝ E] in
/-- **Inverses of a family of maps approximating one linear equivalence.** If the maps `g p` of a
family of homeomorphisms, jointly continuous in the point and the parameter, all approximate the
linear equivalence `A` on the whole space with a constant `c < ‖A⁻¹‖₊⁻¹`, then their inverses are
jointly continuous too. Indeed each `g p` is antilipschitz with the constant `(‖A⁻¹‖₊⁻¹ - c)⁻¹`,
so `‖(g p)⁻¹ z - y‖ ≤ (‖A⁻¹‖₊⁻¹ - c)⁻¹ ‖z - g p y‖`. -/
theorem continuous_symm_of_forall_approximatesLinearOn {P : Type*} [TopologicalSpace P]
    {g : P → E ≃ₜ F} (hg : Continuous fun q : E × P ↦ g q.2 q.1) {A : E ≃L[ℝ] F} {c : ℝ≥0}
    (hgA : ∀ p, ApproximatesLinearOn (g p) (A : E →L[ℝ] F) univ c)
    (hc : c < ‖(A.symm : F →L[ℝ] E)‖₊⁻¹) :
    Continuous fun q : F × P ↦ (g q.2).symm q.1 := by
  set K : ℝ≥0 := (‖(A.symm : F →L[ℝ] E)‖₊⁻¹ - c)⁻¹
  have hK : ∀ p (x y : E), dist x y ≤ K * dist (g p x) (g p y) := fun p x y ↦
    ((hgA p).antilipschitzWith (.inr hc)).le_mul_dist ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
  refine continuous_iff_continuousAt.2 fun ⟨z₀, p₁⟩ ↦ ?_
  set y₀ := (g p₁).symm z₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  -- `‖(g p)⁻¹ z - y₀‖ ≤ K ‖z - g p y₀‖`, and `g p y₀ → g p₁ y₀ = z₀`.
  have hlim : Tendsto (fun q : F × P ↦ (K : ℝ) * dist q.1 (g q.2 y₀)) (𝓝 (z₀, p₁))
      (𝓝 ((K : ℝ) * dist z₀ (g p₁ y₀))) :=
    (continuous_const.mul (continuous_fst.dist
      (hg.comp (continuous_const.prodMk continuous_snd)))).tendsto _
  rw [Homeomorph.apply_symm_apply, dist_self, mul_zero] at hlim
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ ?_) hlim
  calc dist ((g q.2).symm q.1) y₀
      ≤ K * dist (g q.2 ((g q.2).symm q.1)) (g q.2 y₀) := hK q.2 _ _
    _ = K * dist q.1 (g q.2 y₀) := by rw [Homeomorph.apply_symm_apply]

end TauCeti

/-- **A family of local diffeomorphisms agrees near a point with a family of global
homeomorphisms.** Let `f : E × P → F` be `C^k` (`k ≥ 1`) on an open set `U` of `E × P`, with
`(x₀, p₀) ∈ U`, such that the partial derivative `A` of `x ↦ f (x, p₀)` at `x₀` is invertible. Then
`f` agrees near `(x₀, p₀)` with `(x, p) ↦ g p x` for a family of homeomorphisms `g p : E ≃ₜ F` that
is `C^k` jointly in `(x, p)`, whose inverses are jointly continuous, and whose derivatives stay
within `‖A⁻¹‖⁻¹ / 2` of `A` everywhere, so that all of them are invertible
(`ContinuousLinearMap.isInvertible_of_norm_sub_le_half`). This is the parametric form of
`ContDiffOn.exists_homeomorph_eventuallyEq_nnNorm_fderiv_sub_le`. -/
theorem ContDiffOn.exists_homeomorph_family_eventuallyEq_nnNorm_fderiv_sub_le {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : E × P → F}
    {U : Set (E × P)} {k : ℕ∞} (hf : ContDiffOn ℝ k f U) (hU : IsOpen U) (hk : 1 ≤ k) {x₀ : E}
    {p₀ : P} (h₀ : (x₀, p₀) ∈ U) {A : E ≃L[ℝ] F} (hA : fderiv ℝ (fun x ↦ f (x, p₀)) x₀ = A) :
    ∃ g : P → E ≃ₜ F, ContDiff ℝ k (fun q : E × P ↦ g q.2 q.1) ∧
      Continuous (fun q : F × P ↦ (g q.2).symm q.1) ∧
      (fun q : E × P ↦ g q.2 q.1) =ᶠ[𝓝 (x₀, p₀)] f ∧
      ∀ p x, ‖fderiv ℝ (g p) x - A‖₊ ≤ ‖(A.symm : F →L[ℝ] E)‖₊⁻¹ / 2 := by
  rcases A.subsingleton_or_nnNorm_symm_pos with hE | hpos
  · have : Subsingleton F := A.toEquiv.symm.subsingleton
    refine ⟨fun _ ↦ A.toHomeomorph, A.contDiff.comp contDiff_fst,
      (A.symm.continuous.comp continuous_fst), .of_forall fun q ↦ Subsingleton.elim _ _,
      fun p x ↦ ?_⟩
    rw [Subsingleton.elim (fderiv ℝ _ x - _) 0, nnNorm_zero]
    exact zero_le
  set c : ℝ≥0 := ‖(A.symm : F →L[ℝ] E)‖₊⁻¹ / 2
  have hc : c < ‖(A.symm : F →L[ℝ] E)‖₊⁻¹ := NNReal.half_lt_self (inv_pos.2 hpos).ne'
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hk).ne'
  obtain ⟨G, hG, hGf, hGd⟩ := hf.exists_contDiff_eventuallyEq_norm_fderiv_sub_le hU hk h₀
    (ε := c) (NNReal.coe_pos.2 (half_pos (inv_pos.2 hpos)))
  -- The partial derivatives of `G` in the first variable are those of `G` composed with `inl`.
  have hpart : ∀ (H : E × P → F) (q : E × P), DifferentiableAt ℝ H q →
      fderiv ℝ (fun x ↦ H (x, q.2)) q.1 = (fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ E P) :=
    fun H q hH ↦ (hH.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)).fderiv
  have hf₀ : fderiv ℝ f (x₀, p₀) ∘L ContinuousLinearMap.inl ℝ E P = A := by
    rw [← hA, hpart f (x₀, p₀) ((hf.differentiableOn hk' _ h₀).differentiableAt
      (hU.mem_nhds h₀))]
  have hGd' : ∀ p x, ‖fderiv ℝ (fun x ↦ G (x, p)) x - A‖₊ ≤ c := fun p x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, hpart G (x, p) (hG.differentiable hk' _), ← hf₀,
      ← ContinuousLinearMap.sub_comp]
    have hinl := mul_le_mul (hGd (x, p)) (ContinuousLinearMap.norm_inl_le_one ℝ E P)
      (norm_nonneg _) (NNReal.coe_nonneg c)
    rw [mul_one] at hinl
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans hinl
  have happrox : ∀ p, ApproximatesLinearOn (fun x ↦ G (x, p)) (A : E →L[ℝ] F) univ c :=
    fun p ↦ convex_univ.approximatesLinearOn_of_nnnorm_fderiv_sub_le
      (fun x _ ↦ (hG.differentiable hk' _).comp x (differentiableAt_id.prodMk
        (differentiableAt_const p))) fun x _ ↦ hGd' p x
  set g : P → E ≃ₜ F := fun p ↦ (happrox p).toHomeomorph _ (.inr hc)
  -- By definition, `toHomeomorph` coerces to the map it is built from (through
  -- `toOpenPartialHomeomorph`, whose coercion lemma `toOpenPartialHomeomorph_coe` is `rfl`).
  have hgG : (fun q : E × P ↦ g q.2 q.1) = G := rfl
  exact ⟨g, hgG ▸ hG,
    TauCeti.continuous_symm_of_forall_approximatesLinearOn (hgG ▸ hG.continuous) happrox hc,
    hgG ▸ hGf, hGd'⟩

/-- **A family of local diffeomorphisms agrees near a point with a family of global
diffeomorphisms with invertible averaged derivatives.** Let `f : E × P → E` be `C^k` (`k ≥ 1`) on
an open set `U`, with `(x₀, p₀) ∈ U` and an invertible partial derivative of `x ↦ f (x, p₀)` at
`x₀`. Then there are open neighbourhoods `N` of `x₀` and `O` of `p₀` and a family of
homeomorphisms `g p` of `E`, `C^k` jointly in `(x, p)` with jointly continuous inverses, such that
`g p = f (·, p)` on `N` for `p ∈ O`, and all derivatives and Hadamard factors
`∫₀¹ D(g p)(y + t (x - y)) dt` of every `g p` are invertible. This is the parametric form of
`OpenPartialHomeomorph.exists_eqOn_homeomorph_isUnit_hadamardFactor`. -/
theorem ContDiffOn.exists_isOpen_eqOn_homeomorph_family_isUnit_hadamardFactor {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : E × P → E}
    {U : Set (E × P)} {k : ℕ∞} (hf : ContDiffOn ℝ k f U) (hU : IsOpen U) (hk : 1 ≤ k) {x₀ : E}
    {p₀ : P} (h₀ : (x₀, p₀) ∈ U) (hA : IsUnit (fderiv ℝ (fun x ↦ f (x, p₀)) x₀)) :
    ∃ N : Set E, IsOpen N ∧ x₀ ∈ N ∧ ∃ O : Set P, IsOpen O ∧ p₀ ∈ O ∧
      ∃ g : P → E ≃ₜ E, ContDiff ℝ k (fun q : E × P ↦ g q.2 q.1) ∧
        Continuous (fun q : E × P ↦ (g q.2).symm q.1) ∧ (∀ p y, IsUnit (fderiv ℝ (g p) y)) ∧
        (∀ p x y, IsUnit (hadamardFactor (g p) y x)) ∧ ∀ p ∈ O, ∀ x ∈ N, g p x = f (x, p) := by
  obtain ⟨A, hA⟩ := ContinuousLinearMap.isInvertible_iff_isUnit.2 hA
  obtain ⟨g, hgc, hgs, hgf, hgd⟩ :=
    hf.exists_homeomorph_family_eventuallyEq_nnNorm_fderiv_sub_le hU hk h₀ hA.symm
  obtain ⟨N, O, hN, hx₀, hO, hp₀, hNO⟩ := mem_nhds_prod_iff'.1 hgf
  have hg (p : P) : ContDiff ℝ k (g p) := hgc.comp (contDiff_id.prodMk contDiff_const)
  have hgu (p : P) := (hg p).isUnit_fderiv_and_hadamardFactor_of_nnNorm_fderiv_sub_le hk (hgd p)
  exact ⟨N, hN, hx₀, O, hO, hp₀, g, hgc, hgs, fun p ↦ (hgu p).1, fun p ↦ (hgu p).2,
    fun p hp x hx ↦ hNO (mk_mem_prod hx hp)⟩
