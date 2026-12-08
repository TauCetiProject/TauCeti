/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Manifold
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.ForcedDisc
import TauCeti.Analysis.Complex.Wirtinger.ConstantForcing

/-!
# The a priori bounds of Gromov's forced discs

Let `L` be a compact Lagrangian submanifold of `ℂⁿ`, or more generally of a finite-dimensional
complex inner product space `E` with the symplectic form `Im ⟪·, ·⟫_ℂ`
(`TauCeti.imInnerSymplecticForm`), parametrized by an embedding `i : L → E`. Gromov shows that `L`
bounds a nonconstant holomorphic disc by deforming the Cauchy–Riemann equation for discs
`u : (D, ∂D) → (E, L)` by a Hamiltonian term,

`u_s + i u_t = ∇_w H(λ, z, u)`,  `λ ∈ [0, 1]`,

in the coordinate `z = s + i t` of the disc, where `∇_w` is the gradient in `w ∈ E` for the real
inner product `Re ⟪·, ·⟫_ℂ`. Put `R = max_L ‖i‖`. The Hamiltonians are chosen with
`H(0, z, w) = 0`, `H(1, z, w) = Re ⟪a, w⟫_ℂ` and `H(λ, z, w) = λ Re ⟪a, w⟫_ℂ` for `‖w‖ ≥ C`, for a
radius `C ≥ R` and a vector `a` with `‖a‖ > 2 R`. This file proves the a priori bounds of this
family, the input to its compactness and to the contradiction at its ends.

* **The radius.** For a compact space `L` with two distinct points, such as a compact, nonempty
  manifold modelled on a nontrivial space (`ModelWithCorners.perfectSpace`,
  `PerfectSpace.nontrivial`), for instance a compact Lagrangian submanifold of `ℂⁿ` with `n ≥ 1`,
  and a continuous injective `i`, the maximum `R` of `‖i‖` is attained and positive
  (`TauCeti.exists_pos_forall_norm_le_and_exists_norm_eq`): the two points do not both go to `0`.
* **The forcing far out.** Where `‖w‖ > C`, the Hamiltonian is `λ Re ⟪a, w⟫_ℂ` on a neighbourhood of
  `w`, so its gradient there is the constant `λ a`
  (`TauCeti.eq_smul_of_hasGradientAt_of_lt_norm`).
* **The image bound.** A solution of `u_s + i u_t = G(z, u)` whose forcing `G` is a constant `a`
  where `‖w‖ > C`, with boundary values of norm at most `C`, satisfies `‖u‖ ≤ C` on the whole disc
  (`TauCeti.norm_le_of_fderiv_add_I_smul_eq_of_norm_le_sphere`): where `‖u‖ > C` it solves
  `u_s + i u_t = a`, so it is harmonic there, and the weak maximum principle applies.
* **The exclusion at `λ = 1`.** There the forcing is `a` everywhere, and a solution of
  `u_s + i u_t = a` on the disc of radius `r` with boundary values of norm at most `R` has
  `r ‖a‖ ≤ 2 R` (`TauCeti.mul_norm_le_two_mul_of_hasGradientAt`), by Cauchy's theorem
  `π r² a = r ∫₀^{2π} e^{iθ} u(c + r e^{iθ}) dθ`
  (`TauCeti.mul_norm_le_of_conjWirtingerDeriv_apply_one_eq`). So for `‖a‖ > 2 R` the unit disc has
  no solution with boundary on `L` at `λ = 1`.
* **The energy.** If the boundary loop of a solution lifts to a loop on `L` whose class in
  `H₁(L; ℤ)` vanishes, as for a disc in the class of the constant discs, its symplectic area is
  zero, so its energy is `(1/2) ∫_D ‖G(z, u)‖²`. A forcing of norm at most `M` along the solution
  therefore bounds the energy by `π r² M² / 2`
  (`TauCeti.stdComplexLineEnergy_ball_le_of_fderiv_add_I_smul_eq`), and without forcing such a
  disc is constant, at a point of `i(L)` (`TauCeti.exists_eqOn_const_of_fderiv_add_I_smul_eq_zero`),
  as at `λ = 0`.
* **The family.** Together: for a Hamiltonian family whose gradient is continuous in `(λ, z, w)`,
  one constant bounds the energy of every solution with boundary on `L` in the class of the
  constant discs, for every `λ ∈ [0, 1]`, and every such solution has image in the ball of radius
  `C` (`TauCeti.exists_forall_norm_le_and_stdComplexLineEnergy_ball_le_of_hasGradientAt`). The
  image bound and the bounded forcing give the uniform energy bound.

The real inner product `Re ⟪·, ·⟫_ℂ` of `E` is not a global instance in Mathlib; the statements
about gradients use it as a local instance, as in
`TauCeti.Geometry.Symplectic.Complex.ImInner.Basic`.

## Main results

* `TauCeti.exists_pos_forall_norm_le_and_exists_norm_eq`: the radius `R = max_L ‖i‖` is positive.
* `TauCeti.eq_smul_of_hasGradientAt_of_lt_norm`: the forcing far out is `λ a`.
* `TauCeti.norm_le_of_fderiv_add_I_smul_eq_of_norm_le_sphere`: the image bound.
* `TauCeti.mul_norm_le_two_mul_of_hasGradientAt`: the exclusion estimate.
* `TauCeti.stdComplexLineEnergy_ball_le_of_fderiv_add_I_smul_eq`: the energy bound.
* `TauCeti.exists_eqOn_const_of_fderiv_add_I_smul_eq_zero`: the discs without forcing are constant.
* `TauCeti.exists_forall_norm_le_and_stdComplexLineEnergy_ball_le_of_hasGradientAt`: the uniform
  bounds on the family.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347 (compact Lagrangian submanifolds of `ℂⁿ` bound holomorphic discs).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, §2.2 (the energy identity).
-/

public section

open Complex Metric Set MeasureTheory TauCeti.HurewiczOne
open scoped Real InnerProductSpace Manifold ContDiff Topology

namespace TauCeti

/-! ### The radius of a compact submanifold -/

/-- **The radius of a compact submanifold is positive.** Let `L` be a compact space with at least
two points, such as a compact, nonempty manifold modelled on a nontrivial real normed space
(`ModelWithCorners.perfectSpace` and `PerfectSpace.nontrivial`), and `i : L → F` continuous and
injective, such as a compact Lagrangian submanifold of `ℂⁿ`, `n ≥ 1`. Then `‖i‖` attains its
maximum `R`, and `R > 0`. -/
theorem exists_pos_forall_norm_le_and_exists_norm_eq {L F : Type*} [TopologicalSpace L]
    [CompactSpace L] [Nontrivial L] [NormedAddCommGroup F] {i : L → F} (hi : Continuous i)
    (hinj : Function.Injective i) :
    ∃ R > 0, (∀ x, ‖i x‖ ≤ R) ∧ ∃ x, ‖i x‖ = R := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_norm.comp hi).continuousOn
  have hle : ∀ x, ‖i x‖ ≤ ‖i x₀‖ := fun x ↦ hx₀ (mem_univ x)
  refine ⟨‖i x₀‖, ?_, hle, x₀, rfl⟩
  by_contra hR
  have h0 (x : L) : i x = 0 := norm_le_zero_iff.1 ((hle x).trans (not_lt.1 hR))
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L
  exact hxy (hinj ((h0 x).trans (h0 y).symm))

/-! ### The forcing far out -/

section Gradient

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The forcing far out.** If a real function `H` on a complex inner product space equals
`t Re ⟪a, v⟫_ℂ` wherever `‖v‖ ≥ C`, then at every `w` with `‖w‖ > C` its gradient for the real inner
product `Re ⟪·, ·⟫_ℂ` is `t a`. -/
theorem eq_smul_of_hasGradientAt_of_lt_norm {H : E → ℝ} {a g w : E} {t C : ℝ}
    (hH : ∀ v, C ≤ ‖v‖ → H v = t * re ⟪a, v⟫_ℂ) (hg : HasGradientAt H g w) (hw : C < ‖w‖) :
    g = t • a := by
  have hlin : HasGradientAt (fun v ↦ t * re ⟪a, v⟫_ℂ) (t • a) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (InnerProductSpace.toDual ℝ E (t • a)).hasFDerivAt using 1
    ext v
    simp [real_inner_eq_re_inner]
  have heq : H =ᶠ[𝓝 w] fun v ↦ t * re ⟪a, v⟫_ℂ :=
    Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hw)
      fun v hv ↦ hH v hv.le
  exact hg.unique (hlin.congr_of_eventuallyEq heq)

end Gradient

/-! ### The image bound -/

section Estimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u : ℂ → E} {c : ℂ} {r : ℝ}

/-- The equation `u_s + i u_t = a` says that the conjugate Wirtinger derivative of `u` is
`a / 2`. -/
private theorem conjWirtingerDeriv_apply_one_eq_of_fderiv_add_I_smul_eq {z : ℂ} {a : E}
    (h : fderiv ℝ u z 1 + I • fderiv ℝ u z I = a) :
    conjWirtingerDeriv u z 1 = (2 : ℂ)⁻¹ • a := by
  rw [← h, fderiv_apply_one_add_I_smul_fderiv_apply_I, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

/-- **The image bound for forced discs.** Let `u` be continuous on the closed disc
`‖z - c‖ ≤ r`, `r > 0`, and solve `u_s + i u_t = G(z, u)` at the points of the open disc where
`‖u‖ > C`, for a forcing `G` which is a constant `a` wherever `‖w‖ > C`. If `‖u‖ ≤ C` on the
boundary circle, then `‖u‖ ≤ C` on the whole closed disc. Nothing is assumed where `‖u‖ ≤ C`. -/
theorem norm_le_of_fderiv_add_I_smul_eq_of_norm_le_sphere [CompleteSpace E] {G : ℂ → E → E}
    {a : E} {C : ℝ} (hr : 0 < r) (hc : ContinuousOn u (closedBall c r))
    (hd : ∀ z ∈ ball c r, C < ‖u z‖ → DifferentiableAt ℝ u z)
    (hu : ∀ z ∈ ball c r, C < ‖u z‖ → fderiv ℝ u z 1 + I • fderiv ℝ u z I = G z (u z))
    (hG : ∀ z ∈ ball c r, ∀ w, C < ‖w‖ → G z w = a)
    (hbd : ∀ z ∈ sphere c r, ‖u z‖ ≤ C) :
    ∀ z ∈ closedBall c r, ‖u z‖ ≤ C := by
  refine norm_le_of_conjWirtingerDeriv_apply_one_eq_of_norm_le_frontier (b := (2 : ℂ)⁻¹ • a)
    (isCompact_closedBall c r) hc ?_ ?_ ?_
  · rwa [interior_closedBall c hr.ne']
  · rw [interior_closedBall c hr.ne']
    exact fun z hz hlt ↦ conjWirtingerDeriv_apply_one_eq_of_fderiv_add_I_smul_eq
      ((hu z hz hlt).trans (hG z hz _ hlt))
  · rwa [frontier_closedBall c hr.ne']

omit [InnerProductSpace ℂ E] in
/-- The boundary circle of a disc whose boundary values on `[-π, π]` lie in the image of a map of
norm at most `R` is mapped into the closed ball of radius `R`. -/
private theorem norm_le_of_forall_circleMap_eq {L : Type*} {i : L → E} {γ : ℝ → L} {R : ℝ}
    (hR : ∀ x, ‖i x‖ ≤ R) (hbd : ∀ θ ∈ uIcc (-π) π, u (circleMap c r θ) = i (γ θ))
    (hr : 0 ≤ r) : ∀ z ∈ sphere c r, ‖u z‖ ≤ R := by
  intro z hz
  rw [← abs_of_nonneg hr, ← range_circleMap,
    ← (periodic_circleMap c r).image_Ioc Real.two_pi_pos (-π)] at hz
  obtain ⟨θ, ⟨hθ₀, hθ⟩, rfl⟩ := hz
  rw [hbd θ (by rw [uIcc_of_le (by linarith [Real.pi_pos])]; constructor <;> linarith)]
  exact hR _

end Estimates

/-! ### The end of the family -/

section End

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {u : ℂ → E} {c : ℂ} {r : ℝ}

/-- **No forced disc at the end of Gromov's family.** Let `H(z, w) = Re ⟪a, w⟫_ℂ` for all `z` in
the open disc `‖z - c‖ < r` and all `w`, with gradient `G(z, w)` in `w`. A map `u`, continuous on
the closed disc, `r ≥ 0`, real differentiable on the open disc with `u_s + i u_t = G(z, u)` there,
and with boundary values of norm at most `R`, satisfies `r ‖a‖ ≤ 2 R`. So for `‖a‖ > 2 R` no disc of
radius `1` solves the equation with boundary on a submanifold of radius `R`. -/
theorem mul_norm_le_two_mul_of_hasGradientAt {H : ℂ → E → ℝ} {G : ℂ → E → E} {a : E} {R : ℝ}
    (hr : 0 ≤ r) (hgrad : ∀ z ∈ ball c r, ∀ w, HasGradientAt (H z) (G z w) w)
    (hH : ∀ z ∈ ball c r, ∀ w, H z w = re ⟪a, w⟫_ℂ) (hc : ContinuousOn u (closedBall c r))
    (hd : ∀ z ∈ ball c r, DifferentiableAt ℝ u z)
    (hu : ∀ z ∈ ball c r, fderiv ℝ u z 1 + I • fderiv ℝ u z I = G z (u z))
    (hbd : ∀ z ∈ sphere c r, ‖u z‖ ≤ R) :
    r * ‖a‖ ≤ 2 * R := by
  -- The forcing is `a` everywhere, so `\bar∂u = a / 2` and the mean identity bounds `r ‖a‖ / 2`.
  have hb (z : ℂ) (hz : z ∈ ball c r) : conjWirtingerDeriv u z 1 = (2 : ℂ)⁻¹ • a := by
    refine conjWirtingerDeriv_apply_one_eq_of_fderiv_add_I_smul_eq ?_
    rw [hu z hz, eq_smul_of_hasGradientAt_of_lt_norm (t := 1) (C := -1)
      (fun v _ ↦ by rw [hH z hz, one_mul]) (hgrad z hz (u z))
      ((neg_one_lt_zero).trans_le (norm_nonneg _)), one_smul]
  have h := mul_norm_le_of_conjWirtingerDeriv_apply_one_eq hr hc hd hb hbd
  rw [norm_smul, norm_inv, Complex.norm_ofNat] at h
  linarith

end End

/-! ### The energy -/

section Energy

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {u : ℂ → E} {c : ℂ} {r : ℝ}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type} [TopologicalSpace L]
  [ChartedSpace H' L] [T2Space L] [IsManifold I' ∞ L] {i : L → E} {γ : ℝ → L}

/-- **The energy of a forced disc with Lagrangian boundary.** Let `u` be `C²` on the open disc
`D = {‖z - c‖ < r}` and `C¹` up to its boundary circle, and solve `u_s + i u_t = G(z, u)` on `D`
with `‖G(z, u(z))‖ ≤ M`. If its boundary loop lifts along a smooth isotropic map `i : L → E` to a
`C¹` curve tracing a loop whose class in `H₁(L; ℤ)` vanishes, then the energy of `u` on `D` for the
standard structure of `E` is at most `π r² M² / 2`. -/
theorem stdComplexLineEnergy_ball_le_of_fderiv_add_I_smul_eq {G : ℂ → E → E} {M : ℝ}
    (hu₂ : ∀ z ∈ ball c r, ContDiffAt ℝ 2 u z) (hu₁ : ContDiffOn ℝ 1 u (closedBall c r))
    (hu : ∀ z ∈ ball c r, fderiv ℝ u z 1 + I • fderiv ℝ u z I = G z (u z))
    (hM : ∀ z ∈ ball c r, ‖G z (u z)‖ ≤ M) (hi : ContMDiff I' 𝓘(ℝ, E) ∞ i)
    (hiso : ∀ x (v w : TangentSpace I' x), (⟪mvfderiv I' i x v, mvfderiv I' i x w⟫_ℂ).im = 0)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I' 1 γ) (hbd : ∀ θ ∈ uIcc (-π) π, u (circleMap c r θ) = i (γ θ))
    {x : L} {ℓ : Path x x} (hℓ : ∀ t : unitInterval, ℓ t = γ (2 * π * t - π))
    (h0 : H₁AddEquivHomology ℤ (.of L) (loopClass ℤ (X := .of L) ℓ) = 0) :
    (imInnerSymplecticForm E).stdComplexLineEnergy (AlmostComplexStructure.ofComplexModule E)
        (fun z ↦ ((fderiv ℝ u z).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :
          (ℝ × ℝ) →ₗ[ℝ] E))
        (volume.restrict (ball c r)) ≤
      ENNReal.ofReal (π * r ^ 2 * M ^ 2 / 2) := by
  refine SymplecticForm.stdComplexLineEnergy_ball_le_of_loopClass_eq_zero
    imInnerSymplecticForm_compatible hu₂ hu₁ (fun z hz ↦ ?_) hi
    (isIsotropicMap_imInnerSymplecticForm_iff.2 hiso) hγ hbd hℓ h0
  -- The Cauchy–Riemann defect is the forcing, whose squared length is at most `M²`.
  rw [imInnerSymplecticForm_associatedBilinForm_apply, AlmostComplexStructure.ofComplexModule_apply,
    hu z hz, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM z hz) 2

/-- **Unforced discs with Lagrangian boundary are constant.** Let `u` be `C²` on the open disc
`‖z - c‖ < r` and `C¹` up to its boundary circle, with `u_s + i u_t = 0` on the open disc. If its
boundary loop lifts along a smooth isotropic map `i : L → E` to a `C¹` curve tracing a loop whose
class in `H₁(L; ℤ)` vanishes, then `u` is constant on the closed disc, with value a point of
`i(L)`. -/
theorem exists_eqOn_const_of_fderiv_add_I_smul_eq_zero
    (hu₂ : ∀ z ∈ ball c r, ContDiffAt ℝ 2 u z) (hu₁ : ContDiffOn ℝ 1 u (closedBall c r))
    (hu : ∀ z ∈ ball c r, fderiv ℝ u z 1 + I • fderiv ℝ u z I = 0)
    (hi : ContMDiff I' 𝓘(ℝ, E) ∞ i)
    (hiso : ∀ x (v w : TangentSpace I' x), (⟪mvfderiv I' i x v, mvfderiv I' i x w⟫_ℂ).im = 0)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I' 1 γ) (hbd : ∀ θ ∈ uIcc (-π) π, u (circleMap c r θ) = i (γ θ))
    {x : L} {ℓ : Path x x} (hℓ : ∀ t : unitInterval, ℓ t = γ (2 * π * t - π))
    (h0 : H₁AddEquivHomology ℤ (.of L) (loopClass ℤ (X := .of L) ℓ) = 0) :
    ∃ y, EqOn u (fun _ ↦ i y) (closedBall c r) := by
  have hhol (z : ℂ) (hz : z ∈ ball c r) : IsJHolomorphicAt
      (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (fun _ ↦ AlmostComplexStructure.ofComplexModule E) u z := by
    rw [isJHolomorphicAt_iff_fderiv_one_add_apply_fderiv_I_eq_zero
      ((hu₂ z hz).differentiableAt (by norm_num)), AlmostComplexStructure.ofComplexModule_apply]
    exact hu z hz
  obtain ⟨v, hv⟩ := SymplecticForm.exists_eqOn_const_of_loopClass_eq_zero hu₂ hu₁ hhol
    (fun _ _ ↦ imInnerSymplecticForm_compatible.tames) hi
    (isIsotropicMap_imInnerSymplecticForm_iff.2 hiso) hγ hbd hℓ h0
  -- The constant is the value at the boundary point `c + r`, which lies on `i(L)`.
  refine ⟨γ 0, fun z hz ↦ ?_⟩
  have h0π : (0 : ℝ) ∈ uIcc (-π) π := by
    rw [uIcc_of_le (by linarith [Real.pi_pos])]
    constructor <;> linarith [Real.pi_pos]
  have hcr : circleMap c r 0 ∈ closedBall c r := by
    simp [circleMap_zero, dist_eq_norm, abs_of_nonneg ((dist_nonneg).trans hz)]
  rw [hv hz, ← hbd 0 h0π, hv hcr]

/-! ### The family -/

/-- **Uniform bounds on Gromov's family of forced discs.** Let `H(t, z, w)` be real functions on a
finite-dimensional complex inner product space `E`, with gradients `G(t, z, w)` in `w` for the real
inner product `Re ⟪·, ·⟫_ℂ`, continuous on `[0, 1] × {‖z - c‖ ≤ r} × {‖w‖ ≤ C}`, and with
`H(t, z, w) = t Re ⟪a, w⟫_ℂ` wherever `‖w‖ ≥ C`. Let `i : L → E` be a smooth isotropic map with
`‖i‖ ≤ R ≤ C`. Then there is one constant `B` such that, for every `t ∈ [0, 1]`, every map `u`
which is `C²` on the open disc of radius `r` and `C¹` up to its boundary, solves
`u_s + i u_t = G(t, z, u)` on the open disc, and has its boundary loop lifting along `i` to a `C¹`
curve tracing a loop with vanishing class in `H₁(L; ℤ)`, has image in the closed ball of radius
`C` and energy at most `B`. -/
theorem exists_forall_norm_le_and_stdComplexLineEnergy_ball_le_of_hasGradientAt
    {H : ℝ → ℂ → E → ℝ} {G : ℝ → ℂ → E → E} {a : E} {R C : ℝ} (hr : 0 < r)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball c r, ∀ w, HasGradientAt (H t z) (G t z w) w)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball c r, ∀ w, C ≤ ‖w‖ → H t z w = t * re ⟪a, w⟫_ℂ)
    (hGc : ContinuousOn (fun p : ℝ × ℂ × E ↦ G p.1 p.2.1 p.2.2)
      (Icc 0 1 ×ˢ closedBall c r ×ˢ closedBall 0 C))
    (hi : ContMDiff I' 𝓘(ℝ, E) ∞ i)
    (hiso : ∀ x (v w : TangentSpace I' x), (⟪mvfderiv I' i x v, mvfderiv I' i x w⟫_ℂ).im = 0)
    (hR : ∀ x, ‖i x‖ ≤ R) (hRC : R ≤ C) :
    ∃ B, ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : ℂ → E) (γ : ℝ → L),
      (∀ z ∈ ball c r, ContDiffAt ℝ 2 u z) → ContDiffOn ℝ 1 u (closedBall c r) →
      (∀ z ∈ ball c r, fderiv ℝ u z 1 + I • fderiv ℝ u z I = G t z (u z)) →
      ContMDiff 𝓘(ℝ, ℝ) I' 1 γ → (∀ θ ∈ uIcc (-π) π, u (circleMap c r θ) = i (γ θ)) →
      ∀ {x : L} (ℓ : Path x x), (∀ s : unitInterval, ℓ s = γ (2 * π * s - π)) →
      H₁AddEquivHomology ℤ (.of L) (loopClass ℤ (X := .of L) ℓ) = 0 →
      (∀ z ∈ closedBall c r, ‖u z‖ ≤ C) ∧
        (imInnerSymplecticForm E).stdComplexLineEnergy (AlmostComplexStructure.ofComplexModule E)
          (fun z ↦ ((fderiv ℝ u z).comp (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :
            (ℝ × ℝ) →ₗ[ℝ] E))
          (volume.restrict (ball c r)) ≤ ENNReal.ofReal B := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod ((isCompact_closedBall c r).prod
    (isCompact_closedBall (0 : E) C))).exists_bound_of_continuousOn hGc
  refine ⟨π * r ^ 2 * M ^ 2 / 2, fun t ht u γ hu₂ hu₁ hu hγ hbd x ℓ hℓ h0 ↦ ?_⟩
  -- The image bound: far out the forcing is the constant `t a`, and the boundary lies on `i(L)`.
  have himage : ∀ z ∈ closedBall c r, ‖u z‖ ≤ C :=
    norm_le_of_fderiv_add_I_smul_eq_of_norm_le_sphere hr hu₁.continuousOn
      (fun z hz _ ↦ (hu₂ z hz).differentiableAt (by norm_num)) (fun z hz _ ↦ hu z hz)
      (fun z hz w hw ↦ eq_smul_of_hasGradientAt_of_lt_norm (hH t ht z hz) (hgrad t ht z hz w) hw)
      fun z hz ↦ (norm_le_of_forall_circleMap_eq hR hbd hr.le z hz).trans hRC
  refine ⟨himage, stdComplexLineEnergy_ball_le_of_fderiv_add_I_smul_eq hu₂ hu₁ hu
    (fun z hz ↦ ?_) hi hiso hγ hbd hℓ h0⟩
  -- Along the solution, the forcing is bounded by its maximum on the compact set.
  exact hM (t, z, u z) ⟨ht, ball_subset_closedBall hz,
    mem_closedBall_zero_iff.2 (himage z (ball_subset_closedBall hz))⟩

end Energy

end TauCeti
