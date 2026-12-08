/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.AlmostExistence
public import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.Basic
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

/-!
# Closed characteristics of spheres

Let `ω` be a linear symplectic form on a finite-dimensional real inner product space `V` whose
inner product is the metric of a compatible complex structure `J`, `ω(u, J v) = ⟪u, v⟫`, and regard
`V` as a symplectic manifold with the constant form `ω`. The levels of the quadratic Hamiltonian
`H(y) = a ‖y‖²`, `a ≠ 0`, at values `c` with `a c > 0` are the round spheres about the origin. This
file describes their characteristic foliation and their closed characteristics
(`TauCeti.SmoothTwoForm.HasContractibleClosedCharacteristic`).

The integral curves of the Hamiltonian vector field `X_H(y) = -2 a J y` are exactly the rotations
`t ↦ cos (2 a t) x - sin (2 a t) J x` along the complex lines of `J`
(`TauCeti.SymplecticForm.isMIntegralCurve_constSmooth_hamiltonianVectorField_mul_norm_sq_iff`).
So every leaf of the characteristic foliation of a sphere is a great circle in a complex line, and
every one of them is closed, of least period `π / |a|`:

* each sphere carries a closed characteristic of period `π / |a|`, contractible in every convex set
  containing it
  (`TauCeti.SymplecticForm.hasContractibleClosedCharacteristicOfPeriodLE_mul_norm_sq`);
* no closed characteristic of `H`, on any level and whatever set contractibility is tested in, has
  a period below `π / |a|`
  (`SymplecticForm.pi_div_abs_le_of_hasContractibleClosedCharacteristicOfPeriodLE_mul_norm_sq`).

Since every nearby level is again a sphere, every sphere has the contractible almost existence
property (`TauCeti.SmoothTwoForm.HasContractibleAlmostExistence`) in every convex neighbourhood
(`TauCeti.SymplecticForm.hasContractibleAlmostExistence_mul_norm_sq`), with a closed characteristic
on every nearby level and not only on almost every one. This is the model case of the property, in
every dimension; the case of the plane is `TauCeti.hasContractibleAlmostExistence_oscillator`.

On a complex inner product space `G`, such as `ℂⁿ`, with the symplectic form `Im ⟪·, ·⟫_ℂ`
(`TauCeti.imInnerSymplecticForm`), which on `ℂⁿ` is the standard form `Σⱼ dqⱼ ∧ dpⱼ` in the
coordinates `zⱼ = qⱼ + i pⱼ`, and with `J` the multiplication by `i`, the rotations are the curves
`t ↦ e^{-it} z`. So the characteristic foliation of the unit sphere `S²ⁿ⁻¹ ⊂ ℂⁿ` consists of the
Hopf circles, run clockwise by the flow of `|z|² / 2` with period `2π`
(`TauCeti.SymplecticForm.isMIntegralCurve_imInnerSymplecticForm_norm_sq_div_two_iff`). They are
the Reeb orbits of the standard contact form of the sphere
(`TauCeti.SymplecticForm.isMIntegralCurve_reebVectorField_sphereContactForm_iff_eq_circleExp_smul`),
traversed backwards.

## Main results

* `TauCeti.SymplecticForm.isMIntegralCurve_constSmooth_hamiltonianVectorField_mul_norm_sq_iff`:
  the integral curves of `a ‖y‖²` are the rotations along the complex lines of `J`.
* `TauCeti.SymplecticForm.hasContractibleClosedCharacteristicOfPeriodLE_mul_norm_sq_iff`: a sphere
  carries a closed characteristic of period at most `τ`, contractible in a convex set containing
  it, exactly when `π / |a| ≤ τ`.
* `TauCeti.SymplecticForm.hasContractibleAlmostExistence_mul_norm_sq`: every sphere has the
  contractible almost existence property in every convex neighbourhood.
* `TauCeti.SymplecticForm.isMIntegralCurve_imInnerSymplecticForm_norm_sq_div_two_iff`: in a
  complex inner product space the characteristic foliation of the spheres is by the Hopf circles.

## References

* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Sections 1.1 and 4.1 (the characteristic line bundle of a hypersurface; the spheres and the Hopf
  circles).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 1.1 (the contractible almost
  existence property).
-/

public section

open Filter Function Metric Set Topology
open scoped Manifold RealInnerProductSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V} {a c τ : ℝ} {W : Set V}

omit [FiniteDimensional ℝ V] in
/-- On the model space, an integral curve of a vector field is a curve with the field as its
derivative; `IsIntegralCurve` is by definition this condition. -/
private theorem isMIntegralCurve_iff_hasDerivAt {X : V → V} {γ : ℝ → V} :
    IsMIntegralCurve (I := 𝓘(ℝ, V)) γ X ↔ ∀ t, HasDerivAt γ (X (γ t)) t :=
  isMIntegralCurve_iff_isMIntegralCurveOn.trans <|
    isMIntegralCurveOn_iff_isIntegralCurveOn.trans isIntegralCurveOn_univ

/-- **The characteristic foliation of the spheres.** If the inner product of `V` is the metric
`ω(·, J ·)`, a curve is an integral curve of the Hamiltonian vector field of `y ↦ a ‖y‖²` for the
constant form `ω` exactly when it is the rotation `t ↦ cos (2 a t) γ(0) - sin (2 a t) J γ(0)` of
its initial value along the complex line of `J` through it. -/
theorem isMIntegralCurve_constSmooth_hamiltonianVectorField_mul_norm_sq_iff
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) {γ : ℝ → V} :
    IsMIntegralCurve γ (ω.constSmooth.hamiltonianVectorField fun y ↦ a * ‖y‖ ^ 2) ↔
      ∀ t, γ t = Real.cos (2 * a * t) • γ 0 - Real.sin (2 * a * t) • J (γ 0) := by
  rw [hamiltonianVectorField_constSmooth, isMIntegralCurve_iff_hasDerivAt]
  refine ⟨fun h ↦ eq_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq hg h, fun h t ↦ ?_⟩
  have key := hasDerivAt_hamiltonianVectorField_mul_norm_sq hg a (γ 0) t
  rwa [← funext h, ← h t] at key

omit [FiniteDimensional ℝ V] in
/-- If the inner product of `V` is the metric `ω(·, J ·)`, the rotations along the complex lines
of `J` preserve the norm. -/
private theorem norm_cos_smul_sub_sin_smul (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (θ : ℝ) (x : V) :
    ‖Real.cos θ • x - Real.sin θ • J x‖ = ‖x‖ := by
  -- `x` and `J x` are orthogonal and have the same norm.
  have horth : ⟪x, J x⟫ = 0 := by
    rw [← hg, J.apply_apply]
    simp
  have hJ := ω.norm_apply_eq_norm_of_apply_apply_self_eq_inner (fun v ↦ hg v v) x
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, inner_smul_left,
    inner_smul_right, horth, norm_smul, norm_smul, hJ, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [mul_zero, mul_pow, sq_abs]
  linear_combination ‖x‖ ^ 2 * Real.cos_sq_add_sin_sq θ

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- For `a c > 0`, the level `a ‖y‖² = c` is the sphere of radius `√(c / a)` about the origin. -/
private theorem setOf_mul_norm_sq_eq (ha : a ≠ 0) (hc : 0 < a * c) :
    {y : V | a * ‖y‖ ^ 2 = c} = sphere 0 √(c / a) := by
  have hca : 0 < c / a := by
    rw [show c / a = a * c / a ^ 2 by field_simp]
    positivity
  ext y
  rw [mem_ofPred_eq, mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt hca.le, eq_div_iff ha, mul_comm]

/-- **Spheres carry closed characteristics of period `π / |a|`.** If the inner product of `V` is
the metric `ω(·, J ·)`, `a ≠ 0` and `a c > 0`, the sphere `a ‖y‖² = c` carries a closed
characteristic of period `π / |a|` contractible in every convex set `W` containing it. -/
theorem hasContractibleClosedCharacteristicOfPeriodLE_mul_norm_sq [Nontrivial V]
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hW : Convex ℝ W) (ha : a ≠ 0) (hc : 0 < a * c)
    (hcW : {y | a * ‖y‖ ^ 2 = c} ⊆ W) :
    ω.constSmooth.HasContractibleClosedCharacteristicOfPeriodLE W (fun y ↦ a * ‖y‖ ^ 2) c
      (Real.pi / |a|) := by
  obtain ⟨x, hx⟩ : ({y | a * ‖y‖ ^ 2 = c} : Set V).Nonempty := by
    rw [setOf_mul_norm_sq_eq ha hc]
    exact NormedSpace.sphere_nonempty.2 (Real.sqrt_nonneg _)
  rw [mem_ofPred_eq] at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hx
    rw [← hx, mul_zero] at hc
    exact hc.false
  set γ : ℝ → V := fun t ↦ Real.cos (2 * a * t) • x - Real.sin (2 * a * t) • J x
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ := hasDerivAt_hamiltonianVectorField_mul_norm_sq hg a x
  have hlev (t : ℝ) : a * ‖γ t‖ ^ 2 = c := by rw [norm_cos_smul_sub_sin_smul hg, hx]
  have hT : 0 < Real.pi / |a| := div_pos Real.pi_pos (abs_pos.2 ha)
  have hper : Periodic γ (Real.pi / |a|) := by
    refine (periodic_iff_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq hg hγ _).2 (Or.inr ?_)
    rcases ha.lt_or_gt with h | h
    · exact ⟨-1, by rw [abs_of_neg h]; field_simp; push_cast; ring⟩
    · exact ⟨1, by rw [abs_of_pos h]; field_simp; push_cast; ring⟩
  have hcont : Continuous γ := by fun_prop
  -- The loop of `γ` in `W`, through `ℝ / (π / |a|) ℤ`.
  set δ : ℝ → W := fun t ↦ ⟨γ t, hcW (hlev t)⟩
  have hδ : Periodic δ (Real.pi / |a|) := fun t ↦ Subtype.ext (hper t)
  have := hW.contractibleSpace ⟨γ 0, hcW (hlev 0)⟩
  set g : C(AddCircle (Real.pi / |a|), W) :=
    ⟨hδ.lift, continuous_coinduced_dom.2 (hcont.subtype_mk _)⟩
  rw [SmoothTwoForm.hasContractibleClosedCharacteristicOfPeriodLE_iff]
  refine ⟨Real.pi / |a|, γ, hT, le_rfl, ?_, hper, ⟨Real.pi / (2 * a), ?_⟩, hlev,
    g, by simpa using (id_nullhomotopic W).comp_left g, fun t ↦ by simp [g, δ]⟩
  · rw [isMIntegralCurve_constSmooth_hamiltonianVectorField_mul_norm_sq_iff hg]
    intro t
    rw [hγ0]
  · -- Half a period later the rotation has reached `-x`.
    rw [hγ0]
    have h2 : 2 * a * (Real.pi / (2 * a)) = Real.pi := by field_simp
    simp only [γ, h2, Real.cos_pi, Real.sin_pi, neg_smul, one_smul, zero_smul, sub_zero]
    intro h
    exact hx0 (by simpa [← two_smul ℝ, eq_neg_iff_add_eq_zero] using h.symm)

/-- **No closed characteristic of `a ‖y‖²` is shorter than `π / |a|`.** If the inner product of `V`
is the metric `ω(·, J ·)`, every closed characteristic of a level of `y ↦ a ‖y‖²` has period at
least `π / |a|`, whatever set contractibility is tested in: it is a rotation along a complex line
which returns to its starting point only after the time `π / |a|`. -/
theorem pi_div_abs_le_of_hasContractibleClosedCharacteristicOfPeriodLE_mul_norm_sq
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (h : ω.constSmooth.HasContractibleClosedCharacteristicOfPeriodLE W (fun y ↦ a * ‖y‖ ^ 2) c τ) :
    Real.pi / |a| ≤ τ := by
  rw [SmoothTwoForm.hasContractibleClosedCharacteristicOfPeriodLE_iff] at h
  obtain ⟨T, γ, hT, hTτ, hγ, hper, ⟨t, ht⟩, -⟩ := h
  have hrot := (isMIntegralCurve_constSmooth_hamiltonianVectorField_mul_norm_sq_iff hg).1 hγ
  -- A nonconstant rotation needs `a ≠ 0` and a nonzero starting point.
  have ha : a ≠ 0 := by
    rintro rfl
    exact ht (by simpa using hrot t)
  rw [hamiltonianVectorField_constSmooth, isMIntegralCurve_iff_hasDerivAt] at hγ
  obtain h0 | ⟨k, hk⟩ := (periodic_iff_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq hg hγ T).1
    hper
  · exact absurd (by simpa [h0] using hrot t) ht
  -- The period satisfies `a T = k π` with `k ≠ 0`, so `|a| T = |k| π ≥ π`.
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, mul_eq_zero, ha, false_or] at hk
    exact hT.ne' hk
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk0
  have habs : |a| * T = |(k : ℝ)| * Real.pi := by
    rw [← abs_of_pos hT, ← abs_mul, hk, abs_mul, abs_of_pos Real.pi_pos]
  rw [div_le_iff₀ (abs_pos.2 ha)]
  nlinarith [mul_le_mul_of_nonneg_right hTτ (abs_nonneg a),
    mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le]

/-- **The least period of the closed characteristics of a sphere.** If the inner product of `V`
is the metric `ω(·, J ·)`, `a ≠ 0` and `a c > 0`, the sphere `a ‖y‖² = c` carries a closed
characteristic of period at most `τ`, contractible in a convex set `W` containing it, exactly when
`π / |a| ≤ τ`. -/
theorem hasContractibleClosedCharacteristicOfPeriodLE_mul_norm_sq_iff [Nontrivial V]
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hW : Convex ℝ W) (ha : a ≠ 0) (hc : 0 < a * c)
    (hcW : {y | a * ‖y‖ ^ 2 = c} ⊆ W) :
    ω.constSmooth.HasContractibleClosedCharacteristicOfPeriodLE W (fun y ↦ a * ‖y‖ ^ 2) c τ ↔
      Real.pi / |a| ≤ τ :=
  ⟨pi_div_abs_le_of_hasContractibleClosedCharacteristicOfPeriodLE_mul_norm_sq hg, fun hτ ↦
    (hasContractibleClosedCharacteristicOfPeriodLE_mul_norm_sq hg hW ha hc hcW).mono le_rfl hτ⟩

/-- **Almost existence on spheres.** If the inner product of `V` is the metric `ω(·, J ·)`, `a ≠ 0`
and `a c > 0`, the sphere `a ‖y‖² = c` has the contractible almost existence property in every
convex set `W` whose interior contains it: every level near `c` is a sphere inside `W`, and carries
a closed characteristic contractible in `W`. -/
theorem hasContractibleAlmostExistence_mul_norm_sq [Nontrivial V]
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hW : Convex ℝ W) (ha : a ≠ 0) (hc : 0 < a * c)
    (hcW : {y | a * ‖y‖ ^ 2 = c} ⊆ interior W) :
    ω.constSmooth.HasContractibleAlmostExistence W (fun y ↦ a * ‖y‖ ^ 2) c := by
  set S : Set V := {y | a * ‖y‖ ^ 2 = c}
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  -- By compactness of the sphere, its dilations by factors near `1` stay in the interior of `W`.
  have hS : IsCompact S := by
    rw [show S = _ from setOf_mul_norm_sq_eq ha hc]
    exact isCompact_sphere _ _
  have hdil : ∀ᶠ s : ℝ in 𝓝 1, ∀ y ∈ S, s • y ∈ interior W :=
    hS.eventually_forall_of_forall_eventually fun y hy ↦
      (continuous_smul.tendsto ((1 : ℝ), y)).eventually
        (isOpen_interior.mem_nhds (by simpa using hcW hy))
  -- The level `c'` is the dilation of the level `c` by `√(c' / c)`.
  have hscale : Tendsto (fun c' ↦ √(c' / c)) (𝓝 c) (𝓝 1) := by
    simpa [div_self hc0] using ((continuous_id.div_const c).sqrt).tendsto c
  have hP : ∀ᶠ c' in 𝓝 c,
      ω.constSmooth.HasContractibleClosedCharacteristic W (fun y ↦ a * ‖y‖ ^ 2) c' := by
    have hpos : ∀ᶠ c' in 𝓝 c, 0 < a * c' :=
      ((continuous_const.mul continuous_id).tendsto c).eventually (lt_mem_nhds hc)
    filter_upwards [hscale.eventually hdil, hpos] with c' hc'S hc'
    have hcc' : 0 < c' / c := by
      rw [show c' / c = (a * c') / (a * c) by field_simp]
      exact div_pos hc' hc
    have hc'0 : c' ≠ 0 := by
      rintro rfl
      simp at hc'
    set s := √(c' / c)
    have hs : 0 < s := Real.sqrt_pos.2 hcc'
    refine (hasContractibleClosedCharacteristicOfPeriodLE_mul_norm_sq hg hW ha hc' fun y hy ↦
      interior_subset ?_).hasContractibleClosedCharacteristic
    rw [mem_ofPred_eq] at hy
    have hmem : s⁻¹ • y ∈ S := by
      rw [mem_ofPred_eq, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_pow,
        Real.sq_sqrt hcc'.le, ← mul_assoc, mul_comm a, mul_assoc, hy]
      field_simp
    simpa [smul_smul, hs.ne'] using hc'S _ hmem
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hP
  refine (SmoothTwoForm.hasContractibleAlmostExistence_iff).2
    ⟨ε, hε, Filter.Eventually.of_forall fun c' hc' _ ↦ hεP ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hc'.1, hc'.2]

/-! ### The Hopf circles -/

section Hopf

/- The real inner product `Re ⟪·, ·⟫_ℂ` of a complex inner product space is not a global instance
in Mathlib; it is used here to compare the complex structure with the real metric. -/
attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- **The characteristic foliation of the spheres of `ℂⁿ` is by Hopf circles.** For the symplectic
form `Im ⟪·, ·⟫_ℂ` of a complex inner product space, the integral curves of the Hamiltonian vector
field of `z ↦ ‖z‖² / 2` are exactly the Hopf circles `t ↦ e^{-it} z`, of period `2π`. -/
theorem isMIntegralCurve_imInnerSymplecticForm_norm_sq_div_two_iff {γ : ℝ → G} :
    IsMIntegralCurve γ
        ((imInnerSymplecticForm G).constSmooth.hamiltonianVectorField fun z ↦ ‖z‖ ^ 2 / 2) ↔
      ∀ t, γ t = Circle.exp (-t) • γ 0 := by
  have hH : (fun z : G ↦ ‖z‖ ^ 2 / 2) = fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    funext z
    ring
  rw [hH, isMIntegralCurve_constSmooth_hamiltonianVectorField_mul_norm_sq_iff
    imInnerSymplecticForm_apply_ofComplexModule_eq_inner]
  refine forall_congr' fun t ↦ ?_
  have hexp : (Circle.exp (-t) : ℂ) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I]
    push_cast
    simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg]
  have hrot : Circle.exp (-t) • γ 0 =
      Real.cos (2 * (1 / 2) * t) • γ 0 -
        Real.sin (2 * (1 / 2) * t) • AlmostComplexStructure.ofComplexModule G (γ 0) := by
    rw [Circle.smul_def, hexp, sub_smul, mul_smul, Complex.coe_smul, Complex.coe_smul,
      AlmostComplexStructure.ofComplexModule_apply, show (2 : ℝ) * (1 / 2) * t = t by ring]
  rw [hrot]

end Hopf

end TauCeti.SymplecticForm
