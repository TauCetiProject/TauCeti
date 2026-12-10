/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.IsotropicOscillator
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Kepler.Action

/-!
# Examples: a bound Kepler orbit and the isotropic oscillator of unit frequency

This file evaluates the general theory of the planar Kepler problem and of the isotropic
oscillator on one orbit each, and checks that its separate computations agree.

**The Kepler problem.** Take mass `m = 1` and coupling `κ = 1`, so that the energy is
`H(q, p) = ‖p‖² / 2 - 1 / ‖q‖`, and the level `E = -1/2` with angular momentum `ℓ = 1/2`. Then:

* the turning radii are `r₋ = 1 - √3 / 2` and `r₊ = 1 + √3 / 2`
  (`keplerPeriapsisRadius_eq`, `keplerApoapsisRadius_eq`), so the semi-major axis is
  `a = (r₋ + r₊) / 2 = 1` (`keplerPeriapsisRadius_add_keplerApoapsisRadius_div_two`);
* the eccentricity is `e = √(1 + 2 E ℓ² / (m κ²)) = √(1 - 1/4) = √3 / 2`: every state of the
  level lies on the ellipse `‖q‖ = (1/4) / (1 + (√3 / 2) cos θ)`, where `θ` is the angle from the
  Runge–Lenz vector to the position (`norm_fst_eq_of_centralForceHamiltonian_eq`);
* the radial action is `I_r = κ √(m / (-2E)) - |ℓ| = 1 - 1/2 = 1/2`, both as the radial
  quadrature between the turning radii (`radialAction_eq`) and as the phase-space function
  `TauCeti.keplerRadialAction` (`keplerRadialAction_periapsisState`), and the energy in action
  variables `H = -m κ² / (2 (I_r + |I_θ|)²)` gives back `E = -1/2` at `(I_r, I_θ) = (1/2, 1/2)`
  (`keplerActionHamiltonian_eq`);
* the frequencies are `Ω_r = m κ² / (I_r + |I_θ|)³ = 1` and `Ω_θ = sign(I_θ) Ω_r = 1`
  (`deriv_keplerActionHamiltonian_fst_eq`, `deriv_keplerActionHamiltonian_snd_eq`), and the
  radial period quadrature is `2π √(m / κ) a^(3/2) = 2π` (`radialPeriod_eq`), so `2π / T_r = Ω_r`;
* the motion itself has period `2π`. In an inner product plane with orthonormal basis `(e₀, e₁)`,
  the state `x₀ = ((1 - √3 / 2) e₀, (2 + √3) e₁)` at the pericentre (`periapsisState`) has
  `H = -1/2` and `L = 1/2` (`centralForceHamiltonian_periapsisState`,
  `angularMomentum_periapsisState`). The motion through it is defined for all time, never collides
  with the centre and is `2π`-periodic (`exists_periodic_hasDerivAt_periapsisState`); indeed every
  noncolliding motion of energy `-1/2` is (`periodic_of_hasDerivAt_of_centralForceHamiltonian_eq`).

**The isotropic oscillator.** With `m = ν = 1` the energy is `H(q, p) = (‖p‖² + ‖q‖²) / 2`. Every
motion is `2π`-periodic (`periodic_of_hasDerivAt_isotropicOscillator`). A motion with nonzero
angular momentum avoids the centre, has bounded range, and returns to its initial state exactly at
the integer multiples of `2π` (`forall_ne_zero_and_isCompact_and_eq_iff_isotropicOscillator`).

All declarations are in the namespace `TauCeti.Examples.CentralForce`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 8 and 50.
* H. Goldstein, C. Poole, J. Safko, *Classical Mechanics*, 3rd ed., Addison-Wesley, 2002,
  Sections 3.7 and 10.8.
-/

public section

noncomputable section

open Real Set
open scoped InnerProductSpace

namespace TauCeti.Examples.CentralForce

/-! ### The radial computations -/

/-- `√4 = 2`, so that the eccentricity `√(3/4)` is `√3 / 2`. -/
private theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- `√3 < 2`, so that the pericentre radius `1 - √3 / 2` is positive. -/
private theorem sqrt_three_lt_two : √3 < 2 :=
  (sqrt_lt' (by norm_num)).2 (by norm_num)

/-- The pericentre radius of the orbit `E = -1/2`, `ℓ = 1/2` for `m = κ = 1` is `1 - √3 / 2`. -/
theorem keplerPeriapsisRadius_eq : keplerPeriapsisRadius 1 1 (1 / 2) (-1 / 2) = 1 - √3 / 2 := by
  norm_num [keplerPeriapsisRadius_def, sqrt_four]

/-- The apocentre radius of the orbit `E = -1/2`, `ℓ = 1/2` for `m = κ = 1` is `1 + √3 / 2`. -/
theorem keplerApoapsisRadius_eq : keplerApoapsisRadius 1 1 (1 / 2) (-1 / 2) = 1 + √3 / 2 := by
  norm_num [keplerApoapsisRadius_def, sqrt_four]

/-- **The semi-major axis is `1`**: the turning radii add up to `2 = -κ / E`. -/
theorem keplerPeriapsisRadius_add_keplerApoapsisRadius_div_two :
    (keplerPeriapsisRadius 1 1 (1 / 2) (-1 / 2) + keplerApoapsisRadius 1 1 (1 / 2) (-1 / 2)) / 2 =
      1 := by
  rw [keplerPeriapsisRadius_eq, keplerApoapsisRadius_eq]
  ring

/-- The energy `-1/2` lies in the bound range `[-m κ² / (2 ℓ²), 0)` for `ℓ = 1/2`: it is above
the circular energy `-2`. -/
private theorem circular_lt : -(1 * 1 ^ 2) / (2 * (1 / 2) ^ 2) < (-1 / 2 : ℝ) := by
  norm_num

/-- Both turning radii solve the radial turning-point equation `2 m (E + κ / r) = ℓ² / r²`. -/
private theorem turningPoint_eq {r : ℝ}
    (hr : r = keplerPeriapsisRadius 1 1 (1 / 2) (-1 / 2) ∨
      r = keplerApoapsisRadius 1 1 (1 / 2) (-1 / 2)) :
    2 * 1 * (-1 / 2 + 1 / r) = (1 / 2) ^ 2 / r ^ 2 := by
  have hr₀ : 0 < r := by
    rcases hr with rfl | rfl
    · rw [keplerPeriapsisRadius_eq]
      linarith [sqrt_three_lt_two]
    · rw [keplerApoapsisRadius_eq]
      positivity
  have h := (effectivePotential_kepler_eq_iff one_pos one_pos (by norm_num) circular_lt.le
    (by norm_num) hr₀).2 hr
  rw [effectivePotential_apply] at h
  field_simp at h ⊢
  linarith

/-- **The radial action is `1/2`**: the quadrature `(1/π) ∫ |p_r| dr` between the turning radii
equals `κ √(m / (-2E)) - |ℓ| = 1 - 1/2`. -/
theorem radialAction_eq :
    radialAction 1 (fun r ↦ -1 / r) (1 / 2) (-1 / 2) (keplerPeriapsisRadius 1 1 (1 / 2) (-1 / 2))
      (keplerApoapsisRadius 1 1 (1 / 2) (-1 / 2)) = 1 / 2 := by
  rw [kepler_radialAction_turningRadii one_pos one_pos (by norm_num) circular_lt.le (by norm_num)]
  norm_num

/-- **The radial period is `2π`**: the quadrature `2 ∫ m dr / |p_r|` between the turning radii is
`2π √(m / κ) a^(3/2)` with semi-major axis `a = 1`. -/
theorem radialPeriod_eq :
    radialPeriod 1 (fun r ↦ -1 / r) (1 / 2) (-1 / 2) (keplerPeriapsisRadius 1 1 (1 / 2) (-1 / 2))
      (keplerApoapsisRadius 1 1 (1 / 2) (-1 / 2)) = 2 * π := by
  have hpos := (kepler_turningRadii_pos_le one_pos one_pos (by norm_num) circular_lt.le
    (by norm_num)).1
  rw [kepler_radialPeriod one_pos hpos (kepler_periapsisRadius_lt_apoapsisRadius one_pos
      circular_lt (by norm_num) (by norm_num)) (turningPoint_eq (Or.inl rfl))
      (turningPoint_eq (Or.inr rfl)), keplerPeriapsisRadius_add_keplerApoapsisRadius_div_two]
  simp

/-- **The energy in action variables.** At `(I_r, I_θ) = (1/2, 1/2)` the Kepler energy
`-m κ² / (2 (I_r + |I_θ|)²)` is `-1/2`. -/
theorem keplerActionHamiltonian_eq : keplerActionHamiltonian 1 1 (1 / 2, 1 / 2) = -1 / 2 := by
  rw [keplerActionHamiltonian_def]
  norm_num

/-- **The radial frequency is `1`**: `Ω_r = m κ² / (I_r + |I_θ|)³ = 1 = 2π / T_r`. -/
theorem deriv_keplerActionHamiltonian_fst_eq :
    deriv (fun r ↦ keplerActionHamiltonian 1 1 (r, 1 / 2)) (1 / 2) = 1 := by
  rw [(hasDerivAt_keplerActionHamiltonian_fst 1 1 (1 / 2) (by norm_num)).deriv]
  norm_num

/-- **The angular frequency is `1`**: `Ω_θ = sign(I_θ) Ω_r = Ω_r`, the resonance `1 : 1` of a
positively oriented Kepler orbit. -/
theorem deriv_keplerActionHamiltonian_snd_eq :
    deriv (fun l ↦ keplerActionHamiltonian 1 1 (1 / 2, l)) (1 / 2) = 1 := by
  rw [deriv_keplerActionHamiltonian_snd_eq_sign_mul 1 1 (1 / 2) (by norm_num) (by norm_num),
    deriv_keplerActionHamiltonian_fst_eq, sign_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-! ### The motion -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The orbit is an ellipse of eccentricity `√3 / 2`.** Every state of the Kepler problem with
`m = κ = 1`, energy `-1/2` and squared angular momentum `1/4` satisfies
`‖q‖ = (1/4) / (1 + (√3 / 2) cos θ)`, where `θ` is the angle from the Runge–Lenz vector to `q`. -/
theorem norm_fst_eq_of_centralForceHamiltonian_eq {x : V × V}
    (hℓ : ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2 = 1 / 4)
    (hE : centralForceHamiltonian 1 (fun r ↦ -1 / r) x = -1 / 2) :
    ‖x.1‖ = 1 / 4 / (1 + √3 / 2 * cos (InnerProductGeometry.angle (rungeLenz 1 1 x) x.1)) := by
  have h := norm_fst_eq_div_one_add_sqrt_mul_cos_angle (m := 1) (κ := 1) one_pos one_pos
    (x := x) (by rw [hℓ]; norm_num)
  refine h.trans ?_
  rw [hℓ, hE]
  norm_num [sqrt_four]

/-- **Kepler's third law for the orbit.** Every motion of the Kepler problem with `m = κ = 1` and
energy `-1/2` which is defined for all time and never collides with the centre is periodic with
period `2π`. -/
theorem periodic_of_hasDerivAt_of_centralForceHamiltonian_eq [FiniteDimensional ℝ V]
    {γ : ℝ → V × V}
    (hγ : ∀ t, HasDerivAt γ ((stdSymplecticForm (V := V)).hamiltonianVectorField
      (centralForceHamiltonian 1 fun r ↦ -1 / r) (γ t)) t)
    (hq : ∀ t, (γ t).1 ≠ 0) (hE : centralForceHamiltonian 1 (fun r ↦ -1 / r) (γ 0) = -1 / 2) :
    Function.Periodic γ (2 * π) := by
  have h := periodic_of_forall_hasDerivAt_kepler (a := 1) one_pos one_pos one_pos hγ hq
    (by rw [hE]; norm_num)
  simpa using h

variable (b : OrthonormalBasis (Fin 2) ℝ V)

/-- The state at the pericentre of the orbit: position `(1 - √3 / 2) e₀` at the pericentre radius,
and momentum `(2 + √3) e₁`, orthogonal to it, of length `ℓ / r₋`. -/
def periapsisState : V × V :=
  ((1 - √3 / 2) • b 0, (2 + √3) • b 1)

/-- The position of the pericentre state is `(1 - √3 / 2) e₀`. -/
@[simp]
theorem periapsisState_fst : (periapsisState b).1 = (1 - √3 / 2) • b 0 :=
  (rfl)

/-- The momentum of the pericentre state is `(2 + √3) e₁`. -/
@[simp]
theorem periapsisState_snd : (periapsisState b).2 = (2 + √3) • b 1 :=
  (rfl)

/-- The pericentre state has energy `-1/2`. -/
theorem centralForceHamiltonian_periapsisState :
    centralForceHamiltonian 1 (fun r ↦ -1 / r) (periapsisState b) = -1 / 2 := by
  have h₀ : 0 < 1 - √3 / 2 := by linarith [sqrt_three_lt_two]
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  -- The potential energy at the pericentre radius `1 - √3 / 2` is `-(4 + 2√3)`.
  have hinv : 1 / (1 - √3 / 2) = 4 + 2 * √3 := by
    rw [div_eq_iff h₀.ne']
    nlinarith [h3]
  rw [← Prod.mk.eta (p := periapsisState b)]
  simp only [centralForceHamiltonian_apply, periapsisState_fst, periapsisState_snd, norm_smul,
    b.orthonormal.1, Real.norm_of_nonneg h₀.le,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 + √3), mul_one, neg_div, hinv]
  linear_combination h3 / 2

/-- The pericentre state has angular momentum `1/2`. -/
theorem angularMomentum_periapsisState :
    angularMomentum (b 0) (b 1) (periapsisState b) = 1 / 2 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [← Prod.mk.eta (p := periapsisState b)]
  simp only [angularMomentum_apply, periapsisState_fst, periapsisState_snd, real_inner_smul_left,
    b.inner_eq_ite, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero]
  linear_combination -h3 / 2

/-- The squared angular momentum `‖q‖² ‖p‖² - ⟪q, p⟫²` of the pericentre state is `1/4`. -/
theorem sq_sub_inner_sq_periapsisState :
    ‖(periapsisState b).1‖ ^ 2 * ‖(periapsisState b).2‖ ^ 2 -
      ⟪(periapsisState b).1, (periapsisState b).2⟫_ℝ ^ 2 = 1 / 4 := by
  rw [← sq_angularMomentum b, angularMomentum_periapsisState]
  norm_num

/-- **The radial action of the pericentre state is `1/2`**, the value of the quadrature
`radialAction_eq`. -/
theorem keplerRadialAction_periapsisState :
    keplerRadialAction b 1 1 (periapsisState b) = 1 / 2 := by
  rw [keplerRadialAction_apply, centralForceHamiltonian_periapsisState,
    angularMomentum_periapsisState]
  norm_num

/-- **The motion through the pericentre state.** There is a motion of the Kepler problem with
`m = κ = 1` through `periapsisState b`, defined for all time; it never collides with the centre and
is periodic with period `2π`. -/
theorem exists_periodic_hasDerivAt_periapsisState [FiniteDimensional ℝ V] :
    ∃ γ : ℝ → V × V, γ 0 = periapsisState b ∧
      (∀ t, HasDerivAt γ ((stdSymplecticForm (V := V)).hamiltonianVectorField
        (centralForceHamiltonian 1 fun r ↦ -1 / r) (γ t)) t) ∧
      (∀ t, (γ t).1 ≠ 0) ∧ Function.Periodic γ (2 * π) := by
  obtain ⟨γ, h0, hγ, hq⟩ := exists_hasDerivAt_kepler_of_sq_sub_inner_sq_ne_zero (m := 1) (κ := 1)
    one_pos one_pos (x := periapsisState b) (by rw [sq_sub_inner_sq_periapsisState]; norm_num)
  exact ⟨γ, h0, hγ, hq, periodic_of_hasDerivAt_of_centralForceHamiltonian_eq hγ hq
    (by rw [h0, centralForceHamiltonian_periapsisState])⟩

/-! ### The isotropic oscillator of unit frequency -/

omit b

/-- The isotropic oscillator potential `m ν² r² / 2` at `m = ν = 1`. -/
private theorem isotropicOscillator_potential_one :
    (fun r : ℝ ↦ 1 * 1 ^ 2 * r ^ 2 / 2) = fun r ↦ r ^ 2 / 2 := by
  simp

/-- **Every motion of the unit isotropic oscillator is `2π`-periodic.** For `m = ν = 1`, so that
`H(q, p) = (‖p‖² + ‖q‖²) / 2`, every motion defined for all time is periodic with period `2π`. -/
theorem periodic_of_hasDerivAt_isotropicOscillator [FiniteDimensional ℝ V] {γ : ℝ → V × V}
    (hγ : ∀ t, HasDerivAt γ ((stdSymplecticForm (V := V)).hamiltonianVectorField
      (centralForceHamiltonian 1 fun r ↦ r ^ 2 / 2) (γ t)) t) :
    Function.Periodic γ (2 * π) := by
  rw [← isotropicOscillator_potential_one] at hγ
  have hγ' := eq_isotropicOscillatorEvolution_of_hasDerivAt one_ne_zero one_ne_zero hγ 0
  intro t
  rw [hγ' (t + 2 * π), hγ' t, sub_zero, sub_zero]
  simpa using periodic_isotropicOscillatorEvolution (m := 1) one_ne_zero (γ 0) t

/-- **The orbits of the unit isotropic oscillator with nonzero angular momentum** avoid the centre,
are bounded, and return to their initial state exactly at the integer multiples of `2π`. -/
theorem forall_ne_zero_and_isCompact_and_eq_iff_isotropicOscillator {x : V × V}
    (hℓ : ‖x.1‖ ^ 2 * ‖x.2‖ ^ 2 - ⟪x.1, x.2⟫_ℝ ^ 2 ≠ 0) :
    (∀ t, (isotropicOscillatorEvolution 1 1 t x).1 ≠ 0) ∧
      IsCompact (range fun t ↦ isotropicOscillatorEvolution 1 1 t x) ∧
      ∀ t, isotropicOscillatorEvolution 1 1 t x = x ↔
        t ∈ AddSubgroup.zmultiples (2 * π) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hℓ
  refine ⟨(forall_fst_isotropicOscillatorEvolution_ne_zero_iff one_ne_zero one_ne_zero x).2 hℓ,
    isCompact_range_isotropicOscillatorEvolution one_ne_zero x, fun t ↦ ?_⟩
  simpa using isotropicOscillatorEvolution_eq_self_iff one_ne_zero one_ne_zero hx t

end TauCeti.Examples.CentralForce
