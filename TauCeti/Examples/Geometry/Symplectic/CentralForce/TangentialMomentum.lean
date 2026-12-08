/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Polar

/-!
# Examples: the tangential momentum is not conjugate to the polar angle

Let `u, w` be an orthonormal pair in a real inner product space `V`, with polar unit vectors
`e_r = cos θ u + sin θ w` and `e_θ = -sin θ u + cos θ w`. The cotangent lift of polar coordinates
`TauCeti.polarCanonical` writes a momentum as `p = p_r e_r + (L / r) e_θ` and pairs the angle `θ`
with the angular momentum `L`: the coordinates `(r, θ, p_r, L)` are canonical
(`TauCeti.stdSymplecticForm_fderiv_polarCanonical`). This file checks that the tangential
component `p_θ = L / r` of the momentum, the other natural candidate, is *not* the momentum
conjugate to `θ`.

The parametrization `(r, p_r, θ, p_θ) ↦ (r e_r, p_r e_r + p_θ e_θ)`
(`TauCeti.Examples.CentralForce.polarTangential`) agrees with the polar canonical parametrization
at `L = r p_θ` (`TauCeti.Examples.CentralForce.polarTangential_eq_polarCanonical`), so the angular
momentum of its point is `r p_θ` (`TauCeti.Examples.CentralForce.angularMomentum_polarTangential`).
At every point, including `r = 0`, where it is still smooth:

* it pulls the Liouville form `⟪p, dq⟫` back to `p_r dr + r p_θ dθ`
  (`TauCeti.Examples.CentralForce.inner_snd_polarTangential_fderiv_fst`), not to
  `p_r dr + p_θ dθ`;
* it pulls the standard form `ω₀ = Σ dqᵢ ∧ dpᵢ` back to `dr ∧ dp_r + dθ ∧ d(r p_θ)`
  (`TauCeti.Examples.CentralForce.stdSymplecticForm_fderiv_polarTangential`);
* so this pullback is the standard form `dr ∧ dp_r + dθ ∧ dp_θ` of the two coordinate planes
  exactly at the points with `r = 1` and `p_θ = 0`
  (`TauCeti.Examples.CentralForce.stdSymplecticForm_fderiv_polarTangential_eq_iff`).

Whatever the vectors `u` and `w`, the pullback is the standard form at the points of no nonempty
open set (`TauCeti.Examples.CentralForce.not_forall_stdSymplecticForm_fderiv_polarTangential_eq`):
pairing the directions of `θ` and `p_θ` gives `r ‖e_θ‖² = 1`, which fails at one of two points
differing only in `r`. So `(r, θ, p_r, p_θ)` is a canonical chart on no open set.

All declarations are in the namespace `TauCeti.Examples.CentralForce`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 8 (motion in a central field, in polar coordinates).
* H. Goldstein, C. Poole, J. Safko, *Classical Mechanics*, 3rd ed., Addison-Wesley, 2002,
  Chapter 8 (Hamilton's equations; there `p_θ` denotes the momentum conjugate to the angle, the
  angular momentum `L`, not the tangential component used here).
-/

public section

open scoped InnerProductSpace

namespace TauCeti.Examples.CentralForce

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The parametrization `(r, p_r, θ, p_θ) ↦ (r e_r, p_r e_r + p_θ e_θ)` of the phase space `V × V`
over the plane of `u` and `w`, whose angular coordinate `p_θ` is the tangential component of the
momentum. Its source is grouped as `((r, p_r), (θ, p_θ))`, like that of
`TauCeti.polarCanonical`. -/
noncomputable def polarTangential (u w : V) (x : (ℝ × ℝ) × (ℝ × ℝ)) : V × V :=
  (x.1.1 • polarRadialUnit u w x.2.1,
    x.1.2 • polarRadialUnit u w x.2.1 + x.2.2 • polarAngularUnit u w x.2.1)

@[simp]
theorem polarTangential_apply (u w : V) (r pᵣ θ pθ : ℝ) :
    polarTangential u w ((r, pᵣ), (θ, pθ)) =
      (r • polarRadialUnit u w θ, pᵣ • polarRadialUnit u w θ + pθ • polarAngularUnit u w θ) :=
  (rfl)

/-- Off the collision set `r = 0`, the point with tangential polar coordinates `(r, p_r, θ, p_θ)`
is the point with polar canonical coordinates `(r, p_r, θ, r p_θ)`. -/
theorem polarTangential_eq_polarCanonical (u w : V) {r : ℝ} (hr : r ≠ 0) (pᵣ θ pθ : ℝ) :
    polarTangential u w ((r, pᵣ), (θ, pθ)) = polarCanonical u w ((r, pᵣ), (θ, r * pθ)) := by
  rw [polarTangential_apply, polarCanonical_apply, mul_div_cancel_left₀ _ hr]

/-- The parametrization by the tangential momentum is smooth, also at `r = 0`. -/
theorem contDiff_polarTangential (u w : V) {n : WithTop ℕ∞} :
    ContDiff ℝ n (polarTangential u w) := by
  have hE := contDiff_polarRadialUnit u w (n := n)
  have hE' := contDiff_polarAngularUnit u w (n := n)
  unfold polarTangential
  fun_prop

/-- The derivative of the parametrization by the tangential momentum: it sends
`((δr, δp_r), (δθ, δp_θ))` to the pair
`(δr e_r + r δθ e_θ, (δp_r - p_θ δθ) e_r + (p_r δθ + δp_θ) e_θ)`. -/
theorem fderiv_polarTangential_apply (u w : V) (x δ : (ℝ × ℝ) × (ℝ × ℝ)) :
    fderiv ℝ (polarTangential u w) x δ =
      (δ.1.1 • polarRadialUnit u w x.2.1 + (x.1.1 * δ.2.1) • polarAngularUnit u w x.2.1,
        (δ.1.2 - x.2.2 * δ.2.1) • polarRadialUnit u w x.2.1 +
          (x.1.2 * δ.2.1 + δ.2.2) • polarAngularUnit u w x.2.1) := by
  -- Compare the derivative of the parametrization along the line `t ↦ x + t δ` with the
  -- derivative computed one coordinate at a time.
  have hdiff := (contDiff_polarTangential u w (n := 1)).differentiable one_ne_zero x
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add x
  have h₁ := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hcoord (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hθ₀ := hcoord x.2.1 δ.2.1
  have he := (hasDerivAt_polarRadialUnit u w x.2.1).scomp_of_eq (0 : ℝ) hθ₀ (by simp)
  have he' := (hasDerivAt_polarAngularUnit u w x.2.1).scomp_of_eq (0 : ℝ) hθ₀ (by simp)
  have h₂ := ((hcoord x.1.1 δ.1.1).smul he).prodMk (((hcoord x.1.2 δ.1.2).smul he).add
    ((hcoord x.2.2 δ.2.2).smul he'))
  rw [h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun t ↦ ?_))]
  · simp only [zero_mul, add_zero, Function.comp_apply]
    ext
    · simp only [smul_smul]
      module
    · simp only [smul_neg, smul_smul]
      module
  · simp [polarTangential]

/-- **The tangential coordinates form no canonical chart.** For any vectors `u` and `w`, on no
nonempty open set of coordinates `(r, p_r, θ, p_θ)` does the parametrization by the tangential
momentum pull the standard form `ω₀` of `V × V` back to the standard form
`dr ∧ dp_r + dθ ∧ dp_θ` of the coordinate planes. -/
theorem not_forall_stdSymplecticForm_fderiv_polarTangential_eq (u w : V)
    {U : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ ∀ x ∈ U, ∀ δ δ', stdSymplecticForm (fderiv ℝ (polarTangential u w) x δ)
        (fderiv ℝ (polarTangential u w) x δ') =
      ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))) δ δ' := by
  intro h
  -- Pairing the angle direction with the direction of `p_θ` gives `r ‖e_θ‖² = 1` on `U`, which
  -- fails at one of two points of `U` differing only in the radius.
  have key (x) (hx : x ∈ U) :
      x.1.1 * ⟪polarAngularUnit u w x.2.1, polarAngularUnit u w x.2.1⟫_ℝ = 1 := by
    simpa [fderiv_polarTangential_apply, real_inner_smul_left] using
      h x hx ((0, 0), (1, 0)) ((0, 0), (0, 1))
  obtain ⟨x, hx⟩ := hne
  have hline : ∀ᶠ t in nhds (0 : ℝ), x + t • ((1, 0), (0, 0)) ∈ U :=
    (Continuous.tendsto (by fun_prop) 0).eventually (by simpa using hU.mem_nhds hx)
  obtain ⟨t, ht, ht₀⟩ := (hline.filter_mono nhdsWithin_le_nhds |>.and
    self_mem_nhdsWithin : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, _ ∧ t ∈ ({0}ᶜ : Set ℝ)).exists
  have h₁ := key x hx
  have h₂ : (x.1.1 + t) * ⟪polarAngularUnit u w x.2.1, polarAngularUnit u w x.2.1⟫_ℝ = 1 := by
    simpa using key _ ht
  have h₃ : t * ⟪polarAngularUnit u w x.2.1, polarAngularUnit u w x.2.1⟫_ℝ = 0 := by
    linear_combination h₂ - h₁
  rcases mul_eq_zero.1 h₃ with ht | hc
  · exact ht₀ ht
  · rw [hc, mul_zero] at h₁
    exact zero_ne_one h₁

section Orthonormal

variable {u w : V} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0)
include hu hw huw

/-- The angular momentum `q₁ p₂ - q₂ p₁` in the frame `(u, w)` of the point with tangential polar
coordinates `(r, p_r, θ, p_θ)` is `r p_θ`: the tangential momentum is `L / r`. -/
@[simp]
theorem angularMomentum_polarTangential (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    angularMomentum u w (polarTangential u w x) = x.1.1 * x.2.2 := by
  obtain ⟨⟨r, pᵣ⟩, ⟨θ, pθ⟩⟩ := x
  rcases eq_or_ne r 0 with rfl | hr
  · simp [angularMomentum_apply]
  · rw [polarTangential_eq_polarCanonical u w hr, angularMomentum_polarCanonical hu hw huw hr]

/-- **The Liouville form in the tangential coordinates is `p_r dr + r p_θ dθ`.** At every point,
the Liouville form `⟪p, dq⟫` of `V × V` pulls back along the parametrization by the tangential
momentum to the one-form sending `((δr, δp_r), (δθ, δp_θ))` to `p_r δr + r p_θ δθ`, so the
momentum paired with `θ` is `r p_θ`, not `p_θ`. -/
theorem inner_snd_polarTangential_fderiv_fst (x δ : (ℝ × ℝ) × (ℝ × ℝ)) :
    ⟪(polarTangential u w x).2, (fderiv ℝ (polarTangential u w) x δ).1⟫_ℝ =
      x.1.2 * δ.1.1 + x.1.1 * x.2.2 * δ.2.1 := by
  rw [fderiv_polarTangential_apply, polarTangential,
    inner_smul_polarRadialUnit_add_smul_polarAngularUnit hu hw huw]
  ring

/-- **The standard form in the tangential coordinates is `dr ∧ dp_r + dθ ∧ d(r p_θ)`.** At every
point, the parametrization by the tangential momentum pulls the standard form `ω₀ = Σ dqᵢ ∧ dpᵢ`
of `V × V` back to the standard form of the canonical planes `(r, p_r)` and `(θ, L)`, evaluated on
the derivatives `((δr, δp_r), (δθ, p_θ δr + r δp_θ))` of `(r, p_r, θ, L = r p_θ)`. -/
theorem stdSymplecticForm_fderiv_polarTangential (x δ δ' : (ℝ × ℝ) × (ℝ × ℝ)) :
    stdSymplecticForm (fderiv ℝ (polarTangential u w) x δ)
        (fderiv ℝ (polarTangential u w) x δ') =
      ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ)))
        (δ.1, (δ.2.1, x.2.2 * δ.1.1 + x.1.1 * δ.2.2))
        (δ'.1, (δ'.2.1, x.2.2 * δ'.1.1 + x.1.1 * δ'.2.2)) := by
  rw [stdSymplecticForm_apply, fderiv_polarTangential_apply, fderiv_polarTangential_apply,
    inner_smul_polarRadialUnit_add_smul_polarAngularUnit hu hw huw,
    inner_smul_polarRadialUnit_add_smul_polarAngularUnit hu hw huw, SymplecticForm.prod_apply,
    stdSymplecticForm_real_apply, stdSymplecticForm_real_apply]
  ring

/-- **The tangential coordinates are canonical only on the circle `r = 1, p_θ = 0`.** The
parametrization by the tangential momentum pulls the standard form `ω₀` of `V × V` back to the
standard form `dr ∧ dp_r + dθ ∧ dp_θ` of the coordinate planes `(r, p_r)` and `(θ, p_θ)` at a point
exactly when `r = 1` and `p_θ = 0` there. -/
theorem stdSymplecticForm_fderiv_polarTangential_eq_iff (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    (∀ δ δ', stdSymplecticForm (fderiv ℝ (polarTangential u w) x δ)
        (fderiv ℝ (polarTangential u w) x δ') =
      ((stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))) δ δ') ↔
      x.1.1 = 1 ∧ x.2.2 = 0 := by
  simp only [stdSymplecticForm_fderiv_polarTangential hu hw huw, SymplecticForm.prod_apply,
    stdSymplecticForm_real_apply]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ δ δ' ↦ by rw [h₁, h₂]; ring⟩
  · -- Pair the angle direction with the direction of `p_θ`.
    simpa using h ((0, 0), (1, 0)) ((0, 0), (0, 1))
  · -- Pair the angle direction with the radial direction.
    simpa using h ((0, 0), (1, 0)) ((1, 0), (0, 0))

end Orthonormal

end TauCeti.Examples.CentralForce
