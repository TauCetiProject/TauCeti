/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.Topology.Algebra.Projectivization
import TauCeti.Topology.Compactification.OnePoint.Nhds
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# Holomorphic maps from the Riemann sphere to projective space are polynomial

Every holomorphic map `u : ℂℙ¹ → ℂℙⁿ` is given by polynomials: there are polynomials
`P₀, …, Pₙ` of degree at most `d`, without common zero in `ℂ` and with coefficient vector of `X^d`
nonzero, such that `u z = [P₀(z) : ⋯ : Pₙ(z)]` at every finite point `z` of the Riemann sphere
`OnePoint ℂ`, and `u ∞` is the point `[c₀ : ⋯ : cₙ]` of the coefficients of `X^d`
(`TauCeti.RiemannSurface.exists_polynomial_eq_mk`). Equivalently, `u` is the map
`[x₀ : x₁] ↦ [F₀(x₀, x₁) : ⋯ : Fₙ(x₀, x₁)]` of the homogeneous polynomials
`Fⱼ = x₁^d Pⱼ(x₀ / x₁)` of degree `d`, which have no common zero on `ℂ² ∖ 0`. This is the
classical description of the rational curves of projective space by their parametrizations, the
first step in identifying the holomorphic spheres of `ℂℙⁿ` of low degree; for instance a map of
degree `d = 1` is the line `[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺¹`.

The proof goes through the field of meromorphic functions on the sphere.

* **Ratios are meromorphic.** For a map `u : X → ℂℙⁿ` from any Riemann surface, the ratio
  `x ↦ uⱼ(x) / uᵢ(x)` of two homogeneous coordinates is meromorphic at every point near which `u`
  is holomorphic (`TauCeti.RiemannSurface.meromorphicAt_rep_div_rep`): near such a point `u` has
  holomorphic homogeneous coordinates `F` (`Projectivization.exists_contMDiffAt_eventually_eq_mk`),
  and the ratio is `Fⱼ / Fᵢ`, a quotient of holomorphic functions.
* **The identity theorem.** On a connected `X`, if the coordinate `uᵢ` is nonzero at one point,
  it is nonzero on a punctured neighbourhood of every point
  (`TauCeti.RiemannSurface.eventually_rep_ne_zero`). The meromorphic function `m` of the ratio
  `uᵢ / uᵢ` is `1` near the point where `uᵢ` does not vanish, so `m ≠ 0`; its zeros are therefore
  isolated (`TauCeti.RiemannSurface.MeromorphicFunction.eventually_finitePart_ne_zero`), and `m`
  vanishes wherever `uᵢ` does.
* **Rationality.** On the Riemann sphere every meromorphic function is rational
  (`TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv`), so the ratios `uⱼ / uᵢ` are
  rational functions `rⱼ`. Clearing their denominators gives polynomials `Qⱼ` with
  `u z = [Q₀(z) : ⋯ : Qₙ(z)]` on a punctured neighbourhood of every finite point. Dividing by the
  greatest common divisor of the `Qⱼ` removes their common zeros, and continuity of `u` extends
  the formula to every finite point. At `∞` the formula becomes `u (1 / w) = [R(w)]` for the
  reflected polynomials `Rⱼ(w) = w^d Pⱼ(1 / w)`, whose value at `w = 0` is the coefficient vector
  of `X^d`.

Conversely, polynomials `P₀, …, Pₙ` without common zero in `ℂ` whose coefficient vector of `X^d`
is nonzero define the map `z ↦ [P₀(z) : ⋯ : Pₙ(z)]`, `∞ ↦ [P₀.coeff d : ⋯ : Pₙ.coeff d]`
(`TauCeti.RiemannSurface.polynomialSphere`), and when the `Pⱼ` have degree at most `d` it is
holomorphic (`TauCeti.RiemannSurface.contMDiff_polynomialSphere`): read through
`OnePoint.equivProjectivization`, it is the map `[x₀ : x₁] ↦ [F₀(x₀, x₁) : ⋯ : Fₙ(x₀, x₁)]` of
the homogenizations `Fⱼ = x₁^d Pⱼ(x₀ / x₁)`, which are polynomial in `(x₀, x₁)`, homogeneous of
degree `d` and without common zero on `ℂ² ∖ 0`. This produces the explicit holomorphic spheres
of projective space, such as a parametrized nodal cubic.

## Main results

* `TauCeti.RiemannSurface.meromorphicAt_rep_div_rep`: the ratios of the homogeneous coordinates
  of a holomorphic map to projective space are meromorphic.
* `TauCeti.RiemannSurface.eventually_rep_ne_zero`: a homogeneous coordinate of a holomorphic map
  on a connected Riemann surface that is nonzero somewhere has isolated zeros.
* `TauCeti.RiemannSurface.apply_infty_eq_mk_coeff`: a map from the Riemann sphere to projective
  space that is continuous at `∞` and given at the finite points by polynomials of degree at most
  `d` takes at `∞` the value of their coefficient vector of `X^d`.
* `TauCeti.RiemannSurface.exists_polynomial_eq_mk`: a holomorphic map from the Riemann sphere to
  projective space is given by polynomials.
* `TauCeti.RiemannSurface.exists_injective_eq_map_of_natDegree_le_one`: when these polynomials
  have degree at most one, the map is a line `[x] ↦ [A x]`.
* `TauCeti.RiemannSurface.polynomialSphere`, `TauCeti.RiemannSurface.contMDiff_polynomialSphere`:
  conversely, polynomials without common zero and of degree at most `d`, with nonzero coefficient
  vector of `X^d`, define a holomorphic map from the Riemann sphere to projective space.

## References

* Rick Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter V (holomorphic maps of a Riemann surface to
  projective space are given by meromorphic functions).
* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §2, Theorem 2.9 (the meromorphic functions on the Riemann sphere are the rational functions).
-/

public section

open Filter Function OnePoint Polynomial Projectivization Set Topology
open scoped LinearAlgebra.Projectivization Manifold

namespace TauCeti.RiemannSurface

variable {n : ℕ}

section RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {u : X → ℙ ℂ (Fin (n + 1) → ℂ)}

/-- **The ratios of homogeneous coordinates are meromorphic.** For a map `u` from a Riemann surface
to projective space that is holomorphic near a point `x` (of class `C¹` at `x`), the ratio
`y ↦ uⱼ(y) / uᵢ(y)` of two homogeneous coordinates of `u y` is meromorphic at `x`; it does not
depend on the representatives chosen, and is `0` where `uᵢ` vanishes. -/
theorem meromorphicAt_rep_div_rep {x : X} (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) 1 u x)
    (i j : Fin (n + 1)) :
    MeromorphicAt (fun y ↦ (u y).rep j / (u y).rep i) x := by
  obtain ⟨F, hF, hFu⟩ := exists_contMDiffAt_eventually_eq_mk hu
  have hd := (contMDiffAt_iff_eventually_mdifferentiableAt one_ne_zero).1 hF
  have hcoord (k : Fin (n + 1)) : MeromorphicAt (fun y ↦ F y k) x :=
    meromorphicAt_of_eventually_mdifferentiableAt <| hd.mono fun y hy ↦
      ((differentiable_apply k).differentiableAt).comp_mdifferentiableAt hy
  refine ((hcoord j).mul (hcoord i).inv).congr ?_
  filter_upwards [nhdsWithin_le_nhds hFu] with y ⟨hy, hyu⟩
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [hyu, rep_div_rep_mk, div_eq_mul_inv]

/-- **Isolated zeros of a homogeneous coordinate.** If the `i`-th homogeneous coordinate of a
holomorphic map `u` from a connected Riemann surface to projective space is nonzero at one point,
then it is nonzero on a punctured neighbourhood of every point: `u` meets the hyperplane `xᵢ = 0`
in a discrete set. -/
theorem eventually_rep_ne_zero [ConnectedSpace X] (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) u)
    {i : Fin (n + 1)} {x₀ : X} (hx₀ : (u x₀).rep i ≠ 0) (x : X) :
    ∀ᶠ y in 𝓝[≠] x, (u y).rep i ≠ 0 := by
  have hk (y : X) := meromorphicAt_rep_div_rep (hu.contMDiff (n := 1) y) i i
  set m := MeromorphicFunction.ofMeromorphic hk
  have hev (x : X) :
      m.finitePart =ᶠ[𝓝[≠] x] fun y ↦ (u y).rep i / (u y).rep i :=
    MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq hk x
  -- `m ≠ 0`, since the ratio `uᵢ / uᵢ` is `1` near `x₀`.
  have hm0 : m ≠ 0 := by
    intro h0
    have hk₀ : ∀ᶠ y in 𝓝 x₀, (u y).rep i / (u y).rep i = 1 := by
      filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_affineOpen (K := ℂ) i).mem_nhds ((mem_affineOpen_iff i _).2 hx₀))] with y hy
      exact div_self ((mem_affineOpen_iff i _).1 hy)
    have : (𝓝[≠] x₀).NeBot := (chartAt ℂ x₀).nhdsNE_neBot (mem_chart_source ℂ x₀)
    obtain ⟨y, hy, hy₁⟩ := ((hev x₀).and (nhdsWithin_le_nhds hk₀)).exists
    beta_reduce at hy
    rw [h0, MeromorphicFunction.finitePart_zero, Pi.zero_apply, hy₁] at hy
    exact zero_ne_one hy
  -- The nonzero meromorphic function `m` has isolated zeros, and it vanishes wherever `uᵢ` does.
  filter_upwards [hev x, MeromorphicFunction.eventually_finitePart_ne_zero hm0 x] with y hy hne h
  rw [hy, h, div_zero] at hne
  exact hne rfl

end RiemannSurface

section Sphere

variable {u : OnePoint ℂ → ℙ ℂ (Fin (n + 1) → ℂ)}

/-- A holomorphic map from the Riemann sphere to projective space is given near every finite
point, off that point, by the values of polynomials. -/
private theorem exists_polynomial_eventually_eq_mk
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) u) :
    ∃ Q : Fin (n + 1) → ℂ[X], ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z,
      ∃ hw : (fun j ↦ (Q j).eval w) ≠ 0, u w = mk ℂ _ hw := by
  obtain ⟨i, hi⟩ : ∃ i, (u ∞).rep i ≠ 0 := Function.ne_iff.1 (u ∞).rep_ne_zero
  -- The ratios `uⱼ / uᵢ` are rational functions `r j`; clear their denominators.
  set g : Fin (n + 1) → MeromorphicFunction (OnePoint ℂ) :=
    fun j ↦ MeromorphicFunction.ofMeromorphic fun x ↦
      meromorphicAt_rep_div_rep (hu.contMDiff (n := 1) x) i j
  set r : Fin (n + 1) → RatFunc ℂ := fun j ↦ MeromorphicFunction.ratFuncEquiv.symm (g j)
  set D : ℂ[X] := ∏ j, (r j).denom
  have hdvd (j : Fin (n + 1)) : (r j).denom ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose c hc using hdvd
  refine ⟨fun j ↦ (r j).num * c j, fun z ↦ ?_⟩
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ (r j).denom_ne_zero
  have hDz : ∀ᶠ w in 𝓝[≠] z, D.eval w ≠ 0 :=
    eventually_codiscrete_iff_forall_eventually_nhdsNE.1 (eventually_eval_ne_zero_codiscrete hD) z
  have hrep : ∀ᶠ w : ℂ in 𝓝[≠] z, (u w).rep i ≠ 0 :=
    (OnePoint.tendsto_coe_nhdsNE z).eventually (eventually_rep_ne_zero hu hi _)
  have hval (j : Fin (n + 1)) :
      ∀ᶠ w : ℂ in 𝓝[≠] z, (g j).finitePart w = (u w).rep j / (u w).rep i :=
    (OnePoint.tendsto_coe_nhdsNE z).eventually
      (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq _ _)
  filter_upwards [hDz, hrep, eventually_all.2 hval] with w hDw hiw hjw
  have key (j : Fin (n + 1)) :
      ((r j).num * c j).eval w = D.eval w * ((u w).rep j / (u w).rep i) := by
    have hdw : (r j).denom.eval w ≠ 0 := fun h ↦ hDw (by rw [hc j, eval_mul, h, zero_mul])
    have hcw : (c j).eval w ≠ 0 := fun h ↦ hDw (by rw [hc j, eval_mul, h, mul_zero])
    have hgj : g j w = ↑((r j).eval (RingHom.id ℂ) w) := by
      rw [← MeromorphicFunction.ratFuncEquiv_apply_coe (r j) hdw]
      simp [r]
    rw [← hjw j, MeromorphicFunction.finitePart_of_eq_coe hgj, hc j]
    simp [RatFunc.eval]
    field_simp
  have hQ : (fun j ↦ ((r j).num * c j).eval w) ≠ 0 := fun h ↦ by
    have := congr_fun h i
    rw [key, div_self hiw, mul_one] at this
    exact hDw this
  refine ⟨hQ, ?_⟩
  conv_lhs => rw [← (u w).mk_rep]
  rw [mk_eq_mk_iff']
  refine ⟨(u w).rep i / D.eval w, funext fun j ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, key]
  field_simp

/-- A map from the Riemann sphere to projective space that is continuous at `∞` and given at every
finite point by polynomials of degree at most `d` takes at `∞` the value of their coefficient
vector of `X^d`, when it is nonzero: near `∞`, in the coordinate `w = 1 / z`, the map is given by
the reflected polynomials `w ^ d Pⱼ(1 / w)`, whose value at `w = 0` is that coefficient vector. -/
theorem apply_infty_eq_mk_coeff (hu : ContinuousAt u ∞) {P : Fin (n + 1) → ℂ[X]} {d : ℕ}
    (hdeg : ∀ j, (P j).natDegree ≤ d) (hc : (fun j ↦ (P j).coeff d) ≠ 0)
    (hPz : ∀ z : ℂ, (fun j ↦ (P j).eval z) ≠ 0) (hfin : ∀ z : ℂ, u z = mk ℂ _ (hPz z)) :
    u ∞ = mk ℂ _ hc := by
  set R : ℂ → Fin (n + 1) → ℂ := fun w j ↦ (reflect d (P j)).eval w
  have hRinv (w : ℂ) (hw : w ≠ 0) : (fun j ↦ (P j).eval w⁻¹) = (w⁻¹) ^ d • R w := by
    have : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
    funext j
    -- Reflecting `Pⱼ` in degree `d` gives `Pⱼ(1 / w) = w⁻¹ ^ d Rⱼ(w)`.
    have := eval₂_reflect_mul_pow (RingHom.id ℂ) w⁻¹ d (P j) (hdeg j)
    simpa [R, eval₂_id, mul_comm] using this.symm
  have hR0 : R 0 = fun j ↦ (P j).coeff d := by
    funext j
    simp [R, ← coeff_zero_eq_eval_zero, coeff_reflect]
  have hR (w : ℂ) : R w ≠ 0 := by
    rcases eq_or_ne w 0 with rfl | hw
    · rwa [hR0]
    · intro h
      exact hPz w⁻¹ (by rw [hRinv w hw, h, smul_zero])
  have hRcont : Continuous fun w ↦ mk ℂ (R w) (hR w) :=
    continuous_mk (continuous_pi fun j ↦ (reflect d (P j)).continuous) hR
  have hinf : Tendsto (fun w : ℂ ↦ ((w⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 ∞) :=
    tendsto_coe_infty_of_tendsto_cobounded tendsto_inv₀_nhdsNE_zero
  simp_rw [← hR0]
  refine tendsto_nhds_unique (hu.tendsto.comp hinf)
    ((hRcont.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
  rw [comp_apply, hfin, eq_comm, mk_eq_mk_iff']
  exact ⟨(w⁻¹) ^ d, (hRinv w hw).symm⟩

/-- **Holomorphic maps from the Riemann sphere to projective space are polynomial.** A
holomorphic map `u : ℂℙ¹ → ℂℙⁿ`, with `ℂℙ¹` the Riemann sphere `OnePoint ℂ`, is given by
polynomials `P₀, …, Pₙ` of degree at most `d` whose coefficient vector of `X^d` is nonzero and
which have no common zero in `ℂ`: `u z = [P₀(z) : ⋯ : Pₙ(z)]` at every finite point `z`, and
`u ∞ = [P₀.coeff d : ⋯ : Pₙ.coeff d]`. In homogeneous coordinates, `u` is the map of the
homogeneous polynomials `x₁^d Pⱼ(x₀ / x₁)` of degree `d`, which have no common zero on
`ℂ² ∖ 0`. -/
theorem exists_polynomial_eq_mk (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) u) :
    ∃ (d : ℕ) (P : Fin (n + 1) → ℂ[X]), (∀ j, (P j).natDegree ≤ d) ∧
      (∃ h : (fun j ↦ (P j).coeff d) ≠ 0, u ∞ = mk ℂ _ h) ∧
      ∀ z : ℂ, ∃ h : (fun j ↦ (P j).eval z) ≠ 0, u z = mk ℂ _ h := by
  obtain ⟨Q, hQ⟩ := exists_polynomial_eventually_eq_mk hu
  -- Divide by the greatest common divisor to remove the common zeros.
  obtain ⟨P, hQP, hP⟩ := Finset.extract_gcd Q Finset.univ_nonempty
  have hPz (z : ℂ) : (fun j ↦ (P j).eval z) ≠ 0 := fun h ↦ by
    have hdvd : X - C z ∣ Finset.univ.gcd P :=
      Finset.dvd_gcd fun j _ ↦ dvd_iff_isRoot.2 (congr_fun h j)
    rw [hP] at hdvd
    exact not_isUnit_X_sub_C z (isUnit_of_dvd_one hdvd)
  have hcont : Continuous fun w : ℂ ↦ mk ℂ (fun j ↦ (P j).eval w) (hPz w) :=
    continuous_mk (continuous_pi fun j ↦ (P j).continuous) hPz
  have hfin (z : ℂ) : u z = mk ℂ (fun j ↦ (P j).eval z) (hPz z) := by
    refine tendsto_nhds_unique (l := 𝓝[≠] z) ((hu.continuous.tendsto _).comp
      ((OnePoint.continuous_coe.tendsto z).mono_left nhdsWithin_le_nhds))
      ((hcont.tendsto z).mono_left nhdsWithin_le_nhds |>.congr' ?_)
    filter_upwards [hQ z] with w ⟨hw, huw⟩
    rw [comp_apply, huw, eq_comm, mk_eq_mk_iff']
    exact ⟨(Finset.univ.gcd Q).eval w, funext fun j ↦ by simp [hQP j (Finset.mem_univ j)]⟩
  set d := Finset.univ.sup fun j ↦ (P j).natDegree
  have hdeg (j : Fin (n + 1)) : (P j).natDegree ≤ d :=
    Finset.le_sup (f := fun j ↦ (P j).natDegree) (Finset.mem_univ j)
  -- Some polynomial has degree exactly `d`, so the coefficient vector of `X^d` is nonzero.
  have hcoeff : (fun j ↦ (P j).coeff d) ≠ 0 := by
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun j ↦ (P j).natDegree
    replace hj₀ : d = (P j₀).natDegree := hj₀
    rcases eq_or_ne d 0 with h | h
    · simpa [h, coeff_zero_eq_eval_zero] using hPz 0
    · intro hc
      have hj₀' : P j₀ ≠ 0 := fun h' ↦ h (by rw [hj₀, h', natDegree_zero])
      apply leadingCoeff_ne_zero.2 hj₀'
      rw [leadingCoeff, ← hj₀]
      exact congr_fun hc j₀
  exact ⟨d, P, hdeg,
    ⟨hcoeff, apply_infty_eq_mk_coeff hu.continuous.continuousAt hdeg hcoeff hPz hfin⟩,
    fun z ↦ ⟨hPz z, hfin z⟩⟩

/-- **Maps of degree one are lines.** If a map `u` from the Riemann sphere to projective space is
given, as in `TauCeti.RiemannSurface.exists_polynomial_eq_mk`, by polynomials `P₀, …, Pₙ` of
degree at most `1` with nonzero coefficient vector of `X`, then it is the line `[x] ↦ [A x]` of the
injective linear map `A : ℂ² → ℂⁿ⁺¹` sending `(x₀, x₁)` to `x₀ b + x₁ a`, where `a` and `b` are
the coefficient vectors of `1` and of `X`, read through the identification
`OnePoint.equivProjectivization` of the Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)`. -/
theorem exists_injective_eq_map_of_natDegree_le_one {P : Fin (n + 1) → ℂ[X]}
    (hdeg : ∀ j, (P j).natDegree ≤ 1) (hc : (fun j ↦ (P j).coeff 1) ≠ 0)
    (hinf : u ∞ = mk ℂ _ hc)
    (hz : ∀ z : ℂ, ∃ h : (fun j ↦ (P j).eval z) ≠ 0, u z = mk ℂ _ h) :
    ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ) (hA : Injective A),
      (∀ x, A x = fun j ↦ x 0 * (P j).coeff 1 + x 1 * (P j).coeff 0) ∧
      ∀ x, u x = Projectivization.map A hA (equivProjectivization ℂ x) := by
  obtain ⟨A, hA⟩ : ∃ A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ,
      ∀ x, A x = fun j ↦ x 0 * (P j).coeff 1 + x 1 * (P j).coeff 0 :=
    ⟨(LinearMap.proj 0).smulRight (fun j ↦ (P j).coeff 1) +
      (LinearMap.proj 1).smulRight (fun j ↦ (P j).coeff 0), fun x ↦ by ext j; simp⟩
  have heval (t : ℂ) : (fun j ↦ (P j).eval t) = A ![t, 1] := by
    ext j
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (hdeg j)]
    simp only [hA, eval_add, eval_mul, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hinj : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun x hx ↦ ?_
    rcases eq_or_ne (x 1) 0 with h1 | h1
    · -- The second coordinate vanishes, so `x 0 • b = 0` with `b ≠ 0`.
      have h0 : x 0 = 0 := by
        by_contra h0
        refine hc (_root_.funext fun j ↦ ?_)
        have := congr_fun hx j
        simp only [hA, h1, zero_mul, add_zero, Pi.zero_apply] at this
        exact (mul_eq_zero.1 this).resolve_left h0
      ext k
      fin_cases k <;> simp [h0, h1]
    · -- Otherwise `A x` is a nonzero multiple of the values `P (x 0 / x 1)`, which do not vanish.
      obtain ⟨hne, -⟩ := hz (x 0 / x 1)
      refine absurd (_root_.funext fun j ↦ ?_) hne
      have := congr_fun hx j
      simp only [hA, Pi.zero_apply] at this
      rw [show (P j).eval (x 0 / x 1) = A ![x 0 / x 1, 1] j from congr_fun (heval _) j, hA]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
      field_simp
      linear_combination this
  refine ⟨A, hinj, hA, fun x ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [hinf, equivProjectivization_apply_infinity, map_mk]
    congr 1
    ext j
    simp [hA]
  | coe t =>
    obtain ⟨hne, hut⟩ := hz t
    rw [hut, equivProjectivization_apply_coe, map_mk]
    congr 1
    exact heval t

end Sphere

/-! ### Polynomial spheres -/

section Polynomial

open scoped ContDiff

/-- The **polynomial sphere** of polynomials `P₀, …, Pₙ` without common zero in `ℂ` and with
nonzero coefficient vector of `X^d`: the map from the Riemann sphere to projective space sending a
finite point `z` to `[P₀(z) : ⋯ : Pₙ(z)]` and `∞` to `[P₀.coeff d : ⋯ : Pₙ.coeff d]`. When the
`Pⱼ` have degree at most `d` it is holomorphic
(`TauCeti.RiemannSurface.contMDiff_polynomialSphere`), and every holomorphic map is of this form
(`TauCeti.RiemannSurface.exists_polynomial_eq_mk`). -/
noncomputable def polynomialSphere (P : Fin (n + 1) → ℂ[X]) (d : ℕ)
    (hc : (fun j ↦ (P j).coeff d) ≠ 0) (hP : ∀ z : ℂ, (fun j ↦ (P j).eval z) ≠ 0) :
    OnePoint ℂ → ℙ ℂ (Fin (n + 1) → ℂ) :=
  fun x ↦ x.elim (mk ℂ _ hc) fun z ↦ mk ℂ _ (hP z)

variable {P : Fin (n + 1) → ℂ[X]} {d : ℕ} {hc : (fun j ↦ (P j).coeff d) ≠ 0}
  {hP : ∀ z : ℂ, (fun j ↦ (P j).eval z) ≠ 0}

@[simp]
theorem polynomialSphere_infty : polynomialSphere P d hc hP ∞ = mk ℂ _ hc :=
  (rfl)

@[simp]
theorem polynomialSphere_coe (z : ℂ) : polynomialSphere P d hc hP z = mk ℂ _ (hP z) :=
  (rfl)

/-- The homogenizations `x₁^d Pⱼ(x₀ / x₁) = ∑_{k ≤ d} (Pⱼ.coeff k) x₀^k x₁^(d - k)` of the
polynomials, as a map `ℂ² → ℂⁿ⁺¹`. -/
private noncomputable def homogenize (P : Fin (n + 1) → ℂ[X]) (d : ℕ) (v : Fin 2 → ℂ) :
    Fin (n + 1) → ℂ :=
  fun j ↦ ∑ k ∈ Finset.range (d + 1), (P j).coeff k * v 0 ^ k * v 1 ^ (d - k)

private theorem contDiff_homogenize : ContDiff ℂ ω (homogenize P d) := by
  have h0 : ContDiff ℂ ω fun v : Fin 2 → ℂ ↦ v 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).contDiff
  have h1 : ContDiff ℂ ω fun v : Fin 2 → ℂ ↦ v 1 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).contDiff
  exact contDiff_pi.2 fun _ ↦ ContDiff.sum fun _ _ ↦
    (contDiff_const.mul (h0.pow _)).mul (h1.pow _)

private theorem homogenize_smul (a : ℂ) (v : Fin 2 → ℂ) :
    homogenize P d (a • v) = a ^ d • homogenize P d v := by
  funext j
  simp only [homogenize, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [mul_pow, mul_pow, show a ^ d = a ^ k * a ^ (d - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
  ring

private theorem homogenize_coe (hdeg : ∀ j, (P j).natDegree ≤ d) (t : ℂ) :
    homogenize P d ![t, 1] = fun j ↦ (P j).eval t := by
  funext j
  simp only [homogenize, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg j))]

private theorem homogenize_infty : homogenize P d ![1, 0] = fun j ↦ (P j).coeff d := by
  funext j
  simp only [homogenize, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  rw [Finset.sum_eq_single d]
  · simp
  · intro k hk hkd
    have : 0 < d - k := by
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      omega
    simp [zero_pow this.ne']
  · simp

/-- A nonzero vector is a multiple of `(1, 0)` or of `(t, 1)`, where the homogenizations are the
coefficient vector of `X^d` and the values `Pⱼ(t)`; so they have no common zero on `ℂ² ∖ 0`. -/
private theorem homogenize_ne_zero (hdeg : ∀ j, (P j).natDegree ≤ d)
    (hc : (fun j ↦ (P j).coeff d) ≠ 0) (hP : ∀ z : ℂ, (fun j ↦ (P j).eval z) ≠ 0)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) : homogenize P d v ≠ 0 := by
  rcases eq_or_ne (v 1) 0 with h1 | h1
  · have h0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    have hv' : v = v 0 • ![1, 0] := funext fun i ↦ by fin_cases i <;> simp [h1]
    rw [hv', homogenize_smul, homogenize_infty]
    exact smul_ne_zero (pow_ne_zero _ h0) hc
  · have hv' : v = v 1 • ![(v 1)⁻¹ * v 0, 1] :=
      funext fun i ↦ by fin_cases i <;> simp [mul_inv_cancel_left₀ h1]
    rw [hv', homogenize_smul, homogenize_coe hdeg]
    exact smul_ne_zero (pow_ne_zero _ h1) (hP _)

/-- **Polynomial spheres are holomorphic.** If the polynomials `P₀, …, Pₙ` have degree at most
`d`, no common zero in `ℂ` and nonzero coefficient vector of `X^d`, then the map
`z ↦ [P₀(z) : ⋯ : Pₙ(z)]`, `∞ ↦ [P₀.coeff d : ⋯ : Pₙ.coeff d]` from the Riemann sphere to
projective space is analytic, that is holomorphic. -/
theorem contMDiff_polynomialSphere (hdeg : ∀ j, (P j).natDegree ≤ d) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) ω (polynomialSphere P d hc hP) := by
  -- Read through `OnePoint.equivProjectivization`, the sphere is the map of the homogenizations.
  have hf : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (polynomialSphere P d hc hP ∘ (equivProjectivization ℂ).symm) := by
    refine Projectivization.contMDiff_of_contDiffOn (F := homogenize P d)
      contDiff_homogenize.contDiffOn (fun v hv ↦ homogenize_ne_zero hdeg hc hP hv) fun v hv ↦ ?_
    rw [comp_apply, equivProjectivization_symm_apply_mk]
    split_ifs with h1
    · have h0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      have hFv : homogenize P d v = v 0 ^ d • fun j ↦ (P j).coeff d := by
        conv_lhs => rw [show v = v 0 • ![1, 0] from funext fun i ↦ by fin_cases i <;> simp [h1]]
        rw [homogenize_smul, homogenize_infty]
      rw [polynomialSphere_infty, mk_eq_mk_iff']
      exact ⟨(v 0 ^ d)⁻¹, by rw [hFv, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h0), one_smul]⟩
    · have hFv : homogenize P d v = v 1 ^ d • fun j ↦ (P j).eval ((v 1)⁻¹ * v 0) := by
        conv_lhs => rw [show v = v 1 • ![(v 1)⁻¹ * v 0, 1] from
          funext fun i ↦ by fin_cases i <;> simp [mul_inv_cancel_left₀ h1]]
        rw [homogenize_smul, homogenize_coe hdeg]
      rw [polynomialSphere_coe, mk_eq_mk_iff']
      exact ⟨(v 1 ^ d)⁻¹, by rw [hFv, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h1), one_smul]⟩
  have h := hf.comp contMDiff_equivProjectivization
  simpa [Function.comp_def] using h

end Polynomial

end TauCeti.RiemannSurface
