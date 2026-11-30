/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Linear
public import TauCeti.Geometry.Symplectic.AlmostComplex.Quotient
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Rescaling
public import TauCeti.Geometry.Symplectic.JHolomorphic.Varying
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Projecting pseudoholomorphic curves to the base of normal coordinates

Near an embedded pseudoholomorphic curve `C`, Taubes uses coordinates `(z, W) ∈ E × N` coming
from a foliation of a tube around `C` by pseudoholomorphic normal discs: the curve is the zero
section and every fibre `{z} × N` is a complex curve. In such coordinates each value `J(z, W)` of
the almost complex structure preserves the vertical subspace `{0} × N`, and so induces a complex
structure `J_E(z, W) v = (J(z, W) (v, 0)).1` on the base `E`
(`TauCeti.AlmostComplexStructure.descend`, `TauCeti.AlmostComplexStructure.descend_fst_apply`). The
projection `E × N → E` is complex linear from `J(z, W)` to `J_E(z, W)`. This file draws the
consequences for a pseudoholomorphic map `u` into `E × N` and its base component `f = u.1`.

* **Holomorphic projection.** `df` is complex linear into `J_E(u)`
  (`TauCeti.IsJHolomorphicAt.isComplexLinearMap_fderiv_fst`). The base structure depends on the
  whole point `u`, not only on its base point `f`, so `f` is holomorphic for a structure on the
  base that varies along the curve. In particular `u` projects positively: if `du(v)` is not
  vertical, every symplectic form taming `J_E(u)` is positive on `(df v, df (j v))`
  (`TauCeti.IsJHolomorphicAt.apply_fderiv_fst_pos`).
* **The Beltrami equation of the projection.** For a curve `u : ℂ → ℂ × N` this says that `f`
  solves the target Beltrami equation `\bar∂f = -μ conj (∂f)`, where `μ` is the coefficient of
  `J_E(u)`. Its modulus is `|b - i| / |b + i|` for `b = J_E(u) 1`, so
  `|\bar∂f| |b + i| = |b - i| |∂f|`
  (`TauCeti.norm_conjWirtingerDeriv_fst_mul_norm_add_I_eq`), and the projection satisfies the
  pointwise distortion bound `|\bar∂f| ≤ |b - i| |∂f|`
  (`TauCeti.norm_conjWirtingerDeriv_fst_le`). Its Jacobian `|∂f|² - |\bar∂f|²` is at least
  `(1 - |b - i|²) |∂f|²` (`TauCeti.mul_normSq_le_stdComplexSymplecticForm_fderiv_fst`).
* **Small distortion after normal dilation.** The base structure of the normal dilation
  `δ_a^* J` at `(z, W)` is that of `J` at `(z, a W)`
  (`TauCeti.fst_comp_normalDilation_comp_inl`, in
  `TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Rescaling`), so it converges to the structure
  `J_E(z, 0)` of the curve uniformly on compact sets as `a → 0`
  (`TauCeti.tendstoUniformlyOn_fst_comp_normalDilation_comp_inl`); continuity of `J` along the
  zero section suffices. When the base coordinate is holomorphic along the curve,
  `J_E(z, 0) 1 = i`, the projections of all `δ_a^* J`-holomorphic curves through a fixed compact set
  therefore have arbitrarily small distortion for `a` small
  (`TauCeti.eventually_norm_conjWirtingerDeriv_fst_le`).
* **The exact and the linearized projected equation.** With `β = b - i`, the projection solves
  `\bar∂f · conj (b + i) = β conj (∂f)` (`TauCeti.conjWirtingerDeriv_fst_mul_conj_add_I_eq`), so
  `\bar∂f = (i / 2) β conj (∂f)` up to an error at most `‖β‖² |∂f| / 2`
  (`TauCeti.norm_conjWirtingerDeriv_fst_sub_I_div_two_mul_le`).
* **Quantitative distortion in the normal distance.** Write `u x = (z, W)` and `ξ = a W` for the
  undilated normal coordinate. If `J` is `C¹` along the zero section over a compact set of base
  points where `J_E(z, 0) 1 = i`, the projections of `δ_a^* J`-holomorphic curves satisfy
  `|\bar∂f| ≤ C ‖ξ‖ |∂f|` for `‖ξ‖` small, uniformly in `a`
  (`IsCompact.exists_pos_forall_norm_conjWirtingerDeriv_fst_le`). If `J` is `C²` there, the
  first-order term in `ξ` is explicit:
  `\bar∂f = (i / 2) ∂_ξ J_E(z, 0)[ξ] 1 · conj (∂f) + O(‖ξ‖² |∂f|)`
  (`IsCompact.exists_pos_forall_norm_conjWirtingerDeriv_fst_sub_le`). In the dilated coordinates
  the coefficient of this first-normal term is `a` times the normal derivative of the base
  structure along the curve, applied to `W`.

The coordinate fields `J : E × N → (E × N →L[ℝ] E × N)` are those of
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Rescaling`. For curves from `ℂ` the
Cauchy–Riemann equation is written `du(i) = J(u) du(1)`, as in
`TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *GR = SW: counting curves and connections*,
  J. Differential Geom. 52 (1999), 453–609.
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace TauCeti

section General

variable {U E N : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **Pseudoholomorphic maps project holomorphically.** If `u` is `J`-holomorphic at `x` and
`J(u x)` preserves the vertical subspace `{0} × N`, the differential of the base component `u.1` is
complex linear into the structure induced by `J(u x)` on the base. -/
theorem IsJHolomorphicAt.isComplexLinearMap_fderiv_fst {j : U → AlmostComplexStructure U}
    {J : E × N → AlmostComplexStructure (E × N)} {u : U → E × N} {x : U}
    (hu : IsJHolomorphicAt j J u x) (hJ : ∀ v : E × N, v.1 = 0 → (J (u x) v).1 = 0) :
    IsComplexLinearMap (j x)
      ((J (u x)).descend (LinearMap.fst ℝ E N) LinearMap.fst_surjective hJ)
      (fderiv ℝ (fun y ↦ (u y).1) x).toLinearMap := by
  obtain ⟨f', hf', hlin⟩ := (isJHolomorphicAt_iff j J u x).1 hu
  rw [hf'.fst.fderiv, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.coe_fst]
  exact (AlmostComplexStructure.isComplexLinearMap_descend _ _ _ _).comp hlin

/-- **Nonvertical pseudoholomorphic directions project positively.** If `u` is `J`-holomorphic at
`x`, `J(u x)` preserves the vertical subspace, and `ω` tames the structure induced on the base,
then `ω (df v, df (j v)) > 0` for the base component `f = u.1` and every `v` whose image `du(v)` is
not vertical. -/
theorem IsJHolomorphicAt.apply_fderiv_fst_pos {j : U → AlmostComplexStructure U}
    {J : E × N → AlmostComplexStructure (E × N)} {u : U → E × N} {x : U}
    (hu : IsJHolomorphicAt j J u x) (hJ : ∀ v : E × N, v.1 = 0 → (J (u x) v).1 = 0)
    {ω : SymplecticForm E}
    (hω : ω.Tames ((J (u x)).descend (LinearMap.fst ℝ E N) LinearMap.fst_surjective hJ)) {v : U}
    (hv : (fderiv ℝ u x v).1 ≠ 0) :
    0 < ω (fderiv ℝ (fun y ↦ (u y).1) x v) (fderiv ℝ (fun y ↦ (u y).1) x (j x v)) := by
  have hf : fderiv ℝ (fun y ↦ (u y).1) x v = (fderiv ℝ u x v).1 := by
    simp [hu.differentiableAt.hasFDerivAt.fst.fderiv]
  have h := (isComplexLinearMap_iff_apply _ _ _).1 (hu.isComplexLinearMap_fderiv_fst hJ) v
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h]
  exact hω _ (hf ▸ hv)

end General

section Plane

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The complex structure induced on the base `ℂ` by a value `A` of a coordinate field which
squares to `-1` and preserves the vertical subspace, and the complex linearity of the projected
differential of a curve solving the Cauchy–Riemann equation for `A`. -/
private theorem exists_isComplexLinear_fderiv_fst {A : ℂ × N →L[ℝ] ℂ × N} {u : ℂ → ℂ × N}
    {x : ℂ} (hu : DifferentiableAt ℝ u x) (hCR : fderiv ℝ u x I = A (fderiv ℝ u x 1))
    (hsq : ∀ w, A (A w) = -w) (hV : ∀ n, (A (0, n)).1 = 0) :
    ∃ Jb : AlmostComplexStructure ℂ, Jb 1 = (A (1, 0)).1 ∧
      IsComplexLinear (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap Jb.toLinearMap
        (fderiv ℝ (fun y ↦ (u y).1) x).toLinearMap := by
  let JA : AlmostComplexStructure (ℂ × N) :=
    ⟨A.toLinearMap, LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hsq, LinearMap.neg_apply,
        LinearMap.id_apply]⟩
  -- By construction `JA` acts as `A`.
  have hJA (w : ℂ × N) : JA w = A w := rfl
  have hV' : ∀ v : ℂ × N, v.1 = 0 → (JA v).1 = 0 := by
    rintro ⟨v₁, v₂⟩ (rfl : v₁ = 0)
    rw [hJA]
    exact hV v₂
  -- The Cauchy–Riemann equation at `1` makes `du` complex linear, so `u` is pseudoholomorphic at
  -- `x` for the constant structures `i` and `JA`.
  have hhol : IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ) (fun _ ↦ JA) u
      x := isJHolomorphicAt_of_hasFDerivAt hu.hasFDerivAt <|
    (isComplexLinearMap_iff_apply _ _ _).2 fun w ↦ by
      simpa only [ContinuousLinearMap.coe_coe, AlmostComplexStructure.ofComplexModule_apply,
        smul_eq_mul, hJA, mul_comm I w] using
        (fderiv ℝ u x : ℂ →ₗ[ℝ] ℂ × N).apply_mul_I_eq_of_apply_I_eq (A := A.toLinearMap) hCR hsq w
  exact ⟨JA.descend (LinearMap.fst ℝ ℂ N) LinearMap.fst_surjective hV',
    (AlmostComplexStructure.descend_fst_apply JA hV' 1).trans (congrArg Prod.fst (hJA (1, 0))),
    (isComplexLinearMap_iff_isComplexLinear _ _ _).1 (hhol.isComplexLinearMap_fderiv_fst hV')⟩

variable {J : ℂ × N → ℂ × N →L[ℝ] ℂ × N} {u : ℂ → ℂ × N} {x : ℂ}

/-- **The distortion of the projection of a pseudoholomorphic curve.** Let `u : ℂ → ℂ × N` solve
the Cauchy–Riemann equation `du(i) = J(u) du(1)` at `x`, where `J(u x)` squares to `-1`,
preserves the vertical subspace, and induces on the base a structure with `b = J_E(u x) 1` in the
upper half plane. Then the base component `f = u.1` satisfies `|\bar∂f| |b + i| = |b - i| |∂f|`
at `x`. -/
theorem norm_conjWirtingerDeriv_fst_mul_norm_add_I_eq (hu : DifferentiableAt ℝ u x)
    (hCR : fderiv ℝ u x I = J (u x) (fderiv ℝ u x 1)) (hsq : ∀ w, J (u x) (J (u x) w) = -w)
    (hV : ∀ n, (J (u x) (0, n)).1 = 0) (him : 0 < (J (u x) (1, 0)).1.im) :
    ‖conjWirtingerDeriv (fun y ↦ (u y).1) x 1‖ * ‖(J (u x) (1, 0)).1 + I‖ =
      ‖(J (u x) (1, 0)).1 - I‖ * ‖wirtingerDeriv (fun y ↦ (u y).1) x 1‖ := by
  obtain ⟨Jb, hb, hlin⟩ := exists_isComplexLinear_fderiv_fst hu hCR hsq hV
  exact hb ▸ Beltrami.norm_conjWirtingerDeriv_mul_norm_apply_one_add_I_eq_of_isComplexLinear Jb
    ((stdComplexSymplecticForm_tames_iff_im_pos Jb).2 (hb ▸ him)) hlin

/-- **Pointwise distortion bound for the projection of a pseudoholomorphic curve.** Under the
hypotheses of `TauCeti.norm_conjWirtingerDeriv_fst_mul_norm_add_I_eq`, the base component
`f = u.1` satisfies `|\bar∂f| ≤ |b - i| |∂f|` at `x`, where `b = J_E(u x) 1`. -/
theorem norm_conjWirtingerDeriv_fst_le (hu : DifferentiableAt ℝ u x)
    (hCR : fderiv ℝ u x I = J (u x) (fderiv ℝ u x 1)) (hsq : ∀ w, J (u x) (J (u x) w) = -w)
    (hV : ∀ n, (J (u x) (0, n)).1 = 0) (him : 0 < (J (u x) (1, 0)).1.im) :
    ‖conjWirtingerDeriv (fun y ↦ (u y).1) x 1‖ ≤
      ‖(J (u x) (1, 0)).1 - I‖ * ‖wirtingerDeriv (fun y ↦ (u y).1) x 1‖ := by
  obtain ⟨Jb, hb, hlin⟩ := exists_isComplexLinear_fderiv_fst hu hCR hsq hV
  exact hb ▸ Beltrami.norm_conjWirtingerDeriv_le_of_isComplexLinear Jb
    ((stdComplexSymplecticForm_tames_iff_im_pos Jb).2 (hb ▸ him)) hlin

/-- **Lower bound for the Jacobian of the projection of a pseudoholomorphic curve.** Under the
hypotheses of `TauCeti.norm_conjWirtingerDeriv_fst_mul_norm_add_I_eq`, the standard area form
pulls back under the base component `f = u.1` to at least `(1 - |b - i|²) |∂f|²` on the coordinate
frame, where `b = J_E(u x) 1`. -/
theorem mul_normSq_le_stdComplexSymplecticForm_fderiv_fst (hu : DifferentiableAt ℝ u x)
    (hCR : fderiv ℝ u x I = J (u x) (fderiv ℝ u x 1)) (hsq : ∀ w, J (u x) (J (u x) w) = -w)
    (hV : ∀ n, (J (u x) (0, n)).1 = 0) (him : 0 < (J (u x) (1, 0)).1.im) :
    (1 - ‖(J (u x) (1, 0)).1 - I‖ ^ 2) *
        Complex.normSq (wirtingerDeriv (fun y ↦ (u y).1) x 1) ≤
      stdComplexSymplecticForm (fderiv ℝ (fun y ↦ (u y).1) x 1)
        (fderiv ℝ (fun y ↦ (u y).1) x I) := by
  obtain ⟨Jb, hb, hlin⟩ := exists_isComplexLinear_fderiv_fst hu hCR hsq hV
  exact hb ▸ Beltrami.mul_normSq_le_stdComplexSymplecticForm_fderiv_of_isComplexLinear Jb
    ((stdComplexSymplecticForm_tames_iff_im_pos Jb).2 (hb ▸ him)) hlin

/-- **Small distortion of the projections after normal dilation.** Let `J` be continuous along the
zero section over a compact set `K`, with base structure `i` there: `J_E(z, 0) 1 = i`, the
coordinate `z` being holomorphic along the curve. Then for every `ε > 0` and all sufficiently small
`a`, every curve `u : ℂ → ℂ × N` through `K` solving the Cauchy–Riemann equation for the normal
dilation `δ_a^* J` at `x`, where `δ_a^* J` squares to `-1` and preserves the vertical subspace,
projects to a map with `|\bar∂f| ≤ ε |∂f|` at `x`. -/
theorem eventually_norm_conjWirtingerDeriv_fst_le {K : Set (ℂ × N)} (hK : IsCompact K)
    (hJ : ∀ p ∈ K, ContinuousAt J (p.1, 0)) (hJ₀ : ∀ p ∈ K, (J (p.1, 0) (1, 0)).1 = I) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ (u : ℂ → ℂ × N) (x : ℂ), u x ∈ K → DifferentiableAt ℝ u x →
      fderiv ℝ u x I = normalDilation J a (u x) (fderiv ℝ u x 1) →
      (∀ w, normalDilation J a (u x) (normalDilation J a (u x) w) = -w) →
      (∀ n, (normalDilation J a (u x) (0, n)).1 = 0) →
      ‖conjWirtingerDeriv (fun y ↦ (u y).1) x 1‖ ≤
        ε * ‖wirtingerDeriv (fun y ↦ (u y).1) x 1‖ := by
  have hconv := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_fst_comp_normalDilation_comp_inl hK hJ) (min ε 1) (lt_min hε one_pos)
  filter_upwards [hconv] with a ha u x hxK hu hCR hsq hV
  -- The base value `b = J_E(u x) 1` of the dilated structure lies within `min ε 1` of `i`.
  have hb : ‖(normalDilation J a (u x) (1, 0)).1 - I‖ < min ε 1 := by
    set D := ContinuousLinearMap.fst ℝ ℂ N ∘L normalDilation J a (u x) ∘L
      ContinuousLinearMap.inl ℝ ℂ N -
        ContinuousLinearMap.fst ℝ ℂ N ∘L J ((u x).1, 0) ∘L ContinuousLinearMap.inl ℝ ℂ N with hD
    have h1 := D.le_opNorm (1 : ℂ)
    rw [hD, sub_apply] at h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.coe_fst', hJ₀ _ hxK, norm_one, mul_one] at h1
    have h2 := ha (u x) hxK
    rw [dist_eq_norm'] at h2
    exact h1.trans_lt h2
  have him : 0 < (normalDilation J a (u x) (1, 0)).1.im := by
    have h := (Complex.abs_im_le_norm ((normalDilation J a (u x) (1, 0)).1 - I)).trans_lt
      (hb.trans_le (min_le_right _ _))
    rw [Complex.sub_im, Complex.I_im] at h
    linarith [neg_abs_le ((normalDilation J a (u x) (1, 0)).1.im - 1)]
  exact (norm_conjWirtingerDeriv_fst_le hu hCR hsq hV him).trans
    (mul_le_mul_of_nonneg_right (hb.le.trans (min_le_left _ _)) (norm_nonneg _))

/-- **The exact Beltrami equation of the projection of a pseudoholomorphic curve.** Under the
hypotheses of `TauCeti.norm_conjWirtingerDeriv_fst_mul_norm_add_I_eq`, the base component
`f = u.1` satisfies `\bar∂f · conj (b + i) = (b - i) · conj (∂f)` at `x`, where `b = J_E(u x) 1`. -/
theorem conjWirtingerDeriv_fst_mul_conj_add_I_eq (hu : DifferentiableAt ℝ u x)
    (hCR : fderiv ℝ u x I = J (u x) (fderiv ℝ u x 1)) (hsq : ∀ w, J (u x) (J (u x) w) = -w)
    (hV : ∀ n, (J (u x) (0, n)).1 = 0) (him : 0 < (J (u x) (1, 0)).1.im) :
    conjWirtingerDeriv (fun y ↦ (u y).1) x 1 * conj ((J (u x) (1, 0)).1 + I) =
      ((J (u x) (1, 0)).1 - I) * conj (wirtingerDeriv (fun y ↦ (u y).1) x 1) := by
  obtain ⟨Jb, hb, hlin⟩ := exists_isComplexLinear_fderiv_fst hu hCR hsq hV
  have hJb := (stdComplexSymplecticForm_tames_iff_im_pos Jb).2 (hb ▸ him)
  -- The projection solves `\bar∂f = -μ conj (∂f)` for the coefficient `μ` of the base structure,
  -- and `μ (conj b - i) = i - b`.
  have hf := (Beltrami.isComplexLinear_ofComplexModule_iff_conjWirtingerDeriv_eq Jb hJb _ x).1 hlin
  have hμ := Beltrami.coefficientEquiv_mul_conj_sub_I Jb hJb
  rw [← hb, hf, map_add, Complex.conj_I]
  linear_combination -conj (wirtingerDeriv (fun y ↦ (u y).1) x 1) * hμ

/-- **The projection solves the linearized Beltrami equation up to a quadratic error.** Under the
hypotheses of `TauCeti.norm_conjWirtingerDeriv_fst_mul_norm_add_I_eq`, write `b = J_E(u x) 1` for
the base structure and `β = b - i` for its deviation from the standard one. Then the base component
`f = u.1` satisfies `\bar∂f = (i / 2) β conj (∂f)` up to an error of second order in `β`:
`‖\bar∂f - (i / 2) β conj (∂f)‖ ≤ ‖β‖² ‖∂f‖ / 2` at `x`. -/
theorem norm_conjWirtingerDeriv_fst_sub_I_div_two_mul_le (hu : DifferentiableAt ℝ u x)
    (hCR : fderiv ℝ u x I = J (u x) (fderiv ℝ u x 1)) (hsq : ∀ w, J (u x) (J (u x) w) = -w)
    (hV : ∀ n, (J (u x) (0, n)).1 = 0) (him : 0 < (J (u x) (1, 0)).1.im) :
    ‖conjWirtingerDeriv (fun y ↦ (u y).1) x 1 -
        I / 2 * ((J (u x) (1, 0)).1 - I) * conj (wirtingerDeriv (fun y ↦ (u y).1) x 1)‖ ≤
      ‖(J (u x) (1, 0)).1 - I‖ ^ 2 / 2 * ‖wirtingerDeriv (fun y ↦ (u y).1) x 1‖ := by
  set b := (J (u x) (1, 0)).1
  set d := conjWirtingerDeriv (fun y ↦ (u y).1) x 1
  have hexact := conjWirtingerDeriv_fst_mul_conj_add_I_eq hu hCR hsq hV him
  rw [map_add, Complex.conj_I] at hexact
  -- Solving the exact equation for `\bar∂f`, the difference is `-(i / 2) conj β \bar∂f`.
  have hdiff : d - I / 2 * (b - I) * conj (wirtingerDeriv (fun y ↦ (u y).1) x 1) =
      -(I / 2) * conj (b - I) * d := by
    rw [map_sub, Complex.conj_I]
    linear_combination (I / 2) * hexact + d * Complex.I_sq
  have hI : ‖-(I / 2)‖ = 1 / 2 := by simp
  rw [hdiff, norm_mul, norm_mul, hI, Complex.norm_conj]
  have hd := norm_conjWirtingerDeriv_fst_le hu hCR hsq hV him
  set c := wirtingerDeriv (fun y ↦ (u y).1) x 1
  calc 1 / 2 * ‖b - I‖ * ‖d‖ ≤ 1 / 2 * ‖b - I‖ * (‖b - I‖ * ‖c‖) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = ‖b - I‖ ^ 2 / 2 * ‖c‖ := by ring

/-- A value within distance `L r` of `i`, with `r ≤ 1 / (2 (|L| + 1))`, lies in the upper half
plane. -/
private theorem im_pos_of_norm_sub_I_le_mul {b : ℂ} {L r : ℝ} (hb : ‖b - I‖ ≤ L * r) (hr : 0 ≤ r)
    (hrL : r ≤ 1 / (2 * (|L| + 1))) : 0 < b.im := by
  have hLr : L * r < 1 := by
    have h1 : L * r ≤ |L| * (1 / (2 * (|L| + 1))) :=
      mul_le_mul (le_abs_self L) hrL hr (abs_nonneg L)
    have h2 : |L| * (1 / (2 * (|L| + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith [abs_nonneg L]
    exact h1.trans_lt h2
  have h := (Complex.abs_im_le_norm (b - I)).trans_lt (hb.trans_lt hLr)
  rw [Complex.sub_im, Complex.I_im] at h
  linarith [neg_abs_le (b.im - 1)]

/-- **The base structure is Lipschitz in the normal variable.** If `J` is `C¹` along the zero
section over a compact set `K` of base points, with base structure `i` there, then `J_E(z, ξ) 1` is
within `L ‖ξ‖` of `i` for all `z ∈ K` and all small `ξ`. -/
private theorem exists_pos_forall_norm_fst_apply_sub_I_le {K : Set ℂ} (hK : IsCompact K)
    (hJ : ∀ z ∈ K, ContDiffAt ℝ 1 J (z, 0)) (hJ₀ : ∀ z ∈ K, (J (z, 0) (1, 0)).1 = I) :
    ∃ δ > 0, ∃ L, ∀ z ∈ K, ∀ ξ : N, ‖ξ‖ ≤ δ → ‖(J (z, ξ) (1, 0)).1 - I‖ ≤ L * ‖ξ‖ := by
  obtain ⟨δ, hδ, L, hL⟩ := hK.exists_pos_forall_norm_sub_le_mul (F := Function.curry J)
    (x := fun _ ↦ 0) (fun z hz ↦ by simpa only [Function.uncurry_curry] using hJ z hz)
    continuousOn_const
  refine ⟨δ, hδ, L, fun z hz ξ hξ ↦ ?_⟩
  have h := hL z hz ξ (by simpa using hξ)
  simp only [Function.curry_apply, sub_zero] at h
  -- Evaluating at the unit vector `(1, 0)` and projecting to the base does not increase norms.
  calc ‖(J (z, ξ) (1, 0)).1 - I‖ = ‖((J (z, ξ) - J (z, 0)) (1, 0)).1‖ := by
        rw [sub_apply, Prod.fst_sub, hJ₀ z hz]
    _ ≤ ‖J (z, ξ) - J (z, 0)‖ * ‖((1, 0) : ℂ × N)‖ :=
        (norm_fst_le _).trans ((J (z, ξ) - J (z, 0)).le_opNorm _)
    _ ≤ L * ‖ξ‖ := by simpa using h

/-- **The base structure to first order in the normal variable.** If `J` is `C²` along the zero
section over a compact set `K` of base points, then
`J_E(z, ξ) 1 = J_E(z, 0) 1 + ∂_ξ J_E(z, 0)[ξ] 1 + O(‖ξ‖²)` uniformly for `z ∈ K`. -/
private theorem exists_pos_forall_norm_fst_apply_sub_sub_fderiv_le {K : Set ℂ}
    (hK : IsCompact K) (hJ : ∀ z ∈ K, ContDiffAt ℝ 2 J (z, 0)) :
    ∃ δ > 0, ∃ L, ∀ z ∈ K, ∀ ξ : N, ‖ξ‖ ≤ δ →
      ‖(J (z, ξ) (1, 0)).1 - (J (z, 0) (1, 0)).1 -
          (fderiv ℝ (fun W ↦ J (z, W)) 0 ξ (1, 0)).1‖ ≤ L * ‖ξ‖ ^ 2 := by
  obtain ⟨δ, hδ, L, hL⟩ := hK.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
    (F := Function.curry J) (x := fun _ ↦ 0)
    (fun z hz ↦ by simpa only [Function.uncurry_curry] using hJ z hz) continuousOn_const
  refine ⟨δ, hδ, L, fun z hz ξ hξ ↦ ?_⟩
  have h := hL z hz ξ 0 hξ (by simpa using hδ.le)
  have hcurry : Function.curry J z = fun W ↦ J (z, W) := funext fun W ↦ Function.curry_apply J z W
  simp only [hcurry, zero_add, sub_zero, norm_zero, max_eq_left (norm_nonneg ξ)] at h
  -- Evaluating at the unit vector `(1, 0)` and projecting to the base does not increase norms.
  calc ‖(J (z, ξ) (1, 0)).1 - (J (z, 0) (1, 0)).1 -
          (fderiv ℝ (fun W ↦ J (z, W)) 0 ξ (1, 0)).1‖ =
        ‖((J (z, ξ) - J (z, 0) - fderiv ℝ (fun W ↦ J (z, W)) 0 ξ) (1, 0)).1‖ := by
        simp only [sub_apply, Prod.fst_sub]
    _ ≤ ‖J (z, ξ) - J (z, 0) - fderiv ℝ (fun W ↦ J (z, W)) 0 ξ‖ * ‖((1, 0) : ℂ × N)‖ :=
        (norm_fst_le _).trans (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ L * ‖ξ‖ ^ 2 := by simpa [sq, mul_assoc] using h

/-- **Quasiregularity of the projections, linearly in the normal distance.** Let `J` be `C¹` along
the zero section over a compact set `K` of base points, with base structure `i` there:
`J_E(z, 0) 1 = i`, the coordinate `z` being holomorphic along the curve. Then there are `δ > 0` and
`C` such that for every `a`, every curve `u : ℂ → ℂ × N` solving the Cauchy–Riemann equation for
the normal dilation `δ_a^* J` at `x`, where `δ_a^* J` squares to `-1` and preserves the vertical
subspace, with `u x = (z, W)`, `z ∈ K` and undilated normal coordinate `ξ = a W` of norm at most
`δ`, projects to a map with `|\bar∂f| ≤ C ‖ξ‖ |∂f|` at `x`. -/
theorem _root_.IsCompact.exists_pos_forall_norm_conjWirtingerDeriv_fst_le {K : Set ℂ}
    (hK : IsCompact K) (hJ : ∀ z ∈ K, ContDiffAt ℝ 1 J (z, 0))
    (hJ₀ : ∀ z ∈ K, (J (z, 0) (1, 0)).1 = I) :
    ∃ δ > 0, ∃ C, ∀ (a : ℝ) (u : ℂ → ℂ × N) (x : ℂ), (u x).1 ∈ K → ‖a • (u x).2‖ ≤ δ →
      DifferentiableAt ℝ u x →
      fderiv ℝ u x I = normalDilation J a (u x) (fderiv ℝ u x 1) →
      (∀ w, normalDilation J a (u x) (normalDilation J a (u x) w) = -w) →
      (∀ n, (normalDilation J a (u x) (0, n)).1 = 0) →
      ‖conjWirtingerDeriv (fun y ↦ (u y).1) x 1‖ ≤
        C * ‖a • (u x).2‖ * ‖wirtingerDeriv (fun y ↦ (u y).1) x 1‖ := by
  obtain ⟨δ, hδ, L, hL⟩ := exists_pos_forall_norm_fst_apply_sub_I_le hK hJ hJ₀
  refine ⟨min δ (1 / (2 * (|L| + 1))), by positivity, L, fun a u x hz hξ hu hCR hsq hV ↦ ?_⟩
  -- The base structure of `δ_a^* J` at `(z, W)` is that of `J` at `(z, a W)`.
  have hb : (normalDilation J a (u x) (1, 0)).1 = (J ((u x).1, a • (u x).2) (1, 0)).1 := by
    simp
  have hβ := hL _ hz _ (hξ.trans (min_le_left _ _))
  have him : 0 < (normalDilation J a (u x) (1, 0)).1.im :=
    im_pos_of_norm_sub_I_le_mul (hb ▸ hβ) (norm_nonneg _) (hξ.trans (min_le_right _ _))
  exact (norm_conjWirtingerDeriv_fst_le hu hCR hsq hV him).trans
    (mul_le_mul_of_nonneg_right (hb ▸ hβ) (norm_nonneg _))

/-- **The first-normal term of the projected Beltrami equation.** Let `J` be `C²` along the zero
section over a compact set `K` of base points, with base structure `i` there. Then there are
`δ > 0` and `C` such that for every `a`, every curve `u : ℂ → ℂ × N` solving the Cauchy–Riemann
equation for the normal dilation `δ_a^* J` at `x`, where `δ_a^* J` squares to `-1` and preserves
the vertical subspace, with `u x = (z, W)`, `z ∈ K` and undilated normal coordinate `ξ = a W` of
norm at most `δ`, projects to a map `f = u.1` solving

`\bar∂f = (i / 2) ∂_ξ J_E(z, 0)[ξ] 1 · conj (∂f) + O(‖ξ‖² |∂f|)`

at `x`. The coefficient is linear in `ξ = a W`, so in the dilated coordinates it is `a` times the
first normal derivative of the base structure along the curve, applied to `W`. -/
theorem _root_.IsCompact.exists_pos_forall_norm_conjWirtingerDeriv_fst_sub_le {K : Set ℂ}
    (hK : IsCompact K) (hJ : ∀ z ∈ K, ContDiffAt ℝ 2 J (z, 0))
    (hJ₀ : ∀ z ∈ K, (J (z, 0) (1, 0)).1 = I) :
    ∃ δ > 0, ∃ C, ∀ (a : ℝ) (u : ℂ → ℂ × N) (x : ℂ), (u x).1 ∈ K → ‖a • (u x).2‖ ≤ δ →
      DifferentiableAt ℝ u x →
      fderiv ℝ u x I = normalDilation J a (u x) (fderiv ℝ u x 1) →
      (∀ w, normalDilation J a (u x) (normalDilation J a (u x) w) = -w) →
      (∀ n, (normalDilation J a (u x) (0, n)).1 = 0) →
      ‖conjWirtingerDeriv (fun y ↦ (u y).1) x 1 -
          I / 2 * (fderiv ℝ (fun W ↦ J ((u x).1, W)) 0 (a • (u x).2) (1, 0)).1 *
            conj (wirtingerDeriv (fun y ↦ (u y).1) x 1)‖ ≤
        C * ‖a • (u x).2‖ ^ 2 * ‖wirtingerDeriv (fun y ↦ (u y).1) x 1‖ := by
  obtain ⟨δ₁, hδ₁, L₁, hL₁⟩ :=
    exists_pos_forall_norm_fst_apply_sub_I_le hK (fun z hz ↦ (hJ z hz).of_le one_le_two) hJ₀
  obtain ⟨δ₂, hδ₂, L₂, hL₂⟩ := exists_pos_forall_norm_fst_apply_sub_sub_fderiv_le hK hJ
  set δ := min (min δ₁ δ₂) (1 / (2 * (|L₁| + 1)))
  refine ⟨δ, by positivity, L₁ ^ 2 / 2 + |L₂| / 2, fun a u x hz hξ hu hCR hsq hV ↦ ?_⟩
  set ξ := a • (u x).2
  set b := (normalDilation J a (u x) (1, 0)).1
  set c := wirtingerDeriv (fun y ↦ (u y).1) x 1
  set β₁ := (fderiv ℝ (fun W ↦ J ((u x).1, W)) 0 ξ (1, 0)).1
  -- The base structure of `δ_a^* J` at `(z, W)` is that of `J` at `(z, ξ)`.
  have hb : b = (J ((u x).1, ξ) (1, 0)).1 := by simp [b, ξ]
  have hξ₁ : ‖ξ‖ ≤ δ₁ := hξ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξ₂ : ‖ξ‖ ≤ δ₂ := hξ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hβ : ‖b - I‖ ≤ L₁ * ‖ξ‖ := hb ▸ hL₁ _ hz _ hξ₁
  have hr : ‖b - I - β₁‖ ≤ L₂ * ‖ξ‖ ^ 2 := by
    simpa [hb, hJ₀ _ hz] using hL₂ _ hz _ hξ₂
  have him : 0 < b.im :=
    im_pos_of_norm_sub_I_le_mul hβ (norm_nonneg _) (hξ.trans (min_le_right _ _))
  -- Split the error into the quadratic error of the linearized equation and the second-order
  -- Taylor remainder of the base structure.
  have hlin := norm_conjWirtingerDeriv_fst_sub_I_div_two_mul_le hu hCR hsq hV him
  have hsplit : conjWirtingerDeriv (fun y ↦ (u y).1) x 1 - I / 2 * β₁ * conj c =
      (conjWirtingerDeriv (fun y ↦ (u y).1) x 1 - I / 2 * (b - I) * conj c) +
        I / 2 * (b - I - β₁) * conj c := by ring
  have hI : ‖I / 2‖ = 1 / 2 := by simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hI, Complex.norm_conj]
  have hβ' : ‖b - I‖ ^ 2 ≤ L₁ ^ 2 * ‖ξ‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hβ 2
  have hr' : ‖b - I - β₁‖ ≤ |L₂| * ‖ξ‖ ^ 2 :=
    hr.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  calc ‖conjWirtingerDeriv (fun y ↦ (u y).1) x 1 - I / 2 * (b - I) * conj c‖ +
        1 / 2 * ‖b - I - β₁‖ * ‖c‖
      ≤ L₁ ^ 2 * ‖ξ‖ ^ 2 / 2 * ‖c‖ + 1 / 2 * (|L₂| * ‖ξ‖ ^ 2) * ‖c‖ := by
        gcongr
        exact hlin.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ = (L₁ ^ 2 / 2 + |L₂| / 2) * ‖ξ‖ ^ 2 * ‖c‖ := by ring

end Plane

end TauCeti
