/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Bounds
public import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
public import TauCeti.Geometry.Manifold.DifferentialForm.CircleFamily.Torus
public import TauCeti.Geometry.Manifold.Instances.CircleFamily.Estimates
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Uniform estimates for the time and angle forms of a family of tori on its real cover

Let `p i : E → ℝ_{>0}` be finitely many smooth positive period functions on a real normed space
`E`, and let `TauCeti.TorusFamily p` be the family of the tori `∀ i, AddCircle (p i b)` over `E`,
with its time forms `η_i` (`TauCeti.TorusFamily.timeForm`) and angle forms `β_i`
(`TauCeti.TorusFamily.angleForm`). On the real cover
`Q(b, t) = (b, ([t j]_(p j b))ⱼ)` of the family (`TauCeti.TorusFamily.representative`), the time
form is `Q^* η_i = dt_i - (t i / p i b) • dp_i`
(`TauCeti.TorusFamily.mpullback_representative_timeForm`). Read in the model space `E × (ι → ℝ)`
of the cover, its value at `(b, t)` is the one-form
`(v, w) ↦ w i - (t i / p i b) • Dp_i(b) v`
(`TauCeti.TorusFamily.mpullback_representative_timeForm_apply`).

This file bounds every iterated derivative of `(b, t) ↦ Q^* η_i (b, t)`, as a map into the
normed space of one-forms on `E × (ι → ℝ)`, uniformly over a parameter sector. Write `‖D^j p_i b‖`
for the norm of the `j`-th iterated derivative of `b ↦ (p i b : ℝ)`. If `|t i| ≤ R`,
`ε ≤ p i b` with `0 < ε ≤ 1`, and `‖D^j p_i b‖ ≤ C` for `1 ≤ j ≤ k + 1` with `1 ≤ C`, then
`‖D^k (Q^* η_i) (b, t)‖ ≤ 2^(k+1) (k!)^2 C^(k+1) (R + 1) / ε^(k+1)`
(`TauCeti.TorusFamily.norm_iteratedFDeriv_mpullback_representative_timeForm_le`), for every
`k`, including the value itself at `k = 0`. The bound involves only the `i`-th time coordinate and
the `i`-th period.

The form is the constant one-form `dt_i`, of norm at most one, minus the product of the
normalized time `t i / p i b` with the one-form `Dp_i(b) ∘ pr₁`, and the bound comes from the
Leibniz rule (`TauCeti.norm_iteratedFDeriv_smul_le_of_uniform_bounds`). The derivatives of the
normalized time are bounded in
`TauCeti.TorusFamily.norm_iteratedFDeriv_snd_apply_div_period_le`. The one-form `Dp_i(b) ∘ pr₁`
has derivatives bounded by those of `b ↦ Dp_i(b)`
(`TauCeti.norm_iteratedFDeriv_ofSubsingleton_comp_fst_le`), and the `m`-th derivative of
`b ↦ Dp_i(b)` is the `(m + 1)`-st derivative of `p_i`, which is why the hypothesis reaches the
order `k + 1`.

The angle form `β_i = η_i / p_i` is the differential of the normalized time on the real cover
(`TauCeti.TorusFamily.mpullback_representative_angleForm`), so, read in the model space, it is the
derivative `(b, t) ↦ d(t i / p i b)` of the normalized time
(`TauCeti.TorusFamily.mpullback_representative_angleForm_eq_ofSubsingleton`), and its `k`-th
iterated derivative is the `(k + 1)`-st iterated derivative of the normalized time. Under the same
hypotheses, it is bounded by `((k+1)!)^2 C^(k+1) (R + 1) / ε^(k+2)`
(`TauCeti.TorusFamily.norm_iteratedFDeriv_mpullback_representative_angleForm_le`).

The lower bound `ε` on the period is essential: on a window `|t i| ≤ R`, the coefficient
`t i / p i b` and its derivatives blow up as `p i b → 0` for fixed `t i ≠ 0`. The bounds on the
derivatives of `p i` remain hypotheses, since a positive lower bound on a period function does not
control its derivatives. The pulled-back form is exactly invariant under the deck translations
`t ↦ t + (k j * p j b)ⱼ` (`TauCeti.TorusFamily.mpullback_deck_mpullback_representative`), but the
window `|t i| ≤ R` is not, so the bound is stated on a window rather than on all of the cover.

## Main results

* `TauCeti.TorusFamily.mpullback_representative_timeForm_apply`,
  `TauCeti.TorusFamily.mpullback_representative_timeForm_eq_ofSubsingleton`: the time form on the
  real cover, evaluated on a tangent vector of the model space `E × (ι → ℝ)`, and as a map into the
  one-forms on it.
* `TauCeti.TorusFamily.norm_iteratedFDeriv_mpullback_representative_timeForm_le`: the uniform
  bound on its iterated derivatives.
* `TauCeti.TorusFamily.mpullback_representative_angleForm_eq_ofSubsingleton`: the angle form on the
  real cover, as a map into the one-forms on the model space.
* `TauCeti.TorusFamily.norm_iteratedFDeriv_mpullback_representative_angleForm_le`: the uniform
  bound on its iterated derivatives.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, second edition, Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (angle variables of a family of tori whose periods
  vary with the action variables).
-/

public section

noncomputable section

open scoped Nat Manifold ContDiff

namespace TauCeti

namespace TorusFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  {p : ι → E → PositivePeriod} (hp : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (p j))

include hp in
/-- On the real cover `Q(b, t) = (b, ([t j]_(p j b))ⱼ)` of a family of tori over a normed space
`E`, the time form `η_i` at `(b, t)` sends a tangent vector `(v, w)` of the model space
`E × (ι → ℝ)` to `w i - (t i / p i b) * Dp_i(b) v`. -/
theorem mpullback_representative_timeForm_apply (i : ι) (z : E × (ι → ℝ))
    (v : Fin 1 → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, ι → ℝ)) z) :
    mpullback (𝓘(ℝ, E).prod 𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E).prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (representative p) (timeForm p 𝓘(ℝ, E) i (hp i)).val z v =
      (v 0).2 i - z.2 i / (p i z.1 : ℝ) * fderiv ℝ (fun x ↦ (p i x : ℝ)) z.1 (v 0).1 := by
  have hsnd : (fun w : E × (ι → ℝ) ↦ w.2 i) = (fun t : ι → ℝ ↦ t i) ∘ Prod.snd := rfl
  have hfst : (fun w : E × (ι → ℝ) ↦ (p i w.1 : ℝ)) = (fun x ↦ (p i x : ℝ)) ∘ Prod.fst := rfl
  simp only [mpullback_representative_timeForm hp i, Pi.sub_apply,
    _root_.sub_apply, _root_.smul_apply, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, hsnd, hfst, mvfderiv_comp_snd_apply,
    mvfderiv_comp_fst_apply, mvfderiv_eq_fderiv, (hasFDerivAt_apply i z.2).fderiv, smul_eq_mul]
  -- The identifications `NormedSpace.fromTangentSpace` of the tangent spaces of the factors with
  -- their model spaces are identities, but they are composed with the derivatives at tangent
  -- vectors of the product, whose components only have the model types by definition, so
  -- `NormedSpace.fromTangentSpace_apply` does not rewrite here.
  rfl

include hp in
/-- On the real cover of a family of tori over a normed space `E`, the time form `η_i`, as a map
into the one-forms on the model space `E × (ι → ℝ)`, is `dt_i - (t i / p i b) • (Dp_i(b) ∘ pr₁)`,
for the coordinate one-form `dt_i = (v, w) ↦ w i`. -/
theorem mpullback_representative_timeForm_eq_ofSubsingleton (i : ι) :
    (mpullback (𝓘(ℝ, E).prod 𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E).prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (representative p) (timeForm p 𝓘(ℝ, E) i (hp i)).val :
          E × (ι → ℝ) → (E × (ι → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ) = fun z ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (E × (ι → ℝ)) ℝ 0
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (ι → ℝ))) -
        (z.2 i / (p i z.1 : ℝ)) • ContinuousAlternatingMap.ofSubsingleton ℝ (E × (ι → ℝ)) ℝ 0
          ((fderiv ℝ (fun x ↦ (p i x : ℝ)) z.1).comp (ContinuousLinearMap.fst ℝ E (ι → ℝ))) := by
  funext z
  refine ContinuousAlternatingMap.ext fun v ↦
    (mpullback_representative_timeForm_apply hp i z v).trans ?_
  -- Both sides are `(v 0).2 i - (t i / p i b) * Dp_i(b) (v 0).1` once the alternating maps of one
  -- vector are evaluated; `v` is a tangent vector of the cover, whose components have the model
  -- types only by definition, so the evaluation lemmas do not rewrite here.
  rfl

include hp in
/-- The normalized time `t i / p i b` has all derivatives of order at most `k` bounded by the bound
`(k!)^2 C^k (R + 1) / ε^(k+1)` of the `k`-th one, since that bound increases with `k`. -/
private theorem norm_iteratedFDeriv_snd_apply_div_period_le_of_le (i : ι) {k j : ℕ}
    (hj : j ≤ k) {z : E × (ι → ℝ)} {R ε C : ℝ} (hz : |z.2 i| ≤ R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hpz : ε ≤ p i z.1) (hC : 1 ≤ C)
    (hD : ∀ l, 1 ≤ l → l ≤ k → ‖iteratedFDeriv ℝ l (fun x ↦ (p i x : ℝ)) z.1‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun w : E × (ι → ℝ) ↦ w.2 i / (p i w.1 : ℝ)) z‖ ≤
      (k ! : ℝ) ^ 2 * C ^ k * (R + 1) / ε ^ (k + 1) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hz
  -- The bound of order `j` is at most the bound of order `k`.
  have hmono : (j ! : ℝ) ^ 2 * C ^ j * (R + 1) / ε ^ (j + 1) ≤
      (k ! : ℝ) ^ 2 * C ^ k * (R + 1) / ε ^ (k + 1) := by
    rw [mul_div_right_comm, mul_div_right_comm _ (R + 1)]
    exact mul_le_mul_of_nonneg_right (factorial_sq_mul_pow_div_pow_le_of_le hj hε hε₁ hC)
      (by linarith)
  exact (norm_iteratedFDeriv_snd_apply_div_period_le p (hp i) (by exact_mod_cast le_top) hz hε hε₁
    hpz hC fun l hl₁ hl ↦ hD l hl₁ (hl.trans hj)).trans hmono

include hp in
/-- **Uniform derivative bounds for the time forms on the real cover.** Let the periods `p j` of a
family of tori over a normed space `E` be smooth. At a point `(b, t)` of the real cover with
`|t i| ≤ R`, `ε ≤ p i b` for some `0 < ε ≤ 1`, and `‖D^j p_i b‖ ≤ C` for `1 ≤ j ≤ k + 1` with
`1 ≤ C`, the `k`-th iterated derivative of the pulled-back time form
`(b, t) ↦ Q^* η_i (b, t) = dt_i - (t i / p i b) • dp_i`, as a map into the one-forms on the model
space `E × (ι → ℝ)`, has norm at most `2^(k+1) (k!)^2 C^(k+1) (R + 1) / ε^(k+1)`. For `k = 0` this
bounds the form itself. -/
theorem norm_iteratedFDeriv_mpullback_representative_timeForm_le (i : ι) (k : ℕ)
    {z : E × (ι → ℝ)} {R ε C : ℝ} (hz : |z.2 i| ≤ R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hpz : ε ≤ p i z.1) (hC : 1 ≤ C)
    (hD : ∀ j, 1 ≤ j → j ≤ k + 1 → ‖iteratedFDeriv ℝ j (fun x ↦ (p i x : ℝ)) z.1‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (F := (E × (ι → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ)
        (mpullback (𝓘(ℝ, E).prod 𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E).prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
          (representative p) (timeForm p 𝓘(ℝ, E) i (hp i)).val) z‖ ≤
      2 ^ (k + 1) * (k ! : ℝ) ^ 2 * C ^ (k + 1) * (R + 1) / ε ^ (k + 1) := by
  -- The form is `A - g • H` for the constant one-form `A = dt_i`, the normalized time
  -- `g = t i / p i b` and the one-form `H = Dp_i(b) ∘ pr₁`.
  set P : E → ℝ := fun x ↦ (p i x : ℝ)
  have hP : ContDiff ℝ ∞ P := contMDiff_iff_contDiff.mp (contMDiff_subtypeVal.comp (hp i))
  set g : E × (ι → ℝ) → ℝ := fun w ↦ w.2 i / P w.1
  have hg : ContDiff ℝ ∞ g :=
    (by fun_prop : ContDiff ℝ ∞ fun w : E × (ι → ℝ) ↦ w.2 i).div (hP.comp contDiff_fst)
      fun w ↦ (p i w.1).property.ne'
  set H : E × (ι → ℝ) → (E × (ι → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ := fun w ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ (E × (ι → ℝ)) ℝ 0
      ((fderiv ℝ P w.1).comp (ContinuousLinearMap.fst ℝ E (ι → ℝ)))
  have hH : ContDiff ℝ ∞ H := contDiff_ofSubsingleton_comp_fst 0 (hP.fderiv_right (m := ∞) le_rfl)
  set A : (E × (ι → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingleton ℝ
    (E × (ι → ℝ)) ℝ 0 ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (ι → ℝ)))
    with hAdef
  -- The constant one-form `A` has norm at most one and contributes in order `0` only.
  have hconst : ‖iteratedFDeriv ℝ k (fun _ : E × (ι → ℝ) ↦ A) z‖ ≤ 1 := by
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero, hAdef, ContinuousAlternatingMap.norm_ofSubsingleton]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
        (one_mul ‖v‖).symm ▸ (norm_le_pi_norm v.2 i).trans (norm_snd_le v)
    · rw [iteratedFDeriv_const_of_ne k.succ_ne_zero, Pi.zero_apply, norm_zero]
      exact zero_le_one
  -- The Leibniz rule bounds `g • H` by `2^k X C`, for the bound `X ≥ 1` on the derivatives of `g`.
  set X : ℝ := (k ! : ℝ) ^ 2 * C ^ k * (R + 1) / ε ^ (k + 1) with hXdef
  have hX₁ : 1 ≤ X := by
    rw [hXdef, mul_div_right_comm]
    exact one_le_mul_of_one_le_of_one_le (one_le_factorial_sq_mul_pow_div_pow k hε hε₁ hC)
      (by linarith [(abs_nonneg _).trans hz])
  have hktop : ((k : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hsmul : ‖iteratedFDeriv ℝ k (fun w ↦ g w • H w) z‖ ≤ 2 ^ k * X * C :=
    norm_iteratedFDeriv_smul_le_of_uniform_bounds isOpen_univ (Set.mem_univ z)
      (hg.of_le hktop).contDiffOn (hH.of_le hktop).contDiffOn
      (fun j hj ↦ norm_iteratedFDeriv_snd_apply_div_period_le_of_le hp i hj hz hε hε₁ hpz hC
        fun l hl₁ hl ↦ hD l hl₁ (by omega))
      (fun m hm ↦ ((norm_iteratedFDeriv_ofSubsingleton_comp_fst_le 0
        ((hP.fderiv_right (m := ∞) le_rfl).contDiffAt.of_le (by exact_mod_cast le_top))).trans_eq
          (norm_iteratedFDeriv_fderiv (n := m))).trans (hD (m + 1) (by omega) (by omega))) k le_rfl
  calc _ = ‖iteratedFDeriv ℝ k (fun w ↦ A - g w • H w) z‖ :=
        congrArg (fun f : E × (ι → ℝ) → (E × (ι → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ ↦
          ‖iteratedFDeriv ℝ k f z‖) (mpullback_representative_timeForm_eq_ofSubsingleton hp i)
    _ ≤ 1 + 2 ^ k * X * C := (congrArg norm (iteratedFDeriv_sub_apply (f := fun _ ↦ A)
        contDiffAt_const ((hg.smul hH).contDiffAt.of_le hktop))).le.trans
          ((norm_sub_le _ _).trans (add_le_add hconst hsmul))
    _ ≤ 2 * (2 ^ k * X * C) := by
        linarith [one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := k) (one_le_two (α := ℝ))) hX₁) hC]
    _ = _ := by
        rw [hXdef]
        ring

include hp in
/-- On the real cover `Q(b, t) = (b, ([t j]_(p j b))ⱼ)` of a family of tori over a normed space
`E`, the angle form `β_i`, as a map into the one-forms on the model space `E × (ι → ℝ)`, is the
derivative of the normalized time `(b, t) ↦ t i / p i b`. -/
theorem mpullback_representative_angleForm_eq_ofSubsingleton (i : ι) :
    (mpullback (𝓘(ℝ, E).prod 𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E).prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (representative p) (angleForm p 𝓘(ℝ, E) i).val :
          E × (ι → ℝ) → (E × (ι → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ) = fun z ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (E × (ι → ℝ)) ℝ 0
        (fderiv ℝ (fun w : E × (ι → ℝ) ↦ w.2 i / (p i w.1 : ℝ)) z) := by
  funext z
  rw [mpullback_representative_angleForm hp i, mextDeriv_ofFunction, ← modelWithCornersSelf_prod,
    chartedSpaceSelf_prod, mvfderiv_eq_fderiv]
  -- Both sides are `ofSubsingleton` of the derivative of the normalized time; the left one is
  -- composed with the identification `NormedSpace.fromTangentSpace`, an identity whose source is
  -- the tangent space of the cover only by definition, so no rewrite removes it.
  rfl

include hp in
/-- **Uniform derivative bounds for the angle forms on the real cover.** Let the periods `p j` of
a family of tori over a normed space `E` be smooth. At a point `(b, t)` of the real cover with
`|t i| ≤ R`, `ε ≤ p i b` for some `0 < ε ≤ 1`, and `‖D^j p_i b‖ ≤ C` for `1 ≤ j ≤ k + 1` with
`1 ≤ C`, the `k`-th iterated derivative of the pulled-back angle form
`(b, t) ↦ Q^* β_i (b, t) = d(t i / p i b)`, as a map into the one-forms on the model space
`E × (ι → ℝ)`, has norm at most `((k+1)!)^2 C^(k+1) (R + 1) / ε^(k+2)`. For `k = 0` this bounds
the form itself. -/
theorem norm_iteratedFDeriv_mpullback_representative_angleForm_le (i : ι) (k : ℕ)
    {z : E × (ι → ℝ)} {R ε C : ℝ} (hz : |z.2 i| ≤ R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hpz : ε ≤ p i z.1) (hC : 1 ≤ C)
    (hD : ∀ j, 1 ≤ j → j ≤ k + 1 → ‖iteratedFDeriv ℝ j (fun x ↦ (p i x : ℝ)) z.1‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (F := (E × (ι → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ)
        (mpullback (𝓘(ℝ, E).prod 𝓘(ℝ, ι → ℝ)) (𝓘(ℝ, E).prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
          (representative p) (angleForm p 𝓘(ℝ, E) i).val) z‖ ≤
      ((k + 1) ! : ℝ) ^ 2 * C ^ (k + 1) * (R + 1) / ε ^ (k + 2) := by
  -- The form is the derivative of the normalized time, read through the linear isometry between
  -- covectors and alternating maps of one vector, so its `k`-th derivative is the `(k + 1)`-st
  -- derivative of the normalized time.
  have hfun : (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (E × (ι → ℝ)) ℝ 0
      (fderiv ℝ (fun w : E × (ι → ℝ) ↦ w.2 i / (p i w.1 : ℝ)) z)) =
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × (ι → ℝ)) (F := ℝ)
        (0 : Fin 1) ∘
        fderiv ℝ (fun w : E × (ι → ℝ) ↦ w.2 i / (p i w.1 : ℝ)) := by
    funext w
    simp
  rw [mpullback_representative_angleForm_eq_ofSubsingleton hp i, hfun,
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]
  exact norm_iteratedFDeriv_snd_apply_div_period_le p (hp i) (by exact_mod_cast le_top) hz hε hε₁
    hpz hC hD

end TorusFamily

end TauCeti
