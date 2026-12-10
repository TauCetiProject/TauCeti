/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Bounds
public import TauCeti.Analysis.Calculus.ContDiff.Pi
public import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
public import TauCeti.Geometry.Manifold.Instances.CircleFamily.Pullback
public import TauCeti.Geometry.Manifold.Instances.CircleFamily.Torus.Rescale
public import TauCeti.Geometry.Manifold.Instances.CircleFamily.Torus

/-!
# Uniform derivative estimates for the normalized lifts and rescalings of families of tori

Let `p : E → ℝ_{>0}` be a positive period function on a real normed space `E`, and let
`TauCeti.CircleFamily.Pullback p` be the family of the circles `AddCircle (p b)` over `E`. Its real
representatives are related to the normalized coordinates of `E × AddCircle 1` by the real
normalization (`TauCeti.CircleFamily.Pullback.realNormalization`)

`T (b, t) = (b, t / p b)`, with inverse `T⁻¹ (b, θ) = (b, θ * p b)`.

This file bounds every iterated derivative of `T` and of `T⁻¹` of positive order on a parameter
sector, in terms of the actual `C^k` bounds of the period function. Write `‖D^i p b‖` for the norm
of the `i`-th iterated derivative of `b ↦ (p b : ℝ)`.

* If `|t| ≤ R`, `ε ≤ p b` with `0 < ε ≤ 1`, and `‖D^i p b‖ ≤ C` for `1 ≤ i ≤ k` with `1 ≤ C`,
  then `‖D^k T (b, t)‖ ≤ (k!)^2 C^k (R + 1) / ε^(k+1)`
  (`TauCeti.CircleFamily.Pullback.norm_iteratedFDeriv_realNormalization_le`).
* If `|θ| ≤ Θ` and `‖D^i p b‖ ≤ C` for `i ≤ k` (so that `p b ≤ C`) with `1 ≤ C`, then
  `‖D^k T⁻¹ (b, θ)‖ ≤ (Θ + k) C`
  (`TauCeti.CircleFamily.Pullback.norm_iteratedFDeriv_realNormalization_symm_le`).

The same bounds hold for a family of tori `TauCeti.TorusFamily p` with finitely many periods
`p i : E → ℝ_{>0}`, whose real normalization
(`TauCeti.TorusFamily.realNormalization`) divides each time coordinate by its own period,
`T (b, t) = (b, (t i / p i b)ᵢ)`. When each period satisfies the hypotheses above, with the same
constants `ε` and `C`, and `‖t‖ ≤ R` for the supremum norm, that is `|t i| ≤ R` for every `i`, the
bounds are the same as for one period
(`TauCeti.TorusFamily.norm_iteratedFDeriv_realNormalization_le`,
`TauCeti.TorusFamily.norm_iteratedFDeriv_realNormalization_symm_le`). They do not depend on the
number of periods: for the supremum norm, a common bound on the iterated derivatives of the
components of a map into a finite product bounds the iterated derivative of the map
(`TauCeti.norm_iteratedFDeriv_pi_le`).
In both cases `T` and `T⁻¹` are the fibrewise multiplications `(b, t) ↦ (b, t * g b)` in the
normed algebra `ℝ` or `ι → ℝ` for `g b = (p i b)⁻¹ᵢ` and `g b = (p i b)ᵢ` respectively, and a
single Leibniz estimate
(`TauCeti.norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le`) serves both, through its
consequences
`TauCeti.norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le_of_factorial_sq_mul_pow_div_pow` and
`TauCeti.norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le_of_le`.

A single normalized time `(b, t) ↦ t i / p i b` needs only the hypotheses on its own coordinate
and period: `|t i| ≤ R` and the bounds on `p i` give the same bound
`(k!)^2 C^k (R + 1) / ε^(k+1)` (`TauCeti.TorusFamily.norm_iteratedFDeriv_snd_apply_div_period_le`),
since it is the time coordinate of the real normalization of the family of circles of `p i`,
read through the projection `(b, t) ↦ (b, t i)` of norm at most one.

Two real representatives of a point of the family of tori differ by a deck translation
`(b, t) ↦ (b, t + (m j * p j b)ⱼ)` with `m : ι → ℤ`
(`TauCeti.TorusFamily.representative_eq_representative_iff`), so these translations are the
transition maps between real lifts. If `‖D^k p_j b‖ ≤ C` for every `j`, their `k`-th iterated
derivatives, `k ≥ 1`, are bounded by `1 + ‖m‖ C` for the supremum norm of `m`
(`TauCeti.TorusFamily.norm_iteratedFDeriv_add_intCast_mul_le`). This is uniform over any bounded
set of deck indices, as for the transitions within a finite cover by bounded windows, but there is
no bound uniform over all integer deck indices.

For two families of periods `p` and `q`, the fiberwise rescaling read on real representatives,
`R (b, t) = (b, ((q i b / p i b) t i)ᵢ)` (`TauCeti.TorusFamily.realRescale`), is again a fibrewise
multiplication, by the ratios `q i / p i`. If `ε ≤ p i b`, `‖D^j p_i b‖ ≤ C` for `1 ≤ j ≤ k` and
`‖D^j q_i b‖ ≤ C` for `j ≤ k`, then every derivative of order at most `k` of `q i / p i` is
bounded at `b` by `2^k (k!)^2 C^(k+1) / ε^(k+1)`
(`TauCeti.norm_iteratedFDeriv_period_div_period_le`), so that for `‖t‖ ≤ Θ`
`‖D^k R (b, t)‖ ≤ (Θ + k) 2^k (k!)^2 C^(k+1) / ε^(k+1)`
(`TauCeti.TorusFamily.norm_iteratedFDeriv_realRescale_le`). The inverse of the rescaling from `p`
to `q` is the rescaling from `q` to `p`, so this bound with `p` and `q` exchanged bounds the
inverse.

The estimates are carried through base change. For a `C^n` map `f : E' → E` with
`‖D^i f b'‖ ≤ D^i` for `1 ≤ i ≤ k`, `1 ≤ D`, and periods with `‖D^i p_j (f b')‖ ≤ C` for `i ≤ k`,
Faà di Bruno's bound (Mathlib's `norm_iteratedFDeriv_comp_le`) bounds the derivatives of the
pulled-back periods `p_j ∘ f` by `k! C D^k`. With this constant in place of `C`, both bounds hold
for the real normalization of the pulled-back family
(`TauCeti.TorusFamily.norm_iteratedFDeriv_realNormalization_comp_le`,
`TauCeti.TorusFamily.norm_iteratedFDeriv_realNormalization_comp_symm_le`), and the rescaling bound
holds for the real rescaling of the pulled-back families
(`TauCeti.TorusFamily.norm_iteratedFDeriv_realRescale_comp_le`). Here the upper bound
`p_j (f b') ≤ C`, the case `i = 0`, is assumed even for `T`, because Mathlib's
`norm_iteratedFDeriv_comp_le` asks for its derivative bound at every order `i ≤ k`.

The lower bound `ε` on the period is essential: a positive period alone bounds neither `t / p` nor
its derivatives, and the derivative bounds of `p` are retained as hypotheses, since a positive
lower bound on `p` does not control its derivatives. The bounds are uniform over the whole window
`|t| ≤ R`; when `p b ≤ R`, this window contains a real lift of every point of the circle of period
`p b`, and for a family of tori with `p i b ≤ R` the window `‖t‖ ≤ R` contains a real lift of every
point over `b` (`TauCeti.TorusFamily.exists_norm_le_and_representative_eq`). The zeroth derivative
is excluded because `T` contains the identity of the unbounded base.

For a single variable period, the derivatives of `t / p` in `p` are computed exactly in
`TauCeti.iteratedDeriv_const_div`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, second edition, Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (angle variables of a family of tori whose periods
  vary with the action variables).
-/

public section

open scoped Nat Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}

/-- A `C^n` positive period function is `C^n` as a real-valued function. -/
private theorem contDiff_coe_period {p : E → PositivePeriod} (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n p) :
    ContDiff ℝ n (fun x ↦ (p x : ℝ)) :=
  contMDiff_iff_contDiff.mp (contMDiff_subtypeVal.comp hp)

/-- **Uniform derivative bounds for a ratio of periods.** Let `p` and `q` be `C^n` positive period
functions and `j ≤ k ≤ n`. At a point `b` with `ε ≤ p b` for some `0 < ε ≤ 1`,
`‖D^i p b‖ ≤ C` for `1 ≤ i ≤ k` and `‖D^i q b‖ ≤ C` for `i ≤ k`, with `1 ≤ C`, the `j`-th iterated
derivative of `x ↦ q x / p x` has norm at most `2^k (k!)^2 C^(k+1) / ε^(k+1)`. The case `i = 0` of
the hypothesis on `q` is the upper bound `q b ≤ C`. -/
theorem norm_iteratedFDeriv_period_div_period_le {p q : E → PositivePeriod}
    (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n p) (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n q) {j k : ℕ} (hjk : j ≤ k)
    (hkn : k ≤ n) {b : E} {ε C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hpb : ε ≤ p b) (hC : 1 ≤ C)
    (hpD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i (fun x ↦ (p x : ℝ)) b‖ ≤ C)
    (hqD : ∀ i, i ≤ k → ‖iteratedFDeriv ℝ i (fun x ↦ (q x : ℝ)) b‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fun x ↦ (q x : ℝ) / p x) b‖ ≤
      2 ^ k * (k ! : ℝ) ^ 2 * C ^ (k + 1) / ε ^ (k + 1) := by
  have hP : ContDiff ℝ k (fun x ↦ (p x : ℝ)) := (contDiff_coe_period hp).of_le hkn
  have hfun : (fun x ↦ (q x : ℝ) / p x) = fun x ↦ (p x : ℝ)⁻¹ • (q x : ℝ) := by
    funext x
    rw [smul_eq_mul, div_eq_inv_mul]
  rw [hfun]
  -- The Leibniz rule, with the bound `(k!)^2 C^k / ε^(k+1)` on every derivative of order at most
  -- `k` of `p⁻¹` and the bound `C` on those of `q`.
  refine (norm_iteratedFDeriv_smul_le_of_uniform_bounds isOpen_univ (Set.mem_univ b)
    (hP.inv fun x ↦ (p x).property.ne').contDiffOn ((contDiff_coe_period hq).of_le hkn).contDiffOn
    (fun i hi ↦ (norm_iteratedFDeriv_inv_comp_le (hP.of_le (by exact_mod_cast hi)) hε hε₁
      (hpb.trans (Real.le_norm_self _)) hC fun l hl₁ hl ↦ hpD l hl₁ (hl.trans hi)).trans
        (factorial_sq_mul_pow_div_pow_le_of_le hi hε hε₁ hC)) hqD j hjk).trans_eq ?_
  ring

namespace CircleFamily.Pullback

variable (p : E → PositivePeriod)

/-- **Uniform derivative bounds for the real normalization.** Let `p` be a `C^n` positive period
function and `1 ≤ k ≤ n`. At a point `(b, t)` with `|t| ≤ R`, `ε ≤ p b` for some `0 < ε ≤ 1`, and
`‖D^i p b‖ ≤ C` for `1 ≤ i ≤ k` with `1 ≤ C`, the `k`-th iterated derivative of
`(b, t) ↦ (b, t / p b)` has norm at most `(k!)^2 C^k (R + 1) / ε^(k+1)`. -/
theorem norm_iteratedFDeriv_realNormalization_le (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n p) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {z : E × ℝ} {R ε C : ℝ} (hz : |z.2| ≤ R) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hpz : ε ≤ p z.1) (hC : 1 ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i (fun x ↦ (p x : ℝ)) z.1‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (realNormalization p 𝓘(ℝ, E) hp) z‖ ≤
      (k ! : ℝ) ^ 2 * C ^ k * (R + 1) / ε ^ (k + 1) := by
  have hq : ContDiff ℝ k (fun x ↦ (p x : ℝ)) := (contDiff_coe_period hp).of_le hkn
  have hcoe : ⇑(realNormalization p 𝓘(ℝ, E) hp) =
      fun w : E × ℝ ↦ (w.1, w.2 * (p w.1 : ℝ)⁻¹) := by
    funext w
    rw [realNormalization_apply, div_eq_mul_inv]
  rw [hcoe]
  refine norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le_of_factorial_sq_mul_pow_div_pow
    (hq.inv fun x ↦ (p x).property.ne') hk (by rwa [Real.norm_eq_abs]) hε hε₁ hC fun j hj ↦ ?_
  exact norm_iteratedFDeriv_inv_comp_le (hq.of_le (by exact_mod_cast hj)) hε hε₁
    (hpz.trans (Real.le_norm_self _)) hC fun i hi₁ hi ↦ hD i hi₁ (hi.trans hj)

/-- **Uniform derivative bounds for the inverse real normalization.** Let `p` be a `C^n` positive
period function and `1 ≤ k ≤ n`. At a point `(b, θ)` with `|θ| ≤ Θ` and `‖D^i p b‖ ≤ C` for all
`i ≤ k` with `1 ≤ C`, the `k`-th iterated derivative of `(b, θ) ↦ (b, θ * p b)` has norm at most
`(Θ + k) C`. The case `i = 0` of the hypothesis is the upper bound `p b ≤ C` on the period. -/
theorem norm_iteratedFDeriv_realNormalization_symm_le (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n p)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {z : E × ℝ} {Θ C : ℝ} (hz : |z.2| ≤ Θ) (hC : 1 ≤ C)
    (hD : ∀ i, i ≤ k → ‖iteratedFDeriv ℝ i (fun x ↦ (p x : ℝ)) z.1‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (realNormalization p 𝓘(ℝ, E) hp).symm z‖ ≤ (Θ + k) * C := by
  have hcoe : ⇑(realNormalization p 𝓘(ℝ, E) hp).symm =
      fun w : E × ℝ ↦ (w.1, w.2 * (p w.1 : ℝ)) := by
    funext w
    rw [realNormalization_symm_apply]
  rw [hcoe]
  exact norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le_of_le
    ((contDiff_coe_period hp).of_le hkn) hk (by rwa [Real.norm_eq_abs]) hC hD

end CircleFamily.Pullback

namespace TorusFamily

variable {ι : Type*} [Fintype ι] (p : ι → E → PositivePeriod)

/-- **Uniform derivative bounds for the real normalization of a family of tori.** Let the periods
`p i` be `C^n` and `1 ≤ k ≤ n`. At a point `(b, t)` with `|t i| ≤ R` for every `i`, `ε ≤ p i b`
for some `0 < ε ≤ 1`, and `‖D^j (p i) b‖ ≤ C` for `1 ≤ j ≤ k` with `1 ≤ C`, the `k`-th iterated
derivative of `(b, t) ↦ (b, (t i / p i b)ᵢ)` has norm at most `(k!)^2 C^k (R + 1) / ε^(k+1)`,
independently of the number of periods. -/
theorem norm_iteratedFDeriv_realNormalization_le (hp : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (p i))
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {z : E × (ι → ℝ)} {R ε C : ℝ} (hz : ‖z.2‖ ≤ R)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hpz : ∀ i, ε ≤ p i z.1) (hC : 1 ≤ C)
    (hD : ∀ i j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (fun x ↦ (p i x : ℝ)) z.1‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (realNormalization p 𝓘(ℝ, E) hp) z‖ ≤
      (k ! : ℝ) ^ 2 * C ^ k * (R + 1) / ε ^ (k + 1) := by
  have hq (i : ι) : ContDiff ℝ k (fun x ↦ (p i x : ℝ)) := (contDiff_coe_period (hp i)).of_le hkn
  have hg : ContDiff ℝ k (fun x i ↦ (p i x : ℝ)⁻¹) :=
    contDiff_pi.2 fun i ↦ (hq i).inv fun x ↦ (p i x).property.ne'
  have hcoe : ⇑(realNormalization p 𝓘(ℝ, E) hp) =
      fun w : E × (ι → ℝ) ↦ (w.1, w.2 * fun i ↦ (p i w.1 : ℝ)⁻¹) := by
    funext w
    rw [realNormalization_apply]
    ext i
    · rfl
    · simp [div_eq_mul_inv]
  rw [hcoe]
  refine norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le_of_factorial_sq_mul_pow_div_pow
    hg hk hz hε hε₁ hC fun j hj ↦ ?_
  exact norm_iteratedFDeriv_pi_le
    (div_nonneg (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hC) _))
      (pow_pos hε _).le)
    (fun i ↦ ((hq i).inv fun x ↦ (p i x).property.ne').contDiffAt.of_le (by exact_mod_cast hj))
    fun i ↦ norm_iteratedFDeriv_inv_comp_le ((hq i).of_le (by exact_mod_cast hj)) hε hε₁
      ((hpz i).trans (Real.le_norm_self _)) hC fun l hl₁ hl ↦ hD i l hl₁ (hl.trans hj)

/-- **Uniform derivative bounds for the inverse real normalization of a family of tori.** Let the
periods `p i` be `C^n` and `1 ≤ k ≤ n`. At a point `(b, θ)` with `|θ i| ≤ Θ` for every `i` and
`‖D^j (p i) b‖ ≤ C` for all `j ≤ k` with `1 ≤ C`, the `k`-th iterated derivative of
`(b, θ) ↦ (b, (θ i * p i b)ᵢ)` has norm at most `(Θ + k) C`, independently of the number of
periods. The case `j = 0` of the hypothesis is the upper bound `p i b ≤ C` on the periods. -/
theorem norm_iteratedFDeriv_realNormalization_symm_le
    (hp : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (p i)) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {z : E × (ι → ℝ)} {Θ C : ℝ} (hz : ‖z.2‖ ≤ Θ) (hC : 1 ≤ C)
    (hD : ∀ i j, j ≤ k → ‖iteratedFDeriv ℝ j (fun x ↦ (p i x : ℝ)) z.1‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (realNormalization p 𝓘(ℝ, E) hp).symm z‖ ≤ (Θ + k) * C := by
  have hg : ContDiff ℝ k (fun x i ↦ (p i x : ℝ)) :=
    contDiff_pi.2 fun i ↦ (contDiff_coe_period (hp i)).of_le hkn
  have hcoe : ⇑(realNormalization p 𝓘(ℝ, E) hp).symm =
      fun w : E × (ι → ℝ) ↦ (w.1, w.2 * fun i ↦ (p i w.1 : ℝ)) := by
    funext w
    rw [realNormalization_symm_apply, Pi.mul_def]
  rw [hcoe]
  refine norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le_of_le hg hk hz hC fun j hj ↦ ?_
  exact norm_iteratedFDeriv_pi_le (zero_le_one.trans hC)
    (fun i ↦ ((contDiff_coe_period (hp i)).of_le hkn).contDiffAt.of_le (by exact_mod_cast hj))
    fun i ↦ hD i j hj

/-- **Uniform derivative bounds for one normalized time.** Let the period `p i` be `C^n` and
`k ≤ n`. At a point `(b, t)` with `|t i| ≤ R`, `ε ≤ p i b` for some `0 < ε ≤ 1`, and
`‖D^j (p i) b‖ ≤ C` for `1 ≤ j ≤ k` with `1 ≤ C`, the `k`-th iterated derivative of the `i`-th
normalized time `(b, t) ↦ t i / p i b` has norm at most `(k!)^2 C^k (R + 1) / ε^(k+1)`; for
`k = 0` this bounds the value `|t i| / p i b` by `(R + 1) / ε`. Only the `i`-th time coordinate
and the `i`-th period enter. -/
theorem norm_iteratedFDeriv_snd_apply_div_period_le {i : ι}
    (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (p i)) {k : ℕ} (hkn : k ≤ n)
    {z : E × (ι → ℝ)} {R ε C : ℝ} (hz : |z.2 i| ≤ R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hpz : ε ≤ p i z.1) (hC : 1 ≤ C)
    (hD : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (fun x ↦ (p i x : ℝ)) z.1‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun w : E × (ι → ℝ) ↦ w.2 i / (p i w.1 : ℝ)) z‖ ≤
      (k ! : ℝ) ^ 2 * C ^ k * (R + 1) / ε ^ (k + 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · -- At order zero the bound reads `|t i| / p i b ≤ (R + 1) / ε`.
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_div, abs_of_pos (hε.trans_le hpz),
      Nat.factorial_zero, Nat.cast_one, one_pow, pow_zero, one_mul, zero_add, pow_one]
    exact div_le_div₀ (by linarith [(abs_nonneg _).trans hz]) (hz.trans (by linarith)) hε hpz
  -- The normalized time is the time coordinate of the real normalization `T` of the family of
  -- circles of `p i`, read through the projection `L (b, t) = (b, t i)`, of norm at most one.
  let L : E × (ι → ℝ) →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E (ι → ℝ)).prod
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (ι → ℝ)))
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    rw [one_mul]
    exact norm_prod_le_iff.2 ⟨norm_fst_le w, (norm_le_pi_norm w.2 i).trans (norm_snd_le w)⟩
  have hTcoe : ⇑(CircleFamily.Pullback.realNormalization (p i) 𝓘(ℝ, E) hp) =
      fun w : E × ℝ ↦ (w.1, w.2 / (p i w.1 : ℝ)) := by
    funext w
    rw [CircleFamily.Pullback.realNormalization_apply]
  have hT : ContDiff ℝ n ⇑(CircleFamily.Pullback.realNormalization (p i) 𝓘(ℝ, E) hp) := by
    rw [hTcoe]
    exact contDiff_fst.prodMk (contDiff_snd.div ((contDiff_coe_period hp).comp contDiff_fst)
      fun w ↦ (p i w.1).property.ne')
  have hcomp : (fun w : E × (ι → ℝ) ↦ w.2 i / (p i w.1 : ℝ)) = ContinuousLinearMap.snd ℝ E ℝ ∘
      (⇑(CircleFamily.Pullback.realNormalization (p i) 𝓘(ℝ, E) hp) ∘ L) := by
    rw [hTcoe]
    funext w
    simp [L]
  rw [hcomp]
  calc _ ≤ ‖ContinuousLinearMap.snd ℝ E ℝ‖ * ‖iteratedFDeriv ℝ k
        (⇑(CircleFamily.Pullback.realNormalization (p i) 𝓘(ℝ, E) hp) ∘ L) z‖ :=
        ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ (hT.comp L.contDiff).contDiffAt hkn
    _ ≤ 1 * (‖iteratedFDeriv ℝ k
          (CircleFamily.Pullback.realNormalization (p i) 𝓘(ℝ, E) hp) (L z)‖ * 1) := by
        gcongr
        · exact ContinuousLinearMap.norm_snd_le ℝ E ℝ
        · exact (L.norm_iteratedFDeriv_comp_right_le hT z hkn).trans
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hL) (norm_nonneg _))
    _ ≤ _ := by
        rw [one_mul, mul_one]
        exact CircleFamily.Pullback.norm_iteratedFDeriv_realNormalization_le (p i) hp
          (Nat.one_le_iff_ne_zero.2 hk) hkn hz hε hε₁ hpz hC hD

/-- **Uniform derivative bounds for the deck translations.** Two real representatives of a point
of the family of tori differ by a deck translation `(b, t) ↦ (b, t + (m j * p j b)ⱼ)` with
`m : ι → ℤ` (`TauCeti.TorusFamily.representative_eq_representative_iff`). Let the periods be `C^n`
and `1 ≤ k ≤ n`. If `‖D^k (p j) b‖ ≤ C` for every `j`, then the `k`-th iterated derivative of this
translation at `(b, t)` has norm at most `1 + ‖m‖ C`, for the supremum norm of `m`. -/
theorem norm_iteratedFDeriv_add_intCast_mul_le (hp : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (p i))
    (m : ι → ℤ) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (z : E × (ι → ℝ)) {C : ℝ}
    (hD : ∀ j, ‖iteratedFDeriv ℝ k (fun x ↦ (p j x : ℝ)) z.1‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun w : E × (ι → ℝ) ↦ (w.1, w.2 + fun j ↦ (m j : ℝ) * p j w.1)) z‖ ≤
      1 + ‖fun j ↦ (m j : ℝ)‖ * C := by
  -- The translation is `(b, t) ↦ (b, t + G b)` for the smooth shift `G b = (m j * p j b)ⱼ`.
  set G : E → ι → ℝ := fun x j ↦ (m j : ℝ) * p j x
  have hpj (j : ι) : ContDiff ℝ k (fun x ↦ (p j x : ℝ)) := (contDiff_coe_period (hp j)).of_le hkn
  have hG : ContDiff ℝ k G := contDiff_pi.2 fun j ↦ contDiff_const.mul (hpj j)
  have hshift : ContDiff ℝ k (Prod.snd + G ∘ Prod.fst : E × (ι → ℝ) → ι → ℝ) :=
    contDiff_snd.add (hG.comp contDiff_fst)
  -- The bound `‖m‖ C` is nonnegative: `C ≥ 0` if there is a period, and `m = 0` otherwise.
  have hmC : 0 ≤ ‖fun j ↦ (m j : ℝ)‖ * C := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · rw [norm_eq_zero.2 (Subsingleton.elim _ 0), zero_mul]
    · exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hD j))
  have hGb : ‖iteratedFDeriv ℝ k G z.1‖ ≤ ‖fun j ↦ (m j : ℝ)‖ * C :=
    norm_iteratedFDeriv_pi_le hmC (fun j ↦ (contDiff_const.mul (hpj j)).contDiffAt)
      fun j ↦ by
        have hsmul : (fun x ↦ (m j : ℝ) * p j x) = (m j : ℝ) • fun x ↦ (p j x : ℝ) := by
          funext x
          rw [Pi.smul_apply, smul_eq_mul]
        rw [hsmul, iteratedFDeriv_const_smul_apply (hpj j).contDiffAt, norm_smul]
        gcongr
        · exact norm_le_pi_norm (fun j ↦ (m j : ℝ)) j
        · exact hD j
  have hfun : (fun w : E × (ι → ℝ) ↦ (w.1, w.2 + fun j ↦ (m j : ℝ) * p j w.1)) =
      fun w ↦ (w.1, (Prod.snd + G ∘ Prod.fst : E × (ι → ℝ) → ι → ℝ) w) := by
    funext w
    simp [G]
  rw [hfun, iteratedFDeriv_prodMk (f := Prod.fst) contDiff_fst.contDiffAt hshift.contDiffAt le_rfl,
    ContinuousMultilinearMap.opNorm_prod]
  refine max_le ((norm_iteratedFDeriv_fst_le_one hk z).trans (le_add_of_nonneg_right hmC)) ?_
  rw [iteratedFDeriv_add_apply contDiff_snd.contDiffAt (hG.comp contDiff_fst).contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_snd_le_one hk z) ?_)
  rw [Prod.norm_iteratedFDeriv_comp_fst]
  exact hGb

/-- **Uniform derivative bounds for the real rescaling.** Let the periods `p i` and `q i` be
`C^n` and `1 ≤ k ≤ n`. At a point `(b, t)` with `|t i| ≤ Θ` for every `i`, `ε ≤ p i b` for some
`0 < ε ≤ 1`, `‖D^j (p i) b‖ ≤ C` for `1 ≤ j ≤ k` and `‖D^j (q i) b‖ ≤ C` for `j ≤ k`, with `1 ≤ C`,
the `k`-th iterated derivative of the real rescaling `(b, t) ↦ (b, ((q i b / p i b) t i)ᵢ)` has
norm at most `(Θ + k) 2^k (k!)^2 C^(k+1) / ε^(k+1)`, independently of the number of periods. The
inverse of the real rescaling from `p` to `q` is the real rescaling from `q` to `p`
(`TauCeti.TorusFamily.realRescale_realRescale`), so the same bound with `p` and `q` exchanged
bounds the inverse. -/
theorem norm_iteratedFDeriv_realRescale_le (q : ι → E → PositivePeriod)
    (hp : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (p i)) (hq : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (q i))
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {z : E × (ι → ℝ)} {Θ ε C : ℝ} (hz : ‖z.2‖ ≤ Θ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hpz : ∀ i, ε ≤ p i z.1) (hC : 1 ≤ C)
    (hpD : ∀ i j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j (fun x ↦ (p i x : ℝ)) z.1‖ ≤ C)
    (hqD : ∀ i j, j ≤ k → ‖iteratedFDeriv ℝ j (fun x ↦ (q i x : ℝ)) z.1‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (realRescale p q) z‖ ≤
      (Θ + k) * (2 ^ k * (k ! : ℝ) ^ 2 * C ^ (k + 1) / ε ^ (k + 1)) := by
  have hgi (i : ι) : ContDiff ℝ k (fun x ↦ (q i x : ℝ) / p i x) :=
    ((contDiff_coe_period (hq i)).of_le hkn).div ((contDiff_coe_period (hp i)).of_le hkn)
      fun x ↦ (p i x).property.ne'
  have hcoe : realRescale p q =
      fun w : E × (ι → ℝ) ↦ (w.1, w.2 * fun i ↦ (q i w.1 : ℝ) / p i w.1) := by
    funext w
    refine Prod.ext (fst_realRescale p q w) (funext fun i ↦ ?_)
    simp only [snd_realRescale, Pi.mul_apply]
    ring
  have hC' : 1 ≤ 2 ^ k * (k ! : ℝ) ^ 2 * C ^ (k + 1) / ε ^ (k + 1) :=
    calc (1 : ℝ) ≤ 2 ^ k * ((k ! : ℝ) ^ 2 * C ^ k / ε ^ (k + 1)) * C :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (one_le_pow₀ one_le_two) (one_le_factorial_sq_mul_pow_div_pow k hε hε₁ hC)) hC
      _ = _ := by ring
  rw [hcoe]
  exact norm_iteratedFDeriv_fst_prodMk_snd_mul_comp_fst_le_of_le (contDiff_pi.2 hgi) hk hz hC'
    fun j hj ↦ norm_iteratedFDeriv_pi_le (zero_le_one.trans hC')
      (fun i ↦ (hgi i).contDiffAt.of_le (by exact_mod_cast hj))
      fun i ↦ norm_iteratedFDeriv_period_div_period_le (hp i) (hq i) hj hkn hε hε₁ (hpz i) hC
        (hpD i) (hqD i)

section BaseChange

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E' → E}

/-- Faà di Bruno's bound for a pulled-back period: if `‖D^i q (f x)‖ ≤ C` for `i ≤ k` and
`‖D^i f x‖ ≤ D^i` for `1 ≤ i ≤ k`, with `0 ≤ C` and `1 ≤ D`, then every derivative of `q ∘ f` of
order at most `k` is bounded by `k! C D^k` at `x`. -/
private theorem norm_iteratedFDeriv_coe_period_comp_le {q : E → PositivePeriod}
    (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n q) (hf : ContDiff ℝ n f) {k : ℕ} (hkn : k ≤ n) {x : E'}
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hqC : ∀ i, i ≤ k → ‖iteratedFDeriv ℝ i (fun y ↦ (q y : ℝ)) (f x)‖ ≤ C)
    (hfD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) {j : ℕ} (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j (fun y ↦ (q (f y) : ℝ)) x‖ ≤ k ! * C * D ^ k := by
  have hjn : (j : ℕ∞ω) ≤ n := (Nat.cast_le.2 hj).trans hkn
  calc ‖iteratedFDeriv ℝ j (fun y ↦ (q (f y) : ℝ)) x‖ ≤ j ! * C * D ^ j :=
        norm_iteratedFDeriv_comp_le (g := fun y ↦ (q y : ℝ)) (contDiff_coe_period hq) hf hjn x
          (fun i hi ↦ hqC i (hi.trans hj)) fun i hi₁ hi ↦ hfD i hi₁ (hi.trans hj)
    _ ≤ k ! * C * D ^ k := by gcongr

/-- **Uniform derivative bounds under base change.** Let the periods `p i` and the map
`f : E' → E` be `C^n`, and `1 ≤ k ≤ n`. At a point `(b', t)` with `|t i| ≤ R` for every `i`,
`ε ≤ p i (f b')` for some `0 < ε ≤ 1`, `‖D^j (p i) (f b')‖ ≤ C` for `j ≤ k` with `1 ≤ C`, and
`‖D^j f b'‖ ≤ D^j` for `1 ≤ j ≤ k` with `1 ≤ D`, the `k`-th iterated derivative of the real
normalization of the pulled-back family, `(b', t) ↦ (b', (t i / p i (f b'))ᵢ)`, has norm at most
`(k!)^2 C'^k (R + 1) / ε^(k+1)` for `C' = k! C D^k`. -/
theorem norm_iteratedFDeriv_realNormalization_comp_le
    (hp : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (p i)) (hf : ContDiff ℝ n f) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {z : E' × (ι → ℝ)} {R ε C D : ℝ} (hz : ‖z.2‖ ≤ R) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hpz : ∀ i, ε ≤ p i (f z.1)) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hpC : ∀ i j, j ≤ k → ‖iteratedFDeriv ℝ j (fun x ↦ (p i x : ℝ)) (f z.1)‖ ≤ C)
    (hfD : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j f z.1‖ ≤ D ^ j) :
    ‖iteratedFDeriv ℝ k (realNormalization (fun i ↦ p i ∘ f) 𝓘(ℝ, E')
        fun i ↦ (hp i).comp hf.contMDiff) z‖ ≤
      (k ! : ℝ) ^ 2 * (k ! * C * D ^ k) ^ k * (R + 1) / ε ^ (k + 1) := by
  have hC' : 1 ≤ (k ! : ℝ) * C * D ^ k :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast k.factorial_pos) hC) (one_le_pow₀ hD)
  exact norm_iteratedFDeriv_realNormalization_le _ _ hk hkn hz hε hε₁ hpz hC' fun i j _ hj ↦
    norm_iteratedFDeriv_coe_period_comp_le (hp i) hf hkn (zero_le_one.trans hC) hD (hpC i) hfD hj

/-- **Uniform derivative bounds for the inverse under base change.** Let the periods `p i` and the
map `f : E' → E` be `C^n`, and `1 ≤ k ≤ n`. At a point `(b', θ)` with `|θ i| ≤ Θ` for every `i`,
`‖D^j (p i) (f b')‖ ≤ C` for `j ≤ k` with `1 ≤ C`, and `‖D^j f b'‖ ≤ D^j` for `1 ≤ j ≤ k` with
`1 ≤ D`, the `k`-th iterated derivative of the inverse real normalization of the pulled-back
family, `(b', θ) ↦ (b', (θ i * p i (f b'))ᵢ)`, has norm at most `(Θ + k) k! C D^k`. -/
theorem norm_iteratedFDeriv_realNormalization_comp_symm_le
    (hp : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (p i)) (hf : ContDiff ℝ n f) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) {z : E' × (ι → ℝ)} {Θ C D : ℝ} (hz : ‖z.2‖ ≤ Θ) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hpC : ∀ i j, j ≤ k → ‖iteratedFDeriv ℝ j (fun x ↦ (p i x : ℝ)) (f z.1)‖ ≤ C)
    (hfD : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j f z.1‖ ≤ D ^ j) :
    ‖iteratedFDeriv ℝ k (realNormalization (fun i ↦ p i ∘ f) 𝓘(ℝ, E')
        fun i ↦ (hp i).comp hf.contMDiff).symm z‖ ≤ (Θ + k) * (k ! * C * D ^ k) := by
  have hC' : 1 ≤ (k ! : ℝ) * C * D ^ k :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast k.factorial_pos) hC) (one_le_pow₀ hD)
  exact norm_iteratedFDeriv_realNormalization_symm_le _ _ hk hkn hz hC' fun i j hj ↦
    norm_iteratedFDeriv_coe_period_comp_le (hp i) hf hkn (zero_le_one.trans hC) hD (hpC i) hfD hj

/-- **Uniform derivative bounds for the real rescaling under base change.** Let the periods `p i`,
`q i` and the map `f : E' → E` be `C^n`, and `1 ≤ k ≤ n`. At a point `(b', t)` with `|t i| ≤ Θ` for
every `i`, `ε ≤ p i (f b')` for some `0 < ε ≤ 1`, `‖D^j (p i) (f b')‖ ≤ C` and
`‖D^j (q i) (f b')‖ ≤ C` for `j ≤ k` with `1 ≤ C`, and `‖D^j f b'‖ ≤ D^j` for `1 ≤ j ≤ k` with
`1 ≤ D`, the `k`-th iterated derivative of the real rescaling of the pulled-back families,
`(b', t) ↦ (b', ((q i (f b') / p i (f b')) t i)ᵢ)`, has norm at most
`(Θ + k) 2^k (k!)^2 C'^(k+1) / ε^(k+1)` for `C' = k! C D^k`. -/
theorem norm_iteratedFDeriv_realRescale_comp_le (q : ι → E → PositivePeriod)
    (hp : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (p i)) (hq : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (q i))
    (hf : ContDiff ℝ n f) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {z : E' × (ι → ℝ)} {Θ ε C D : ℝ}
    (hz : ‖z.2‖ ≤ Θ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hpz : ∀ i, ε ≤ p i (f z.1)) (hC : 1 ≤ C)
    (hD : 1 ≤ D)
    (hpC : ∀ i j, j ≤ k → ‖iteratedFDeriv ℝ j (fun x ↦ (p i x : ℝ)) (f z.1)‖ ≤ C)
    (hqC : ∀ i j, j ≤ k → ‖iteratedFDeriv ℝ j (fun x ↦ (q i x : ℝ)) (f z.1)‖ ≤ C)
    (hfD : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j f z.1‖ ≤ D ^ j) :
    ‖iteratedFDeriv ℝ k (realRescale (fun i ↦ p i ∘ f) (fun i ↦ q i ∘ f)) z‖ ≤
      (Θ + k) * (2 ^ k * (k ! : ℝ) ^ 2 * (k ! * C * D ^ k) ^ (k + 1) / ε ^ (k + 1)) := by
  have hC' : 1 ≤ (k ! : ℝ) * C * D ^ k :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast k.factorial_pos) hC) (one_le_pow₀ hD)
  exact norm_iteratedFDeriv_realRescale_le _ _ (fun i ↦ (hp i).comp hf.contMDiff)
    (fun i ↦ (hq i).comp hf.contMDiff) hk hkn hz hε hε₁ hpz hC'
    (fun i j _ hj ↦ norm_iteratedFDeriv_coe_period_comp_le (hp i) hf hkn (zero_le_one.trans hC) hD
      (hpC i) hfD hj)
    fun i j hj ↦ norm_iteratedFDeriv_coe_period_comp_le (hq i) hf hkn (zero_le_one.trans hC) hD
      (hqC i) hfD hj

end BaseChange

end TorusFamily

end TauCeti
