/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Positivity of a symmetric form with one negative direction under a constraint

Let `B` be a symmetric bilinear form on a vector space `V` over a linearly ordered field, with
radical `LinearMap.ker B`. Suppose that `B` is nonnegative on the `B`-orthogonal complement
`{p | B e p = 0}` of some vector `e`, a hyperplane or all of `V`; so `B` is negative definite on
no plane. Fix `h` and the linear functional `B h`. The sign of `B h h`
decides the sign of `B` on the kernel of `B h`:

* if `B h h < 0`, then `B` is nonnegative on the kernel of `B h`, and vanishes there exactly on
  the radical;
* if `B h h = 0` and `h` is not in the radical, then `B` is nonnegative on the kernel of `B h`,
  and vanishes there exactly on `LinearMap.ker B ⊔ 𝕜 ∙ h`;
* if `B h h > 0` and `B e e < 0`, then `B` is negative somewhere on the kernel of `B h`.

Neither finite dimension nor nondegeneracy is assumed, so the statements apply to the Hessian
form of an action functional on a Sobolev space at a critical point. For the action of a
nonlinear Schrödinger equation at a ground state, `e` is an eigenfunction of the negative
eigenvalue of the linearized operator, the radical is spanned by the derivatives of the ground
state along the translations, and `h` is the derivative of the ground states in the frequency.
The three cases supply the algebraic sign input (nonnegativity, and the exact null directions
under the constraint) used in proofs of the coercivity of the linearized operator under
orthogonality constraints and of the Grillakis–Shatah–Strauss criteria for orbital stability and
instability; the analytic steps of those proofs are not part of this file.

The key step is that a vector `p` of `{p | B e p = 0}` with `B p p ≤ 0` lies in the radical when
`B e e ≠ 0` (`LinearMap.BilinForm.mem_ker_of_apply_eq_zero_of_apply_self_nonpos`): by the
Cauchy–Schwarz inequality for the restriction of `B`, it is orthogonal to `{p | B e p = 0}`, which
spans `V` together with `e`. Any vector `g` with `B g g < 0` can then play the role of `e`, since
`B` is also nonnegative on the orthogonal complement of `g` (the case `B h h < 0` of
`LinearMap.BilinForm.apply_self_nonneg_of_apply_eq_zero`).

## Main results

* `LinearMap.BilinForm.mem_ker_of_apply_eq_zero_of_apply_self_nonpos`: if `B e e ≠ 0`, a vector
  orthogonal to `e` with nonpositive square lies in the radical.
* `LinearMap.BilinForm.apply_self_nonneg_of_apply_eq_zero`: if `B h h ≤ 0` and `h` is not in the
  radical, then `B` is nonnegative on the kernel of `B h`.
* `LinearMap.BilinForm.apply_self_eq_zero_iff_mem_ker_of_apply_self_neg`: if `B h h < 0`, the
  null vectors of `B` in the kernel of `B h` are the radical.
* `LinearMap.BilinForm.apply_self_eq_zero_iff_mem_ker_sup_span_of_apply_self_eq_zero`: if
  `B h h = 0`, they are the radical plus the multiples of `h`.
* `LinearMap.BilinForm.exists_apply_eq_zero_and_apply_self_neg`: if `B h h > 0` and `B` takes a
  negative value, then `B` takes a negative value on the kernel of `B h`.

## References

* M. I. Weinstein, *Modulational stability of ground states of nonlinear Schrödinger equations*,
  SIAM J. Math. Anal. 16 (1985), 472–491, Proposition 2.7 and Lemma E.1.
* M. Grillakis, J. Shatah, W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. 74 (1987), 160–197.
* S.-M. Chang, S. Gustafson, K. Nakanishi, T.-P. Tsai, *Spectra of linearized operators for NLS
  solitary waves*, SIAM J. Math. Anal. 39 (2007), 1070–1111, Lemma 2.2.
-/

public section

namespace LinearMap.BilinForm

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] {B : LinearMap.BilinForm 𝕜 V} {e h f p : V}

/-- **Null vectors orthogonal to `e` lie in the radical.** If a symmetric form `B` is nonnegative
on the orthogonal complement `{q | B e q = 0}` of a vector `e` with `B e e ≠ 0`, then every `p`
in that complement with `B p p ≤ 0` lies in the radical `LinearMap.ker B`. -/
theorem mem_ker_of_apply_eq_zero_of_apply_self_nonpos (hB : B.IsSymm) (he : B e e ≠ 0)
    (hpos : ∀ q, B e q = 0 → 0 ≤ B q q) (hp : B e p = 0) (hpp : B p p ≤ 0) :
    p ∈ LinearMap.ker B := by
  -- On `W = {q | B e q = 0}` the form is positive semidefinite, so `p` is in its radical.
  let W := LinearMap.ker (B e)
  have hW : LinearMap.ker (B e) ≤ LinearMap.ker (B p) := fun q hq ↦ by
    have hp0 : B.restrict W ⟨p, hp⟩ ⟨p, hp⟩ = 0 := le_antisymm hpp (hpos p hp)
    rw [(B.restrict W).apply_apply_same_eq_zero_iff (fun x ↦ hpos x x.property)
      (isSymm_iff.mp (hB.restrict W))] at hp0
    exact congr($(LinearMap.mem_ker.mp hp0) ⟨q, hq⟩)
  -- Every `x` is a multiple of `e` plus an element of `W`, and `B p e = B e p = 0`.
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun x ↦ ?_)
  have hx : x - (B e x / B e e) • e ∈ LinearMap.ker (B e) := by
    simp [he]
  have := LinearMap.mem_ker.mp (hW hx)
  rw [map_sub, map_smul, hB.eq p e, hp, smul_zero, sub_zero] at this
  simpa using this

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- For `f` orthogonal to `h`, the vector `B e f • h - B e h • f` is orthogonal to `e`, and its
square is `B e f ^ 2 * B h h + B e h ^ 2 * B f f`. -/
private theorem apply_smul_sub_smul (hB : B.IsSymm) (hf : B h f = 0) :
    B e (B e f • h - B e h • f) = 0 ∧
      B (B e f • h - B e h • f) (B e f • h - B e h • f) =
        B e f ^ 2 * B h h + B e h ^ 2 * B f f := by
  constructor
  · simp only [map_sub, map_smul, smul_eq_mul]
    ring
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hf,
      hB.eq f h]
    ring

/-- A form that is nonnegative on the orthogonal complement of some vector `e` is nonnegative on
the orthogonal complement of every vector `h` with `B h h < 0`. -/
private theorem apply_self_nonneg_of_apply_self_neg (hB : B.IsSymm)
    (hpos : ∀ q, B e q = 0 → 0 ≤ B q q) (hh : B h h < 0) (hf : B h f = 0) : 0 ≤ B f f := by
  by_contra! hff
  -- `q = B e f • h - B e h • f` is orthogonal to `e`, so `B q q ≥ 0`, while both terms of
  -- `B q q = B e f ^ 2 * B h h + B e h ^ 2 * B f f` are nonpositive. So `B e h = 0`, and then
  -- `B h h ≥ 0`.
  obtain ⟨hq, hqq⟩ := apply_smul_sub_smul (e := e) hB hf
  have h₀ := hpos _ hq
  rw [hqq] at h₀
  have h₁ : B e f ^ 2 * B h h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh.le
  have h₂ : B e h ^ 2 * B f f = 0 :=
    le_antisymm (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hff.le) (by linarith)
  have heh : B e h = 0 := pow_eq_zero_iff two_ne_zero |>.mp
    ((mul_eq_zero.mp h₂).resolve_right hff.ne)
  exact hh.not_ge (hpos h heh)

/-- **Constrained positivity.** Let `B` be symmetric and nonnegative on the orthogonal complement
of some vector `e`. If `B h h ≤ 0` and `h` is not in the radical of `B`, then `B` is nonnegative
on the kernel of `B h`. -/
theorem apply_self_nonneg_of_apply_eq_zero (hB : B.IsSymm) (hpos : ∀ q, B e q = 0 → 0 ≤ B q q)
    (hh : B h h ≤ 0) (hker : h ∉ LinearMap.ker B) (hf : B h f = 0) : 0 ≤ B f f := by
  by_contra! hff
  exact hker (mem_ker_of_apply_eq_zero_of_apply_self_nonpos hB hff.ne
    (fun q hq ↦ apply_self_nonneg_of_apply_self_neg hB hpos hff hq) ((hB.eq f h).trans hf) hh)

/-- **Constrained positivity, negative case.** Let `B` be symmetric and nonnegative on the
orthogonal complement of some vector `e`, and let `B h h < 0`. A vector `f` with `B h f = 0`
satisfies `B f f = 0` exactly when it lies in the radical of `B`. -/
theorem apply_self_eq_zero_iff_mem_ker_of_apply_self_neg (hB : B.IsSymm)
    (hpos : ∀ q, B e q = 0 → 0 ≤ B q q) (hh : B h h < 0) (hf : B h f = 0) :
    B f f = 0 ↔ f ∈ LinearMap.ker B :=
  ⟨fun hff ↦ mem_ker_of_apply_eq_zero_of_apply_self_nonpos hB hh.ne
      (fun q hq ↦ apply_self_nonneg_of_apply_self_neg hB hpos hh hq) hf hff.le,
    fun hfk ↦ by simp [LinearMap.mem_ker.mp hfk]⟩

/-- **Constrained positivity, degenerate case.** Let `B` be symmetric and nonnegative on the
orthogonal complement of some vector `e`, let `B h h = 0`, and let `h` not lie in the radical of
`B`. A vector `f` with `B h f = 0` satisfies `B f f = 0` exactly when it lies in
`LinearMap.ker B ⊔ 𝕜 ∙ h`. -/
theorem apply_self_eq_zero_iff_mem_ker_sup_span_of_apply_self_eq_zero (hB : B.IsSymm)
    (hpos : ∀ q, B e q = 0 → 0 ≤ B q q) (hh : B h h = 0) (hker : h ∉ LinearMap.ker B)
    (hf : B h f = 0) : B f f = 0 ↔ f ∈ LinearMap.ker B ⊔ 𝕜 ∙ h := by
  constructor
  · intro hff
    -- Some `g` has `B g g < 0`: otherwise `B` is positive semidefinite, and the null vector `h`
    -- lies in its radical.
    obtain ⟨g, hg⟩ : ∃ g, B g g < 0 := by
      by_contra! hnn
      exact hker ((B.apply_apply_same_eq_zero_iff hnn (isSymm_iff.mp hB)).mp hh)
    have hposg : ∀ q, B g q = 0 → 0 ≤ B q q := fun q hq ↦
      apply_self_nonneg_of_apply_self_neg hB hpos hg hq
    -- `q = B g f • h - B g h • f` is orthogonal to `g` and null, so it lies in the radical.
    obtain ⟨hq, hqq⟩ := apply_smul_sub_smul (e := g) hB hf
    have hqk := mem_ker_of_apply_eq_zero_of_apply_self_nonpos hB hg.ne hposg hq
      (by rw [hqq, hh, hff]; simp)
    have hgh : B g h ≠ 0 := fun hgh ↦
      hker (mem_ker_of_apply_eq_zero_of_apply_self_nonpos hB hg.ne hposg hgh hh.le)
    have hfq : f = (B g h)⁻¹ • -(B g f • h - B g h • f) + ((B g h)⁻¹ * B g f) • h := by
      rw [smul_neg, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hgh, one_smul]
      abel
    rw [hfq]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.neg_mem _ hqk))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self h))
  · intro hmem
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [LinearMap.mem_ker.mp hz, hB.eq h z, hh]

/-- **Constrained negativity.** If `B` is symmetric, `B e e < 0` and `B h h > 0`, then `B` takes
a negative value on the kernel of `B h`, at `e - (B h e / B h h) • h`. -/
theorem exists_apply_eq_zero_and_apply_self_neg (hB : B.IsSymm) (he : B e e < 0)
    (hh : 0 < B h h) : ∃ f, B h f = 0 ∧ B f f < 0 := by
  refine ⟨e - (B h e / B h h) • h, by simp [hh.ne'], ?_⟩
  have hsq : B (e - (B h e / B h h) • h) (e - (B h e / B h h) • h) =
      B e e - B h e ^ 2 / B h h := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hB.eq e h]
    field_simp
    ring
  rw [hsq]
  linarith [div_nonneg (sq_nonneg (B h e)) hh.le]

end LinearMap.BilinForm
