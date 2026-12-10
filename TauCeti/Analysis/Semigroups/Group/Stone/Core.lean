/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.Analysis.Semigroups.Group.Unitary
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal

/-!
# Invariant dense subspaces are cores of the Stone generator

Let `U` be a unitary strongly continuous group on a complex Hilbert space `H`, with self-adjoint
Stone generator `A`, normalized so that `d/dt U t x = i A (U t x)`. If a dense subspace `D` of
the domain of `A` is invariant under `U t` for every `t ≥ 0`, then `D` is a core of `A`: the
restriction of `A` to `D` is essentially self-adjoint, and its closure is `A`
(`TauCeti.Semigroups.StronglyContinuousGroup.stoneGenerator_hasCore`). This is how a concrete
symmetric operator, given on a convenient invariant domain such as compactly supported smooth
functions transported by a complete flow, is identified with the generator of a unitary group.

The proof goes through the deficiency subspaces of the restriction `S = A|_D`. Let `y ∈ N_i(S)`,
so that `⟪y, A x⟫ = -i ⟪y, x⟫` for every `x ∈ D`. For `x ∈ D` the forward orbit `U t x`,
`t ≥ 0`, stays in `D`, so the scalar function `f t = ⟪y, U t x⟫` satisfies `f' = f` on
`[0, ∞)`. Hence `f t = exp t f 0`, while unitarity bounds `‖f t‖` by `‖y‖ ‖x‖`; so
`f 0 = ⟪y, x⟫ = 0`. As `D` is dense, `y = 0`. Since `S ≤ A` with `A` self-adjoint, this one
vanishing deficiency subspace already gives `S† = A`
(`IsSelfAdjoint.adjoint_eq_of_le_of_deficiencySubspace_eq_bot`), hence `closure S = S†† = A`,
and every deficiency subspace `N_c(S) = ker (A - c)` at a nonreal `c` vanishes.

## Main results

* `TauCeti.Semigroups.StronglyContinuousGroup.adjoint_domRestrict_stoneGenerator`: the adjoint of
  the restriction of the Stone generator to a dense forward-invariant subspace of its domain is
  the Stone generator.
* `TauCeti.Semigroups.StronglyContinuousGroup.deficiencySubspace_domRestrict_stoneGenerator_eq_bot`:
  every deficiency subspace at a nonreal point of that restriction vanishes.
* `TauCeti.Semigroups.StronglyContinuousGroup.stoneGenerator_hasCore`: a dense forward-invariant
  subspace of the domain is a core of the Stone generator.
* `TauCeti.Semigroups.StronglyContinuousGroup.isSelfAdjoint_closure_domRestrict_stoneGenerator`:
  the restriction of the Stone generator to such a subspace is essentially self-adjoint.

## References

* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised
  edition, Academic Press (1980), Theorem VIII.10 and Theorem VIII.11. There `D` is assumed
  invariant under the whole group; the deficiency argument at `i` uses only `t ≥ 0`.
-/

public section

noncomputable section

open Filter
open scoped InnerProductSpace ComplexConjugate LinearPMap

namespace TauCeti.Semigroups

namespace StronglyContinuousGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : StronglyContinuousGroup H) (hU : U.IsUnitary)

omit [CompleteSpace H] in
/-- On the generator domain, the real generator of a unitary group is `i` times its Stone
generator. -/
private theorem generator_eq_I_smul_stoneGenerator (x : H) (hx : x ∈ U.domain) :
    U.generator ⟨x, by rw [U.generator_domain]; exact hx⟩ =
      Complex.I • U.stoneGenerator hU
        ⟨x, by rw [U.stoneGenerator_domain, U.mem_complexDomain_iff]; exact hx⟩ := by
  rw [U.stoneGenerator_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    U.complexGenerator_apply]

/-- **The scalar orbit of an eigen-relation.** Let `c` have positive imaginary part and let `y`
satisfy `⟪y, A z⟫ = conj c ⟪y, z⟫` for every `z = U t x` with `t ≥ 0`, where `A` is the Stone
generator. Then `y` is orthogonal to `x`: the pairing `f t = ⟪y, U t x⟫` solves `f' = i conj c f`
for `t ≥ 0`, so `‖f t‖ = exp (t im c) ‖f 0‖` grows unless `f 0 = 0`, while unitarity keeps it
bounded. -/
private theorem inner_eq_zero_of_inner_stoneGenerator_eq {c : ℂ} (hc : 0 < c.im) {x y : H}
    (hx : x ∈ U.domain)
    (hrel : ∀ t, 0 ≤ t → ⟪y, U.stoneGenerator hU ⟨U t x, by
        rw [U.stoneGenerator_domain, U.mem_complexDomain_iff]
        exact U.map_mem_domain ⟨x, hx⟩ t⟩⟫_ℂ = conj c * ⟪y, U t x⟫_ℂ) :
    ⟪y, x⟫_ℂ = 0 := by
  set k : ℂ := Complex.I * conj c with hk
  set f : ℝ → ℂ := fun t => ⟪y, U t x⟫_ℂ with hf
  -- The pairing solves `f' = k f` for `t ≥ 0`, because the forward orbit satisfies `hrel`.
  have hderiv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (k * f t) t := by
    have h := (hasDerivAt_const t y).inner ℂ (U.hasDerivAt ⟨x, hx⟩ t)
    simp only [inner_zero_left, add_zero] at h
    convert h using 1
    rw [← U.generator_map ⟨x, hx⟩ t, U.generator_eq_I_smul_stoneGenerator hU _
      (U.map_mem_domain ⟨x, hx⟩ t), inner_smul_right, hrel t ht, hk, mul_assoc]
  -- Hence `g t = exp (-k t) f t` is constant on `[0, ∞)`, and `f t = exp (k t) f 0` there.
  set g : ℝ → ℂ := fun s => Complex.exp (-(k * s)) * f s with hg_def
  have hg (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g 0 t := by
    have he : HasDerivAt (fun s : ℝ => Complex.exp (-(k * s)))
        (Complex.exp (-(k * t)) * -(k * 1)) t :=
      (((hasDerivAt_id t).ofReal_comp.const_mul k).neg).cexp
    convert he.mul (hderiv t ht) using 1
    ring
  have hexp (t : ℝ) (ht : 0 ≤ t) : f t = Complex.exp (k * t) * f 0 := by
    have h := constant_of_has_deriv_right_zero
      (fun s hs => (hg s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hg s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    simp only [hg_def, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at h
    rw [← h, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  -- The growth rate is `im c`, while unitarity bounds `‖f t‖` by `‖y‖ ‖x‖`.
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖f 0‖ * Real.exp (c.im * t) ≤ ‖y‖ * ‖x‖ := by
    have hre : (k * t).re = c.im * t := by
      simp [hk, Complex.mul_re]
    calc ‖f 0‖ * Real.exp (c.im * t) = ‖f t‖ := by
          rw [hexp t ht, norm_mul, Complex.norm_exp, hre, mul_comm]
      _ ≤ ‖y‖ * ‖U t x‖ := norm_inner_le_norm _ _
      _ = ‖y‖ * ‖x‖ := by rw [hU.norm_map]
  by_contra h0
  have hpos : 0 < ‖f 0‖ := by
    simpa [hf, U.map_zero_apply] using h0
  obtain ⟨s, hs, hs0⟩ := (((Real.tendsto_exp_atTop.const_mul_atTop hpos).eventually_gt_atTop
    (‖y‖ * ‖x‖)).and (eventually_ge_atTop 0)).exists
  have h := hbound (s / c.im) (div_nonneg hs0 hc.le)
  rw [mul_div_cancel₀ s hc.ne'] at h
  exact (lt_of_lt_of_le hs h).false

variable {U hU} {D : Submodule ℂ H}

omit [CompleteSpace H] in
/-- The restriction of the Stone generator to a dense subspace of its domain is densely
defined. -/
private theorem dense_domRestrict_stoneGenerator_domain (hDA : D ≤ U.complexDomain hU)
    (hD : Dense (D : Set H)) :
    Dense (((U.stoneGenerator hU).domRestrict D).domain : Set H) := by
  rwa [LinearPMap.domRestrict_domain, U.stoneGenerator_domain, inf_eq_left.mpr hDA]

/-- The deficiency subspace `N_c(A|_D)` vanishes for `im c > 0` when `D` is a dense subspace of
the domain of the Stone generator `A`, invariant under `U t` for `t ≥ 0`. -/
private theorem deficiencySubspace_domRestrict_stoneGenerator_eq_bot_of_im_pos
    (hDA : D ≤ U.complexDomain hU) (hD : Dense (D : Set H))
    (hUD : ∀ t, 0 ≤ t → ∀ x ∈ D, U t x ∈ D) {c : ℂ} (hc : 0 < c.im) :
    ((U.stoneGenerator hU).domRestrict D).deficiencySubspace c = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [LinearPMap.mem_deficiencySubspace_iff] at hy
  refine hD.eq_zero_of_inner_left ℂ fun x hx => ?_
  have hxU : x ∈ U.domain := (U.mem_complexDomain_iff hU x).mp (hDA hx)
  refine U.inner_eq_zero_of_inner_stoneGenerator_eq hU hc hxU fun t ht => ?_
  have hxt : U t x ∈ D := hUD t ht x hx
  have hxA : U t x ∈ (U.stoneGenerator hU).domain := by
    rw [U.stoneGenerator_domain]
    exact hDA hxt
  have happ : (U.stoneGenerator hU).domRestrict D ⟨U t x, hxt, hxA⟩ =
      U.stoneGenerator hU ⟨U t x, hxA⟩ :=
    LinearPMap.domRestrict_apply rfl
  have h := hy ⟨U t x, hxt, hxA⟩
  rw [happ, inner_sub_right, inner_smul_right, sub_eq_zero] at h
  exact h.symm

/-- **The adjoint of the Stone generator on an invariant core.** Let `D` be a dense subspace of
the domain of the Stone generator `A` of a unitary group, invariant under `U t` for `t ≥ 0`. Then
the restriction of `A` to `D` has adjoint `A`. -/
theorem adjoint_domRestrict_stoneGenerator (hDA : D ≤ U.complexDomain hU)
    (hD : Dense (D : Set H)) (hUD : ∀ t, 0 ≤ t → ∀ x ∈ D, U t x ∈ D) :
    ((U.stoneGenerator hU).domRestrict D)† = U.stoneGenerator hU :=
  (U.isSelfAdjoint_stoneGenerator hU).adjoint_eq_of_le_of_deficiencySubspace_eq_bot
    LinearPMap.domRestrict_le (dense_domRestrict_stoneGenerator_domain hDA hD)
    (c := Complex.I) (by simp)
    (deficiencySubspace_domRestrict_stoneGenerator_eq_bot_of_im_pos hDA hD hUD (by simp))

/-- **Deficiency subspaces of an invariant core vanish.** Let `D` be a dense subspace of the
domain of the Stone generator `A` of a unitary group, invariant under `U t` for `t ≥ 0`. Then for
every nonreal `c` the deficiency subspace `N_c(A|_D) = ker ((A|_D)† - c)` is zero. -/
theorem deficiencySubspace_domRestrict_stoneGenerator_eq_bot (hDA : D ≤ U.complexDomain hU)
    (hD : Dense (D : Set H)) (hUD : ∀ t, 0 ≤ t → ∀ x ∈ D, U t x ∈ D) {c : ℂ} (hc : c.im ≠ 0) :
    ((U.stoneGenerator hU).domRestrict D).deficiencySubspace c = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [LinearPMap.mem_deficiencySubspace_iff_adjoint
    (dense_domRestrict_stoneGenerator_domain hDA hD), adjoint_domRestrict_stoneGenerator hDA hD hUD]
    at hy
  obtain ⟨hy, hAy⟩ := hy
  exact (U.isSelfAdjoint_stoneGenerator hU).isFormalAdjoint.eq_zero_of_apply_eq_smul
    (x := ⟨y, hy⟩) (by simpa using hc) hAy

/-- **Invariant dense subspaces are cores of the Stone generator.** If `D` is a dense subspace of
the domain of the Stone generator `A` of a unitary group, invariant under `U t` for `t ≥ 0`, then
`D` is a core of `A`: the closure of the restriction of `A` to `D` is `A`. -/
theorem stoneGenerator_hasCore (hDA : D ≤ U.complexDomain hU)
    (hD : Dense (D : Set H)) (hUD : ∀ t, 0 ≤ t → ∀ x ∈ D, U t x ∈ D) :
    (U.stoneGenerator hU).HasCore D :=
  ⟨by rwa [U.stoneGenerator_domain],
    (U.isSelfAdjoint_stoneGenerator hU).closure_eq_of_le_of_deficiencySubspace_eq_bot
      LinearPMap.domRestrict_le (dense_domRestrict_stoneGenerator_domain hDA hD)
      (c := Complex.I) (by simp)
      (deficiencySubspace_domRestrict_stoneGenerator_eq_bot_of_im_pos hDA hD hUD (by simp))⟩

/-- **Essential self-adjointness on an invariant core.** The restriction of the Stone generator of
a unitary group to a dense subspace of its domain, invariant under `U t` for `t ≥ 0`, is
essentially self-adjoint: its closure is self-adjoint. -/
theorem isSelfAdjoint_closure_domRestrict_stoneGenerator (hDA : D ≤ U.complexDomain hU)
    (hD : Dense (D : Set H)) (hUD : ∀ t, 0 ≤ t → ∀ x ∈ D, U t x ∈ D) :
    IsSelfAdjoint ((U.stoneGenerator hU).domRestrict D).closure := by
  rw [(stoneGenerator_hasCore hDA hD hUD).closure_eq]
  exact U.isSelfAdjoint_stoneGenerator hU

end StronglyContinuousGroup

end TauCeti.Semigroups

end
