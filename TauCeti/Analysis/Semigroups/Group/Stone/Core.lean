/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Group.Unitary
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.LinearPMap.EssentiallySelfAdjoint

/-!
# Invariant dense domains are cores of Stone generators

Let `U` be a unitary strongly continuous group on a complex Hilbert space, with self-adjoint Stone
generator `A` (`TauCeti.Semigroups.StronglyContinuousGroup.stoneGenerator`, the limit of
`(U t - 1) / (i t)`). A dense subspace `D` of the domain of `A` that `U` maps into itself is a
core of `A`: the closure of the restriction of `A` to `D` is `A` itself. In particular every
restriction of `A` to such a subspace is essentially self-adjoint.

More generally, if `T ≤ A` is a restriction of `A` to a dense domain invariant under `U`, then the
closure of `T` is `A`. This is the form in which the theorem is applied to a concrete operator,
such as a prequantum operator on compactly supported smooth sections: one identifies the operator
with the Stone generator of a unitary flow on its domain and checks that the flow preserves that
domain.

The proof shows that the deficiency subspaces of `T` vanish. If `v` is orthogonal to the range of
`conj z - T` for a nonreal `z`, then for `x` in the domain of `T` the function
`f t = ⟪v, U t x⟫` satisfies `f' = i (conj z) f` for the right derivative, because `U t x` stays in
the domain of `T` and the right derivative of `t ↦ U t x` is `i A (U t x)`. Hence
`f t = exp (i (conj z) t) f 0`, whose modulus is `exp (t im z) |f 0|`, whereas
`|f t| ≤ ‖v‖ ‖x‖` by unitarity. Letting `t` tend to `±∞` gives `f 0 = ⟪v, x⟫ = 0`, and density
of the domain gives `v = 0`. Von Neumann's criterion
(`LinearPMap.IsFormalAdjoint.isSelfAdjoint_closure_iff`) makes the closure of `T` self-adjoint,
and a self-adjoint operator has no proper self-adjoint extension.

## Main results

In the namespace `TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary`:

* `deficiencySubspace_eq_bot_of_le_stoneGenerator`: a restriction of the Stone generator to a
  dense invariant domain has trivial deficiency subspaces at every nonreal scalar. This holds on
  any complex inner product space; the remaining results use completeness through adjoints.
* `isSelfAdjoint_closure_of_le_stoneGenerator`: such a restriction is essentially self-adjoint.
* `closure_eq_stoneGenerator_of_le`: its closure is the Stone generator.
* `hasCore_stoneGenerator`: a dense invariant subspace of the generator domain is a core of the
  Stone generator.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Section VIII.4, the invariant-domain corollary of Stone's theorem.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Proposition II.1.7, the core statement for general strongly continuous semigroups, proved there
  by a different, integral approximation argument.
-/

public section

noncomputable section

open Filter LinearPMap
open scoped ComplexConjugate InnerProductSpace Topology

namespace TauCeti.Semigroups.StronglyContinuousGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : StronglyContinuousGroup H}

namespace IsUnitary

/-- A bounded continuous solution of the scalar equation `f' = c f` on the real line, with `f'`
the right derivative, vanishes when `re c ≠ 0`: its modulus is `exp (t re c) |f 0|`. -/
private theorem eq_zero_of_hasDerivWithinAt_mul {f : ℝ → ℂ} {c : ℂ} (hc : c.re ≠ 0)
    (hcont : Continuous f) (hf : ∀ t, HasDerivWithinAt f (c * f t) (Set.Ici t) t) {C : ℝ}
    (hC : ∀ t, ‖f t‖ ≤ C) : f 0 = 0 := by
  -- `t ↦ exp (-t c) f t` has right derivative zero, so it is constant.
  set g : ℝ → ℂ := fun t => Complex.exp (-(t : ℂ) * c) * f t with hg
  have hg' (t : ℝ) : HasDerivWithinAt g 0 (Set.Ici t) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(s : ℂ) * c) (-c) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.neg).mul_const c
    convert hlin.cexp.hasDerivWithinAt.mul (hf t) using 1
    ring
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have hle (a b : ℝ) (hab : a ≤ b) : g b = g a :=
    constant_of_has_deriv_right_zero hgc.continuousOn (fun s _ => hg' s) b ⟨hab, le_rfl⟩
  have hconst (t : ℝ) : g t = f 0 := by
    have h0 : g 0 = f 0 := by simp [hg]
    rcases le_total 0 t with ht | ht
    · rw [hle 0 t ht, h0]
    · rw [← hle t 0 ht, h0]
  -- Hence `‖f 0‖ = exp (-t re c) ‖f t‖ ≤ C exp (-s)` with `t = s / re c`.
  have hbound (s : ℝ) : ‖f 0‖ ≤ C * Real.exp (-s) := by
    have h := hconst (s / c.re)
    rw [hg] at h
    simp only at h
    rw [← h, norm_mul, Complex.norm_exp]
    have hre : (-((s / c.re : ℝ) : ℂ) * c).re = -s := by
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      field_simp
    rw [hre, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le
  have hlim : Tendsto (fun s : ℝ => C * Real.exp (-s)) atTop (𝓝 (C * 0)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at hlim
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim hbound)

/-- On the domain of the Stone generator `A`, the real generator of a unitary group is `i A`. -/
private theorem generator_eq_I_smul_stoneGenerator (hU : U.IsUnitary) {x : H}
    (hx : x ∈ U.generator.domain) (hx' : x ∈ (U.stoneGenerator hU).domain) :
    U.generator ⟨x, hx⟩ = Complex.I • U.stoneGenerator hU ⟨x, hx'⟩ := by
  rw [stoneGenerator_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    complexGenerator_apply]

/-- The right derivative of the orbit `s ↦ U s x` at time `t` is the generator at `U t x`, when
`U t x` lies in the generator domain. -/
private theorem hasDerivWithinAt_orbit (U : StronglyContinuousGroup H) {x : H} (t : ℝ)
    (hx : U t x ∈ U.domain) :
    HasDerivWithinAt (fun s : ℝ => U s x)
      (U.generator ⟨U t x, by rw [U.generator_domain]; exact hx⟩) (Set.Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  have hsub : Tendsto (fun s : ℝ => s - t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := ((continuous_sub_right t).tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Ioi t))
      rwa [sub_self] at h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs
  refine ((U.generator_tendsto ⟨U t x, hx⟩).comp hsub).congr fun s => ?_
  rw [Function.comp_apply, slope_def_module, one_div, ← U.map_add_apply, sub_add_cancel]

/-- **A restriction of the Stone generator to a dense invariant domain has trivial deficiency
subspaces.** Let `T ≤ A` be a restriction of the Stone generator `A` of a unitary group `U` to a
dense domain that every `U t` maps into itself. Then for every nonreal `z` the deficiency subspace
`N_z(T)`, the orthogonal complement of the range of `conj z - T`, is zero. The space need not be
complete. -/
theorem deficiencySubspace_eq_bot_of_le_stoneGenerator (hU : U.IsUnitary) {T : H →ₗ.[ℂ] H}
    (hT : T ≤ U.stoneGenerator hU) (hd : Dense (T.domain : Set H))
    (hinv : ∀ t : ℝ, ∀ x ∈ T.domain, U t x ∈ T.domain) {z : ℂ} (hz : z.im ≠ 0) :
    T.deficiencySubspace z = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  -- `v` is an eigenvector of `T†` for `z`, tested against the domain of `T`.
  have hvT (x : T.domain) : ⟪v, T x⟫_ℂ = conj z * ⟪v, (x : H)⟫_ℂ := by
    have h := mem_deficiencySubspace_iff.mp hv x
    rw [inner_sub_right, inner_smul_right, sub_eq_zero] at h
    exact h.symm
  have hdomU (y : T.domain) : (y : H) ∈ U.domain := by
    rw [← U.mem_complexDomain_iff hU, ← stoneGenerator_domain]
    exact hT.1 y.property
  refine hd.eq_zero_of_inner_left ℂ fun x hx => ?_
  -- The function `t ↦ ⟪v, U t x⟫` solves `f' = i (conj z) f`.
  let f : ℝ → ℂ := fun t => ⟪v, U t x⟫_ℂ
  have hf (t : ℝ) : HasDerivWithinAt f (Complex.I * conj z * f t) (Set.Ici t) t := by
    let y : T.domain := ⟨U t x, hinv t x hx⟩
    have hderiv := (hasDerivWithinAt_const t (Set.Ici t) v).inner ℂ
      (hasDerivWithinAt_orbit U t (hdomU y))
    rw [generator_eq_I_smul_stoneGenerator hU _ (hT.1 y.property)] at hderiv
    have hTy : U.stoneGenerator hU ⟨U t x, hT.1 y.property⟩ = T y := (hT.2 rfl).symm
    convert hderiv using 1
    rw [hTy, inner_smul_right, hvT y, inner_zero_left, add_zero, mul_assoc]
  have hre : (Complex.I * conj z).re = z.im := by
    simp
  have hC (t : ℝ) : ‖f t‖ ≤ ‖v‖ * ‖x‖ := by
    calc
      ‖f t‖ ≤ ‖v‖ * ‖U t x‖ := norm_inner_le_norm _ _
      _ = ‖v‖ * ‖x‖ := by rw [hU.norm_map]
  have hfc : Continuous f := continuous_const.inner (U.continuous_orbit x)
  have h0 := eq_zero_of_hasDerivWithinAt_mul (hre ▸ hz) hfc hf hC
  simpa [f] using h0

variable [CompleteSpace H]

/-- **A restriction of the Stone generator to a dense invariant domain is essentially
self-adjoint.** -/
theorem isSelfAdjoint_closure_of_le_stoneGenerator (hU : U.IsUnitary) {T : H →ₗ.[ℂ] H}
    (hT : T ≤ U.stoneGenerator hU) (hd : Dense (T.domain : Set H))
    (hinv : ∀ t : ℝ, ∀ x ∈ T.domain, U t x ∈ T.domain) :
    IsSelfAdjoint T.closure := by
  have hA := U.isSelfAdjoint_stoneGenerator hU
  have hTs : T.IsFormalAdjoint T := fun x y => by
    rw [hT.2 (x := x) (y := ⟨x, hT.1 x.property⟩) rfl,
      hT.2 (x := y) (y := ⟨y, hT.1 y.property⟩) rfl]
    exact hA.isFormalAdjoint ⟨x, hT.1 x.property⟩ ⟨y, hT.1 y.property⟩
  rw [hTs.isSelfAdjoint_closure_iff hd (z := Complex.I) (w := -Complex.I) (by simp) (by simp)]
  exact ⟨hU.deficiencySubspace_eq_bot_of_le_stoneGenerator hT hd hinv (by simp),
    hU.deficiencySubspace_eq_bot_of_le_stoneGenerator hT hd hinv (by simp)⟩

/-- **The invariant-domain core theorem.** If `T ≤ A` is a restriction of the Stone generator `A`
of a unitary group `U` to a dense domain that every `U t` maps into itself, then the closure of
`T` is `A`. -/
theorem closure_eq_stoneGenerator_of_le (hU : U.IsUnitary) {T : H →ₗ.[ℂ] H}
    (hT : T ≤ U.stoneGenerator hU) (hd : Dense (T.domain : Set H))
    (hinv : ∀ t : ℝ, ∀ x ∈ T.domain, U t x ∈ T.domain) :
    T.closure = U.stoneGenerator hU :=
  (eq_closure_of_le_of_isSelfAdjoint (hU.isSelfAdjoint_closure_of_le_stoneGenerator hT hd hinv)
    hT (U.isSelfAdjoint_stoneGenerator hU)).symm

/-- **Dense invariant subspaces are cores of the Stone generator.** A dense subspace `D` of the
domain of the Stone generator `A` of a unitary group `U`, mapped into itself by every `U t`, is a
core of `A`: the closure of the restriction of `A` to `D` is `A`. -/
theorem hasCore_stoneGenerator (hU : U.IsUnitary) {D : Submodule ℂ H}
    (hD : D ≤ (U.stoneGenerator hU).domain) (hd : Dense (D : Set H))
    (hinv : ∀ t : ℝ, ∀ x ∈ D, U t x ∈ D) : (U.stoneGenerator hU).HasCore D := by
  have hdom : ((U.stoneGenerator hU).domRestrict D).domain = D := by
    rw [domRestrict_domain, inf_eq_left.mpr hD]
  refine ⟨hD, hU.closure_eq_stoneGenerator_of_le domRestrict_le (by rwa [hdom])
    fun t x hx => ?_⟩
  rw [hdom] at hx ⊢
  exact hinv t x hx

end IsUnitary

end TauCeti.Semigroups.StronglyContinuousGroup
