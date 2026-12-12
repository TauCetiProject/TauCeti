/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Group.Unitary
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.LinearPMap.EssentiallySelfAdjoint
import TauCeti.Analysis.ODE.ScalarLinear.Vanishing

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
  have hf (t : ℝ) : HasDerivWithinAt f ((Complex.I * conj z) • f t) (Set.Ici t) t := by
    let y : T.domain := ⟨U t x, hinv t x hx⟩
    have hderiv := (hasDerivWithinAt_const t (Set.Ici t) v).inner ℂ
      (U.hasDerivWithinAt_Ici t (hdomU y))
    rw [U.generator_apply_eq_I_smul_stoneGenerator hU _ (hT.1 y.property)] at hderiv
    have hTy : U.stoneGenerator hU ⟨U t x, hT.1 y.property⟩ = T y :=
      (apply_comp_inclusion hT y).symm
    convert hderiv using 1
    rw [hTy, inner_smul_right, hvT y, inner_zero_left, add_zero, smul_eq_mul, mul_assoc]
  have hre : (Complex.I * conj z).re = z.im := by
    simp
  have hC (t : ℝ) : ‖f t‖ ≤ ‖v‖ * ‖x‖ := by
    calc
      ‖f t‖ ≤ ‖v‖ * ‖U t x‖ := norm_inner_le_norm _ _
      _ = ‖v‖ * ‖x‖ := by rw [hU.norm_map]
  have hfc : Continuous f := continuous_const.inner (U.continuous_orbit x)
  simpa [f] using congrFun (eq_zero_of_hasDerivWithinAt_Ici_of_bounded (hre ▸ hz) hfc hf hC) 0

variable [CompleteSpace H]

/-- **A restriction of the Stone generator to a dense invariant domain is essentially
self-adjoint.** -/
theorem isSelfAdjoint_closure_of_le_stoneGenerator (hU : U.IsUnitary) {T : H →ₗ.[ℂ] H}
    (hT : T ≤ U.stoneGenerator hU) (hd : Dense (T.domain : Set H))
    (hinv : ∀ t : ℝ, ∀ x ∈ T.domain, U t x ∈ T.domain) :
    IsSelfAdjoint T.closure := by
  have hA := U.isSelfAdjoint_stoneGenerator hU
  have hTs : T.IsFormalAdjoint T := hA.isFormalAdjoint.mono hT hT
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
