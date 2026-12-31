/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Resolvents of a symmetric operator from the resolvents of its square

Let `A` be a symmetric partial linear map on an inner product space and let `Q` be its square:
`Q` is defined on the domain `D(A²)` of the vectors `x ∈ D(A)` with `A x ∈ D(A)`, and
`Q x = A (A x)` there. If `t ^ 2` lies in the resolvent set of `Q`, then `t` lies in the resolvent
set of `A`, by the factorization `t ^ 2 - A² = (t - A) (t + A)`:
`R(t, A) = (t + A) R(t ^ 2, Q)`, that is
`R(t, A) y = t • R(t ^ 2, Q) y + A (R(t ^ 2, Q) y)`
(`LinearPMap.IsFormalAdjoint.resolvent_apply_of_sq_mem_continuousResolventSet`).

The second summand is bounded because `A` is symmetric: for `v = R(t ^ 2, Q) y`,
`‖A v‖ ^ 2 = re ⟪v, A (A v)⟫ = re ⟪v, t ^ 2 • v - y⟫ ≤ ‖v‖ ‖t ^ 2 • v - y‖`
(`LinearPMap.IsFormalAdjoint.norm_apply_sq_le`).
The same inequality is an interpolation estimate between the compact operator `R(t ^ 2, Q)` and the
bounded operator `t ^ 2 • R(t ^ 2, Q) - 1`. So when `Q` has compact resolvent on a Hilbert space,
so has `A` (`LinearPMap.IsFormalAdjoint.hasCompactResolvent_of_hasCompactResolvent_sq`): the
spectrum of `Q` is countable, so a suitable point `t ^ 2` with `t` real always exists.

This is how the compactness of the resolvent passes from a tensor sum `S² ⊗ 1 + 1 ⊗ T²`, a diagonal
operator in a product basis, to the graded tensor sum `S ⊗ 1 + Γ ⊗ T` whose square it is.

## Main results

* `LinearPMap.IsFormalAdjoint.mem_continuousResolventSet_of_sq_mem_continuousResolventSet`: `t` is a
  resolvent point of `A` when `t ^ 2` is a resolvent point of `A²`.
* `LinearPMap.IsFormalAdjoint.resolvent_apply_of_sq_mem_continuousResolventSet`: the formula
  `R(t, A) = (t + A) R(t ^ 2, A²)`.
* `LinearPMap.IsFormalAdjoint.hasCompactResolvent_of_hasCompactResolvent_sq`: `A` has compact
  resolvent when `A²` has.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Chapter III, §6.8 (compact resolvents).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.14.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap.IsFormalAdjoint

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {A Q : H →ₗ.[𝕜] H} {t : 𝕜}

/-- The resolvent of `A²` at `t ^ 2` takes values in the domain of `A²`. -/
private theorem resolvent_mem_domainPow_two (hQ : A.domainPow 2 = Q.domain)
    (t : 𝕜) (y : H) : Q.resolvent (t ^ 2) y ∈ A.domainPow 2 :=
  hQ.ge (Q.resolvent_mem_domain (t ^ 2) y)

/-- `A (R(t ^ 2, A²) y)` lies in the domain of `A`. -/
private theorem applyResolvent_mem_domain (hQ : A.domainPow 2 = Q.domain) (t : 𝕜) (y : H) :
    compResolvent (V := A) (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2) y ∈ A.domain := by
  rw [compResolvent_apply]
  exact A.domainPow_succ_le_domain 0 (apply_mem_domainPow (resolvent_mem_domainPow_two hQ t y))

variable (hA : A.IsFormalAdjoint A) (hQ : A.domainPow 2 = Q.domain)
  (hAQ : ∀ x (hx : x ∈ A.domainPow 2),
    A ⟨A ⟨x, A.domainPow_succ_le_domain 1 hx⟩,
      A.domainPow_succ_le_domain 0 (apply_mem_domainPow hx)⟩ = Q ⟨x, hQ.le hx⟩)
  (hz : t ^ 2 ∈ Q.continuousResolventSet)

include hAQ hz in
/-- `A (A (R(t ^ 2, A²) y)) = t ^ 2 • R(t ^ 2, A²) y - y`. -/
private theorem apply_applyResolvent (y : H) :
    A ⟨compResolvent (V := A) (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2) y,
      applyResolvent_mem_domain hQ t y⟩ =
      t ^ 2 • Q.resolvent (t ^ 2) y - y := by
  have heq : (⟨compResolvent (V := A) (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2) y,
      applyResolvent_mem_domain hQ t y⟩ : A.domain) =
      ⟨A ⟨Q.resolvent (t ^ 2) y, A.domainPow_succ_le_domain 1 (resolvent_mem_domainPow_two hQ t y)⟩,
        A.domainPow_succ_le_domain 0 (apply_mem_domainPow (resolvent_mem_domainPow_two hQ t y))⟩ :=
    Subtype.ext (compResolvent_apply _ _ y)
  rw [heq, ← apply_resolvent hz y]
  exact hAQ _ (resolvent_mem_domainPow_two hQ t y)

include hA hAQ in
/-- The interpolation inequality at `v = R(t ^ 2, A²) y`:
`‖A v‖ ^ 2 = re ⟪v, A (A v)⟫ ≤ ‖v‖ ‖t ^ 2 • v - y‖`. -/
private theorem norm_applyResolvent_sq_le (t : 𝕜) (y : H) :
    ‖compResolvent (V := A) (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2) y‖ ^ 2 ≤
      ‖Q.resolvent (t ^ 2) y‖ * ‖t ^ 2 • Q.resolvent (t ^ 2) y - y‖ := by
  by_cases hz : t ^ 2 ∈ Q.continuousResolventSet
  · have hmem :=
      A.domainPow_succ_le_domain 0 (apply_mem_domainPow (resolvent_mem_domainPow_two hQ t y))
    have h1 := hA.norm_apply_sq_le
      ⟨_, A.domainPow_succ_le_domain 1 (resolvent_mem_domainPow_two hQ t y)⟩ hmem
    rw [hAQ _ (resolvent_mem_domainPow_two hQ t y), apply_resolvent hz y] at h1
    simpa only [compResolvent_apply] using h1
  · rw [compResolvent_of_notMem_continuousResolventSet _ hz, LinearMap.zero_apply, norm_zero, sq,
      mul_zero]
    positivity

include hA hAQ in
/-- The interpolation inequality in square-root form:
`‖A v‖ ≤ √(‖v‖ ‖t ^ 2 • v - y‖)` for `v = R(t ^ 2, A²) y`. -/
private theorem norm_applyResolvent_le_sqrt (t : 𝕜) (y : H) :
    ‖compResolvent (V := A) (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2) y‖ ≤
      √(‖Q.resolvent (t ^ 2) y‖ * ‖t ^ 2 • Q.resolvent (t ^ 2) y - y‖) :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (norm_applyResolvent_sq_le hA hQ hAQ t y)

include hA hAQ in
/-- The bound `‖A (R(t ^ 2, A²) y)‖ ≤ C ‖y‖`. -/
private theorem exists_norm_applyResolvent_le (t : 𝕜) :
    ∃ C, ∀ y,
      ‖compResolvent (V := A) (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2) y‖ ≤
        C * ‖y‖ := by
  set R := Q.resolvent (t ^ 2)
  refine ⟨√(‖R‖ * ‖t ^ 2 • R - 1‖), fun y ↦ ?_⟩
  have hR := R.le_opNorm y
  have hR' : ‖t ^ 2 • R y - y‖ ≤ ‖t ^ 2 • R - 1‖ * ‖y‖ := by
    simpa using (t ^ 2 • R - 1).le_opNorm y
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul (by positivity)]
  refine (norm_applyResolvent_le_sqrt hA hQ hAQ t y).trans (Real.sqrt_le_sqrt ?_)
  calc ‖R y‖ * ‖t ^ 2 • R y - y‖ ≤ (‖R‖ * ‖y‖) * (‖t ^ 2 • R - 1‖ * ‖y‖) := by gcongr
    _ = ‖R‖ * ‖t ^ 2 • R - 1‖ * ‖y‖ ^ 2 := by ring

/-- `y ↦ A (R(t ^ 2, A²) y)` as a continuous linear map. -/
private def applyResolventCLM (t : 𝕜) : H →L[𝕜] H :=
  LinearMap.mkContinuousOfExistsBound
    (compResolvent (V := A) (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2))
    (exists_norm_applyResolvent_le hA hQ hAQ t)

private theorem applyResolventCLM_apply (t : 𝕜) (y : H) :
    applyResolventCLM hA hQ hAQ t y =
      compResolvent (V := A) (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2) y :=
  LinearMap.mkContinuousOfExistsBound_apply _ _ y

private theorem coe_applyResolventCLM (t : 𝕜) :
    ⇑(applyResolventCLM hA hQ hAQ t) =
      compResolvent (V := A) (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2) :=
  funext (applyResolventCLM_apply hA hQ hAQ t)

include hAQ hz in
/-- `t ^ 2 - A² = (t - A) (t + A)` leaves no kernel to `t - A`: if `A x = t • x`, then
`A (A x) = t ^ 2 • x`, so `x = 0`. -/
private theorem eq_zero_of_smul_sub_apply_eq_zero (x : A.domain) (hx : t • (x : H) - A x = 0) :
    x = 0 := by
  have hAx : A x = t • (x : H) := (sub_eq_zero.1 hx).symm
  have hAx' : A x ∈ A.domain := hAx ▸ A.domain.smul_mem t x.property
  have h2 : (x : H) ∈ A.domainPow 2 :=
    mem_domainPow_succ.2 ⟨x.property, by rwa [domainPow_one]⟩
  have hQx : Q ⟨x, hQ.le h2⟩ = t ^ 2 • (x : H) := by
    rw [← hAQ x h2]
    have : (⟨A ⟨x, A.domainPow_succ_le_domain 1 h2⟩,
        A.domainPow_succ_le_domain 0 (apply_mem_domainPow h2)⟩ : A.domain) = t • x :=
      Subtype.ext hAx
    rw [this, LinearPMap.map_smul, hAx, smul_smul, sq]
  have := congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hz ⟨x, hQ.le h2⟩ hQx)
  ext
  exact this

include hA hAQ hz in
/-- **`R(t, A) = (t + A) R(t ^ 2, A²)`.** -/
private theorem isResolventAt :
    IsResolventAt A t (t • Q.resolvent (t ^ 2) + applyResolventCLM hA hQ hAQ t) := by
  set R := Q.resolvent (t ^ 2)
  have hmem (y : H) : (t • R + applyResolventCLM hA hQ hAQ t) y ∈ A.domain := by
    rw [_root_.add_apply, _root_.smul_apply, applyResolventCLM_apply]
    exact A.domain.add_mem (A.domain.smul_mem t
      (A.domainPow_succ_le_domain 1 (resolvent_mem_domainPow_two hQ t y)))
      (applyResolvent_mem_domain hQ t y)
  have hright (y : H) :
      t • (t • R + applyResolventCLM hA hQ hAQ t) y - A ⟨_, hmem y⟩ = y := by
    have hsplit : (⟨_, hmem y⟩ : A.domain) =
        t • ⟨R y, A.domainPow_succ_le_domain 1 (resolvent_mem_domainPow_two hQ t y)⟩ +
          ⟨compResolvent (V := A) (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2) y,
            applyResolvent_mem_domain hQ t y⟩ :=
      Subtype.ext <| by simp [applyResolventCLM_apply]
    rw [hsplit, LinearPMap.map_add, LinearPMap.map_smul,
      ← compResolvent_apply (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2),
      apply_applyResolvent hQ hAQ hz]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      applyResolventCLM_apply]
    module
  refine ⟨hmem, hright, fun x ↦ ?_⟩
  set y := t • (x : H) - A x
  -- `R(t, A) y - x` lies in the kernel of `t - A`.
  have h0 := eq_zero_of_smul_sub_apply_eq_zero hQ hAQ hz (⟨_, hmem y⟩ - x) <| by
    rw [LinearPMap.map_sub, Submodule.coe_sub]
    calc _ = (t • (t • R + applyResolventCLM hA hQ hAQ t) y - A ⟨_, hmem y⟩) - y := by
          simp only [y]
          module
      _ = 0 := by rw [hright, sub_self]
  exact sub_eq_zero.1 (congrArg Subtype.val h0)

include hA hAQ hz in
/-- **A resolvent point of `A²` gives a resolvent point of `A`.** If `A` is symmetric and
`t ^ 2` lies in the resolvent set of its square `A²`, then `t` lies in the resolvent set of `A`. -/
theorem mem_continuousResolventSet_of_sq_mem_continuousResolventSet :
    t ∈ A.continuousResolventSet :=
  (isResolventAt hA hQ hAQ hz).mem_continuousResolventSet

include hA hAQ hz in
/-- **`R(t, A) = (t + A) R(t ^ 2, A²)`.** For a symmetric `A` and a resolvent point `t ^ 2` of its
square `A²`, `R(t, A) y = t • R(t ^ 2, A²) y + A (R(t ^ 2, A²) y)`. -/
theorem resolvent_apply_of_sq_mem_continuousResolventSet (y : H) :
    A.resolvent t y = t • Q.resolvent (t ^ 2) y +
      A ⟨Q.resolvent (t ^ 2) y,
        A.domainPow_succ_le_domain 1 (hQ.ge (Q.resolvent_mem_domain (t ^ 2) y))⟩ := by
  rw [resolvent_eq_of_isResolventAt (isResolventAt hA hQ hAQ hz), FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, applyResolventCLM_apply, compResolvent_apply]

/-- When `A²` has compact resolvent, the operator `t • R(t ^ 2, A²) + A R(t ^ 2, A²)` is compact.
The second summand is compact by interpolation between the compact operator `R(t ^ 2, A²)` and the
bounded operator `t ^ 2 • R(t ^ 2, A²) - 1`. -/
private theorem isCompactOperator_smul_resolvent_add_applyResolventCLM [CompleteSpace H]
    (hQc : Q.HasCompactResolvent) (t : 𝕜) :
    IsCompactOperator (t • Q.resolvent (t ^ 2) + applyResolventCLM hA hQ hAQ t) := by
  set R := Q.resolvent (t ^ 2)
  have hRc : IsCompactOperator R := hQc.isCompactOperator_resolvent (t ^ 2)
  have hK : IsCompactOperator
      (compResolvent (V := A) (hQ.ge.trans (A.domainPow_succ_le_domain 1)) (t ^ 2)) := by
    refine hRc.of_norm_le_mul_rpow_mul_rpow (T₀ := (R : H →ₗ[𝕜] H)) (t ^ 2 • R - 1)
      (C := 1) (θ := 1 / 2) (by norm_num) (by norm_num) fun y ↦ ?_
    have h := norm_applyResolvent_le_sqrt hA hQ hAQ t y
    rw [compResolvent_apply, Real.sqrt_eq_rpow,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h
    norm_num [R, h]
  rw [FunLike.coe_add, FunLike.coe_smul, coe_applyResolventCLM]
  exact (hRc.smul t).add hK

include hA hAQ in
/-- **Compact resolvent of a symmetric operator from that of its square.** If `A` is symmetric on a
Hilbert space and its square `A²` has compact resolvent, then `A` has compact resolvent. -/
theorem hasCompactResolvent_of_hasCompactResolvent_sq [CompleteSpace H]
    (hQc : Q.HasCompactResolvent) : A.HasCompactResolvent := by
  obtain ⟨s, hs, hsQ⟩ : ∃ s ∈ Set.Ioo (0 : ℝ) 1, (s : 𝕜) ∉ Q.spectrum := by
    by_contra! h
    have hc := (hQc.countable_spectrum.preimage RCLike.ofReal_injective).mono
      (s₁ := Set.Ioo (0 : ℝ) 1) fun s hs ↦ h s hs
    exact absurd (Cardinal.Real.Ioo_countable_iff.1 hc) (by norm_num)
  have hz : ((√s : ℝ) : 𝕜) ^ 2 ∈ Q.continuousResolventSet := by
    rw [← RCLike.ofReal_pow, Real.sq_sqrt hs.1.le]
    exact not_not.1 fun h ↦ hsQ ((mem_spectrum_iff Q _).2 h)
  refine HasCompactResolvent.of_isCompactOperator_resolvent
    (mem_continuousResolventSet_of_sq_mem_continuousResolventSet hA hQ hAQ hz) ?_
  rw [resolvent_eq_of_isResolventAt (isResolventAt hA hQ hAQ hz)]
  exact isCompactOperator_smul_resolvent_add_applyResolventCLM hA hQ hAQ hQc _

end LinearPMap.IsFormalAdjoint
