/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CommonDomain
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Perturbation
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The asymptotic operator of a loop as a self-adjoint operator

Let `F` be a finite-dimensional complex inner product space and `S` a continuous loop of
infinitesimally symplectic real-linear maps of `F`. The asymptotic operator
`A ζ = J₀ (ζ' - S_t ζ)` of Floer theory is the bounded operator `I • loopOperator T S` from
`H¹(F)` to `H⁰(F)`. Read through the inclusion `ι : H¹(F) → H⁰(F)` it is an unbounded operator on
the real Hilbert space `H⁰(F)` with domain `H¹(F)`,
`LinearMap.domainOperator ι (I • loopOperator T S)` of the underlying linear maps.

When the loop is nondegenerate, that is, `ζ' = S_t ζ` has no nonzero periodic solution, this
operator is self-adjoint (`TauCeti.CircleSobolev.isSelfAdjoint_domainOperator_I_smul_loopOperator`):
it is symmetric by `TauCeti.CircleSobolev.real_inner_I_smul_loopOperator_comm` and invertible.
It has compact resolvent
(`TauCeti.CircleSobolev.hasCompactResolvent_domainOperator_I_smul_loopOperator`), by Rellich's
theorem for the inclusion `H¹ → H⁰` (`TauCeti.CircleSobolev.isCompactOperator_inclusion`). These
are the self-adjoint operators with compact resolvent on the fixed Hilbert space `H⁰(F)` and the
common domain `H¹(F)` along which the spectral flow of a path of loops is taken. For that, each
of them, degenerate or not, has an invertible real shift `c ι - A`
(`TauCeti.CircleSobolev.exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator`). Hence the
eigenvalues of the pencil `A x = c ι x` are isolated: around every real `c` there is a spectral
gap free of other eigenvalues
(`TauCeti.CircleSobolev.exists_pos_forall_isInvertible_I_smul_loopOperator_sub_smul`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the self-adjoint operator `J₀ ∂_t + S` on `W^{1,2}(S¹)`).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc. 27
  (1995), 1–33, Section 4.
-/

public section

noncomputable section

open Complex

namespace TauCeti.CircleSobolev

variable (T : ℝ) [Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {S : C(AddCircle T, F →L[ℝ] F)}

private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

/-- **The asymptotic operator of a nondegenerate loop is self-adjoint.** If every `S_t` is
infinitesimally symplectic and `ζ' = S_t ζ` has no nonzero periodic solution, the operator
`J₀ (d/dt - S_t)` on `H⁰(F)` with domain `H¹(F)` is self-adjoint. -/
theorem isSelfAdjoint_domainOperator_I_smul_loopOperator
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hL : (loopOperator T S).IsInvertible) :
    IsSelfAdjoint (((inclusion (E := F) zero_le_one).restrictScalars ℝ).toLinearMap.domainOperator
      (I • loopOperator T S).toLinearMap (inclusion_injective zero_le_one)) :=
  ContinuousLinearMap.isSelfAdjoint_domainOperator_of_isInvertible
    (real_inner_I_smul_loopOperator_comm T S hS)
    ((ContinuousLinearMap.isInvertible_I_smul_iff _).2 hL)

/-- **The asymptotic operator of a nondegenerate loop has compact resolvent.** If `ζ' = S_t ζ`
has no nonzero periodic solution, the operator `J₀ (d/dt - S_t)` on `H⁰(F)` with domain `H¹(F)`
has compact resolvent. -/
theorem hasCompactResolvent_domainOperator_I_smul_loopOperator
    (hL : (loopOperator T S).IsInvertible) :
    (((inclusion (E := F) zero_le_one).restrictScalars ℝ).toLinearMap.domainOperator
      (I • loopOperator T S).toLinearMap (inclusion_injective zero_le_one)).HasCompactResolvent :=
  ContinuousLinearMap.hasCompactResolvent_domainOperator (c := 0)
    (isCompactOperator_inclusion (E := F) zero_lt_one)
    (by simpa using hL)

/-- **The asymptotic operator has an invertible shift.** If every `S_t` is infinitesimally
symplectic, then `c₀ ι - A` is invertible from `H¹(F)` onto `H⁰(F)` for some real `c₀`, where
`A = J₀ (d/dt - S_t)` and `ι : H¹(F) → H⁰(F)` is the inclusion. No nondegeneracy of `S` is
assumed: this is the invertible shift through which the spectral flow of a path of asymptotic
operators on the common domain `H¹(F)` is defined. -/
theorem exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) :
    ∃ c₀ : ℝ, (c₀ • (inclusion (E := F) zero_le_one).restrictScalars ℝ -
      I • loopOperator T S).IsInvertible := by
  set ι := (inclusion (E := F) zero_le_one).restrictScalars ℝ
  set B := I • loopOperator T S
  -- The real eigenvalues of the symmetric pencil `A x = c ι x` are countable; off them `c ι - A`
  -- is minus the asymptotic operator of the loop `S - c J₀`, injective and Fredholm of index zero.
  have hcount := ContinuousLinearMap.countable_setOf_exists_ne_zero_apply_eq_ofReal_smul
    (𝕜 := ℝ) (ι := ι) (B := B) (isCompactOperator_inclusion (E := F) zero_lt_one)
    (real_inner_I_smul_loopOperator_comm T S hS)
    ((inclusion_injective zero_le_one).comp Subtype.val_injective)
  obtain ⟨c, hc⟩ := (hcount.dense_compl ℝ).nonempty
  refine ⟨c, ?_⟩
  -- `c ι - A` is injective, since `c` is not an eigenvalue of the pencil.
  have hinj : Function.Injective (c • ι - B) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    by_contra hx0
    have hx' : c • ι x = B x := sub_eq_zero.1 hx
    exact hc ⟨x, hx0, by simpa using hx'.symm⟩
  -- It is minus the asymptotic operator of the shifted loop `S - c J₀`.
  have hshift : c • ι - B = -(I • loopOperator T
      (S - c • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F))) := by
    rw [I_smul_loopOperator_sub_smul_const_I]
    abel
  rw [hshift] at hinj ⊢
  rw [ContinuousLinearMap.isInvertible_neg_iff, ContinuousLinearMap.isInvertible_I_smul_iff]
  refine (isFredholm_loopOperator T _).isInvertible_of_injective_of_index_eq_zero
    (fun x y hxy ↦ hinj ?_) (index_loopOperator T _)
  simp [hxy]


/-- **The spectral gap at a weight.** Let `S` be a loop of period `T` of infinitesimally
symplectic maps for `ω₀ = Im ⟪·, ·⟫`, with asymptotic operator `A = J₀ (d/dt - S_t)`. Around
every weight `c` there is a gap `δ₀ > 0` free of other eigenvalues of the pencil `A x = c' ι x`:
the shift `A - c' ι` is invertible whenever `c' ≠ c` and `|c' - c| < δ₀`. When `A` itself is not
invertible, as at a degenerate orbit, the weights `c' = ±δ` with `0 < δ < δ₀` are those inside
the gap on either side of `0`. -/
theorem exists_pos_forall_isInvertible_I_smul_loopOperator_sub_smul
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) (c : ℝ) :
    ∃ δ₀ > 0, ∀ c', c' ≠ c → |c' - c| < δ₀ → (I • loopOperator T S -
      c' • (inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible := by
  obtain ⟨c₀, hc₀⟩ := exists_isInvertible_smul_inclusion_sub_I_smul_loopOperator T hS
  obtain ⟨δ₀, hδ₀, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (ContinuousLinearMap.eventually_isInvertible_smul_sub (𝕜 := ℝ)
      (ι := (inclusion (E := F) zero_le_one).restrictScalars ℝ)
      (isCompactOperator_inclusion (E := F) zero_lt_one) hc₀ c))
  refine ⟨δ₀, hδ₀, fun c' hne hlt ↦ ContinuousLinearMap.isInvertible_sub_comm.1 ?_⟩
  exact h (show dist c' c < δ₀ by rwa [Real.dist_eq]) (Set.mem_compl_singleton_iff.2 hne)

end TauCeti.CircleSobolev
