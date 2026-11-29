/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.RegularCrossings
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The spectral flow of a path of shifts counts the eigenvalues it crosses

Let `ι : D →L H` be a compact operator from a real Banach space into a real Hilbert space and
`B : D →L H` an operator symmetric through `ι`, `⟪B x, ι y⟫ = ⟪ι x, B y⟫`, with some invertible
shift `B - c₀ ι`, such as the asymptotic operator `J₀ ∂ₜ + S` of the Floer equation with
`D = H¹` and `H = L²`. The *eigenvalues* of the pencil are the real `c` at which `B x = c ι x` for
some `x ≠ 0`; the kernel of `B - c ι` is the eigenspace, and its dimension the multiplicity of `c`.
These are finite (`ContinuousLinearMap.finiteDimensional_ker_smul_sub`), and only finitely many
eigenvalues lie in a bounded set
(`ContinuousLinearMap.finite_inter_setOf_not_isInvertible_smul_sub`).

This file computes the spectral flow `TauCeti.domainSpectralFlow` of the paths of shifts
`s ↦ B - λ(s) ι`. These are the paths along which the asymptotic operator of an end of a Floer
cylinder moves when the end is given an exponential weight: conjugating the trajectory operator by
`exp w` replaces its asymptotic operator `B` by `B - w' ι`.

* **The linear path.** The path `t ↦ B - t ι` has derivative `-ι`, so its crossing form at a
  crossing `t` is `x ↦ -‖ι x‖²` on the eigenspace of `t`. An invertible shift makes `ι` injective on
  every eigenspace, so every crossing is regular and negative definite
  (`ContinuousLinearMap.nondegenerate_domainCrossingForm_neg`,
  `ContinuousLinearMap.sigNeg_domainCrossingForm_neg`). By the regular-crossing formula, for
  `a ≤ b` both not eigenvalues, the spectral flow from `a` to `b` is minus the number of
  eigenvalues in `(a, b)`, counted with multiplicity
  (`TauCeti.domainSpectralFlow_sub_smul_eq_neg_finsum`): each eigenvalue `c` of the pencil gives
  the eigenvalue `c - t` of `B - t ι`, which crosses `0` downwards at `t = c`.
* **Paths of shifts.** For a continuous `λ` on `[a, b]` with `λ a` and `λ b` not eigenvalues, the
  path `s ↦ B - λ(s) ι` is a reparametrization of the linear path, and its spectral flow is the
  number of eigenvalues in `(λ b, λ a)` minus the number in `(λ a, λ b)`
  (`TauCeti.domainSpectralFlow_sub_smul_comp_eq_finsum_sub_finsum`): it only depends on the
  endpoints `λ a` and `λ b`.

The count of eigenvalues in an open interval is additive at a point that is not an eigenvalue
(`TauCeti.finsum_mem_Ioo_finrank_ker_sub_smul_eq_add`).

## Main results

* `ContinuousLinearMap.sigNeg_domainCrossingForm_neg`: the negative index of the crossing form of
  a shift path at a crossing is the multiplicity of the eigenvalue.
* `TauCeti.domainSpectralFlow_sub_smul_eq_neg_finsum`: the spectral flow of `t ↦ B - t ι` is minus
  the number of eigenvalues crossed.
* `TauCeti.domainSpectralFlow_sub_smul_comp_eq_finsum_sub_finsum`: the spectral flow of a path of
  shifts `s ↦ B - λ(s) ι` is the signed number of eigenvalues crossed by `λ`.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1--33, Theorem 4.21 (the regular-crossing formula) and Section 4.
-/

public section

open Function Module Set
open scoped InnerProductSpace

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

namespace ContinuousLinearMap

variable {ι A : D →L[ℝ] H}

/-- If `ι` is injective on the kernel of `A`, the crossing form `x ↦ -‖ι x‖²` with derivative
`-ι` is negative at every nonzero vector. -/
private theorem domainCrossingForm_neg_lt_zero
    (hA : Injective ((ι : D →ₗ[ℝ] H) ∘ₗ A.ker.subtype)) {x : A.ker} (hx : x ≠ 0) :
    ι.domainCrossingForm A (-ι) x < 0 := by
  have h : ι x ≠ 0 := fun h ↦ hx (hA (by simpa using h))
  simpa [real_inner_self_eq_norm_sq] using pow_pos (norm_pos_iff.2 h) 2

/-- If `ι` is injective on the kernel of `A`, the crossing form with derivative `-ι` is
nondegenerate. -/
theorem nondegenerate_domainCrossingForm_neg (hA : Injective ((ι : D →ₗ[ℝ] H) ∘ₗ A.ker.subtype)) :
    (ι.domainCrossingForm A (-ι)).Nondegenerate :=
  QuadraticMap.Anisotropic.nondegenerate fun x hx ↦ by
    by_contra hne
    exact (domainCrossingForm_neg_lt_zero hA hne).ne hx

/-- The crossing form with derivative `-ι`, which is `x ↦ -‖ι x‖²`, takes no positive values, so
its positive index of inertia vanishes. -/
@[simp]
theorem sigPos_domainCrossingForm_neg : sigPos (ι.domainCrossingForm A (-ι)) = 0 := by
  by_cases hfin : FiniteDimensional ℝ A.ker
  · exact (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).1 fun x ↦ by simp
  · exact QuadraticForm.sigPos_eq_zero_of_not_finite _ hfin

/-- If `ι` is injective on the kernel of `A`, the crossing form with derivative `-ι` is negative
definite, so its negative index of inertia is the dimension of the kernel. -/
theorem sigNeg_domainCrossingForm_neg (hA : Injective ((ι : D →ₗ[ℝ] H) ∘ₗ A.ker.subtype)) :
    sigNeg (ι.domainCrossingForm A (-ι)) = finrank ℝ A.ker := by
  by_cases hfin : FiniteDimensional ℝ A.ker
  swap
  · rw [QuadraticForm.sigNeg_eq_zero_of_not_finite _ hfin, finrank_of_not_finite hfin]
  rw [QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef _ isCompl_top_bot
    (fun x hx ↦ ?_) (fun x hx ↦ by simp [(Submodule.mem_bot ℝ).1 hx]), finrank_top]
  simp only [QuadraticMap.restrict_apply, neg_apply, neg_pos]
  exact domainCrossingForm_neg_lt_zero hA fun h ↦ hx (Subtype.ext h)

end ContinuousLinearMap

namespace TauCeti

open ContinuousLinearMap

variable {ι B : D →L[ℝ] H} {c₀ : ℝ}

/-- `c` contributes nothing to the eigenvalue count when `B - c ι` is injective. -/
private theorem finrank_ker_sub_smul_eq_zero {c : ℝ} (h : (B - c • ι).ker = ⊥) :
    (finrank ℝ (B - c • ι).ker : ℤ) = 0 := by
  rw [h, finrank_bot, Nat.cast_zero]

/-- An invertible shift `B - c₀ ι` makes `ι` injective on the kernel of every `B - c ι`. -/
private theorem injective_comp_subtype_ker_sub_smul (h₀ : (B - c₀ • ι).IsInvertible) (c : ℝ) :
    Injective ((ι : D →ₗ[ℝ] H) ∘ₗ (B - c • ι).ker.subtype) :=
  injective_comp_subtype_ker_of_injective_smul_sub (c := c₀ - c) fun x y hxy ↦
    h₀.injective (by simpa [sub_smul, sub_sub_sub_cancel_right] using congrArg Neg.neg hxy)

variable [CompleteSpace D]

/-- The eigenvalues of the pencil, the `c` at which `B - c ι` has a nonzero kernel, are finitely
many in a bounded set. -/
private theorem finite_inter_support_finrank_ker_sub_smul (hι : IsCompactOperator ι)
    (h₀ : (B - c₀ • ι).IsInvertible) {s : Set ℝ} (hs : Bornology.IsBounded s) :
    (s ∩ support fun c ↦ (finrank ℝ (B - c • ι).ker : ℤ)).Finite := by
  refine (finite_inter_setOf_not_isInvertible_smul_sub hι (isInvertible_sub_comm.1 h₀) hs).subset
    (inter_subset_inter_right _ fun c hc hinv ↦ hc (finrank_ker_sub_smul_eq_zero ?_))
  exact LinearMap.ker_eq_bot.2 (isInvertible_sub_comm.1 hinv).injective

/-- **The eigenvalue count is additive.** For `x ≤ y ≤ z` with `y` not an eigenvalue of the
pencil, the number of eigenvalues in `(x, z)`, counted with multiplicity, is the number in
`(x, y)` plus the number in `(y, z)`. -/
theorem finsum_mem_Ioo_finrank_ker_sub_smul_eq_add (hι : IsCompactOperator ι)
    (h₀ : (B - c₀ • ι).IsInvertible) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hy : (B - y • ι).ker = ⊥) :
    ∑ᶠ c ∈ Ioo x z, (finrank ℝ (B - c • ι).ker : ℤ) =
      ∑ᶠ c ∈ Ioo x y, (finrank ℝ (B - c • ι).ker : ℤ) +
        ∑ᶠ c ∈ Ioo y z, (finrank ℝ (B - c • ι).ker : ℤ) := by
  set f : ℝ → ℤ := fun c ↦ finrank ℝ (B - c • ι).ker
  have hfin (s : Set ℝ) (hs : Bornology.IsBounded s) : (s ∩ support f).Finite :=
    finite_inter_support_finrank_ker_sub_smul hι h₀ hs
  -- The point `y` contributes nothing, and `(x, z)` minus `y` is `(x, y) ∪ (y, z)`.
  have hsplit : Ioo x z ∩ support f = (Ioo x y ∩ support f) ∪ (Ioo y z ∩ support f) := by
    ext c
    simp only [mem_inter_iff, mem_union, mem_Ioo]
    refine ⟨fun ⟨⟨hxc, hcz⟩, hc⟩ ↦ ?_, ?_⟩
    · have hcy : c ≠ y := by
        rintro rfl
        exact hc (finrank_ker_sub_smul_eq_zero hy)
      rcases hcy.lt_or_gt with h | h
      exacts [Or.inl ⟨⟨hxc, h⟩, hc⟩, Or.inr ⟨⟨h, hcz⟩, hc⟩]
    · rintro (⟨⟨hxc, hcy⟩, hc⟩ | ⟨⟨hyc, hcz⟩, hc⟩)
      exacts [⟨⟨hxc, hcy.trans_le hyz⟩, hc⟩, ⟨⟨hxy.trans_lt hyc, hcz⟩, hc⟩]
  rw [← finsum_mem_inter_support f (Ioo x z), hsplit,
    finsum_mem_union (disjoint_left.2 fun c (h₁ : c ∈ Ioo x y ∩ support f)
      (h₂ : c ∈ Ioo y z ∩ support f) ↦ lt_asymm h₁.1.2 h₂.1.1)
      (hfin _ (Metric.isBounded_Ioo _ _)) (hfin _ (Metric.isBounded_Ioo _ _)),
    finsum_mem_inter_support, finsum_mem_inter_support]

variable [CompleteSpace H]

/-- **The spectral flow of the linear path of shifts.** Let `ι` be compact and `B` symmetric
through `ι`. For `a ≤ b` such that `B - a ι` and `B - b ι` are invertible, the spectral flow of
`t ↦ B - t ι` from `a` to `b` is minus the number of eigenvalues of the pencil `B x = c ι x` in
`(a, b)`, counted with multiplicity. -/
theorem domainSpectralFlow_sub_smul_eq_neg_finsum (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) {a b : ℝ} (hab : a ≤ b)
    (ha : (B - a • ι).IsInvertible) (hb : (B - b • ι).IsInvertible) :
    domainSpectralFlow ι (fun t ↦ B - t • ι) a b =
      -∑ᶠ c ∈ Ioo a b, (finrank ℝ (B - c • ι).ker : ℤ) := by
  have hsymm (t : ℝ) (x y : D) : ⟪(B - t • ι) x, ι y⟫_ℝ = ⟪ι x, (B - t • ι) y⟫_ℝ := by
    simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hSymm]
  have h₀ (t : ℝ) : ∃ c₀ : ℝ, (c₀ • ι - (B - t • ι)).IsInvertible :=
    ⟨a - t, by simpa [sub_smul, sub_sub_sub_cancel_right] using isInvertible_sub_comm.1 ha⟩
  have hderiv (t : ℝ) : HasDerivAt (fun t ↦ B - t • ι) (-ι) t := by
    simpa using ((hasDerivAt_id t).smul_const ι).const_sub B
  rw [domainSpectralFlow_eq_finsum_sigPos_sub_sigNeg_domainCrossingForm
    (A := fun t ↦ B - t • ι) hι hab (by fun_prop)
    (fun t _ ↦ hsymm t) (fun t _ ↦ h₀ t) (LinearMap.ker_eq_bot.2 ha.injective)
    (LinearMap.ker_eq_bot.2 hb.injective) (fun t _ _ ↦ hderiv t)
    (fun t _ _ ↦ nondegenerate_domainCrossingForm_neg (injective_comp_subtype_ker_sub_smul ha t))]
  -- Each crossing contributes minus its multiplicity.
  rw [finsum_mem_congr rfl fun t _ ↦ by rw [sigPos_domainCrossingForm_neg,
    sigNeg_domainCrossingForm_neg (injective_comp_subtype_ker_sub_smul ha t), Nat.cast_zero,
    zero_sub]]
  simp only [finsum_neg_distrib]

/-- **The spectral flow of a path of shifts.** Let `ι` be compact and `B` symmetric through `ι`,
and let `λ` be continuous on `[a, b]`, with `B - λ(a) ι` and `B - λ(b) ι` invertible. The spectral
flow of `s ↦ B - λ(s) ι` from `a` to `b` is the number of eigenvalues of the pencil
`B x = c ι x` in `(λ b, λ a)` minus the number in `(λ a, λ b)`, counted with multiplicity. At most
one of the two intervals is nonempty. -/
theorem domainSpectralFlow_sub_smul_comp_eq_finsum_sub_finsum (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) {lam : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hlam : ContinuousOn lam (Icc a b)) (ha : (B - lam a • ι).IsInvertible)
    (hb : (B - lam b • ι).IsInvertible) :
    domainSpectralFlow ι (fun s ↦ B - lam s • ι) a b =
      ∑ᶠ c ∈ Ioo (lam b) (lam a), (finrank ℝ (B - c • ι).ker : ℤ) -
        ∑ᶠ c ∈ Ioo (lam a) (lam b), (finrank ℝ (B - c • ι).ker : ℤ) := by
  have hsymm (t : ℝ) (x y : D) : ⟪(B - t • ι) x, ι y⟫_ℝ = ⟪ι x, (B - t • ι) y⟫_ℝ := by
    simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hSymm]
  have h₀ (t : ℝ) : ∃ c₀ : ℝ, (c₀ • ι - (B - t • ι)).IsInvertible :=
    ⟨lam a - t, by simpa [sub_smul, sub_sub_sub_cancel_right] using isInvertible_sub_comm.1 ha⟩
  -- `λ` maps `[a, b]` onto an interval `[p, q]`, along which the linear path is reparametrized.
  set p := sInf (lam '' Icc a b)
  set q := sSup (lam '' Icc a b)
  have hmaps : MapsTo lam (Icc a b) (Icc p q) := hlam.image_Icc hab ▸ mapsTo_image lam (Icc a b)
  have hA : ContinuousOn (fun t : ℝ ↦ B - t • ι) (Icc p q) := by fun_prop
  rcases le_total (lam a) (lam b) with h | h
  · rw [show (fun s ↦ B - lam s • ι) = (fun t ↦ B - t • ι) ∘ lam from rfl,
      domainSpectralFlow_comp_of_mapsTo hι hab hlam hmaps h hA (fun t _ ↦ hsymm t)
        (fun t _ ↦ h₀ t),
      domainSpectralFlow_sub_smul_eq_neg_finsum hι hSymm h ha hb, Ioo_eq_empty_of_le h,
      finsum_mem_empty, zero_sub]
  · rw [show (fun s ↦ B - lam s • ι) = (fun t ↦ B - t • ι) ∘ lam from rfl,
      domainSpectralFlow_comp_of_mapsTo_of_ge hι hab hlam hmaps h hA (fun t _ ↦ hsymm t)
        (fun t _ ↦ h₀ t),
      domainSpectralFlow_sub_smul_eq_neg_finsum hι hSymm h hb ha, Ioo_eq_empty_of_le h,
      finsum_mem_empty, sub_zero, neg_neg]

end TauCeti
