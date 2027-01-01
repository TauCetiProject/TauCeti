/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance.Rational
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Cone dominance through coweights

Cone dominance `x ≤ y` (`RootPairing.rootConeLE`) says that `y - x` is a nonnegative combination
of the simple roots. A coweight `c` nonnegative on the simple roots is monotone for it
(`RootPairing.toLinearMap_apply_le_of_rootConeLE`), and over an ordered field these coweights
detect the order: `x ≤ y` exactly when `⟨x, c⟩ ≤ ⟨y, c⟩` for all of them. This is Farkas' lemma
for the finitely generated cone of the simple roots, whose separating linear forms are pairings
with coweights because the root pairing is perfect. The coweights vanishing on the simple roots
are among them, together with their negatives, so the test includes the equality of central
components (`RootPairing.toLinearMap_apply_eq_of_rootConeLE`).

For a root pairing over `ℤ` the same test, with integral coweights, detects rational dominance
`x ≤_ℚ y` (`RootPairing.Base.RatLE`).

## Main results

* `RootPairing.rootConeLE_iff_forall_toLinearMap_apply_le`: over an ordered field, cone dominance
  is detected by the coweights nonnegative on the simple roots.
* `RootPairing.Base.ratLE_iff_forall_toLinearMap_apply_le`: for a root pairing over `ℤ`, rational
  dominance is detected by the integral coweights nonnegative on the simple roots.

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, §5.9, where slopes are compared in cone
  dominance.
-/

public section

open TauCeti TensorProduct

namespace RootPairing

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) (b : P.Base)

/-- **Cone dominance is detected by the coweights nonnegative on the simple roots**: over an
ordered field, `x ≤ y` exactly when `⟨x, c⟩ ≤ ⟨y, c⟩` for every coweight `c` with `⟨αᵢ, c⟩ ≥ 0`
for all simple roots `αᵢ`. These coweights include those vanishing on the simple roots and their
negatives, so the condition includes the equality of the pairings with these, the central
components. -/
theorem rootConeLE_iff_forall_toLinearMap_apply_le {x y : M} :
    P.rootConeLE b x y ↔
      ∀ c : N, (∀ i ∈ b.support, 0 ≤ P.root' i c) → P.toLinearMap x c ≤ P.toLinearMap y c := by
  refine ⟨fun h c hc ↦ P.toLinearMap_apply_le_of_rootConeLE b h hc, fun h ↦ ?_⟩
  rw [rootConeLE_iff_sub_mem_hull]
  by_contra hxy
  obtain ⟨f, hf, hlt⟩ := Submodule.FG.exists_cone_dual_nonneg_and_lt_zero
    (Submodule.fg_span ((b.support.finite_toSet).image P.root)) hxy
  -- The separating form `f` is the pairing with a coweight, as the root pairing is perfect.
  have hc (m : M) : P.toLinearMap m (P.toLinearMap.flip.toPerfPair.symm f) = f m :=
    P.toLinearMap.apply_toPerfPair_flip f m
  have hle := h (P.toLinearMap.flip.toPerfPair.symm f) fun i hi ↦ by
    rw [root', hc]
    exact hf _ (PointedCone.subset_hull ⟨i, hi, rfl⟩)
  rw [hc, hc] at hle
  rw [map_sub] at hlt
  linarith

/-- **Rational dominance is detected by the integral coweights nonnegative on the simple roots**:
for a root pairing over `ℤ`, `x ≤_ℚ y` exactly when `⟨x, c⟩ ≤ ⟨y, c⟩` for every coweight `c` with
`⟨αᵢ, c⟩ ≥ 0` for all simple roots `αᵢ`. -/
theorem Base.ratLE_iff_forall_toLinearMap_apply_le {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {x y : M} :
    b.RatLE x y ↔
      ∀ c : N, (∀ i ∈ b.support, 0 ≤ P.root' i c) → P.toLinearMap x c ≤ P.toLinearMap y c := by
  classical
  rw [Base.ratLE_iff_exists_nonneg]
  refine ⟨fun ⟨d, hd, h⟩ c hc ↦ ?_, fun h ↦ ?_⟩
  · rw [← Int.cast_le (R := ℚ), h c, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun i hi ↦ smul_nonneg (hc i hi) (hd i hi)
  · -- The functional on `ℚ ⊗ N` induced by an integral functional on `N`.
    let F (f : N →ₗ[ℤ] ℤ) : Module.Dual ℚ (ℚ ⊗[ℤ] N) :=
      (Algebra.linearMap ℤ ℚ ∘ₗ f).liftBaseChange ℚ
    have hF (f : N →ₗ[ℤ] ℤ) (c : N) : F f (1 ⊗ₜ c) = f c := by simp [F]
    obtain ⟨μ, hμ, _, hsum⟩ := (forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
      (fun i : b.support ↦ -F (P.root' i)) (fun i : Empty ↦ i.elim)
      (F (P.toLinearMap x) - F (P.toLinearMap y))).mp fun d hd _ ↦ by
        -- A positive multiple of `d` is integral.
        obtain ⟨⟨c, n⟩, hn⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
          (TensorProduct.mk ℤ ℚ N 1) d
        have hd' (f : N →ₗ[ℤ] ℤ) : (n * n : ℚ) * F f d = (f ((n : ℤ) • c) : ℤ) := by
          rw [Submonoid.smul_def, TensorProduct.mk_apply] at hn
          rw [map_smul, smul_eq_mul, Int.cast_mul, ← hF, ← hn, map_zsmul, zsmul_eq_mul, mul_assoc]
        have hpos : (0 : ℚ) < n * n :=
          mul_self_pos.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero n.property))
        rw [LinearMap.sub_apply, sub_nonpos, ← mul_le_mul_iff_right₀ hpos, hd', hd', Int.cast_le]
        refine h _ fun i hi ↦ ?_
        rw [← Int.cast_nonneg_iff (R := ℚ), ← hd']
        exact mul_nonneg hpos.le (by simpa using hd ⟨i, hi⟩)
    refine ⟨fun i ↦ if hi : i ∈ b.support then μ ⟨i, hi⟩ else 0, fun i hi ↦ ?_, fun c ↦ ?_⟩
    · simpa [hi] using hμ ⟨i, hi⟩
    · -- Evaluate the identity of functionals at `1 ⊗ c`.
      have h1 : ∑ i : b.support, μ i * -(P.root' i c : ℚ) =
          P.toLinearMap x c - P.toLinearMap y c := by
        simpa only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.neg_apply, LinearMap.sub_apply, hF, smul_eq_mul, Finset.univ_eq_empty,
          Finset.sum_empty, LinearMap.zero_apply, add_zero] using LinearMap.congr_fun hsum (1 ⊗ₜ c)
      rw [← Finset.sum_coe_sort b.support, ← sub_eq_iff_eq_add', ← neg_sub, ← h1,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      beta_reduce
      rw [dite_eq_left i.property, zsmul_eq_mul, mul_neg, neg_neg, mul_comm]

end RootPairing
