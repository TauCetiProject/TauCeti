/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.StrictlyPositive
public import TauCeti.Analysis.CStarAlgebra.Module.Full
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Topology
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.StrictlyPositive.Partition
import TauCeti.Analysis.CStarAlgebra.InfiniteSum
import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Sum

/-!
# Vectors of a full Hilbert C⋆-module whose inner products sum strictly to one

Let `A` be a σ-unital C⋆-algebra, that is, one with a strictly positive element, and let `E` be a
full Hilbert `A`-module. There is a sequence `x` in `E` with `∑ n, ⟪x n, x n⟫_A = 1` in the strict
topology of the multiplier algebra `𝓜(ℂ, A)`
(`CStarModule.IsFull.exists_seq_hasSum_inner_eq_one`,
and `CStarModule.IsFull.exists_seq_hasSum_unop_inner_eq_one` for right modules). The existence of
such a sequence characterizes the full modules over σ-unital C⋆-algebras
(`CStarModule.isFull_and_exists_isStrictlyPositive_iff`, and
`CStarModule.isFull_mulOpposite_and_exists_isStrictlyPositive_iff` for right modules).

## The proof

* A strictly positive element of `A` is a limit of finite combinations of inner squares, so
  countably many vectors `z n` suffice to express it. A positive functional that vanishes on every
  `⟪z n, z n⟫_A` is therefore `0`, and rescaling gives vectors `y n` for which `∑ n, ⟪y n, y n⟫_A`
  converges in norm to a strictly positive element `h`
  (`CStarModule.IsFull.exists_seq_isStrictlyPositive_tsum_inner`).
* There are `r m ≥ 0` in `A` for which `∑ m, r m * h * r m` sums strictly to `1`
  (`TauCeti.CStarAlgebra.IsStrictlyPositive.exists_seq_tendsto_sum_mul_mul`). The vectors
  `r m • y n` have inner squares `r m * ⟪y n, y n⟫_A * r m`, which sum strictly to `1`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 7.
* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 5.
-/

public section

open Filter MulOpposite TauCeti Topology
open scoped ComplexOrder InnerProductSpace MultiplierAlgebra

namespace CStarModule

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section Module

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

omit [StarOrderedRing A] in
/-- Every element of `A` is, for a full module, in the closed complex span of the inner squares of
the terms of one sequence. -/
private theorem IsFull.exists_seq_mem_closure_span (hE : IsFull A E) (h : A) :
    ∃ z : ℕ → E, h ∈ closure (Submodule.span ℂ (Set.range fun n ↦ ⟪z n, z n⟫_A) : Set A) := by
  have hmem : h ∈ closure (innerSubmodule A E : Set A) := isFull_iff_dense.mp hE h
  rw [innerSubmodule_eq_span_self] at hmem
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose T hT hsT using fun n ↦ Submodule.mem_span_finite_of_mem_span (hs n)
  -- the countably many inner squares that occur, with `0 = ⟪0, 0⟫` added
  obtain ⟨f, hf⟩ := ((Set.countable_iUnion fun n ↦ (T n).countable_toSet).insert
    (0 : A)).exists_eq_range (Set.insert_nonempty _ _)
  have hfz (n : ℕ) : ∃ z : E, ⟪z, z⟫_A = f n := by
    have hn : f n ∈ insert (0 : A) (⋃ n, (T n : Set A)) := hf ▸ Set.mem_range_self n
    rcases hn with hn | hn
    · exact ⟨0, by simp [hn]⟩
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hn
      exact hT m hm
  choose z hz using hfz
  refine ⟨z, mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)⟩
  refine Submodule.span_mono ?_ (hsT n)
  simp only [hz, ← hf]
  exact (Set.subset_iUnion (fun n ↦ (T n : Set A)) n).trans (Set.subset_insert _ _)

/-- A full Hilbert module over a σ-unital C⋆-algebra contains a sequence `y` for which
`∑ n, ⟪y n, y n⟫_A` converges in norm to a strictly positive element. -/
theorem IsFull.exists_seq_isStrictlyPositive_tsum_inner (hE : IsFull A E)
    (hA : ∃ h : A, CStarAlgebra.IsStrictlyPositive h) :
    ∃ y : ℕ → E, Summable (fun n ↦ ⟪y n, y n⟫_A) ∧
      CStarAlgebra.IsStrictlyPositive (∑' n, ⟪y n, y n⟫_A) := by
  obtain ⟨h, hh⟩ := hA
  obtain ⟨z, hz⟩ := hE.exists_seq_mem_closure_span h
  set c : ℕ → ℝ := fun n ↦ (1 / 2) ^ n * (‖z n‖ + 1)⁻¹ with hc
  have hc₀ (n : ℕ) : 0 < c n := by positivity
  have hy (n : ℕ) : ‖(c n : ℂ) • z n‖ ≤ (1 / 2) ^ n := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc₀ n).le, hc, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_one₀ (by positivity)]
    linarith
  have hsum : Summable fun n ↦ ⟪(c n : ℂ) • z n, (c n : ℂ) • z n⟫_A := by
    refine .of_norm_bounded summable_geometric_two fun n ↦ ?_
    rw [← norm_sq_eq A]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hy n) 2).trans
      (pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) two_ne_zero)
  refine ⟨fun n ↦ (c n : ℂ) • z n, hsum,
    CStarAlgebra.isStrictlyPositive_tsum_of_forall_apply_eq_zero_imp_eq_zero
      (fun _ ↦ inner_self_nonneg) hsum fun φ hφ ↦ hh.eq_zero_of_apply_eq_zero ?_⟩
  -- `φ` vanishes on every `⟪z n, z n⟫`, hence on their closed span, which contains `h`
  have hφz (n : ℕ) : φ ⟪z n, z n⟫_A = 0 := by
    have hn := hφ n
    rw [inner_smul_left_complex, inner_smul_right_complex, map_smul, map_smul, smul_eq_zero,
      smul_eq_zero] at hn
    simpa [(hc₀ n).ne'] using hn
  refine ContinuousLinearMap.eqOn_closure_span (f := φ.toContinuousLinearMap) (g := 0) ?_ hz
  rintro _ ⟨n, rfl⟩
  exact hφz n

/-- A full Hilbert module over a σ-unital C⋆-algebra contains a sequence `x` with
`∑ n, ⟪x n, x n⟫_A * a = a` for every `a : A`. -/
private theorem IsFull.exists_seq_hasSum_inner_mul (hE : IsFull A E)
    (hA : ∃ h : A, CStarAlgebra.IsStrictlyPositive h) :
    ∃ x : ℕ → E, ∀ a : A, HasSum (fun n ↦ ⟪x n, x n⟫_A * a) a := by
  obtain ⟨y, hy, hh⟩ := hE.exists_seq_isStrictlyPositive_tsum_inner hA
  obtain ⟨r, hr, hr₁, hrlim⟩ := hh.exists_seq_tendsto_sum_mul_mul
  set h := ∑' n, ⟪y n, y n⟫_A
  have hinner (m n : ℕ) : ⟪r m • y n, r m • y n⟫_A = r m * ⟪y n, y n⟫_A * r m := by
    rw [inner_smul_right, inner_smul_left, (IsSelfAdjoint.of_nonneg (hr m)).star_eq, mul_assoc]
  have hhas (m : ℕ) : HasSum (fun n ↦ r m * ⟪y n, y n⟫_A * r m) (r m * h * r m) :=
    (hy.hasSum.mul_left (r m)).mul_right (r m)
  have hnonneg (m n : ℕ) : 0 ≤ r m * ⟪y n, y n⟫_A * r m := by
    simpa only [hinner] using inner_self_nonneg (A := A) (x := r m • y n)
  -- the finite partial sums over `ℕ × ℕ` are dominated by the partial sums of `r m * h * r m`
  have hbound (s : Finset (ℕ × ℕ)) : ‖∑ p ∈ s, ⟪r p.1 • y p.2, r p.1 • y p.2⟫_A‖ ≤ 1 := by
    obtain ⟨N, hN⟩ := (s.image Prod.fst).exists_nat_subset_range
    refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
      (Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg)).trans (hr₁ N)
    calc ∑ p ∈ s, ⟪r p.1 • y p.2, r p.1 • y p.2⟫_A
        ≤ ∑ p ∈ Finset.range N ×ˢ s.image Prod.snd, ⟪r p.1 • y p.2, r p.1 • y p.2⟫_A := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
            fun _ _ _ ↦ inner_self_nonneg
          exact Finset.mem_product.mpr
            ⟨hN (Finset.mem_image_of_mem _ hp), Finset.mem_image_of_mem _ hp⟩
      _ ≤ ∑ m ∈ Finset.range N, r m * h * r m := by
          rw [Finset.sum_product]
          refine Finset.sum_le_sum fun m _ ↦ ?_
          simp only [hinner]
          exact sum_le_hasSum _ (fun n _ ↦ hnonneg m n) (hhas m)
  refine ⟨fun k ↦ r k.unpair.1 • y k.unpair.2, fun a ↦ ?_⟩
  refine (Nat.pairEquiv.symm.hasSum_iff (f := fun p : ℕ × ℕ ↦
    ⟪r p.1 • y p.2, r p.1 • y p.2⟫_A * a)).mpr
    (CStarAlgebra.hasSum_mul_of_nonneg (fun _ ↦ inner_self_nonneg) hbound fun ε hε ↦ ?_)
  -- choose `N` for the outer sum, and then a finite set for the `N` inner sums
  obtain ⟨N, hN⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp (hrlim a)).eventually_lt_const hε).exists
  have hlim : Tendsto (fun t : Finset ℕ ↦
      ‖a - (∑ m ∈ Finset.range N, ∑ n ∈ t, r m * ⟪y n, y n⟫_A * r m) * a‖) atTop
      (𝓝 ‖a - (∑ m ∈ Finset.range N, r m * h * r m) * a‖) :=
    (tendsto_const_nhds.sub ((tendsto_finsetSum _ fun m _ ↦ hhas m).mul_const a)).norm
  rw [norm_sub_rev] at hN
  obtain ⟨t, ht⟩ := (hlim.eventually_lt_const hN).exists
  refine ⟨Finset.range N ×ˢ t, ?_⟩
  rw [Finset.sum_product]
  simpa only [hinner] using ht

/-- **Vectors whose inner products sum strictly to one.** Let `A` be a σ-unital C⋆-algebra and `E` a
full Hilbert `A`-module. There is a sequence `x` in `E` for which `∑ n, ⟪x n, x n⟫_A` converges to
`1` in the strict topology of the multiplier algebra of `A`. -/
theorem IsFull.exists_seq_hasSum_inner_eq_one (hE : IsFull A E)
    (hA : ∃ h : A, CStarAlgebra.IsStrictlyPositive h) :
    ∃ x : ℕ → E, HasSum (fun n ↦ (⟪x n, x n⟫_A : 𝓜ₛ(ℂ, A))) 1 := by
  obtain ⟨x, hx⟩ := hE.exists_seq_hasSum_inner_mul hA
  exact ⟨x,
    (DoubleCentralizerStrict.hasSum_coe_one_iff fun _ ↦ .of_nonneg inner_self_nonneg).mpr hx⟩

/-- A Hilbert `A`-module `E` is full and `A` is σ-unital if and only if there is a sequence in `E`
whose inner squares sum strictly to `1` in the multiplier algebra of `A`. -/
theorem isFull_and_exists_isStrictlyPositive_iff :
    (IsFull A E ∧ ∃ h : A, CStarAlgebra.IsStrictlyPositive h) ↔
      ∃ x : ℕ → E, HasSum (fun n ↦ (⟪x n, x n⟫_A : 𝓜ₛ(ℂ, A))) 1 := by
  refine ⟨fun h ↦ h.1.exists_seq_hasSum_inner_eq_one h.2, fun ⟨x, hx⟩ ↦ ?_⟩
  rw [DoubleCentralizerStrict.hasSum_coe_one_iff fun _ ↦ .of_nonneg inner_self_nonneg] at hx
  constructor
  · refine isFull_iff_dense.mpr fun a ↦
      mem_closure_of_tendsto (hx a) (Eventually.of_forall fun s ↦ ?_)
    exact sum_mem fun n _ ↦ mul_mem_innerSubmodule_right (inner_mem_innerSubmodule _ _) a
  · refine CStarAlgebra.exists_isStrictlyPositive_iff_exists_seq_tendsto_mul_right.mpr
      ⟨fun N ↦ ∑ n ∈ Finset.range N, ⟪x n, x n⟫_A, fun a ↦ ?_⟩
    simpa only [Finset.sum_mul] using (hx a).tendsto_sum_nat

end Module

section RightModule

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

/-- A right Hilbert `A`-module `E` is full and `A` is σ-unital if and only if there is a sequence in
`E` whose inner squares sum strictly to `1` in the multiplier algebra of `A`. -/
theorem isFull_mulOpposite_and_exists_isStrictlyPositive_iff :
    (IsFull Aᵐᵒᵖ E ∧ ∃ h : A, CStarAlgebra.IsStrictlyPositive h) ↔
      ∃ x : ℕ → E, HasSum (fun n ↦ ((unop (inner Aᵐᵒᵖ (x n) (x n)) : A) : 𝓜ₛ(ℂ, A))) 1 := by
  -- a sequential left approximate unit of `A` is a right one of `Aᵐᵒᵖ`
  have hA : (∃ h : A, CStarAlgebra.IsStrictlyPositive h) ↔
      ∃ h : Aᵐᵒᵖ, CStarAlgebra.IsStrictlyPositive h := by
    rw [CStarAlgebra.exists_isStrictlyPositive_iff_exists_seq_tendsto_mul_right,
      CStarAlgebra.exists_isStrictlyPositive_iff_exists_seq_tendsto_mul_left]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨fun n ↦ op (u n), fun a ↦ (continuous_op.tendsto _).comp (hu a.unop)⟩,
      fun ⟨u, hu⟩ ↦ ⟨fun n ↦ unop (u n), fun a ↦ (continuous_unop.tendsto _).comp (hu (op a))⟩⟩
  simp only [hA, isFull_and_exists_isStrictlyPositive_iff,
    DoubleCentralizerStrict.hasSum_coe_unop_one_iff]

/-- **Vectors whose inner products sum strictly to one**, for right modules. Let `A` be a σ-unital
C⋆-algebra and `E` a full right Hilbert `A`-module. There is a sequence `x` in `E` for which
`∑ n, ⟨x n, x n⟩_A` converges to `1` in the strict topology of the multiplier algebra of `A`. -/
theorem IsFull.exists_seq_hasSum_unop_inner_eq_one (hE : IsFull Aᵐᵒᵖ E)
    (hA : ∃ h : A, CStarAlgebra.IsStrictlyPositive h) :
    ∃ x : ℕ → E, HasSum (fun n ↦ ((unop (inner Aᵐᵒᵖ (x n) (x n)) : A) : 𝓜ₛ(ℂ, A))) 1 :=
  isFull_mulOpposite_and_exists_isStrictlyPositive_iff.mp ⟨hE, hA⟩

end RightModule

end CStarModule
