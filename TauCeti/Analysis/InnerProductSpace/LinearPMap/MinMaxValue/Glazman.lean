/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.ENat
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.MinMaxValue.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Bounded
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null

/-!
# Glazman's lemma and the min-max values of a self-adjoint operator

Let `A` be a self-adjoint operator on a complex Hilbert space, with spectral measure `P_A`, and let
`c` be real. **Glazman's lemma** computes the rank of `P_A((-∞, c))` by the quadratic form of `A`:
it is at least `m` exactly when `re ⟪A x, x⟫ < c ‖x‖²` on the nonzero vectors of some
`m`-dimensional subspace of the domain
(`IsSelfAdjoint.natCast_le_rank_range_spectralPVM_proj_Iio_iff`).

Combined with the variational count `LinearPMap.IsFormalAdjoint.minMaxValue_lt_iff` this gives, for
the min-max values `μ_n(A)`,

`μ_n(A) < c ↔ n < rank P_A((-∞, c))`,

(`IsSelfAdjoint.minMaxValue_lt_iff`), so the number of `n` with `μ_n(A) < c` is the rank of
`P_A((-∞, c))` (`IsSelfAdjoint.encard_setOf_minMaxValue_lt`). Neither statement assumes that `A` is
bounded below or that the rank is finite.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS (2009), §4.3, Theorem 4.10.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Academic Press (1978), §XIII.1.
* I. M. Glazman, *Direct Methods of Qualitative Spectral Analysis of Singular Differential
  Operators*, Israel Program for Scientific Translations (1965), Chapter I.
-/

public section

open Complex Filter LinearPMap MeasureTheory Module Set TauCeti Topology
open scoped InnerProductSpace

namespace IsSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-! ### Glazman's lemma -/

/-- The range of the spectral projection of a bounded set lies in the domain. -/
private theorem range_spectralPVM_proj_le_domain (hA : IsSelfAdjoint A) {B : Set ℝ}
    (hB : MeasurableSet B) {r : ℝ} (hr : ∀ s ∈ B, |s| ≤ r) :
    ((A.spectralPVM hA).proj B hB).range ≤ A.domain := by
  rintro _ ⟨x, rfl⟩
  exact mem_domain_of_mem_graph (hA.mem_graph_spectralCut B hB 0 (max r 0) (le_max_right _ _)
    (fun s hs ↦ by rw [sub_zero]; exact (hr s hs).trans (le_max_left _ _)) x)

/-- The intervals `[c - (k + 1), c - 1 / (k + 1)]` exhaust `(-∞, c)`. -/
private theorem eventually_mem_Icc_iff_mem_Iio (c t : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      (t ∈ Icc (c - ((k : ℝ) + 1)) (c - 1 / ((k : ℝ) + 1)) ↔ t ∈ Iio c) := by
  by_cases ht : t < c
  · have h₁ : ∀ᶠ k : ℕ in atTop, c - t ≤ (k : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (c - t)
    have h₂ : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < c - t :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (sub_pos.2 ht)
    filter_upwards [h₁, h₂] with k hk₁ hk₂
    exact iff_of_true ⟨by linarith, by linarith⟩ ht
  · refine Eventually.of_forall fun k ↦ iff_of_false (fun h ↦ ht ?_) ht
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have h' : t ≤ c - 1 / ((k : ℝ) + 1) := h.2
    linarith

/-- If the range of `P_A((-∞, c))` contains `m` linearly independent vectors, then for some `k` so
does the intersection of the domain with the range of `P_A([c - (k + 1), c - 1 / (k + 1)])`. -/
private theorem exists_linearIndependent_mem_range_proj_Icc (hA : IsSelfAdjoint A) {m : ℕ} {c : ℝ}
    {v : Fin m → ((A.spectralPVM hA).proj (Iio c) measurableSet_Iio).range}
    (hv : LinearIndependent ℂ v) :
    ∃ (k : ℕ) (u : Fin m → A.domain), LinearIndependent ℂ u ∧ ∀ i, (u i : H) ∈
      ((A.spectralPVM hA).proj (Icc (c - ((k : ℝ) + 1)) (c - 1 / ((k : ℝ) + 1)))
        measurableSet_Icc).range := by
  let P := A.spectralPVM hA
  have hw : LinearIndependent ℂ fun i ↦ (v i : H) :=
    hv.map' (P.proj (Iio c) measurableSet_Iio).range.subtype (Submodule.ker_subtype _)
  have hlim (i : Fin m) : Tendsto (fun k : ℕ ↦
      P.proj (Icc (c - ((k : ℝ) + 1)) (c - 1 / ((k : ℝ) + 1))) measurableSet_Icc (v i : H))
      atTop (𝓝 (v i : H)) := by
    have h := P.tendsto_proj_apply_of_eventually_mem_iff (l := atTop)
      (B := fun k : ℕ ↦ Icc (c - ((k : ℝ) + 1)) (c - 1 / ((k : ℝ) + 1)))
      (fun _ ↦ measurableSet_Icc) measurableSet_Iio (v i : H)
      (ae_of_all _ (eventually_mem_Icc_iff_mem_Iio c))
    rwa [(P.proj_apply_eq_self_iff measurableSet_Iio _).2
      ((P.mem_range_proj_iff measurableSet_Iio _).1 (v i).property)] at h
  -- Linear independence is an open condition.
  obtain ⟨k, hk⟩ := ((tendsto_pi_nhds.2 hlim).eventually hw.eventually).exists
  have hbdd : ∀ s ∈ Icc (c - ((k : ℝ) + 1)) (c - 1 / ((k : ℝ) + 1)), |s| ≤ |c| + ((k : ℝ) + 1) := by
    intro s hs
    have h0 : 0 < 1 / ((k : ℝ) + 1) := by positivity
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [hs.1, hs.2, neg_abs_le c, le_abs_self c]
  refine ⟨k, fun i ↦
    ⟨P.proj (Icc (c - ((k : ℝ) + 1)) (c - 1 / ((k : ℝ) + 1))) measurableSet_Icc (v i : H),
      hA.range_spectralPVM_proj_le_domain measurableSet_Icc hbdd ⟨_, rfl⟩⟩,
    LinearIndependent.of_comp A.domain.subtype hk, fun i ↦ ⟨_, rfl⟩⟩

/-- **Glazman's lemma.** The spectral projection `P_A((-∞, c))` of a self-adjoint operator has rank
at least `m` exactly when `re ⟪A x, x⟫ < c ‖x‖²` on the nonzero vectors of some `m`-dimensional
subspace of the domain. -/
theorem natCast_le_rank_range_spectralPVM_proj_Iio_iff (hA : IsSelfAdjoint A) {m : ℕ} {c : ℝ} :
    (m : Cardinal) ≤ Module.rank ℂ ((A.spectralPVM hA).proj (Iio c) measurableSet_Iio).range ↔
      ∃ L : Submodule ℂ A.domain, finrank ℂ L = m ∧
        ∀ x ∈ L, x ≠ 0 → re ⟪A x, (x : H)⟫_ℂ < c * ‖(x : H)‖ ^ 2 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Module.le_rank_iff.1 h
    obtain ⟨k, u, hu, hmem⟩ := hA.exists_linearIndependent_mem_range_proj_Icc hv
    refine ⟨Submodule.span ℂ (Set.range u), by rw [finrank_span_eq_card hu, Fintype.card_fin],
      fun x hx hx0 ↦ ?_⟩
    have hxP : x ∈ (((A.spectralPVM hA).proj (Icc (c - ((k : ℝ) + 1)) (c - 1 / ((k : ℝ) + 1)))
        measurableSet_Icc).range).comap A.domain.subtype :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hmem i) hx
    have hle := hA.re_inner_le_mul_norm_sq_of_mem_range_spectralPVM_proj measurableSet_Icc
      (fun s hs ↦ hs.2) (x := x) hxP
    have hpos : 0 < ‖(x : H)‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 fun h0 ↦ hx0 (Subtype.ext h0)) 2
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    exact hle.trans_lt (mul_lt_mul_of_pos_right (by linarith) hpos)
  · rintro ⟨L, rfl, hL⟩
    rcases Nat.eq_zero_or_pos (finrank ℂ L) with h0 | hpos
    · simp [h0]
    have : FiniteDimensional ℂ L := .of_finrank_pos hpos
    -- The projection `P_A((-∞, c))` is injective on `L`.
    let f : L →ₗ[ℂ] ((A.spectralPVM hA).proj (Iio c) measurableSet_Iio).range :=
      ((A.spectralPVM hA).proj (Iio c) measurableSet_Iio).toLinearMap.rangeRestrict.comp
        (A.domain.subtype.comp L.subtype)
    have hf : Function.Injective f := by
      refine (injective_iff_map_eq_zero f).2 fun x hx ↦ ?_
      by_contra hx0
      have hPx : (A.spectralPVM hA).proj (Iio c) measurableSet_Iio ((x : A.domain) : H) = 0 :=
        congrArg Subtype.val hx
      have hmem : ((x : A.domain) : H) ∈
          ((A.spectralPVM hA).proj (Ici c) measurableSet_Ici).range := by
        rw [ProjValMeasure.mem_range_proj_iff, compl_Ici]
        exact ((A.spectralPVM hA).diag_apply_eq_zero_iff measurableSet_Iio _).2 hPx
      exact (hL x x.property fun h ↦ hx0 (Subtype.ext h)).not_ge
        (hA.mul_norm_sq_le_re_inner_of_mem_range_spectralPVM_proj measurableSet_Ici subset_rfl hmem)
    rw [Module.finrank_eq_rank]
    exact LinearMap.rank_le_of_injective f hf

/-! ### The min-max values and the spectral measure -/

/-- The `n`-th min-max value of a self-adjoint operator is less than `c` exactly when the spectral
projection `P_A((-∞, c))` has rank more than `n`. -/
theorem minMaxValue_lt_iff (hA : IsSelfAdjoint A) {n : ℕ} {c : ℝ} :
    A.minMaxValue n < c ↔
      (n : Cardinal) < Module.rank ℂ ((A.spectralPVM hA).proj (Iio c) measurableSet_Iio).range := by
  rw [← Cardinal.natCast_add_one_le_iff, ← Nat.cast_add_one]
  exact hA.isFormalAdjoint.minMaxValue_lt_iff.trans
    hA.natCast_le_rank_range_spectralPVM_proj_Iio_iff.symm

/-- The number of natural numbers less than an extended natural number `k` is `k`. -/
private theorem encard_setOf_natCast_lt (k : ℕ∞) : {n : ℕ | (n : ℕ∞) < k}.encard = k := by
  induction k using ENat.recTopCoe with
  | top =>
    have h : {n : ℕ | (n : ℕ∞) < ⊤} = univ := eq_univ_of_forall fun n ↦ ENat.natCast_lt_top n
    rw [h, infinite_univ.encard_eq]
  | coe k =>
    have h : {n : ℕ | (n : ℕ∞) < k} = {n : ℕ | n < k} := by
      ext n
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Nat.cast_lt]
    rw [h, Set.Nat.encard_range]

/-- **The variational count.** For a self-adjoint operator `A` and a real `c`, the number of min-max
values of `A` less than `c` is the rank of the spectral projection `P_A((-∞, c))`; both are infinite
together. -/
theorem encard_setOf_minMaxValue_lt (hA : IsSelfAdjoint A) (c : ℝ) :
    {n : ℕ | A.minMaxValue n < c}.encard = Cardinal.toENat
      (Module.rank ℂ ((A.spectralPVM hA).proj (Iio c) measurableSet_Iio).range) := by
  refine (congrArg Set.encard (Set.ext fun n ↦ ?_)).trans (encard_setOf_natCast_lt _)
  exact hA.minMaxValue_lt_iff.trans Cardinal.natCast_lt_toENat.symm

end IsSelfAdjoint
