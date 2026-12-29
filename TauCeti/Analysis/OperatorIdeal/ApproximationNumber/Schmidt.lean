/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import TauCeti.Analysis.InnerProductSpace.Schmidt
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax
public import TauCeti.Topology.Order.DecreasingRearrangement.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Approximation numbers from a Schmidt series

Let `T : E →L[𝕜] F` send a Hilbert basis `(bᵢ)` of `E` to pairwise orthogonal vectors. Then
`aₙ(T)` is the `n`-th term of the decreasing rearrangement `TauCeti.decreasingRearrangement` of
the family `i ↦ ‖T bᵢ‖`: the supremum of the common lower bounds of `n + 1` distinct norms
`‖T bᵢ‖`, and of zero. The index type is arbitrary and no enumeration of the indices is chosen.
When `‖T bᵢ‖` tends to zero cofinitely, for instance when `T` is compact, this lists the norms
`‖T bᵢ‖` in nonincreasing order with multiplicity, padded by zeros. In general a rearranged term
need not be one of the norms: if `‖T bᵢ‖ = 1 - 1 / (i + 2)` for `i : ℕ`, every rearranged term
is `1`.

Both bounds come from the min–max bounds for approximation numbers. At most `n` indices have
`‖T bᵢ‖` above the `n`-th rearranged value `rₙ`, and `T` is bounded by `rₙ` on the orthogonal
complement of their span, so `aₙ(T) ≤ rₙ`. Below `rₙ` every threshold is exceeded on `n + 1`
indices, and `T` is coercive with that constant on their span, so `rₙ ≤ aₙ(T)`. Neither bound
uses compactness, and the target `F` need not be complete (a Hilbert basis already forces the
source `E` to be complete).

For a compact operator from a Hilbert space such a basis exists, and combining this with the
Schmidt series gives its singular value decomposition: countable orthonormal families `(eᵢ)` and
`(fᵢ)` and positive numbers `σᵢ → 0` with `T = ∑ᵢ σᵢ ⟪eᵢ, ·⟫ fᵢ` in operator norm, whose
decreasing rearrangement is the sequence of approximation numbers of `T`.

## Main declarations

* `HilbertBasis.singularValue_le_of_pairwise_inner_eq_zero` and
  `HilbertBasis.le_singularValue_of_pairwise_inner_eq_zero`: the upper and lower bounds for a map
  with pairwise orthogonal basis images.
* `HilbertBasis.singularValue_eq_of_pairwise_inner_eq_zero`: the approximation numbers of a map
  with finitely many nonzero, pairwise orthogonal basis images are the sorted norms `‖T bᵢ‖`.
* `HilbertBasis.singularValue_eq_decreasingRearrangement`: `aₙ(T)` is the `n`-th term of the
  decreasing rearrangement of `i ↦ ‖T bᵢ‖`.
* `Orthonormal.exists_equiv_singularValue_sum_smul_rankOne`: for orthonormal `(eᵢ)` and `(fᵢ)`, the
  approximation numbers of a finite sum `∑_{i ∈ s} cᵢ ⟪eᵢ, ·⟫ fᵢ` are the sorted magnitudes `‖cᵢ‖`,
  followed by zeros.
* `IsCompactOperator.exists_orthonormal_hasSum_rankOne`: the singular value decomposition of a
  compact operator from a Hilbert space.
* `LinearMap.HasFiniteRange.exists_orthonormal_eq_sum_smul_rankOne`: the singular value
  decomposition of a finite-rank operator from a Hilbert space, as a finite sum whose coefficients
  are its approximation numbers.

## References

* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators*,
  Translations of Mathematical Monographs 18, AMS (1969), Chapter II, §2.
* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge Studies in Advanced Mathematics 13,
  Cambridge University Press (1987), §2.11.
-/

public section

open Filter Topology InnerProductSpace
open scoped NNReal InnerProductSpace

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace HilbertBasis

variable (b : HilbertBasis ι 𝕜 E) {T : E →L[𝕜] F}

/-- **Upper bound for a diagonal map.** Let `T` send the Hilbert basis `(bᵢ)` to pairwise
orthogonal vectors. If `‖T bᵢ‖ ≤ c` for every index outside a set of at most `n` indices, then
`aₙ(T) ≤ c`. -/
theorem singularValue_le_of_pairwise_inner_eq_zero
    (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) {n : ℕ} {s : Finset ι}
    (hs : s.card ≤ n) {c : ℝ≥0} (hc : ∀ i ∉ s, ‖T (b i)‖ ≤ c) : T.singularValue n ≤ c := by
  classical
  set V := Submodule.span 𝕜 ((s.image b : Finset E) : Set E)
  have hV : Module.rank 𝕜 V ≤ n :=
    (rank_span_finset_le _).trans (by exact_mod_cast Finset.card_image_le.trans hs)
  refine (T.singularValue_le_nnnorm_comp_orthogonal hV).trans ?_
  refine NNReal.coe_le_coe.mp (ContinuousLinearMap.opNorm_le_bound _ c.val_nonneg fun x ↦ ?_)
  -- The coordinates of `x ∈ (span {bᵢ | i ∈ s})ᗮ` vanish on `s`.
  have hx : ∀ i ∈ (s : Set ι), ⟪b i, (x : E)⟫_𝕜 = 0 := fun i hi ↦
    (Submodule.mem_orthogonal _ _).mp x.property _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem b hi)))
  simpa using b.norm_apply_le_of_forall_inner_eq_zero hT hc hx

/-- **Lower bound for a diagonal map.** Let `T` send the Hilbert basis `(bᵢ)` to pairwise
orthogonal vectors. If `c ≤ ‖T bᵢ‖` for every index in a set of more than `n` indices, then
`c ≤ aₙ(T)`. -/
theorem le_singularValue_of_pairwise_inner_eq_zero
    (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) {n : ℕ} {s : Finset ι}
    (hs : n < s.card) {c : ℝ} (hc : ∀ i ∈ s, c ≤ ‖T (b i)‖) : c ≤ T.singularValue n := by
  set v : s → E := fun i ↦ b i
  have hv : LinearIndependent 𝕜 v :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  set V := Submodule.span 𝕜 (Set.range v)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have hV : (n : Cardinal) < Module.rank 𝕜 V := by
    rw [← Module.finrank_eq_rank, finrank_span_eq_card hv, Fintype.card_coe]
    exact_mod_cast hs
  refine T.le_singularValue_of_lt_rank hV fun x hx ↦ ?_
  -- The coordinates of `x ∈ span {bᵢ | i ∈ s}` vanish off `s`.
  have hx' : ∀ j ∉ (s : Set ι), ⟪b j, x⟫_𝕜 = 0 := fun j hj ↦ by
    have hle : V ≤ LinearMap.ker (innerₛₗ 𝕜 (b j)) := Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
      exact b.orthonormal.inner_eq_zero fun h ↦ hj (h ▸ i.property)
    simpa only [LinearMap.mem_ker, innerₛₗ_apply_apply] using hle hx
  exact b.mul_norm_le_norm_apply_of_forall_inner_eq_zero hT hc hx'

/-- **Approximation numbers of a finite diagonal map.** Let `T` send the Hilbert basis `(bᵢ)` to
pairwise orthogonal vectors, and let `π` list `m` indices so that the norms `‖T b_{π k}‖` are
nonincreasing and `T bᵢ = 0` at every unlisted index. Then `aₖ(T) = ‖T b_{π k}‖` for `k < m`.
From index `m` on the approximation numbers vanish: this is
`HilbertBasis.singularValue_le_of_pairwise_inner_eq_zero` with `c = 0`. -/
theorem singularValue_eq_of_pairwise_inner_eq_zero
    (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) {m : ℕ} (π : Fin m ↪ ι)
    (hπ : Antitone fun k ↦ ‖T (b (π k))‖) (h0 : ∀ i, i ∉ Set.range π → T (b i) = 0)
    (k : Fin m) : T.singularValue k = ‖T (b (π k))‖₊ := by
  refine le_antisymm (b.singularValue_le_of_pairwise_inner_eq_zero hT
    (s := (Finset.Iio k).map π) (by simp) fun i hi ↦ ?_) ?_
  · by_cases hr : i ∈ Set.range π
    · obtain ⟨j, rfl⟩ := hr
      exact hπ (by simpa using hi)
    · simp [h0 i hr]
  · exact_mod_cast b.le_singularValue_of_pairwise_inner_eq_zero hT
      (s := (Finset.Iic k).map π) (by simp) fun i hi ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact hπ (Finset.mem_Iic.mp hj)

/-- **Approximation numbers of a map with orthogonal basis images.** If `T` sends the Hilbert
basis `(bᵢ)` to pairwise orthogonal vectors, then `aₙ(T)` is the `n`-th term of the decreasing
rearrangement of the norms `‖T bᵢ‖`: the supremum of the common lower bounds of `n + 1` distinct
norms, and of zero. When `‖T bᵢ‖` tends to zero cofinitely, this lists the norms with
multiplicity, padded by zeros. -/
theorem singularValue_eq_decreasingRearrangement
    (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) (n : ℕ) :
    (T.singularValue n : ℝ) = TauCeti.decreasingRearrangement (fun i ↦ ‖T (b i)‖) n := by
  set r := TauCeti.decreasingRearrangement (fun i ↦ ‖T (b i)‖)
  have hbdd : BddAbove (Set.range fun i ↦ ‖T (b i)‖) := ⟨‖T‖, by
    rintro _ ⟨i, rfl⟩
    simpa [b.orthonormal.1 i] using T.le_opNorm (b i)⟩
  have hr0 : 0 ≤ r n := TauCeti.decreasingRearrangement_nonneg n
  refine le_antisymm ?_ (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  · -- At most `n` indices have `‖T bᵢ‖ > rₙ`, and `T` is bounded by `rₙ` on the others.
    have hfin := TauCeti.finite_setOf_decreasingRearrangement_lt hbdd n
    have := b.singularValue_le_of_pairwise_inner_eq_zero hT (s := hfin.toFinset)
      (TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd fun i hi ↦ by simpa using hi)
      (c := (r n).toNNReal) fun i hi ↦ by
        rw [Real.coe_toNNReal _ hr0]
        simpa using hi
    rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0] at this
  · -- Every threshold below `rₙ` is exceeded on `n + 1` indices.
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact ha0.le.trans (NNReal.coe_nonneg _)
    obtain ⟨u, hu, hua⟩ := (TauCeti.lt_decreasingRearrangement_iff hbdd ha0 n).mp ha
    exact b.le_singularValue_of_pairwise_inner_eq_zero hT (by omega) fun i hi ↦ (hua i hi).le

end HilbertBasis

section SingularValueDecomposition

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **Singular value decomposition of a compact operator.** A compact operator `T` from a
Hilbert space to an inner product space is the operator-norm sum `T = ∑ᵢ σᵢ ⟪eᵢ, ·⟫ fᵢ` of a
countable family of rank-one maps, where `(eᵢ)` and `(fᵢ)` are orthonormal families and the
singular values `σᵢ` are positive and tend to zero. Their decreasing rearrangement is the sequence
of approximation numbers of `T`. -/
theorem IsCompactOperator.exists_orthonormal_hasSum_rankOne {T : E →L[𝕜] F}
    (hTc : IsCompactOperator T) :
    ∃ (ι : Type u) (e : ι → E) (f : ι → F) (σ : ι → ℝ), Countable ι ∧ Orthonormal 𝕜 e ∧
      Orthonormal 𝕜 f ∧ (∀ i, 0 < σ i) ∧ Tendsto σ cofinite (𝓝 0) ∧
      HasSum (fun i ↦ (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) T ∧
      ∀ n, (T.singularValue n : ℝ) = TauCeti.decreasingRearrangement σ n := by
  obtain ⟨s, b, -, hT⟩ := hTc.exists_hilbertBasis_pairwise_inner_eq_zero
  -- Keep the basis vectors with nonzero image and normalize their images.
  set J : Set s := {i | T (b i) ≠ 0}
  have hnull := b.orthonormal.tendsto_norm_apply_cofinite hTc
  have hJ : J.Countable := by
    have h := hnull.countable_compl_preimage_ker
    rw [ker_nhds] at h
    exact h.mono fun i (hi : T (b i) ≠ 0) ↦ by simpa using hi
  have hsupp : Function.support (fun i ↦ rankOne 𝕜 (T (b i)) (b i)) ⊆ J := fun i hi h ↦
    hi (by simp [h])
  refine ⟨J, fun i ↦ b i, fun i ↦ ((‖T (b i)‖⁻¹ : ℝ) : 𝕜) • T (b i), fun i ↦ ‖T (b i)‖,
    hJ.to_subtype, b.orthonormal.comp _ Subtype.val_injective,
    TauCeti.orthonormal_inv_norm_smul_of_pairwise_inner_eq_zero (v := T ∘ b) hT,
    fun i ↦ norm_pos_iff.mpr i.property,
    hnull.comp Subtype.val_injective.tendsto_cofinite, ?_, fun n ↦ ?_⟩
  · have hterm (i : J) : ((‖T (b i)‖ : ℝ) : 𝕜) • rankOne 𝕜 (((‖T (b i)‖⁻¹ : ℝ) : 𝕜) • T (b i))
        (b i) = rankOne 𝕜 (T (b i)) (b i) := by
      have hσ : ‖T (b i)‖ ≠ 0 := norm_ne_zero_iff.mpr i.property
      ext x
      simp [smul_smul, hσ]
    simp_rw [hterm]
    exact (hasSum_subtype_iff_of_support_subset hsupp).mpr (b.hasSum_rankOne hTc hT)
  · rw [b.singularValue_eq_decreasingRearrangement hT n]
    exact (TauCeti.decreasingRearrangement_comp_subtypeVal
      (fun i hi ↦ norm_pos_iff.mp hi) n).symm

/-- **Approximation numbers of an orthogonal sum of rank-one operators.** The approximation
numbers of `∑_{i ∈ s} cᵢ ⟪eᵢ, ·⟫ fᵢ`, for orthonormal families `(eᵢ)` and `(fᵢ)`, are the magnitudes
`‖cᵢ‖` listed along some enumeration of `s`, followed by zeros. -/
theorem Orthonormal.exists_equiv_singularValue_sum_smul_rankOne {ι : Type*} {e : ι → E}
    {f : ι → F} (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f) (s : Finset ι) (c : ι → 𝕜) :
    ∃ σ : Fin s.card ≃ s,
      (∀ k : Fin s.card,
        (∑ i ∈ s, c i • rankOne 𝕜 (f i) (e i)).singularValue k = ‖c (σ k)‖₊) ∧
      ∀ n, s.card ≤ n → (∑ i ∈ s, c i • rankOne 𝕜 (f i) (e i)).singularValue n = 0 := by
  classical
  set D : E →L[𝕜] F := ∑ i ∈ s, c i • rankOne 𝕜 (f i) (e i)
  -- Enumerate `s` with nonincreasing `‖cᵢ‖`.
  set σ : Fin s.card ≃ s :=
    (Tuple.sortDesc fun k ↦ ‖c (s.equivFin.symm k)‖).trans s.equivFin.symm
  have hσ : Antitone fun k ↦ ‖c (σ k)‖ := Tuple.antitone_sortDesc fun k ↦ ‖c (s.equivFin.symm k)‖
  -- Extend `(eᵢ)` to a Hilbert basis of `E`; `D` vanishes on the added vectors.
  obtain ⟨w, b, hw, hb⟩ := he.toSubtypeRange.exists_hilbertBasis_extension
  have hDe {i : ι} (hi : i ∈ s) : D (e i) = c i • f i := by
    simp [D, orthonormal_iff_ite.1 he, hi]
  let π : Fin s.card ↪ w := ⟨fun k ↦ ⟨e (σ k), hw ⟨σ k, rfl⟩⟩, fun k l h ↦ σ.injective <|
    Subtype.ext <| he.linearIndependent.injective <| congrArg Subtype.val h⟩
  have hbπ (k : Fin s.card) : b (π k) = e (σ k) := congrFun hb (π k)
  have hπ (k : Fin s.card) : D (b (π k)) = c (σ k) • f (σ k) := by
    rw [hbπ, hDe (σ k).property]
  have h0 (j : w) (hj : j ∉ Set.range π) : D (b j) = 0 := by
    simp only [D, sum_apply, smul_apply, rankOne_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : π (σ.symm ⟨i, hi⟩) ≠ j := fun h ↦ hj ⟨_, h⟩
    have h : ⟪e i, (j : E)⟫_𝕜 = 0 := by
      simpa only [hbπ, σ.apply_symm_apply, hb] using b.orthonormal.2 hij
    simp [hb, h]
  have hD : Pairwise fun i j ↦ ⟪D (b i), D (b j)⟫_𝕜 = 0 := by
    intro i j hij
    by_cases hi : i ∈ Set.range π
    · by_cases hj : j ∈ Set.range π
      · obtain ⟨k, rfl⟩ := hi
        obtain ⟨l, rfl⟩ := hj
        have hkl : (σ k : ι) ≠ σ l := fun h ↦ hij (congrArg π (σ.injective (Subtype.ext h)))
        simp only [hπ, inner_smul_left, inner_smul_right, hf.2 hkl, mul_zero]
      · simp only [h0 j hj, inner_zero_right]
    · simp only [h0 i hi, inner_zero_left]
  have hnorm (k : Fin s.card) : ‖D (b (π k))‖ = ‖c (σ k)‖ := by
    rw [hπ, norm_smul, hf.1, mul_one]
  refine ⟨σ, fun k ↦ ?_, fun n hn ↦ ?_⟩
  · rw [b.singularValue_eq_of_pairwise_inner_eq_zero hD π (by simpa only [hnorm] using hσ) h0]
    exact NNReal.eq (by simpa only [coe_nnNorm] using hnorm k)
  · refine ContinuousLinearMap.singularValue_eq_zero_of_rank_le (le_trans ?_ (Nat.cast_le.2 hn))
    have hD' : D = ∑ i ∈ s, rankOne 𝕜 (c i • f i) (e i) := by simp [D]
    rw [hD']
    exact rank_sum_rankOne_le s (fun i ↦ c i • f i) e

/-- **Singular value decomposition of a finite-rank operator.** A bounded operator `T` of finite
rank from a Hilbert space to an inner product space is a finite sum `T = ∑ᵢ σᵢ ⟪eᵢ, ·⟫ fᵢ` with
`(eᵢ)` and `(fᵢ)` orthonormal and `σᵢ > 0`. The coefficients are the approximation numbers of `T` in
nonincreasing order: `σᵢ = aᵢ(T)`. -/
theorem LinearMap.HasFiniteRange.exists_orthonormal_eq_sum_smul_rankOne {T : E →L[𝕜] F}
    (hT : (T : E →ₗ[𝕜] F).HasFiniteRange) :
    ∃ (n : ℕ) (e : Fin n → E) (f : Fin n → F) (σ : Fin n → ℝ), Orthonormal 𝕜 e ∧
      Orthonormal 𝕜 f ∧ (∀ i, 0 < σ i) ∧ (∀ i, σ i = T.singularValue i) ∧
      T = ∑ i, (σ i : 𝕜) • rankOne 𝕜 (f i) (e i) := by
  obtain ⟨ι, e, f, σ, -, he, hf, hσ0, -, hTσ, -⟩ :=
    hT.isCompactOperator.exists_orthonormal_hasSum_rankOne
  -- Each `fᵢ = σᵢ⁻¹ T eᵢ` lies in the finite-dimensional range of `T`, so there are finitely many.
  have hfT (i : ι) : f i ∈ LinearMap.range (T : E →ₗ[𝕜] F) :=
    ⟨((σ i)⁻¹ : 𝕜) • e i, by
      rw [map_smul, ContinuousLinearMap.coe_coe, he.apply_eq_of_hasSum_smul_rankOne hTσ,
        inv_smul_smul₀ (RCLike.ofReal_ne_zero.2 (hσ0 i).ne')]⟩
  have : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) := Module.Finite.iff_fg.2 hT
  have hli : LinearIndependent 𝕜 fun i ↦ (⟨f i, hfT i⟩ : LinearMap.range (T : E →ₗ[𝕜] F)) :=
    .of_comp (Submodule.subtype _) hf.linearIndependent
  have := hli.finite
  have := Fintype.ofFinite ι
  have hTs : T = ∑ i, (σ i : 𝕜) • rankOne 𝕜 (f i) (e i) := hTσ.unique (hasSum_fintype _)
  -- Enumerate the terms in the order of the approximation numbers.
  obtain ⟨τ, hτ, -⟩ := he.exists_equiv_singularValue_sum_smul_rankOne hf Finset.univ
    fun i ↦ (σ i : 𝕜)
  rw [← hTs] at hτ
  have hinj : Function.Injective fun k ↦ (τ k : ι) := Subtype.val_injective.comp τ.injective
  refine ⟨_, fun k ↦ e (τ k), fun k ↦ f (τ k), fun k ↦ σ (τ k), he.comp _ hinj, hf.comp _ hinj,
    fun k ↦ hσ0 _, fun k ↦ ?_, ?_⟩
  · simp [hτ, abs_of_pos (hσ0 _)]
  · rw [τ.sum_comp fun i ↦ (σ i : 𝕜) • rankOne 𝕜 (f i) (e i),
      Finset.sum_coe_sort Finset.univ fun i ↦ (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)]
    exact hTs

end SingularValueDecomposition
