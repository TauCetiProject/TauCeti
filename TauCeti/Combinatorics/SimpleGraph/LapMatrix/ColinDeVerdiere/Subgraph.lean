/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.ColinDeVerdiere
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Algebra.Lie.GeneralLinear.Embedding
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# The Colin de Verdière invariant of a subgraph

If a finite graph `G` contains a copy of `H`, then `μ(H) ≤ μ(G)` for the Colin de Verdière
invariant `μ`.

## Main results

* `SimpleGraph.isOpen_setOfPred_hasStrongArnold`: the strong Arnold hypothesis is an open condition.
* `SimpleGraph.HasStrongArnold.eventually_exists_transpose_mul_mul`: if `M` satisfies the strong
  Arnold hypothesis, then every symmetric matrix near `M` agrees, at the distinct nonadjacent
  pairs, with a matrix `Aᵀ * M * A` with `A` near `1`.
* `SimpleGraph.colinDeVerdiere_mono`: the invariant is monotone in the edges.
* `SimpleGraph.IsContained.colinDeVerdiere_le`: a graph contained in `G` has at most the invariant
  of `G`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Theorem 7.3.1, p. 102,
  which states the monotonicity under minors; the case of subgraphs is proved here.
* K. Naderi, K. Pankrashkin, *Introduction to Spectral Graph Theory*, Birkhäuser, 2025, §4.8.
-/

public section

open Finset Matrix Topology

namespace SimpleGraph

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W} {M : Matrix V V ℝ}

/-! ### The strong Arnold hypothesis as an open condition and as transversality -/

/-- The strong Arnold hypothesis relative to a fixed graph is an open condition on the matrix. -/
theorem isOpen_setOfPred_hasStrongArnold (G : SimpleGraph V) :
    IsOpen {M : Matrix V V ℝ | G.HasStrongArnold M} := by
  classical
  open scoped Matrix.Norms.Elementwise in
  -- the symmetric matrices that vanish on the diagonal and on the edges
  let Q : Submodule ℝ (Matrix V V ℝ) :=
    { carrier := {X | X.IsSymm ∧ (∀ x, X x x = 0) ∧ ∀ x y, G.Adj x y → X x y = 0}
      add_mem' := fun hX hY ↦ ⟨hX.1.add hY.1, fun x ↦ by simp [hX.2.1, hY.2.1],
        fun x y h ↦ by simp [hX.2.2 x y h, hY.2.2 x y h]⟩
      zero_mem' := by simp
      smul_mem' := fun c X hX ↦ ⟨hX.1.smul c, fun x ↦ by simp [hX.2.1],
        fun x y h ↦ by simp [hX.2.2 x y h]⟩ }
  -- the restriction to `Q` of the left multiplication by `M`, which depends linearly on `M`
  let L : Matrix V V ℝ →L[ℝ] Q →L[ℝ] Matrix V V ℝ :=
    ((LinearMap.mul ℝ (Matrix V V ℝ)).compl₂ Q.subtype).toContinuousBilinearMap
  have hL (M : Matrix V V ℝ) (X : Q) : L M X = M * X := by simp [L]
  have hopen : IsOpen {M | Function.Injective (L M)} :=
    ContinuousLinearMap.isOpen_injective.preimage L.continuous
  convert hopen using 3 with M
  rw [injective_iff_map_eq_zero, hasStrongArnold_iff]
  exact ⟨fun h X hX ↦ Subtype.ext (h X X.property.1 X.property.2.1 X.property.2.2 (hL M X ▸ hX)),
    fun h X hX hd he h0 ↦ congrArg Subtype.val (h ⟨X, hX, hd, he⟩ ((hL M _).trans h0))⟩

/-- The matrices with skew-symmetric entries at the distinct nonadjacent pairs. -/
private def skewOffGraph (G : SimpleGraph V) : Submodule ℝ (Matrix V V ℝ) where
  carrier := {D | ∀ x y, x ≠ y → ¬G.Adj x y → D x y + D y x = 0}
  add_mem' hD hE x y hxy h := by
    rw [Matrix.add_apply, Matrix.add_apply, add_add_add_comm, hD x y hxy h, hE x y hxy h, add_zero]
  zero_mem' := by simp
  smul_mem' c D hD x y hxy h := by
    rw [Matrix.smul_apply, Matrix.smul_apply, ← smul_add, hD x y hxy h, smul_zero]

omit [Fintype V] in
private theorem mem_skewOffGraph {D : Matrix V V ℝ} :
    D ∈ G.skewOffGraph ↔ ∀ x y, x ≠ y → ¬G.Adj x y → D x y + D y x = 0 :=
  Iff.rfl

/-- **Transversality.** Under the strong Arnold hypothesis for a symmetric matrix `M`, every matrix
is the sum of a tangent vector `Bᵀ * M + M * B` to the congruence orbit of `M` and a matrix which is
skew-symmetric at the distinct nonadjacent pairs. -/
private theorem HasStrongArnold.exists_add_eq (h : G.HasStrongArnold M) (hM : M.IsSymm)
    (Y : Matrix V V ℝ) :
    ∃ (B : Matrix V V ℝ) (D : G.skewOffGraph), Bᵀ * M + M * B + D = Y := by
  classical
  let T : Matrix V V ℝ × G.skewOffGraph →ₗ[ℝ] Matrix V V ℝ :=
    ((LinearMap.mulRight ℝ M ∘ₗ (transposeLinearEquiv V V ℝ ℝ).toLinearMap) +
      LinearMap.mulLeft ℝ M).coprod G.skewOffGraph.subtype
  have hT (B : Matrix V V ℝ) (D : G.skewOffGraph) : T (B, D) = Bᵀ * M + M * B + D := by simp [T]
  suffices hr : LinearMap.range T = ⊤ by
    obtain ⟨⟨B, D⟩, hBD⟩ := LinearMap.range_eq_top.1 hr Y
    exact ⟨B, D, (hT B D).symm.trans hBD⟩
  -- otherwise a nonzero functional `φ` vanishes on the range
  by_contra hr
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hr)
  have hφT (B : Matrix V V ℝ) (D : G.skewOffGraph) : φ (Bᵀ * M + M * B + D) = 0 :=
    hker ⟨(B, D), hT B D⟩
  have hφD {D : Matrix V V ℝ} (hD : D ∈ G.skewOffGraph) : φ D = 0 := by
    simpa using hφT 0 ⟨D, hD⟩
  have hφt (B : Matrix V V ℝ) : φ Bᵀ = φ B := by
    rw [← sub_eq_zero, ← map_sub]
    exact hφD (mem_skewOffGraph.2 fun x y _ _ ↦ by simp)
  have hφM (B : Matrix V V ℝ) : φ (M * B) = 0 := by
    have h1 := hφT B 0
    have h2 := hφt (M * B)
    rw [transpose_mul, hM.eq] at h2
    rw [Submodule.coe_zero, add_zero, map_add, h2] at h1
    linarith
  -- its matrix `X` contradicts the strong Arnold hypothesis
  let X : Matrix V V ℝ := of fun x y ↦ φ (single x y 1)
  have hX : X = 0 := by
    refine hasStrongArnold_iff.1 h X ?_ (fun x ↦ ?_) (fun x y hxy ↦ ?_) ?_
    · ext x y
      simpa [X] using hφt (single x y 1)
    · refine hφD (mem_skewOffGraph.2 fun a b hab _ ↦ ?_)
      grind
    · refine hφD (mem_skewOffGraph.2 fun a b _ hab ↦ ?_)
      have := hxy.symm
      grind
    · ext x y
      have hsum : M * single x y 1 = ∑ z, M x z • single z y 1 := by
        ext a b
        simp [Matrix.sum_apply, single_apply, Matrix.mul_apply, hM.apply, ite_and]
      simpa [hsum, X, Matrix.mul_apply, -smul_single] using hφM (single x y 1)
  refine hφ (Matrix.ext_linearMap _ fun x y ↦ LinearMap.ext_ring ?_)
  simpa [X] using congrFun (congrFun hX x) y

variable [DecidableEq V]

/-- Let `M` satisfy the strong Arnold hypothesis relative to `G`. For every neighbourhood `U` of the
identity, every symmetric matrix `N` close enough to `M` agrees at the distinct nonadjacent pairs
with a matrix `Aᵀ * M * A`, where `A ∈ U`. If `M` is not symmetric, there is no such `N`. -/
theorem HasStrongArnold.eventually_exists_transpose_mul_mul (h : G.HasStrongArnold M)
    {U : Set (Matrix V V ℝ)} (hU : U ∈ 𝓝 1) :
    ∀ᶠ N in 𝓝 M, N.IsSymm → ∃ A ∈ U, ∀ x y, x ≠ y → ¬G.Adj x y → (Aᵀ * M * A) x y = N x y := by
  by_cases hM : M.IsSymm
  swap
  · have hclosed : IsClosed {N : Matrix V V ℝ | N.IsSymm} :=
      isClosed_eq (by fun_prop) continuous_id
    filter_upwards [hclosed.isOpen_compl.mem_nhds hM] with N hN hN' using absurd hN' hN
  open scoped Matrix.Norms.Elementwise in
  -- `Φ (A, D) = Aᵀ M A + D` is a submersion at `(1, 0)`
  let Φ : Matrix V V ℝ × G.skewOffGraph → Matrix V V ℝ := fun p ↦ p.1ᵀ * M * p.1 + p.2
  let b : Matrix V V ℝ →L[ℝ] Matrix V V ℝ →L[ℝ] Matrix V V ℝ :=
    (LinearMap.mul ℝ _ ∘ₗ LinearMap.mulRight ℝ M ∘ₗ
      (transposeLinearEquiv V V ℝ ℝ).toLinearMap).toContinuousBilinearMap
  have hb (A B : Matrix V V ℝ) : b A B = Aᵀ * M * B := by simp [b]
  have hΦ : HasStrictFDerivAt Φ _ (1, 0) :=
    ((b.isBoundedBilinearMap.hasStrictFDerivAt (1, 1)).comp (1, (0 : G.skewOffGraph))
      ((ContinuousLinearMap.fst ℝ (Matrix V V ℝ) G.skewOffGraph).prod
        (ContinuousLinearMap.fst ℝ _ _)).hasStrictFDerivAt).add
    (G.skewOffGraph.subtypeL ∘L ContinuousLinearMap.snd ℝ (Matrix V V ℝ) _).hasStrictFDerivAt
  have hmap := hΦ.map_nhds_eq_of_surj <| LinearMap.range_eq_top.2 fun Y ↦ by
    obtain ⟨B, D, hBD⟩ := h.exists_add_eq hM Y
    have hd : b.isBoundedBilinearMap.deriv (1, 1) (B, B) = b 1 B + b B 1 :=
      b.isBoundedBilinearMap.deriv_apply ..
    refine ⟨(B, D), (congrArg (· + (D : Matrix V V ℝ)) hd).trans ?_⟩
    simp only [hb, ← hBD, transpose_one, Matrix.one_mul, Matrix.mul_one, add_comm (M * B)]
  -- so the images of the pairs `(A, D)` with `A ∈ U` contain every matrix near `Φ (1, 0) = M`
  have hM0 : Φ (1, 0) = M := by simp [Φ]
  rw [hM0] at hmap
  have hW : {p : Matrix V V ℝ × G.skewOffGraph | p.1 ∈ U} ∈ 𝓝 (1, 0) := continuousAt_fst hU
  filter_upwards [hmap ▸ Filter.image_mem_map hW]
  rintro _ ⟨⟨A, D⟩, hA, rfl⟩ hN
  -- the difference `D` is symmetric, and skew-symmetric at the nonadjacent pairs, so `0` there
  have hD : (D : Matrix V V ℝ).IsSymm := by
    have hA' : (Aᵀ * M * A).IsSymm := by
      simpa using hM.mul_mul_transpose Aᵀ
    simpa [Φ] using hN.sub hA'
  refine ⟨A, hA, fun x y hxy h ↦ ?_⟩
  have h0 := mem_skewOffGraph.1 D.property x y hxy h
  rw [hD.apply x y] at h0
  simp only [Φ, Matrix.add_apply]
  linarith

/-! ### Monotonicity in the edges -/

/-- **Monotonicity in the edges**: adding edges does not decrease the Colin de Verdière
invariant. -/
@[gcongr]
theorem colinDeVerdiere_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₁.colinDeVerdiere ≤ G₂.colinDeVerdiere := by
  classical
  refine colinDeVerdiere_le_iff.2 fun M hM ↦ ?_
  have hL := isGeneralizedLaplacian_of_mem_colinDeVerdiereMatrices hM
  obtain ⟨-, h1, hs⟩ := (mem_colinDeVerdiereMatrices_iff hL.isHermitian).1 hM
  -- near the identity, `Aᵀ * M * A` stays negative on the edges of `G₁` and satisfies the strong
  -- Arnold hypothesis, and `A` is invertible
  have hc : Continuous fun A : Matrix V V ℝ ↦ Aᵀ * M * A := by fun_prop
  have hc1 : (1 : Matrix V V ℝ)ᵀ * M * 1 = M := by simp
  have hU : ∀ᶠ A in 𝓝 (1 : Matrix V V ℝ), A.det ≠ 0 ∧
      (∀ x y, G₁.Adj x y → (Aᵀ * M * A) x y < 0) ∧ G₁.HasStrongArnold (Aᵀ * M * A) := by
    refine (Continuous.matrix_det continuous_id).continuousAt.eventually_ne (by simp) |>.and
      (.and ?_ (hc.continuousAt ((isOpen_setOfPred_hasStrongArnold G₁).mem_nhds (by rwa [hc1]))))
    refine Filter.eventually_all.2 fun x ↦ Filter.eventually_all.2 fun y ↦
      Filter.eventually_imp_distrib_left.2 fun hxy ↦ ?_
    exact (hc.matrix_elem x y).continuousAt.eventually_lt_const (by
      simpa using hL.neg_of_adj hxy)
  -- perturb `M` by `-t` on the new edges
  have ht : Filter.Tendsto (fun t : ℝ ↦ M - t • (G₂ \ G₁).adjMatrix ℝ) (𝓝[>] 0) (𝓝 M) := by
    refine Filter.Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp))
      nhdsWithin_le_nhds
  obtain ⟨t, hA, ht0⟩ := ((ht.eventually
    (hs.eventually_exists_transpose_mul_mul hU)).and self_mem_nhdsWithin).exists
  obtain ⟨A, ⟨hdet, hneg, hsA⟩, hA⟩ := hA (hL.isSymm.sub ((isSymm_adjMatrix _).smul t))
  have hAu : IsUnit A := (isUnit_iff_isUnit_det A).2 hdet.isUnit
  have hherm : (Aᵀ * M * A).IsHermitian := by
    simpa using isHermitian_conjTranspose_mul_mul A hL.isHermitian
  have hmem : Aᵀ * M * A ∈ G₂.colinDeVerdiereMatrices := by
    refine (mem_colinDeVerdiereMatrices_iff hherm).2
      ⟨⟨hherm, fun x y hxy ↦ ?_, fun x y hne hxy ↦ ?_⟩, ?_, hsA.mono h⟩
    · by_cases h' : G₁.Adj x y
      · exact hneg x y h'
      · simpa [hA x y hxy.ne h', hL.eq_zero_of_not_adj hxy.ne h', hxy, h'] using ht0
    · have h' : ¬G₁.Adj x y := fun h' ↦ hxy (h h')
      simp [hA x y hne h', hL.eq_zero_of_not_adj hne h', hxy]
    · rw [← h1, ← hL.isHermitian.card_neg_eigenvalues_conjTranspose_mul_mul hAu]
      simp only [conjTranspose_eq_transpose_of_trivial]
  have hrank : (Aᵀ * M * A).rank = M.rank := by
    rw [rank_mul_eq_left_of_isUnit_det _ _ hdet.isUnit,
      rank_mul_eq_right_of_isUnit_det _ _ (by simpa using hdet.isUnit)]
  exact hrank ▸ card_sub_rank_le_colinDeVerdiere hmem

/-! ### Extension to a larger vertex set -/

section Extension

variable [Fintype W] [DecidableEq W] {M : Matrix W W ℝ} {f : W ↪ V}

/-- The matrix with `M a b` at `(f a, f b)`, with `1` at the diagonal entries outside the range of
`f`, and with `0` elsewhere. -/
private noncomputable def extendByOne (f : W ↪ V) (M : Matrix W W ℝ) : Matrix V V ℝ :=
  TauCeti.glEmbedding ℝ f M + diagonal ((Set.range f)ᶜ.indicator 1)

private theorem extendByOne_apply_apply (a b : W) : extendByOne f M (f a) (f b) = M a b := by
  simp [extendByOne, diagonal_apply]

private theorem extendByOne_apply_of_notMem {x : V} (hx : x ∉ Set.range f) (y : V) :
    extendByOne f M x y = (1 : Matrix V V ℝ) x y := by
  rw [extendByOne, Matrix.add_apply,
    TauCeti.glEmbedding_apply_apply_of_notMem_range_left f M hx, zero_add, diagonal_apply,
    Matrix.one_apply, Set.indicator_of_mem (Set.mem_compl hx), Pi.one_apply]

private theorem isSymm_extendByOne (hM : M.IsSymm) : (extendByOne f M).IsSymm := by
  refine IsSymm.add ?_ (isSymm_diagonal _)
  simpa [TauCeti.glEmbedding_apply] using hM.mul_mul_transpose ((1 : Matrix V V ℝ).submatrix id f)

/-- The quadratic form of the extension. -/
private theorem dotProduct_extendByOne_mulVec (v : V → ℝ) : v ⬝ᵥ extendByOne f M *ᵥ v =
    (v ∘ f) ⬝ᵥ M *ᵥ (v ∘ f) + ∑ x, (Set.range f)ᶜ.indicator 1 x * v x ^ 2 := by
  have h : (1 : Matrix V V ℝ).submatrix f id *ᵥ v = v ∘ f := by
    ext a
    simp [mulVec, dotProduct, Matrix.one_apply]
  have h' : v ᵥ* (1 : Matrix V V ℝ).submatrix id f = v ∘ f := by
    ext a
    simp [vecMul, dotProduct, Matrix.one_apply]
  rw [extendByOne, add_mulVec, dotProduct_add, TauCeti.glEmbedding_apply, ← mulVec_mulVec, h,
    ← mulVec_mulVec, dotProduct_mulVec, h', dotProduct]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mulVec_diagonal]
  ring

private theorem rank_extendByOne_le : (extendByOne f M).rank + Fintype.card W ≤
    M.rank + Fintype.card V := by
  classical
  have h1 : (TauCeti.glEmbedding ℝ f M).rank ≤ M.rank := by
    rw [TauCeti.glEmbedding_apply]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have h2 := rank_diagonal_indicator_one (K := ℝ) (Set.range f)ᶜ
  rw [Fintype.card_compl_set, Set.card_range_of_injective f.injective] at h2
  have h3 := rank_add_le (TauCeti.glEmbedding ℝ f M) (diagonal ((Set.range f)ᶜ.indicator 1))
  have h4 := Fintype.card_le_of_embedding f
  rw [extendByOne]
  omega

private theorem hasStrongArnold_extendByOne (h : H.HasStrongArnold M) :
    (H.map f).HasStrongArnold (extendByOne f M) := by
  refine hasStrongArnold_iff.2 fun X hX hd he h0 ↦ ?_
  -- the rows of `X` outside the range vanish
  have hrow {x : V} (hx : x ∉ Set.range f) (y : V) : X x y = 0 := by
    have h1 : (extendByOne f M * X) x y = ((1 : Matrix V V ℝ) * X) x y := by
      simp only [Matrix.mul_apply, extendByOne_apply_of_notMem hx]
    rw [← Matrix.one_mul X, ← h1, h0, Matrix.zero_apply]
  have hsub : X.submatrix f f = 0 := by
    refine hasStrongArnold_iff.1 h _ (hX.submatrix f) (fun a ↦ hd _)
      (fun a b hab ↦ he _ _ (map_adj_apply.2 hab)) ?_
    ext a b
    refine Eq.trans ?_ (congrFun (congrFun h0 (f a)) (f b))
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_of_injective f f.injective _ _ (fun z hz ↦ by rw [hrow hz, mul_zero])
      fun c ↦ by rw [extendByOne_apply_apply, submatrix_apply]
  ext x y
  by_cases hx : x ∈ Set.range f
  · by_cases hy : y ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact congrFun (congrFun hsub a) b
    · rw [← hX.apply, hrow hy, Matrix.zero_apply]
  · rw [hrow hx, Matrix.zero_apply]

private theorem isGeneralizedLaplacian_extendByOne (hM : H.IsGeneralizedLaplacian M) :
    (H.map f).IsGeneralizedLaplacian (extendByOne f M) where
  isHermitian := isHermitian_iff_isSymm.2 (isSymm_extendByOne hM.isSymm)
  neg_of_adj := by
    rintro _ _ ⟨-, a, b, hab, rfl, rfl⟩
    rw [extendByOne_apply_apply]
    exact hM.neg_of_adj hab
  eq_zero_of_not_adj x y hxy h := by
    by_cases hx : x ∈ Set.range f
    · by_cases hy : y ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        rw [extendByOne_apply_apply]
        exact hM.eq_zero_of_not_adj (fun h ↦ hxy (congrArg f h)) (map_adj_apply.not.1 h)
      · rw [← (isSymm_extendByOne hM.isSymm).apply, extendByOne_apply_of_notMem hy,
          Matrix.one_apply_ne' hxy]
    · rw [extendByOne_apply_of_notMem hx, Matrix.one_apply_ne hxy]

/-- Extending a Colin de Verdière matrix of `H` by ones on the diagonal gives one of the image of
`H` under an embedding of its vertices. -/
private theorem extendByOne_mem_colinDeVerdiereMatrices (hM : M ∈ H.colinDeVerdiereMatrices) :
    extendByOne f M ∈ (H.map f).colinDeVerdiereMatrices := by
  have hL := isGeneralizedLaplacian_of_mem_colinDeVerdiereMatrices hM
  obtain ⟨-, h1, hs⟩ := (mem_colinDeVerdiereMatrices_iff hL.isHermitian).1 hM
  have hL' := isGeneralizedLaplacian_extendByOne (f := f) hL
  refine (mem_colinDeVerdiereMatrices_iff hL'.isHermitian).2
    ⟨hL', ?_, hasStrongArnold_extendByOne hs⟩
  rw [← h1]
  refine le_antisymm
    (hL'.isHermitian.card_neg_eigenvalues_le_of_re_dotProduct_le hL.isHermitian
      (LinearMap.funLeft ℝ ℝ f) fun v ↦ ?_)
    (hL.isHermitian.card_neg_eigenvalues_le_of_re_dotProduct_le hL'.isHermitian
      (Function.ExtendByZero.linearMap ℝ ℝ f) fun w ↦ ?_)
  · simp only [star_trivial, RCLike.re_to_real, dotProduct_extendByOne_mulVec]
    refine le_add_of_nonneg_right (sum_nonneg fun x _ ↦ mul_nonneg ?_ (sq_nonneg _))
    rw [Set.indicator_apply]
    split_ifs <;> simp
  · have hw : Function.ExtendByZero.linearMap ℝ ℝ f w ∘ f = w := by
      ext a
      simp [f.injective.extend_apply]
    have h0 : ∑ x, (Set.range f)ᶜ.indicator 1 x *
        Function.ExtendByZero.linearMap ℝ ℝ f w x ^ 2 = 0 := by
      refine sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x ∈ Set.range f
      · simp [hx]
      · simp [Function.extend_apply' w (0 : V → ℝ) x hx]
    simp only [star_trivial, RCLike.re_to_real, dotProduct_extendByOne_mulVec, hw, h0, add_zero,
      le_refl]

/-- **Subgraphs**: if `G` contains a copy of `H`, that is, if there is an injective homomorphism
from `H` to `G`, then `μ(H) ≤ μ(G)`. -/
theorem IsContained.colinDeVerdiere_le (h : H ⊑ G) : H.colinDeVerdiere ≤ G.colinDeVerdiere := by
  obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.1 h
  refine le_trans (colinDeVerdiere_le_iff.2 fun M hM ↦ ?_)
    (colinDeVerdiere_mono (map_le_iff_le_comap.2 hf))
  have h1 := card_sub_rank_le_colinDeVerdiere (extendByOne_mem_colinDeVerdiereMatrices (f := f) hM)
  have h2 := rank_extendByOne_le (f := f) (M := M)
  omega

end Extension

end SimpleGraph
