/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.DotProduct
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Lagrangian
import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.MulVec.Bijective

/-!
# Graph splittings of a doubled hermitian form

Let `R` be a commutative ring with an involution in which `2` is invertible, and `J` an invertible
hermitian matrix on `n`. The doubled form `diag(J, −J)` on `n ⊕ n` is split over the empty core
by the graph of every matrix `δ` preserving the form of `J` (`δᴴ J δ = J`): the frames
`k = (δ; 1)` and `l = ½ (δ J⁻¹; −J⁻¹)` are isotropic along `n` with `lᴴ diag(J, −J) k = 1`. For
`δ = 1` this is the diagonal splitting, with `k = (1; 1)` and `l = ½ (J⁻¹; −J⁻¹)`.

The Lagrangian of the graph splitting of `δ` is the graph `{(δ y, y)}`, and it determines `δ`.
Over a field, these graphs are exactly the Lagrangians of `diag(J, −J)` that contain no nonzero
vector `(x, 0)` of the first summand. In the doubling method, the space with Gram matrix
`diag(J, −J)` is the sum `V ⊕ V⁻` of a hermitian space and its negative, and its Lagrangians
outside the graphs of the rational isometries of `V` are those that the test data remove.

## Main definitions

* `TauCeti.IsotropicSplitting.graph`: the splitting of `diag(J, −J)` over an empty core with
  frames `k = (δ; 1)` and `l = ½ (δ J⁻¹; −J⁻¹)`, for `δᴴ J δ = J`.
* `TauCeti.IsotropicSplitting.doubling`: the graph splitting of `δ = 1`, with frames
  `k = (1; 1)` and `l = ½ (J⁻¹; −J⁻¹)`.

## Main results

* `TauCeti.IsotropicSplitting.mem_lagrangian_graph_iff`: a vector `v` lies in the Lagrangian of
  the graph splitting of `δ` exactly when its first half is `δ` applied to its second half.
* `TauCeti.IsotropicSplitting.lagrangian_graph_inj`: the Lagrangian of the graph splitting of `δ`
  determines `δ`.
* `TauCeti.IsotropicSplitting.exists_lagrangian_graph_eq_iff`: over a field, a Lagrangian of
  `diag(J, −J)` is the Lagrangian of a graph splitting exactly when it contains no nonzero vector
  `(x, 0)`.
* `TauCeti.IsotropicSplitting.exists_lagrangian_graph_eq_of_anisotropic`: if `J` has no nonzero
  isotropic vector, every Lagrangian of `diag(J, −J)` is the Lagrangian of a graph splitting.

## Provenance

The diagonal splitting is ported from `New.Space.diagonalSplitting` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean`, and the graph splittings and their Lagrangians
from `New.SiegelWeil.graphSplitting`, `New.SiegelWeil.graphSplitting_lagrangian_injective` and
`New.SiegelWeil.exists_graph_eq_of_zeroTerm_ne_zero` in
`src/Lib/SiegelWeil/RallisInner/Doubling.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There they are stated for the sum `V ⊕ V⁻` of
a space with adelic frame and its negative, for rational isometries `δ`, with the graph
`{(δ y, −y)}`, and the characterisation of graphs is the linear algebra inside the proof that only
graphs have a nonzero zero term at a clean datum; here they are stated for the Gram matrices over
any commutative ring with an involution in which `2` is invertible (over a field for the
characterisation), with the graph `{(δ y, y)}`. The anisotropic case is the definite branch of
`New.SiegelWeil.mul_eq_zero_of_zeroTerm_ne_zero` in the same file.
-/

public section

open Matrix

namespace TauCeti

namespace IsotropicSplitting

section CommRing

variable {R : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)] {n n₀ : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [IsEmpty n₀] {J δ : Matrix n n R}

/-- The **graph splitting** of the doubled form `diag(J, −J)` of an invertible hermitian matrix
`J` at a matrix `δ` with `δᴴ J δ = J`, over an empty core `A₀`: the isotropic frames are
`k = (δ; 1)`, whose span is the graph `{(δ y, y)}`, and `l = ½ (δ J⁻¹; −J⁻¹)`. -/
noncomputable def graph (hJ : J.IsHermitian) (hJu : IsUnit J) (A₀ : Matrix n₀ n₀ R)
    (hδ : star δ * J * δ = J) : IsotropicSplitting (fromBlocks J 0 0 (-J)) A₀ n where
  k := fromRows δ 1
  l := fromRows (δ * ((⅟2 : R) • J⁻¹)) (-((⅟2 : R) • J⁻¹))
  ι := 0
  isHermitian := hJ.fromBlocks (by simp) hJ.neg
  isUnit_core := isUnit_of_subsingleton A₀
  gram_kk := by
    rw [conjTranspose_fromRows_mul_fromBlocks_mul_fromRows, ← star_eq_conjTranspose, hδ]
    simp
  gram_ll := by
    rw [conjTranspose_fromRows_mul_fromBlocks_mul_fromRows,
      conjTranspose_mul_mul_mul_of_star_mul_mul_eq hδ]
    simp
  gram_lk := by
    have hJ' : J⁻¹ * J = 1 := nonsing_inv_mul J ((isUnit_iff_isUnit_det J).1 hJu)
    have hδ₁ : (δ * ((⅟2 : R) • J⁻¹))ᴴ * J * δ = ((⅟2 : R) • J⁻¹)ᴴ * J := by
      simpa using conjTranspose_mul_mul_mul_of_star_mul_mul_eq hδ ((⅟2 : R) • J⁻¹)
        (1 : Matrix n n R)
    rw [conjTranspose_fromRows_mul_fromBlocks_mul_fromRows, hδ₁]
    -- `star (⅟2) = ⅟2` is `star_add` with `⅟2 + ⅟2 = 1` and `star 1 = 1`.
    simp [hJ.inv.eq, hJ', ← add_smul, ← star_add, invOf_two_add_invOf_two]
  gram_ιι := Subsingleton.elim _ _
  gram_ιk := by simp
  gram_ιl := by simp
  card_eq := by simp [Fintype.card_sum, two_mul]

/-- The **diagonal splitting** of the doubled form `diag(J, −J)` of an invertible hermitian matrix
`J`, over an empty core `A₀`: the graph splitting of `δ = 1`, with isotropic frames the diagonal
`k = (1; 1)` and the antidiagonal `l = ½ (J⁻¹; −J⁻¹)`. -/
noncomputable def doubling (hJ : J.IsHermitian) (hJu : IsUnit J) (A₀ : Matrix n₀ n₀ R) :
    IsotropicSplitting (fromBlocks J 0 0 (-J)) A₀ n :=
  graph hJ hJu A₀ (δ := 1) (by simp)

variable (hJ : J.IsHermitian) (hJu : IsUnit J) (A₀ : Matrix n₀ n₀ R) (hδ : star δ * J * δ = J)

/-- The frame `k` of the graph splitting of `δ` is `(δ; 1)`. -/
@[simp]
theorem graph_k : (graph hJ hJu A₀ hδ).k = fromRows δ 1 :=
  (rfl)

/-- The frame `l` of the graph splitting of `δ` is `½ (δ J⁻¹; −J⁻¹)`. -/
@[simp]
theorem graph_l :
    (graph hJ hJu A₀ hδ).l = fromRows (δ * ((⅟2 : R) • J⁻¹)) (-((⅟2 : R) • J⁻¹)) :=
  (rfl)

/-- The core embedding of the graph splitting is zero. -/
@[simp]
theorem graph_ι : (graph hJ hJu A₀ hδ).ι = 0 :=
  (rfl)

/-- The frame `k` of the diagonal splitting is the diagonal `(1; 1)`. -/
@[simp]
theorem doubling_k : (doubling hJ hJu A₀).k = fromRows 1 1 :=
  (rfl)

/-- The frame `l` of the diagonal splitting is the antidiagonal `½ (J⁻¹; −J⁻¹)`. -/
@[simp]
theorem doubling_l : (doubling hJ hJu A₀).l = fromRows ((⅟2 : R) • J⁻¹) (-((⅟2 : R) • J⁻¹)) := by
  simp [doubling]

/-- The core embedding of the diagonal splitting is zero. -/
@[simp]
theorem doubling_ι : (doubling hJ hJu A₀).ι = 0 :=
  (rfl)

/-- The diagonal splitting is the graph splitting of `δ = 1`. -/
theorem doubling_eq_graph : doubling hJ hJu A₀ = graph hJ hJu A₀ (δ := 1) (by simp) :=
  (rfl)

/-- A vector `v` lies in the Lagrangian of the graph splitting of `δ` exactly when its first half
is `δ` applied to its second half: the Lagrangian is the graph `{(δ y, y)}`. -/
@[simp]
theorem mem_lagrangian_graph_iff {v : n ⊕ n → R} :
    v ∈ CompleteSplitting.lagrangian (graph hJ hJu 1 hδ) ↔ v ∘ Sum.inl = δ *ᵥ (v ∘ Sum.inr) := by
  rw [CompleteSplitting.lagrangian_def, LinearMap.mem_range]
  simp only [mulVecLin_apply, graph_k, fromRows_mulVec, one_mulVec]
  refine ⟨?_, fun h ↦ ⟨v ∘ Sum.inr, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    simp
  · rw [← h, Sum.elim_comp_inl_inr]

/-- **The graph determines the matrix**: the Lagrangians of the graph splittings of `δ` and `δ'`
are equal exactly when `δ = δ'`. -/
@[simp]
theorem lagrangian_graph_inj {δ' : Matrix n n R} (hδ' : star δ' * J * δ' = J) :
    CompleteSplitting.lagrangian (graph hJ hJu 1 hδ) =
      CompleteSplitting.lagrangian (graph hJ hJu 1 hδ') ↔ δ = δ' := by
  refine ⟨fun h ↦ ext_of_mulVec_single fun i ↦ ?_, fun h ↦ by subst h; rfl⟩
  -- The vector `(δ y, y)` of the first graph lies in the second.
  have hy : Sum.elim (δ *ᵥ Pi.single i 1) (Pi.single i 1) ∈
      CompleteSplitting.lagrangian (graph hJ hJu 1 hδ') := by
    rw [← h, mem_lagrangian_graph_iff]
    simp
  rw [mem_lagrangian_graph_iff] at hy
  simpa using hy

end CommRing

section Field

variable {K : Type*} [Field K] [StarRing K] [Invertible (2 : K)] {n : Type*} [Fintype n]
  [DecidableEq n] {J : Matrix n n K} {L : Submodule K (n ⊕ n → K)}

/-- **The Lagrangians that are graphs.** Over a field in which `2` is invertible, let `J` be an
invertible hermitian matrix and `L` a Lagrangian of `diag(J, −J)`. Then `L` is the Lagrangian of
the graph splitting of a matrix `δ` with `δᴴ J δ = J` exactly when the only vector of `L` of the
form `(x, 0)` is zero. -/
theorem exists_lagrangian_graph_eq_iff (hJ : J.IsHermitian) (hJu : IsUnit J)
    (hL : (fromBlocks J 0 0 (-J)).IsLagrangian L) :
    (∃ δ : Matrix n n K, ∃ hδ : star δ * J * δ = J,
        CompleteSplitting.lagrangian (graph hJ hJu 1 hδ) = L) ↔
      ∀ x : n → K, Sum.elim x 0 ∈ L → x = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨δ, hδ, rfl⟩ x hx
    rw [mem_lagrangian_graph_iff] at hx
    simpa using hx
  -- Take a complete splitting `P` with Lagrangian `L`, and write its frame `k` as `(K₁; K₂)`.
  obtain ⟨P, hP⟩ := hL.exists_completeSplitting_lagrangian_eq (hJ.fromBlocks (by simp) hJ.neg)
    (isUnit_fromBlocks_zero₂₁.2 ⟨hJu, hJu.neg⟩)
  set K₁ := P.k.toRows₁
  set K₂ := P.k.toRows₂
  have hk : P.k = fromRows K₁ K₂ := P.k.fromRows_toRows.symm
  have hmem (c : Fin (Module.finrank K L) → K) : Sum.elim (K₁ *ᵥ c) (K₂ *ᵥ c) ∈ L :=
    hP.le (by
      rw [CompleteSplitting.lagrangian_def, LinearMap.mem_range]
      exact ⟨c, by rw [mulVecLin_apply, hk, fromRows_mulVec]⟩)
  -- `K₂` is injective: `K₂ c = 0` puts `(K₁ c, 0)` in `L`, so `k c = 0`, and `k` has a left
  -- inverse.
  have hinj : Function.Injective K₂.mulVec := by
    rw [← coe_mulVecLin]
    refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
    rw [mulVecLin_apply] at hc
    have h₁ : K₁ *ᵥ c = 0 := h (K₁ *ᵥ c) (by simpa [hc] using hmem c)
    calc c = P.kCoord *ᵥ (P.k *ᵥ c) := by rw [mulVec_mulVec, P.kCoord_mul_k, one_mulVec]
      _ = 0 := by rw [hk, fromRows_mulVec, h₁, hc, Sum.elim_zero_zero, mulVec_zero]
  have hcard : Fintype.card (Fin (Module.finrank K L)) = Fintype.card n := by
    have := P.card_eq
    simp only [Fintype.card_sum, Fintype.card_of_isEmpty] at this
    omega
  -- So `K₂` is invertible, with inverse `B`; `L` lies in the graph of `δ = K₁ B`.
  obtain ⟨B, hB, hB' : B * K₂ = 1⟩ := mulVec_bijective_iff_exists_mul_eq_one_and_mul_eq_one.1
    ((mulVec_injective_iff_bijective_of_card_eq hcard.symm).1 hinj)
  have hgram : K₁ᴴ * J * K₁ = K₂ᴴ * J * K₂ := by
    have := P.gram_kk
    rwa [hk, conjTranspose_fromRows_mul_fromBlocks_mul_fromRows, Matrix.mul_neg, Matrix.neg_mul,
      add_neg_eq_zero] at this
  -- `δ` preserves the form of `J`, as `K₁ᴴ J K₁ = K₂ᴴ J K₂` and `K₂ B = 1`.
  have hδ : star (K₁ * B) * J * (K₁ * B) = J :=
    calc star (K₁ * B) * J * (K₁ * B) = Bᴴ * (K₁ᴴ * J * K₁) * B := by
          simp only [star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
      _ = (K₂ * B)ᴴ * J * (K₂ * B) := by
          rw [hgram]
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = J := by rw [hB, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  -- `L` lies in the graph of `δ`, a Lagrangian, so they are equal.
  refine ⟨K₁ * B, hδ,
    (hL.eq_of_le (CompleteSplitting.isLagrangian_lagrangian _) fun v hv ↦ ?_).symm⟩
  rw [← hP, CompleteSplitting.lagrangian_def] at hv
  obtain ⟨c, rfl⟩ := hv
  rw [mem_lagrangian_graph_iff]
  simp only [mulVecLin_apply, hk, fromRows_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    mulVec_mulVec, Matrix.mul_assoc, hB', Matrix.mul_one]

/-- **Over an anisotropic form, every Lagrangian of the doubled form is a graph.** Over a field in
which `2` is invertible, let `J` be a hermitian matrix with no nonzero isotropic vector (it is
then invertible, `Matrix.isUnit_of_anisotropic`). Then every Lagrangian of `diag(J, −J)` is
the Lagrangian of the graph splitting of a matrix `δ` with `δᴴ J δ = J`. -/
theorem exists_lagrangian_graph_eq_of_anisotropic (hJ : J.IsHermitian)
    (hJa : ∀ x : n → K, star x ⬝ᵥ J *ᵥ x = 0 → x = 0)
    (hL : (fromBlocks J 0 0 (-J)).IsLagrangian L) :
    ∃ δ : Matrix n n K, ∃ hδ : star δ * J * δ = J,
      CompleteSplitting.lagrangian (graph hJ (isUnit_of_anisotropic hJa) 1 hδ) = L :=
  -- A vector `(x, 0)` of `L` is isotropic for `diag(J, −J)`, so `x` is isotropic for `J`.
  (exists_lagrangian_graph_eq_iff hJ (isUnit_of_anisotropic hJa) hL).2 fun x hx ↦ hJa x <| by
    simpa [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using hL.dotProduct_eq_zero hx hx

end Field

end IsotropicSplitting

end TauCeti
