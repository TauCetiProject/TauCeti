/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
public import TauCeti.Analysis.InnerProductSpace.Trace.Projection
import TauCeti.Data.Fin.StrictMono

/-!
# Wielandt's minimax principle

Let `T` be a symmetric operator on an inner product space of finite dimension `n`, with
eigenvalues `λ₀ ≥ ⋯ ≥ λ_{n-1}`, and let `i₀ < ⋯ < i_{k-1}` be indices in `Fin n`. Wielandt's
minimax principle states that `∑ⱼ λ_{iⱼ}` is the maximum, over increasing flags `M` with
`dim Mⱼ = iⱼ + 1`, of the minimum of `∑ⱼ re ⟪T xⱼ, xⱼ⟫` over orthonormal families with
`xⱼ ∈ Mⱼ`.

The proof rests on a lemma about flags of complementary dimensions: an increasing flag `V` with
`dim Vⱼ = iⱼ + 1` and a decreasing flag `W` with `dim Wⱼ = n - iⱼ` carry orthonormal families
`vⱼ ∈ Vⱼ` and `wⱼ ∈ Wⱼ` with the same span. We prove it in a subspace form: a `k`-dimensional
subspace `U` meets `Vⱼ` in dimension at least `j + 1` and `Wⱼ` in dimension at least `k - j`
(`TauCeti.exists_submodule_le_finrank_inf`), and orthonormal families are then chosen inside `U`,
one vector at a time (`TauCeti.exists_orthonormal_mem_span_eq`). Two orthonormal families with
the same span give the same sum `∑ ⟪T x, x⟫` (`Orthonormal.sum_inner_apply_self_eq_of_span_eq`),
which transfers the eigenvalue bounds from one family to the other.

Wielandt's principle for compressions replaces `∑ⱼ re ⟪T xⱼ, xⱼ⟫` by `Φ (μ₀, …, μ_{k-1})`, where
`μ₀ ≥ ⋯ ≥ μ_{k-1}` are the eigenvalues of a compression `S` of `T` along a linear isometry
`ι : G → E` onto the span of the `xⱼ` (so `⟪S y, y⟫ = ⟪T (ι y), ι y⟫`), and `Φ` is monotone on
the `k`-tuples from an order-connected set `I` that contains the eigenvalues of `T`. The same two
flags work. For the eigenvector flag, `x₀, …, xⱼ` lie in `Mⱼ`, so `λ_{iⱼ}(T) ≤ μⱼ`; for an
arbitrary flag, the family `w` of the flag lemma has `wⱼ, …, w_{k-1}` in `Wⱼ`, so
`μⱼ ≤ λ_{iⱼ}(T)`. Both bounds come from one dimension count in the domain of `ι`.

## Main statements

* `TauCeti.exists_orthonormal_span_eq`: the flag lemma.
* `LinearMap.IsSymmetric.wielandt_minimax`: Wielandt's minimax principle. The eigenvector flag
  attains the value, and every flag carries an orthonormal family at which the sum is at most
  the value.
* `LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Iic` and
  `LinearMap.IsSymmetric.eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Ici`: the
  two eigenvalue bounds for a compression.
* `LinearMap.IsSymmetric.wielandt_minimax_compression`: Wielandt's principle for compressions.

## References

* R. Bhatia, *Matrix Analysis*, Springer GTM 169 (1997), Thm III.3.2, p. 66,
  Thm III.3.5, p. 67, and Ex III.3.7, p. 68.
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace TauCeti

section Orthonormal

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Flags of complementary dimensions.** If `V` is an increasing flag with
`dim V j = i j + 1` and `W` a decreasing flag with `dim W j = n - i j`, there are orthonormal
families `v j ∈ V j` and `w j ∈ W j` spanning the same subspace. -/
theorem exists_orthonormal_span_eq {n k : ℕ} (hn : finrank 𝕜 E = n) {i : Fin k → Fin n}
    (hi : StrictMono i) {V W : Fin k → Submodule 𝕜 E} (hV : Monotone V) (hW : Antitone W)
    (hVd : ∀ j, finrank 𝕜 (V j) = i j + 1) (hWd : ∀ j, finrank 𝕜 (W j) = n - i j) :
    ∃ v w : Fin k → E, Orthonormal 𝕜 v ∧ Orthonormal 𝕜 w ∧ (∀ j, v j ∈ V j) ∧
      (∀ j, w j ∈ W j) ∧ Submodule.span 𝕜 (Set.range v) = Submodule.span 𝕜 (Set.range w) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨Fin.elim0, Fin.elim0, by simp [Orthonormal], by simp [Orthonormal],
      fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩
  have : FiniteDimensional 𝕜 E :=
    Module.finite_of_finrank_pos (hn ▸ Nat.zero_lt_of_lt (i ⟨0, hk⟩).isLt)
  obtain ⟨U, _, hU, -, hUVW⟩ := exists_submodule_le_finrank_inf hV hW fun j l hjl ↦ by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V l) (W j)
    have h2 := (V l ⊔ W j).finrank_le
    have h3 := hVd l
    have h4 := hWd j
    have h5 := (Fin.val_strictMono.comp hi).add_sub_le_nat hjl
    simp only [Function.comp_apply] at h5
    omega
  obtain ⟨v, hv, hvV, hvU⟩ := exists_orthonormal_mem_span_eq hU fun j ↦ (hUVW j).1
  obtain ⟨w, hw, hwW, hwU⟩ := exists_orthonormal_mem_span_eq hU (X := W ∘ Fin.rev)
    fun j ↦ by
      have := (hUVW (Fin.rev j)).2
      simp only [Fin.val_rev, Function.comp_apply] at this ⊢
      omega
  refine ⟨v, w ∘ Fin.rev, hv, hw.comp _ Fin.rev_injective, hvV, fun j ↦ by
    simpa using hwW (Fin.rev j), ?_⟩
  rw [hvU, Fin.rev_surjective.range_comp, hwU]

end Orthonormal

end TauCeti

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Wielandt's minimax principle.** For indices `i 0 < ⋯ < i (k-1)`, the sum
`∑ⱼ λ_{i j}(T)` is the maximum over increasing flags `M` with `dim M j = i j + 1` of the minimum
of `∑ⱼ re ⟪T xⱼ, xⱼ⟫` over orthonormal `xⱼ ∈ M j`: the eigenvector flag attains it, and every
flag carries an orthonormal family at which the sum is at most it. -/
theorem wielandt_minimax {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {n k : ℕ}
    (hn : finrank 𝕜 E = n) {i : Fin k → Fin n} (hi : StrictMono i) :
    (∃ M : Fin k → Submodule 𝕜 E, Monotone M ∧ (∀ j, finrank 𝕜 (M j) = i j + 1) ∧
      ∀ x : Fin k → E, Orthonormal 𝕜 x → (∀ j, x j ∈ M j) →
        ∑ j, hT.eigenvalues hn (i j) ≤ ∑ j, RCLike.re ⟪T (x j), x j⟫_𝕜) ∧
    ∀ M : Fin k → Submodule 𝕜 E, Monotone M → (∀ j, finrank 𝕜 (M j) = i j + 1) →
      ∃ x : Fin k → E, Orthonormal 𝕜 x ∧ (∀ j, x j ∈ M j) ∧
        ∑ j, RCLike.re ⟪T (x j), x j⟫_𝕜 ≤ ∑ j, hT.eigenvalues hn (i j) := by
  set b := hT.eigenvectorBasis hn
  -- The eigenvector flag `M j = span {b s | s ≤ i j}` attains the value.
  refine ⟨⟨fun j ↦ b.spanIndices ↑(Finset.Iic (i j)), fun j l hjl ↦ b.spanIndices_mono
    (Finset.coe_subset.2 (Finset.Iic_subset_Iic.2 (hi.monotone hjl))), fun j ↦ by
      rw [b.finrank_spanIndices, Fin.card_Iic], fun x hx hxM ↦
      Finset.sum_le_sum fun j _ ↦ ?_⟩, fun M hM hMd ↦ ?_⟩
  · have := hT.le_re_inner_apply_self_of_mem_spanIndices hn (c := hT.eigenvalues hn (i j))
      (fun s hs ↦ hT.eigenvalues_antitone hn (by simpa using hs)) (hxM j)
    rwa [hx.1 j, one_pow, mul_one] at this
  -- For an arbitrary flag, compare with the flag `W j = span {b s | i j ≤ s}`.
  obtain ⟨v, w, hv, hw, hvM, hwW, hvw⟩ := TauCeti.exists_orthonormal_span_eq hn hi hM
    (W := fun j ↦ b.spanIndices ↑(Finset.Ici (i j)))
    (fun j l hjl ↦ b.spanIndices_mono
      (Finset.coe_subset.2 (Finset.Ici_subset_Ici.2 (hi.monotone hjl)))) hMd
    fun j ↦ by rw [b.finrank_spanIndices, Fin.card_Ici]
  refine ⟨v, hv, hvM, ?_⟩
  have hsum := congrArg RCLike.re (hv.sum_inner_apply_self_eq_of_span_eq hw hvw T)
  simp only [map_sum] at hsum
  rw [hsum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have := hT.re_inner_apply_self_le_of_mem_spanIndices hn (c := hT.eigenvalues hn (i j))
    (fun s hs ↦ hT.eigenvalues_antitone hn (by simpa using hs)) (hwW j)
  rwa [hw.1 j, one_pow, mul_one] at this

end LinearMap.IsSymmetric

/-! ### Wielandt's principle for compressions -/

/-- If the members `x m`, `m ∈ s`, of a linearly independent family lie in the range of a linear
map `f : V → W` and in a subspace `X`, and `dim V < #s + dim Y`, then `Y` has a nonzero vector `z`
with `f z ∈ X`. -/
private theorem exists_ne_zero_mem_of_mem_range_inf {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) {k : ℕ} {x : Fin k → W} (hx : LinearIndependent K x) {s : Finset (Fin k)}
    {X : Submodule K W} (hxX : ∀ m ∈ s, x m ∈ LinearMap.range f ⊓ X) {Y : Submodule K V}
    (hdim : finrank K V < s.card + finrank K Y) :
    ∃ z ∈ Y, z ≠ 0 ∧ f z ∈ X := by
  -- The span of the `x m`, `m ∈ s`, has dimension `#s` and lies in `f (f⁻¹ X)`.
  have hle : Submodule.span K (Set.range (x ∘ ((↑) : s → Fin k))) ≤ (X.comap f).map f := by
    rw [Submodule.map_comap_eq]
    exact Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact hxX m m.property)
  have hcard := finrank_span_eq_card (hx.comp ((↑) : s → Fin k) Subtype.val_injective)
  rw [Fintype.card_coe] at hcard
  have hX := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le f (X.comap f))
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.inf_ne_bot_of_finrank_lt (V := X.comap f) (W := Y) (by omega))
  exact ⟨z, (Submodule.mem_inf.1 hz).2, hz0, Submodule.mem_comap.1 (Submodule.mem_inf.1 hz).1⟩

namespace LinearMap.IsSymmetric

universe u

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
  {n k : ℕ} {T : E →ₗ[𝕜] E} {S : F →ₗ[𝕜] F}

/-- **Compressions, lower bound.** Let `S` be the compression of the symmetric operator `T`
along a linear isometry `ι` from a space of dimension `k`, and let `x` be a linearly independent
family. If, for each `m ≤ j`, `x m` lies in the range of `ι` and in the span of the eigenvectors
of `T` with index at most `l`, then `λ_l(T) ≤ λ_j(S)`. -/
theorem eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Iic (hT : T.IsSymmetric)
    (hS : S.IsSymmetric) (hE : finrank 𝕜 E = n) (hF : finrank 𝕜 F = k) (ι : F →ₗᵢ[𝕜] E)
    (hST : ∀ x, ⟪S x, x⟫_𝕜 = ⟪T (ι x), ι x⟫_𝕜) {x : Fin k → E} (hx : LinearIndependent 𝕜 x)
    {j : Fin k} (hxι : ∀ m ≤ j, x m ∈ LinearMap.range ι.toLinearMap) {l : Fin n}
    (hxl : ∀ m ≤ j, x m ∈ (hT.eigenvectorBasis hE).spanIndices ↑(Finset.Iic l)) :
    hT.eigenvalues hE l ≤ hS.eigenvalues hF j := by
  obtain ⟨z, hzY, hz0, hzX⟩ := exists_ne_zero_mem_of_mem_range_inf ι.toLinearMap hx
    (s := Finset.Iic j) (fun m hm ↦ ⟨hxι m (Finset.mem_Iic.1 hm), hxl m (Finset.mem_Iic.1 hm)⟩)
    (Y := (hS.eigenvectorBasis hF).spanIndices ↑(Finset.Ici j)) (by
      rw [(hS.eigenvectorBasis hF).finrank_spanIndices, Fin.card_Iic, Fin.card_Ici, hF]
      omega)
  have hT' := hT.le_re_inner_apply_self_of_mem_spanIndices hE
    (fun s hs ↦ hT.eigenvalues_antitone hE (by simpa using hs)) hzX
  have hS' := hS.re_inner_apply_self_le_of_mem_spanIndices hF
    (fun s hs ↦ hS.eigenvalues_antitone hF (by simpa using hs)) hzY
  rw [LinearIsometry.coe_toLinearMap, ← hST, ι.norm_map] at hT'
  exact le_of_mul_le_mul_right (hT'.trans hS') (pow_pos (norm_pos_iff.2 hz0) 2)

/-- **Compressions, upper bound.** Let `S` be the compression of the symmetric operator `T`
along a linear isometry `ι` from a space of dimension `k`, and let `x` be a linearly independent
family. If, for each `m ≥ j`, `x m` lies in the range of `ι` and in the span of the eigenvectors
of `T` with index at least `l`, then `λ_j(S) ≤ λ_l(T)`. -/
theorem eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Ici (hT : T.IsSymmetric)
    (hS : S.IsSymmetric) (hE : finrank 𝕜 E = n) (hF : finrank 𝕜 F = k) (ι : F →ₗᵢ[𝕜] E)
    (hST : ∀ x, ⟪S x, x⟫_𝕜 = ⟪T (ι x), ι x⟫_𝕜) {x : Fin k → E} (hx : LinearIndependent 𝕜 x)
    {j : Fin k} (hxι : ∀ m ≥ j, x m ∈ LinearMap.range ι.toLinearMap) {l : Fin n}
    (hxl : ∀ m ≥ j, x m ∈ (hT.eigenvectorBasis hE).spanIndices ↑(Finset.Ici l)) :
    hS.eigenvalues hF j ≤ hT.eigenvalues hE l := by
  obtain ⟨z, hzY, hz0, hzX⟩ := exists_ne_zero_mem_of_mem_range_inf ι.toLinearMap hx
    (s := Finset.Ici j) (fun m hm ↦ ⟨hxι m (Finset.mem_Ici.1 hm), hxl m (Finset.mem_Ici.1 hm)⟩)
    (Y := (hS.eigenvectorBasis hF).spanIndices ↑(Finset.Iic j)) (by
      rw [(hS.eigenvectorBasis hF).finrank_spanIndices, Fin.card_Iic, Fin.card_Ici, hF]
      omega)
  have hT' := hT.re_inner_apply_self_le_of_mem_spanIndices hE
    (fun s hs ↦ hT.eigenvalues_antitone hE (by simpa using hs)) hzX
  have hS' := hS.le_re_inner_apply_self_of_mem_spanIndices hF
    (fun s hs ↦ hS.eigenvalues_antitone hF (by simpa using hs)) hzY
  rw [LinearIsometry.coe_toLinearMap, ← hST, ι.norm_map] at hT'
  exact le_of_mul_le_mul_right (hS'.trans hT') (pow_pos (norm_pos_iff.2 hz0) 2)

/-- **Wielandt's principle for compressions.** Let `Φ` be monotone on the `k`-tuples from an
order-connected set `I` that contains the eigenvalues of `T`. For indices `i 0 < ⋯ < i (k-1)`,
`Φ (λ_{i 0}(T), …, λ_{i (k-1)}(T))` is the maximum over increasing flags `M` with
`dim M j = i j + 1` of the minimum of `Φ (μ 0, …, μ (k-1))` over orthonormal `xⱼ ∈ M j`, where
`μ` lists the eigenvalues, in decreasing order, of a compression `S` of `T` along a linear
isometry `ι` onto the span of the `xⱼ`. The eigenvector flag attains the value: `Φ (μ)` is at
least it for every linearly independent family `xⱼ ∈ M j`. Every flag carries an orthonormal
family at which `Φ (μ)` is at most it.

The eigenvalues `μ` are sorted, so `Φ` need not be invariant under permutations. -/
theorem wielandt_minimax_compression (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    {i : Fin k → Fin n} (hi : StrictMono i) {I : Set ℝ} [I.OrdConnected]
    (hI : ∀ l, hT.eigenvalues hn l ∈ I) {Φ : (Fin k → ℝ) → ℝ}
    (hΦ : MonotoneOn Φ (Set.univ.pi fun _ ↦ I)) :
    (∃ M : Fin k → Submodule 𝕜 E, Monotone M ∧ (∀ j, finrank 𝕜 (M j) = i j + 1) ∧
      ∀ x : Fin k → E, LinearIndependent 𝕜 x → (∀ j, x j ∈ M j) →
        ∀ (G : Type u) [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
          (S : G →ₗ[𝕜] G) (hS : S.IsSymmetric) (hG : finrank 𝕜 G = k) (ι : G →ₗᵢ[𝕜] E),
          (∀ y, ⟪S y, y⟫_𝕜 = ⟪T (ι y), ι y⟫_𝕜) → (∀ j, x j ∈ LinearMap.range ι.toLinearMap) →
          Φ (fun j ↦ hT.eigenvalues hn (i j)) ≤ Φ (hS.eigenvalues hG)) ∧
    ∀ M : Fin k → Submodule 𝕜 E, Monotone M → (∀ j, finrank 𝕜 (M j) = i j + 1) →
      ∃ x : Fin k → E, Orthonormal 𝕜 x ∧ (∀ j, x j ∈ M j) ∧
        ∀ (G : Type u) [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
          (S : G →ₗ[𝕜] G) (hS : S.IsSymmetric) (hG : finrank 𝕜 G = k) (ι : G →ₗᵢ[𝕜] E),
          (∀ y, ⟪S y, y⟫_𝕜 = ⟪T (ι y), ι y⟫_𝕜) → (∀ j, x j ∈ LinearMap.range ι.toLinearMap) →
          Φ (hS.eigenvalues hG) ≤ Φ (fun j ↦ hT.eigenvalues hn (i j)) := by
  set b := hT.eigenvectorBasis hn
  have hlam : (fun j ↦ hT.eigenvalues hn (i j)) ∈ Set.univ.pi fun _ ↦ I :=
    Set.mem_univ_pi.2 fun j ↦ hI (i j)
  -- The eigenvector flag `M j = span {b s | s ≤ i j}` attains the value.
  refine ⟨⟨fun j ↦ b.spanIndices ↑(Finset.Iic (i j)), fun j l hjl ↦ b.spanIndices_mono
    (Finset.coe_subset.2 (Finset.Iic_subset_Iic.2 (hi.monotone hjl))), fun j ↦ by
      rw [b.finrank_spanIndices, Fin.card_Iic], fun x hx hxM G _ _ _ S hS hG ι hST hxι ↦ ?_⟩,
    fun M hM hMd ↦ ?_⟩
  · refine hΦ hlam (Set.mem_univ_pi.2 fun j ↦
      hT.eigenvalues_mem_of_isometry hS hn hG ι hST hI j) fun j ↦
      hT.eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Iic hS hn hG ι hST
        hx (fun m _ ↦ hxι m) fun m hmj ↦ b.spanIndices_mono
          (Finset.coe_subset.2 (Finset.Iic_subset_Iic.2 (hi.monotone hmj))) (hxM m)
  -- For an arbitrary flag, compare with the flag `W j = span {b s | i j ≤ s}`.
  obtain ⟨v, w, hv, hw, hvM, hwW, hvw⟩ := TauCeti.exists_orthonormal_span_eq hn hi hM
    (W := fun j ↦ b.spanIndices ↑(Finset.Ici (i j)))
    (fun j l hjl ↦ b.spanIndices_mono
      (Finset.coe_subset.2 (Finset.Ici_subset_Ici.2 (hi.monotone hjl)))) hMd
    fun j ↦ by rw [b.finrank_spanIndices, Fin.card_Ici]
  refine ⟨v, hv, hvM, fun G _ _ _ S hS hG ι hST hvι ↦ ?_⟩
  -- The family `w` spans the same subspace as `v`, so it lies in the range of `ι`.
  have hwι : Submodule.span 𝕜 (Set.range w) ≤ LinearMap.range ι.toLinearMap :=
    hvw ▸ Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact hvι m)
  refine hΦ (Set.mem_univ_pi.2 fun j ↦
    hT.eigenvalues_mem_of_isometry hS hn hG ι hST hI j) hlam fun j ↦
    hT.eigenvalues_le_eigenvalues_of_isometry_of_mem_spanIndices_Ici hS hn hG ι hST
      hw.linearIndependent (fun m _ ↦ hwι (Submodule.subset_span (Set.mem_range_self m)))
      fun m hmj ↦ b.spanIndices_mono
        (Finset.coe_subset.2 (Finset.Ici_subset_Ici.2 (hi.monotone hmj))) (hwW m)

end LinearMap.IsSymmetric
