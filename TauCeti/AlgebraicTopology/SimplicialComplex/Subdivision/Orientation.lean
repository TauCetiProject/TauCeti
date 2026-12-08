/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Iterated.Ordered

/-!
# The coefficients of the subdivision operator are orientation signs

Let `c` be an ordered `n`-cell of a simplicial complex `K`, with vertices `c₀ < ⋯ < cₙ`. Its
subdivision `Sd c` (`TauCeti.OrderedSimplicialChain.subdivision`) is a sum of the `n`-cells of the
subdivision lying in `c`, each with coefficient `±1`. This file identifies the sign with an
orientation: the coefficient of a cell `d` with vertices `d₀ < ⋯ < dₙ` is the sign of the
determinant of the `(n + 1) × (n + 1)` matrix of the barycentric coordinates of the points
`d₀, …, dₙ` with respect to `c₀, …, cₙ`. So `d` occurs with sign `+1` exactly when the affine map
of the closed simplex of `d` onto its image in the closed simplex of `c`, read in the vertex
orders, preserves orientation. For the edge `c = [v₀, v₁]` with barycenter `b`, the cells
`[v₀, b]` and `[v₁, b]` have coordinate matrices with rows `(1, 0), (1/2, 1/2)` and
`(0, 1), (1/2, 1/2)`, of determinants `1/2` and `-1/2`, and `Sd c = [v₀, b] - [v₁, b]`.

**The abstract statement.** The subdivision operator is defined for any choice `b τ` of a
barycenter vertex for each face `τ` of `K`. Let `P τ` be a point for the barycenter of `τ`, given
by barycentric coordinates that are positive exactly on the vertices of `τ`, for instance the
barycenter itself. Every cell in the support of `Sd c` is spanned by the barycenters of a full
flag `τ₀ < τ₁ < ⋯ < τₙ = c` of faces of `c`
(`TauCeti.OrderedSimplicialChain.exists_strictMono_of_mem_support_subdivision`). If the
barycenter assignment is injective, the coefficient of the cell `d` spanned by the barycenters of
such a flag is the sign of the determinant of the matrix `(P τᵢ cⱼ)ᵢⱼ`
(`TauCeti.OrderedSimplicialChain.subdivision_single_apply_eq_sign_det`). The proof is by
induction on `n`, following the recursion `Sd c = (-1) ^ n (Sd ∂c) * b c`: the face `τₙ₋₁` is the
face of `c` opposite one vertex `cⱼ`, which is the only face whose subdivision contributes. On the
other side the column of `cⱼ` vanishes except in the last row, so expanding the determinant along
it gives the same sign `(-1) ^ (n + j)`.

**The barycentric subdivision.** For the barycentric subdivision with its vertices ordered by a
linear extension of inclusion (`AbstractSimplicialComplex.orderedBarycentricSubdivision`), a cell
`d` all of whose vertices are faces of `c` has coefficient the sign of the determinant of the
barycentric coordinates, with respect to `c₀, …, cₙ`, of the images of `d₀, …, dₙ` under the
canonical homeomorphism `|sd K| ≃ₜ |K|`
(`TauCeti.OrderedSimplicialChain.subdivision_subdivisionBarycenter_single_apply_eq_sign_det`);
the other cells have coefficient `0`
(`TauCeti.OrderedSimplicialChain.exists_le_eq_of_mem_support_subdivision`).

**Iterated subdivisions.** The same holds for the iterated subdivision `Sd^r` of the ordered tower
`sd^r K`, with the canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|`: every cell occurring in
`Sd^r c` has coefficient the sign of the determinant of the barycentric coordinates of the images
of its vertices under `b_r`
(`TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_apply_eq_sign_det`). A cell `d` of
`sd (sd^r K)` occurs in the subdivision of exactly one cell `e` of `sd^r K`, the one whose
barycenter is the last vertex of `d`
(`TauCeti.OrderedSimplicialChain.subdivision_apply_eq_mul_of_mem_support`), so its coefficient
in `Sd^(r + 1) c` is the product of the coefficients of `e` in `Sd^r c` and of `d` in `Sd e`. Since
`b_r` is linear in barycentric coordinates
(`AbstractSimplicialComplex.orderedIteratedBarycentricSubdivisionRealizationHomeomorph_apply`), the
coordinate matrix of `d` with respect to `c` is the product of those of `d` with respect to `e` and
of `e` with respect to `c`, and the signs multiply.

These signs are the orientation signs of the simplicial proof of the Lefschetz–Hopf fixed point
theorem. For a simplicial approximation `a : sd^r K → K` of a self-map `φ` of `|K|`, the diagonal
entry of the chain map `a_# ∘ Sd^r` at a cell `c` is the sum, over the cells `d` of the subdivision
of `c` which `a` maps onto `c`, of the products of these signs with the signs of the vertex
permutations induced by `a`; each product is the sign of the determinant of the affine map from
the closed simplex of `d` onto that of `c`.

## Main results

* `TauCeti.OrderedSimplicialChain.exists_strictMono_of_mem_support_subdivision`: the cells of the
  subdivision of a cell are spanned by the barycenters of full flags of its faces.
* `TauCeti.OrderedSimplicialChain.subdivision_apply_eq_mul_of_mem_support`: a cell of the
  subdivision of a chain gets its coefficient from a single cell of the chain.
* `TauCeti.OrderedSimplicialChain.subdivision_single_apply_eq_sign_det`: the coefficient of a
  flag cell is the sign of the determinant of the barycentric coordinates of its vertices.
* `TauCeti.OrderedSimplicialChain.subdivision_subdivisionBarycenter_single_apply_eq_sign_det`: the
  same for the barycentric subdivision, with the coordinates of the canonical homeomorphism.
* `TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_apply_eq_sign_det`: the same for the
  iterated subdivision, with the coordinates of `b_r`.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, Addison-Wesley, 1984, §17 (the subdivision
  operator) and §22 (the Lefschetz fixed-point theorem).
* H. Hopf, *Über die algebraische Anzahl von Fixpunkten*, Math. Z. 29 (1929), 493–524.
-/

public section

noncomputable section

open Finsupp Matrix

open AbstractSimplicialComplex

namespace TauCeti

namespace OrderedSimplicialChain

variable {α ι : Type*} [LinearOrder α] [LinearOrder ι]
  {K : _root_.AbstractSimplicialComplex α} {L : _root_.AbstractSimplicialComplex ι}
  {R : Type*} [Ring R] {b : TauCeti.SetLike.Face K → ι}

omit [LinearOrder α] in
/-- In a strictly increasing chain of faces, the face of index `i` has at least `i + 1`
vertices. -/
private theorem add_one_le_card_of_strictMono {m : ℕ}
    {τ : Fin (m + 1) → TauCeti.SetLike.Face K} (hτ : StrictMono τ) (i : Fin (m + 1)) :
    (i : ℕ) + 1 ≤ (τ i).val.card := by
  induction i using Fin.induction with
  | zero => simpa using (K.isRelLowerSet_faces.prop_of_mem (τ 0).property).card_pos
  | succ i ih =>
    have h : (τ i.castSucc).val ⊂ (τ i.succ).val := hτ Fin.castSucc_lt_succ
    have := Finset.card_lt_card h
    simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
    omega

/-- **The cells of the subdivision of a cell are spanned by the barycenters of full flags.**
Every cell `d` in the support of the subdivision of an `n`-cell `c` has vertices
`b τ₀ < ⋯ < b τₙ` for a strictly increasing chain of faces `τ₀ < ⋯ < τₙ = c`. -/
theorem exists_strictMono_of_mem_support_subdivision {n : ℕ} (c : RealizationCell K n)
    {d : RealizationCell L n} (hd : d ∈ (subdivision R b n (single c 1)).support) :
    ∃ τ : Fin (n + 1) → TauCeti.SetLike.Face K, StrictMono τ ∧
      (∀ i, b (τ i) = d.vertexEmbedding i) ∧ τ (Fin.last n) = c.val := by
  classical
  induction n with
  | zero =>
    rw [subdivision_zero_single] at hd
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hd)
    exact ⟨fun _ ↦ c.val, Fin.strictMono_iff_lt_succ.mpr fun i ↦ i.elim0, fun i ↦ by simp, rfl⟩
  | succ n ih =>
    rw [subdivision_succ_single] at hd
    obtain ⟨e, he, hlt, hL, rfl⟩ :=
      exists_eq_cone_of_mem_support_cone (Finsupp.support_smul hd)
    obtain ⟨j, he⟩ := exists_mem_support_face_of_mem_support_boundary _ c he
    obtain ⟨τ, hτ, hbτ, hτc⟩ := ih (c.face j) he
    refine ⟨Fin.lastCases c.val τ, Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, hτc]
        exact c.face_val_ssubset j
      | cast i =>
        rw [Fin.succ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact hτ Fin.castSucc_lt_succ
    · rw [congrFun (RealizationCell.vertexEmbedding_cone e _ hlt hL)]
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [hbτ]
    · exact Fin.lastCases_last

/-- Every cell in the support of the subdivision of a chain `z` lies in the support of the
subdivision of a cell of `z`. -/
theorem exists_mem_support_of_mem_support_subdivision {n : ℕ} {z : OrderedSimplicialChain K R n}
    {d : RealizationCell L n} (hd : d ∈ (subdivision R b n z).support) :
    ∃ e ∈ z.support, d ∈ (subdivision R b n (single e 1)).support := by
  classical
  rw [← z.sum_single, Finsupp.sum, map_sum] at hd
  obtain ⟨e, he, hd⟩ := Finsupp.mem_support_finsetSum _ hd
  rw [← Finsupp.smul_single_one, map_smul] at hd
  exact ⟨e, he, Finsupp.support_smul hd⟩

/-- **A cell of the subdivision comes from a single cell.** If the barycenters are distinct and
the cell `d` occurs in the subdivision of the cell `e`, the coefficient of `d` in the subdivision of
a chain `z` is the coefficient of `e` in `z` times that of `d` in `Sd e`: the last vertex of `d` is
the barycenter of `e`, so no other cell contributes. -/
theorem subdivision_apply_eq_mul_of_mem_support (hb : Function.Injective b) {n : ℕ}
    (z : OrderedSimplicialChain K R n) {e : RealizationCell K n} {d : RealizationCell L n}
    (hd : d ∈ (subdivision R b n (single e 1)).support) :
    subdivision R b n z d = z e * subdivision R b n (single e 1) d := by
  classical
  obtain ⟨τ, -, hbτ, hτc⟩ := exists_strictMono_of_mem_support_subdivision e hd
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp [h₁, h₂, add_mul]
  | single e' a =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul]
    by_cases he : e' = e
    · simp [he]
    · rw [Finsupp.single_eq_of_ne (Ne.symm he), Finsupp.notMem_support_iff.mp fun hmem ↦ he ?_]
      · simp
      obtain ⟨τ', -, hbτ', hτc'⟩ := exists_strictMono_of_mem_support_subdivision e' hmem
      have h := (hbτ' (Fin.last n)).trans (hbτ (Fin.last n)).symm
      rw [hτc', hτc] at h
      exact Subtype.ext (hb h)

variable (P : TauCeti.SetLike.Face K → α → ℝ)

/-- The determinant step: the matrix of the coordinates `P τᵢ cⱼ` of a full flag of an
`(n + 1)`-cell `c` has its column `j₀` zero except in the last row, when `τₙ` is the face of `c`
opposite `c j₀`; its determinant has the sign `(-1) ^ (n + 1 + j₀)` times that of the matrix of
the flag of that face. -/
private theorem sign_det_succ (hP₀ : ∀ τ v, v ∉ τ.val → P τ v = 0)
    (hP : ∀ τ v, v ∈ τ.val → 0 < P τ v) {n : ℕ} (c : RealizationCell K (n + 1))
    {τ : Fin (n + 2) → TauCeti.SetLike.Face K} (hτ : StrictMono τ)
    (hτc : τ (Fin.last (n + 1)) = c.val) {j₀ : Fin (n + 2)}
    (hj₀ : (c.face j₀).val = τ (Fin.last n).castSucc) :
    SignType.sign (of fun i j ↦ P (τ i) (c.vertexEmbedding j)).det =
      (-1) ^ (n + 1 + (j₀ : ℕ)) *
        SignType.sign (of fun i j ↦ P (τ i.castSucc) ((c.face j₀).vertexEmbedding j)).det := by
  have h₀ : ∀ i : Fin (n + 1), P (τ i.castSucc) (c.vertexEmbedding j₀) = 0 := fun i ↦ by
    refine hP₀ _ _ fun hv ↦ ?_
    have hle : τ i.castSucc ≤ τ (Fin.last n).castSucc :=
      hτ.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
    have hv' := (hj₀ ▸ hle : τ i.castSucc ≤ (c.face j₀).val) hv
    simp at hv'
  have hpos : 0 < P (τ (Fin.last (n + 1))) (c.vertexEmbedding j₀) :=
    hP _ _ (hτc ▸ c.vertexEmbedding_mem j₀)
  have hsub : (of fun i j ↦ P (τ i) (c.vertexEmbedding j)).submatrix
      (Fin.last (n + 1)).succAbove j₀.succAbove =
      of fun i j ↦ P (τ i.castSucc) ((c.face j₀).vertexEmbedding j) := by
    ext i j
    simp
  rw [det_succ_column _ j₀, Fin.sum_univ_castSucc]
  simp only [of_apply, h₀, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, hsub,
    Fin.val_last, sign_mul, sign_pow, sign_pos hpos, mul_one,
    sign_neg (by norm_num : (-1 : ℝ) < 0)]

/-- The chain step: the coefficient of a cone `d` on the subdivision of the boundary of
`c` comes from the single face `c.face j₀` whose subdivision contains the face of `d` opposite
its last vertex. -/
private theorem subdivision_succ_single_apply (hb : Function.Injective b) {n : ℕ}
    (c : RealizationCell K (n + 1)) (d : RealizationCell L (n + 1))
    {τ : Fin (n + 2) → TauCeti.SetLike.Face K} (hbτ : ∀ i, b (τ i) = d.vertexEmbedding i)
    (hτc : τ (Fin.last (n + 1)) = c.val) {j₀ : Fin (n + 2)}
    (hj₀ : (c.face j₀).val = τ (Fin.last n).castSucc) :
    subdivision R b (n + 1) (single c 1) d =
      (-1) ^ (n + 1) * (-1) ^ (j₀ : ℕ) *
        subdivision R b n (single (c.face j₀) 1) (d.face (Fin.last (n + 1))) := by
  classical
  have hbc : b c.val = d.vertexEmbedding (Fin.last (n + 1)) := hτc ▸ hbτ _
  have hlt : ∀ w ∈ (d.face (Fin.last (n + 1))).val.val, w < b c.val :=
    fun w hw ↦ hbc ▸ d.lt_of_mem_face_last hw
  have hL : insert (b c.val) (d.face (Fin.last (n + 1))).val.val ∈ L := by
    rw [hbc, RealizationCell.insert_face_last]
    exact d.val.property
  have hd : (d.face (Fin.last (n + 1))).cone (b c.val) hlt hL = d :=
    RealizationCell.ext (by rw [RealizationCell.cone_val, hbc, RealizationCell.insert_face_last])
  rw [subdivision_succ_single, Finsupp.smul_apply, ← hd, cone_apply_cone, boundary_single_one,
    boundaryCell_def, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j₀]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc,
      RealizationCell.face_cone_last]
  · intro j _ hj
    rw [map_smul, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp, smul_zero]
    intro hmem
    -- The vertex of `d` before the last is `b τₙ`, and it lies in the subdivision of `c.face j`.
    have hw : d.vertexEmbedding (Fin.last n).castSucc ∈ (d.face (Fin.last (n + 1))).val.val := by
      rw [RealizationCell.face_val, Finset.mem_erase]
      exact ⟨d.vertexEmbedding.injective.ne (Fin.castSucc_lt_last _).ne,
        d.vertexEmbedding_mem _⟩
    obtain ⟨ρ, hρ, hρb⟩ := exists_le_eq_of_mem_support_subdivision _ hmem hw
    rw [← hbτ, hb.eq_iff] at hρb
    rw [hρb, ← hj₀] at hρ
    have hsub : (c.face j₀).val.val ⊆ (c.face j).val.val := hρ
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [(c.face j).property, (c.face j₀).property])
    exact hj (c.face_injective (RealizationCell.ext heq)).symm
  · exact fun h ↦ absurd (Finset.mem_univ j₀) h

/-- **The coefficients of the subdivision operator are orientation signs.** Let `P τ` be a point
for the barycenter of each face `τ` of `K`, with barycentric coordinates positive exactly on the
vertices of `τ`, and let the barycenter vertices `b τ` be distinct. If an `n`-cell `d` has vertices
`b τ₀ < ⋯ < b τₙ` for a strictly increasing chain of faces `τ₀ < ⋯ < τₙ = c` of the `n`-cell `c`,
then the coefficient of `d` in `Sd c` is the sign of the determinant of the matrix `(P τᵢ cⱼ)ᵢⱼ` of
the coordinates of these barycenters with respect to the vertices `c₀ < ⋯ < cₙ` of `c`. -/
theorem subdivision_single_apply_eq_sign_det (hb : Function.Injective b)
    (hP₀ : ∀ τ v, v ∉ τ.val → P τ v = 0) (hP : ∀ τ v, v ∈ τ.val → 0 < P τ v) {n : ℕ}
    (c : RealizationCell K n) (d : RealizationCell L n)
    {τ : Fin (n + 1) → TauCeti.SetLike.Face K} (hτ : StrictMono τ)
    (hbτ : ∀ i, b (τ i) = d.vertexEmbedding i) (hτc : τ (Fin.last n) = c.val) :
    subdivision R b n (single c 1) d =
      (SignType.sign (of fun i j ↦ P (τ i) (c.vertexEmbedding j)).det : R) := by
  induction n with
  | zero =>
    have hd : d = RealizationCell.vertex L (b c.val) := by
      rw [d.eq_vertex, ← hbτ, ← hτc, Fin.last_zero]
    have hpos : 0 < P (τ 0) (c.vertexEmbedding 0) := hP _ _ (hτc ▸ c.vertexEmbedding_mem 0)
    rw [subdivision_zero_single, hd, det_fin_one, of_apply, sign_pos hpos]
    simp
  | succ n ih =>
    -- The face `τₙ` has `n + 1` vertices, so it is the face of `c` opposite some vertex `c j₀`.
    have hcard : (τ (Fin.last n).castSucc).val.card = n + 1 := by
      have hlt : (τ (Fin.last n).castSucc).val ⊂ c.val.val :=
        hτc ▸ hτ (Fin.castSucc_lt_last (Fin.last n))
      have h₁ := add_one_le_card_of_strictMono hτ (Fin.last n).castSucc
      have h₂ := Finset.card_lt_card hlt
      rw [c.property] at h₂
      simp only [Fin.val_castSucc, Fin.val_last] at h₁
      omega
    obtain ⟨j₀, hj₀⟩ := (c.exists_face_eq_iff_subset ⟨τ (Fin.last n).castSucc, hcard⟩).mpr
      (hτc ▸ (hτ.monotone (Fin.le_last _) : τ (Fin.last n).castSucc ≤ τ (Fin.last (n + 1))))
    have hj₀' : (c.face j₀).val = τ (Fin.last n).castSucc := congrArg Subtype.val hj₀
    rw [subdivision_succ_single_apply hb c d hbτ hτc hj₀',
      ih (c.face j₀) (d.face (Fin.last (n + 1))) (τ := fun i ↦ τ i.castSucc)
        (hτ.comp Fin.strictMono_castSucc) (fun i ↦ by simp [hbτ]) hj₀'.symm,
      sign_det_succ P hP₀ hP c hτ hτc hj₀', SignType.coe_mul, SignType.coe_pow,
      SignType.coe_neg_one, ← pow_add]

/-- **The coefficients of the barycentric subdivision operator are orientation signs.** Let `c`
be an `n`-cell of `K` and `d` an `n`-cell of its barycentric subdivision all of whose vertices
are faces of `c`. The coefficient of `d` in the subdivision `Sd c` is the sign of the determinant
of the matrix of the barycentric coordinates, with respect to the vertices `c₀ < ⋯ < cₙ` of `c`,
of the images of the vertices `d₀ < ⋯ < dₙ` of `d` under the canonical homeomorphism
`|sd K| ≃ₜ |K|`, the barycenters of the faces `d₀, …, dₙ`. The cells with a vertex that is not a
face of `c` have coefficient `0` (`exists_le_eq_of_mem_support_subdivision`). -/
theorem subdivision_subdivisionBarycenter_single_apply_eq_sign_det {n : ℕ}
    (c : RealizationCell K n) (d : RealizationCell (orderedBarycentricSubdivision K) n)
    (hd : ∀ i, subdivisionFace K (d.vertexEmbedding i) ⊆ c.val.val) :
    subdivision R (subdivisionBarycenter K) n (single c 1) d =
      (SignType.sign (of fun i j ↦ (orderedBarycentricSubdivisionRealizationHomeomorph K
        (vertex (orderedBarycentricSubdivision K) (d.vertexEmbedding i)) : α →₀ ℝ)
          (c.vertexEmbedding j)).det : R) := by
  let τ : Fin (n + 1) → TauCeti.SetLike.Face K :=
    fun i ↦ ⟨subdivisionFace K (d.vertexEmbedding i), subdivisionFace_mem K _⟩
  have hτ : StrictMono τ := fun i j hij ↦ by
    have hlt := d.strictMono_vertexEmbedding hij
    refine Subtype.coe_lt_coe.mp ?_
    rcases ((mem_orderedBarycentricSubdivision_iff K).mp d.val.property).2 _
        (d.vertexEmbedding_mem i) _ (d.vertexEmbedding_mem j) with h | h
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨h, fun h' ↦ hlt.ne (subdivisionFace_injective K h')⟩
    · exact absurd (le_of_subdivisionFace_subset K h) hlt.not_ge
  have hbτ : ∀ i, subdivisionBarycenter K (τ i) = d.vertexEmbedding i := fun i ↦
    subdivisionFace_injective K (subdivisionFace_subdivisionBarycenter K (τ i))
  have hτc : τ (Fin.last n) = c.val := by
    refine Subtype.ext (Finset.eq_of_subset_of_card_le (hd _) ?_)
    have := add_one_le_card_of_strictMono hτ (Fin.last n)
    rw [Fin.val_last] at this
    rw [c.property]
    exact this
  rw [subdivision_single_apply_eq_sign_det (fun σ v ↦ faceBarycenter K σ v)
    (subdivisionBarycenter_injective K) (fun σ v hv ↦ by simp [hv])
    (fun σ v hv ↦ by simp [hv, σ.val.card_pos.mpr ⟨v, hv⟩]) c d hτ hbτ hτc]
  congr 3
  ext i j
  simp [τ, subdivisionFace_def]

/-- A linear combination of vectors indexed by the vertices of `L`, with weights supported on the
vertices of an `n`-cell `e`, evaluated at `v`, is the sum over the increasing enumeration of
`e`. -/
private theorem linearCombination_apply_eq_sum_vertexEmbedding {β : Type*}
    {e : RealizationCell L n} {f : ι →₀ ℝ} (hf : f.support ⊆ e.val.val) (B : ι → β →₀ ℝ)
    (v : β) :
    Finsupp.linearCombination ℝ B f v =
      ∑ k, f (e.vertexEmbedding k) * B (e.vertexEmbedding k) v := by
  classical
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset f hf (fun q a ↦ a • B q) (fun _ _ ↦ zero_smul ℝ _),
    ← e.image_vertexEmbedding, Finset.sum_image fun _ _ _ _ h ↦ e.vertexEmbedding.injective h,
    Finsupp.finsetSum_apply]
  simp

/-- The inductive step for iterated subdivisions: if every cell `e` of a chain `z` of `K` has
coefficient the sign of the determinant of the matrix `(B eᵢ wⱼ)ᵢⱼ`, then every cell `d` of the
barycentric subdivision of `z` has coefficient the sign of the determinant of the matrix whose
entries are the same linear combinations `B` read at the images of its vertices in `|K|`. -/
private theorem subdivision_apply_eq_sign_det_linearCombination {α : Type*} [LinearOrder α]
    {K : _root_.AbstractSimplicialComplex α} {γ : Type*} {n : ℕ} (B : α → γ →₀ ℝ)
    (w : Fin (n + 1) → γ) {z : OrderedSimplicialChain K R n}
    (hz : ∀ e ∈ z.support,
      z e = (SignType.sign (of fun i j ↦ B (e.vertexEmbedding i) (w j)).det : R))
    {d : RealizationCell (orderedBarycentricSubdivision K) n}
    (hd : d ∈ (subdivision R (subdivisionBarycenter K) n z).support) :
    subdivision R (subdivisionBarycenter K) n z d =
      (SignType.sign (of fun i j ↦ Finsupp.linearCombination ℝ B
        (orderedBarycentricSubdivisionRealizationHomeomorph K
          (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ) (w j)).det : R) := by
  obtain ⟨e₀, he₀, hd₀⟩ := exists_mem_support_of_mem_support_subdivision hd
  obtain ⟨τ, hτ, hbτ, hτc⟩ := exists_strictMono_of_mem_support_subdivision e₀ hd₀
  -- The vertices of `d` are faces of `e₀`, so their images in `|K|` lie in the simplex of `e₀`.
  have hsub : ∀ i, subdivisionFace K (d.vertexEmbedding i) ⊆ e₀.val.val := fun i ↦ by
    rw [← hbτ i, subdivisionFace_subdivisionBarycenter, ← hτc]
    exact hτ.monotone (Fin.le_last i)
  have hsupp : ∀ i, (orderedBarycentricSubdivisionRealizationHomeomorph K
      (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ).support ⊆ e₀.val.val := fun i v hv ↦ by
    rw [orderedBarycentricSubdivisionRealizationHomeomorph_vertex, Finsupp.mem_support_iff,
      faceBarycenter_apply] at hv
    split_ifs at hv with h
    · exact hsub i (by rw [subdivisionFace_def]; exact h)
    · exact absurd rfl hv
  rw [subdivision_apply_eq_mul_of_mem_support (subdivisionBarycenter_injective K) _ hd₀,
    hz e₀ he₀, subdivision_subdivisionBarycenter_single_apply_eq_sign_det e₀ d hsub,
    ← SignType.coe_mul, ← sign_mul, mul_comm, ← det_mul]
  congr 3
  ext i j
  simp only [Matrix.mul_apply, of_apply, linearCombination_apply_eq_sum_vertexEmbedding (hsupp i)]

/-- **The coefficients of the iterated subdivision operator are orientation signs.** Every cell
`d` occurring in the iterated subdivision `Sd^r c` of an `n`-cell `c` of `K` has coefficient the
sign of the determinant of the matrix of the barycentric coordinates, with respect to the
vertices `c₀ < ⋯ < cₙ` of `c`, of the images of the vertices `d₀ < ⋯ < dₙ` of `d` under the
canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|`. -/
theorem iteratedSubdivision_single_apply_eq_sign_det {α : Type*} [LinearOrder α]
    (K : _root_.AbstractSimplicialComplex α) (r : ℕ) {n : ℕ} (c : RealizationCell K n)
    {d : RealizationCell (K.orderedIteratedBarycentricSubdivision r).2 n}
    (hd : d ∈ (iteratedSubdivision K R n r (single c 1)).support) :
    iteratedSubdivision K R n r (single c 1) d =
      (SignType.sign (of fun i j ↦ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
        (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ) (c.vertexEmbedding j)).det : R) := by
  classical
  induction r generalizing n with
  | zero =>
    rw [iteratedSubdivision_zero_apply] at hd ⊢
    obtain rfl : c = d := (Finset.mem_singleton.mp (Finsupp.support_single_subset hd)).symm
    have h : (of fun i j ↦ (single (c.vertexEmbedding i) 1 : α →₀ ℝ) (c.vertexEmbedding j)) =
        1 := by
      ext i j
      simp [Matrix.one_apply, Finsupp.single_apply, c.vertexEmbedding.injective.eq_iff]
    -- `sd^0 K` is `K` only up to unfolding the tower, so the goal is restated on `K`.
    change (single c 1 : OrderedSimplicialChain K R n) c = (SignType.sign (of fun i j ↦
      (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph 0
        (vertex K (c.vertexEmbedding i)) : α →₀ ℝ) (c.vertexEmbedding j)).det : R)
    simp [h]
  | succ r ih =>
    rw [iteratedSubdivision_succ_apply] at hd ⊢
    refine (subdivision_apply_eq_sign_det_linearCombination
      (fun p ↦ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r (vertex _ p) :
        α →₀ ℝ)) c.vertexEmbedding (fun e he ↦ ih c he) hd).trans ?_
    -- `b_(r + 1) = b_r ∘ b_1`, and `b_r` is linear.
    congr 3
    ext i j
    rw [of_apply, of_apply, orderedIteratedBarycentricSubdivisionRealizationHomeomorph_succ_apply,
      orderedIteratedBarycentricSubdivisionRealizationHomeomorph_apply K r]
    -- The two vertices agree after unfolding `sd^(r + 1) K` to the subdivision of `sd^r K`.
    rfl

end OrderedSimplicialChain

end TauCeti
