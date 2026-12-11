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
`sd^r K`, with the canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|`, and here the cells which may
occur can be named: they are the `n`-cells `d` of `sd^r K` which `b_r` maps into the closed simplex
of `c`. Each such cell has coefficient the sign of the determinant `det H_d` of the barycentric
coordinates, with respect to `c₀, …, cₙ`, of the images of its vertices under `b_r`
(`TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_apply_eq_sign_det`), and `det H_d ≠ 0`
(`AbstractSimplicialComplex.`
`det_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_ne_zero`), so

`Sd^r c = ∑_d sign (det H_d) • d`

(`TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_eq_sum`), and over a nontrivial ring
these cells are exactly the support of `Sd^r c`
(`TauCeti.OrderedSimplicialChain.mem_support_iteratedSubdivision_single_iff`). The proof is by
induction on `r`. A cell `d` of `sd (sd^r K)` inside `c` lies in the subdivision of its largest
vertex `e`, a face of `sd^r K`. This face has at least `n + 1` vertices, being the top of a chain
of `n + 1` faces, and `b_r` maps it into `c` without lowering its dimension
(`AbstractSimplicialComplex.`
`card_le_card_biUnion_support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph`), so `e`
is an `n`-cell inside `c`. The coefficient of `d` in `Sd^(r + 1) c` is the product of those of `e`
in `Sd^r c` and of `d` in `Sd e` (`TauCeti.OrderedSimplicialChain.subdivision_apply_eq_mul`).
Since `b_r` is linear in barycentric coordinates
(`AbstractSimplicialComplex.orderedIteratedBarycentricSubdivisionRealizationHomeomorph_apply`), the
coordinate matrix of `d` with respect to `c` is the product of those of `d` with respect to `e` and
of `e` with respect to `c`, so the signs multiply and the determinants stay nonzero.

These signs are the orientation signs of the simplicial proof of the Lefschetz–Hopf fixed point
theorem. For a simplicial approximation `a : sd^r K → K` of a self-map `φ` of `|K|`, the diagonal
entry of the chain map `a_# ∘ Sd^r` at a cell `c` is, by the sum formula above, the sum over the
cells `d` inside `c` of `sign (det H_d)` times the coefficient of `c` in `a_# d`, which is the sign
of the vertex permutation when `a` maps `d` onto `c` and `0` otherwise; each nonzero product is
the sign of the determinant of the affine map from the closed simplex of `d` onto that of `c`.

## Main results

* `TauCeti.OrderedSimplicialChain.subdivision_single_apply_eq_sign_det`: the coefficient of a
  flag cell is the sign of the determinant of the barycentric coordinates of its vertices.
* `TauCeti.OrderedSimplicialChain.subdivision_subdivisionBarycenter_single_apply_eq_sign_det`: the
  same for the barycentric subdivision, with the coordinates of the canonical homeomorphism.
* `TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_apply_eq_sign_det`: the same for the
  iterated subdivision, with the coordinates of `b_r`, for every cell which `b_r` maps into `c`.
* `AbstractSimplicialComplex.`
  `det_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_ne_zero`: these determinants do
  not vanish.
* `TauCeti.OrderedSimplicialChain.mem_support_iteratedSubdivision_single_iff`: over a nontrivial
  ring, the cells occurring in `Sd^r c` are those which `b_r` maps into `c`.
* `TauCeti.OrderedSimplicialChain.iteratedSubdivision_single_eq_sum`: `Sd^r c` as an explicit sum.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, Addison-Wesley, 1984, §17 (the subdivision
  operator) and §22 (the Lefschetz fixed-point theorem).
* H. Hopf, *Über die algebraische Anzahl von Fixpunkten*, Math. Z. 29 (1929), 493–524.
-/

public section

noncomputable section

open Finsupp Matrix

open AbstractSimplicialComplex

namespace AbstractSimplicialComplex.RealizationCell

/-- A linear combination of vectors indexed by the vertices of `K`, with weights supported on the
vertices of an `n`-cell `e`, evaluated at `v`, is the sum over the increasing enumeration of
`e`. -/
theorem linearCombination_apply_eq_sum_vertexEmbedding {ι β : Type*} [LinearOrder ι]
    {K : _root_.AbstractSimplicialComplex ι} {n : ℕ} {e : RealizationCell K n} {f : ι →₀ ℝ}
    (hf : f.support ⊆ e.val.val) (B : ι → β →₀ ℝ) (v : β) :
    Finsupp.linearCombination ℝ B f v =
      ∑ k, f (e.vertexEmbedding k) * B (e.vertexEmbedding k) v := by
  classical
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset f hf (fun q a ↦ a • B q) (fun _ _ ↦ zero_smul ℝ _),
    ← e.image_vertexEmbedding, Finset.sum_image fun _ _ _ _ h ↦ e.vertexEmbedding.injective h,
    Finsupp.finsetSum_apply]
  simp

end AbstractSimplicialComplex.RealizationCell

namespace TauCeti

namespace OrderedSimplicialChain

variable {α ι : Type*} [LinearOrder α] [LinearOrder ι]
  {K : _root_.AbstractSimplicialComplex α} {L : _root_.AbstractSimplicialComplex ι}
  {R : Type*} [Ring R] {b : TauCeti.SetLike.Face K → ι}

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
    have hv' := SetLike.face_le_iff.mp (hj₀ ▸ hle) hv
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
  rw [subdivision_succ_single, ← hd, Finsupp.smul_apply, cone_apply_cone, boundary_single_one,
    boundaryCell_def]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j₀]
  · rw [mul_assoc, RealizationCell.face_cone_last]
  · intro j _ hj
    rw [Finsupp.notMem_support_iff.mp, mul_zero]
    intro hmem
    -- The vertex of `d` before the last is `b τₙ`, and it lies in the subdivision of `c.face j`.
    have hw : d.vertexEmbedding (Fin.last n).castSucc ∈ (d.face (Fin.last (n + 1))).val.val := by
      rw [RealizationCell.face_val, Finset.mem_erase]
      exact ⟨d.vertexEmbedding.injective.ne (Fin.castSucc_lt_last _).ne,
        d.vertexEmbedding_mem _⟩
    obtain ⟨ρ, hρ, hρb⟩ := exists_le_eq_of_mem_support_subdivision _ hmem hw
    rw [← hbτ, hb.eq_iff] at hρb
    rw [hρb, ← hj₀] at hρ
    have hsub : (c.face j₀).val.val ⊆ (c.face j).val.val := SetLike.face_le_iff.mp hρ
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [(c.face j).property, (c.face j₀).property])
    exact hj (c.face_injective (RealizationCell.ext heq)).symm
  · exact fun h ↦ absurd (Finset.mem_univ j₀) h

/-- The face before the last of a full flag `τ₀ < ⋯ < τₙ₊₁ = c` of an `(n + 1)`-cell `c` has
`n + 1` vertices, so it is the face of `c` opposite one of its vertices. -/
private theorem exists_face_eq_of_strictMono {n : ℕ} (c : RealizationCell K (n + 1))
    {τ : Fin (n + 2) → TauCeti.SetLike.Face K} (hτ : StrictMono τ)
    (hτc : τ (Fin.last (n + 1)) = c.val) :
    ∃ j₀, (c.face j₀).val = τ (Fin.last n).castSucc := by
  have hcard : (τ (Fin.last n).castSucc).val.card = n + 1 := by
    have hlt : (τ (Fin.last n).castSucc).val ⊂ c.val.val :=
      SetLike.face_lt_iff.mp (hτc ▸ hτ (Fin.castSucc_lt_last (Fin.last n)))
    have h₁ := add_one_le_card_of_strictMono hτ (Fin.last n).castSucc
    have h₂ := Finset.card_lt_card hlt
    rw [c.property] at h₂
    simp only [Fin.val_castSucc, Fin.val_last] at h₁
    omega
  obtain ⟨j₀, hj₀⟩ := (c.exists_face_eq_iff_subset ⟨τ (Fin.last n).castSucc, hcard⟩).mpr
    (SetLike.face_le_iff.mp (hτc ▸ hτ.monotone (Fin.le_last _)))
  exact ⟨j₀, congrArg Subtype.val hj₀⟩

/-- The matrix `(P τᵢ cⱼ)ᵢⱼ` of the coordinates of points for the barycenters of a full flag
`τ₀ < ⋯ < τₙ = c` of faces of an `n`-cell `c` is invertible. -/
private theorem det_ne_zero_of_strictMono (hP₀ : ∀ τ v, v ∉ τ.val → P τ v = 0)
    (hP : ∀ τ v, v ∈ τ.val → 0 < P τ v) {n : ℕ} (c : RealizationCell K n)
    {τ : Fin (n + 1) → TauCeti.SetLike.Face K} (hτ : StrictMono τ)
    (hτc : τ (Fin.last n) = c.val) :
    (of fun i j ↦ P (τ i) (c.vertexEmbedding j)).det ≠ 0 := by
  induction n with
  | zero =>
    have hpos : 0 < P (τ 0) (c.vertexEmbedding 0) := hP _ _ (hτc ▸ c.vertexEmbedding_mem 0)
    rw [det_fin_one, of_apply]
    exact hpos.ne'
  | succ n ih =>
    obtain ⟨j₀, hj₀⟩ := exists_face_eq_of_strictMono c hτ hτc
    rw [← sign_ne_zero, sign_det_succ P hP₀ hP c hτ hτc hj₀]
    exact mul_ne_zero (pow_ne_zero _ (by decide))
      (sign_ne_zero.mpr (ih (c.face j₀) (hτ.comp Fin.strictMono_castSucc) hj₀.symm))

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
    obtain ⟨j₀, hj₀'⟩ := exists_face_eq_of_strictMono c hτ hτc
    rw [subdivision_succ_single_apply hb c d hbτ hτc hj₀',
      ih (c.face j₀) (d.face (Fin.last (n + 1))) (τ := fun i ↦ τ i.castSucc)
        (hτ.comp Fin.strictMono_castSucc) (fun i ↦ by simp [hbτ]) hj₀'.symm,
      sign_det_succ P hP₀ hP c hτ hτc hj₀', SignType.coe_mul, SignType.coe_pow,
      SignType.coe_neg_one, ← pow_add]

omit [LinearOrder α] in
/-- The faces of `K` standing for the vertices `d₀ < ⋯ < dₙ` of a cell `d` of the barycentric
subdivision form a strictly increasing chain. -/
private theorem strictMono_subdivisionFace {n : ℕ}
    (d : RealizationCell (orderedBarycentricSubdivision K) n) :
    StrictMono fun i ↦ (⟨subdivisionFace K (d.vertexEmbedding i), subdivisionFace_mem K _⟩ :
      TauCeti.SetLike.Face K) := fun i j hij ↦ by
  have hlt := d.strictMono_vertexEmbedding hij
  refine SetLike.face_lt_iff.mpr ?_
  rcases ((mem_orderedBarycentricSubdivision_iff K).mp d.val.property).2 _
      (d.vertexEmbedding_mem i) _ (d.vertexEmbedding_mem j) with h | h
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨h, fun h' ↦ hlt.ne (subdivisionFace_injective K h')⟩
  · exact absurd (le_of_subdivisionFace_subset K h) hlt.not_ge

omit [LinearOrder α] in
/-- The largest vertex of an `n`-cell `d` of the barycentric subdivision is a face with at least
`n + 1` vertices, as the top of a chain of `n + 1` faces. -/
private theorem add_one_le_card_subdivisionFace_last {n : ℕ}
    (d : RealizationCell (orderedBarycentricSubdivision K) n) :
    n + 1 ≤ (subdivisionFace K (d.vertexEmbedding (Fin.last n))).card := by
  simpa using add_one_le_card_of_strictMono (strictMono_subdivisionFace d) (Fin.last n)

omit [LinearOrder α] in
/-- The barycenter of a face vanishes off the face. -/
private theorem faceBarycenter_eq_zero_of_notMem (σ : TauCeti.SetLike.Face K) {v : α}
    (hv : v ∉ σ.val) : faceBarycenter K σ v = 0 := by
  simp [hv]

omit [LinearOrder α] in
/-- The barycenter of a face is positive on the face. -/
private theorem faceBarycenter_pos_of_mem (σ : TauCeti.SetLike.Face K) {v : α} (hv : v ∈ σ.val) :
    0 < faceBarycenter K σ v := by
  simp [hv, σ.val.card_pos.mpr ⟨v, hv⟩]

omit [LinearOrder α] in
/-- If all the vertices of a cell `d` of the barycentric subdivision are faces of the `n`-cell
`c`, then its largest vertex is `c`, as the top of a chain of `n + 1` faces of `c`. -/
private theorem subdivisionFace_last_eq {n : ℕ} (c : RealizationCell K n)
    (d : RealizationCell (orderedBarycentricSubdivision K) n)
    (hd : ∀ i, subdivisionFace K (d.vertexEmbedding i) ⊆ c.val.val) :
    (⟨subdivisionFace K (d.vertexEmbedding (Fin.last n)), subdivisionFace_mem K _⟩ :
      TauCeti.SetLike.Face K) = c.val := by
  refine Subtype.ext (Finset.eq_of_subset_of_card_le (hd _) ?_)
  rw [c.property]
  exact add_one_le_card_subdivisionFace_last d

/-- The coordinates of the barycenters of the faces standing for the vertices of a cell `d` of
the barycentric subdivision are those of the images of these vertices under the canonical
homeomorphism `|sd K| ≃ₜ |K|`. -/
private theorem of_faceBarycenter_eq {n : ℕ} (w : Fin (n + 1) → α)
    (d : RealizationCell (orderedBarycentricSubdivision K) n) :
    (of fun i j ↦ faceBarycenter K
      (⟨subdivisionFace K (d.vertexEmbedding i), subdivisionFace_mem K _⟩ :
        TauCeti.SetLike.Face K) (w j)) =
      of fun i j ↦ (orderedBarycentricSubdivisionRealizationHomeomorph K
        (vertex (orderedBarycentricSubdivision K) (d.vertexEmbedding i)) : α →₀ ℝ) (w j) := by
  ext i j
  simp [subdivisionFace_def]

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
  rw [subdivision_single_apply_eq_sign_det (fun σ v ↦ faceBarycenter K σ v)
    (subdivisionBarycenter_injective K) (fun σ _ ↦ faceBarycenter_eq_zero_of_notMem σ)
    (fun σ _ ↦ faceBarycenter_pos_of_mem σ) c d (strictMono_subdivisionFace d)
    (fun i ↦ subdivisionFace_injective K (subdivisionFace_subdivisionBarycenter K _))
    (subdivisionFace_last_eq c d hd)]
  exact congrArg (fun M ↦ (SignType.sign M.det : R)) (of_faceBarycenter_eq c.vertexEmbedding d)

/-- The matrix of the barycentric coordinates, with respect to the vertices of `c`, of the images
under `|sd K| ≃ₜ |K|` of the vertices of a cell `d` of the barycentric subdivision whose vertices
are faces of `c` is invertible. -/
private theorem det_orderedBarycentricSubdivisionRealizationHomeomorph_ne_zero {n : ℕ}
    (c : RealizationCell K n) (d : RealizationCell (orderedBarycentricSubdivision K) n)
    (hd : ∀ i, subdivisionFace K (d.vertexEmbedding i) ⊆ c.val.val) :
    (of fun i j ↦ (orderedBarycentricSubdivisionRealizationHomeomorph K
      (vertex (orderedBarycentricSubdivision K) (d.vertexEmbedding i)) : α →₀ ℝ)
        (c.vertexEmbedding j)).det ≠ 0 := by
  rw [← of_faceBarycenter_eq c.vertexEmbedding d]
  exact det_ne_zero_of_strictMono (fun σ v ↦ faceBarycenter K σ v)
    (fun σ _ ↦ faceBarycenter_eq_zero_of_notMem σ) (fun σ _ ↦ faceBarycenter_pos_of_mem σ) c
    (strictMono_subdivisionFace d)
    (subdivisionFace_last_eq c d hd)

/-- If all the vertices of a cell `d` of the barycentric subdivision are faces of a cell `e`,
the matrix of linear combinations `B` read at the images of the vertices of `d` in `|K|` is the
product of the coordinate matrix of these images with respect to `e` and the matrix
`(B eₖ wⱼ)ₖⱼ`. -/
private theorem of_linearCombination_eq_mul {γ : Type*} {n : ℕ} (B : α → γ →₀ ℝ)
    (w : Fin (n + 1) → γ) {e : RealizationCell K n}
    {d : RealizationCell (orderedBarycentricSubdivision K) n}
    (hsub : ∀ i, subdivisionFace K (d.vertexEmbedding i) ⊆ e.val.val) :
    (of fun i j ↦ Finsupp.linearCombination ℝ B
      (orderedBarycentricSubdivisionRealizationHomeomorph K
        (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ) (w j)) =
      (of fun i k ↦ (orderedBarycentricSubdivisionRealizationHomeomorph K
        (vertex (orderedBarycentricSubdivision K) (d.vertexEmbedding i)) : α →₀ ℝ)
          (e.vertexEmbedding k)) * of fun k j ↦ B (e.vertexEmbedding k) (w j) := by
  -- The images of the vertices of `d` in `|K|` lie in the simplex of `e`.
  have hsupp : ∀ i, (orderedBarycentricSubdivisionRealizationHomeomorph K
      (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ).support ⊆ e.val.val := fun i v hv ↦ by
    rw [orderedBarycentricSubdivisionRealizationHomeomorph_vertex, Finsupp.mem_support_iff,
      faceBarycenter_apply] at hv
    split_ifs at hv with h
    · exact hsub i (by rw [subdivisionFace_def]; exact h)
    · exact absurd rfl hv
  ext i j
  simp only [Matrix.mul_apply, of_apply,
    RealizationCell.linearCombination_apply_eq_sum_vertexEmbedding (hsupp i)]

/-- The inductive step for iterated subdivisions: if the coefficient in a chain `z` of a cell `e`
of `K` is the sign of the determinant of the matrix `(B eᵢ wⱼ)ᵢⱼ`, then every cell `d` of the
subdivision of `e` whose vertices are faces of `e` and whose last vertex is the barycenter of `e`
has coefficient in `Sd z` the sign of the determinant of the matrix whose entries are the same
linear combinations `B` read at the images of its vertices in `|K|`. -/
private theorem subdivision_apply_eq_sign_det_linearCombination {γ : Type*} {n : ℕ}
    (B : α → γ →₀ ℝ) (w : Fin (n + 1) → γ) (z : OrderedSimplicialChain K R n)
    {e : RealizationCell K n}
    (hz : z e = (SignType.sign (of fun i j ↦ B (e.vertexEmbedding i) (w j)).det : R))
    {d : RealizationCell (orderedBarycentricSubdivision K) n}
    (hsub : ∀ i, subdivisionFace K (d.vertexEmbedding i) ⊆ e.val.val)
    (hlast : subdivisionBarycenter K e.val = d.vertexEmbedding (Fin.last n)) :
    subdivision R (subdivisionBarycenter K) n z d =
      (SignType.sign (of fun i j ↦ Finsupp.linearCombination ℝ B
        (orderedBarycentricSubdivisionRealizationHomeomorph K
          (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ) (w j)).det : R) := by
  rw [subdivision_apply_eq_mul (subdivisionBarycenter_injective K) _ hlast, hz,
    subdivision_subdivisionBarycenter_single_apply_eq_sign_det e d hsub, ← SignType.coe_mul,
    ← sign_mul, mul_comm, ← det_mul, of_linearCombination_eq_mul B w hsub]

/-- The determinant counterpart of `subdivision_apply_eq_sign_det_linearCombination`: if the
matrix `(B eᵢ wⱼ)ᵢⱼ` is invertible, so is the matrix of the combinations `B` read at the images
of the vertices of a cell `d` of the subdivision whose vertices are faces of `e`. -/
private theorem det_linearCombination_ne_zero {γ : Type*} {n : ℕ} (B : α → γ →₀ ℝ)
    (w : Fin (n + 1) → γ) {e : RealizationCell K n}
    (he : (of fun i j ↦ B (e.vertexEmbedding i) (w j)).det ≠ 0)
    {d : RealizationCell (orderedBarycentricSubdivision K) n}
    (hsub : ∀ i, subdivisionFace K (d.vertexEmbedding i) ⊆ e.val.val) :
    (of fun i j ↦ Finsupp.linearCombination ℝ B
      (orderedBarycentricSubdivisionRealizationHomeomorph K
        (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ) (w j)).det ≠ 0 := by
  rw [of_linearCombination_eq_mul B w hsub, det_mul]
  exact mul_ne_zero (det_orderedBarycentricSubdivisionRealizationHomeomorph_ne_zero e d hsub) he

end OrderedSimplicialChain

/-! ### Iterated subdivisions -/

namespace OrderedSimplicialChain

variable {α : Type*} [LinearOrder α] (K : _root_.AbstractSimplicialComplex α)
  {R : Type*} [Ring R]

/-- At level `0`: a cell `d` of `sd^0 K = K` which `b_0` maps into the closed simplex of the cell
`c` is `c`, and the coordinate matrix of its vertices with respect to those of `c` is the
identity. -/
private theorem eq_and_of_eq_one_of_forall_support_subset_zero {n : ℕ}
    (c : RealizationCell K n) {d : RealizationCell (K.orderedIteratedBarycentricSubdivision 0).2 n}
    (hd : ∀ i, (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph 0
      (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ).support ⊆ c.val.val) :
    d = c ∧ (of fun i j ↦ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph 0
      (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ) (c.vertexEmbedding j)) = 1 := by
  have hdc : d = c := by
    refine RealizationCell.ext (Finset.eq_of_subset_of_card_le ?_
      (c.property.trans d.property.symm).le)
    rw [← d.image_vertexEmbedding]
    refine Finset.image_subset_iff.2 fun i _ ↦ hd i ?_
    rw [support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_zero_vertex]
    exact Finset.mem_singleton_self _
  refine ⟨hdc, ?_⟩
  have hcd := hdc.symm
  subst hcd
  have h : (of fun i j ↦ (Finsupp.single (c.vertexEmbedding i) 1 : α →₀ ℝ)
      (c.vertexEmbedding j)) = 1 := by
    ext i j
    simp [Matrix.one_apply, Finsupp.single_apply, c.vertexEmbedding.injective.eq_iff]
  -- `sd^0 K` is `K` only up to unfolding the tower, so the matrix is restated on `K`.
  change (of fun i j ↦ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph 0
    (vertex K (c.vertexEmbedding i)) : α →₀ ℝ) (c.vertexEmbedding j)) = 1
  simpa using h

/-- A cell `d` of `sd^(r + 1) K` which `b_(r + 1)` maps into the closed simplex of an `n`-cell `c`
of `K` lies in the subdivision of an `n`-cell `e` of `sd^r K` which `b_r` maps into that simplex:
the largest vertex of `d`, a face of `sd^r K`, has at least `n + 1` vertices as the top of a chain
of `n + 1` faces, and at most `n + 1` since `b_r` does not lower dimension. -/
private theorem exists_cell_of_forall_support_subset_succ (r : ℕ) {n : ℕ}
    (c : RealizationCell K n)
    {d : RealizationCell (K.orderedIteratedBarycentricSubdivision (r + 1)).2 n}
    (hd : ∀ i, (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph (r + 1)
      (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ).support ⊆ c.val.val) :
    ∃ e : RealizationCell (K.orderedIteratedBarycentricSubdivision r).2 n,
      (∀ i, (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
        (vertex _ (e.vertexEmbedding i)) : α →₀ ℝ).support ⊆ c.val.val) ∧
      (∀ i, subdivisionFace (K.orderedIteratedBarycentricSubdivision r).2 (d.vertexEmbedding i) ⊆
        e.val.val) ∧
      subdivisionBarycenter (K.orderedIteratedBarycentricSubdivision r).2 e.val =
        d.vertexEmbedding (Fin.last n) := by
  set L := (K.orderedIteratedBarycentricSubdivision r).2
  have hτ := strictMono_subdivisionFace (K := L) d
  set s := subdivisionFace L (d.vertexEmbedding (Fin.last n))
  have hB : ∀ p ∈ s, (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
      (vertex L p) : α →₀ ℝ).support ⊆ c.val.val := fun p hp _ hv ↦
    hd (Fin.last n)
      ((mem_support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_succ_vertex K r
        _).2 ⟨p, hp, hv⟩)
  have hcard : s.card = n + 1 := le_antisymm
    ((card_le_card_biUnion_support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph K r
      (subdivisionFace_mem L _)).trans
        ((Finset.card_le_card (Finset.biUnion_subset.2 hB)).trans c.property.le))
    (add_one_le_card_subdivisionFace_last d)
  exact ⟨⟨⟨s, subdivisionFace_mem L _⟩, hcard⟩,
    fun i ↦ hB _ (RealizationCell.vertexEmbedding_mem _ i),
    fun i ↦ SetLike.face_le_iff.mp (hτ.monotone (Fin.le_last i)),
    subdivisionFace_injective L (subdivisionFace_subdivisionBarycenter L _)⟩

/-- The coordinate matrix of the images under `b_(r + 1) = b_r ∘ b_1` of the vertices of a cell `d`
of `sd^(r + 1) K` is the matrix of the linear combinations, with the weights of the images under
`b_1`, of the images under `b_r` of the vertices of `sd^r K`. -/
private theorem of_succ_eq_of_linearCombination (r : ℕ) {n : ℕ} (w : Fin (n + 1) → α)
    (d : RealizationCell (K.orderedIteratedBarycentricSubdivision (r + 1)).2 n) :
    (of fun i j ↦ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph (r + 1)
      (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ) (w j)) =
      of fun i j ↦ Finsupp.linearCombination ℝ (fun p ↦
        (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r (vertex _ p) : α →₀ ℝ))
          (orderedBarycentricSubdivisionRealizationHomeomorph _
            (vertex (orderedBarycentricSubdivision (K.orderedIteratedBarycentricSubdivision r).2)
              (d.vertexEmbedding i)) : _ →₀ ℝ) (w j) := by
  ext i j
  rw [of_apply, of_apply, orderedIteratedBarycentricSubdivisionRealizationHomeomorph_succ_apply,
    orderedIteratedBarycentricSubdivisionRealizationHomeomorph_apply K r]
  -- The two vertices agree after unfolding `sd^(r + 1) K` to the subdivision of `sd^r K`.
  rfl

/-- **The coefficients of the iterated subdivision operator are orientation signs.** Let `d` be an
`n`-cell of `sd^r K` which the canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|` maps into the closed
simplex of an `n`-cell `c` of `K`. The coefficient of `d` in the iterated subdivision `Sd^r c` is
the sign of the determinant of the matrix of the barycentric coordinates, with respect to the
vertices `c₀ < ⋯ < cₙ` of `c`, of the images under `b_r` of the vertices `d₀ < ⋯ < dₙ` of `d`. The
other cells have coefficient `0` (`AbstractSimplicialComplex.`
`support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_subset`). -/
theorem iteratedSubdivision_single_apply_eq_sign_det (r : ℕ) {n : ℕ} (c : RealizationCell K n)
    {d : RealizationCell (K.orderedIteratedBarycentricSubdivision r).2 n}
    (hd : ∀ i, (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
      (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ).support ⊆ c.val.val) :
    iteratedSubdivision K R n r (single c 1) d =
      (SignType.sign (of fun i j ↦ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
        (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ) (c.vertexEmbedding j)).det : R) := by
  induction r with
  | zero =>
    obtain ⟨hdc, h⟩ := eq_and_of_eq_one_of_forall_support_subset_zero K c hd
    rw [h, iteratedSubdivision_zero_apply, hdc, det_one, sign_one, SignType.coe_one]
    exact Finsupp.single_eq_same
  | succ r ih =>
    -- The cell `d` lies in the subdivision of a cell `e` of `sd^r K`, and `b_r` is linear on `e`.
    obtain ⟨e, he, hsub, hlast⟩ := exists_cell_of_forall_support_subset_succ K r c hd
    rw [iteratedSubdivision_succ_apply, of_succ_eq_of_linearCombination]
    exact subdivision_apply_eq_sign_det_linearCombination
      (fun p ↦ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r (vertex _ p) :
        α →₀ ℝ)) c.vertexEmbedding _ (ih he) hsub hlast

end OrderedSimplicialChain

end TauCeti

namespace AbstractSimplicialComplex

open TauCeti TauCeti.OrderedSimplicialChain

variable {α : Type*} [LinearOrder α] (K : _root_.AbstractSimplicialComplex α)

/-- **The canonical homeomorphism `b_r` is nondegenerate on the cells inside a cell.** If
`b_r : |sd^r K| ≃ₜ |K|` maps an `n`-cell `d` of `sd^r K` into the closed simplex of an `n`-cell `c`
of `K`, the matrix of the barycentric coordinates, with respect to the vertices of `c`, of the
images of the vertices of `d` is invertible. -/
theorem det_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_ne_zero (r : ℕ) {n : ℕ}
    (c : RealizationCell K n)
    {d : RealizationCell (K.orderedIteratedBarycentricSubdivision r).2 n}
    (hd : ∀ i, (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
      (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ).support ⊆ c.val.val) :
    (of fun i j ↦ (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
      (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ) (c.vertexEmbedding j)).det ≠ 0 := by
  induction r with
  | zero =>
    rw [(eq_and_of_eq_one_of_forall_support_subset_zero K c hd).2, det_one]
    exact one_ne_zero
  | succ r ih =>
    obtain ⟨e, he, hsub, -⟩ := exists_cell_of_forall_support_subset_succ K r c hd
    rw [of_succ_eq_of_linearCombination]
    exact det_linearCombination_ne_zero _ c.vertexEmbedding (ih he) hsub

end AbstractSimplicialComplex

namespace TauCeti.OrderedSimplicialChain

open AbstractSimplicialComplex

variable {α : Type*} [LinearOrder α] (K : _root_.AbstractSimplicialComplex α)
  {R : Type*} [Ring R]

/-- **The cells of the iterated subdivision of a cell.** Over a nontrivial ring, a cell `d` of
`sd^r K` occurs in the iterated subdivision `Sd^r c` of an `n`-cell `c` of `K` exactly when the
canonical homeomorphism `b_r : |sd^r K| ≃ₜ |K|` maps it into the closed simplex of `c`. -/
theorem mem_support_iteratedSubdivision_single_iff [Nontrivial R] (r : ℕ) {n : ℕ}
    (c : RealizationCell K n)
    {d : RealizationCell (K.orderedIteratedBarycentricSubdivision r).2 n} :
    d ∈ (iteratedSubdivision K R n r (single c 1)).support ↔
      ∀ i, (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
        (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ).support ⊆ c.val.val := by
  refine ⟨fun hd i ↦
    support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_subset K R c hd (by simp),
    fun hd ↦ ?_⟩
  rw [Finsupp.mem_support_iff, iteratedSubdivision_single_apply_eq_sign_det K r c hd]
  rcases (det_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_ne_zero K r c hd).lt_or_gt
    with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

/-- **The iterated subdivision of a cell.** The iterated subdivision `Sd^r c` of an `n`-cell `c` of
`K` is the sum of the `n`-cells `d` of `sd^r K` which the canonical homeomorphism
`b_r : |sd^r K| ≃ₜ |K|` maps into the closed simplex of `c`, each with coefficient the sign of the
determinant of the matrix of the barycentric coordinates, with respect to the vertices of `c`, of
the images of its vertices. -/
theorem iteratedSubdivision_single_eq_sum (r : ℕ) {n : ℕ}
    [Fintype (RealizationCell (K.orderedIteratedBarycentricSubdivision r).2 n)]
    (c : RealizationCell K n) :
    iteratedSubdivision K R n r (single c 1) =
      ∑ d ∈ Finset.univ.filter
          fun d : RealizationCell (K.orderedIteratedBarycentricSubdivision r).2 n ↦
            ∀ i, (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
              (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ).support ⊆ c.val.val,
        single d (SignType.sign (of fun i j ↦
          (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
            (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ) (c.vertexEmbedding j)).det : R) := by
  ext d
  rw [Finsupp.finsetSum_apply, Finset.sum_filter, Finset.sum_eq_single d
    (fun d' _ hd' ↦ by simp [Ne.symm hd']) (by simp)]
  by_cases hd : ∀ i, (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r
      (vertex _ (d.vertexEmbedding i)) : α →₀ ℝ).support ⊆ c.val.val
  · simp only [hd, implies_true, ↓reduceIte, Finsupp.single_eq_same]
    exact iteratedSubdivision_single_apply_eq_sign_det K r c hd
  · simp only [hd, ↓reduceIte]
    exact Finsupp.notMem_support_iff.mp fun hmem ↦ hd fun i ↦
      support_orderedIteratedBarycentricSubdivisionRealizationHomeomorph_subset K R c hmem
        (by simp)

end TauCeti.OrderedSimplicialChain
