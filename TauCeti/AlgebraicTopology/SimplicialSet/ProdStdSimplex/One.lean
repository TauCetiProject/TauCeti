/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular

/-!
# The nondegenerate simplices of the prism `Δ[p] ⊗ Δ[1]` as morphisms

Mathlib's `SSet.prodStdSimplex₁.nonDegenerateEquiv` enumerates the nondegenerate
`(p + 1)`-simplices of the prism `Δ[p] ⊗ Δ[1]`, and `SSet.prodStdSimplex₁.codimOneSimplex` its
`p`-simplices which are faces of them. This file repackages them as morphisms out of standard
simplices: `SSet.prodStdSimplex₁.ι i : Δ[p + 1] ⟶ Δ[p] ⊗ Δ[1]` is the `i`th nondegenerate
`(p + 1)`-simplex. We compute its first projection (`SSet.prodStdSimplex₁.ι_fst`) and its faces
opposite to the vertices `(i, 0)` and `(i, 1)` (`SSet.prodStdSimplex₁.δ_castSucc_ι`,
`SSet.prodStdSimplex₁.δ_succ_ι`), and identify the extreme faces `codimOneSimplex 0` and
`codimOneSimplex (Fin.last (p + 1))` with the top and bottom inclusions `ι₁` and `ι₀` of `Δ[p]`.
The map `Δ[p] ⊗ Δ[1] ⟶ K ⊗ L` classifying a pair `(x, y)` sends the `r`th nondegenerate simplex
to the pair of the `r`th degeneracy of `x` and a vertex map of `y`
(`SSet.prodStdSimplex₁.yonedaEquiv_symm_tensorHom_app_nonDegenerateEquiv`).
The vertices of the `k`th nondegenerate `(p + 1)`-simplex are `(i, 0)` at `i.castSucc` for `i ≤ k`
and `(i, 1)` at `i.succ` for `k ≤ i`, all distinct. Consequently a simplex of the prism lies in the
image of `ι k` exactly when its vertices over `0` lie at or before `k` and those over `1` at or
after `k` (`SSet.prodStdSimplex₁.mem_range_ι_iff`).

For `p = 1`, the square `Δ[1] ⊗ Δ[1]` is the union of the `2`-simplices `ι 0`, with vertices
`(0, 0), (0, 1), (1, 1)`, and `ι 1`, with vertices `(0, 0), (1, 0), (1, 1)`, glued along the
diagonal (`SSet.prodStdSimplex₁.δ_one_ι_zero`). We describe their sides as whiskered inclusions
of `Δ[0] ⊗ Δ[1]` and `Δ[1] ⊗ Δ[0]`, the form in which maps out of `Δ[1] ⊗ Z` are constrained on
`{i} × Z` and `Z × {i}`. We also give the sides and the diagonal as cartesian edges
`lift a b : Δ[1] ⟶ Δ[1] ⊗ Δ[1]` (`SSet.prodStdSimplex₁.δ_two_ι_one_eq_lift` and its
companions).
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

namespace prodStdSimplex₁

variable {p : ℕ}

/-- The `i`th nondegenerate `(p + 1)`-simplex of `Δ[p] ⊗ Δ[1]`, with vertices
`(0, 0), …, (i, 0), (i, 1), …, (p, 1)`, as a morphism `Δ[p + 1] ⟶ Δ[p] ⊗ Δ[1]`. -/
noncomputable def ι (i : Fin (p + 1)) : Δ[p + 1] ⟶ (Δ[p] ⊗ Δ[1] : SSet.{u}) :=
  yonedaEquiv.symm (nonDegenerateEquiv i).val

/-- The simplex represented by the inclusion of a nondegenerate prism simplex. -/
lemma yonedaEquiv_ι (i : Fin (p + 1)) :
    yonedaEquiv (ι.{u} i) = (nonDegenerateEquiv i).val :=
  Equiv.apply_symm_apply _ _

/-- The first projection of `ι i` is the degeneracy `σ i : Δ[p + 1] ⟶ Δ[p]`. -/
@[reassoc (attr := simp)]
lemma ι_fst (i : Fin (p + 1)) :
    ι.{u} i ≫ fst _ _ = stdSimplex.σ i :=
  yonedaEquiv.injective (yonedaEquiv_map _).symm

/-- The map classifying a pair `(x, y)` of a `p`-simplex and a `1`-simplex sends the `r`th
nondegenerate `(p + 1)`-simplex of the prism `Δ[p] ⊗ Δ[1]` to the pair of the `r`th degeneracy
of `x` and the image of `y` under the map `⦋p + 1⦌ ⟶ ⦋1⦌` sending the vertices `0, …, r` to `0`
and the other ones to `1`. -/
lemma yonedaEquiv_symm_tensorHom_app_nonDegenerateEquiv {K L : SSet.{u}} (x : K _⦋p⦌)
    (y : L _⦋1⦌) (r : Fin (p + 1)) :
    (yonedaEquiv.symm x ⊗ₘ yonedaEquiv.symm y).app _ (nonDegenerateEquiv r).val =
      ((K.σ r x, L.map (stdSimplex.objEquiv
        (stdSimplex.objMk₁.{u} r.succ.castSucc)).op y) : (K ⊗ L) _⦋p + 1⦌) := by
  apply Prod.ext
  · refine (congrArg ((yonedaEquiv.symm x).app _) (nonDegenerateEquiv_fst r)).trans ?_
    rw [yonedaEquiv_symm_app_objEquiv_symm, SimplicialObject.σ_def]
  · refine (congrArg ((yonedaEquiv.symm y).app _)
      ((nonDegenerateEquiv_snd r).trans (stdSimplex.objEquiv.symm_apply_apply _).symm)).trans ?_
    rw [yonedaEquiv_symm_app_objEquiv_symm, Fin.succ_castSucc]

/-- The face of `ι i` opposite to its vertex `(i, 0)`. -/
@[reassoc]
lemma δ_castSucc_ι (i : Fin (p + 1)) :
    stdSimplex.δ i.castSucc ≫ ι.{u} i =
      yonedaEquiv.symm (codimOneSimplex i.castSucc).val := by
  rw [ι, stdSimplex.δ_comp_yonedaEquiv_symm, δ_castSucc_nonDegenerateEquiv]

/-- The face of `ι i` opposite to its vertex `(i, 1)`. -/
@[reassoc]
lemma δ_succ_ι (i : Fin (p + 1)) :
    stdSimplex.δ i.succ ≫ ι.{u} i =
      yonedaEquiv.symm (codimOneSimplex i.succ).val := by
  rw [ι, stdSimplex.δ_comp_yonedaEquiv_symm, δ_succ_nonDegenerateEquiv]

/-- The `p`-simplex `codimOneSimplex j` of `Δ[p] ⊗ Δ[1]` is a section of the first projection. -/
@[reassoc]
lemma yonedaEquiv_symm_codimOneSimplex_fst (j : Fin (p + 2)) :
    yonedaEquiv.symm (codimOneSimplex.{u} j).val ≫ fst _ _ = 𝟙 _ :=
  yonedaEquiv.injective rfl

/-- The `p`-simplex of `Δ[p] ⊗ Δ[1]` whose second projection never takes the value `0` is the top
inclusion `ι₁`. -/
lemma yonedaEquiv_symm_codimOneSimplex_zero :
    yonedaEquiv.symm (codimOneSimplex.{u} (p := p) 0).val = ι₁ := by
  rw [Equiv.symm_apply_eq, ← Category.id_comp ι₁, yonedaEquiv_comp]
  refine Prod.ext rfl (stdSimplex.ext _ _ fun k ↦ ?_)
  simp [stdSimplex.objMk₁_apply]

/-- The `p`-simplex of `Δ[p] ⊗ Δ[1]` whose second projection is constant with value `0` is the
bottom inclusion `ι₀`. -/
lemma yonedaEquiv_symm_codimOneSimplex_last :
    yonedaEquiv.symm (codimOneSimplex.{u} (Fin.last (p + 1))).val = ι₀ := by
  rw [Equiv.symm_apply_eq, ← Category.id_comp ι₀, yonedaEquiv_comp]
  refine Prod.ext rfl (stdSimplex.ext _ _ fun k ↦ ?_)
  simp [stdSimplex.objMk₁_apply]

/-- The vertex at `i.castSucc` of the `k`th nondegenerate `(p + 1)`-simplex of `Δ[p] ⊗ Δ[1]` is
`(i, 0)` when `i ≤ k`. -/
lemma objEquiv_nonDegenerateEquiv_castSucc (k i : Fin (p + 1)) (hi : i ≤ k) :
    prodStdSimplex.objEquiv (nonDegenerateEquiv.{u} k).val i.castSucc = (i, 0) := by
  refine Prod.ext ?_ ?_
  · exact Fin.predAbove_castSucc_of_le _ _ hi
  · refine stdSimplex.objMk₁_of_castSucc_lt _ _ ?_
    rw [Fin.lt_def]
    simp only [Fin.val_castSucc, Fin.val_succ]
    have := Fin.le_def.1 hi
    lia

/-- The vertex at `i.succ` of the `k`th nondegenerate `(p + 1)`-simplex of `Δ[p] ⊗ Δ[1]` is
`(i, 1)` when `k ≤ i`. -/
lemma objEquiv_nonDegenerateEquiv_succ (k i : Fin (p + 1)) (hi : k ≤ i) :
    prodStdSimplex.objEquiv (nonDegenerateEquiv.{u} k).val i.succ = (i, 1) := by
  refine Prod.ext ?_ ?_
  · exact Fin.predAbove_succ_of_le _ _ hi
  · refine stdSimplex.objMk₁_of_le_castSucc _ _ ?_
    rw [Fin.le_def]
    simp only [Fin.val_castSucc, Fin.val_succ]
    have := Fin.le_def.1 hi
    lia

/-- The vertices of a nondegenerate `(p + 1)`-simplex of `Δ[p] ⊗ Δ[1]` are distinct. -/
lemma injective_objEquiv_nonDegenerateEquiv (k : Fin (p + 1)) :
    Function.Injective (prodStdSimplex.objEquiv (nonDegenerateEquiv.{u} k).val) :=
  (prodStdSimplex.nonDegenerate_iff_injective_objEquiv _).1 (nonDegenerateEquiv k).property

/-- The `j`th vertex of the `k`th nondegenerate `(p + 1)`-simplex of `Δ[p] ⊗ Δ[1]` is
`(k.predAbove j, 0)` for `j ≤ k` and `(k.predAbove j, 1)` otherwise. -/
lemma objEquiv_nonDegenerateEquiv_apply (k : Fin (p + 1)) (j : Fin (p + 2)) :
    prodStdSimplex.objEquiv (nonDegenerateEquiv.{u} k).val j =
      (k.predAbove j, if j ≤ k.castSucc then 0 else 1) := by
  -- This unfolds the coordinates of `nonDegenerateEquiv k` (Mathlib's `nonDegenerateEquiv_fst`
  -- and `nonDegenerateEquiv_snd`, both `rfl`) and the evaluation of `objEquiv` (Mathlib's
  -- `objEquiv_apply_fst` and `objEquiv_apply_snd`, both `rfl`). Rewriting with these lemmas fails:
  -- they are stated for `Δ[p] _⦋n⦌ ⊗ Δ[1] _⦋n⦌`, and the simplex here lies in `(Δ[p] ⊗ Δ[1]) _⦋n⦌`.
  change (k.predAbove j, stdSimplex.objMk₁.{u} k.succ.castSucc j) = _
  rw [stdSimplex.objMk₁_apply]
  congr 2
  simp [Fin.lt_def, Fin.le_def]
  omega

/-- A simplex of `Δ[p] ⊗ Δ[1]` lies in the `k`th nondegenerate `(p + 1)`-simplex exactly when
its vertices with second coordinate `0` have first coordinate at most `k`, and those with
second coordinate `1` have first coordinate at least `k`. -/
lemma mem_range_ι_iff {n : ℕ} (k : Fin (p + 1)) (x : (Δ[p] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    x ∈ (Subcomplex.range (ι k)).obj _ ↔
      ∀ i, (x.2 i = 0 → x.1 i ≤ k) ∧ (x.2 i = 1 → k ≤ x.1 i) := by
  rw [Subcomplex.range_eq_ofSimplex, ← Subcomplex.ofSimplex_le_iff,
    prodStdSimplex.ofSimplex_le_ofSimplex_iff]
  simp only [Set.range_subset_iff, Set.mem_range, yonedaEquiv_ι]
  refine forall_congr' fun i ↦ ?_
  -- Expose coordinate evaluation hidden by the product presheaf.
  change (∃ j, prodStdSimplex.objEquiv (nonDegenerateEquiv.{u} k).val j = (x.1 i, x.2 i)) ↔ _
  generalize x.1 i = a
  generalize x.2 i = b
  simp only [objEquiv_nonDegenerateEquiv_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨j, rfl, rfl⟩
    split_ifs with h
    · refine ⟨fun _ ↦ ?_, fun h' ↦ absurd h' (by decide)⟩
      rw [Fin.predAbove_of_le_castSucc _ _ h, Fin.le_def]
      simpa [Fin.le_def] using h
    · refine ⟨fun h' ↦ absurd h' (by decide), fun _ ↦ ?_⟩
      rw [not_le] at h
      rw [Fin.predAbove_of_castSucc_lt _ _ h, Fin.le_def]
      simp [Fin.lt_def] at h ⊢
      omega
  · intro h
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have ha := h.1 rfl
      exact ⟨a.castSucc, Fin.predAbove_castSucc_of_le _ _ ha,
        ite_eq_left (Fin.castSucc_le_castSucc_iff.2 ha)⟩
    · have ha := h.2 rfl
      refine ⟨a.succ, Fin.predAbove_succ_of_le _ _ ha, ite_eq_right ?_⟩
      rw [Fin.le_def] at ha ⊢
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega

/-- Each nondegenerate prism simplex embeds as a subcomplex of the prism. -/
instance (k : Fin (p + 1)) : Mono (ι.{u} k) := by
  unfold ι
  infer_instance

/-! ### The square `Δ[1] ⊗ Δ[1]` -/

/-- The side of `ι 0 : Δ[2] ⟶ Δ[1] ⊗ Δ[1]` opposite to its vertex `(1, 1)` is the edge
`{0} × Δ[1]`. -/
@[reassoc]
lemma δ_two_ι_zero :
    stdSimplex.δ 2 ≫ ι.{u} (p := 1) 0 =
      lift (stdSimplex.σ 0) (𝟙 _) ≫ stdSimplex.δ 1 ▷ Δ[1] := by
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  ext i : 2
  fin_cases i <;> rfl

/-- The side of `ι 1 : Δ[2] ⟶ Δ[1] ⊗ Δ[1]` opposite to its vertex `(0, 0)` is the edge
`{1} × Δ[1]`. -/
@[reassoc]
lemma δ_zero_ι_one :
    stdSimplex.δ 0 ≫ ι.{u} (p := 1) 1 =
      lift (stdSimplex.σ 0) (𝟙 _) ≫ stdSimplex.δ 0 ▷ Δ[1] := by
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  ext i : 2
  fin_cases i <;> rfl

/-- The side of `ι 0 : Δ[2] ⟶ Δ[1] ⊗ Δ[1]` opposite to its vertex `(0, 0)` is the edge
`Δ[1] × {1}`. -/
@[reassoc]
lemma δ_zero_ι_zero :
    stdSimplex.δ 0 ≫ ι.{u} (p := 1) 0 =
      lift (𝟙 _) (stdSimplex.σ 0) ≫ Δ[1] ◁ stdSimplex.δ 0 := by
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  ext i : 2
  fin_cases i <;> rfl

/-- The side of `ι 1 : Δ[2] ⟶ Δ[1] ⊗ Δ[1]` opposite to its vertex `(1, 1)` is the edge
`Δ[1] × {0}`. -/
@[reassoc]
lemma δ_two_ι_one :
    stdSimplex.δ 2 ≫ ι.{u} (p := 1) 1 =
      lift (𝟙 _) (stdSimplex.σ 0) ≫ Δ[1] ◁ stdSimplex.δ 1 := by
  apply yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  ext i : 2
  fin_cases i <;> rfl

/-- The two `2`-simplices `ι 0` and `ι 1` of `Δ[1] ⊗ Δ[1]` share their diagonal, the edge from
`(0, 0)` to `(1, 1)`. -/
@[reassoc]
lemma δ_one_ι_zero : stdSimplex.δ 1 ≫ ι.{u} (p := 1) 0 = stdSimplex.δ 1 ≫ ι 1 :=
  (δ_succ_ι 0).trans (δ_castSucc_ι 1).symm

/-- The common long edge of the two triangles is the diagonal of the square. -/
@[reassoc]
lemma δ_one_ι_zero_eq_lift :
    stdSimplex.δ 1 ≫ ι.{u} (p := 1) 0 = lift (𝟙 _) (𝟙 _) := by
  apply yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_ι]
  apply prodStdSimplex.objEquiv.injective
  ext i : 2
  fin_cases i <;> rfl

/-- The side `{0} × Δ[1]` of the square, as a cartesian edge. -/
@[reassoc]
lemma δ_two_ι_zero_eq_lift :
    stdSimplex.δ 2 ≫ ι.{u} (p := 1) 0 = lift (stdSimplex.σ 0 ≫ stdSimplex.δ 1) (𝟙 _) := by
  rw [δ_two_ι_zero, lift_whiskerRight]

/-- The side `{1} × Δ[1]` of the square, as a cartesian edge. -/
@[reassoc]
lemma δ_zero_ι_one_eq_lift :
    stdSimplex.δ 0 ≫ ι.{u} (p := 1) 1 = lift (stdSimplex.σ 0 ≫ stdSimplex.δ 0) (𝟙 _) := by
  rw [δ_zero_ι_one, lift_whiskerRight]

/-- The side `Δ[1] × {1}` of the square, as a cartesian edge. -/
@[reassoc]
lemma δ_zero_ι_zero_eq_lift :
    stdSimplex.δ 0 ≫ ι.{u} (p := 1) 0 = lift (𝟙 _) (stdSimplex.σ 0 ≫ stdSimplex.δ 0) := by
  rw [δ_zero_ι_zero, lift_whiskerLeft]

/-- The side `Δ[1] × {0}` of the square, as a cartesian edge. -/
@[reassoc]
lemma δ_two_ι_one_eq_lift :
    stdSimplex.δ 2 ≫ ι.{u} (p := 1) 1 = lift (𝟙 _) (stdSimplex.σ 0 ≫ stdSimplex.δ 1) := by
  rw [δ_two_ι_one, lift_whiskerLeft]

end prodStdSimplex₁

end SSet
