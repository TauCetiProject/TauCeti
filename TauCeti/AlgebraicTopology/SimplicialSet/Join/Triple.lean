/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Maps to the two bracketings of a triple join

The simplices of a triple join of simplicial sets `K`, `L` and `M` split their vertices into three
consecutive segments, so both bracketings `(K ⋆ L) ⋆ M` and `K ⋆ (L ⋆ M)` project to `Δ[2]`, and
`K`, `L` and `M` are their parts over the three vertices. A map from `X` to either bracketing is
described by the same *triple join data* (`SSet.TripleJoinData X K L M`): a map `p : X ⟶ Δ[2]`
together with maps to `K`, `L` and `M` from the parts of `X` over the vertices `0`, `1` and `2`.
Comparing the two descriptions gives the associator of the join.

## Main definitions

* `SSet.TripleJoinData X K L M`: triple join data, with their restriction
  `SSet.TripleJoinData.precomp` along maps `Y ⟶ X` and their composition
  `SSet.TripleJoinData.postcomp` with maps of the three factors.
* `SSet.join.leftTripleπ`, `SSet.join.rightTripleπ`: the projections of `(K ⋆ L) ⋆ M` and
  `K ⋆ (L ⋆ M)` to `Δ[2]`, obtained from `Δ[1] ⋆ Δ[0] ≅ Δ[2]` and `Δ[0] ⋆ Δ[1] ≅ Δ[2]`.
* `SSet.join.leftTripleHomEquiv`, `SSet.join.rightTripleHomEquiv`: maps from `X` to `(K ⋆ L) ⋆ M`
  and to `K ⋆ (L ⋆ M)` correspond to triple join data on `X`.

## Main results

* `SSet.join.leftTripleHomEquiv_comp`, `SSet.join.rightTripleHomEquiv_comp`: the correspondences
  are natural in `X`.
* `SSet.join.leftTripleHomEquiv_comp_map`, `SSet.join.rightTripleHomEquiv_comp_map`: they are
  natural in `K`, `L` and `M`.
* `SSet.join.left_triple_hom_ext`, `SSet.join.right_triple_hom_ext`: maps to a triple join are equal
  when they agree on the parts over the three vertices of `Δ[2]`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.8 (the simplicial join).
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

variable {X Y Z K L M K' L' M' K'' L'' M'' : SSet.{u}}

/-- The data of a map from `X` to a triple join of `K`, `L` and `M`: a map `p : X ⟶ Δ[2]` and maps
to `K`, `L` and `M` from the parts of `X` over the vertices `0`, `1` and `2`. -/
structure TripleJoinData (X K L M : SSet.{u}) where
  /-- The map to `Δ[2]`. -/
  p : X ⟶ Δ[2]
  /-- The map to `K` from the part over the vertex `0`. -/
  left : (joinFiber p 0 : SSet) ⟶ K
  /-- The map to `L` from the part over the vertex `1`. -/
  middle : (joinFiber p 1 : SSet) ⟶ L
  /-- The map to `M` from the part over the vertex `2`. -/
  right : (joinFiber p 2 : SSet) ⟶ M

namespace TripleJoinData

/-- Triple join data are equal when their maps to `Δ[2]` agree and their maps to `K`, `L` and `M`
agree on every simplex. -/
@[ext]
lemma ext {d d' : TripleJoinData X K L M} (hp : d.p = d'.p)
    (hl : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ (joinFiber d.p 0).obj n)
      (hx' : x ∈ (joinFiber d'.p 0).obj n), d.left.app n ⟨x, hx⟩ = d'.left.app n ⟨x, hx'⟩)
    (hm : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ (joinFiber d.p 1).obj n)
      (hx' : x ∈ (joinFiber d'.p 1).obj n), d.middle.app n ⟨x, hx⟩ = d'.middle.app n ⟨x, hx'⟩)
    (hr : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ (joinFiber d.p 2).obj n)
      (hx' : x ∈ (joinFiber d'.p 2).obj n), d.right.app n ⟨x, hx⟩ = d'.right.app n ⟨x, hx'⟩) :
    d = d' := by
  obtain ⟨p, l, m, r⟩ := d
  obtain ⟨p', l', m', r'⟩ := d'
  obtain rfl : p = p' := hp
  congr 1
  · ext n ⟨x, hx⟩
    exact hl n x hx hx
  · ext n ⟨x, hx⟩
    exact hm n x hx hx
  · ext n ⟨x, hx⟩
    exact hr n x hx hx

/-- The restriction of triple join data on `X` along a map `g : Y ⟶ X`. -/
@[expose, simps p]
def precomp (d : TripleJoinData X K L M) (g : Y ⟶ X) : TripleJoinData Y K L M where
  p := g ≫ d.p
  left := (joinFiber d.p 0).fromPreimage g ≫ d.left
  middle := (joinFiber d.p 1).fromPreimage g ≫ d.middle
  right := (joinFiber d.p 2).fromPreimage g ≫ d.right

/-- The map to `K` of restricted triple join data is the restriction of the map to `K`. -/
@[simp]
lemma precomp_left_app (d : TripleJoinData X K L M) (g : Y ⟶ X) {n : SimplexCategoryᵒᵖ}
    (y : Y.obj n) (hy : y ∈ (joinFiber (d.precomp g).p 0).obj n) :
    dsimp% (d.precomp g).left.app n ⟨y, hy⟩ = d.left.app n ⟨g.app n y, hy⟩ :=
  (rfl)

/-- The map to `L` of restricted triple join data is the restriction of the map to `L`. -/
@[simp]
lemma precomp_middle_app (d : TripleJoinData X K L M) (g : Y ⟶ X) {n : SimplexCategoryᵒᵖ}
    (y : Y.obj n) (hy : y ∈ (joinFiber (d.precomp g).p 1).obj n) :
    dsimp% (d.precomp g).middle.app n ⟨y, hy⟩ = d.middle.app n ⟨g.app n y, hy⟩ :=
  (rfl)

/-- The map to `M` of restricted triple join data is the restriction of the map to `M`. -/
@[simp]
lemma precomp_right_app (d : TripleJoinData X K L M) (g : Y ⟶ X) {n : SimplexCategoryᵒᵖ}
    (y : Y.obj n) (hy : y ∈ (joinFiber (d.precomp g).p 2).obj n) :
    dsimp% (d.precomp g).right.app n ⟨y, hy⟩ = d.right.app n ⟨g.app n y, hy⟩ :=
  (rfl)

@[simp]
lemma precomp_id (d : TripleJoinData X K L M) : d.precomp (𝟙 X) = d :=
  ext (by simp) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

@[simp]
lemma precomp_precomp (d : TripleJoinData X K L M) (g : Y ⟶ X) (h : Z ⟶ Y) :
    (d.precomp g).precomp h = d.precomp (h ≫ g) :=
  ext (by simp) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

/-- Composition of triple join data with maps `f : K ⟶ K'`, `g : L ⟶ L'` and `h : M ⟶ M'`. -/
@[expose, simps]
def postcomp (d : TripleJoinData X K L M) (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') :
    TripleJoinData X K' L' M' where
  p := d.p
  left := d.left ≫ f
  middle := d.middle ≫ g
  right := d.right ≫ h

@[simp]
lemma postcomp_id (d : TripleJoinData X K L M) : d.postcomp (𝟙 K) (𝟙 L) (𝟙 M) = d := by
  simp [postcomp]

@[simp]
lemma postcomp_postcomp (d : TripleJoinData X K L M) (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M')
    (f' : K' ⟶ K'') (g' : L' ⟶ L'') (h' : M' ⟶ M'') :
    (d.postcomp f g h).postcomp f' g' h' = d.postcomp (f ≫ f') (g ≫ g') (h ≫ h') := by
  simp [postcomp]

lemma precomp_postcomp (d : TripleJoinData X K L M) (a : Y ⟶ X) (f : K ⟶ K') (g : L ⟶ L')
    (h : M ⟶ M') : (d.postcomp f g h).precomp a = (d.precomp a).postcomp f g h :=
  (rfl)

end TripleJoinData

/-- The degeneracy `Δ[2] ⟶ Δ[1]` at `i` acts on vertices by `Fin.predAbove i`. -/
private lemma σ_app_apply (i : Fin 2) {d : ℕ} (x : (Δ[2] : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    (stdSimplex.{u}.σ i : Δ[2] ⟶ Δ[1]).app _ x j = i.predAbove (x j) :=
  (rfl)

/-- Maps to `Δ[2]` are equal when their composites with the two degeneracies `Δ[2] ⟶ Δ[1]` are. -/
private lemma hom_ext_σ {f g : X ⟶ Δ[2]}
    (h₀ : f ≫ (stdSimplex.σ 0 : Δ[2] ⟶ Δ[1]) = g ≫ stdSimplex.σ 0)
    (h₁ : f ≫ (stdSimplex.σ 1 : Δ[2] ⟶ Δ[1]) = g ≫ stdSimplex.σ 1) : f = g := by
  refine stdSimplex.hom_ext fun y ↦ stdSimplex.ext _ _ fun j ↦ ?_
  have h₀' := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ s j)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) y)
  have h₁' := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ s j)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) y)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, σ_app_apply] at h₀' h₁'
  have key : ∀ a b : Fin 3, (0 : Fin 2).predAbove a = (0 : Fin 2).predAbove b →
      (1 : Fin 2).predAbove a = (1 : Fin 2).predAbove b → a = b := by decide
  exact key _ _ h₀' h₁'

/-- A degeneracy `Δ[2] ⟶ Δ[1]` sends the constant map at `e` to the constant map at its image. -/
private lemma const_comp_σ (i : Fin 2) (e : Fin 3) :
    (const (stdSimplex.const 2 e _) : X ⟶ Δ[2]) ≫ (stdSimplex.σ i : Δ[2] ⟶ Δ[1]) =
      const (stdSimplex.const 1 (i.predAbove e) _) := by
  rw [const_comp]
  exact congrArg const (stdSimplex.ext _ _ fun _ ↦ rfl)

/-- The part of `X` over the vertex `0` of `Δ[2]` is its part over the vertex `0` of `Δ[1]` along
the degeneracy identifying the vertices `1` and `2`. -/
private lemma joinFiber_σ_one_zero (p : X ⟶ Δ[2]) :
    joinFiber (p ≫ (stdSimplex.σ 1 : Δ[2] ⟶ Δ[1])) 0 = joinFiber p 0 := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ n
  have key : ∀ a : Fin 3, (1 : Fin 2).predAbove a = 0 ↔ a = 0 := by decide
  simp only [mem_joinFiber_iff, NatTrans.comp_app, ConcreteCategory.comp_apply, σ_app_apply, key]

/-- The part of `X` over the vertex `2` of `Δ[2]` is its part over the vertex `1` of `Δ[1]` along
the degeneracy identifying the vertices `0` and `1`. -/
private lemma joinFiber_σ_zero_one (p : X ⟶ Δ[2]) :
    joinFiber (p ≫ (stdSimplex.σ 0 : Δ[2] ⟶ Δ[1])) 1 = joinFiber p 2 := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ n
  have key : ∀ a : Fin 3, (0 : Fin 2).predAbove a = 1 ↔ a = 2 := by decide
  simp only [mem_joinFiber_iff, NatTrans.comp_app, ConcreteCategory.comp_apply, σ_app_apply, key]

/-- Let `i` be a degeneracy `Δ[2] ⟶ Δ[1]` and `i'` the other one. The part of `X` whose images
under them are the vertices `a` and `b` of `Δ[1]`, as an iterated part, lies over the vertex `e` of
`Δ[2]` with these images. -/
private lemma range_ι_comp_ι_le (p : X ⟶ Δ[2]) {i i' : Fin 2} (hi : i ≠ i') {a b : Fin 2}
    {e : Fin 3} (ha : i.predAbove e = a) (hb : i'.predAbove e = b) :
    Subcomplex.range ((joinFiber ((joinFiber (p ≫ (stdSimplex.σ i : Δ[2] ⟶ Δ[1])) a).ι ≫
      p ≫ (stdSimplex.σ i' : Δ[2] ⟶ Δ[1])) b).ι ≫
        (joinFiber (p ≫ (stdSimplex.σ i : Δ[2] ⟶ Δ[1])) a).ι) ≤ joinFiber p e := by
  rw [range_le_joinFiber_iff]
  have h : ((joinFiber ((joinFiber (p ≫ (stdSimplex.σ i : Δ[2] ⟶ Δ[1])) a).ι ≫
      p ≫ (stdSimplex.σ i' : Δ[2] ⟶ Δ[1])) b).ι ≫
        (joinFiber (p ≫ (stdSimplex.σ i : Δ[2] ⟶ Δ[1])) a).ι ≫ p) ≫
          (stdSimplex.σ i : Δ[2] ⟶ Δ[1]) = const (stdSimplex.const 1 a _) := by
    rw [Category.assoc, Category.assoc, joinFiber_ι_comp, comp_const]
  have h' : ((joinFiber ((joinFiber (p ≫ (stdSimplex.σ i : Δ[2] ⟶ Δ[1])) a).ι ≫
      p ≫ (stdSimplex.σ i' : Δ[2] ⟶ Δ[1])) b).ι ≫
        (joinFiber (p ≫ (stdSimplex.σ i : Δ[2] ⟶ Δ[1])) a).ι ≫ p) ≫
          (stdSimplex.σ i' : Δ[2] ⟶ Δ[1]) = const (stdSimplex.const 1 b _) := by
    rw [Category.assoc, Category.assoc, joinFiber_ι_comp]
  rw [Category.assoc]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 0) := by lia
  · exact hom_ext_σ (by rw [h, const_comp_σ, ha]) (by rw [h', const_comp_σ, hb])
  · exact hom_ext_σ (by rw [h', const_comp_σ, hb]) (by rw [h, const_comp_σ, ha])

namespace join

variable (K L M) in
/-- The projection of `(K ⋆ L) ⋆ M` to `Δ[2]`: the join of the projection of `K ⋆ L` to `Δ[1]` and
the map `M ⟶ Δ[0]`, followed by `Δ[1] ⋆ Δ[0] ≅ Δ[2]`. -/
noncomputable def leftTripleπ : join (join K L) M ⟶ Δ[2] :=
  map (π K L) (stdSimplex.isTerminalObj₀.from M) ≫ (stdSimplexIso 1 0).hom

variable (K L M) in
/-- The projection of `K ⋆ (L ⋆ M)` to `Δ[2]`: the join of the map `K ⟶ Δ[0]` and the projection of
`L ⋆ M` to `Δ[1]`, followed by `Δ[0] ⋆ Δ[1] ≅ Δ[2]`. -/
noncomputable def rightTripleπ : join K (join L M) ⟶ Δ[2] :=
  map (stdSimplex.isTerminalObj₀.from K) (π L M) ≫ (stdSimplexIso 0 1).hom

variable (K L M) in
/-- Over `K ⋆ L`, the projection of `(K ⋆ L) ⋆ M` is the projection to `Δ[1]`, as the face of `Δ[2]`
with vertices `0` and `1`. -/
@[reassoc]
lemma inl_leftTripleπ : inl (join K L) M ≫ leftTripleπ K L M = π K L ≫ stdSimplex.δ 2 := by
  rw [leftTripleπ, inl_map_assoc]
  congr 1
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  exact (yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 1) (m := 0) j).trans (by fin_cases j <;> rfl)

variable (K L M) in
/-- The projection of `(K ⋆ L) ⋆ M` sends `M` to the vertex `2`. -/
@[reassoc (attr := simp)]
lemma inr_leftTripleπ :
    inr (join K L) M ≫ leftTripleπ K L M = const (stdSimplex.const 2 2 _) := by
  rw [leftTripleπ, inr_map_assoc, ← comp_const (stdSimplex.isTerminalObj₀.from M)]
  congr 1
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  exact (yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 1) (m := 0) j).trans (by fin_cases j; rfl)

variable (K L M) in
/-- The projection of `K ⋆ (L ⋆ M)` sends `K` to the vertex `0`. -/
@[reassoc (attr := simp)]
lemma inl_rightTripleπ :
    inl K (join L M) ≫ rightTripleπ K L M = const (stdSimplex.const 2 0 _) := by
  rw [rightTripleπ, inl_map_assoc, ← comp_const (stdSimplex.isTerminalObj₀.from K)]
  congr 1
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  exact (yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 0) (m := 1) j).trans (by fin_cases j; rfl)

variable (K L M) in
/-- Over `L ⋆ M`, the projection of `K ⋆ (L ⋆ M)` is the projection to `Δ[1]`, as the face of `Δ[2]`
with vertices `1` and `2`. -/
@[reassoc]
lemma inr_rightTripleπ : inr K (join L M) ≫ rightTripleπ K L M = π L M ≫ stdSimplex.δ 0 := by
  rw [rightTripleπ, inr_map_assoc]
  congr 1
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
  exact (yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 0) (m := 1) j).trans (by fin_cases j <;> rfl)

variable (K L M) in
/-- The degeneracy identifying the vertices `0` and `1` of `Δ[2]` carries the projection of
`(K ⋆ L) ⋆ M` to `Δ[2]` to its projection to `Δ[1]`. -/
@[reassoc (attr := simp)]
lemma leftTripleπ_σ_zero : leftTripleπ K L M ≫ stdSimplex.σ 0 = π (join K L) M := by
  refine hom_ext_stdSimplex ?_ ?_
  · rw [inl_leftTripleπ_assoc, inl_π, ← comp_const (π K L)]
    congr 1
    refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
    fin_cases j <;> rfl
  · rw [inr_leftTripleπ_assoc, inr_π, const_comp_σ]
    rfl

variable (K L M) in
/-- The degeneracy identifying the vertices `1` and `2` of `Δ[2]` carries the projection of
`K ⋆ (L ⋆ M)` to `Δ[2]` to its projection to `Δ[1]`. -/
@[reassoc (attr := simp)]
lemma rightTripleπ_σ_one : rightTripleπ K L M ≫ stdSimplex.σ 1 = π K (join L M) := by
  refine hom_ext_stdSimplex ?_ ?_
  · rw [inl_rightTripleπ_assoc, inl_π, const_comp_σ]
    rfl
  · rw [inr_rightTripleπ_assoc, inr_π, ← comp_const (π L M)]
    congr 1
    refine yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ ?_)
    fin_cases j <;> rfl

variable (K L M) in
/-- The degeneracy `σ 1` is a retraction of the face of `Δ[2]` with vertices `0` and `1`. -/
private lemma inl_leftTripleπ_σ_one :
    inl (join K L) M ≫ leftTripleπ K L M ≫ stdSimplex.σ 1 = π K L := by
  rw [inl_leftTripleπ_assoc]
  exact (congrArg (π K L ≫ ·) (stdSimplex.{u}.δ_comp_σ_succ (i := (1 : Fin 2)))).trans
    (Category.comp_id _)

variable (K L M) in
/-- The degeneracy `σ 0` is a retraction of the face of `Δ[2]` with vertices `1` and `2`. -/
private lemma inr_rightTripleπ_σ_zero :
    inr K (join L M) ≫ rightTripleπ K L M ≫ stdSimplex.σ 0 = π L M := by
  rw [inr_rightTripleπ_assoc]
  exact (congrArg (π L M ≫ ·) (stdSimplex.{u}.δ_comp_σ_self (i := (0 : Fin 2)))).trans
    (Category.comp_id _)

/-- The projection of `(K ⋆ L) ⋆ M` to `Δ[2]` is natural in `K`, `L` and `M`. -/
@[reassoc (attr := simp)]
lemma map_leftTripleπ (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') :
    map (map f g) h ≫ leftTripleπ K' L' M' = leftTripleπ K L M := by
  rw [leftTripleπ, leftTripleπ, ← map_comp_assoc, map_π, stdSimplex.isTerminalObj₀.comp_from]

/-- The projection of `K ⋆ (L ⋆ M)` to `Δ[2]` is natural in `K`, `L` and `M`. -/
@[reassoc (attr := simp)]
lemma map_rightTripleπ (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') :
    map f (map g h) ≫ rightTripleπ K' L' M' = rightTripleπ K L M := by
  rw [rightTripleπ, rightTripleπ, ← map_comp_assoc, map_π, stdSimplex.isTerminalObj₀.comp_from]

/-- For three points, the projection of `(Δ[0] ⋆ Δ[0]) ⋆ Δ[0]` to `Δ[2]` is the isomorphism obtained
from `Δ[0] ⋆ Δ[0] ≅ Δ[1]` and `Δ[1] ⋆ Δ[0] ≅ Δ[2]`. -/
lemma leftTripleπ_stdSimplex_zero : leftTripleπ (Δ[0] : SSet.{u}) Δ[0] Δ[0] =
    map (stdSimplexIso 0 0).hom (𝟙 _) ≫ (stdSimplexIso 1 0).hom := by
  rw [leftTripleπ, stdSimplexIso_zero_zero_hom, stdSimplex.isTerminalObj₀.hom_ext (𝟙 _)]

/-- For three points, the projection of `Δ[0] ⋆ (Δ[0] ⋆ Δ[0])` to `Δ[2]` is the isomorphism obtained
from `Δ[0] ⋆ Δ[0] ≅ Δ[1]` and `Δ[0] ⋆ Δ[1] ≅ Δ[2]`. -/
lemma rightTripleπ_stdSimplex_zero : rightTripleπ (Δ[0] : SSet.{u}) Δ[0] Δ[0] =
    map (𝟙 _) (stdSimplexIso 0 0).hom ≫ (stdSimplexIso 0 1).hom := by
  rw [rightTripleπ, stdSimplexIso_zero_zero_hom, stdSimplex.isTerminalObj₀.hom_ext (𝟙 _)]

/-- Maps `F` and `G` to `(K ⋆ L) ⋆ M` are equal when they agree on the parts over the three vertices
of `Δ[2]` along the projection of `F`. -/
theorem left_triple_hom_ext {F G : X ⟶ join (join K L) M}
    (h : ∀ e, (joinFiber (F ≫ leftTripleπ K L M) e).ι ≫ F =
      (joinFiber (F ≫ leftTripleπ K L M) e).ι ≫ G) : F = G := by
  have hp : F ≫ leftTripleπ K L M = G ≫ leftTripleπ K L M :=
    hom_ext_joinFiber_stdSimplex (F ≫ leftTripleπ K L M) fun e ↦ by rw [reassoc_of% h e]
  -- A map `a` to `X` over a vertex of `Δ[2]` factors through the corresponding part of `X`.
  have h' {W : SSet.{u}} (a : W ⟶ X) (e : Fin 3)
      (ha : a ≫ F ≫ leftTripleπ K L M = const (stdSimplex.const 2 e _)) : a ≫ F = a ≫ G := by
    rw [← Subcomplex.lift_ι a ((range_le_joinFiber_iff _ _ _).2 ha), Category.assoc, h,
      Category.assoc]
  have hπ : F ≫ π (join K L) M = G ≫ π (join K L) M := by
    rw [← leftTripleπ_σ_zero, reassoc_of% hp]
  refine hom_ext_joinFiber (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · -- Over `0` both maps factor through `K ⋆ L`, where they are compared over `Δ[1]`.
    obtain ⟨a, ha⟩ := exists_comp_inl_eq_iff.2
      ((Category.assoc _ _ _).trans (joinFiber_ι_comp (F ≫ π (join K L) M) 0))
    obtain ⟨b, hb⟩ := (exists_comp_inl_eq_iff (F := (joinFiber (F ≫ π (join K L) M) 0).ι ≫ G)).2
      (by rw [Category.assoc, ← hπ, joinFiber_ι_comp])
    rw [← ha, ← hb]
    congr 1
    refine hom_ext_joinFiber fun e ↦ ?_
    rw [← cancel_mono (inl (join K L) M), Category.assoc, Category.assoc, ha, hb,
      ← Category.assoc, ← Category.assoc]
    refine h' _ e.castSucc ?_
    rw [Category.assoc, ← reassoc_of% ha, inl_leftTripleπ, ← Category.assoc a,
      joinFiber_ι_comp_assoc, const_comp]
    exact congrArg const (stdSimplex.ext _ _ fun _ ↦ by fin_cases e <;> rfl)
  · refine h' _ 2 ((range_le_joinFiber_iff _ _ _).1 ?_)
    rw [← joinFiber_σ_zero_one, Category.assoc, leftTripleπ_σ_zero]
    exact (Subfunctor.range_ι _).le

/-- Maps `F` and `G` to `K ⋆ (L ⋆ M)` are equal when they agree on the parts over the three vertices
of `Δ[2]` along the projection of `F`. -/
theorem right_triple_hom_ext {F G : X ⟶ join K (join L M)}
    (h : ∀ e, (joinFiber (F ≫ rightTripleπ K L M) e).ι ≫ F =
      (joinFiber (F ≫ rightTripleπ K L M) e).ι ≫ G) : F = G := by
  have hp : F ≫ rightTripleπ K L M = G ≫ rightTripleπ K L M :=
    hom_ext_joinFiber_stdSimplex (F ≫ rightTripleπ K L M) fun e ↦ by rw [reassoc_of% h e]
  -- A map `a` to `X` over a vertex of `Δ[2]` factors through the corresponding part of `X`.
  have h' {W : SSet.{u}} (a : W ⟶ X) (e : Fin 3)
      (ha : a ≫ F ≫ rightTripleπ K L M = const (stdSimplex.const 2 e _)) : a ≫ F = a ≫ G := by
    rw [← Subcomplex.lift_ι a ((range_le_joinFiber_iff _ _ _).2 ha), Category.assoc, h,
      Category.assoc]
  have hπ : F ≫ π K (join L M) = G ≫ π K (join L M) := by
    rw [← rightTripleπ_σ_one, reassoc_of% hp]
  refine hom_ext_joinFiber (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · refine h' _ 0 ((range_le_joinFiber_iff _ _ _).1 ?_)
    rw [← joinFiber_σ_one_zero, Category.assoc, rightTripleπ_σ_one]
    exact (Subfunctor.range_ι _).le
  · -- Over `1` both maps factor through `L ⋆ M`, where they are compared over `Δ[1]`.
    obtain ⟨a, ha⟩ := exists_comp_inr_eq_iff.2
      ((Category.assoc _ _ _).trans (joinFiber_ι_comp (F ≫ π K (join L M)) 1))
    obtain ⟨b, hb⟩ := (exists_comp_inr_eq_iff (F := (joinFiber (F ≫ π K (join L M)) 1).ι ≫ G)).2
      (by rw [Category.assoc, ← hπ, joinFiber_ι_comp])
    rw [← ha, ← hb]
    congr 1
    refine hom_ext_joinFiber fun e ↦ ?_
    rw [← cancel_mono (inr K (join L M)), Category.assoc, Category.assoc, ha, hb,
      ← Category.assoc, ← Category.assoc]
    refine h' _ e.succ ?_
    rw [Category.assoc, ← reassoc_of% ha, inr_rightTripleπ, ← Category.assoc a,
      joinFiber_ι_comp_assoc, const_comp]
    exact congrArg const (stdSimplex.ext _ _ fun _ ↦ by fin_cases e <;> rfl)

/-- The splitting of the part of `X` over the vertices `0` and `1` of `Δ[2]` given by triple join
data on `X`. -/
private noncomputable def leftInnerData (d : TripleJoinData X K L M) :
    JoinData (joinFiber (d.p ≫ (stdSimplex.σ 0 : Δ[2] ⟶ Δ[1])) 0) K L where
  p := (joinFiber (d.p ≫ (stdSimplex.σ 0 : Δ[2] ⟶ Δ[1])) 0).ι ≫ d.p ≫ stdSimplex.σ 1
  left := Subcomplex.lift _ (range_ι_comp_ι_le d.p (by decide) (by decide) (by decide)) ≫ d.left
  right := Subcomplex.lift _ (range_ι_comp_ι_le d.p (by decide) (by decide) (by decide)) ≫ d.middle

/-- The splitting of `X` into its part over the vertices `0` and `1` of `Δ[2]`, mapped to `K ⋆ L`,
and its part over `2`, mapped to `M`, given by triple join data on `X`. -/
private noncomputable def leftOuterData (d : TripleJoinData X K L M) : JoinData X (join K L) M where
  p := d.p ≫ stdSimplex.σ 0
  left := homEquiv.symm (leftInnerData d)
  right := (Subcomplex.eqToIso (joinFiber_σ_zero_one d.p)).hom ≫ d.right

/-- The map to `(K ⋆ L) ⋆ M` given by triple join data on `X`. -/
private noncomputable def leftTripleOfData (d : TripleJoinData X K L M) : X ⟶ join (join K L) M :=
  homEquiv.symm (leftOuterData d)

/-- The splitting of the part of `X` over the vertices `1` and `2` of `Δ[2]` given by triple join
data on `X`. -/
private noncomputable def rightInnerData (d : TripleJoinData X K L M) :
    JoinData (joinFiber (d.p ≫ (stdSimplex.σ 1 : Δ[2] ⟶ Δ[1])) 1) L M where
  p := (joinFiber (d.p ≫ (stdSimplex.σ 1 : Δ[2] ⟶ Δ[1])) 1).ι ≫ d.p ≫ stdSimplex.σ 0
  left := Subcomplex.lift _ (range_ι_comp_ι_le d.p (by decide) (by decide) (by decide)) ≫ d.middle
  right := Subcomplex.lift _ (range_ι_comp_ι_le d.p (by decide) (by decide) (by decide)) ≫ d.right

/-- The splitting of `X` into its part over the vertex `0` of `Δ[2]`, mapped to `K`, and its part
over the vertices `1` and `2`, mapped to `L ⋆ M`, given by triple join data on `X`. -/
private noncomputable def rightOuterData (d : TripleJoinData X K L M) :
    JoinData X K (join L M) where
  p := d.p ≫ stdSimplex.σ 1
  left := (Subcomplex.eqToIso (joinFiber_σ_one_zero d.p)).hom ≫ d.left
  right := homEquiv.symm (rightInnerData d)

/-- The map to `K ⋆ (L ⋆ M)` given by triple join data on `X`. -/
private noncomputable def rightTripleOfData (d : TripleJoinData X K L M) : X ⟶ join K (join L M) :=
  homEquiv.symm (rightOuterData d)

end join

/-- A statement about the three vertices of `Δ[2]` is one about each of them. -/
private lemma forall_vertex {P : Fin 3 → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (e : Fin 3) :
    P e := by
  fin_cases e
  exacts [h₀, h₁, h₂]

/-- The part of `X` over a vertex of `Δ[2]` lies in the part over its image under a degeneracy. -/
private lemma mem_joinFiber_σ {p : X ⟶ Δ[2]} {i : Fin 2} {e : Fin 3} {a : Fin 2}
    (h : i.predAbove e = a) {n : SimplexCategoryᵒᵖ} {x : X.obj n}
    (hx : x ∈ (joinFiber p e).obj n) :
    x ∈ (joinFiber (p ≫ (stdSimplex.σ i : Δ[2] ⟶ Δ[1])) a).obj n := by
  subst h
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  rw [mem_joinFiber_iff] at hx ⊢
  exact fun j ↦ (σ_app_apply i _ j).trans (congrArg i.predAbove (hx j))

/-- Two sets of triple join data on `X` with the same map to `Δ[2]` are equal when, for some
monomorphisms `i`, `j` and `k` from the factors to a common target, the components of both are the
restrictions of one map `F` out of `X`. -/
private lemma TripleJoinData.eq_of_comp_eq {T : SSet.{u}} (F : X ⟶ T) (i : K ⟶ T) (j : L ⟶ T)
    (k : M ⟶ T) [Mono i] [Mono j] [Mono k] {d d' : TripleJoinData X K L M} (hp : d.p = d'.p)
    (hl : d.left ≫ i = (joinFiber d.p 0).ι ≫ F) (hl' : d'.left ≫ i = (joinFiber d'.p 0).ι ≫ F)
    (hm : d.middle ≫ j = (joinFiber d.p 1).ι ≫ F) (hm' : d'.middle ≫ j = (joinFiber d'.p 1).ι ≫ F)
    (hr : d.right ≫ k = (joinFiber d.p 2).ι ≫ F) (hr' : d'.right ≫ k = (joinFiber d'.p 2).ι ≫ F) :
    d = d' := by
  obtain ⟨p, l, m, r⟩ := d
  obtain ⟨p', l', m', r'⟩ := d'
  obtain rfl : p = p' := hp
  obtain rfl : l = l' := (cancel_mono i).1 (hl.trans hl'.symm)
  obtain rfl : m = m' := (cancel_mono j).1 (hm.trans hm'.symm)
  obtain rfl : r = r' := (cancel_mono k).1 (hr.trans hr'.symm)
  rfl

namespace join

variable (K L M) in
/-- The projection of `(K ⋆ L) ⋆ M` to `Δ[2]` sends `K` to the vertex `0`. -/
@[reassoc (attr := simp)]
lemma inl_inl_leftTripleπ :
    inl K L ≫ inl (join K L) M ≫ leftTripleπ K L M = const (stdSimplex.const 2 0 _) := by
  rw [inl_leftTripleπ, inl_π_assoc, const_comp]
  exact congrArg const (stdSimplex.ext _ _ fun _ ↦ rfl)

variable (K L M) in
/-- The projection of `(K ⋆ L) ⋆ M` to `Δ[2]` sends `L` to the vertex `1`. -/
@[reassoc (attr := simp)]
lemma inr_inl_leftTripleπ :
    inr K L ≫ inl (join K L) M ≫ leftTripleπ K L M = const (stdSimplex.const 2 1 _) := by
  rw [inl_leftTripleπ, inr_π_assoc, const_comp]
  exact congrArg const (stdSimplex.ext _ _ fun _ ↦ rfl)

private lemma ι_comp_leftTripleOfData_left (d : TripleJoinData X K L M) :
    (joinFiber d.p 0).ι ≫ leftTripleOfData d = d.left ≫ inl K L ≫ inl (join K L) M := by
  ext n ⟨x, hx⟩
  have hA : x ∈ (joinFiber (leftOuterData d).p 0).obj n :=
    mem_joinFiber_σ (by decide) hx
  have hB : ⟨x, hA⟩ ∈ (joinFiber (leftInnerData d).p 0).obj n :=
    mem_joinFiber_σ (p := (joinFiber (leftOuterData d).p 0).ι ≫ d.p) (by decide) hx
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (joinFiber_zero_ι_comp_homEquiv_symm (leftOuterData d)) n) ⟨x, hA⟩).trans
      (congrArg ((inl (join K L) M).app n)
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (joinFiber_zero_ι_comp_homEquiv_symm (leftInnerData d)) n) ⟨⟨x, hA⟩, hB⟩))

private lemma ι_comp_leftTripleOfData_middle (d : TripleJoinData X K L M) :
    (joinFiber d.p 1).ι ≫ leftTripleOfData d = d.middle ≫ inr K L ≫ inl (join K L) M := by
  ext n ⟨x, hx⟩
  have hA : x ∈ (joinFiber (leftOuterData d).p 0).obj n :=
    mem_joinFiber_σ (by decide) hx
  have hB : ⟨x, hA⟩ ∈ (joinFiber (leftInnerData d).p 1).obj n :=
    mem_joinFiber_σ (p := (joinFiber (leftOuterData d).p 0).ι ≫ d.p) (by decide) hx
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (joinFiber_zero_ι_comp_homEquiv_symm (leftOuterData d)) n) ⟨x, hA⟩).trans
      (congrArg ((inl (join K L) M).app n)
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (joinFiber_one_ι_comp_homEquiv_symm (leftInnerData d)) n) ⟨⟨x, hA⟩, hB⟩))

private lemma ι_comp_leftTripleOfData_right (d : TripleJoinData X K L M) :
    (joinFiber d.p 2).ι ≫ leftTripleOfData d = d.right ≫ inr (join K L) M := by
  ext n ⟨x, hx⟩
  have hA : x ∈ (joinFiber (leftOuterData d).p 1).obj n :=
    mem_joinFiber_σ (by decide) hx
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (joinFiber_one_ι_comp_homEquiv_symm (leftOuterData d)) n) ⟨x, hA⟩

private lemma leftTripleOfData_comp_leftTripleπ (d : TripleJoinData X K L M) :
    leftTripleOfData d ≫ leftTripleπ K L M = d.p := by
  refine hom_ext_joinFiber_stdSimplex d.p (forall_vertex ?_ ?_ ?_)
  · rw [joinFiber_ι_comp, reassoc_of% ι_comp_leftTripleOfData_left d,
      inl_inl_leftTripleπ, comp_const]
  · rw [joinFiber_ι_comp, reassoc_of% ι_comp_leftTripleOfData_middle d,
      inr_inl_leftTripleπ, comp_const]
  · rw [joinFiber_ι_comp, reassoc_of% ι_comp_leftTripleOfData_right d,
      inr_leftTripleπ, comp_const]

/-- A map to `(K ⋆ L) ⋆ M` over a vertex of `Δ[2]` other than `2` factors through `K ⋆ L`, over the
corresponding vertex of `Δ[1]`. -/
private lemma exists_comp_inl_eq_of_leftTripleπ (F : X ⟶ join (join K L) M) {e : Fin 3} (he : e ≠ 2)
    (h : F ≫ leftTripleπ K L M = const (stdSimplex.const 2 e _)) :
    ∃ a : X ⟶ join K L, a ≫ inl (join K L) M = F ∧
      a ≫ π K L = const (stdSimplex.const 1 ((1 : Fin 2).predAbove e) _) := by
  have key : ∀ e : Fin 3, e ≠ 2 → (0 : Fin 2).predAbove e = 0 := by decide
  obtain ⟨a, ha⟩ := exists_comp_inl_eq_iff.2
    (by rw [← leftTripleπ_σ_zero, reassoc_of% h, const_comp_σ, key e he] :
      F ≫ π (join K L) M = const (stdSimplex.const 1 0 _))
  refine ⟨a, ha, ?_⟩
  rw [← inl_leftTripleπ_σ_one K L M, reassoc_of% ha, reassoc_of% h, const_comp_σ]

variable (K L M) in
private lemma exists_leftTriple_left : ∃ a : (joinFiber (leftTripleπ K L M) 0 : SSet) ⟶ K,
    a ≫ inl K L ≫ inl (join K L) M = (joinFiber (leftTripleπ K L M) 0).ι := by
  obtain ⟨a, ha, ha'⟩ := exists_comp_inl_eq_of_leftTripleπ _ (by decide)
    (joinFiber_ι_comp (leftTripleπ K L M) 0)
  obtain ⟨b, rfl⟩ := exists_comp_inl_eq_iff.2 ha'
  exact ⟨b, (Category.assoc _ _ _).symm.trans ha⟩

variable (K L M) in
private lemma exists_leftTriple_middle : ∃ a : (joinFiber (leftTripleπ K L M) 1 : SSet) ⟶ L,
    a ≫ inr K L ≫ inl (join K L) M = (joinFiber (leftTripleπ K L M) 1).ι := by
  obtain ⟨a, ha, ha'⟩ := exists_comp_inl_eq_of_leftTripleπ _ (by decide)
    (joinFiber_ι_comp (leftTripleπ K L M) 1)
  obtain ⟨b, rfl⟩ := exists_comp_inr_eq_iff.2 ha'
  exact ⟨b, (Category.assoc _ _ _).symm.trans ha⟩

variable (K L M) in
private lemma exists_leftTriple_right : ∃ a : (joinFiber (leftTripleπ K L M) 2 : SSet) ⟶ M,
    a ≫ inr (join K L) M = (joinFiber (leftTripleπ K L M) 2).ι := by
  refine exists_comp_inr_eq_iff.2 ?_
  rw [← leftTripleπ_σ_zero, joinFiber_ι_comp_assoc, const_comp_σ]
  rfl

variable (K L M) in
/-- The tautological triple join data on `(K ⋆ L) ⋆ M`: its projection to `Δ[2]` and the inverses of
the inclusions of `K`, `L` and `M` on the parts over the three vertices. -/
private noncomputable def leftTripleUniv : TripleJoinData (join (join K L) M) K L M where
  p := leftTripleπ K L M
  left := (exists_leftTriple_left K L M).choose
  middle := (exists_leftTriple_middle K L M).choose
  right := (exists_leftTriple_right K L M).choose

private lemma precomp_leftTripleUniv_left (F : X ⟶ join (join K L) M) :
    ((leftTripleUniv K L M).precomp F).left ≫ inl K L ≫ inl (join K L) M =
      (joinFiber ((leftTripleUniv K L M).precomp F).p 0).ι ≫ F :=
  (Category.assoc _ _ _).trans
    (congrArg ((joinFiber (leftTripleπ K L M) 0).fromPreimage F ≫ ·)
      (exists_leftTriple_left K L M).choose_spec)

private lemma precomp_leftTripleUniv_middle (F : X ⟶ join (join K L) M) :
    ((leftTripleUniv K L M).precomp F).middle ≫ inr K L ≫ inl (join K L) M =
      (joinFiber ((leftTripleUniv K L M).precomp F).p 1).ι ≫ F :=
  (Category.assoc _ _ _).trans
    (congrArg ((joinFiber (leftTripleπ K L M) 1).fromPreimage F ≫ ·)
      (exists_leftTriple_middle K L M).choose_spec)

private lemma precomp_leftTripleUniv_right (F : X ⟶ join (join K L) M) :
    ((leftTripleUniv K L M).precomp F).right ≫ inr (join K L) M =
      (joinFiber ((leftTripleUniv K L M).precomp F).p 2).ι ≫ F :=
  (Category.assoc _ _ _).trans
    (congrArg ((joinFiber (leftTripleπ K L M) 2).fromPreimage F ≫ ·)
      (exists_leftTriple_right K L M).choose_spec)

/-- **Maps to `(K ⋆ L) ⋆ M`** correspond to triple join data: a map to `Δ[2]` and maps to `K`,
`L` and `M` from the parts over its three vertices. The triple join data of a map are its projection
to `Δ[2]` (`leftTripleHomEquiv_p`) and its restrictions to these parts. -/
noncomputable def leftTripleHomEquiv : (X ⟶ join (join K L) M) ≃ TripleJoinData X K L M where
  toFun F := (leftTripleUniv K L M).precomp F
  invFun d := leftTripleOfData d
  left_inv F := by
    refine left_triple_hom_ext ?_
    rw [leftTripleOfData_comp_leftTripleπ]
    exact forall_vertex
      ((ι_comp_leftTripleOfData_left _).trans (precomp_leftTripleUniv_left F))
      ((ι_comp_leftTripleOfData_middle _).trans (precomp_leftTripleUniv_middle F))
      ((ι_comp_leftTripleOfData_right _).trans (precomp_leftTripleUniv_right F))
  right_inv d := TripleJoinData.eq_of_comp_eq (leftTripleOfData d) (inl K L ≫ inl (join K L) M)
    (inr K L ≫ inl (join K L) M) (inr (join K L) M)
    (leftTripleOfData_comp_leftTripleπ d)
    (precomp_leftTripleUniv_left _) (ι_comp_leftTripleOfData_left d).symm
    (precomp_leftTripleUniv_middle _) (ι_comp_leftTripleOfData_middle d).symm
    (precomp_leftTripleUniv_right _) (ι_comp_leftTripleOfData_right d).symm

/-- The map to `Δ[2]` of the triple join data of `F` is the projection of `F`. -/
@[simp]
lemma leftTripleHomEquiv_p (F : X ⟶ join (join K L) M) :
    (leftTripleHomEquiv F).p = F ≫ leftTripleπ K L M :=
  (rfl)

/-- The component over the vertex `0` of the triple join data of `F` is the restriction of `F`. -/
@[reassoc]
lemma leftTripleHomEquiv_left_comp (F : X ⟶ join (join K L) M) :
    (leftTripleHomEquiv F).left ≫ inl K L ≫ inl (join K L) M =
      (joinFiber (leftTripleHomEquiv F).p 0).ι ≫ F :=
  precomp_leftTripleUniv_left F

/-- The component over the vertex `1` of the triple join data of `F` is the restriction of `F`. -/
@[reassoc]
lemma leftTripleHomEquiv_middle_comp (F : X ⟶ join (join K L) M) :
    (leftTripleHomEquiv F).middle ≫ inr K L ≫ inl (join K L) M =
      (joinFiber (leftTripleHomEquiv F).p 1).ι ≫ F :=
  precomp_leftTripleUniv_middle F

/-- The component over the vertex `2` of the triple join data of `F` is the restriction of `F`. -/
@[reassoc]
lemma leftTripleHomEquiv_right_comp (F : X ⟶ join (join K L) M) :
    (leftTripleHomEquiv F).right ≫ inr (join K L) M =
      (joinFiber (leftTripleHomEquiv F).p 2).ι ≫ F :=
  precomp_leftTripleUniv_right F

/-- The map to `(K ⋆ L) ⋆ M` given by triple join data lies over their map to `Δ[2]`. -/
@[reassoc (attr := simp)]
lemma leftTripleHomEquiv_symm_comp_leftTripleπ (d : TripleJoinData X K L M) :
    leftTripleHomEquiv.symm d ≫ leftTripleπ K L M = d.p :=
  leftTripleOfData_comp_leftTripleπ d

/-- Over the vertex `0`, the map to `(K ⋆ L) ⋆ M` given by triple join data is their map to `K`. -/
@[reassoc (attr := simp)]
lemma ι_comp_leftTripleHomEquiv_symm_left (d : TripleJoinData X K L M) :
    (joinFiber d.p 0).ι ≫ leftTripleHomEquiv.symm d = d.left ≫ inl K L ≫ inl (join K L) M :=
  ι_comp_leftTripleOfData_left d

/-- Over the vertex `1`, the map to `(K ⋆ L) ⋆ M` given by triple join data is their map to `L`. -/
@[reassoc (attr := simp)]
lemma ι_comp_leftTripleHomEquiv_symm_middle (d : TripleJoinData X K L M) :
    (joinFiber d.p 1).ι ≫ leftTripleHomEquiv.symm d = d.middle ≫ inr K L ≫ inl (join K L) M :=
  ι_comp_leftTripleOfData_middle d

/-- Over the vertex `2`, the map to `(K ⋆ L) ⋆ M` given by triple join data is their map to `M`. -/
@[reassoc (attr := simp)]
lemma ι_comp_leftTripleHomEquiv_symm_right (d : TripleJoinData X K L M) :
    (joinFiber d.p 2).ι ≫ leftTripleHomEquiv.symm d = d.right ≫ inr (join K L) M :=
  ι_comp_leftTripleOfData_right d

/-- The correspondence for `(K ⋆ L) ⋆ M` is natural in `X`. -/
@[simp]
lemma leftTripleHomEquiv_comp (a : Y ⟶ X) (F : X ⟶ join (join K L) M) :
    leftTripleHomEquiv (a ≫ F) = (leftTripleHomEquiv F).precomp a :=
  ((leftTripleUniv K L M).precomp_precomp F a).symm

/-- The correspondence for `(K ⋆ L) ⋆ M` is natural in `K`, `L` and `M`. -/
@[simp high]
lemma leftTripleHomEquiv_comp_map (F : X ⟶ join (join K L) M) (f : K ⟶ K') (g : L ⟶ L')
    (h : M ⟶ M') :
    leftTripleHomEquiv (F ≫ map (map f g) h) = (leftTripleHomEquiv F).postcomp f g h := by
  obtain ⟨d, rfl⟩ := leftTripleHomEquiv.symm.surjective F
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  refine left_triple_hom_ext ?_
  rw [Category.assoc, map_leftTripleπ, leftTripleHomEquiv_symm_comp_leftTripleπ]
  refine forall_vertex ?_ ?_ ?_
  · rw [ι_comp_leftTripleHomEquiv_symm_left_assoc]
    have hd : d.left ≫ (inl K L ≫ inl (join K L) M) ≫ map (map f g) h =
        (d.left ≫ f) ≫ inl K' L' ≫ inl (join K' L') M' := by simp
    exact hd.trans (ι_comp_leftTripleHomEquiv_symm_left (d.postcomp f g h)).symm
  · rw [ι_comp_leftTripleHomEquiv_symm_middle_assoc]
    have hd : d.middle ≫ (inr K L ≫ inl (join K L) M) ≫ map (map f g) h =
        (d.middle ≫ g) ≫ inr K' L' ≫ inl (join K' L') M' := by simp
    exact hd.trans (ι_comp_leftTripleHomEquiv_symm_middle (d.postcomp f g h)).symm
  · rw [ι_comp_leftTripleHomEquiv_symm_right_assoc]
    have hd : d.right ≫ (inr (join K L) M) ≫ map (map f g) h =
        (d.right ≫ h) ≫ inr (join K' L') M' := by simp
    exact hd.trans (ι_comp_leftTripleHomEquiv_symm_right (d.postcomp f g h)).symm

variable (K L M) in
/-- The projection of `K ⋆ (L ⋆ M)` to `Δ[2]` sends `L` to the vertex `1`. -/
@[reassoc (attr := simp)]
lemma inl_inr_rightTripleπ :
    inl L M ≫ inr K (join L M) ≫ rightTripleπ K L M = const (stdSimplex.const 2 1 _) := by
  rw [inr_rightTripleπ, inl_π_assoc, const_comp]
  exact congrArg const (stdSimplex.ext _ _ fun _ ↦ rfl)

variable (K L M) in
/-- The projection of `K ⋆ (L ⋆ M)` to `Δ[2]` sends `M` to the vertex `2`. -/
@[reassoc (attr := simp)]
lemma inr_inr_rightTripleπ :
    inr L M ≫ inr K (join L M) ≫ rightTripleπ K L M = const (stdSimplex.const 2 2 _) := by
  rw [inr_rightTripleπ, inr_π_assoc, const_comp]
  exact congrArg const (stdSimplex.ext _ _ fun _ ↦ rfl)

private lemma ι_comp_rightTripleOfData_left (d : TripleJoinData X K L M) :
    (joinFiber d.p 0).ι ≫ rightTripleOfData d = d.left ≫ inl K (join L M) := by
  ext n ⟨x, hx⟩
  have hA : x ∈ (joinFiber (rightOuterData d).p 0).obj n :=
    mem_joinFiber_σ (by decide) hx
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (joinFiber_zero_ι_comp_homEquiv_symm (rightOuterData d)) n) ⟨x, hA⟩

private lemma ι_comp_rightTripleOfData_middle (d : TripleJoinData X K L M) :
    (joinFiber d.p 1).ι ≫ rightTripleOfData d = d.middle ≫ inl L M ≫ inr K (join L M) := by
  ext n ⟨x, hx⟩
  have hA : x ∈ (joinFiber (rightOuterData d).p 1).obj n :=
    mem_joinFiber_σ (by decide) hx
  have hB : ⟨x, hA⟩ ∈ (joinFiber (rightInnerData d).p 0).obj n :=
    mem_joinFiber_σ (p := (joinFiber (rightOuterData d).p 1).ι ≫ d.p) (by decide) hx
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (joinFiber_one_ι_comp_homEquiv_symm (rightOuterData d)) n) ⟨x, hA⟩).trans
      (congrArg ((inr K (join L M)).app n)
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (joinFiber_zero_ι_comp_homEquiv_symm (rightInnerData d)) n) ⟨⟨x, hA⟩, hB⟩))

private lemma ι_comp_rightTripleOfData_right (d : TripleJoinData X K L M) :
    (joinFiber d.p 2).ι ≫ rightTripleOfData d = d.right ≫ inr L M ≫ inr K (join L M) := by
  ext n ⟨x, hx⟩
  have hA : x ∈ (joinFiber (rightOuterData d).p 1).obj n :=
    mem_joinFiber_σ (by decide) hx
  have hB : ⟨x, hA⟩ ∈ (joinFiber (rightInnerData d).p 1).obj n :=
    mem_joinFiber_σ (p := (joinFiber (rightOuterData d).p 1).ι ≫ d.p) (by decide) hx
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (joinFiber_one_ι_comp_homEquiv_symm (rightOuterData d)) n) ⟨x, hA⟩).trans
      (congrArg ((inr K (join L M)).app n)
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (joinFiber_one_ι_comp_homEquiv_symm (rightInnerData d)) n) ⟨⟨x, hA⟩, hB⟩))

private lemma rightTripleOfData_comp_rightTripleπ (d : TripleJoinData X K L M) :
    rightTripleOfData d ≫ rightTripleπ K L M = d.p := by
  refine hom_ext_joinFiber_stdSimplex d.p (forall_vertex ?_ ?_ ?_)
  · rw [joinFiber_ι_comp, reassoc_of% ι_comp_rightTripleOfData_left d,
      inl_rightTripleπ, comp_const]
  · rw [joinFiber_ι_comp, reassoc_of% ι_comp_rightTripleOfData_middle d,
      inl_inr_rightTripleπ, comp_const]
  · rw [joinFiber_ι_comp, reassoc_of% ι_comp_rightTripleOfData_right d,
      inr_inr_rightTripleπ, comp_const]

/-- A map to `K ⋆ (L ⋆ M)` over a vertex of `Δ[2]` other than `0` factors through `L ⋆ M`, over the
corresponding vertex of `Δ[1]`. -/
private lemma exists_comp_inr_eq_of_rightTripleπ (F : X ⟶ join K (join L M)) {e : Fin 3}
    (he : e ≠ 0)
    (h : F ≫ rightTripleπ K L M = const (stdSimplex.const 2 e _)) :
    ∃ a : X ⟶ join L M, a ≫ inr K (join L M) = F ∧
      a ≫ π L M = const (stdSimplex.const 1 ((0 : Fin 2).predAbove e) _) := by
  have key : ∀ e : Fin 3, e ≠ 0 → (1 : Fin 2).predAbove e = 1 := by decide
  obtain ⟨a, ha⟩ := exists_comp_inr_eq_iff.2
    (by rw [← rightTripleπ_σ_one, reassoc_of% h, const_comp_σ, key e he] :
      F ≫ π K (join L M) = const (stdSimplex.const 1 1 _))
  refine ⟨a, ha, ?_⟩
  rw [← inr_rightTripleπ_σ_zero K L M, reassoc_of% ha, reassoc_of% h, const_comp_σ]

variable (K L M) in
private lemma exists_rightTriple_left : ∃ a : (joinFiber (rightTripleπ K L M) 0 : SSet) ⟶ K,
    a ≫ inl K (join L M) = (joinFiber (rightTripleπ K L M) 0).ι := by
  refine exists_comp_inl_eq_iff.2 ?_
  rw [← rightTripleπ_σ_one, joinFiber_ι_comp_assoc, const_comp_σ]
  rfl

variable (K L M) in
private lemma exists_rightTriple_middle : ∃ a : (joinFiber (rightTripleπ K L M) 1 : SSet) ⟶ L,
    a ≫ inl L M ≫ inr K (join L M) = (joinFiber (rightTripleπ K L M) 1).ι := by
  obtain ⟨a, ha, ha'⟩ := exists_comp_inr_eq_of_rightTripleπ _ (by decide)
    (joinFiber_ι_comp (rightTripleπ K L M) 1)
  obtain ⟨b, rfl⟩ := exists_comp_inl_eq_iff.2 ha'
  exact ⟨b, (Category.assoc _ _ _).symm.trans ha⟩

variable (K L M) in
private lemma exists_rightTriple_right : ∃ a : (joinFiber (rightTripleπ K L M) 2 : SSet) ⟶ M,
    a ≫ inr L M ≫ inr K (join L M) = (joinFiber (rightTripleπ K L M) 2).ι := by
  obtain ⟨a, ha, ha'⟩ := exists_comp_inr_eq_of_rightTripleπ _ (by decide)
    (joinFiber_ι_comp (rightTripleπ K L M) 2)
  obtain ⟨b, rfl⟩ := exists_comp_inr_eq_iff.2 ha'
  exact ⟨b, (Category.assoc _ _ _).symm.trans ha⟩

variable (K L M) in
/-- The tautological triple join data on `K ⋆ (L ⋆ M)`: its projection to `Δ[2]` and the inverses of
the inclusions of `K`, `L` and `M` on the parts over the three vertices. -/
private noncomputable def rightTripleUniv : TripleJoinData (join K (join L M)) K L M where
  p := rightTripleπ K L M
  left := (exists_rightTriple_left K L M).choose
  middle := (exists_rightTriple_middle K L M).choose
  right := (exists_rightTriple_right K L M).choose

private lemma precomp_rightTripleUniv_left (F : X ⟶ join K (join L M)) :
    ((rightTripleUniv K L M).precomp F).left ≫ inl K (join L M) =
      (joinFiber ((rightTripleUniv K L M).precomp F).p 0).ι ≫ F :=
  (Category.assoc _ _ _).trans
    (congrArg ((joinFiber (rightTripleπ K L M) 0).fromPreimage F ≫ ·)
      (exists_rightTriple_left K L M).choose_spec)

private lemma precomp_rightTripleUniv_middle (F : X ⟶ join K (join L M)) :
    ((rightTripleUniv K L M).precomp F).middle ≫ inl L M ≫ inr K (join L M) =
      (joinFiber ((rightTripleUniv K L M).precomp F).p 1).ι ≫ F :=
  (Category.assoc _ _ _).trans
    (congrArg ((joinFiber (rightTripleπ K L M) 1).fromPreimage F ≫ ·)
      (exists_rightTriple_middle K L M).choose_spec)

private lemma precomp_rightTripleUniv_right (F : X ⟶ join K (join L M)) :
    ((rightTripleUniv K L M).precomp F).right ≫ inr L M ≫ inr K (join L M) =
      (joinFiber ((rightTripleUniv K L M).precomp F).p 2).ι ≫ F :=
  (Category.assoc _ _ _).trans
    (congrArg ((joinFiber (rightTripleπ K L M) 2).fromPreimage F ≫ ·)
      (exists_rightTriple_right K L M).choose_spec)

/-- **Maps to `K ⋆ (L ⋆ M)`** correspond to triple join data: a map to `Δ[2]` and maps to `K`,
`L` and `M` from the parts over its three vertices. The triple join data of a map are its projection
to `Δ[2]` (`rightTripleHomEquiv_p`) and its restrictions to these parts. -/
noncomputable def rightTripleHomEquiv : (X ⟶ join K (join L M)) ≃ TripleJoinData X K L M where
  toFun F := (rightTripleUniv K L M).precomp F
  invFun d := rightTripleOfData d
  left_inv F := by
    refine right_triple_hom_ext ?_
    rw [rightTripleOfData_comp_rightTripleπ]
    exact forall_vertex
      ((ι_comp_rightTripleOfData_left _).trans (precomp_rightTripleUniv_left F))
      ((ι_comp_rightTripleOfData_middle _).trans (precomp_rightTripleUniv_middle F))
      ((ι_comp_rightTripleOfData_right _).trans (precomp_rightTripleUniv_right F))
  right_inv d := TripleJoinData.eq_of_comp_eq (rightTripleOfData d) (inl K (join L M))
    (inl L M ≫ inr K (join L M)) (inr L M ≫ inr K (join L M))
    (rightTripleOfData_comp_rightTripleπ d)
    (precomp_rightTripleUniv_left _) (ι_comp_rightTripleOfData_left d).symm
    (precomp_rightTripleUniv_middle _) (ι_comp_rightTripleOfData_middle d).symm
    (precomp_rightTripleUniv_right _) (ι_comp_rightTripleOfData_right d).symm

/-- The map to `Δ[2]` of the triple join data of `F` is the projection of `F`. -/
@[simp]
lemma rightTripleHomEquiv_p (F : X ⟶ join K (join L M)) :
    (rightTripleHomEquiv F).p = F ≫ rightTripleπ K L M :=
  (rfl)

/-- The component over the vertex `0` of the triple join data of `F` is the restriction of `F`. -/
@[reassoc]
lemma rightTripleHomEquiv_left_comp (F : X ⟶ join K (join L M)) :
    (rightTripleHomEquiv F).left ≫ inl K (join L M) =
      (joinFiber (rightTripleHomEquiv F).p 0).ι ≫ F :=
  precomp_rightTripleUniv_left F

/-- The component over the vertex `1` of the triple join data of `F` is the restriction of `F`. -/
@[reassoc]
lemma rightTripleHomEquiv_middle_comp (F : X ⟶ join K (join L M)) :
    (rightTripleHomEquiv F).middle ≫ inl L M ≫ inr K (join L M) =
      (joinFiber (rightTripleHomEquiv F).p 1).ι ≫ F :=
  precomp_rightTripleUniv_middle F

/-- The component over the vertex `2` of the triple join data of `F` is the restriction of `F`. -/
@[reassoc]
lemma rightTripleHomEquiv_right_comp (F : X ⟶ join K (join L M)) :
    (rightTripleHomEquiv F).right ≫ inr L M ≫ inr K (join L M) =
      (joinFiber (rightTripleHomEquiv F).p 2).ι ≫ F :=
  precomp_rightTripleUniv_right F

/-- The map to `K ⋆ (L ⋆ M)` given by triple join data lies over their map to `Δ[2]`. -/
@[reassoc (attr := simp)]
lemma rightTripleHomEquiv_symm_comp_rightTripleπ (d : TripleJoinData X K L M) :
    rightTripleHomEquiv.symm d ≫ rightTripleπ K L M = d.p :=
  rightTripleOfData_comp_rightTripleπ d

/-- Over the vertex `0`, the map to `K ⋆ (L ⋆ M)` given by triple join data is their map to `K`. -/
@[reassoc (attr := simp)]
lemma ι_comp_rightTripleHomEquiv_symm_left (d : TripleJoinData X K L M) :
    (joinFiber d.p 0).ι ≫ rightTripleHomEquiv.symm d = d.left ≫ inl K (join L M) :=
  ι_comp_rightTripleOfData_left d

/-- Over the vertex `1`, the map to `K ⋆ (L ⋆ M)` given by triple join data is their map to `L`. -/
@[reassoc (attr := simp)]
lemma ι_comp_rightTripleHomEquiv_symm_middle (d : TripleJoinData X K L M) :
    (joinFiber d.p 1).ι ≫ rightTripleHomEquiv.symm d = d.middle ≫ inl L M ≫ inr K (join L M) :=
  ι_comp_rightTripleOfData_middle d

/-- Over the vertex `2`, the map to `K ⋆ (L ⋆ M)` given by triple join data is their map to `M`. -/
@[reassoc (attr := simp)]
lemma ι_comp_rightTripleHomEquiv_symm_right (d : TripleJoinData X K L M) :
    (joinFiber d.p 2).ι ≫ rightTripleHomEquiv.symm d = d.right ≫ inr L M ≫ inr K (join L M) :=
  ι_comp_rightTripleOfData_right d

/-- The correspondence for `K ⋆ (L ⋆ M)` is natural in `X`. -/
@[simp]
lemma rightTripleHomEquiv_comp (a : Y ⟶ X) (F : X ⟶ join K (join L M)) :
    rightTripleHomEquiv (a ≫ F) = (rightTripleHomEquiv F).precomp a :=
  ((rightTripleUniv K L M).precomp_precomp F a).symm

/-- The correspondence for `K ⋆ (L ⋆ M)` is natural in `K`, `L` and `M`. -/
@[simp high]
lemma rightTripleHomEquiv_comp_map (F : X ⟶ join K (join L M)) (f : K ⟶ K') (g : L ⟶ L')
    (h : M ⟶ M') :
    rightTripleHomEquiv (F ≫ map f (map g h)) = (rightTripleHomEquiv F).postcomp f g h := by
  obtain ⟨d, rfl⟩ := rightTripleHomEquiv.symm.surjective F
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  refine right_triple_hom_ext ?_
  rw [Category.assoc, map_rightTripleπ, rightTripleHomEquiv_symm_comp_rightTripleπ]
  refine forall_vertex ?_ ?_ ?_
  · rw [ι_comp_rightTripleHomEquiv_symm_left_assoc]
    have hd : d.left ≫ (inl K (join L M)) ≫ map f (map g h) =
        (d.left ≫ f) ≫ inl K' (join L' M') := by simp
    exact hd.trans (ι_comp_rightTripleHomEquiv_symm_left (d.postcomp f g h)).symm
  · rw [ι_comp_rightTripleHomEquiv_symm_middle_assoc]
    have hd : d.middle ≫ (inl L M ≫ inr K (join L M)) ≫ map f (map g h) =
        (d.middle ≫ g) ≫ inl L' M' ≫ inr K' (join L' M') := by simp
    exact hd.trans (ι_comp_rightTripleHomEquiv_symm_middle (d.postcomp f g h)).symm
  · rw [ι_comp_rightTripleHomEquiv_symm_right_assoc]
    have hd : d.right ≫ (inr L M ≫ inr K (join L M)) ≫ map f (map g h) =
        (d.right ≫ h) ≫ inr L' M' ≫ inr K' (join L' M') := by simp
    exact hd.trans (ι_comp_rightTripleHomEquiv_symm_right (d.postcomp f g h)).symm

end join

end SSet
