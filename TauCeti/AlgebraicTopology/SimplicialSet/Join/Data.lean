/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Data for maps into a simplicial join

Maps into the join of `K` and `L` are described by maps to the standard 1-simplex together with
maps from its two vertex fibres to the respective factors.

## Main definitions

* `SSet.joinFiber p e` is the subcomplex over the vertex `e` of any standard simplex `Δ[n]`.
  `SSet.mem_joinFiber_iff` tests membership on vertices, and `SSet.hom_ext_joinFiber_stdSimplex`
  tests equality of maps to a standard simplex by restricting to the fibres.
* `SSet.joinFiberZeroRetraction` retracts `Δ[m]` onto its fibre over zero along a map
  `q : Δ[m] ⟶ Δ[r]` sending vertex zero to zero.
* `SSet.JoinData X K L` bundles the map to `Δ[1]` and the two maps from its fibres.
  `SSet.JoinData.precomp` restricts along a map into `X`, and `SSet.JoinData.postcomp` acts on
  the two factors. The presheaf `SSet.JoinData.functor` restricts to the simplicial join on
  standard simplices.

## Main results

* `SSet.JoinData.exists_precomp_horn_ι_eq` extends join data on an inner horn to the simplex
  when both factors are quasicategories. If all vertices lie over one endpoint, the extension
  uses horn filling in that factor. Otherwise each vertex fibre is already contained in the horn.

## References

* J. Lurie, *Higher Topos Theory*, Definition 1.2.8.1 and Proposition 1.2.8.3.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

variable {X Y Z K L K' L' K'' L'' : SSet.{u}}

/-- The part of a simplicial set `X` lying over the vertex `e` of `Δ[n]` along `p : X ⟶ Δ[n]`:
the subcomplex of the simplices all of whose vertices are sent to `e`. -/
@[expose]
def joinFiber {n : ℕ} (p : X ⟶ Δ[n]) (e : Fin (n + 1)) : X.Subcomplex :=
  (stdSimplex.face {e}).preimage p

@[simp]
lemma mem_joinFiber_iff {n : ℕ} (p : X ⟶ Δ[n]) (e : Fin (n + 1)) {d : ℕ} (x : X _⦋d⦌) :
    x ∈ (joinFiber p e).obj _ ↔ ∀ j, p.app _ x j = e := by
  simp [joinFiber]

/-- If `p` sends the vertex `j` of a simplex `x` to `e`, then the vertex `j` of `x` lies in the
part of `X` over `e`. -/
lemma vertex_mem_joinFiber {n d : ℕ} (p : X ⟶ Δ[n]) (e : Fin (n + 1)) (x : X _⦋d⦌)
    (j : Fin (d + 1)) (h : p.app _ x j = e) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op x ∈ (joinFiber p e).obj _ := by
  rw [mem_joinFiber_iff, NatTrans.naturality_apply]
  exact fun _ ↦ h

/-- The whole of `X` lies over the vertex `e` along the constant map at `e`. -/
@[simp]
lemma joinFiber_const_self {m : ℕ} (e : Fin (m + 1)) :
    joinFiber (const (stdSimplex.const m e _) : X ⟶ Δ[m]) e = ⊤ := by
  ext n x
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  simp only [mem_joinFiber_iff, stdSimplex.const_app_apply, implies_true, Subfunctor.top_obj,
    Set.mem_univ]

/-- Nothing lies over the vertex `e'` along the constant map at a different vertex `e`. -/
@[simp]
lemma joinFiber_const_of_ne {m : ℕ} {e e' : Fin (m + 1)} (h : e ≠ e') :
    joinFiber (const (stdSimplex.const m e _) : X ⟶ Δ[m]) e' = ⊥ := by
  ext n x
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  simp only [mem_joinFiber_iff, stdSimplex.const_app_apply, Subfunctor.bot_obj,
    Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨0, h⟩

/-- The part of `X` over the vertex `e` lies over `e`. -/
@[reassoc (attr := simp)]
lemma joinFiber_ι_comp {m : ℕ} (p : X ⟶ Δ[m]) (e : Fin (m + 1)) :
    (joinFiber p e).ι ≫ p = const (stdSimplex.const m e _) := by
  ext n ⟨x, hx⟩
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  exact stdSimplex.ext _ _ ((mem_joinFiber_iff p e x).1 hx)

/-- A map `a : Y ⟶ X` lands in the part of `X` over the vertex `e` exactly when it lies over `e`. -/
lemma range_le_joinFiber_iff {m : ℕ} (a : Y ⟶ X) (p : X ⟶ Δ[m]) (e : Fin (m + 1)) :
    Subcomplex.range a ≤ joinFiber p e ↔ a ≫ p = const (stdSimplex.const m e _) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Subcomplex.lift_ι a h, Category.assoc, joinFiber_ι_comp, comp_const]
  · rw [← Subcomplex.preimage_eq_top_iff, joinFiber, ← Subcomplex.preimage_comp, h,
      ← joinFiber, joinFiber_const_self]

/-- Maps out of `X` that agree on the part over the vertex `e` agree after composition with any map
to `X` lying over `e`. -/
lemma comp_eq_comp_of_joinFiber {m : ℕ} {p : X ⟶ Δ[m]} {e : Fin (m + 1)} {f g : X ⟶ Z}
    (h : (joinFiber p e).ι ≫ f = (joinFiber p e).ι ≫ g) (a : Y ⟶ X)
    (ha : a ≫ p = const (stdSimplex.const m e _)) : a ≫ f = a ≫ g := by
  rw [← Subcomplex.lift_ι a ((range_le_joinFiber_iff a p e).2 ha), Category.assoc, h,
    Category.assoc]

/-- Maps to a standard simplex are equal when they agree on the parts over all vertices of another
standard simplex. -/
lemma hom_ext_joinFiber_stdSimplex {m k : ℕ} (p : X ⟶ Δ[m]) {f g : X ⟶ Δ[k]}
    (h : ∀ e, (joinFiber p e).ι ≫ f = (joinFiber p e).ι ≫ g) : f = g := by
  refine stdSimplex.hom_ext fun y ↦ ?_
  have hy : y ∈ (joinFiber p (p.app _ y 0)).obj _ := by
    rw [mem_joinFiber_iff]
    intro j
    fin_cases j
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h (p.app _ y 0)) _) ⟨y, hy⟩

/-- A vertex of `X` does not lie over the vertex `0` of `Δ[1]` exactly when it lies over the
vertex `1`. -/
lemma notMem_joinFiber_zero_iff_mem_one (p : X ⟶ Δ[1]) {x : X _⦋0⦌} :
    x ∉ (joinFiber p 0).obj _ ↔ x ∈ (joinFiber p 1).obj _ := by
  rw [mem_joinFiber_iff, mem_joinFiber_iff]
  exact ⟨fun hx j ↦ Fin.eq_one_of_ne_zero _ fun h ↦ hx fun j' ↦
    Subsingleton.elim (α := Fin 1) j j' ▸ h, fun hx h ↦ one_ne_zero ((hx 0).symm.trans (h 0))⟩

/-- The vertex `j` of `Δ[m]` lies over the vertex `e` of `Δ[r]` along `q` exactly when `q` sends
`j` to `e`. -/
lemma obj₀Equiv_symm_mem_joinFiber_iff {m r : ℕ} (q : Δ[m] ⟶ Δ[r]) (e : Fin (r + 1))
    (j : Fin (m + 1)) :
    stdSimplex.obj₀Equiv.symm j ∈ (joinFiber q e).obj (op ⦋0⦌) ↔ yonedaEquiv q j = e := by
  simp [stdSimplex.hom_app_apply]

/-- Clamping below at a vertex over the last vertex stays in its fibre. -/
lemma maxRetraction_mem_joinFiber_last {d r : ℕ} (p : Δ[d] ⟶ (Δ[r] : SSet.{u}))
    (k : Fin (d + 1)) (h : yonedaEquiv p k = Fin.last r) :
    stdSimplex.objEquiv.symm (SimplexCategory.maxRetraction k) ∈
      (joinFiber p (Fin.last r)).obj _ := by
  rw [mem_joinFiber_iff]
  intro j
  rw [stdSimplex.hom_app_apply, stdSimplex.objEquiv_symm_apply,
    SimplexCategory.maxRetraction_apply]
  exact le_antisymm (Fin.le_last _)
    (h ▸ stdSimplex.monotone_apply (yonedaEquiv p) (le_max_right j k))

/-- Clamping above at a vertex over zero stays in the fibre over zero. -/
lemma minRetraction_mem_joinFiber_zero {d r : ℕ} (p : Δ[d] ⟶ (Δ[r] : SSet.{u}))
    (k : Fin (d + 1)) (h : yonedaEquiv p k = 0) :
    stdSimplex.objEquiv.symm (SimplexCategory.minRetraction k) ∈ (joinFiber p 0).obj _ := by
  rw [mem_joinFiber_iff]
  intro j
  rw [stdSimplex.hom_app_apply, stdSimplex.objEquiv_symm_apply,
    SimplexCategory.minRetraction_apply]
  exact le_antisymm (h ▸ stdSimplex.monotone_apply (yonedaEquiv p) (min_le_right j k))
    (Fin.zero_le _)

/-- Every vertex of a simplex of `Δ[d]` over the vertex `c` of `Δ[r]` along `q` is sent to `c` by
`q`. -/
lemma yonedaEquiv_apply_of_mem_joinFiber {d r : ℕ} {q : Δ[d] ⟶ Δ[r]} {c : Fin (r + 1)} {a : ℕ}
    {y : Δ[d] _⦋a⦌} (hy : y ∈ (joinFiber q c).obj _) (t : Fin (a + 1)) :
    yonedaEquiv q (y t) = c := by
  rw [← stdSimplex.hom_app_apply]
  exact (mem_joinFiber_iff _ _ _).1 hy t

/-- A simplex map that agrees with `p` on all vertices over `e` is constant with
value `e` on that entire fibre. -/
lemma joinFiber_ι_comp_eq_const_of_forall {d m : ℕ} (p b : Δ[d] ⟶ (Δ[m] : SSet.{u}))
    (e : Fin (m + 1)) (h : ∀ j, yonedaEquiv p j = e → yonedaEquiv b j = e) :
    (joinFiber p e).ι ≫ b = const (stdSimplex.const m e _) := by
  apply stdSimplex.hom_ext
  rintro ⟨y, hy⟩
  refine stdSimplex.ext _ _ fun j ↦ ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, stdSimplex.hom_app_apply,
    stdSimplex.const_app_apply]
  exact h _ (yonedaEquiv_apply_of_mem_joinFiber hy j)

/-- For two maps from a simplex to the interval, the second is one on the first map’s fibre
over one or zero on its fibre over zero, by comparability of the two cuts. -/
lemma joinFiber_comp_eq_const_one_or_zero {d : ℕ} (p b : Δ[d] ⟶ (Δ[1] : SSet.{u})) :
    (joinFiber p 1).ι ≫ b = const (stdSimplex.const 1 1 _) ∨
    (joinFiber p 0).ι ≫ b = const (stdSimplex.const 1 0 _) := by
  by_cases h : ∀ j, yonedaEquiv p j = 1 → yonedaEquiv b j = 1
  · exact Or.inl (joinFiber_ι_comp_eq_const_of_forall p b 1 h)
  push Not at h
  obtain ⟨j, hp, hb⟩ := h
  refine Or.inr (joinFiber_ι_comp_eq_const_of_forall p b 0 fun k hk ↦ ?_)
  have hkj : k ≤ j := le_of_not_gt fun hjk ↦ by
    have : yonedaEquiv p j ≤ yonedaEquiv p k :=
      (yonedaEquiv p).down.toOrderHom.monotone hjk.le
    rw [hp, hk] at this
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) this
  by_contra hf
  have : yonedaEquiv b k ≤ yonedaEquiv b j := (yonedaEquiv b).down.toOrderHom.monotone hkj
  rw [Fin.eq_one_of_ne_zero _ hf] at this
  exact hb (le_antisymm (Fin.le_last _) this)

/-- A map to `Δ[k]` from the part of `Δ[d]` over a vertex `c` of `Δ[r]` is monotone on the vertices
over `c`. -/
lemma joinFiber_hom_vertex_le {d k r : ℕ} {q : Δ[d] ⟶ Δ[r]} {c : Fin (r + 1)}
    (g : (joinFiber q c : SSet) ⟶ Δ[k]) {j l : Fin (d + 1)} (hjl : j ≤ l)
    (hj : yonedaEquiv q j = c) (hl : yonedaEquiv q l = c) :
    g.app _ ⟨stdSimplex.obj₀Equiv.symm j, (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hj⟩ 0 ≤
      g.app _ ⟨stdSimplex.obj₀Equiv.symm l, (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hl⟩ 0 := by
  have hy : stdSimplex.edge d j l hjl ∈ (joinFiber q c).obj _ := by
    rw [mem_joinFiber_iff]
    intro t
    fin_cases t <;> simpa [stdSimplex.hom_app_apply]
  -- The edge from `j` to `l` goes to an edge of `Δ[k]` from the image of `j` to that of `l`.
  have h : g.app _ ⟨_, hy⟩ 0 ≤ g.app _ ⟨_, hy⟩ 1 := stdSimplex.monotone_apply _ (Fin.zero_le 1)
  rw [stdSimplex.subcomplex_hom_app_apply g _ hy 0
      ((obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 (by simpa using hj)),
    stdSimplex.subcomplex_hom_app_apply g _ hy 1
      ((obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 (by simpa using hl))] at h
  simpa only [stdSimplex.edge_apply_zero, stdSimplex.edge_apply_one] using h

section retraction

variable {m r : ℕ} (q : Δ[m] ⟶ Δ[r]) (h : yonedaEquiv q 0 = 0)

/-- The last vertex of `Δ[m]` lying over the vertex `0` of `Δ[r]`. -/
private noncomputable def lastZero : Fin (m + 1) :=
  (Finset.univ.filter fun j ↦ yonedaEquiv q j = 0).max' ⟨0, by simp [h]⟩

private lemma apply_lastZero : yonedaEquiv q (lastZero q h) = 0 := by
  have := Finset.max'_mem (Finset.univ.filter fun j ↦ yonedaEquiv q j = 0) ⟨0, by simp [h]⟩
  simpa [lastZero] using this

private lemma le_lastZero {j : Fin (m + 1)} (hj : yonedaEquiv q j = 0) : j ≤ lastZero q h :=
  Finset.le_max' _ _ (by simp [hj])

/-- When the vertex `0` of `Δ[m]` lies over the vertex `0` of `Δ[r]` along `q`, the retraction of
`Δ[m]` onto its part over `0`, which collapses the remaining vertices onto the last vertex over
`0`. -/
noncomputable def joinFiberZeroRetraction : Δ[m] ⟶ (joinFiber q 0 : SSet) :=
  Subcomplex.lift (stdSimplex.map (SimplexCategory.minRetraction (lastZero q h))) (by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, yonedaEquiv_map]
    exact minRetraction_mem_joinFiber_zero q _ (apply_lastZero q h))

/-- The retraction `joinFiberZeroRetraction` fixes the part of `Δ[m]` over `0`. -/
lemma joinFiberZeroRetraction_app_of_mem {k : ℕ} (y : Δ[m] _⦋k⦌)
    (hy : y ∈ (joinFiber q 0).obj _) : (joinFiberZeroRetraction q h).app _ y = ⟨y, hy⟩ := by
  apply Subtype.ext
  refine stdSimplex.ext _ _ fun j ↦ ?_
  have hyj := (mem_joinFiber_iff q 0 y).1 hy j
  rw [stdSimplex.hom_app_apply] at hyj
  exact (SimplexCategory.minRetraction_apply (lastZero q h) (y j)).trans
    (min_eq_left (le_lastZero q h hyj))

/-- The retraction `joinFiberZeroRetraction` is a retraction of the inclusion of the part of `Δ[m]`
over `0`. -/
@[reassoc (attr := simp)]
lemma ι_joinFiberZeroRetraction : (joinFiber q 0).ι ≫ joinFiberZeroRetraction q h = 𝟙 _ := by
  ext ⟨k⟩ ⟨y, hy⟩
  induction k using SimplexCategory.rec with | _ k
  exact congrArg Subtype.val (joinFiberZeroRetraction_app_of_mem q h y hy)

end retraction

/-- If the vertex `0` of `Δ[m]` does not lie over `0` along `q`, the whole of `Δ[m]` lies over
`1`. -/
lemma joinFiber_one_eq_top {m : ℕ} {q : Δ[m] ⟶ Δ[1]} (h : yonedaEquiv q 0 ≠ 0) :
    joinFiber q 1 = ⊤ := by
  rw [stdSimplex.eq_const_of_yonedaEquiv_zero_eq_last (Fin.eq_one_of_ne_zero _ h)]
  exact joinFiber_const_self 1

/-- The data of a map from `X` to the join of `K` and `L`: a map `p : X ⟶ Δ[1]`, a map to `K` from
the part of `X` over the vertex `0`, and a map to `L` from the part of `X` over the vertex `1`. -/
structure JoinData (X K L : SSet.{u}) where
  /-- The map to `Δ[1]`. -/
  p : X ⟶ Δ[1]
  /-- The map to `K` from the part over the vertex `0`. -/
  left : (joinFiber p 0 : SSet) ⟶ K
  /-- The map to `L` from the part over the vertex `1`. -/
  right : (joinFiber p 1 : SSet) ⟶ L

namespace JoinData

/-- Join data are equal when their maps to `Δ[1]` agree and their maps to `K` and `L` agree on
every simplex. -/
@[ext]
lemma ext {d d' : JoinData X K L} (hp : d.p = d'.p)
    (hl : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ (joinFiber d.p 0).obj n)
      (hx' : x ∈ (joinFiber d'.p 0).obj n), d.left.app n ⟨x, hx⟩ = d'.left.app n ⟨x, hx'⟩)
    (hr : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n) (hx : x ∈ (joinFiber d.p 1).obj n)
      (hx' : x ∈ (joinFiber d'.p 1).obj n), d.right.app n ⟨x, hx⟩ = d'.right.app n ⟨x, hx'⟩) :
    d = d' := by
  obtain ⟨p, l, r⟩ := d
  obtain ⟨p', l', r'⟩ := d'
  obtain rfl : p = p' := hp
  congr 1
  · ext n ⟨x, hx⟩
    exact hl n x hx hx
  · ext n ⟨x, hx⟩
    exact hr n x hx hx

/-- Equal join data have equal maps to `K`. -/
lemma congr_left_app {d d' : JoinData X K L} (h : d = d') {n : SimplexCategoryᵒᵖ} (x : X.obj n)
    (hx : x ∈ (joinFiber d.p 0).obj n) (hx' : x ∈ (joinFiber d'.p 0).obj n) :
    d.left.app n ⟨x, hx⟩ = d'.left.app n ⟨x, hx'⟩ := by
  subst h
  rfl

/-- Equal join data have equal maps to `L`. -/
lemma congr_right_app {d d' : JoinData X K L} (h : d = d') {n : SimplexCategoryᵒᵖ} (x : X.obj n)
    (hx : x ∈ (joinFiber d.p 1).obj n) (hx' : x ∈ (joinFiber d'.p 1).obj n) :
    d.right.app n ⟨x, hx⟩ = d'.right.app n ⟨x, hx'⟩ := by
  subst h
  rfl

/-- The restriction of join data on `X` along a map `g : Y ⟶ X`. -/
@[expose, simps p]
def precomp (d : JoinData X K L) (g : Y ⟶ X) : JoinData Y K L where
  p := g ≫ d.p
  left := (joinFiber d.p 0).fromPreimage g ≫ d.left
  right := (joinFiber d.p 1).fromPreimage g ≫ d.right

/-- Restricting explicit join data pulls back the two fibres and restricts their maps. -/
@[simp]
lemma precomp_mk (p : X ⟶ Δ[1]) (l : (joinFiber p 0 : SSet) ⟶ K)
    (r : (joinFiber p 1 : SSet) ⟶ L) (g : Y ⟶ X) :
    (mk p l r).precomp g =
      mk (g ≫ p) ((joinFiber p 0).fromPreimage g ≫ l)
        ((joinFiber p 1).fromPreimage g ≫ r) :=
  (rfl)

-- Keep projections intact so the application-level simp lemmas below can apply.
/-- The left component of restricted join data is the restriction of its left component. -/
lemma precomp_left (d : JoinData X K L) (g : Y ⟶ X) :
    (d.precomp g).left = (joinFiber d.p 0).fromPreimage g ≫ d.left :=
  (rfl)

/-- The right component of restricted join data is the restriction of its right component. -/
lemma precomp_right (d : JoinData X K L) (g : Y ⟶ X) :
    (d.precomp g).right = (joinFiber d.p 1).fromPreimage g ≫ d.right :=
  (rfl)

@[simp]
lemma precomp_left_app (d : JoinData X K L) (g : Y ⟶ X) {n : SimplexCategoryᵒᵖ} (y : Y.obj n)
    (hy : y ∈ (joinFiber (d.precomp g).p 0).obj n) :
    dsimp% (d.precomp g).left.app n ⟨y, hy⟩ = d.left.app n ⟨g.app n y, hy⟩ :=
  (rfl)

@[simp]
lemma precomp_right_app (d : JoinData X K L) (g : Y ⟶ X) {n : SimplexCategoryᵒᵖ} (y : Y.obj n)
    (hy : y ∈ (joinFiber (d.precomp g).p 1).obj n) :
    dsimp% (d.precomp g).right.app n ⟨y, hy⟩ = d.right.app n ⟨g.app n y, hy⟩ :=
  (rfl)

@[simp]
lemma precomp_id (d : JoinData X K L) : d.precomp (𝟙 X) = d :=
  ext (by simp) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

@[simp]
lemma precomp_precomp (d : JoinData X K L) (g : Y ⟶ X) (h : Z ⟶ Y) :
    (d.precomp g).precomp h = d.precomp (h ≫ g) :=
  ext (by simp) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

/-- Restricting join data along the simplex `x` and evaluating its map to `K` on the top
simplex gives the value of the map to `K` at `x`. -/
lemma precomp_yonedaEquiv_symm_left_app (d : JoinData X K L) {n : SimplexCategory}
    (x : X.obj (op n)) (hx : x ∈ (joinFiber d.p 0).obj _)
    (h : yonedaEquiv (𝟙 _) ∈ (joinFiber (d.precomp (yonedaEquiv.symm x)).p 0).obj (op n)) :
    (d.precomp (yonedaEquiv.symm x)).left.app _ ⟨yonedaEquiv (𝟙 _), h⟩ = d.left.app _ ⟨x, hx⟩ := by
  refine (precomp_left_app d _ _ h).trans (congrArg (d.left.app (op n)) (Subtype.ext ?_))
  dsimp only
  rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- Restricting join data along the simplex `x` and evaluating its map to `L` on the top
simplex gives the value of the map to `L` at `x`. -/
lemma precomp_yonedaEquiv_symm_right_app (d : JoinData X K L) {n : SimplexCategory}
    (x : X.obj (op n)) (hx : x ∈ (joinFiber d.p 1).obj _)
    (h : yonedaEquiv (𝟙 _) ∈ (joinFiber (d.precomp (yonedaEquiv.symm x)).p 1).obj (op n)) :
    (d.precomp (yonedaEquiv.symm x)).right.app _ ⟨yonedaEquiv (𝟙 _), h⟩ =
      d.right.app _ ⟨x, hx⟩ := by
  refine (precomp_right_app d _ _ h).trans (congrArg (d.right.app (op n)) (Subtype.ext ?_))
  dsimp only
  rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- Composition of join data with maps `f : K ⟶ K'` and `g : L ⟶ L'`. -/
def postcomp (d : JoinData X K L) (f : K ⟶ K') (g : L ⟶ L') : JoinData X K' L' where
  p := d.p
  left := d.left ≫ f
  right := d.right ≫ g

/-- Postcomposing explicit join data composes its two component maps. -/
@[simp]
lemma postcomp_mk (p : X ⟶ Δ[1]) (l : (joinFiber p 0 : SSet) ⟶ K)
    (r : (joinFiber p 1 : SSet) ⟶ L) (f : K ⟶ K') (g : L ⟶ L') :
    (mk p l r).postcomp f g = mk p (l ≫ f) (r ≫ g) :=
  (rfl)

@[simp]
lemma postcomp_p (d : JoinData X K L) (f : K ⟶ K') (g : L ⟶ L') : (d.postcomp f g).p = d.p :=
  (rfl)

@[simp]
lemma postcomp_left_app (d : JoinData X K L) (f : K ⟶ K') (g : L ⟶ L') {n : SimplexCategoryᵒᵖ}
    (x : X.obj n) (hx : x ∈ (joinFiber (d.postcomp f g).p 0).obj n) :
    dsimp% (d.postcomp f g).left.app n ⟨x, hx⟩ =
      f.app n (d.left.app n ⟨x, by rwa [postcomp_p] at hx⟩) :=
  (rfl)

@[simp]
lemma postcomp_right_app (d : JoinData X K L) (f : K ⟶ K') (g : L ⟶ L') {n : SimplexCategoryᵒᵖ}
    (x : X.obj n) (hx : x ∈ (joinFiber (d.postcomp f g).p 1).obj n) :
    dsimp% (d.postcomp f g).right.app n ⟨x, hx⟩ =
      g.app n (d.right.app n ⟨x, by rwa [postcomp_p] at hx⟩) :=
  (rfl)

@[simp]
lemma postcomp_id (d : JoinData X K L) : d.postcomp (𝟙 K) (𝟙 L) = d :=
  ext rfl (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

@[simp]
lemma postcomp_postcomp (d : JoinData X K L) (f : K ⟶ K') (g : L ⟶ L') (f' : K' ⟶ K'')
    (g' : L' ⟶ L'') : (d.postcomp f g).postcomp f' g' = d.postcomp (f ≫ f') (g ≫ g') :=
  ext rfl (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

lemma precomp_postcomp (d : JoinData X K L) (h : Y ⟶ X) (f : K ⟶ K') (g : L ⟶ L') :
    (d.postcomp f g).precomp h = (d.precomp h).postcomp f g :=
  ext rfl (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

/-- Composition of join data with monomorphisms is injective. -/
lemma postcomp_injective (f : K ⟶ K') (g : L ⟶ L') [Mono f] [Mono g] :
    Function.Injective fun d : JoinData X K L ↦ d.postcomp f g := by
  rintro ⟨p, l, r⟩ ⟨p', l', r'⟩ h
  obtain rfl : p = p' := congrArg JoinData.p h
  simp only [postcomp, mk.injEq, heq_eq_eq, true_and, cancel_mono] at h
  rw [h.1, h.2]

variable (K L) in
/-- Join data, as a presheaf on simplicial sets. -/
@[expose, simps]
def functor : SSet.{u}ᵒᵖ ⥤ Type u where
  obj X := JoinData X.unop K L
  map g := ↾fun d ↦ d.precomp g.unop

variable {n : ℕ} {i : Fin (n + 3)} (h₀ : 0 < i) (hₙ : i < Fin.last (n + 2))
  {q : Δ[n + 2] ⟶ Δ[1]}

include h₀ hₙ in
/-- If every vertex of `Δ[n + 2]` lies over the vertex `e` of `Δ[1]`, a map to a quasicategory `T`
from the part of the inner horn over `e` extends to the part of `Δ[n + 2]` over `e`. -/
private lemma exists_fromPreimage_horn_ι_comp_eq {T : SSet.{u}} [Quasicategory T] {e : Fin 2}
    (hq : q = const (stdSimplex.const 1 e _)) (φ : (joinFiber (Λ[n + 2, i].ι ≫ q) e : SSet) ⟶ T) :
    ∃ τ : (joinFiber q e : SSet) ⟶ T, (joinFiber q e).fromPreimage Λ[n + 2, i].ι ≫ τ = φ := by
  have htop : joinFiber (Λ[n + 2, i].ι ≫ q) e = ⊤ := by
    rw [hq, comp_const, joinFiber_const_self]
  obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling'
    ((Subcomplex.topIso _).inv ≫ Subcomplex.homOfLE htop.ge ≫ φ) h₀ hₙ
  refine ⟨(joinFiber q e).ι ≫ τ, ?_⟩
  ext k x
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hτ k) x.val).symm

include h₀ hₙ in
/-- Join data on an inner horn lying entirely over the vertex `0` of `Δ[1]` is the restriction of
join data on the simplex when `K` is a quasicategory. -/
private lemma exists_precomp_horn_ι_eq_of_forall_eq_zero [Quasicategory K]
    (hq : q = const (stdSimplex.const 1 0 _)) (l : (joinFiber (Λ[n + 2, i].ι ≫ q) 0 : SSet) ⟶ K)
    (r : (joinFiber (Λ[n + 2, i].ι ≫ q) 1 : SSet) ⟶ L) :
    ∃ D : JoinData Δ[n + 2] K L, D.precomp Λ[n + 2, i].ι = ⟨Λ[n + 2, i].ι ≫ q, l, r⟩ := by
  obtain ⟨τ, hτ⟩ := exists_fromPreimage_horn_ι_comp_eq h₀ hₙ hq l
  have hbot : joinFiber q 1 = ⊥ := by rw [hq, joinFiber_const_of_ne (by decide)]
  refine ⟨⟨q, τ, (Subcomplex.eqToIso hbot).hom ≫ Subcomplex.isInitialBot.to L⟩,
    ext rfl (fun k x _ _ ↦ ?_) (fun k x _ hx ↦ ?_)⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hτ k) ⟨x, _⟩
  · rw [joinFiber, Subcomplex.preimage_comp, ← joinFiber, hbot] at hx
    simp at hx

include h₀ hₙ in
/-- Join data on an inner horn lying entirely over the vertex `1` of `Δ[1]` is the restriction of
join data on the simplex when `L` is a quasicategory. -/
private lemma exists_precomp_horn_ι_eq_of_forall_eq_one [Quasicategory L]
    (hq : q = const (stdSimplex.const 1 1 _)) (l : (joinFiber (Λ[n + 2, i].ι ≫ q) 0 : SSet) ⟶ K)
    (r : (joinFiber (Λ[n + 2, i].ι ≫ q) 1 : SSet) ⟶ L) :
    ∃ D : JoinData Δ[n + 2] K L, D.precomp Λ[n + 2, i].ι = ⟨Λ[n + 2, i].ι ≫ q, l, r⟩ := by
  obtain ⟨τ, hτ⟩ := exists_fromPreimage_horn_ι_comp_eq h₀ hₙ hq r
  have hbot : joinFiber q 0 = ⊥ := by rw [hq, joinFiber_const_of_ne (by decide)]
  refine ⟨⟨q, (Subcomplex.eqToIso hbot).hom ≫ Subcomplex.isInitialBot.to K, τ⟩,
    ext rfl (fun k x _ hx ↦ ?_) (fun k x _ _ ↦ ?_)⟩
  · rw [joinFiber, Subcomplex.preimage_comp, ← joinFiber, hbot] at hx
    simp at hx
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hτ k) ⟨x, _⟩

include h₀ hₙ in
/-- If the first vertex of `Δ[n + 2]` lies over `0` and the last over `1`, the parts of
`Δ[n + 2]` over both vertices of `Δ[1]` are contained in the inner horn, so join data on the horn
is the restriction of join data on the simplex. -/
private lemma exists_precomp_horn_ι_eq_of_eq_zero_of_eq_one (h0 : yonedaEquiv q 0 = 0)
    (hlast : yonedaEquiv q (Fin.last _) = 1) (l : (joinFiber (Λ[n + 2, i].ι ≫ q) 0 : SSet) ⟶ K)
    (r : (joinFiber (Λ[n + 2, i].ι ≫ q) 1 : SSet) ⟶ L) :
    ∃ D : JoinData Δ[n + 2] K L, D.precomp Λ[n + 2, i].ι = ⟨Λ[n + 2, i].ι ≫ q, l, r⟩ := by
  -- A simplex over `e` misses every vertex not over `e`, so lies in the horn if such a vertex
  -- is not `i`.
  have hle (e : Fin 2) (v : Fin (n + 3)) (hv : v ≠ i) (hqv : yonedaEquiv q v ≠ e) :
      joinFiber q e ≤ Λ[n + 2, i] := by
    intro k x hx
    induction k using Opposite.rec with | op k
    induction k using SimplexCategory.rec with | _ k
    rw [mem_horn_iff_notMem_range]
    refine ⟨v, hv, ?_⟩
    rintro ⟨j, rfl⟩
    exact hqv ((stdSimplex.hom_app_apply q x j).symm.trans ((mem_joinFiber_iff q e x).1 hx j))
  have hle₀ := hle 0 (Fin.last _) hₙ.ne' (by simp [hlast])
  have hle₁ := hle 1 0 h₀.ne (by simp [h0])
  refine ⟨⟨q, Subcomplex.lift (Subcomplex.homOfLE hle₀) ?_ ≫ l,
    Subcomplex.lift (Subcomplex.homOfLE hle₁) ?_ ≫ r⟩,
    ext rfl (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)⟩
  all_goals rintro k _ ⟨⟨x, hx⟩, rfl⟩; exact hx

include h₀ hₙ in
/-- **Inner horn extension for join data**: if `K` and `L` are quasicategories, join data on an
inner horn `Λ[n + 2, i]` is the restriction of join data on `Δ[n + 2]`. -/
lemma exists_precomp_horn_ι_eq [Quasicategory K] [Quasicategory L]
    (d : JoinData Λ[n + 2, i] K L) :
    ∃ D : JoinData Δ[n + 2] K L, D.precomp Λ[n + 2, i].ι = d := by
  obtain ⟨p, l, r⟩ := d
  -- Extend the map to `Δ[1]`, then distinguish according to the endpoints of its vertex map.
  obtain ⟨q, rfl⟩ := Quasicategory.hornFilling' p h₀ hₙ
  have hmono := stdSimplex.monotone_apply (yonedaEquiv q)
  by_cases hlast : yonedaEquiv q (Fin.last _) = 0
  · exact exists_precomp_horn_ι_eq_of_forall_eq_zero h₀ hₙ
      (stdSimplex.eq_const_of_forall_yonedaEquiv_apply fun v ↦
        le_antisymm (hlast ▸ hmono (Fin.le_last v)) (Fin.zero_le _)) l r
  by_cases h0 : yonedaEquiv q 0 = 0
  · exact exists_precomp_horn_ι_eq_of_eq_zero_of_eq_one h₀ hₙ h0 (Fin.eq_one_of_ne_zero _ hlast) l r
  exact exists_precomp_horn_ι_eq_of_forall_eq_one h₀ hₙ
    (stdSimplex.eq_const_of_yonedaEquiv_zero_eq_last (Fin.eq_one_of_ne_zero _ h0)) l r

end JoinData

end SSet
