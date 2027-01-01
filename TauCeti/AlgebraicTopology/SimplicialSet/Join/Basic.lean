/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Data
public import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The join of simplicial sets

The join `K ⋆ L` of simplicial sets `K` and `L` is the simplicial set whose `n`-simplices are the
decompositions of the vertices `{0, …, n}` into an initial segment `I` and a final segment `J`,
together with a simplex of `K` with vertices `I` and a simplex of `L` with vertices `J`, where a
simplex on the empty set of vertices is a single point. Thus `K` and `L` are the parts of `K ⋆ L`
over the two vertices of `Δ[1]`, and every simplex of `K` is joined to every simplex of `L`. The
join is the operation through which cone and slice quasicategories, and hence limits and colimits
in quasicategories, are defined: a cocone on a diagram `Y ⟶ C` is a map `Y ⋆ Δ[0] ⟶ C` extending
it.

The decomposition of the vertices of a simplex is a map to `Δ[1]`, and the simplices of `K` and
`L` are maps from the parts over the vertices `0` and `1` of `Δ[1]`. Accordingly, a map from any
simplicial set `X` to the join is described by *join data* (`SSet.JoinData X K L`): a map
`p : X ⟶ Δ[1]` together with maps to `K` and `L` from the subcomplexes `SSet.joinFiber p 0` and
`SSet.joinFiber p 1` of `X` lying over the two vertices. The join is the simplicial set of join data
on standard simplices, and `SSet.join.homEquiv` identifies its maps from `X` with the join data on
`X`.

## Main definitions

* `SSet.join K L`: the join `K ⋆ L`, whose simplices are the join data on standard simplices
  (`SSet.join.objEquiv`).
* `SSet.join.π`: the projection `K ⋆ L ⟶ Δ[1]`.
* `SSet.join.inl`, `SSet.join.inr`: the inclusions of `K` and `L` as the parts over `0` and `1`.
* `SSet.join.joinFiberZeroIso`, `SSet.join.joinFiberOneIso`: the parts of `K ⋆ L` over the vertices
  `0` and `1` are `K` and `L`, through the inverses of the inclusions.
* `SSet.join.map`: the functoriality of the join in both variables.
* `SSet.join.edgeMk`: the edge of `K ⋆ L` from a vertex of `K` to a vertex of `L`.
* `SSet.Subcomplex.unionJoin A B`: for subcomplexes `A` of `K` and `B` of `L`, the subcomplex
  `(A ⋆ L) ∪ (K ⋆ B)` of `K ⋆ L`, the domain of the pushout-join of their inclusions.

## Main results

* `SSet.join.hom_ext_stdSimplex`: maps from a join to a standard simplex are determined by
  their restrictions to the two factors.
* `SSet.join.hom_ext_joinFiber`: maps to a join are equal when they agree on the parts over the two
  vertices of `Δ[1]`; `SSet.join.hom_ext_of_comp_π`: maps of joins over `Δ[1]` are determined by
  their restrictions to the two factors.
* `SSet.join.exists_eq_map`: every map of joins over `Δ[1]` is the join of two maps.
* `SSet.join.homEquiv`: maps `X ⟶ K ⋆ L` correspond to join data on `X`, naturally in `X`
  (`SSet.join.homEquiv_comp`); this is the representability `SSet.join.representableBy`.
* `SSet.join.edge_mem_joinFiber_zero`, `SSet.join.edge_mem_joinFiber_one`: an edge of `K ⋆ L`
  ending over the vertex `0` lies over `0`, and one starting over the vertex `1` lies over `1`.
* `SSet.join.exists_eq_comp_inr_or_exists_eq_comp_map`: every simplex of `K ⋆ L` comes from `L`
  or is the image of a simplex of `Δ[m] ⋆ L` under `g ⋆ L` for a simplex `g : Δ[m] ⟶ K`.
* `SSet.Subcomplex.mem_unionJoin_iff`: a simplex of `K ⋆ L` lies in `(A ⋆ L) ∪ (K ⋆ B)` exactly
  when its part in `K` lies in `A` or its part in `L` lies in `B`.
* `SSet.Subcomplex.unionJoin_le_iff`: `(A ⋆ L) ∪ (K ⋆ B)` lies in a subcomplex exactly when the
  images of `A ⋆ L` and `K ⋆ B` do.
* `SSet.Subcomplex.unionJoin.isPushout`: `(A ⋆ L) ∪ (K ⋆ B)` is the pushout of `A ⋆ L` and
  `K ⋆ B` along `A ⋆ B`.
* `SSet.join.isoOfIsTerminal`: the join of two terminal simplicial sets, such as
  `Δ[0] ⋆ Δ[0]`, is `Δ[1]`.
* `SSet.join.isIso_inl`, `SSet.join.isIso_inr`: the join with an empty simplicial set is the other
  factor.
* `SSet.join.quasicategory`: the join of two quasicategories is a quasicategory (Joyal).

## Implementation notes

The universal property reduces Joyal's theorem to horn filling in `K`, `L` and `Δ[1]`
(`SSet.JoinData.exists_precomp_horn_ι_eq`): over `Δ[1]`, an inner horn lies either entirely over
one vertex, or so that its parts over both vertices are faces contained in the horn.

The pushout square `SSet.Subcomplex.unionJoin.isPushout` is obtained, as Mathlib's
`SSet.Subcomplex.unionProd.isPushout` (Joël Riou and Jack McKoen) is for products, from the
bicartesian square of subcomplexes formed by `A ⋆ B`, `A ⋆ L`, `K ⋆ B` and their union.

## References

* J. Lurie, *Higher Topos Theory*, Definition 1.2.8.1 and Proposition 1.2.8.3.
* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra 175 (2002).
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

variable {X Y Z K L K' L' K'' L'' : SSet.{u}}

/-- The join `K ⋆ L` of simplicial sets `K` and `L`. Its `n`-simplices are the join data on
`Δ[n]`: a splitting of the vertices of `Δ[n]` into an initial segment and a final segment, with a
simplex of `K` on the first and a simplex of `L` on the second, either of which is omitted when its
segment is empty. -/
@[expose]
def join (K L : SSet.{u}) : SSet.{u} :=
  stdSimplex.op ⋙ JoinData.functor K L

/-- If `p` sends the vertex `j` of a simplex `x` to `e`, then the vertex `j` of `x` lies in the
part of `X` over `e`. -/
lemma vertex_mem_joinFiber {n d : ℕ} (p : X ⟶ Δ[n]) (e : Fin (n + 1)) (x : X _⦋d⦌)
    (j : Fin (d + 1)) (h : p.app _ x j = e) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op x ∈ (joinFiber p e).obj _ := by
  rw [mem_joinFiber_iff, NatTrans.naturality_apply]
  exact fun _ ↦ h

namespace join

/-- The `n`-simplices of the join `K ⋆ L` are the join data on `Δ[n]`. -/
def objEquiv {n : SimplexCategoryᵒᵖ} : (join K L).obj n ≃ JoinData (stdSimplex.obj n.unop) K L :=
  Equiv.refl _

@[simp]
lemma objEquiv_map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x : (join K L).obj n) :
    objEquiv ((join K L).map f x) = (objEquiv x).precomp (stdSimplex.map f.unop) :=
  (rfl)

variable (K L) in
/-- The projection of the join `K ⋆ L` to `Δ[1]`. -/
def π : join K L ⟶ Δ[1] where
  app n := ↾fun x ↦ yonedaEquiv (objEquiv x).p
  naturality n m f := by
    ext x
    exact (yonedaEquiv_naturality f.unop (objEquiv x).p).symm

@[simp]
lemma π_app {n : SimplexCategoryᵒᵖ} (x : (join K L).obj n) :
    (π K L).app n x = yonedaEquiv (objEquiv x).p :=
  (rfl)

/-- A simplex `x` of the join lies over the vertex `e` exactly when the top simplex of `Δ[n]` lies
over `e` for the join data of `x`. -/
lemma mem_joinFiber_π_iff {n : SimplexCategory} (x : (join K L).obj (op n)) (e : Fin 2) :
    x ∈ (joinFiber (π K L) e).obj (op n) ↔
      yonedaEquiv (𝟙 _) ∈ (joinFiber (objEquiv x).p e).obj (op n) := by
  simp only [joinFiber, Subcomplex.preimage_obj, Set.mem_preimage, π_app, ← yonedaEquiv_comp,
    Category.id_comp]

variable (K L) in
/-- The map to `T` from the part of the join over the vertex `e` given by a component `c` of join
data on standard simplices compatible with restriction: the component `c` of the join data of a
simplex, evaluated on the top simplex. -/
private def ofFiber (e : Fin 2) {T : SSet.{u}}
    (c : ∀ {n : SimplexCategory} (d : JoinData (stdSimplex.obj n) K L),
      (joinFiber d.p e : SSet) ⟶ T)
    (hc : ∀ {n m : SimplexCategory} (d : JoinData (stdSimplex.obj n) K L)
      (g : stdSimplex.obj m ⟶ stdSimplex.obj n),
      c (d.precomp g) = (joinFiber d.p e).fromPreimage g ≫ c d) :
    (joinFiber (π K L) e : SSet) ⟶ T where
  app n := ↾fun x ↦ (c (objEquiv x.val)).app n
    ⟨yonedaEquiv (𝟙 _), (mem_joinFiber_π_iff x.val e).1 x.property⟩
  naturality n m f := by
    ext ⟨x, hx⟩
    induction n using Opposite.rec with | op n
    induction m using Opposite.rec with | op m
    have hs : yonedaEquiv (stdSimplex.{u}.map f.unop) =
        (stdSimplex.obj n).map f (yonedaEquiv (𝟙 _)) := by
      conv_rhs => rw [← Quiver.Hom.op_unop f]
      rw [yonedaEquiv_naturality, Category.comp_id]
    dsimp
    rw [← NatTrans.naturality_apply]
    -- The join data of the face of `x` along `f` is the restriction of the join data of `x`.
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hc (objEquiv x) (stdSimplex.map f.unop)) (op m)) _).trans ?_
    refine congrArg _ (Subtype.ext ((?_ : _ = yonedaEquiv (stdSimplex.{u}.map f.unop)).trans hs))
    exact (yonedaEquiv_comp (𝟙 (stdSimplex.obj m)) (stdSimplex.map f.unop)).symm.trans
      (congrArg _ (Category.id_comp _))

variable (K L) in
/-- The tautological join data on the join `K ⋆ L`, corresponding to its identity map. -/
def univ : JoinData (join K L) K L where
  p := π K L
  left := ofFiber K L 0 (fun d ↦ d.left) (fun _ _ ↦ rfl)
  right := ofFiber K L 1 (fun d ↦ d.right) (fun _ _ ↦ rfl)

@[simp]
lemma univ_p : (univ K L).p = π K L :=
  (rfl)

lemma univ_left_app {n : SimplexCategory} (x : (join K L).obj (op n))
    (hx : x ∈ (joinFiber (univ K L).p 0).obj (op n)) :
    (univ K L).left.app _ ⟨x, hx⟩ =
      (objEquiv x).left.app _
        ⟨yonedaEquiv (𝟙 _), (mem_joinFiber_π_iff x 0).1 (by simpa using hx)⟩ :=
  (rfl)

lemma univ_right_app {n : SimplexCategory} (x : (join K L).obj (op n))
    (hx : x ∈ (joinFiber (univ K L).p 1).obj (op n)) :
    (univ K L).right.app _ ⟨x, hx⟩ =
      (objEquiv x).right.app _
        ⟨yonedaEquiv (𝟙 _), (mem_joinFiber_π_iff x 1).1 (by simpa using hx)⟩ :=
  (rfl)

/-- Restricting the tautological join data along a simplex `x` of the join gives the join data
of `x`. -/
lemma univ_precomp_yonedaEquiv_symm {n : SimplexCategory} (x : (join K L).obj (op n)) :
    (univ K L).precomp (yonedaEquiv.symm x) = objEquiv x := by
  refine JoinData.ext (yonedaEquiv.injective ?_) ?_ ?_
  · simp [yonedaEquiv_comp]
  · intro k y hy hy'
    induction k using Opposite.rec with | op k
    rw [JoinData.precomp_left_app]
    -- By `univ_left_app` and `yonedaEquiv_symm_app`, the left side evaluates the join data of the
    -- face of `x` along `y`. That is the restriction of the join data of `x` along
    -- `stdSimplex.map (stdSimplex.objEquiv y)`, which is `yonedaEquiv.symm y`.
    exact (univ_left_app _ _).trans ((objEquiv x).precomp_yonedaEquiv_symm_left_app y hy' _)
  · intro k y hy hy'
    induction k using Opposite.rec with | op k
    rw [JoinData.precomp_right_app]
    -- As for the maps to `K`.
    exact (univ_right_app _ _).trans ((objEquiv x).precomp_yonedaEquiv_symm_right_app y hy' _)

/-- The map to the join `K ⋆ L` given by join data on `X`: a simplex `x` of `X` goes to the
restriction of the join data along `x`. -/
private def ofJoinData (d : JoinData X K L) : X ⟶ join K L where
  app n := ↾fun x ↦ objEquiv.symm (d.precomp (yonedaEquiv.symm x))
  naturality n m f := by
    ext x
    induction n using Opposite.rec with | op n
    induction m using Opposite.rec with | op m
    have h : d.precomp (yonedaEquiv.symm (X.map f x)) =
        (d.precomp (yonedaEquiv.symm x)).precomp (stdSimplex.map f.unop) := by
      rw [JoinData.precomp_precomp, yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop]
    -- Both sides are `objEquiv.symm` of the two sides of `h`, by definition of the action of
    -- the join on simplices.
    exact congrArg objEquiv.symm h

/-- **The universal property of the join**: maps of simplicial sets `X ⟶ K ⋆ L` correspond to join
data on `X`, that is, to a map `p : X ⟶ Δ[1]` together with maps to `K` and `L` from the parts of
`X` over the vertices `0` and `1`. The join data of a map `F` is the restriction of the
tautological join data along `F`. -/
def homEquiv : (X ⟶ join K L) ≃ JoinData X K L where
  toFun F := (univ K L).precomp F
  invFun d := ofJoinData d
  left_inv F := by
    ext n x
    induction n using Opposite.rec with | op n
    apply objEquiv.injective
    simp [ofJoinData, yonedaEquiv_symm_comp, univ_precomp_yonedaEquiv_symm]
  right_inv d := by
    refine JoinData.ext ?_ ?_ ?_
    · ext n x
      induction n using Opposite.rec with | op n
      exact (yonedaEquiv_comp (yonedaEquiv.symm x) d.p).trans
        (congrArg _ (yonedaEquiv.apply_symm_apply x))
    · intro k y hy hy'
      induction k using Opposite.rec with | op k
      rw [JoinData.precomp_left_app]
      -- The simplex of the join attached to `y` is the restriction of `d` along `y`.
      exact (univ_left_app _ _).trans (d.precomp_yonedaEquiv_symm_left_app y hy' _)
    · intro k y hy hy'
      induction k using Opposite.rec with | op k
      rw [JoinData.precomp_right_app]
      exact (univ_right_app _ _).trans (d.precomp_yonedaEquiv_symm_right_app y hy' _)

lemma homEquiv_apply (F : X ⟶ join K L) : homEquiv F = (univ K L).precomp F :=
  (rfl)

@[simp]
lemma homEquiv_comp (f : Y ⟶ X) (F : X ⟶ join K L) :
    homEquiv (f ≫ F) = (homEquiv F).precomp f :=
  ((univ K L).precomp_precomp F f).symm

@[simp]
lemma homEquiv_id : homEquiv (𝟙 (join K L)) = univ K L :=
  (univ K L).precomp_id

/-- The join data of a map `F` to the join has `F ≫ π K L` as its map to `Δ[1]`. -/
@[simp]
lemma homEquiv_p (F : X ⟶ join K L) : (homEquiv F).p = F ≫ π K L :=
  (rfl)

lemma homEquiv_symm_app {n : SimplexCategory} (d : JoinData X K L) (x : X.obj (op n)) :
    (homEquiv.symm d).app _ x = objEquiv.symm (d.precomp (yonedaEquiv.symm x)) :=
  (rfl)

variable (K L) in
/-- The join `K ⋆ L` represents join data. -/
def representableBy : (JoinData.functor K L).RepresentableBy (join K L) where
  homEquiv := homEquiv
  homEquiv_comp f g := homEquiv_comp f g

/-- The map of joins `K ⋆ L ⟶ K' ⋆ L'` induced by maps `f : K ⟶ K'` and `g : L ⟶ L'`. -/
def map (f : K ⟶ K') (g : L ⟶ L') : join K L ⟶ join K' L' :=
  homEquiv.symm ((univ K L).postcomp f g)

@[simp high]
lemma homEquiv_comp_map (F : X ⟶ join K L) (f : K ⟶ K') (g : L ⟶ L') :
    homEquiv (F ≫ map f g) = (homEquiv F).postcomp f g := by
  rw [homEquiv_comp, map, Equiv.apply_symm_apply, homEquiv_apply, JoinData.precomp_postcomp]

/-- The join of two monomorphisms is a monomorphism. -/
instance mono_map (f : K ⟶ K') (g : L ⟶ L') [Mono f] [Mono g] : Mono (map f g) :=
  ⟨fun a b h ↦ homEquiv.injective (JoinData.postcomp_injective f g (by
    simp only [← homEquiv_comp_map, h]))⟩

@[reassoc (attr := simp)]
lemma map_π (f : K ⟶ K') (g : L ⟶ L') : map f g ≫ π K' L' = π K L := by
  rw [← homEquiv_p, ← Category.id_comp (map f g), homEquiv_comp_map]
  simp

@[simp]
lemma map_id : map (𝟙 K) (𝟙 L) = 𝟙 (join K L) :=
  homEquiv.injective (by simp [map])

@[reassoc]
lemma map_comp (f : K ⟶ K') (g : L ⟶ L') (f' : K' ⟶ K'') (g' : L' ⟶ L'') :
    map (f ≫ f') (g ≫ g') = map f g ≫ map f' g' :=
  homEquiv.injective (by
    rw [homEquiv_comp_map, map, map, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      JoinData.postcomp_postcomp])

/-- Applying maps in the two variables of a join commutes. -/
@[reassoc]
lemma map_id_comp_id_map (f : K ⟶ K') (g : L ⟶ L') :
    map f (𝟙 L) ≫ map (𝟙 K') g = map (𝟙 K) g ≫ map f (𝟙 L') := by
  simp only [← map_comp, Category.id_comp, Category.comp_id]

variable (K L) in
/-- The inclusion of `K` into the join `K ⋆ L`, as the part over the vertex `0`. -/
def inl : K ⟶ join K L :=
  homEquiv.symm
    { p := const (stdSimplex.const 1 0 _)
      left := (joinFiber _ 0).ι
      right := (Subcomplex.eqToIso (joinFiber_const_of_ne (by decide))).hom ≫
        Subcomplex.isInitialBot.to L }

variable (K L) in
/-- The inclusion of `L` into the join `K ⋆ L`, as the part over the vertex `1`. -/
def inr : L ⟶ join K L :=
  homEquiv.symm
    { p := const (stdSimplex.const 1 1 _)
      left := (Subcomplex.eqToIso (joinFiber_const_of_ne (by decide))).hom ≫
        Subcomplex.isInitialBot.to K
      right := (joinFiber _ 1).ι }

variable (K L) in
@[reassoc (attr := simp)]
lemma inl_π : inl K L ≫ π K L = const (stdSimplex.const 1 0 _) := by
  rw [← homEquiv_p, inl, Equiv.apply_symm_apply]

variable (K L) in
@[reassoc (attr := simp)]
lemma inr_π : inr K L ≫ π K L = const (stdSimplex.const 1 1 _) := by
  rw [← homEquiv_p, inr, Equiv.apply_symm_apply]

/-- On the part of `K` over the vertex `0`, the inclusion of `K` is inverse to the map to `K` of
the tautological join data. -/
lemma univ_left_app_inl_app {n : SimplexCategoryᵒᵖ} (x : K.obj n)
    (hx : (inl K L).app n x ∈ (joinFiber (univ K L).p 0).obj n) :
    (univ K L).left.app n ⟨(inl K L).app n x, hx⟩ = x :=
  JoinData.congr_left_app (homEquiv.apply_symm_apply _) x hx (by simp)

/-- On the part of `L` over the vertex `1`, the inclusion of `L` is inverse to the map to `L` of
the tautological join data. -/
lemma univ_right_app_inr_app {n : SimplexCategoryᵒᵖ} (x : L.obj n)
    (hx : (inr K L).app n x ∈ (joinFiber (univ K L).p 1).obj n) :
    (univ K L).right.app n ⟨(inr K L).app n x, hx⟩ = x :=
  JoinData.congr_right_app (homEquiv.apply_symm_apply _) x hx (by simp)

/-- The join data of the inclusion of `K` into `K ⋆ L` restrict to the identity of `K` over the
vertex `0`. -/
lemma homEquiv_inl_left_app {n : SimplexCategoryᵒᵖ} (x : K.obj n)
    (hx : x ∈ (joinFiber (homEquiv (inl K L)).p 0).obj n) :
    (homEquiv (inl K L)).left.app n ⟨x, hx⟩ = x :=
  (JoinData.congr_left_app (homEquiv_apply _) x hx
    (by rwa [homEquiv_apply] at hx)).trans (univ_left_app_inl_app x _)

/-- The join data of the inclusion of `L` into `K ⋆ L` restrict to the identity of `L` over the
vertex `1`. -/
lemma homEquiv_inr_right_app {n : SimplexCategoryᵒᵖ} (x : L.obj n)
    (hx : x ∈ (joinFiber (homEquiv (inr K L)).p 1).obj n) :
    (homEquiv (inr K L)).right.app n ⟨x, hx⟩ = x :=
  (JoinData.congr_right_app (homEquiv_apply _) x hx
    (by rwa [homEquiv_apply] at hx)).trans (univ_right_app_inr_app x _)

variable (K L) in
/-- Every simplex of the join over the vertex `0` is the inclusion of its image in `K` under the map
to `K` of the tautological join data. -/
@[simp]
lemma univ_left_comp_inl : (univ K L).left ≫ inl K L = (joinFiber (univ K L).p 0).ι := by
  apply homEquiv.injective
  rw [homEquiv_comp, inl, Equiv.apply_symm_apply, homEquiv_apply]
  refine JoinData.ext (by simpa using (joinFiber_ι_comp (univ K L).p 0).symm)
    (fun _ _ _ _ ↦ rfl) (fun _ _ hx _ ↦ ?_)
  simp at hx

variable (K L) in
/-- Every simplex of the join over the vertex `1` is the inclusion of its image in `L` under the map
to `L` of the tautological join data. -/
@[simp]
lemma univ_right_comp_inr : (univ K L).right ≫ inr K L = (joinFiber (univ K L).p 1).ι := by
  apply homEquiv.injective
  rw [homEquiv_comp, inr, Equiv.apply_symm_apply, homEquiv_apply]
  refine JoinData.ext (by simpa using (joinFiber_ι_comp (univ K L).p 1).symm)
    (fun _ _ hx _ ↦ ?_) (fun _ _ _ _ ↦ rfl)
  simp at hx

/-- On the part of the join over the vertex `0`, the map to `K` of the tautological join data is
inverse to the inclusion of `K`. -/
lemma inl_app_univ_left_app {n : SimplexCategoryᵒᵖ} (x : (join K L).obj n)
    (hx : x ∈ (joinFiber (univ K L).p 0).obj n) :
    (inl K L).app n ((univ K L).left.app n ⟨x, hx⟩) = x :=
  -- Elaborated without the expected type, which is only definitionally equal.
  (ConcreteCategory.congr_hom (NatTrans.congr_app (univ_left_comp_inl K L) n) ⟨x, hx⟩ :)

/-- On the part of the join over the vertex `1`, the map to `L` of the tautological join data is
inverse to the inclusion of `L`. -/
lemma inr_app_univ_right_app {n : SimplexCategoryᵒᵖ} (x : (join K L).obj n)
    (hx : x ∈ (joinFiber (univ K L).p 1).obj n) :
    (inr K L).app n ((univ K L).right.app n ⟨x, hx⟩) = x :=
  -- Elaborated without the expected type, which is only definitionally equal.
  (ConcreteCategory.congr_hom (NatTrans.congr_app (univ_right_comp_inr K L) n) ⟨x, hx⟩ :)

/-- Maps from a join to a standard simplex are determined by their restrictions to the two
factors: every vertex of the join comes from one of them. -/
theorem hom_ext_stdSimplex {K L : SSet.{u}} {k : ℕ} {σ σ' : join K L ⟶ Δ[k]}
    (h₀ : inl K L ≫ σ = inl K L ≫ σ') (h : inr K L ≫ σ = inr K L ≫ σ') : σ = σ' := by
  refine stdSimplex.hom_ext fun y ↦ ?_
  by_cases hy : (univ K L).p.app _ y 0 = 0
  · have hy' : y ∈ (joinFiber (univ K L).p 0).obj _ := by
      rw [mem_joinFiber_iff]
      intro j
      fin_cases j
      exact hy
    rw [← inl_app_univ_left_app y hy']
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) _
  · have hy' : y ∈ (joinFiber (univ K L).p 1).obj _ := by
      rw [mem_joinFiber_iff]
      intro j
      fin_cases j
      exact Fin.eq_one_of_ne_zero _ hy
    rw [← inr_app_univ_right_app y hy']
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) _

variable (K L) in
/-- The inclusion of `K` lands in the part of the join over the vertex `0`. -/
lemma range_inl_le_joinFiber : Subcomplex.range (inl K L) ≤ joinFiber (univ K L).p 0 := by
  rw [← Subcomplex.preimage_eq_top_iff, univ_p, joinFiber, ← Subcomplex.preimage_comp, inl_π,
    ← joinFiber, joinFiber_const_self]

variable (K L) in
/-- The inclusion of `L` lands in the part of the join over the vertex `1`. -/
lemma range_inr_le_joinFiber : Subcomplex.range (inr K L) ≤ joinFiber (univ K L).p 1 := by
  rw [← Subcomplex.preimage_eq_top_iff, univ_p, joinFiber, ← Subcomplex.preimage_comp, inr_π,
    ← joinFiber, joinFiber_const_self]

variable (K L) in
/-- The image of the left inclusion is the vertex fibre over `0`. -/
lemma range_inl : Subcomplex.range (inl K L) = joinFiber (π K L) 0 := by
  rw [← univ_p]
  refine le_antisymm (range_inl_le_joinFiber K L) ?_
  intro n x hx
  exact ⟨(univ K L).left.app n ⟨x, hx⟩, inl_app_univ_left_app x hx⟩

variable (K L) in
/-- The image of the right inclusion is the vertex fibre over `1`. -/
lemma range_inr : Subcomplex.range (inr K L) = joinFiber (π K L) 1 := by
  rw [← univ_p]
  refine le_antisymm (range_inr_le_joinFiber K L) ?_
  intro n x hx
  exact ⟨(univ K L).right.app n ⟨x, hx⟩, inr_app_univ_right_app x hx⟩

variable (K L) in
/-- The part of the join `K ⋆ L` over the vertex `0` is `K`, through the map to `K` of the
tautological join data and the inclusion of `K`. -/
def joinFiberZeroIso : (joinFiber (univ K L).p 0 : SSet) ≅ K where
  hom := (univ K L).left
  inv := Subcomplex.lift (inl K L) (range_inl_le_joinFiber K L)
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    exact univ_left_comp_inl K L
  inv_hom_id := by
    ext n x
    exact univ_left_app_inl_app x _

variable (K L) in
/-- The part of the join `K ⋆ L` over the vertex `1` is `L`, through the map to `L` of the
tautological join data and the inclusion of `L`. -/
def joinFiberOneIso : (joinFiber (univ K L).p 1 : SSet) ≅ L where
  hom := (univ K L).right
  inv := Subcomplex.lift (inr K L) (range_inr_le_joinFiber K L)
  hom_inv_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    exact univ_right_comp_inr K L
  inv_hom_id := by
    ext n x
    exact univ_right_app_inr_app x _

variable (K L) in
/-- The isomorphism `joinFiberZeroIso` is the map to `K` of the tautological join data. -/
@[simp]
lemma joinFiberZeroIso_hom : (joinFiberZeroIso K L).hom = (univ K L).left := by
  rfl

variable (K L) in
/-- The isomorphism `joinFiberOneIso` is the map to `L` of the tautological join data. -/
@[simp]
lemma joinFiberOneIso_hom : (joinFiberOneIso K L).hom = (univ K L).right := by
  rfl

variable (K L) in
/-- The inverse of `joinFiberZeroIso` is the inclusion of `K`. -/
@[reassoc (attr := simp)]
lemma joinFiberZeroIso_inv_ι :
    (joinFiberZeroIso K L).inv ≫ (joinFiber (univ K L).p 0).ι = inl K L :=
  Subcomplex.lift_ι _ (range_inl_le_joinFiber K L)

variable (K L) in
/-- The inverse of `joinFiberOneIso` is the inclusion of `L`. -/
@[reassoc (attr := simp)]
lemma joinFiberOneIso_inv_ι :
    (joinFiberOneIso K L).inv ≫ (joinFiber (univ K L).p 1).ι = inr K L :=
  Subcomplex.lift_ι _ (range_inr_le_joinFiber K L)

variable (K L) in
/-- The left inclusion into a join is a monomorphism. -/
instance mono_inl : Mono (inl K L) := by
  rw [← joinFiberZeroIso_inv_ι]
  infer_instance

variable (K L) in
/-- The right inclusion into a join is a monomorphism. -/
instance mono_inr : Mono (inr K L) := by
  rw [← joinFiberOneIso_inv_ι]
  infer_instance

/-- Over the vertex `0`, the map to `K ⋆ L` given by join data is its map to `K`. -/
@[reassoc (attr := simp)]
lemma joinFiber_zero_ι_comp_homEquiv_symm (d : JoinData X K L) :
    (joinFiber d.p 0).ι ≫ homEquiv.symm d = d.left ≫ inl K L := by
  obtain ⟨F, rfl⟩ := homEquiv.surjective d
  rw [Equiv.symm_apply_apply, homEquiv_apply]
  -- The component `left` of the restriction of `univ K L` along `F` is `fromPreimage F ≫ left`.
  exact ((Category.assoc _ _ _).trans (congrArg ((joinFiber (univ K L).p 0).fromPreimage F ≫ ·)
    (univ_left_comp_inl K L))).symm

/-- A map `a` landing in the part over the vertex `0`, followed by the map to `K ⋆ L` given by join
data, is `a` followed by the map to `K` of the join data. -/
lemma comp_homEquiv_symm_left (d : JoinData X K L) {a : Y ⟶ X}
    (ha : Subcomplex.range a ≤ joinFiber d.p 0) :
    a ≫ homEquiv.symm d = Subcomplex.lift a ha ≫ d.left ≫ inl K L := by
  rw [← joinFiber_zero_ι_comp_homEquiv_symm, Subcomplex.lift_ι_assoc]

/-- Over the vertex `1`, the map to `K ⋆ L` given by join data is its map to `L`. -/
@[reassoc (attr := simp)]
lemma joinFiber_one_ι_comp_homEquiv_symm (d : JoinData X K L) :
    (joinFiber d.p 1).ι ≫ homEquiv.symm d = d.right ≫ inr K L := by
  obtain ⟨F, rfl⟩ := homEquiv.surjective d
  rw [Equiv.symm_apply_apply, homEquiv_apply]
  -- The component `right` of the restriction of `univ K L` along `F` is `fromPreimage F ≫ right`.
  exact ((Category.assoc _ _ _).trans (congrArg ((joinFiber (univ K L).p 1).fromPreimage F ≫ ·)
    (univ_right_comp_inr K L))).symm

/-- A map `a` landing in the part over the vertex `1`, followed by the map to `K ⋆ L` given by join
data, is `a` followed by the map to `L` of the join data. -/
lemma comp_homEquiv_symm_right (d : JoinData X K L) {a : Y ⟶ X}
    (ha : Subcomplex.range a ≤ joinFiber d.p 1) :
    a ≫ homEquiv.symm d = Subcomplex.lift a ha ≫ d.right ≫ inr K L := by
  rw [← joinFiber_one_ι_comp_homEquiv_symm, Subcomplex.lift_ι_assoc]

/-- A map out of a join to a standard simplex has prescribed composite with the
map classified by join data if it agrees on the two fibres of the join projection. -/
lemma homEquiv_symm_comp_eq_of_joinFiber {m : ℕ} (e : JoinData Z K L) (g : join K L ⟶ Δ[m])
    (b : Z ⟶ Δ[m]) (hl : e.left ≫ inl K L ≫ g = (joinFiber e.p 0).ι ≫ b)
    (hr : e.right ≫ inr K L ≫ g = (joinFiber e.p 1).ι ≫ b) :
    homEquiv.symm e ≫ g = b := by
  apply hom_ext_joinFiber_stdSimplex e.p
  intro j
  fin_cases j
  · exact (joinFiber_zero_ι_comp_homEquiv_symm_assoc e g).trans hl
  · exact (joinFiber_one_ι_comp_homEquiv_symm_assoc e g).trans hr

/-- The map to `K ⋆ L` given by join data lies over the map to `Δ[1]` of the join data. -/
@[reassoc (attr := simp)]
lemma homEquiv_symm_comp_π (d : JoinData X K L) : homEquiv.symm d ≫ π K L = d.p := by
  rw [← homEquiv_p, Equiv.apply_symm_apply]

/-- Maps `F` and `G` to a join are equal when they agree on the parts over the two vertices of
`Δ[1]` along the projection of `F`. -/
lemma hom_ext_joinFiber {F G : X ⟶ join K L}
    (h : ∀ e, (joinFiber (F ≫ π K L) e).ι ≫ F = (joinFiber (F ≫ π K L) e).ι ≫ G) : F = G := by
  have hp : F ≫ π K L = G ≫ π K L :=
    hom_ext_joinFiber_stdSimplex (F ≫ π K L) fun e ↦ by rw [reassoc_of% h e]
  obtain ⟨⟨p, l, r⟩, rfl⟩ := homEquiv.symm.surjective F
  obtain ⟨⟨p', l', r'⟩, rfl⟩ := homEquiv.symm.surjective G
  obtain rfl : p = p' := by simpa only [homEquiv_symm_comp_π] using hp
  rw [homEquiv_symm_comp_π] at h
  congr 2
  · rw [← cancel_mono (inl K L)]
    exact (joinFiber_zero_ι_comp_homEquiv_symm ⟨p, l, r⟩).symm.trans
      ((h 0).trans (joinFiber_zero_ι_comp_homEquiv_symm ⟨p, l', r'⟩))
  · rw [← cancel_mono (inr K L)]
    exact (joinFiber_one_ι_comp_homEquiv_symm ⟨p, l, r⟩).symm.trans
      ((h 1).trans (joinFiber_one_ι_comp_homEquiv_symm ⟨p, l', r'⟩))

/-- A map to `K ⋆ L` factors through the inclusion of `K` exactly when it lies over the vertex
`0`. -/
lemma exists_comp_inl_eq_iff {F : X ⟶ join K L} :
    (∃ a : X ⟶ K, a ≫ inl K L = F) ↔ F ≫ π K L = const (stdSimplex.const 1 0 _) := by
  rw [← range_le_joinFiber_iff, ← range_inl, Subcomplex.exists_comp_eq_iff_range_le]

/-- A map to `K ⋆ L` factors through the inclusion of `L` exactly when it lies over the vertex
`1`. -/
lemma exists_comp_inr_eq_iff {F : X ⟶ join K L} :
    (∃ a : X ⟶ L, a ≫ inr K L = F) ↔ F ≫ π K L = const (stdSimplex.const 1 1 _) := by
  rw [← range_le_joinFiber_iff, ← range_inr, Subcomplex.exists_comp_eq_iff_range_le]

/-- If a map over the interval is monic on both ends of a join, it is monic. -/
lemma mono_of_mono_inl_of_mono_inr (a : join X Y ⟶ Z) (p : Z ⟶ Δ[1])
    (hp : a ≫ p = π X Y) (hl : Mono (inl X Y ≫ a)) (hr : Mono (inr X Y ≫ a)) :
    Mono a where
  right_cancellation {T} f g h := by
    have e : f ≫ π X Y = g ≫ π X Y := by rw [← hp, ← Category.assoc, h, Category.assoc]
    refine hom_ext_joinFiber fun i ↦ ?_
    have cancel {D U : SSet.{u}} (ι : D ⟶ T) (k : U ⟶ join X Y) [Mono (k ≫ a)]
        (hf : ∃ f', f' ≫ k = ι ≫ f) (hg : ∃ g', g' ≫ k = ι ≫ g) :
        ι ≫ f = ι ≫ g := by
      obtain ⟨f', hf⟩ := hf
      obtain ⟨g', hg⟩ := hg
      have h' : f' = g' := (cancel_mono (k ≫ a)).1 (by
        rw [← Category.assoc, hf, ← Category.assoc, hg, Category.assoc, h, Category.assoc])
      exact hf.symm.trans (h' ▸ hg)
    fin_cases i
    · exact cancel _ (inl X Y) (exists_comp_inl_eq_iff.2 (by simp))
        (exists_comp_inl_eq_iff.2 (by simp [← e]))
    · exact cancel _ (inr X Y) (exists_comp_inr_eq_iff.2 (by simp))
        (exists_comp_inr_eq_iff.2 (by simp [← e]))
/-- A map to `Δ[0] ⋆ L` over the vertex `0` is constant at the cone point. -/
lemma eq_from_comp_inl {F : X ⟶ join Δ[0] L} (hF : F ≫ π _ _ = const (stdSimplex.const 1 0 _)) :
    F = stdSimplex.isTerminalObj₀.from X ≫ inl _ _ := by
  obtain ⟨a, rfl⟩ := exists_comp_inl_eq_iff.2 hF
  rw [stdSimplex.isTerminalObj₀.hom_ext a]

/-- Maps to `Δ[0] ⋆ L` are equal when they have the same projection to `Δ[1]` and agree on the part
over the vertex `1`. -/
lemma hom_ext_joinFiber_one {F G : X ⟶ join Δ[0] L} (h : F ≫ π _ _ = G ≫ π _ _)
    (h₁ : (joinFiber (F ≫ π _ _) 1).ι ≫ F = (joinFiber (F ≫ π _ _) 1).ι ≫ G) : F = G := by
  refine hom_ext_joinFiber (Fin.forall_fin_two.2 ⟨?_, h₁⟩)
  rw [eq_from_comp_inl (F := (joinFiber (F ≫ π _ _) 0).ι ≫ F) (by simp),
    eq_from_comp_inl (F := (joinFiber (F ≫ π _ _) 0).ι ≫ G) (by rw [Category.assoc, ← h]; simp)]

@[reassoc (attr := simp)]
lemma inl_map (f : K ⟶ K') (g : L ⟶ L') : inl K L ≫ map f g = f ≫ inl K' L' := by
  apply homEquiv.injective
  rw [homEquiv_comp_map, homEquiv_comp, inl, inl, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    JoinData.postcomp_mk]
  refine JoinData.ext (by simp) (fun _ _ _ _ ↦ rfl) (fun n x hx _ ↦ ?_)
  simp at hx

@[reassoc (attr := simp)]
lemma inr_map (f : K ⟶ K') (g : L ⟶ L') : inr K L ≫ map f g = g ≫ inr K' L' := by
  apply homEquiv.injective
  rw [homEquiv_comp_map, homEquiv_comp, inr, inr, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    JoinData.postcomp_mk]
  refine JoinData.ext (by simp) (fun n x hx _ ↦ ?_) (fun _ _ _ _ ↦ rfl)
  simp at hx

/-- Restricting a family of cones along a map of parameter spaces preserves its diagram. -/
lemma inr_comp_eq_of_map_id_comp_eq {f : K ⟶ K'} {a : join K L ⟶ X}
    {b : join K' L ⟶ X} (h : map f (𝟙 L) ≫ b = a) :
    inr K' L ≫ b = inr K L ≫ a := by
  rw [← h, inr_map_assoc, Category.id_comp]

/-- A map of joins over `Δ[1]` is equal to every map with the same restrictions to the two
factors. -/
lemma hom_ext_of_comp_π {F G : join K L ⟶ join K' L'} (hF : F ≫ π K' L' = π K L)
    (hl : inl K L ≫ F = inl K L ≫ G) (hr : inr K L ≫ F = inr K L ≫ G) : F = G := by
  refine hom_ext_joinFiber ?_
  rw [hF]
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_comp_inl_eq_iff.2 (joinFiber_ι_comp (π K L) 0)
    rw [← ha, Category.assoc, hl, Category.assoc]
  · obtain ⟨a, ha⟩ := exists_comp_inr_eq_iff.2 (joinFiber_ι_comp (π K L) 1)
    rw [← ha, Category.assoc, hr, Category.assoc]

/-- A map of joins over `Δ[1]` is the join of two maps. -/
lemma exists_eq_map {F : join K L ⟶ join K' L'} (hF : F ≫ π K' L' = π K L) :
    ∃ (u : K ⟶ K') (v : L ⟶ L'), F = map u v := by
  obtain ⟨u, hu⟩ := exists_comp_inl_eq_iff.2 (by simp [hF] : (inl K L ≫ F) ≫ π K' L' = _)
  obtain ⟨v, hv⟩ := exists_comp_inr_eq_iff.2 (by simp [hF] : (inr K L ≫ F) ≫ π K' L' = _)
  exact ⟨u, v, hom_ext_of_comp_π hF (by simp [hu]) (by simp [hv])⟩

/-- The join of two terminal simplicial sets, such as `Δ[0] ⋆ Δ[0]`, is `Δ[1]`, through the
projection `π K L`. -/
def isoOfIsTerminal (hK : Limits.IsTerminal K) (hL : Limits.IsTerminal L) : join K L ≅ Δ[1] where
  hom := π K L
  inv := homEquiv.symm ⟨𝟙 _, hK.from _, hL.from _⟩
  hom_inv_id := homEquiv.injective (by
    rw [homEquiv_comp, Equiv.apply_symm_apply, homEquiv_id]
    -- Simplices of a terminal simplicial set are unique, being maps from standard simplices.
    exact JoinData.ext (by simp) (fun _ _ _ _ ↦ yonedaEquiv.symm.injective (hK.hom_ext _ _))
      (fun _ _ _ _ ↦ yonedaEquiv.symm.injective (hL.hom_ext _ _)))
  inv_hom_id := by rw [← homEquiv_p, Equiv.apply_symm_apply]

@[simp]
lemma isoOfIsTerminal_hom (hK : Limits.IsTerminal K) (hL : Limits.IsTerminal L) :
    (isoOfIsTerminal hK hL).hom = π K L :=
  (rfl)

/-- When `L` is empty, the whole join `K ⋆ L` lies over the vertex `0`: a vertex over `1` would
be a vertex of `L`. -/
lemma joinFiber_univ_p_zero_eq_top (hL : ¬ L.Nonempty) : joinFiber (univ K L).p 0 = ⊤ := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ n
  simp only [Subfunctor.top_obj, Set.mem_univ, iff_true, mem_joinFiber_iff, univ_p]
  intro j
  by_contra h
  exact hL ⟨(univ K L).right.app _
    ⟨_, vertex_mem_joinFiber (univ K L).p 1 x j
      (by rw [univ_p]; exact Fin.eq_one_of_ne_zero _ h)⟩⟩

/-- When `K` is empty, the whole join `K ⋆ L` lies over the vertex `1`: a vertex over `0` would
be a vertex of `K`. -/
lemma joinFiber_univ_p_one_eq_top (hK : ¬ K.Nonempty) : joinFiber (univ K L).p 1 = ⊤ := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ n
  simp only [Subfunctor.top_obj, Set.mem_univ, iff_true, mem_joinFiber_iff, univ_p]
  intro j
  by_contra h
  exact hK ⟨(univ K L).left.app _
    ⟨_, vertex_mem_joinFiber (univ K L).p 0 x j
      (by rw [univ_p]; exact by_contra fun h' ↦ h (Fin.eq_one_of_ne_zero _ h'))⟩⟩

/-- When `L` is empty, the inclusion `K ⟶ K ⋆ L` is an isomorphism. -/
lemma isIso_inl (hL : ¬ L.Nonempty) : IsIso (inl K L) := by
  rw [← joinFiberZeroIso_inv_ι]
  have : IsIso (joinFiber (univ K L).p 0).ι := by
    rw [joinFiber_univ_p_zero_eq_top hL]
    infer_instance
  infer_instance

/-- When `K` is empty, the inclusion `L ⟶ K ⋆ L` is an isomorphism. -/
lemma isIso_inr (hK : ¬ K.Nonempty) : IsIso (inr K L) := by
  rw [← joinFiberOneIso_inv_ι]
  have : IsIso (joinFiber (univ K L).p 1).ι := by
    rw [joinFiber_univ_p_one_eq_top hK]
    infer_instance
  infer_instance

/-- The edge of the join `K ⋆ L` from a vertex `x` of `K` to a vertex `y` of `L`: the join data on
`Δ[1]` splitting its vertices as `{0}` and `{1}`, with the constant maps at `x` and `y`. -/
def edgeMk (x : K _⦋0⦌) (y : L _⦋0⦌) : (join K L).Edge ((inl K L).app _ x) ((inr K L).app _ y) :=
  Edge.mk (objEquiv.symm ⟨𝟙 Δ[1], const x, const y⟩)
    (objEquiv.injective (by
      rw [SimplicialObject.δ, objEquiv_map, inl, homEquiv_symm_app]
      refine JoinData.ext ?_ (fun _ _ _ _ ↦ ?_) (fun _ _ _ hz ↦ by simp at hz)
      · -- Both maps `Δ[0] ⟶ Δ[1]` pick the vertex `0`.
        apply yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun j ↦ ?_
        fin_cases j
        rfl
      · -- Both sides are images of `x` under maps to `⦋0⦌`, which are unique.
        exact congrArg (fun f ↦ K.map f x) (Subsingleton.elim _ _)))
    (objEquiv.injective (by
      rw [SimplicialObject.δ, objEquiv_map, inr, homEquiv_symm_app]
      refine JoinData.ext ?_ (fun _ _ _ hz ↦ by simp at hz) (fun _ _ _ _ ↦ ?_)
      · -- Both maps `Δ[0] ⟶ Δ[1]` pick the vertex `1`.
        apply yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun j ↦ ?_
        fin_cases j
        rfl
      · -- Both sides are images of `y` under maps to `⦋0⦌`, which are unique.
        exact congrArg (fun f ↦ L.map f y) (Subsingleton.elim _ _)))

/-- The join data of the edge `edgeMk x y` on `Δ[1]`. -/
@[simp]
lemma objEquiv_edgeMk_edge (x : K _⦋0⦌) (y : L _⦋0⦌) :
    objEquiv (edgeMk x y).edge = ⟨𝟙 Δ[1], const x, const y⟩ :=
  (rfl)

/-- An edge of the join `K ⋆ L` whose target lies over the vertex `0` lies over `0`, since the
projection to `Δ[1]` is monotone along the edge. -/
lemma edge_mem_joinFiber_zero {v w : (join K L) _⦋0⦌} (e : (join K L).Edge v w)
    (hw : w ∈ (joinFiber (univ K L).p 0).obj _) :
    e.edge ∈ (joinFiber (univ K L).p 0).obj _ := by
  rw [univ_p, mem_joinFiber_iff] at hw ⊢
  -- The target of the edge is its face opposite to the vertex `0`.
  have h1 : (π K L).app (op ⦋1⦌) e.edge 1 = 0 := by
    have h := hw 0
    rw [← e.tgt_eq, δ_naturality_apply, stdSimplex.δ_apply, Fin.succAbove_zero,
      Fin.succ_zero_eq_one] at h
    exact h
  exact fun j ↦ le_antisymm (h1 ▸ stdSimplex.monotone_apply _ (Fin.le_last j)) (Fin.zero_le _)

/-- An edge of the join `K ⋆ L` whose source lies over the vertex `1` lies over `1`, since the
projection to `Δ[1]` is monotone along the edge. -/
lemma edge_mem_joinFiber_one {v w : (join K L) _⦋0⦌} (e : (join K L).Edge v w)
    (hv : v ∈ (joinFiber (univ K L).p 1).obj _) :
    e.edge ∈ (joinFiber (univ K L).p 1).obj _ := by
  rw [univ_p, mem_joinFiber_iff] at hv ⊢
  -- The source of the edge is its face opposite to the vertex `1`.
  have h0 : (π K L).app (op ⦋1⦌) e.edge 0 = 1 := by
    have h := hv 0
    rw [← e.src_eq, δ_naturality_apply, stdSimplex.δ_apply,
      Fin.succAbove_ne_zero_zero one_ne_zero] at h
    exact h
  exact fun j ↦ le_antisymm (Fin.le_last _) (h0 ▸ stdSimplex.monotone_apply _ (Fin.zero_le j))

/-- The map from a standard simplex given by the join data of a simplex `s` of the join is the map
`yonedaEquiv.symm s` corresponding to `s`. -/
@[simp]
lemma homEquiv_symm_objEquiv {n : SimplexCategory} (s : (join K L).obj (op n)) :
    homEquiv.symm (objEquiv s) = yonedaEquiv.symm s :=
  (Equiv.symm_apply_eq _).2
    ((univ_precomp_yonedaEquiv_symm s).symm.trans (homEquiv_apply _).symm)

/-- A simplex `t` of `K ⋆ L` none of whose vertices lies over `0` comes from `L`. -/
lemma exists_eq_comp_inr {m : ℕ} (t : Δ[m] ⟶ join K L) (h : yonedaEquiv (homEquiv t).p 0 ≠ 0) :
    ∃ l : Δ[m] ⟶ L, t = l ≫ inr K L := by
  obtain ⟨l, hl⟩ := exists_comp_inr_eq_iff.2 (by
    rw [← homEquiv_p]
    exact stdSimplex.eq_const_of_yonedaEquiv_zero_eq_last (Fin.eq_one_of_ne_zero _ h))
  exact ⟨l, hl.symm⟩

/-- A simplex of `K ⋆ L` with join data `e` whose vertex `0` lies over `0` is the image, under
`g ⋆ L`, of the simplex of `Δ[m] ⋆ L` with the same splitting and the same part in `L`, where
`g : Δ[m] ⟶ K` extends the part of `e` in `K` along the retraction `joinFiberZeroRetraction`. -/
lemma homEquiv_symm_eq_comp_map {m : ℕ} (e : JoinData Δ[m] K L) (h : yonedaEquiv e.p 0 = 0) :
    homEquiv.symm e = homEquiv.symm ⟨e.p, (joinFiber e.p 0).ι, e.right⟩ ≫
      map (joinFiberZeroRetraction e.p h ≫ e.left) (𝟙 L) := by
  apply homEquiv.injective
  rw [homEquiv_comp_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine JoinData.ext (by simp) (fun n x hx hx' ↦ ?_) (fun n x hx hx' ↦ ?_)
  · induction n using Opposite.rec with | op n
    induction n using SimplexCategory.rec with | _ n
    rw [JoinData.postcomp_left_app]
    simp [joinFiberZeroRetraction_app_of_mem _ _ x hx]
  · simp

/-- Every simplex of `K ⋆ L` either comes from `L`, or is the image of a simplex of `Δ[m] ⋆ L`
under `g ⋆ L` for a simplex `g : Δ[m] ⟶ K`. -/
lemma exists_eq_comp_inr_or_exists_eq_comp_map {m : ℕ} (s : Δ[m] ⟶ join K L) :
    (∃ l : Δ[m] ⟶ L, s = l ≫ inr K L) ∨
      ∃ (t : Δ[m] ⟶ join Δ[m] L) (g : Δ[m] ⟶ K), s = t ≫ map g (𝟙 L) := by
  by_cases h : yonedaEquiv (homEquiv s).p 0 = 0
  · refine Or.inr ⟨homEquiv.symm ⟨_, (joinFiber _ 0).ι, (homEquiv s).right⟩,
      joinFiberZeroRetraction _ h ≫ (homEquiv s).left, ?_⟩
    rw [← homEquiv_symm_eq_comp_map _ h, Equiv.symm_apply_apply]
  · exact Or.inl (exists_eq_comp_inr s h)

/-- The join data of the image of a simplex `s` under `f ⋆ g` is the composition of the join data
of `s` with `f` and `g`. -/
@[simp]
lemma objEquiv_map_app (f : K ⟶ K') (g : L ⟶ L') {n : SimplexCategory}
    (s : (join K L).obj (op n)) :
    objEquiv ((map f g).app _ s) = (objEquiv s).postcomp f g := by
  rw [map, homEquiv_symm_app, Equiv.apply_symm_apply, JoinData.precomp_postcomp,
    univ_precomp_yonedaEquiv_symm]

/-- A simplex of `K ⋆ L` lies in the image of `A ⋆ L` for a subcomplex `A` of `K` exactly when its
part in `K` lies in `A`. -/
lemma mem_range_map_ι_id_iff (A : K.Subcomplex) {n : SimplexCategory} (s : (join K L).obj (op n)) :
    s ∈ (Subcomplex.range (map A.ι (𝟙 L))).obj _ ↔
      ∀ (k : SimplexCategoryᵒᵖ) (x : (stdSimplex.obj n).obj k)
        (hx : x ∈ (joinFiber (objEquiv s).p 0).obj k),
          (objEquiv s).left.app k ⟨x, hx⟩ ∈ A.obj k := by
  refine ⟨?_, fun h ↦ ⟨objEquiv.symm ⟨(objEquiv s).p, Subcomplex.lift (objEquiv s).left ?_,
    (objEquiv s).right⟩, objEquiv.injective ?_⟩⟩
  · rintro ⟨t, rfl⟩ k x hx
    have hx' : x ∈ (joinFiber ((objEquiv t).postcomp A.ι (𝟙 L)).p 0).obj k := by
      rwa [← objEquiv_map_app]
    rw [JoinData.congr_left_app (objEquiv_map_app A.ι (𝟙 L) t) x hx hx',
      JoinData.postcomp_left_app]
    exact Subtype.property _
  · rintro k _ ⟨y, rfl⟩
    exact h k y.val y.property
  · rw [objEquiv_map_app, Equiv.apply_symm_apply, JoinData.postcomp_mk]
    -- `Subcomplex.lift (objEquiv s).left _ ≫ A.ι` is `(objEquiv s).left` by definition, since
    -- `Subcomplex.lift` only restricts the codomain.
    exact JoinData.ext rfl (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

/-- A simplex of `K ⋆ L` lies in the image of `K ⋆ B` for a subcomplex `B` of `L` exactly when its
part in `L` lies in `B`. -/
lemma mem_range_map_id_ι_iff (B : L.Subcomplex) {n : SimplexCategory} (s : (join K L).obj (op n)) :
    s ∈ (Subcomplex.range (map (𝟙 K) B.ι)).obj _ ↔
      ∀ (k : SimplexCategoryᵒᵖ) (x : (stdSimplex.obj n).obj k)
        (hx : x ∈ (joinFiber (objEquiv s).p 1).obj k),
          (objEquiv s).right.app k ⟨x, hx⟩ ∈ B.obj k := by
  refine ⟨?_, fun h ↦ ⟨objEquiv.symm ⟨(objEquiv s).p, (objEquiv s).left,
    Subcomplex.lift (objEquiv s).right ?_⟩, objEquiv.injective ?_⟩⟩
  · rintro ⟨t, rfl⟩ k x hx
    have hx' : x ∈ (joinFiber ((objEquiv t).postcomp (𝟙 K) B.ι).p 1).obj k := by
      rwa [← objEquiv_map_app]
    rw [JoinData.congr_right_app (objEquiv_map_app (𝟙 K) B.ι t) x hx hx',
      JoinData.postcomp_right_app]
    exact Subtype.property _
  · rintro k _ ⟨y, rfl⟩
    exact h k y.val y.property
  · rw [objEquiv_map_app, Equiv.apply_symm_apply, JoinData.postcomp_mk]
    -- `Subcomplex.lift (objEquiv s).right _ ≫ B.ι` is `(objEquiv s).right` by definition, since
    -- `Subcomplex.lift` only restricts the codomain.
    exact JoinData.ext rfl (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

end join

namespace Subcomplex

variable (A : K.Subcomplex) (B : L.Subcomplex)

/-- For subcomplexes `A` of `K` and `B` of `L`, the subcomplex `(A ⋆ L) ∪ (K ⋆ B)` of `K ⋆ L`: the
domain of the pushout-join of the inclusions of `A` and `B`. -/
def unionJoin : (join K L).Subcomplex :=
  range (join.map A.ι (𝟙 L)) ⊔ range (join.map (𝟙 K) B.ι)

/-- `(A ⋆ L) ∪ (K ⋆ B)` is the union of the images of `A ⋆ L` and `K ⋆ B` in `K ⋆ L`. -/
lemma unionJoin_def :
    A.unionJoin B = range (join.map A.ι (𝟙 L)) ⊔ range (join.map (𝟙 K) B.ι) := (rfl)

/-- The image of `A ⋆ L` in `K ⋆ L` is contained in `(A ⋆ L) ∪ (K ⋆ B)`. -/
lemma range_join_map_ι_id_le_unionJoin : range (join.map A.ι (𝟙 L)) ≤ A.unionJoin B :=
  le_sup_left

/-- The image of `K ⋆ B` in `K ⋆ L` is contained in `(A ⋆ L) ∪ (K ⋆ B)`. -/
lemma range_join_map_id_ι_le_unionJoin : range (join.map (𝟙 K) B.ι) ≤ A.unionJoin B :=
  le_sup_right

/-- `(A ⋆ L) ∪ (K ⋆ B)` is contained in a subcomplex `Z` of `K ⋆ L` exactly when the images of
`A ⋆ L` and `K ⋆ B` are. -/
lemma unionJoin_le_iff {Z : (join K L).Subcomplex} :
    A.unionJoin B ≤ Z ↔ range (join.map A.ι (𝟙 L)) ≤ Z ∧ range (join.map (𝟙 K) B.ι) ≤ Z :=
  sup_le_iff

/-- A simplex of `K ⋆ L` lies in `(A ⋆ L) ∪ (K ⋆ B)` exactly when its part in `K` lies in `A` or its
part in `L` lies in `B`. -/
lemma mem_unionJoin_iff {n : SimplexCategory} (s : (join K L).obj (op n)) :
    s ∈ (A.unionJoin B).obj _ ↔
      (∀ (k : SimplexCategoryᵒᵖ) (x : (stdSimplex.obj n).obj k)
        (hx : x ∈ (joinFiber (join.objEquiv s).p 0).obj k),
          (join.objEquiv s).left.app k ⟨x, hx⟩ ∈ A.obj k) ∨
      ∀ (k : SimplexCategoryᵒᵖ) (x : (stdSimplex.obj n).obj k)
        (hx : x ∈ (joinFiber (join.objEquiv s).p 1).obj k),
          (join.objEquiv s).right.app k ⟨x, hx⟩ ∈ B.obj k := by
  rw [unionJoin, Subfunctor.max_obj, Set.mem_union, join.mem_range_map_ι_id_iff,
    join.mem_range_map_id_ι_iff]

/-- The images of `A ⋆ L` and `K ⋆ B` in `K ⋆ L` meet in the image of `A ⋆ B`. -/
lemma range_join_map_ι_ι :
    range (join.map A.ι B.ι) = range (join.map A.ι (𝟙 L)) ⊓ range (join.map (𝟙 K) B.ι) := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · have h : join.map A.ι B.ι = join.map (𝟙 _) B.ι ≫ join.map A.ι (𝟙 L) := by
      simp [← join.map_comp]
    rw [h]
    exact Subfunctor.range_comp_le _ _
  · have h : join.map A.ι B.ι = join.map A.ι (𝟙 _) ≫ join.map (𝟙 K) B.ι := by
      simp [← join.map_comp]
    rw [h]
    exact Subfunctor.range_comp_le _ _
  rintro ⟨n⟩ s ⟨hA, hB⟩
  induction n using SimplexCategory.rec with | _ n
  rw [join.mem_range_map_ι_id_iff] at hA
  rw [join.mem_range_map_id_ι_iff] at hB
  refine ⟨join.objEquiv.symm ⟨(join.objEquiv s).p, lift (join.objEquiv s).left ?_,
    lift (join.objEquiv s).right ?_⟩, join.objEquiv.injective ?_⟩
  · rintro k _ ⟨y, rfl⟩
    exact hA k y.val y.property
  · rintro k _ ⟨y, rfl⟩
    exact hB k y.val y.property
  · rw [join.objEquiv_map_app, Equiv.apply_symm_apply, JoinData.postcomp_mk]
    -- `lift _ _ ≫ ι` is the original map by definition, since `lift` only restricts the codomain.
    exact JoinData.ext rfl (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

namespace unionJoin

/-- The inclusion `A ⋆ L ⟶ (A ⋆ L) ∪ (K ⋆ B)`. -/
noncomputable def ι₁ : join A L ⟶ A.unionJoin B :=
  lift (join.map A.ι (𝟙 L)) (range_join_map_ι_id_le_unionJoin A B)

/-- The inclusion `K ⋆ B ⟶ (A ⋆ L) ∪ (K ⋆ B)`. -/
noncomputable def ι₂ : join K B ⟶ A.unionJoin B :=
  lift (join.map (𝟙 K) B.ι) (range_join_map_id_ι_le_unionJoin A B)

@[reassoc (attr := simp)]
lemma ι₁_ι : ι₁ A B ≫ (A.unionJoin B).ι = join.map A.ι (𝟙 L) := lift_ι _ _

@[reassoc (attr := simp)]
lemma ι₂_ι : ι₂ A B ≫ (A.unionJoin B).ι = join.map (𝟙 K) B.ι := lift_ι _ _

/-- In the lattice of subcomplexes of `K ⋆ L`, the square formed by the images of `A ⋆ B`,
`A ⋆ L`, `K ⋆ B` and their union `(A ⋆ L) ∪ (K ⋆ B)` is bicartesian. -/
lemma bicartSq : BicartSq (range (join.map A.ι B.ι)) (range (join.map A.ι (𝟙 L)))
    (range (join.map (𝟙 K) B.ι)) (A.unionJoin B) where
  sup_eq := rfl
  inf_eq := (range_join_map_ι_ι A B).symm

/-- **`(A ⋆ L) ∪ (K ⋆ B)` is the pushout of `A ⋆ L` and `K ⋆ B` along `A ⋆ B`.** Hence maps out
of the domain of the pushout-join of the inclusions of `A` and `B` are glued from compatible maps
out of `A ⋆ L` and `K ⋆ B`. -/
lemma isPushout : IsPushout (join.map (𝟙 (A : SSet)) B.ι) (join.map A.ι (𝟙 (B : SSet)))
    (ι₁ A B) (ι₂ A B) := by
  refine (bicartSq A B).isPushout.of_iso' (asIso (toRange _)) (asIso (toRange _))
    (asIso (toRange _)) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals
    rw [← cancel_mono (Subcomplex.ι _)]
    simp [← join.map_comp]

end unionJoin

end Subcomplex

/-- **Joyal**: the join of two quasicategories is a quasicategory. -/
instance join.quasicategory [Quasicategory K] [Quasicategory L] : Quasicategory (join K L) where
  hornFilling' _ _ σ₀ h₀ hₙ := by
    obtain ⟨D, hD⟩ := JoinData.exists_precomp_horn_ι_eq h₀ hₙ (join.homEquiv σ₀)
    refine ⟨join.homEquiv.symm D, join.homEquiv.injective ?_⟩
    rw [join.homEquiv_comp, Equiv.apply_symm_apply, hD]

end SSet
