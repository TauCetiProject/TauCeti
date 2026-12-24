/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Vertex
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

/-!
# Discrete simplicial sets

The discrete simplicial set on a type `ι` is the constant simplicial set
`(Functor.const SimplexCategoryᵒᵖ).obj ι`: its simplices in every dimension are the elements of
`ι`, and all its faces and degeneracies are identities. It is the free simplicial set on the
vertices `ι`: a map from it to a simplicial set `X` is a family `ι → X _⦋0⦌` of vertices
(`SSet.constHomEquiv`). Its only nondegenerate simplices are its vertices, so it has exactly as
many nondegenerate simplices as `ι` has elements (`SSet.constNEquiv`). Discrete simplicial sets are
therefore the test objects for statements about families of vertices that are phrased in terms of
the number of nondegenerate simplices, such as cardinal filteredness.

## Main declarations

* `SSet.constHomEquiv`: maps from the discrete simplicial set on `ι` are families of vertices.
* `SSet.isIso_constHomEquiv_symm`: a simplicial set whose simplices are all totally degenerate is
  the discrete simplicial set on its vertices.
* `SSet.isIso_of_bijective_app_zero`: a map between such simplicial sets is an isomorphism as soon
  as it is bijective on vertices; subcomplexes and products of such simplicial sets are again such
  (`SSet.Subcomplex.surjective_map_const`, `SSet.surjective_piObj_map_const`).
* `SSet.constNEquiv`: the nondegenerate simplices of the discrete simplicial set on `ι` are the
  elements of `ι`.
* `SSet.kanComplex_const`: discrete simplicial sets are Kan complexes.
* `SSet.toπ₀`: the map from a simplicial set to the discrete simplicial set on its connected
  components.
* `SSet.homConstEquiv`: maps from `X` to the discrete simplicial set on `ι` are functions
  `π₀ X → ι`; they factor uniquely through `SSet.toπ₀`.
* `SSet.Homotopy.eq_of_const`: homotopic maps to a discrete simplicial set are equal.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

variable (ι : Type u) {X : SSet.{u}}

/-- Maps from the discrete simplicial set on `ι` to `X` are families of vertices of `X` indexed by
`ι`; the map attached to a family sends `i` in every dimension to the degenerate simplex on the
vertex at `i`. This is the adjunction between constant presheaves and evaluation at the terminal
object `⦋0⦌` of `SimplexCategory`. -/
noncomputable def constHomEquiv : ((Functor.const SimplexCategoryᵒᵖ).obj ι ⟶ X) ≃ (ι → X _⦋0⦌) :=
  ((constantPresheafAdj (Type u) SimplexCategory.isTerminalZero).homEquiv ι X).trans
    TypeCat.homEquiv

@[simp]
lemma constHomEquiv_apply (f : (Functor.const SimplexCategoryᵒᵖ).obj ι ⟶ X) (i : ι) :
    constHomEquiv ι f i = f.app (op ⦋0⦌) i :=
  (rfl)

/-- The map from the discrete simplicial set given by a family of vertices sends the vertex `i`
to the vertex at `i`. The source of the component is stated as `ι`, its simp-normal form. -/
@[simp]
lemma constHomEquiv_symm_app_zero (x : ι → X _⦋0⦌) (i : ι) :
    ConcreteCategory.hom (X := ι) (Y := X _⦋0⦌) (((constHomEquiv ι).symm x).app (op ⦋0⦌)) i =
      x i :=
  congrFun ((constHomEquiv ι).apply_symm_apply x) i

variable {ι} in
/-- A simplicial set all of whose simplices are totally degenerate is discrete: if every simplex
of `X` is the degenerate simplex at a vertex, then the map from the discrete simplicial set on
`ι` given by a bijection `v : ι → X _⦋0⦌` is an isomorphism. -/
lemma isIso_constHomEquiv_symm {v : ι → X _⦋0⦌} (hv : Function.Bijective v)
    (h : ∀ n : ℕ, Function.Surjective (X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)) :
    IsIso ((constHomEquiv ι).symm v) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨n⟩⟩
  rw [isIso_iff_bijective]
  -- The comparison sends `i` to the totally degenerate simplex at the vertex `v i`.
  have happ (i : ι) : ((constHomEquiv ι).symm v).app (op ⦋n⦌) i =
      X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (v i) := by
    rw [← constHomEquiv_symm_app_zero ι v i]
    exact NatTrans.naturality_apply ((constHomEquiv ι).symm v)
      (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (i : ((Functor.const SimplexCategoryᵒᵖ).obj ι).obj _)
  refine ⟨fun i j hij ↦ hv.1 ?_, fun s ↦ ?_⟩
  · -- Any vertex of the totally degenerate simplex at a vertex is that vertex.
    have h' := congrArg (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)
      ((happ i).symm.trans (hij.trans (happ j)))
    simpa [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) (𝟙 _)] using h'
  · obtain ⟨y, rfl⟩ := h n s
    obtain ⟨i, rfl⟩ := hv.2 y
    exact ⟨i, happ i⟩

/-- A map between simplicial sets all of whose simplices are totally degenerate is an
isomorphism as soon as it is bijective on vertices: both are the discrete simplicial sets on their
vertices (`SSet.isIso_constHomEquiv_symm`). -/
lemma isIso_of_bijective_app_zero {Y : SSet.{u}} (f : X ⟶ Y)
    (hX : ∀ n : ℕ, Function.Surjective (X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op))
    (hY : ∀ n : ℕ, Function.Surjective (Y.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op))
    (hf : Function.Bijective (f.app (op ⦋0⦌))) : IsIso f := by
  have := isIso_constHomEquiv_symm (ι := X _⦋0⦌) (v := id) Function.bijective_id hX
  have := isIso_constHomEquiv_symm (ι := X _⦋0⦌) (v := fun x ↦ f.app (op ⦋0⦌) x) hf hY
  have h : (constHomEquiv _).symm id ≫ f = (constHomEquiv (X _⦋0⦌)).symm (f.app (op ⦋0⦌) ·) :=
    (constHomEquiv _).injective (funext fun i ↦ by simp)
  have : IsIso ((constHomEquiv _).symm id ≫ f) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left ((constHomEquiv _).symm id) f

/-- The simplices of a subcomplex of a simplicial set whose simplices are all totally degenerate
are all totally degenerate. -/
lemma Subcomplex.surjective_map_const {A : X.Subcomplex}
    (hX : ∀ n : ℕ, Function.Surjective (X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)) (n : ℕ) :
    Function.Surjective ((A : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) := by
  intro s
  obtain ⟨v, hv⟩ := hX n s.val
  -- The vertex `v` is a vertex of the simplex `s`, hence a vertex of `A`.
  have hv' : v = X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op s.val := by
    rw [← hv, map_map_const_zero, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  exact ⟨⟨v, hv' ▸ A.map _ s.property⟩, Subtype.ext hv⟩

/-- The simplices of a product of simplicial sets whose simplices are all totally degenerate are
all totally degenerate. -/
lemma surjective_piObj_map_const {J : Type*} (Y : J → SSet.{u}) [Limits.HasProduct Y]
    (hY : ∀ j (n : ℕ), Function.Surjective ((Y j).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op))
    (n : ℕ) :
    Function.Surjective ((∏ᶜ Y).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) := by
  intro s
  refine ⟨(∏ᶜ Y).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op s, yonedaEquiv.symm.injective
    (Limits.Pi.hom_ext _ _ fun j ↦ yonedaEquiv.injective ?_)⟩
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    NatTrans.naturality_apply, NatTrans.naturality_apply]
  -- The projection of `s` is the totally degenerate simplex at its vertex.
  obtain ⟨w, hw⟩ := hY j n ((Limits.Pi.π Y j).app _ s)
  simp only [← hw, map_map_const_zero, SimplexCategory.const_eq_id, op_id,
    Functor.map_id_apply]

/-- Every simplex of positive dimension of a discrete simplicial set is degenerate. -/
@[simp]
lemma const_degenerate_succ (n : ℕ) :
    SSet.degenerate ((Functor.const SimplexCategoryᵒᵖ).obj ι) (n + 1) = Set.univ :=
  -- Faces and degeneracies of a discrete simplicial set are identities, so `i = σ₀ i`.
  Set.eq_univ_of_forall fun i ↦
    σ_mem_degenerate (X := (Functor.const SimplexCategoryᵒᵖ).obj ι) (n := n) 0 i

/-- The nondegenerate simplices of the discrete simplicial set on `ι` are its vertices, the
elements of `ι`. -/
def constNEquiv : SSet.N ((Functor.const SimplexCategoryᵒᵖ).obj ι) ≃ ι where
  toFun s := s.simplex
  invFun i := N.mk (n := 0) i (by simp)
  left_inv s := by
    induction s with | mk n s
    obtain ⟨s, hs⟩ := s
    obtain _ | n := n
    · rfl
    · simp [nonDegenerate, const_degenerate_succ] at hs
  right_inv _ := rfl

/-- Discrete simplicial sets are Kan complexes: the faces of a horn in a discrete simplicial set
are all the same element, which is then a filler. -/
instance kanComplex_const : KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj ι) := by
  rw [KanComplex.iff]
  intro n i f hf
  refine ⟨(yonedaEquiv (n := ⦋n + 1⦌)).symm (yonedaEquiv (f _ (i.succAbove_ne 0)) : ι),
    fun j hj ↦ yonedaEquiv.injective ?_⟩
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  -- The faces of a discrete simplicial set are identities, so faces of simplices are dropped by
  -- `change` here and in the compatibility conditions below.
  change yonedaEquiv (f _ (i.succAbove_ne 0)) = yonedaEquiv (f j hj)
  obtain _ | n := n
  · obtain rfl : j = i.succAbove 0 := by have := i.succAbove_ne 0; omega
    rfl
  · rw [horn.isCompatible_iff] at hf
    rcases lt_trichotomy (i.succAbove 0) j with h | h | h
    · have := congrArg yonedaEquiv (hf _ _ (i.succAbove_ne 0) hj h)
      rwa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at this
    · subst h
      rfl
    · have := congrArg yonedaEquiv (hf _ _ hj (i.succAbove_ne 0) h)
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at this
      exact this.symm

variable (X) in
/-- The map from a simplicial set to the discrete simplicial set on its connected components,
sending a simplex to the component of its vertices. -/
noncomputable def toπ₀ : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (π₀ X) where
  app n := ↾fun σ ↦ π₀.mk (X.map (⦋0⦌.const n.unop 0).op σ)
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ ⟨φ⟩
    ext σ
    -- `change` unfolds the components of `toπ₀` and the identity maps of a discrete simplicial
    -- set. All vertices of `σ` lie in one component, because `Δ[n]` is connected.
    change π₀.mk (X.map (⦋0⦌.const ⦋m⦌ 0).op (X.map φ.op σ)) =
      π₀.mk (X.map (⦋0⦌.const ⦋n⦌ 0).op σ)
    rw [← Functor.map_comp_apply, ← op_comp, ← yonedaEquiv_symm_app_objEquiv_symm,
      ← yonedaEquiv_symm_app_objEquiv_symm, ← mapπ₀_mk, ← mapπ₀_mk]
    exact congrArg _ (Subsingleton.elim _ _)

/-- The map to the discrete simplicial set on the connected components sends a simplex to the
component of its initial vertex. -/
lemma toπ₀_app {n : SimplexCategoryᵒᵖ} (σ : X.obj n) :
    (toπ₀ X).app n σ = π₀.mk (X.map (⦋0⦌.const n.unop 0).op σ) :=
  (rfl)

/-- The map to the discrete simplicial set on the connected components sends a vertex to its
component. -/
@[simp]
lemma toπ₀_app_zero (x : X _⦋0⦌) : dsimp% (toπ₀ X).app _ x = π₀.mk x := by
  rw [toπ₀_app, Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _)]
  simp

variable (X) in
/-- Maps from a simplicial set `X` to the discrete simplicial set on `ι` are functions on the
connected components of `X`: such a map is constant on each component, and the map attached to
a function `π₀ X → ι` factors through `toπ₀ X`. -/
noncomputable def homConstEquiv :
    (X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ι) ≃ (π₀ X → ι) where
  toFun f := π₀.lift (f.app (op ⦋0⦌)) fun x₀ x₁ e ↦
    -- The faces of a discrete simplicial set are identities, so both ends of `e` are sent to
    -- the image of `e` itself.
    calc f.app _ x₀ = f.app _ (X.δ 1 e.edge) := by rw [e.src_eq]
      _ = f.app _ (X.δ 0 e.edge) :=
          (NatTrans.naturality_apply f (SimplexCategory.δ 1).op e.edge).trans
            (NatTrans.naturality_apply f (SimplexCategory.δ 0).op e.edge).symm
      _ = f.app _ x₁ := by rw [e.tgt_eq]
  invFun g := toπ₀ X ≫ (Functor.const _).map (↾g)
  left_inv f := by
    ext n σ
    exact NatTrans.naturality_apply f (⦋0⦌.const n.unop 0).op σ
  right_inv g := funext (π₀.rec fun x ↦ by simp)

/-- The function on connected components attached to a map to a discrete simplicial set takes the
component of a vertex to the image of that vertex. -/
@[simp]
lemma homConstEquiv_apply_mk (f : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ι) (x : X _⦋0⦌) :
    homConstEquiv ι X f (π₀.mk x) = f.app _ x :=
  (rfl)

/-- The bijection `SSet.homConstEquiv` is natural in the simplicial set: precomposition with
`f : X ⟶ Y` corresponds to precomposition with the map induced by `f` on connected components. -/
lemma homConstEquiv_comp {Y : SSet.{u}} (f : X ⟶ Y)
    (g : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ι) :
    homConstEquiv ι X (f ≫ g) = homConstEquiv ι Y g ∘ mapπ₀ f :=
  funext (π₀.rec fun x ↦ by simp [mapπ₀_mk])

variable {ι} in
/-- Homotopic maps to a discrete simplicial set are equal. -/
lemma Homotopy.eq_of_const {f g : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ι}
    (H : Homotopy f g) : f = g := by
  refine (homConstEquiv ι X).injective (funext (π₀.rec fun x ↦ ?_))
  rw [homConstEquiv_apply_mk, homConstEquiv_apply_mk]
  -- The homotopy gives an edge from `f x` to `g x`, and both faces of an edge of a discrete
  -- simplicial set are the edge itself.
  have e := Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x
  exact e.src_eq.symm.trans e.tgt_eq

/-- The map attached to a function on connected components is its composite with `toπ₀ X`. -/
lemma homConstEquiv_symm_apply (g : π₀ X → ι) :
    (homConstEquiv ι X).symm g = toπ₀ X ≫ (Functor.const _).map (↾g) :=
  (rfl)

/-- Every map from `X` to a discrete simplicial set factors through `toπ₀ X`. -/
@[reassoc (attr := simp)]
lemma toπ₀_comp_homConstEquiv (f : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ι) :
    toπ₀ X ≫ (Functor.const _).map (↾(homConstEquiv ι X f)) = f := by
  rw [← homConstEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Factorizations through `toπ₀ X` are unique. -/
lemma eq_of_toπ₀_comp_eq {g g' : π₀ X → ι}
    (h : toπ₀ X ≫ (Functor.const _).map (↾g) = toπ₀ X ≫ (Functor.const _).map (↾g')) :
    g = g' :=
  (homConstEquiv ι X).symm.injective (by rwa [homConstEquiv_symm_apply, homConstEquiv_symm_apply])

end SSet
