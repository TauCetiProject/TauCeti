/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
public import TauCeti.CategoryTheory.Functor.Currying

/-!
# The simplicial homotopy of nerves induced by a natural transformation

A natural transformation `η : F ⟶ G` between functors `F G : C ⥤ D` is the same as a functor
`[1] × C ⥤ D` restricting to `F` and `G` on the two ends, namely
`Functor.uncurry.obj (ComposableArrows.mk₁ η)`. Since `Δ[1]` is the nerve of `[1]` and the nerve
preserves products, its nerve is a simplicial homotopy `N C ⊗ Δ[1] ⟶ N D` from `nerveMap F` to
`nerveMap G` (`CategoryTheory.NatTrans.nerveHomotopy`): an `n`-simplex `(x, s)` of the cylinder,
a string `x` of `n` composable arrows of `C` together with a monotone map `s : [n] ⟶ [1]`, goes to
the string of `D` obtained by applying `F` at the positions where `s` is `0` and `G` where it is
`1`, joined by a component of `η`; its `k`-th vertex is `F.obj (x.obj k)` or `G.obj (x.obj k)`
according to `s k` (`CategoryTheory.NatTrans.nerveHomotopy_h_app_obj`). Over a vertex `c` of
`N C`, the homotopy moves along the edge `η.app c`
(`CategoryTheory.NatTrans.nerveHomotopy_h_app_verticalEdge`). The construction is compatible with
whiskering on either side (`CategoryTheory.NatTrans.nerveHomotopy_whiskerRight_h`,
`CategoryTheory.NatTrans.nerveHomotopy_whiskerLeft_h`), and an identity transformation induces the
constant homotopy (`CategoryTheory.NatTrans.nerveHomotopy_id_h`).

Realized, this is the homotopy of classifying spaces induced by a natural transformation.
In particular, the unique arrows out of an initial object contract the nerve to its vertex
(`CategoryTheory.Limits.IsInitial.nerveContraction`).

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, Prop. 2.
* G. Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHÉS 34 (1968), §2.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

universe v u

namespace CategoryTheory.NatTrans

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F G : C ⥤ D}

/-- On a simplex `(x, s)` of `N C ⊗ Δ[1]` with `N C`-coordinate `y` and whose `[1]`-coordinate is
constant at `b`, as on the ends `N C ⊗ {0}` and `N C ⊗ {1}` of the cylinder, the string of `D`
assigned by the homotopy induced by `η` is the image of `y` under the end `F` or `G` at `b`. -/
private lemma prod'_comp_uncurry_mk₁_of_asOrderHom_eq (η : F ⟶ G) {m : SimplexCategoryᵒᵖ}
    (x : (nerve C ⊗ Δ[1] : SSet.{max u v}).obj m) {y : (nerve C).obj m} (b : Fin 2)
    (hx : x.1 = y) (hb : ∀ k, stdSimplex.asOrderHom x.2 k = b) :
    (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ η) = y ⋙ (ComposableArrows.mk₁ η).obj b := by
  rw [stdSimplex.asOrderHom_monotone_functor_eq_const _ b hb, ← hx]
  exact Functor.const_obj_prod'_comp_uncurry_obj _ b x.1

/-- The simplicial homotopy from `nerveMap F` to `nerveMap G` induced by a natural transformation
`η : F ⟶ G`: the nerve of the functor `[1] × C ⥤ D` given by `η`, precomposed with the
identification of `N C ⊗ Δ[1]` with the nerve of `[1] × C`. -/
noncomputable def nerveHomotopy (η : F ⟶ G) : SSet.Homotopy (nerveMap F) (nerveMap G) :=
  SSet.Homotopy.mk'
    { app _ := ↾fun x ↦ (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
        Functor.uncurry.obj (ComposableArrows.mk₁ η)
      naturality _ _ _ := rfl }
    (by
      refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      exact prod'_comp_uncurry_mk₁_of_asOrderHom_eq η _ 0 (ι₀_app_fst x) (ι₀_app_snd_apply x))
    (by
      refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      exact prod'_comp_uncurry_mk₁_of_asOrderHom_eq η _ 1 (ι₁_app_fst x) (ι₁_app_snd_apply x))

/-- The homotopy induced by `η` sends an `n`-simplex `(x, s)` of `N C ⊗ Δ[1]` to the string of
composable arrows of `D` obtained from the string `(s, x)` of `[1] × C` by the functor
`[1] × C ⥤ D` given by `η`. -/
lemma nerveHomotopy_h_app (η : F ⟶ G) {m : SimplexCategoryᵒᵖ}
    (x : (nerve C ⊗ Δ[1] : SSet.{max u v}).obj m) :
    η.nerveHomotopy.h.app m x = (stdSimplex.asOrderHom x.2).monotone.functor.prod' x.1 ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ η) :=
  (rfl)

/-- The `k`-th vertex of the image of an `n`-simplex `(x, s)` of `N C ⊗ Δ[1]` under the homotopy
induced by `η` is `F.obj (x.obj k)` when `s k = 0` and `G.obj (x.obj k)` otherwise. -/
@[simp]
lemma nerveHomotopy_h_app_obj (η : F ⟶ G) {n : ℕ}
    (x : (nerve C ⊗ Δ[1] : SSet.{max u v}) _⦋n⦌) (k : Fin (n + 1)) :
    dsimp% (η.nerveHomotopy.h.app _ x).obj k =
      if x.2 k = 0 then F.obj (x.1.obj k) else G.obj (x.1.obj k) := by
  rw [nerveHomotopy_h_app]
  -- `x.1` is typed as a simplex of the nerve, not as a functor, so `Functor.prod'_obj` does not
  -- rewrite at implicit transparency; evaluate the uncurried functor on objects directly.
  change ((ComposableArrows.mk₁ η).obj (x.2 k)).obj (x.1.obj k) = _
  generalize x.2 k = a
  fin_cases a <;> rfl

/-- Over the vertex of an object `c`, the homotopy induced by `η` moves along the edge `η.app c`:
it sends the vertical edge `{c} × Δ[1]` of the cylinder to the `1`-simplex `η.app c` of `N D`. -/
lemma nerveHomotopy_h_app_verticalEdge (η : F ⟶ G) (c : C) :
    η.nerveHomotopy.h.app _ (verticalEdge (nerveEquiv.symm c)) =
      (nerve.edgeMk (η.app c)).edge := by
  have h₁ : (verticalEdge (X := nerve C) (nerveEquiv.symm c)).1 = ComposableArrows.mk₁ (𝟙 c) :=
    (verticalEdge_fst _).trans (nerve.σ₀_mk₀_eq c)
  have h₂ : (stdSimplex.asOrderHom
      (verticalEdge (X := nerve C) (nerveEquiv.symm c)).2).monotone.functor = 𝟭 (Fin 2) := by
    rw [verticalEdge_snd (X := nerve C) (nerveEquiv.symm c)]
    exact Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [nerveHomotopy_h_app, h₁, h₂, nerve.edgeMk_edge]
  exact ComposableArrows.ext₁ rfl rfl (by simp)

/-! ### Whiskering and identities -/

/-- The homotopy induced by `η` whiskered with a functor `H` out of the target is the homotopy
induced by `η` followed by the nerve of `H`. -/
lemma nerveHomotopy_whiskerRight_h {E : Type u} [Category.{v} E] (η : F ⟶ G) (H : D ⥤ E) :
    (Functor.whiskerRight η H).nerveHomotopy.h = η.nerveHomotopy.h ≫ nerveMap H := by
  have h : Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerRight η H)) =
      Functor.uncurry.obj (ComposableArrows.mk₁ η) ⋙ H := by
    have h₁ : ComposableArrows.mk₁ (Functor.whiskerRight η H) =
        ComposableArrows.mk₁ η ⋙ (Functor.whiskeringRight C D E).obj H :=
      ComposableArrows.ext₁ rfl rfl (by simp)
    rw [h₁]
    exact Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp)
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveHomotopy_h_app, nerveHomotopy_h_app, h]
  -- By definition `nerveMap H` composes a string, which is a functor, with `H`.
  rfl

/-- The homotopy induced by `η` whiskered with a functor `K` into the source is the homotopy
induced by `η` on the cylinder of the nerve of `K`. -/
lemma nerveHomotopy_whiskerLeft_h {B : Type u} [Category.{v} B] (K : B ⥤ C) (η : F ⟶ G) :
    (Functor.whiskerLeft K η).nerveHomotopy.h = nerveMap K ▷ Δ[1] ≫ η.nerveHomotopy.h := by
  have h : Functor.uncurry.obj (ComposableArrows.mk₁ (Functor.whiskerLeft K η)) =
      (𝟭 (Fin 2)).prod K ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η) := by
    have h₁ : ComposableArrows.mk₁ (Functor.whiskerLeft K η) =
        ComposableArrows.mk₁ η ⋙ (Functor.whiskeringLeft B C D).obj K :=
      ComposableArrows.ext₁ rfl rfl (by simp)
    rw [h₁]
    exact Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp)
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveHomotopy_h_app, nerveHomotopy_h_app, h]
  -- By definition `nerveMap K` composes a string, which is a functor, with `K`.
  rfl

/-- The homotopy induced by an identity transformation is constant: it is the projection of the
cylinder followed by the nerve of the functor. -/
lemma nerveHomotopy_id_h (F : C ⥤ D) :
    (𝟙 F : F ⟶ F).nerveHomotopy.h = fst _ _ ≫ nerveMap F := by
  have h : Functor.uncurry.obj (ComposableArrows.mk₁ (𝟙 F)) = Prod.snd (Fin 2) C ⋙ F := by
    have h₁ : ComposableArrows.mk₁ (𝟙 F) = (Functor.const (Fin 2)).obj F :=
      ComposableArrows.ext₁ rfl rfl (by simp)
    rw [h₁]
    exact Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp)
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveHomotopy_h_app, h]
  -- By definition `nerveMap F` composes a string, which is a functor, with `F`.
  rfl

end CategoryTheory.NatTrans

namespace CategoryTheory.Limits.IsInitial

variable {C : Type u} [Category.{v} C] {x : C}

/-- The arrows from an initial object give a simplicial contraction of the nerve. -/
noncomputable def nerveContraction (hx : IsInitial x) :
    SSet.Homotopy (SSet.const (nerveEquiv.symm x)) (𝟙 (nerve C)) :=
  let η : (Functor.const C).obj x ⟶ 𝟭 C :=
    { app := hx.to, naturality _ _ _ := hx.hom_ext _ _ }
  let H := η.nerveHomotopy
  SSet.Homotopy.mk' H.h
    (by simpa only [TauCeti.nerveMap_const, nerve.objEquiv_symm_eq] using H.h₀)
    -- On `Cat.of C`, the identity has underlying functor `𝟭 C`, so its image under
    -- `nerveFunctor` is definitionally `nerveMap (𝟭 C)`, the endpoint of `H`.
    (H.h₁.trans (nerveFunctor.map_id (Cat.of C)))

/-- The contraction replaces precisely the vertices at interval coordinate zero by `x`. -/
@[simp]
lemma nerveContraction_h_app_obj (hx : IsInitial x) {n : ℕ}
    (p : (nerve C ⊗ Δ[1] : SSet.{max u v}) _⦋n⦌) (k : Fin (n + 1)) :
    dsimp% (hx.nerveContraction.h.app _ p).obj k =
      if p.2 k = 0 then x else p.1.obj k := by
  simp only [nerveContraction]
  rw [SSet.Homotopy.mk'_h, NatTrans.nerveHomotopy_h_app_obj, Functor.const_obj_obj,
    Functor.id_obj]

end CategoryTheory.Limits.IsInitial
