/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Components of simplicial homotopies

A simplicial homotopy `H` from `f` to `g`, for maps `f g : X ⟶ Y`, has a component at every vertex
`x` of `X`: the edge `f x ⟶ g x` of `Y` along which `H` moves `x`. In the homotopy category of `Y`
the components are natural in the edges of `X`. Homotopies also induce homotopies of the maps of
functor simplicial sets given by postcomposition and precomposition, with components at constant
functors described here.

## Main definitions and results

* `SSet.Homotopy.component H x`: the component of a homotopy at a vertex.
* `SSet.Homotopy.homMk_map_comp_homMk_component`,
  `SSet.Homotopy.mapHomotopyCategory_map_comp_homMk_component`: naturality of the components in the
  homotopy category, for edges and for arbitrary morphisms.
* `SSet.Homotopy.ihomMap K H`: the induced homotopy from `(ihom K).map f` to `(ihom K).map g`.
* `SSet.Homotopy.preApp H Z`: the induced homotopy from `(pre f).app Z` to `(pre g).app Z`.
* `SSet.evHomotopy S`: the tautological homotopy between the two evaluations `Fun(Δ[1], S) ⟶ S`.

## References

* J. Lurie, *Kerodon*, §1.5.1 (natural transformations of functors of `∞`-categories).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet.Homotopy

variable {W X Y Z : SSet.{u}} {f g : X ⟶ Y}

/-- The component at a vertex `x` of a homotopy from `f` to `g`: the edge of `Y` from `f x` to `g x`
which is the image of `{x} × Δ[1]`. -/
noncomputable def component (H : SSet.Homotopy f g) (x : X _⦋0⦌) : Edge (f.app _ x) (g.app _ x) :=
  Edge.mk (H.h.app _ (verticalEdge x))
    (by rw [← δ_naturality_apply, δ_one_verticalEdge, ← NatTrans.comp_app_apply, H.h₀])
    (by rw [← δ_naturality_apply, δ_zero_verticalEdge, ← NatTrans.comp_app_apply, H.h₁])

/-- The `1`-simplex underlying a component is the image of the vertical edge of the cylinder. -/
@[simp]
lemma component_edge (H : SSet.Homotopy f g) (x : X _⦋0⦌) :
    (H.component x).edge = H.h.app _ (verticalEdge x) :=
  (rfl)

/-- The component at `x` of a homotopy restricted along `e : W ⟶ X` is its component at `e x`. -/
lemma component_precomp_edge (H : SSet.Homotopy f g) (e : W ⟶ X) (w : W _⦋0⦌) :
    ((H.precomp e).component w).edge = (H.component (e.app _ w)).edge := by
  rw [component_edge, component_edge, precomp_h, NatTrans.comp_app_apply,
    whiskerRight_app_verticalEdge]

/-- The components of a homotopy composed with `e : Y ⟶ Z` are the images of its components. -/
lemma component_postcomp_edge (H : SSet.Homotopy f g) (e : Y ⟶ Z) (x : X _⦋0⦌) :
    ((H.postcomp e).component x).edge = ((H.component x).map e).edge := by
  rw [component_edge, postcomp_h, NatTrans.comp_app_apply, Edge.map_edge, component_edge]

open HomotopyCategory in
/-- **Naturality of the components of a homotopy.** For a homotopy `H` from `f` to `g` and an edge
`e : x ⟶ x'`, the square formed by `f e`, `g e` and the components of `H` at `x` and `x'` commutes
in the homotopy category. -/
theorem homMk_map_comp_homMk_component (H : SSet.Homotopy f g) {x x' : X _⦋0⦌} (e : Edge x x') :
    homMk (e.map f) ≫ homMk (H.component x') = homMk (H.component x) ≫ homMk (e.map g) := by
  -- The edge `0 ⟶ 1` of the interval; the square is the image of `e × v` in the cylinder.
  let v : Edge (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (stdSimplex.edge 1 0 1 (by decide))
      (stdSimplex.obj₀Equiv.injective (stdSimplex.edge_apply_zero.{u} 1 0 1 (by decide)))
      (stdSimplex.obj₀Equiv.injective (stdSimplex.edge_apply_one.{u} 1 0 1 (by decide)))
  have hf : H.h.app _ (e.edge, (Edge.id (stdSimplex.obj₀Equiv.symm 0)).edge) = f.app _ e.edge := by
    conv_rhs => rw [← H.h₀]
    exact congrArg (H.h.app _) (lift_id_const_app_one _ e.edge).symm
  have hg : H.h.app _ (e.edge, (Edge.id (stdSimplex.obj₀Equiv.symm 1)).edge) = g.app _ e.edge := by
    conv_rhs => rw [← H.h₁]
    exact congrArg (H.h.app _) (lift_id_const_app_one _ e.edge).symm
  have hv (w : X _⦋0⦌) : verticalEdge w = ((Edge.id w).edge, v.edge) :=
    Prod.ext (verticalEdge_fst w) (verticalEdge_snd w)
  -- The common diagonal of the two triangles of the square.
  let d : Edge (f.app _ x) (g.app _ x') := Edge.mk (H.h.app _ (e.edge, v.edge))
    (by
      conv_rhs => rw [← H.h₀]
      exact (δ_naturality_apply H.h 1 _).symm.trans (congrArg (H.h.app _)
        ((Prod.ext e.src_eq v.src_eq).trans (lift_id_const_app_zero _ x).symm)))
    (by
      conv_rhs => rw [← H.h₁]
      exact (δ_naturality_apply H.h 0 _).symm.trans (congrArg (H.h.app _)
        ((Prod.ext e.tgt_eq v.tgt_eq).trans (lift_id_const_app_zero _ x').symm)))
  have key (s : X _⦋2⦌) (t : Δ[1] _⦋2⦌) (i : Fin 3) :
      Y.δ i (H.h.app _ (s, t)) = H.h.app _ (X.δ i s, Δ[1].δ i t) :=
    (δ_naturality_apply H.h i ((s, t) : (X ⊗ Δ[1] : SSet.{u}) _⦋2⦌)).symm
  -- The long edge of both triangles is the diagonal `d`, by definition of `d`.
  have c₁ : Edge.CompStruct (e.map f) (H.component x') d :=
    .mk (H.h.app _ ((Edge.CompStruct.compId e).simplex, (Edge.CompStruct.idComp v).simplex))
      ((key _ _ _).trans (by rw [Edge.CompStruct.d₂, Edge.CompStruct.d₂, hf, Edge.map_edge]))
      ((key _ _ _).trans (by
        rw [Edge.CompStruct.d₀, Edge.CompStruct.d₀, component_edge, hv]))
      ((key _ _ _).trans (by rw [Edge.CompStruct.d₁, Edge.CompStruct.d₁]; rfl))
  have c₂ : Edge.CompStruct (H.component x) (e.map g) d :=
    .mk (H.h.app _ ((Edge.CompStruct.idComp e).simplex, (Edge.CompStruct.compId v).simplex))
      ((key _ _ _).trans (by
        rw [Edge.CompStruct.d₂, Edge.CompStruct.d₂, component_edge, hv]))
      ((key _ _ _).trans (by rw [Edge.CompStruct.d₀, Edge.CompStruct.d₀, hg, Edge.map_edge]))
      ((key _ _ _).trans (by rw [Edge.CompStruct.d₁, Edge.CompStruct.d₁]; rfl))
  exact (homMk_comp_homMk c₁).trans (homMk_comp_homMk c₂).symm

open HomotopyCategory in
/-- **Naturality of the components of a homotopy**, for arbitrary morphisms of the homotopy
category: a homotopy from `f` to `g` gives a natural transformation between the functors of homotopy
categories induced by `f` and `g`. -/
theorem mapHomotopyCategory_map_comp_homMk_component (H : SSet.Homotopy f g) {x x' : X _⦋0⦌}
    (θ : mk x ⟶ mk x') :
    (mapHomotopyCategory f).map θ ≫ homMk (H.component x') =
      homMk (H.component x) ≫ (mapHomotopyCategory g).map θ := by
  let c (a : X.HomotopyCategory) : (mapHomotopyCategory f).obj a ⟶ (mapHomotopyCategory g).obj a :=
    homMk (H.component (objEquiv a))
  exact hom_rec (motive := fun {a b} θ ↦
    (mapHomotopyCategory f).map θ ≫ c b = c a ≫ (mapHomotopyCategory g).map θ)
    (fun e ↦ H.homMk_map_comp_homMk_component e)
    (fun φ ψ hφ hψ ↦ by
      rw [Functor.map_comp, Category.assoc, hψ, reassoc_of% hφ, Functor.map_comp]) θ

/-- The homotopy between the maps `(ihom K).map f` and `(ihom K).map g` of functor simplicial sets
induced by a homotopy from `f` to `g`. -/
noncomputable def ihomMap (K : SSet.{u}) (H : SSet.Homotopy f g) :
    SSet.Homotopy ((ihom K).map f) ((ihom K).map g) :=
  .mk' (H.precomp ((ihom.ev K).app X)).curry.h
    (by rw [(H.precomp ((ihom.ev K).app X)).curry.h₀, curry_natural_right, ← uncurry_id_eq_ev,
      curry_uncurry, Category.id_comp])
    (by rw [(H.precomp ((ihom.ev K).app X)).curry.h₁, curry_natural_right, ← uncurry_id_eq_ev,
      curry_uncurry, Category.id_comp])

/-- The map underlying `H.ihomMap K` evaluates at a point of `K` and then applies `H`. -/
@[simp]
lemma ihomMap_h (K : SSet.{u}) (H : SSet.Homotopy f g) :
    (H.ihomMap K).h = MonoidalClosed.curry ((α_ _ _ _).inv ≫ (ihom.ev K).app X ▷ Δ[1] ≫ H.h) := by
  rw [ihomMap, mk'_h, curry_h, precomp_h]

private lemma constMaps_whiskerRight_curry (K : SSet.{u}) (h : X ⊗ Δ[1] ⟶ Y) :
    constMaps K X ▷ Δ[1] ≫
      MonoidalClosed.curry ((α_ _ _ _).inv ≫ (ihom.ev K).app X ▷ Δ[1] ≫ h) =
      h ≫ constMaps K Y := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← uncurry_eq, uncurry_constMaps, uncurry_natural_left,
    uncurry_constMaps, whiskerLeft_snd, ← Category.assoc]
  -- Both sides precompose `h` with the projection `K ⊗ (X ⊗ Δ[1]) ⟶ X ⊗ Δ[1]`.
  have hα : (α_ K X Δ[1]).inv ≫ snd K X ▷ Δ[1] = snd K (X ⊗ Δ[1]) := by ext : 1 <;> simp
  rw [hα]

/-- The component of the homotopy `H.ihomMap K` at the constant functor at `x` is the constant edge
at the component of `H` at `x`. -/
lemma component_ihomMap_constMaps_edge (K : SSet.{u}) (H : SSet.Homotopy f g) (x : X _⦋0⦌) :
    ((H.ihomMap K).component ((constMaps K X).app _ x)).edge =
      ((H.component x).map (constMaps K Y)).edge := by
  have h : constMaps K X ▷ Δ[1] ≫ (H.ihomMap K).h = H.h ≫ constMaps K Y := by
    rw [ihomMap_h, constMaps_whiskerRight_curry]
  rw [← component_precomp_edge, ← component_postcomp_edge, component_edge, component_edge,
    precomp_h, postcomp_h, h]

/-- The map underlying `SSet.Homotopy.preApp`, on the functors out of the target of a map `h` out of
a cylinder. -/
private noncomputable def preAppMap (h : X ⊗ Δ[1] ⟶ Y) (Z : SSet.{u}) :
    (ihom Y).obj Z ⊗ Δ[1] ⟶ (ihom X).obj Z :=
  MonoidalClosed.curry
    (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) ≫ (ihom.ev Y).app Z)

private lemma lift_const_preAppMap (h : X ⊗ Δ[1] ⟶ Y) (Z : SSet.{u}) (i : Δ[1] _⦋0⦌) :
    lift (𝟙 _) (const i) ≫ preAppMap h Z = (pre (lift (𝟙 X) (const i) ≫ h)).app Z := by
  have hi : X ◁ lift (𝟙 ((ihom Y).obj Z)) (const i) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
      fst _ _ ≫ lift (𝟙 X) (const i) := by
    ext : 1 <;> simp
  apply uncurry_injective
  rw [preAppMap, uncurry_natural_left, uncurry_curry, uncurry_pre, comp_lift_assoc,
    reassoc_of% hi]
  -- Both sides evaluate at the same pair: the second components are the projection to `Y ⟹ Z`.
  have hw : lift (fst _ _ ≫ lift (𝟙 X) (const i) ≫ h)
      (X ◁ lift (𝟙 ((ihom Y).obj Z)) (const i) ≫ snd _ _ ≫ fst _ _) =
        (lift (𝟙 X) (const i) ≫ h) ▷ (ihom Y).obj Z := by
    ext : 1 <;> simp
  rw [hw]

/-- The homotopy between the precomposition maps `(pre f).app Z` and `(pre g).app Z` of functor
simplicial sets induced by a homotopy from `f` to `g`. -/
noncomputable def preApp (H : SSet.Homotopy f g) (Z : SSet.{u}) :
    SSet.Homotopy ((pre f).app Z) ((pre g).app Z) :=
  .mk' (preAppMap H.h Z)
    ((lift_const_preAppMap H.h Z _).trans (congrArg (fun k ↦ (pre k).app Z) H.h₀))
    ((lift_const_preAppMap H.h Z _).trans (congrArg (fun k ↦ (pre k).app Z) H.h₁))

/-- The map underlying `H.preApp Z` evaluates a functor out of `Y` at the values of `H`. -/
@[simp]
lemma preApp_h (H : SSet.Homotopy f g) (Z : SSet.{u}) :
    (H.preApp Z).h = MonoidalClosed.curry
      (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H.h) (snd _ _ ≫ fst _ _) ≫
        (ihom.ev Y).app Z) := by
  rw [preApp]
  exact mk'_h (preAppMap H.h Z) _ _

private lemma constMaps_whiskerRight_preAppMap (h : X ⊗ Δ[1] ⟶ Y) (Z : SSet.{u}) :
    constMaps Y Z ▷ Δ[1] ≫ preAppMap h Z = fst _ _ ≫ constMaps X Z := by
  have h' : X ◁ constMaps Y Z ▷ Δ[1] ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) ≫ Y ◁ constMaps Y Z := by
    ext : 1
    · simp [comp_lift_assoc]
    · simp
  apply uncurry_injective
  rw [preAppMap, uncurry_natural_left, uncurry_natural_left, uncurry_constMaps, uncurry_curry,
    whiskerLeft_snd, reassoc_of% h', ← uncurry_eq, uncurry_constMaps, lift_snd]

/-- The component of the homotopy `H.preApp Z` at the constant functor at `z` is degenerate. -/
lemma component_preApp_constMaps_edge (H : SSet.Homotopy f g) (z : Z _⦋0⦌) :
    ((H.preApp Z).component ((constMaps Y Z).app _ z)).edge =
      (Edge.id ((constMaps X Z).app _ z)).edge := by
  have h : constMaps Y Z ▷ Δ[1] ≫ (H.preApp Z).h = fst _ _ ≫ constMaps X Z :=
    constMaps_whiskerRight_preAppMap H.h Z
  rw [← component_precomp_edge, component_edge, precomp_h, h, NatTrans.comp_app_apply]
  exact (congrArg ((constMaps X Z).app _) (verticalEdge_fst z)).trans
    (σ_naturality_apply (constMaps X Z) 0 z)

end SSet.Homotopy

namespace SSet

/-- The tautological homotopy between the evaluations of `Fun(Δ[1], S)` at the two vertices of
`Δ[1]`. -/
noncomputable def evHomotopy (S : SSet.{u}) :
    SSet.Homotopy (evalAt (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) S)
      (evalAt (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) S) :=
  .mk' ((β_ _ _).hom ≫ (ihom.ev Δ[1]).app S)
    (by rw [ι₀, lift_braiding_hom_assoc, evalAt_eq])
    (by rw [ι₁, lift_braiding_hom_assoc, evalAt_eq])

/-- The map underlying `SSet.evHomotopy S` is the evaluation `Δ[1] ⊗ Fun(Δ[1], S) ⟶ S`. -/
@[simp]
lemma evHomotopy_h (S : SSet.{u}) : (evHomotopy S).h = (β_ _ _).hom ≫ (ihom.ev Δ[1]).app S :=
  Homotopy.mk'_h _ _ _

/-- The component of `SSet.evHomotopy S` at a vertex `v` of `Fun(Δ[1], S)` is the image under `v`
of the edge `0 ⟶ 1` of `Δ[1]`. -/
lemma component_evHomotopy_edge {S : SSet.{u}} (v : ((ihom Δ[1]).obj S) _⦋0⦌) :
    ((evHomotopy S).component v).edge =
      (ihomObj₀Equiv _ S v).app _ (stdSimplex.edge 1 0 1 (Fin.zero_le _)) := by
  rw [Homotopy.component_edge, ihomObj₀Equiv_apply, evHomotopy_h, NatTrans.comp_app_apply,
    NatTrans.comp_app_apply]
  -- Both sides evaluate the degenerate edge at `v` on the edge of `Δ[1]`.
  refine congrArg (((ihom.ev Δ[1]).app S).app _) (Prod.ext ?_ ?_)
  · exact verticalEdge_snd v
  · exact (verticalEdge_fst v).trans
      (const_app_one (W := Δ[1]) v (stdSimplex.edge 1 0 1 (Fin.zero_le _))).symm

end SSet
