/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Iwahori.Twist
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Sign

/-!
# Chains of elementary modifications of Iwahori bundles

Let `Dᵢ`, `i : σ`, be closed subschemes of `X`, let `γ_i : S ⟶ X`, `i : I`, be morphisms, for
instance the graphs of points of a curve, and let `μ_i ∈ {1, -1}`. This file defines chains

`E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m`

of Iwahori bundles along the `Dᵢ`, in which the step `c i` is an elementary modification of sign
`μ_i` along `γ_i`, compatibly with the flags: for every `d : σ →₀ ℤ` the vector bundles
`E₀(d) ⤳ E₁(d) ⤳ ⋯ ⤳ E_m(d)` form a chain of elementary modifications of these signs. So for
`μ_i = 1` the bundle `E_{c i}(d)` is contained in `E_{c i + 1}(d)`, with a line bundle on `S` as
quotient, for every `d`, and for `μ_i = -1` it is the other way round. The `γ_i` may meet the `Dᵢ`.

Such a chain is a functor `C` from the poset `σ →₀ ℤ` to chains of modifications of vector bundles,
where `C(d)` is the chain of the `E_j(d)`.

## Main declarations

* `IsIwahoriHeckeChain`, `IwahoriHeckeChain`: the chains and their category;
* `IwahoriHeckeChain.bundleFunctor`: the `j`-th Iwahori bundle of a chain;
* `IwahoriHeckeChain.twist`: the fractional twist of all bundles of a chain, with
  `IwahoriHeckeChain.twistZeroIso` and `IwahoriHeckeChain.twistAddIso`;
* `IwahoriHeckeChain.const`: the constant chain of an Iwahori bundle, if there are no `γ_i`.

## References

* Z. Yun and W. Zhang, *Shtukas and the Taylor expansion of L-functions (II)*, Section 3.1.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf (FixedRank)

universe w w' u

noncomputable section

variable {S X : Scheme.{u}} {σ : Type w} {I : Type w'} {m : ℕ}

/-- A functor `C` from the poset `σ →₀ ℤ` to chains of modifications `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of vector
bundles of rank `n` is a *chain of elementary modifications of Iwahori bundles* if every `E_j` is an
Iwahori bundle along the `Dᵢ` and if, for every `d`, the modifications of the vector bundles
`E_j(d)` are elementary of sign `μ i` along `γ i` in the step `c i`. As for
`ModificationChain.isElementaryOfSign`, the definition is intended for injective `c`. -/
structure IsIwahoriHeckeChain (D : σ → X.IdealSheafData) (n : ℕ) (U : Fin m → X.Opens)
    (c : I → Fin m) (γ : I → (S ⟶ X)) (μ : I → ℤˣ) (C : (σ →₀ ℤ) ⥤ ModificationChain n U) :
    Prop where
  /-- Every bundle of the chain, with its fractional twists, is an Iwahori bundle. -/
  isIwahoriChain (j : Fin (m + 1)) : IsIwahoriChain D n
    (C ⋙ ModificationChain.bundleFunctor n U j ⋙ FixedRank.toFiniteLocallyFree X n ⋙
      ObjectProperty.ι _)
  /-- The modifications of all fractional twists are elementary with the prescribed signs. -/
  isElementaryOfSign (d : σ →₀ ℤ) : ModificationChain.isElementaryOfSign n U c γ μ (C.obj d)

variable (D : σ → X.IdealSheafData) (n : ℕ) (U : Fin m → X.Opens) (c : I → Fin m)
  (γ : I → (S ⟶ X)) (μ : I → ℤˣ)

/-- The category of chains `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_m` of Iwahori bundles of rank `n` along the `Dᵢ` in
which the step `c i` is an elementary modification of sign `μ i` along `γ i`, at every `E_j(d)`. -/
abbrev IwahoriHeckeChain : Type _ :=
  ObjectProperty.FullSubcategory (C := (σ →₀ ℤ) ⥤ ModificationChain n U)
    (IsIwahoriHeckeChain D n U c γ μ)

variable {D n U c γ μ}

namespace IsIwahoriHeckeChain

variable {C : (σ →₀ ℤ) ⥤ ModificationChain n U}

/-- Translating a chain of elementary modifications of Iwahori bundles gives another one. -/
theorem translation_comp (hC : IsIwahoriHeckeChain D n U c γ μ C) (v : σ →₀ ℤ) :
    IsIwahoriHeckeChain D n U c γ μ (Shift.translation v ⋙ C) where
  isIwahoriChain j := (hC.isIwahoriChain j).translation_comp v
  isElementaryOfSign d := hC.isElementaryOfSign (d + v)

end IsIwahoriHeckeChain

/-- Chains of elementary modifications of Iwahori bundles are closed under isomorphism. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms (C := (σ →₀ ℤ) ⥤ ModificationChain n U)
    (IsIwahoriHeckeChain D n U c γ μ) where
  of_iso e hC :=
    { isIwahoriChain j := (hC.isIwahoriChain j).of_iso (Functor.isoWhiskerRight e _)
      isElementaryOfSign d := ObjectProperty.prop_of_iso _ (e.app d) (hC.isElementaryOfSign d) }

namespace IwahoriHeckeChain

variable (D n U c γ μ) in
/-- The functor sending a chain of modifications of Iwahori bundles to its `j`-th Iwahori bundle. -/
-- The body is exposed because `bundleFunctor_obj_obj_map` and `bundleFunctor_map_hom_app` compare
-- morphisms between members of the `j`-th bundle with morphisms of the chains `C(d)`.
@[expose]
def bundleFunctor (j : Fin (m + 1)) : IwahoriHeckeChain D n U c γ μ ⥤ IwahoriBundle D n :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj
      (ModificationChain.bundleFunctor n U j ⋙ FixedRank.toFiniteLocallyFree X n ⋙
        ObjectProperty.ι _))
    fun C ↦ C.property.isIwahoriChain j

/-- The member at `d` of the `j`-th Iwahori bundle is the `j`-th bundle of the chain `C(d)`. -/
@[simp]
theorem bundleFunctor_obj_obj_obj (j : Fin (m + 1)) (C : IwahoriHeckeChain D n U c γ μ)
    (d : σ →₀ ℤ) :
    ((bundleFunctor D n U c γ μ j).obj C).obj.obj d = ((C.obj.obj d).bundle j).obj.obj :=
  (rfl)

/-- The maps of the `j`-th Iwahori bundle are the `j`-th components of the maps of the chain. -/
@[simp]
theorem bundleFunctor_obj_obj_map (j : Fin (m + 1)) (C : IwahoriHeckeChain D n U c γ μ)
    {d d' : σ →₀ ℤ} (f : d ⟶ d') :
    ((bundleFunctor D n U c γ μ j).obj C).obj.map f = ((C.obj.map f).app j).hom :=
  (rfl)

/-- A morphism of chains acts on the `j`-th Iwahori bundle by its `j`-th components. -/
@[simp]
theorem bundleFunctor_map_hom_app (j : Fin (m + 1)) {C C' : IwahoriHeckeChain D n U c γ μ}
    (φ : C ⟶ C') (d : σ →₀ ℤ) :
    ((bundleFunctor D n U c γ μ j).map φ).hom.app d = ((φ.hom.app d).app j).hom :=
  (rfl)

/-- The vector bundle `E_j(d)` is the `j`-th bundle of the chain `C(d)`. -/
theorem toFixedRank_obj_bundleFunctor_obj (j : Fin (m + 1)) (C : IwahoriHeckeChain D n U c γ μ)
    (d : σ →₀ ℤ) : (IwahoriBundle.toFixedRank D n d).obj ((bundleFunctor D n U c γ μ j).obj C) =
      (C.obj.obj d).bundle j :=
  (rfl)

variable (D n U c γ μ) in
/-- The fractional twist by `v` of a chain of modifications of Iwahori bundles: every `E_j` is
replaced by `E_j⟦v⟧`, so that `C(d)` is replaced by `C(d + v)`. -/
-- The body is exposed because `twist_map_hom_app` and the lemmas on `twistZeroIso` and
-- `twistAddIso` compare morphisms between members of the twist with morphisms between those of `C`.
@[expose]
def twist (v : σ →₀ ℤ) : IwahoriHeckeChain D n U c γ μ ⥤ IwahoriHeckeChain D n U c γ μ :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj (Shift.translation v))
    fun E ↦ E.property.translation_comp v

/-- The member at `d` of the twist by `v` is the chain `C(d + v)`. -/
@[simp]
theorem twist_obj_obj_obj (C : IwahoriHeckeChain D n U c γ μ) (v d : σ →₀ ℤ) :
    ((twist D n U c γ μ v).obj C).obj.obj d = C.obj.obj (d + v) :=
  (rfl)

/-- The component at `d` of the twist by `v` of a morphism is its component at `d + v`. -/
@[simp]
theorem twist_map_hom_app {C C' : IwahoriHeckeChain D n U c γ μ} (φ : C ⟶ C')
    (v d : σ →₀ ℤ) : ((twist D n U c γ μ v).map φ).hom.app d = φ.hom.app (d + v) :=
  (rfl)

/-- The Iwahori bundles of the twist of a chain by `v` are the fractional twists by `v` of its
Iwahori bundles. -/
theorem bundleFunctor_obj_twist_obj (C : IwahoriHeckeChain D n U c γ μ) (v : σ →₀ ℤ)
    (j : Fin (m + 1)) : (bundleFunctor D n U c γ μ j).obj ((twist D n U c γ μ v).obj C) =
      ((bundleFunctor D n U c γ μ j).obj C)⟦v⟧ :=
  (rfl)

variable (D n U c γ μ) in
/-- The fractional twist by zero is the identity. -/
def twistZeroIso {v : σ →₀ ℤ} (hv : v = 0) : twist D n U c γ μ v ≅ 𝟭 _ :=
  let r : Shift.translation v ≅ 𝟭 (σ →₀ ℤ) :=
    NatIso.ofComponents fun d ↦ eqToIso (hv ▸ add_zero d)
  NatIso.ofComponents (fun C ↦ ObjectProperty.isoMk _ (Functor.isoWhiskerRight r C.obj)) fun φ ↦ by
    ext d : 3
    exact (φ.hom.naturality _).symm

/-- The comparison of the twist by zero with the identity is given by the maps of the chain. -/
theorem twistZeroIso_hom_app_hom_app {v : σ →₀ ℤ} (hv : v = 0) (C : IwahoriHeckeChain D n U c γ μ)
    {d : σ →₀ ℤ} (g : d + v ⟶ d) :
    ((twistZeroIso D n U c γ μ hv).hom.app C).hom.app d = C.obj.map g := by
  -- The index category is a poset, so `g` is the identification used in the definition.
  obtain rfl : g = eqToHom (hv ▸ add_zero d) := Subsingleton.elim _ _
  rfl

/-- The inverse comparison of the identity with the twist by zero is given by the maps of the
chain. -/
theorem twistZeroIso_inv_app_hom_app {v : σ →₀ ℤ} (hv : v = 0) (C : IwahoriHeckeChain D n U c γ μ)
    {d : σ →₀ ℤ} (g : d ⟶ d + v) :
    ((twistZeroIso D n U c γ μ hv).inv.app C).hom.app d = C.obj.map g := by
  -- The index category is a poset, so `g` is the identification used in the definition.
  obtain rfl : g = eqToHom (hv ▸ (add_zero d).symm) := Subsingleton.elim _ _
  rfl

variable (D n U c γ μ) in
/-- The fractional twists by `v` and by `w` compose to the twist by `v + w = u`. -/
def twistAddIso {v w u : σ →₀ ℤ} (h : v + w = u) :
    twist D n U c γ μ v ⋙ twist D n U c γ μ w ≅ twist D n U c γ μ u :=
  let r : Shift.translation w ⋙ Shift.translation v ≅ Shift.translation u :=
    NatIso.ofComponents fun d ↦ eqToIso (h ▸ (add_right_comm d w v).trans (add_assoc d v w))
  NatIso.ofComponents (fun C ↦ ObjectProperty.isoMk _ (Functor.isoWhiskerRight r C.obj)) fun φ ↦ by
    ext d : 3
    exact (φ.hom.naturality _).symm

/-- The comparison of the composite of two twists with a twist is given by the maps of the chain. -/
theorem twistAddIso_hom_app_hom_app {v w u : σ →₀ ℤ} (h : v + w = u)
    (C : IwahoriHeckeChain D n U c γ μ) {d : σ →₀ ℤ} (g : d + w + v ⟶ d + u) :
    ((twistAddIso D n U c γ μ h).hom.app C).hom.app d = C.obj.map g := by
  -- The index category is a poset, so `g` is the identification used in the definition.
  obtain rfl : g = eqToHom (h ▸ (add_right_comm d w v).trans (add_assoc d v w)) :=
    Subsingleton.elim _ _
  rfl

/-- The inverse comparison of a twist with a composite of two twists is given by the maps of the
chain. -/
theorem twistAddIso_inv_app_hom_app {v w u : σ →₀ ℤ} (h : v + w = u)
    (C : IwahoriHeckeChain D n U c γ μ) {d : σ →₀ ℤ} (g : d + u ⟶ d + w + v) :
    ((twistAddIso D n U c γ μ h).inv.app C).hom.app d = C.obj.map g := by
  -- The index category is a poset, so `g` is the identification used in the definition.
  obtain rfl : g = eqToHom (h ▸ ((add_right_comm d w v).trans (add_assoc d v w)).symm) :=
    Subsingleton.elim _ _
  rfl

variable (D n U c γ μ) in
/-- The constant chain `E ⤳ E ⤳ ⋯ ⤳ E` of an Iwahori bundle `E`, all of whose modifications are the
identity. It satisfies the conditions along the `γ_i` if there are none. -/
-- The body is exposed because `const_obj_obj_map` and `const_map_hom_app` compare morphisms of the
-- members of the constant chain with morphisms of constant chains of vector bundles.
@[expose]
def const [IsEmpty I] : IwahoriBundle D n ⥤ IwahoriHeckeChain D n U c γ μ where
  obj E :=
    { obj :=
        { obj d := (ModificationChain.const n U).obj ((IwahoriBundle.toFixedRank D n d).obj E)
          map f := (ModificationChain.const n U).map (E.toFixedRankMap f)
          map_id _ := by rw [IwahoriBundle.toFixedRankMap_id, CategoryTheory.Functor.map_id]
          map_comp _ _ := by rw [← IwahoriBundle.toFixedRankMap_comp, Functor.map_comp] }
      property :=
        { isIwahoriChain _ := E.property
          isElementaryOfSign _ := ModificationChain.isElementaryOfSign_iff.mpr isEmptyElim } }
  map φ := ObjectProperty.homMk
    { app d := (ModificationChain.const n U).map ((IwahoriBundle.toFixedRank D n d).map φ)
      naturality _ _ f := ((ModificationChain.const n U).map_comp _ _).symm.trans
        ((congrArg _ (IwahoriBundle.toFixedRankMap_naturality φ f).symm).trans
          ((ModificationChain.const n U).map_comp _ _)) }

/-- The member at `d` of the constant chain of `E` is the constant chain of `E(d)`. -/
@[simp]
theorem const_obj_obj_obj [IsEmpty I] (E : IwahoriBundle D n) (d : σ →₀ ℤ) :
    ((const D n U c γ μ).obj E).obj.obj d =
      (ModificationChain.const n U).obj ((IwahoriBundle.toFixedRank D n d).obj E) :=
  (rfl)

/-- The maps of the constant chain of `E` are those of `E`. -/
@[simp]
theorem const_obj_obj_map [IsEmpty I] (E : IwahoriBundle D n) {d d' : σ →₀ ℤ} (f : d ⟶ d') :
    ((const D n U c γ μ).obj E).obj.map f =
      (ModificationChain.const n U).map (E.toFixedRankMap f) :=
  (rfl)

/-- The components of the constant chain of a morphism are the constant chains of its components. -/
@[simp]
theorem const_map_hom_app [IsEmpty I] {E F : IwahoriBundle D n} (φ : E ⟶ F) (d : σ →₀ ℤ) :
    ((const D n U c γ μ).map φ).hom.app d =
      (ModificationChain.const n U).map ((IwahoriBundle.toFixedRank D n d).map φ) :=
  (rfl)

/-- Every Iwahori bundle of the constant chain of `E` is `E`. -/
theorem bundleFunctor_obj_const_obj [IsEmpty I] (E : IwahoriBundle D n) (j : Fin (m + 1)) :
    (bundleFunctor D n U c γ μ j).obj ((const D n U c γ μ).obj E) = E :=
  (rfl)

end IwahoriHeckeChain

end

end TauCeti.AlgebraicGeometry
