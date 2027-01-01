/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.IsoInserter

/-!
# A 2-fibre product as a base change of the diagonal

Let `α : F ⟶ H` and `β : G ⟶ H` be strong transformations of pseudofunctors
`LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`, and let `Δ : H ⟶ H × H` be the diagonal into the product of two
copies of `H` (`TauCeti.Stack.pi` over `ULift (Fin 2)`). For strong transformations `p : K ⟶ F`
and `q : K ⟶ G` which exhibit `K` as a product of `F` and `G`, in the sense that on every fibre
the functor `(p, q) : K(X) ⥤ F(X) × G(X)` is an equivalence, the 2-fibre product
`F ×_H G` is the base change of `Δ` along `(p ≫ α, q ≫ β) : K ⟶ H × H`: the comparison
`ofPiDiagonal : K ×_{H × H} H ⟶ F ×_H G` is an equivalence on every fibre
(`isEquivalence_ofPiDiagonal_app`). This is the 2-categorical
form of the identification `A ×_C B = (A × B) ×_{C × C} C` of a fibre product with a base change
of the diagonal.

An object of the fibre of `K ×_{H × H} H` over `X` is an object `k` of `K` over `X`, an object
`h` of `H` and two isomorphisms `ψ₀ : α (p k) ≅ h` and `ψ₁ : β (q k) ≅ h`; the comparison sends
it to `(p k, q k, ψ₀ ≪≫ ψ₁⁻¹)`. Its source is the iso-inserter of `p ≫ α` and `q ≫ β`
(`TauCeti.Stack.isoInserter`), whose `2`-cell and description of morphisms are used here.

The relative diagonal of a single morphism is treated in
`TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Diagonal.Basic`.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.ofPiDiagonal`: the comparison
  `K ×_{H × H} H ⟶ F ×_H G`, with projections
  `TauCeti.Stack.twoFiberProduct.ofPiDiagonalCompFst` and
  `TauCeti.Stack.twoFiberProduct.ofPiDiagonalCompSnd`.
* `TauCeti.Stack.twoFiberProduct.isEquivalence_ofPiDiagonal_app`: its components are equivalences
  when `(p, q)` is an equivalence on fibres.
* `TauCeti.Stack.twoFiberProduct.isEquivalence_ofPiDiagonal_app_of_section`: they are equivalences
  for `p = q = 𝟙` when `α` and `β` are sections of a morphism to a pseudofunctor with thin fibres.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}

section ofPiDiagonal

variable (α : F ⟶ H) (β : G ⟶ H) (p : K ⟶ F) (q : K ⟶ G)

/-- The `2`-cell `(fst ≫ p) ≫ α ≅ (fst ≫ q) ≫ β` over the 2-fibre product of
`(p ≫ α, q ≫ β) : K ⟶ H × H` with the diagonal of `H`: over `X`, its component at `(k, h, ψ)` is
`ψ 0 ≫ (ψ 1)⁻¹ : α (p k) ⟶ β (q k)` (`ofPiDiagonalIso_hom_as_app_toNatTrans_app`). -/
def ofPiDiagonalIso :
    (fst (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
      (pi.lift.{v'} fun _ ↦ 𝟙 H) ≫ p) ≫ α ≅
    (fst (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
      (pi.lift.{v'} fun _ ↦ 𝟙 H) ≫ q) ≫ β :=
  α_ _ _ _ ≪≫ isoInserter.iso (p ≫ α) (q ≫ β) ≪≫ (α_ _ _ _).symm

@[simp]
lemma ofPiDiagonalIso_hom_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (k : (twoFiberProduct (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
      (pi.lift.{v'} fun _ ↦ 𝟙 H)).obj X) :
    ((ofPiDiagonalIso α β p q).hom.as.app X).toNatTrans.app k = k.iso.hom ⟨0⟩ ≫ k.iso.inv ⟨1⟩ := by
  -- The components of the associators are identities; `change` evaluates the composite down to the
  -- component of `isoInserter.iso`.
  change 𝟙 _ ≫ ((isoInserter.iso (p ≫ α) (q ≫ β)).hom.as.app X).toNatTrans.app k ≫ 𝟙 _ = _
  rw [isoInserter.iso_hom_as_app_toNatTrans_app, Category.id_comp]
  -- The last identity lives over an object of `H` that is only definitionally the target of
  -- `isoInserter.structureIso k`.
  exact (Category.comp_id _).trans (isoInserter.structureIso_hom k)

/-- The comparison `K ×_{H × H} H ⟶ F ×_H G` from the base change of the diagonal of `H` along
`(p ≫ α, q ≫ β) : K ⟶ H × H` to the 2-fibre product of `α` and `β`: over `X` it sends
`(k, h, ψ)` to `(p k, q k, ψ 0 ≫ (ψ 1)⁻¹)`. Its components are equivalences when `(p, q)`
is an equivalence on fibres (`isEquivalence_ofPiDiagonal_app`). -/
@[expose]
def ofPiDiagonal :
    twoFiberProduct (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
      (pi.lift.{v'} fun _ ↦ 𝟙 H) ⟶ twoFiberProduct α β :=
  lift α β _ _ (ofPiDiagonalIso α β p q)

/-- The first projection after the comparison `ofPiDiagonal` is the projection to `K` followed by
`p`. -/
def ofPiDiagonalCompFst :
    ofPiDiagonal α β p q ≫ fst α β ≅
      fst (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
        (pi.lift.{v'} fun _ ↦ 𝟙 H) ≫ p :=
  liftCompFst α β _ _ (ofPiDiagonalIso α β p q)

/-- The second projection after the comparison `ofPiDiagonal` is the projection to `K` followed by
`q`. -/
def ofPiDiagonalCompSnd :
    ofPiDiagonal α β p q ≫ snd α β ≅
      fst (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
        (pi.lift.{v'} fun _ ↦ 𝟙 H) ≫ q :=
  liftCompSnd α β _ _ (ofPiDiagonalIso α β p q)

@[simp]
lemma ofPiDiagonalCompFst_hom_as_app (X : LocallyDiscrete Cᵒᵖ) :
    (ofPiDiagonalCompFst α β p q).hom.as.app X = 𝟙 _ :=
  (rfl)

@[simp]
lemma ofPiDiagonalCompFst_inv_as_app (X : LocallyDiscrete Cᵒᵖ) :
    (ofPiDiagonalCompFst α β p q).inv.as.app X = 𝟙 _ :=
  (rfl)

@[simp]
lemma ofPiDiagonalCompSnd_hom_as_app (X : LocallyDiscrete Cᵒᵖ) :
    (ofPiDiagonalCompSnd α β p q).hom.as.app X = 𝟙 _ :=
  (rfl)

@[simp]
lemma ofPiDiagonalCompSnd_inv_as_app (X : LocallyDiscrete Cᵒᵖ) :
    (ofPiDiagonalCompSnd α β p q).inv.as.app X = 𝟙 _ :=
  (rfl)

variable {α β p q} {X : LocallyDiscrete Cᵒᵖ}
  (k : (twoFiberProduct (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
    (pi.lift.{v'} fun _ ↦ 𝟙 H)).obj X)

@[simp]
lemma ofPiDiagonal_obj_fst :
    (((ofPiDiagonal α β p q).app X).toFunctor.obj k).fst = (p.app X).toFunctor.obj k.fst :=
  (rfl)

@[simp]
lemma ofPiDiagonal_obj_snd :
    (((ofPiDiagonal α β p q).app X).toFunctor.obj k).snd = (q.app X).toFunctor.obj k.fst :=
  (rfl)

@[simp]
lemma ofPiDiagonal_obj_iso_hom :
    (((ofPiDiagonal α β p q).app X).toFunctor.obj k).iso.hom = k.iso.hom ⟨0⟩ ≫ k.iso.inv ⟨1⟩ :=
  ofPiDiagonalIso_hom_as_app_toNatTrans_app α β p q X k

@[simp]
lemma ofPiDiagonal_map_fst
    {l : (twoFiberProduct (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
      (pi.lift.{v'} fun _ ↦ 𝟙 H)).obj X} (m : k ⟶ l) :
    (((ofPiDiagonal α β p q).app X).toFunctor.map m).fst = (p.app X).toFunctor.map m.fst :=
  (rfl)

@[simp]
lemma ofPiDiagonal_map_snd
    {l : (twoFiberProduct (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
      (pi.lift.{v'} fun _ ↦ 𝟙 H)).obj X} (m : k ⟶ l) :
    (((ofPiDiagonal α β p q).app X).toFunctor.map m).snd = (q.app X).toFunctor.map m.fst :=
  (rfl)

/-! ### The comparison is an equivalence on fibres -/

/-- The structure isomorphism of the image of `k` under `ofPiDiagonal α β p q` is the structure
isomorphism of `k` as an object of the iso-inserter. -/
private lemma ofPiDiagonal_obj_iso_hom' :
    (((ofPiDiagonal α β p q).app X).toFunctor.obj k).iso.hom = (isoInserter.structureIso k).hom :=
  (ofPiDiagonal_obj_iso_hom k).trans (isoInserter.structureIso_hom k).symm

/-- The component of `ofPiDiagonal α β p q` over `X` is faithful when `(p, q)` is faithful on the
fibre over `X`. -/
instance faithful_ofPiDiagonal_app
    [((p.app X).toFunctor.prod' (q.app X).toFunctor).Faithful] :
    ((ofPiDiagonal α β p q).app X).toFunctor.Faithful where
  map_injective {_ _} _ _ h :=
    -- `isoInserter.forget` sends a morphism to its first component by definition.
    ((isoInserter.forget (p ≫ α) (q ≫ β)).app X).toFunctor.map_injective <|
      ((p.app X).toFunctor.prod' (q.app X).toFunctor).map_injective <|
        Prod.ext (congrArg CategoricalPullback.Hom.fst h) (congrArg CategoricalPullback.Hom.snd h)

/-- The component of `ofPiDiagonal α β p q` over `X` is full when `(p, q)` is full on the fibre
over `X`. -/
instance full_ofPiDiagonal_app [((p.app X).toFunctor.prod' (q.app X).toFunctor).Full] :
    ((ofPiDiagonal α β p q).app X).toFunctor.Full where
  map_surjective {k l} φ := by
    -- The components of `φ`, with their sources and targets written through `p` and `q`.
    let u : (p.app X).toFunctor.obj k.fst ⟶ (p.app X).toFunctor.obj l.fst := φ.fst
    let v : (q.app X).toFunctor.obj k.fst ⟶ (q.app X).toFunctor.obj l.fst := φ.snd
    obtain ⟨m, hm⟩ := ((p.app X).toFunctor.prod' (q.app X).toFunctor).map_surjective
      (X := k.fst) (Y := l.fst) (u, v)
    have h₁ : (p.app X).toFunctor.map m = u := congrArg Prod.fst hm
    have h₂ : (q.app X).toFunctor.map m = v := congrArg Prod.snd hm
    -- The compatibility of `φ` with the structure isomorphisms.
    have h : (α.app X).toFunctor.map u ≫ (isoInserter.structureIso l).hom =
        (isoInserter.structureIso k).hom ≫ (β.app X).toFunctor.map v := by
      have := φ.w
      rw [ofPiDiagonal_obj_iso_hom', ofPiDiagonal_obj_iso_hom'] at this
      exact this
    rw [← h₁, ← h₂] at h
    -- The images of `m` under `p ≫ α` and `q ≫ β` are `α (p m)` and `β (q m)`, definitionally.
    obtain ⟨f, rfl⟩ := (isoInserter.exists_map_forget_eq_iff m).mpr h
    exact ⟨f, CategoricalPullback.hom_ext h₁ h₂⟩

/-- An object `o = (x, y, φ)` of `F ×_H G` is in the essential image of `ofPiDiagonal α β p q` when
`(x, y)` is in the essential image of `(p, q)`. -/
theorem essImage_ofPiDiagonal_app {o : (twoFiberProduct α β).obj X}
    (ho : ((p.app X).toFunctor.prod' (q.app X).toFunctor).essImage (o.fst, o.snd)) :
    ((ofPiDiagonal α β p q).app X).toFunctor.essImage o := by
  -- `(x, y, φ)` is the image of `(k, β y, ψ)` for `k` with `(p k, q k) ≅ (x, y)`.
  obtain ⟨x, y, φ⟩ := o
  obtain ⟨k, ⟨ε⟩⟩ := ho
  -- The structure isomorphism of `o`, with its source and target written through `α` and `β`.
  let φ' : (α.app X).toFunctor.obj x ≅ (β.app X).toFunctor.obj y := φ
  let ε₁ : (p.app X).toFunctor.obj k ≅ x := (CategoryTheory.Prod.fst _ _).mapIso ε
  let ε₂ : (q.app X).toFunctor.obj k ≅ y := (CategoryTheory.Prod.snd _ _).mapIso ε
  -- The components of `(p ≫ α, q ≫ β)` at `k` are `α (p k)` and `β (q k)`, definitionally.
  let ψ (i : ULift.{v'} (Fin 2)) : ((pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦
      ![p ≫ α, q ≫ β] i.down).app X).toFunctor.obj k i ≅ (β.app X).toFunctor.obj y :=
    match i with
    | ⟨0⟩ => (α.app X).toFunctor.mapIso ε₁ ≪≫ φ'
    | ⟨1⟩ => (β.app X).toFunctor.mapIso ε₂
  let l : (twoFiberProduct (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
      (pi.lift.{v'} fun _ ↦ 𝟙 H)).obj X :=
    ⟨k, (β.app X).toFunctor.obj y, Pi.isoMk ψ⟩
  refine ⟨l, ⟨CategoricalPullback.mkIso ε₁ ε₂ ?_⟩⟩
  rw [ofPiDiagonal_obj_iso_hom]
  -- The components of the structure isomorphism of `l` are the `ψ i`, definitionally.
  change (α.app X).toFunctor.map ε₁.hom ≫ φ'.hom =
    (((α.app X).toFunctor.mapIso ε₁ ≪≫ φ').hom ≫ ((β.app X).toFunctor.mapIso ε₂).inv) ≫
      (β.app X).toFunctor.map ε₂.hom
  simp

/-- The component of `ofPiDiagonal α β p q` over `X` is essentially surjective when `(p, q)` is
essentially surjective on the fibre over `X`. -/
instance essSurj_ofPiDiagonal_app [((p.app X).toFunctor.prod' (q.app X).toFunctor).EssSurj] :
    ((ofPiDiagonal α β p q).app X).toFunctor.EssSurj where
  mem_essImage o := essImage_ofPiDiagonal_app <|
    Functor.EssSurj.mem_essImage (F := (p.app X).toFunctor.prod' (q.app X).toFunctor) (o.fst, o.snd)

/-- **A 2-fibre product is a base change of the diagonal.** When `(p, q) : K ⟶ F × G` is an
equivalence on the fibre over `X`, the component over `X` of the comparison
`K ×_{H × H} H ⟶ F ×_H G` is an equivalence. -/
instance isEquivalence_ofPiDiagonal_app
    [hpq : ((p.app X).toFunctor.prod' (q.app X).toFunctor).IsEquivalence] :
    ((ofPiDiagonal α β p q).app X).toFunctor.IsEquivalence where

/-- **The 2-fibre product of two sections is a base change of the diagonal.** Let `x` and
`y : S ⟶ H` be sections of a morphism `r : H ⟶ S`. If the fibre of `S` over `X` is thin, then the
component over `X` of the comparison `S ×_{H × H} H ⟶ S ×_{x, H, y} S` from the base change of the
diagonal of `H` along `(x, y) : S ⟶ H × H` is an equivalence. -/
theorem isEquivalence_ofPiDiagonal_app_of_section
    {S : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} {x y : S ⟶ H} {r : H ⟶ S}
    (e : x ≫ r ≅ 𝟙 S) (e' : y ≫ r ≅ 𝟙 S) (X : LocallyDiscrete Cᵒᵖ) [Quiver.IsThin (S.obj X)] :
    ((ofPiDiagonal x y (𝟙 S) (𝟙 S)).app X).toFunctor.IsEquivalence := by
  have hS : ((𝟙 S : S ⟶ S).app X).toFunctor = 𝟭 (S.obj X) := by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_app, Cat.Hom.id_toFunctor]
  have : (((𝟙 S : S ⟶ S).app X).toFunctor.prod' ((𝟙 S : S ⟶ S).app X).toFunctor).Faithful := by
    rw [hS]
    exact ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have : (((𝟙 S : S ⟶ S).app X).toFunctor.prod' ((𝟙 S : S ⟶ S).app X).toFunctor).Full := by
    rw [hS]
    exact ⟨fun f ↦ ⟨f.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
  have : ((ofPiDiagonal x y (𝟙 S) (𝟙 S)).app X).toFunctor.EssSurj := ⟨fun o ↦ by
    -- The two components of `o` are isomorphic, so `(o.fst, o.snd)` is isomorphic to the image
    -- `(o.fst, o.fst)` of `o.fst`. The components of `fst` and `snd` over `X` send `o` to `o.fst`
    -- and `o.snd`, definitionally.
    let i : o.fst ≅ o.snd :=
      (Cat.Hom.toNatIso ((Pseudofunctor.StrongTrans.isoApp (fstIsoSndOfSection e e')) X)).app o
    refine essImage_ofPiDiagonal_app ?_
    rw [hS]
    exact ⟨o.fst, ⟨(Iso.refl o.fst).prod i⟩⟩⟩
  exact { }

end ofPiDiagonal

end TauCeti.Stack.twoFiberProduct
