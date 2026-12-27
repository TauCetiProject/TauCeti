/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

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
it to `(p k, q k, ψ₀ ≪≫ ψ₁⁻¹)`.

The relative diagonal of a single morphism is treated in
`TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Diagonal.Basic`.

## Main declarations

* `TauCeti.Stack.twoFiberProduct.fstCompπIsoSnd`: for `z : L ⟶ pi (fun _ : I ↦ H)`, the `i`-th
  component `fst ≫ z ≫ π i ≅ snd` of the `2`-cell of the 2-fibre product of `z` with the diagonal.
* `TauCeti.Stack.twoFiberProduct.fstCompPairIso`: the `2`-cell `fst ≫ a ≅ fst ≫ b` over the 2-fibre
  product of `(a, b) : K ⟶ H × H` with the diagonal.
* `TauCeti.Stack.twoFiberProduct.pair_hom_ext`,
  `TauCeti.Stack.twoFiberProduct.exists_pair_hom_fst_eq_iff`: morphisms of this 2-fibre product are
  the morphisms of `K` that are compatible with this `2`-cell.
* `TauCeti.Stack.twoFiberProduct.ofPiDiagonal`: the comparison
  `K ×_{H × H} H ⟶ F ×_H G`.
* `TauCeti.Stack.twoFiberProduct.isEquivalence_ofPiDiagonal_app`: its components are equivalences
  when `(p, q)` is an equivalence on fibres.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v' v u

variable {C : Type u} [Category.{v} C]
  {F G H K L : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}}

section fstCompπIsoSnd

variable {I : Type v'} (z : L ⟶ pi.{v'} fun _ : I ↦ H)

/-- For `z : L ⟶ pi (fun _ : I ↦ H)`, the `i`-th component `fst ≫ z ≫ π i ≅ snd` of the
`2`-cell of the 2-fibre product of `z` with the diagonal of `H`: over `X`, its component at
`(l, h, ψ)` is `ψ i : (z l) i ≅ h` (`fstCompπIsoSnd_hom_as_app_toNatTrans_app`). -/
def fstCompπIsoSnd (i : I) :
    fst z (pi.lift fun _ ↦ 𝟙 H) ≫ z ≫ pi.π _ i ≅ snd z (pi.lift fun _ ↦ 𝟙 H) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (iso _ _) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (pi.liftCompπ _ i) ≪≫ ρ_ _

@[simp]
lemma fstCompπIsoSnd_hom_as_app_toNatTrans_app (i : I)
    (X : LocallyDiscrete Cᵒᵖ) (k : (twoFiberProduct z (pi.lift fun _ ↦ 𝟙 H)).obj X) :
    ((fstCompπIsoSnd z i).hom.as.app X).toNatTrans.app k = k.iso.hom i := by
  -- The associators and unitors of strong transformations, and the components of
  -- `pi.liftCompπ`, have identities as components; `change` evaluates them.
  change 𝟙 _ ≫ k.iso.hom i ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

@[simp]
lemma fstCompπIsoSnd_inv_as_app_toNatTrans_app (i : I)
    (X : LocallyDiscrete Cᵒᵖ) (k : (twoFiberProduct z (pi.lift fun _ ↦ 𝟙 H)).obj X) :
    ((fstCompπIsoSnd z i).inv.as.app X).toNatTrans.app k = k.iso.inv i := by
  -- As for `fstCompπIsoSnd_hom_as_app_toNatTrans_app`, with the composite in the inverse order.
  change (((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ k.iso.inv i) ≫ 𝟙 _ = _
  simp

end fstCompπIsoSnd

section pair

variable (a b : K ⟶ H)

/-- The `2`-cell `fst ≫ a ≅ fst ≫ b` over the 2-fibre product of `(a, b) : K ⟶ H × H` with the
diagonal of `H`: over `X`, its component at `(k, h, ψ)` is `ψ 0 ≫ (ψ 1)⁻¹ : a k ⟶ b k`
(`fstCompPairIso_hom_as_app_toNatTrans_app`). -/
def fstCompPairIso :
    fst (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![a, b] i.down) (pi.lift.{v'} fun _ ↦ 𝟙 H) ≫ a ≅
    fst (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![a, b] i.down) (pi.lift.{v'} fun _ ↦ 𝟙 H) ≫ b :=
  whiskerLeftIso _ (pi.liftCompπ (fun i : ULift.{v'} (Fin 2) ↦ ![a, b] i.down)
      (ULift.up 0)).symm ≪≫
    fstCompπIsoSnd _ (ULift.up 0) ≪≫ (fstCompπIsoSnd _ (ULift.up 1)).symm ≪≫
    whiskerLeftIso _ (pi.liftCompπ (fun i : ULift.{v'} (Fin 2) ↦ ![a, b] i.down) (ULift.up 1))

variable {X : LocallyDiscrete Cᵒᵖ}
  (k : (twoFiberProduct (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![a, b] i.down)
    (pi.lift.{v'} fun _ ↦ 𝟙 H)).obj X)

@[simp]
lemma fstCompPairIso_hom_as_app_toNatTrans_app :
    ((fstCompPairIso a b).hom.as.app X).toNatTrans.app k = k.iso.hom ⟨0⟩ ≫ k.iso.inv ⟨1⟩ := by
  -- The components of `pi.liftCompπ` are identities; `change` evaluates the composite down to the
  -- components of the two `fstCompπIsoSnd`.
  change 𝟙 _ ≫ ((fstCompπIsoSnd _ ⟨0⟩).hom.as.app X).toNatTrans.app k ≫
    ((fstCompπIsoSnd _ ⟨1⟩).inv.as.app X).toNatTrans.app k ≫ 𝟙 _ = _
  rw [fstCompπIsoSnd_hom_as_app_toNatTrans_app, fstCompπIsoSnd_inv_as_app_toNatTrans_app,
    Category.id_comp]
  -- The last identity lives over an object of `H` that is only definitionally the target of
  -- `k.iso.inv ⟨1⟩`.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

@[simp]
lemma fstCompPairIso_inv_as_app_toNatTrans_app :
    ((fstCompPairIso a b).inv.as.app X).toNatTrans.app k = k.iso.hom ⟨1⟩ ≫ k.iso.inv ⟨0⟩ := by
  -- As for `fstCompPairIso_hom_as_app_toNatTrans_app`, with the composite in the inverse order.
  change ((𝟙 _ ≫ ((fstCompπIsoSnd _ ⟨1⟩).hom.as.app X).toNatTrans.app k) ≫
    ((fstCompπIsoSnd _ ⟨0⟩).inv.as.app X).toNatTrans.app k) ≫ 𝟙 _ = _
  rw [fstCompπIsoSnd_hom_as_app_toNatTrans_app, fstCompπIsoSnd_inv_as_app_toNatTrans_app]
  exact (Category.comp_id _).trans (congrArg (· ≫ _) (Category.id_comp _))

variable {a b}

/-- The isomorphism `a x ≅ h` of an object `(x, h, ψ)` of the 2-fibre product of `(a, b)` with the
diagonal of `H`: the `0`-th component of `ψ`, with its source and target written through `a` and `h`
so that it can be rewritten with. -/
abbrev pairIsoZero : (a.app X).toFunctor.obj k.fst ≅ k.snd :=
  Pi.isoApp k.iso ⟨0⟩

/-- The isomorphism `b x ≅ h` of an object `(x, h, ψ)` of the 2-fibre product of `(a, b)` with the
diagonal of `H`: the `1`-st component of `ψ`, with its source and target written through `b` and `h`
so that it can be rewritten with. -/
abbrev pairIsoOne : (b.app X).toFunctor.obj k.fst ≅ k.snd :=
  Pi.isoApp k.iso ⟨1⟩

variable {k} {l : (twoFiberProduct (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![a, b] i.down)
  (pi.lift.{v'} fun _ ↦ 𝟙 H)).obj X}

/-- A morphism `f` of the 2-fibre product of `(a, b)` with the diagonal of `H` is compatible with
the isomorphisms `pairIsoZero`. -/
@[reassoc]
lemma map_fst_comp_pairIsoZero_hom (f : k ⟶ l) :
    (a.app X).toFunctor.map f.fst ≫ (pairIsoZero l).hom = (pairIsoZero k).hom ≫ f.snd :=
  -- The `0`-th component of the compatibility of `f` with the structure isomorphisms: the image of
  -- `f.snd` under the diagonal has `f.snd` as components, by definition.
  congrFun f.w ⟨0⟩

/-- A morphism `f` of the 2-fibre product of `(a, b)` with the diagonal of `H` is compatible with
the isomorphisms `pairIsoOne`. -/
@[reassoc]
lemma map_fst_comp_pairIsoOne_hom (f : k ⟶ l) :
    (b.app X).toFunctor.map f.fst ≫ (pairIsoOne l).hom = (pairIsoOne k).hom ≫ f.snd :=
  -- As for `map_fst_comp_pairIsoZero_hom`, with the `1`-st component.
  congrFun f.w ⟨1⟩

/-- A morphism of the 2-fibre product of `(a, b) : K ⟶ H × H` with the diagonal of `H` is determined
by its component in `K`. -/
lemma pair_hom_ext {f g : k ⟶ l} (h : f.fst = g.fst) : f = g := by
  refine CategoricalPullback.hom_ext h ((cancel_epi (pairIsoZero k).hom).mp ?_)
  rw [← map_fst_comp_pairIsoZero_hom, ← map_fst_comp_pairIsoZero_hom, h]

/-- A morphism `m` of `K` comes from a morphism of the 2-fibre product of `(a, b) : K ⟶ H × H` with
the diagonal of `H` if and only if it is compatible with the isomorphisms `ψ 0 ≫ (ψ 1)⁻¹` between
the images under `a` and `b`. -/
lemma exists_pair_hom_fst_eq_iff (m : k.fst ⟶ l.fst) :
    (∃ f : k ⟶ l, f.fst = m) ↔
      (a.app X).toFunctor.map m ≫ (pairIsoZero l).hom ≫ (pairIsoOne l).inv =
        ((pairIsoZero k).hom ≫ (pairIsoOne k).inv) ≫ (b.app X).toFunctor.map m := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [← Category.assoc, Iso.comp_inv_eq, map_fst_comp_pairIsoZero_hom, Category.assoc,
      Category.assoc, map_fst_comp_pairIsoOne_hom, Iso.inv_hom_id_assoc]
  · intro h
    rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc] at h
    -- The components of the compatibility condition are these equations by definition, as for
    -- `map_fst_comp_pairIsoZero_hom`.
    exact ⟨⟨m, (pairIsoOne k).inv ≫ (b.app X).toFunctor.map m ≫ (pairIsoOne l).hom, funext fun
      | ⟨0⟩ => h
      | ⟨1⟩ => (Iso.hom_inv_id_assoc (pairIsoOne k) _).symm⟩, rfl⟩

end pair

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
  α_ _ _ _ ≪≫ fstCompPairIso (p ≫ α) (q ≫ β) ≪≫ (α_ _ _ _).symm

@[simp]
lemma ofPiDiagonalIso_hom_as_app_toNatTrans_app (X : LocallyDiscrete Cᵒᵖ)
    (k : (twoFiberProduct (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
      (pi.lift.{v'} fun _ ↦ 𝟙 H)).obj X) :
    ((ofPiDiagonalIso α β p q).hom.as.app X).toNatTrans.app k = k.iso.hom ⟨0⟩ ≫ k.iso.inv ⟨1⟩ := by
  -- The components of the associators are identities; `change` evaluates the composite down to the
  -- component of `fstCompPairIso`.
  change 𝟙 _ ≫ ((fstCompPairIso (p ≫ α) (q ≫ β)).hom.as.app X).toNatTrans.app k ≫ 𝟙 _ = _
  rw [fstCompPairIso_hom_as_app_toNatTrans_app, Category.id_comp]
  -- The last identity lives over an object of `H` that is only definitionally the target of
  -- `k.iso.inv ⟨1⟩`.
  exact Category.comp_id _

/-- The comparison `K ×_{H × H} H ⟶ F ×_H G` from the base change of the diagonal of `H` along
`(p ≫ α, q ≫ β) : K ⟶ H × H` to the 2-fibre product of `α` and `β`: over `X` it sends
`(k, h, ψ)` to `(p k, q k, ψ 0 ≫ (ψ 1)⁻¹)`. Its components are equivalences when `(p, q)`
is an equivalence on fibres (`isEquivalence_ofPiDiagonal_app`). -/
@[expose]
def ofPiDiagonal :
    twoFiberProduct (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
      (pi.lift.{v'} fun _ ↦ 𝟙 H) ⟶ twoFiberProduct α β :=
  lift α β _ _ (ofPiDiagonalIso α β p q)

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

/-- The structure isomorphism of the image of `(k, h, ψ)` under `ofPiDiagonal α β p q` is
`ψ 0 ≫ (ψ 1)⁻¹`. -/
private lemma ofPiDiagonal_obj_iso_hom' :
    (((ofPiDiagonal α β p q).app X).toFunctor.obj k).iso.hom =
      (pairIsoZero k).hom ≫ (pairIsoOne k).inv :=
  ofPiDiagonal_obj_iso_hom k

/-- The component of `ofPiDiagonal α β p q` over `X` is faithful when `(p, q)` is faithful on the
fibre over `X`. -/
instance faithful_ofPiDiagonal_app
    [((p.app X).toFunctor.prod' (q.app X).toFunctor).Faithful] :
    ((ofPiDiagonal α β p q).app X).toFunctor.Faithful where
  map_injective {_ _} _ _ h :=
    pair_hom_ext <| ((p.app X).toFunctor.prod' (q.app X).toFunctor).map_injective
      (Prod.ext (congrArg CategoricalPullback.Hom.fst h) (congrArg CategoricalPullback.Hom.snd h))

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
    -- The compatibility of `φ` with the structure isomorphisms `ψ 0 ≫ (ψ 1)⁻¹`.
    have h : (α.app X).toFunctor.map u ≫ (pairIsoZero l).hom ≫ (pairIsoOne l).inv =
        ((pairIsoZero k).hom ≫ (pairIsoOne k).inv) ≫ (β.app X).toFunctor.map v := by
      have := φ.w
      rw [ofPiDiagonal_obj_iso_hom', ofPiDiagonal_obj_iso_hom'] at this
      exact this
    rw [← h₁, ← h₂] at h
    -- The images of `m` under `p ≫ α` and `q ≫ β` are `α (p m)` and `β (q m)`, definitionally.
    obtain ⟨f, rfl⟩ := (exists_pair_hom_fst_eq_iff m).mpr h
    exact ⟨f, CategoricalPullback.hom_ext h₁ h₂⟩

/-- The component of `ofPiDiagonal α β p q` over `X` is essentially surjective when `(p, q)` is
essentially surjective on the fibre over `X`. -/
instance essSurj_ofPiDiagonal_app [((p.app X).toFunctor.prod' (q.app X).toFunctor).EssSurj] :
    ((ofPiDiagonal α β p q).app X).toFunctor.EssSurj where
  mem_essImage o := by
    -- `(x, y, φ)` is the image of `(k, β y, ψ)` for `k` with `(p k, q k) ≅ (x, y)`.
    obtain ⟨x, y, φ⟩ := o
    -- The structure isomorphism of `o`, with its source and target written through `α` and `β`.
    let φ' : (α.app X).toFunctor.obj x ≅ (β.app X).toFunctor.obj y := φ
    let P := (p.app X).toFunctor.prod' (q.app X).toFunctor
    let ε₁ : (p.app X).toFunctor.obj (P.objPreimage (x, y)) ≅ x :=
      (CategoryTheory.Prod.fst _ _).mapIso (P.objObjPreimageIso (x, y))
    let ε₂ : (q.app X).toFunctor.obj (P.objPreimage (x, y)) ≅ y :=
      (CategoryTheory.Prod.snd _ _).mapIso (P.objObjPreimageIso (x, y))
    -- The components of `(p ≫ α, q ≫ β)` at `P.objPreimage (x, y)` are `α (p k)` and `β (q k)`,
    -- definitionally.
    let ψ (i : ULift.{v'} (Fin 2)) : ((pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦
        ![p ≫ α, q ≫ β] i.down).app X).toFunctor.obj (P.objPreimage (x, y)) i ≅
          (β.app X).toFunctor.obj y :=
      match i with
      | ⟨0⟩ => (α.app X).toFunctor.mapIso ε₁ ≪≫ φ'
      | ⟨1⟩ => (β.app X).toFunctor.mapIso ε₂
    let k : (twoFiberProduct (pi.lift.{v'} fun i : ULift.{v'} (Fin 2) ↦ ![p ≫ α, q ≫ β] i.down)
        (pi.lift.{v'} fun _ ↦ 𝟙 H)).obj X :=
      ⟨P.objPreimage (x, y), (β.app X).toFunctor.obj y,
        Pi.isoMk ψ⟩
    refine ⟨k, ⟨CategoricalPullback.mkIso ε₁ ε₂ ?_⟩⟩
    rw [ofPiDiagonal_obj_iso_hom']
    -- The components of the structure isomorphism of `k` are the `ψ i`, definitionally.
    change (α.app X).toFunctor.map ε₁.hom ≫ φ'.hom =
      (((α.app X).toFunctor.mapIso ε₁ ≪≫ φ').hom ≫ ((β.app X).toFunctor.mapIso ε₂).inv) ≫
        (β.app X).toFunctor.map ε₂.hom
    simp

/-- **A 2-fibre product is a base change of the diagonal.** When `(p, q) : K ⟶ F × G` is an
equivalence on the fibre over `X`, the component over `X` of the comparison
`K ×_{H × H} H ⟶ F ×_H G` is an equivalence. -/
instance isEquivalence_ofPiDiagonal_app
    [hpq : ((p.app X).toFunctor.prod' (q.app X).toFunctor).IsEquivalence] :
    ((ofPiDiagonal α β p q).app X).toFunctor.IsEquivalence where

end ofPiDiagonal

end TauCeti.Stack.twoFiberProduct
