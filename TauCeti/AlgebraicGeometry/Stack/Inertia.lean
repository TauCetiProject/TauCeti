/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.FullyFaithful
public import TauCeti.AlgebraicGeometry.Stack.Pi
public import TauCeti.AlgebraicGeometry.Stack.Representable
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Diagonal.Pi

/-!
# Inertia of a stack in groupoids

The inertia of a stack in groupoids is the 2-fibre product of its diagonal with itself.
The projection to the original stack is representable by algebraic spaces whenever the
diagonal is representable by algebraic spaces.

An object of the inertia `I_X` over a scheme `T` is a triple `(x, x', φ)` of objects `x, x'` of
`X` over `T` and two isomorphisms `φ i : x ≅ x'`, indexed by `i : ULift (Fin 2)`; up to
isomorphism, it is an object `x` with the automorphism `(φ 0)⁻¹ ∘ φ 1`. A morphism
`f : X ⟶ Y` induces `inertia.map f : I_X ⟶ I_Y`, sending `(x, x', φ)` to `(f x, f x', f φ)`,
over `f`.

The main result compares the inertia along `f` with the base change of the inertia of `Y`: when
`f` is fully faithful on every fibre, for instance a monomorphism, the induced morphism
`I_X ⟶ I_Y ×_Y X` is a fiberwise equivalence (Stacks, Lemma 101.5.6). Thus the automorphisms of
an object `x` of `X` are those of `f x`.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.inertia.map`: the morphism of inertias induced by a
  morphism of stacks in groupoids.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.inertia.toTwoFiberProduct`: the comparison morphism
  `I_X ⟶ I_Y ×_Y X`.
* `StackInGroupoids.Hom.IsFiberwiseFullyFaithful.isFiberwiseEquiv_inertia_toTwoFiberProduct`:
  for a fiberwise fully faithful `f`, the comparison `I_X ⟶ I_Y ×_Y X` is a fiberwise
  equivalence.

## References

* [Stacks Project, Lemma 4.34.1](https://stacks.math.columbia.edu/tag/034H)
* [Stacks Project, Lemma 101.5.1](https://stacks.math.columbia.edu/tag/050Q)
* Stacks Project, Morphisms of Stacks, Lemma 101.5.6
-/

public noncomputable section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

universe u

variable (X : StackInGroupoids.{u})

/-- The inertia of a stack in groupoids is the 2-fibre product of its diagonal with itself. -/
abbrev inertia : StackInGroupoids.{u} :=
  twoFiberProduct (diagonal X) (diagonal X)

namespace inertia

/-- The forgetful morphism from the inertia to the original stack. -/
@[expose]
def π : (inertia X).Hom X :=
  Stack.twoFiberProduct.fst.{u + 1, u} (diagonal X) (diagonal X)

/-- The inertia projection is the first projection of the diagonal self-pullback. -/
theorem π_eq : π X = Stack.twoFiberProduct.fst.{u + 1, u} (diagonal X) (diagonal X) := by
  unfold π
  rfl

/-- A representable diagonal gives a representable inertia projection. -/
theorem representable (h : IsRepresentableBySpaces (diagonal X)) :
    IsRepresentableBySpaces (π X) :=
  h.baseChange (diagonal X)

/-! ### Morphisms in the fibres of the inertia -/

section Fibre

variable {X} {T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ}

/-- A morphism `(x, x', φ) ⟶ (y, y', ψ)` in a fibre of the inertia is a pair of morphisms
`a : x ⟶ y` and `b : x' ⟶ y'` intertwining each of the two isomorphisms. -/
@[reassoc]
lemma hom_w_apply {k l : (inertia X).toSchPseudofunctor.obj T} (m : k ⟶ l)
    (i : ULift.{u} (Fin 2)) : m.fst ≫ l.iso.hom i = k.iso.hom i ≫ m.snd :=
  congrFun m.w i

/-- The morphism `(x, x', φ) ⟶ (y, y', ψ)` in a fibre of the inertia given by morphisms
`a : x ⟶ y` and `b : x' ⟶ y'` with `a ≫ ψ i = φ i ≫ b` for both `i`. -/
def homMk {k l : (inertia X).toSchPseudofunctor.obj T} (a : k.fst ⟶ l.fst) (b : k.snd ⟶ l.snd)
    (w : ∀ i, a ≫ l.iso.hom i = k.iso.hom i ≫ b) : k ⟶ l :=
  ⟨a, b, funext w⟩

@[simp]
lemma homMk_fst {k l : (inertia X).toSchPseudofunctor.obj T} (a : k.fst ⟶ l.fst)
    (b : k.snd ⟶ l.snd) (w : ∀ i, a ≫ l.iso.hom i = k.iso.hom i ≫ b) : (homMk a b w).fst = a :=
  (rfl)

@[simp]
lemma homMk_snd {k l : (inertia X).toSchPseudofunctor.obj T} (a : k.fst ⟶ l.fst)
    (b : k.snd ⟶ l.snd) (w : ∀ i, a ≫ l.iso.hom i = k.iso.hom i ≫ b) : (homMk a b w).snd = b :=
  (rfl)

end Fibre

/-! ### Functoriality -/

variable {X} {Y : StackInGroupoids.{u}}

/-- The `i`-th isomorphism between the two projections of the inertia: over a scheme its
component at `(x, x', φ)` is `φ i : x ≅ x'`. -/
def fstIsoSnd (X : StackInGroupoids.{u}) (i : ULift.{u} (Fin 2)) :
    Stack.twoFiberProduct.fst.{u + 1, u} (diagonal X) (diagonal X) ≅
      Stack.twoFiberProduct.snd.{u + 1, u} (diagonal X) (diagonal X) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (Stack.pi.liftCompπ (fun _ ↦ 𝟙 X.toSchPseudofunctor) i).symm ≪≫
    Stack.twoFiberProduct.fstCompπIsoSnd (diagonal X) i

/-- The component of `inertia.fstIsoSnd X i` at `(x, x', φ)` is `φ i`. -/
@[simp]
lemma fstIsoSnd_hom_as_app_toNatTrans_app (X : StackInGroupoids.{u})
    (i : ULift.{u} (Fin 2)) (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (k : (inertia X).toSchPseudofunctor.obj T) :
    ((fstIsoSnd X i).hom.as.app T).toNatTrans.app k = k.iso.hom i := by
  -- The unitor and the components of `liftCompπ` are identities, which `simp` does not evaluate
  -- here: the target of `diagonal X` is the stack `pi`, which is the product `Stack.pi` of `π`
  -- only after unfolding.
  change 𝟙 _ ≫ 𝟙 _ ≫
    ((Stack.twoFiberProduct.fstCompπIsoSnd (diagonal X) i).hom.as.app T).toNatTrans.app k = _
  rw [Category.id_comp, Category.id_comp]
  exact Stack.twoFiberProduct.fstCompπIsoSnd_hom_as_app_toNatTrans_app _ i T k

/-- The component of the inverse of `inertia.fstIsoSnd X i` at `(x, x', φ)` is `(φ i)⁻¹`. -/
@[simp]
lemma fstIsoSnd_inv_as_app_toNatTrans_app (X : StackInGroupoids.{u})
    (i : ULift.{u} (Fin 2)) (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (k : (inertia X).toSchPseudofunctor.obj T) :
    ((fstIsoSnd X i).inv.as.app T).toNatTrans.app k = k.iso.inv i := by
  -- The component of the inverse is the inverse of the component `φ i` of the `hom`.
  have h : ((fstIsoSnd X i).hom.as.app T).toNatTrans.app k ≫
      ((fstIsoSnd X i).inv.as.app T).toNatTrans.app k = 𝟙 _ :=
    congrArg (fun m ↦ (m.as.app T).toNatTrans.app k) (fstIsoSnd X i).hom_inv_id
  rw [fstIsoSnd_hom_as_app_toNatTrans_app] at h
  exact (Iso.hom_comp_eq_id (Pi.isoApp k.iso i)).1 h

variable (f : X.Hom Y)

/-- The 2-cell `(fst ≫ f) ≫ Δ_Y ≅ (snd ≫ f) ≫ Δ_Y` defining `inertia.map f`, with components
`f φ i` at `(x, x', φ)` (`inertia.map_obj_iso_hom_apply`). -/
def mapIso :
    (Stack.twoFiberProduct.fst.{u + 1, u} (diagonal X) (diagonal X) ≫ f) ≫ diagonal Y ≅
      (Stack.twoFiberProduct.snd.{u + 1, u} (diagonal X) (diagonal X) ≫ f) ≫ diagonal Y :=
  Stack.pi.isoMk fun i ↦ α_ _ _ _ ≪≫
    whiskerLeftIso _ (Stack.pi.liftCompπ (fun _ ↦ 𝟙 Y.toSchPseudofunctor) i) ≪≫ ρ_ _ ≪≫
    whiskerRightIso (fstIsoSnd X i) f ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ (Stack.pi.liftCompπ (fun _ ↦ 𝟙 Y.toSchPseudofunctor) i).symm ≪≫ (α_ _ _ _).symm

/-- The morphism of inertias induced by a morphism `f : X ⟶ Y` of stacks in groupoids: over a
scheme it sends `(x, x', φ)` to `(f x, f x', f φ)`. -/
@[expose]
def map : (inertia X).Hom (inertia Y) :=
  Stack.twoFiberProduct.lift.{u + 1, u} (diagonal Y) (diagonal Y) _ _ (mapIso f)

variable (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
  (k : (inertia X).toSchPseudofunctor.obj T)

@[simp]
lemma map_obj_fst : (((map f).app T).toFunctor.obj k).fst = (f.app T).toFunctor.obj k.fst :=
  (rfl)

@[simp]
lemma map_obj_snd : (((map f).app T).toFunctor.obj k).snd = (f.app T).toFunctor.obj k.snd :=
  (rfl)

/-- The isomorphisms of the image of `(x, x', φ)` under `inertia.map f` are the `f φ i`. -/
@[simp]
lemma map_obj_iso_hom_apply (i : ULift.{u} (Fin 2)) :
    (((map f).app T).toFunctor.obj k).iso.hom i = (f.app T).toFunctor.map (k.iso.hom i) := by
  -- As in `fstIsoSnd_hom_as_app_toNatTrans_app`, the components of the structure cells are
  -- identities which `simp` does not evaluate.
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (f.app T).toFunctor.map
    (((fstIsoSnd X i).hom.as.app T).toNatTrans.app k) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id, fstIsoSnd_hom_as_app_toNatTrans_app]
  -- The two sides differ in how the fibre of the product of copies of `X` is presented.
  rfl

/-- The inverse isomorphisms of the image of `(x, x', φ)` under `inertia.map f` are the
`f (φ i)⁻¹`. -/
@[simp]
lemma map_obj_iso_inv_apply (i : ULift.{u} (Fin 2)) :
    (((map f).app T).toFunctor.obj k).iso.inv i = (f.app T).toFunctor.map (k.iso.inv i) :=
  -- The `i`-th components of the two isomorphisms have the same `hom` by
  -- `map_obj_iso_hom_apply`, hence the same `inv`.
  congrArg Iso.inv (Iso.ext (α := Pi.isoApp (((map f).app T).toFunctor.obj k).iso i)
    (β := (f.app T).toFunctor.mapIso (Pi.isoApp k.iso i)) (map_obj_iso_hom_apply f T k i))

@[simp]
lemma map_map_fst {k l : (inertia X).toSchPseudofunctor.obj T} (m : k ⟶ l) :
    (((map f).app T).toFunctor.map m).fst = (f.app T).toFunctor.map m.fst :=
  (rfl)

@[simp]
lemma map_map_snd {k l : (inertia X).toSchPseudofunctor.obj T} (m : k ⟶ l) :
    (((map f).app T).toFunctor.map m).snd = (f.app T).toFunctor.map m.snd :=
  (rfl)

/-- The morphism of inertias induced by `f` lies over `f`. -/
def mapCompπ :
    (map f ≫ π Y : (inertia X).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) ≅
      (π X ≫ f : (inertia X).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) :=
  Stack.twoFiberProduct.liftCompFst.{u + 1, u} (diagonal Y) (diagonal Y) _ _ (mapIso f)

/-- The components of `inertia.mapCompπ f` are identities. -/
@[simp]
lemma mapCompπ_hom_as_app_toNatTrans_app :
    ((mapCompπ f).hom.as.app T).toNatTrans.app k = 𝟙 ((f.app T).toFunctor.obj k.fst) :=
  (rfl)

/-- The components of the inverse of `inertia.mapCompπ f` are identities. -/
@[simp]
lemma mapCompπ_inv_as_app_toNatTrans_app :
    ((mapCompπ f).inv.as.app T).toNatTrans.app k = 𝟙 ((f.app T).toFunctor.obj k.fst) :=
  (rfl)

/-! ### Comparison with the base change of the inertia -/

/-- The comparison morphism `I_X ⟶ I_Y ×_Y X` from the inertia of `X` to the base change along
`f : X ⟶ Y` of the inertia of `Y`, induced by `inertia.map f` and the projection `I_X ⟶ X`:
over a scheme it sends `(x, x', φ)` to `((f x, f x', f φ), x)`. -/
@[expose]
def toTwoFiberProduct : (inertia X).Hom (twoFiberProduct (π Y) f) :=
  Stack.twoFiberProduct.lift.{u + 1, u} (π Y) f (map f) (π X) (mapCompπ f)

@[simp]
lemma toTwoFiberProduct_obj_fst :
    (((toTwoFiberProduct f).app T).toFunctor.obj k).fst = ((map f).app T).toFunctor.obj k :=
  (rfl)

@[simp]
lemma toTwoFiberProduct_obj_snd : (((toTwoFiberProduct f).app T).toFunctor.obj k).snd = k.fst :=
  (rfl)

/-- The image of an object of `I_X` under the comparison lies over its image in `X` through the
identity of its image in `Y`. -/
@[simp]
lemma toTwoFiberProduct_obj_iso_hom :
    (((toTwoFiberProduct f).app T).toFunctor.obj k).iso.hom = 𝟙 ((f.app T).toFunctor.obj k.fst) :=
  (rfl)

/-- The inverse of the structure isomorphism of the image of an object of `I_X` under the
comparison is the identity of its image in `Y`. -/
@[simp]
lemma toTwoFiberProduct_obj_iso_inv :
    (((toTwoFiberProduct f).app T).toFunctor.obj k).iso.inv = 𝟙 ((f.app T).toFunctor.obj k.fst) :=
  (rfl)

@[simp]
lemma toTwoFiberProduct_map_fst {k l : (inertia X).toSchPseudofunctor.obj T} (m : k ⟶ l) :
    (((toTwoFiberProduct f).app T).toFunctor.map m).fst = ((map f).app T).toFunctor.map m :=
  (rfl)

@[simp]
lemma toTwoFiberProduct_map_snd {k l : (inertia X).toSchPseudofunctor.obj T} (m : k ⟶ l) :
    (((toTwoFiberProduct f).app T).toFunctor.map m).snd = m.fst :=
  (rfl)

/-- The first projection of `inertia.toTwoFiberProduct f` is `inertia.map f`. -/
def toTwoFiberProductCompFst :
    (toTwoFiberProduct f ≫ Stack.twoFiberProduct.fst.{u + 1, u} (π Y) f :
        (inertia X).toSchPseudofunctor ⟶ (inertia Y).toSchPseudofunctor) ≅ map f :=
  Stack.twoFiberProduct.liftCompFst.{u + 1, u} (π Y) f (map f) (π X) (mapCompπ f)

/-- The second projection of `inertia.toTwoFiberProduct f` is the projection `I_X ⟶ X`. -/
def toTwoFiberProductCompSnd :
    (toTwoFiberProduct f ≫ Stack.twoFiberProduct.snd.{u + 1, u} (π Y) f :
        (inertia X).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ π X :=
  Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (π Y) f (map f) (π X) (mapCompπ f)

/-- The components of `inertia.toTwoFiberProductCompFst f` are identities. -/
@[simp]
lemma toTwoFiberProductCompFst_hom_as_app_toNatTrans_app :
    ((toTwoFiberProductCompFst f).hom.as.app T).toNatTrans.app k =
      𝟙 (((map f).app T).toFunctor.obj k) :=
  (rfl)

/-- The components of the inverse of `inertia.toTwoFiberProductCompFst f` are identities. -/
@[simp]
lemma toTwoFiberProductCompFst_inv_as_app_toNatTrans_app :
    ((toTwoFiberProductCompFst f).inv.as.app T).toNatTrans.app k =
      𝟙 (((map f).app T).toFunctor.obj k) :=
  (rfl)

/-- The components of `inertia.toTwoFiberProductCompSnd f` are identities. -/
@[simp]
lemma toTwoFiberProductCompSnd_hom_as_app_toNatTrans_app :
    ((toTwoFiberProductCompSnd f).hom.as.app T).toNatTrans.app k = 𝟙 k.fst :=
  (rfl)

/-- The components of the inverse of `inertia.toTwoFiberProductCompSnd f` are identities. -/
@[simp]
lemma toTwoFiberProductCompSnd_inv_as_app_toNatTrans_app :
    ((toTwoFiberProductCompSnd f).inv.as.app T).toNatTrans.app k = 𝟙 k.fst :=
  (rfl)

/-- Over a scheme where `f` is faithful, so is the comparison `I_X ⟶ I_Y ×_Y X`. -/
instance faithful_toTwoFiberProduct_app [(f.app T).toFunctor.Faithful] :
    ((toTwoFiberProduct f).app T).toFunctor.Faithful where
  map_injective {_ _} _ _ h :=
    CategoricalPullback.hom_ext (congrArg (fun m ↦ m.snd) h)
      ((f.app T).toFunctor.map_injective (congrArg (fun m ↦ m.fst.snd) h))

/-- Over a scheme where `f` is fully faithful, the comparison `I_X ⟶ I_Y ×_Y X` is full. -/
instance full_toTwoFiberProduct_app [(f.app T).toFunctor.Full] [(f.app T).toFunctor.Faithful] :
    ((toTwoFiberProduct f).app T).toFunctor.Full where
  map_surjective {k l} m := by
    -- A morphism `((a, b), c)` of images has `a = f c`, and is the image of `(c, f⁻¹ b)`.
    -- Destructuring removes the projections from objects of the inertia, whose fibres are
    -- categorical pullbacks only after unfolding.
    obtain ⟨x, x', φ⟩ := k
    obtain ⟨y, y', ψ⟩ := l
    obtain ⟨⟨a, b, w₁⟩, c, w⟩ := m
    -- The structure isomorphisms of the images are identities, so `w` says `a = f c`.
    have h : a ≫ 𝟙 _ = 𝟙 _ ≫ (f.app T).toFunctor.map c := w
    obtain rfl : a = (f.app T).toFunctor.map c := by simpa using h
    have hw (i : ULift.{u} (Fin 2)) :
        (f.app T).toFunctor.map c ≫ (f.app T).toFunctor.map (ψ.hom i) =
          (f.app T).toFunctor.map (φ.hom i) ≫ b := by
      -- `w₁` at `i`, once the components of `Δ_Y` and of composites in the product of copies of
      -- `Y` are evaluated, which holds only definitionally.
      have h₁ : (f.app T).toFunctor.map c ≫ (((map f).app T).toFunctor.obj ⟨y, y', ψ⟩).iso.hom i =
          (((map f).app T).toFunctor.obj ⟨x, x', φ⟩).iso.hom i ≫ b := congrFun w₁ i
      rwa [map_obj_iso_hom_apply f T ⟨y, y', ψ⟩ i, map_obj_iso_hom_apply f T ⟨x, x', φ⟩ i] at h₁
    refine ⟨homMk c ((f.app T).toFunctor.preimage b) fun i ↦
      (f.app T).toFunctor.map_injective ?_, ?_⟩
    · -- The composites are taken in the fibre of `X` only after unfolding the diagonal, so `rw`
      -- and `simp` find no `Functor.map_comp` redex here, and it is applied as a term: the goal is
      -- `hw i` with `b` replaced by `f (f⁻¹ b)`.
      exact ((f.app T).toFunctor.map_comp _ _).trans ((hw i).trans
        ((congrArg (_ ≫ ·) ((f.app T).toFunctor.map_preimage b).symm).trans
          ((f.app T).toFunctor.map_comp _ _).symm))
    · exact CategoricalPullback.hom_ext
        (CategoricalPullback.hom_ext rfl ((f.app T).toFunctor.map_preimage b)) rfl

/-- Over a scheme where `f` is fully faithful, the comparison `I_X ⟶ I_Y ×_Y X` is essentially
surjective. -/
instance essSurj_toTwoFiberProduct_app [(f.app T).toFunctor.Full]
    [(f.app T).toFunctor.Faithful] : ((toTwoFiberProduct f).app T).toFunctor.EssSurj where
  mem_essImage z := by
    -- `((y, y', ψ), x, θ : y ≅ f x)` is isomorphic to the image of `(x, x, φ)`, where
    -- `f (φ i) = θ⁻¹ ≫ ψ i ≫ ψ 0⁻¹ ≫ θ`.
    obtain ⟨⟨y, y', ψ⟩, x, θ⟩ := z
    let θ' : y ≅ (f.app T).toFunctor.obj x := θ
    let ψ' (i : ULift.{u} (Fin 2)) : y ≅ y' := Pi.isoApp ψ i
    let χ : (f.app T).toFunctor.obj x ≅ y' := θ'.symm ≪≫ ψ' ⟨0⟩
    let φ : (diagonal X |>.app T).toFunctor.obj x ≅ (diagonal X |>.app T).toFunctor.obj x :=
      Pi.isoMk fun i ↦ (Functor.FullyFaithful.ofFullyFaithful (f.app T).toFunctor).preimageIso
        (θ'.symm ≪≫ ψ' i ≪≫ χ.symm)
    refine ⟨⟨x, x, φ⟩, ⟨CategoricalPullback.mkIso (CategoricalPullback.mkIso θ'.symm χ ?_)
      (Iso.refl x) ?_⟩⟩
    · -- The components of morphisms in the product of copies of `Y` are evaluated, and the
      -- isomorphisms of `φ` are preimages, only definitionally.
      funext i
      change θ'.inv ≫ (ψ' i).hom = _
      refine Eq.trans ?_ (congrArg (· ≫ χ.hom) (map_obj_iso_hom_apply f T ⟨x, x, φ⟩ i)).symm
      change _ = (f.app T).toFunctor.map ((Functor.FullyFaithful.ofFullyFaithful _).preimage
        (θ'.symm ≪≫ ψ' i ≪≫ χ.symm).hom) ≫ χ.hom
      simp
    · -- The structure isomorphism of the image is an identity, only definitionally.
      change θ'.inv ≫ θ'.hom = 𝟙 _ ≫ (f.app T).toFunctor.map (𝟙 x)
      simp

end inertia

/-- **Inertia of a fully faithful morphism.** For a fiberwise fully faithful morphism
`f : X ⟶ Y` of stacks in groupoids, in particular a monomorphism, the comparison morphism
`I_X ⟶ I_Y ×_Y X` is a fiberwise equivalence: the inertia of `X` is the base change of the inertia
of `Y` (Stacks, Lemma 101.5.6). -/
theorem Hom.IsFiberwiseFullyFaithful.isFiberwiseEquiv_inertia_toTwoFiberProduct
    {X Y : StackInGroupoids.{u}} {f : X.Hom Y} (hf : f.IsFiberwiseFullyFaithful) :
    Hom.IsFiberwiseEquiv (Y := twoFiberProduct (inertia.π Y) f) (inertia.toTwoFiberProduct f) :=
  (Hom.isFiberwiseEquiv_iff _).2 fun T ↦
    have := ((Hom.isFiberwiseFullyFaithful_iff f).1 hf T).1
    have := ((Hom.isFiberwiseFullyFaithful_iff f).1 hf T).2
    { }

end TauCeti.AlgebraicGeometry.StackInGroupoids
