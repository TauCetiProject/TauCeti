/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.FiberedCategory.HasFibers
public import TauCeti.CategoryTheory.Category.ULift
public import TauCeti.CategoryTheory.FiberedCategory.Fiber
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration
import TauCeti.CategoryTheory.Equivalence.Trans

/-!
# Fiberwise equivalence criterion and equivalences of fibered categories

Given a strictly commuting square `w : F ⋙ q = p ⋙ f` of functors, `F` restricts to fiber
functors `CategoryTheory.Functor.Fiber.mapSquare w S : Fiber p S ⥤ Fiber q (f.obj S)`.

This module develops two closely related pieces of fibered-category theory:

1. **Fiberwise detection of equivalences**: when `p` is prefibered, `q` is an isofibration,
   `f` is an equivalence, and `F` sends `p`-cartesian morphisms to `q`-cartesian morphisms, `F` is
   an equivalence whenever every fiber functor `Fiber.mapSquare w S` is an equivalence.
2. **Strictly compatible equivalences (`CompatibleEquivalence`)**: an equivalence `𝒳 ≌ 𝒴`
   commuting strictly with a base equivalence `e₀ : 𝒮 ≌ 𝒯` on both functors and lifts of units
   and counits preserves and reflects strongly cartesian and strongly cocartesian morphisms,
   transports `IsFibered` and `IsFibered p.op` whenever both projections are isofibrations, and
   induces equivalences on all fibers when `p` is an isofibration. Conversely, when `p` is
   prefibered and `p`, `q` are isofibrations (in particular, between fibrations), a functor `F`
   over `f` extends to a `CompatibleEquivalence` iff `f` is an equivalence, `F` preserves
   cartesian morphisms, and every fiber functor `Fiber.mapSquare w S` is an equivalence; dually,
   when `p.op` is prefibered and `p`, `q` are isofibrations (in particular, between opfibrations),
   a functor `F` over `f` extends to a `CompatibleEquivalence` iff `f` is an equivalence, `F`
   preserves cocartesian morphisms, and every fiber functor `Fiber.mapSquare w S` is an equivalence
   (Grothendieck–Raynaud *SGA 1* Exposé VI; Shulman, *Framed bicategories and monoidal fibrations*,
   Propositions 7.5, 7.7, and Corollary 7.9).

Sharpness examples in `TauCeti.CategoryTheory.FiberedCategory.Fibered.Equivalence.Examples` show
that `IsIsofibration` cannot be dropped from either transfer of fibrations or the fiberwise
essential-surjectivity criterion.

## Main declarations

* `CategoryTheory.Functor.isEquivalence_of_mapSquare`: `F` is an equivalence from cartesian
  preservation, `p.IsPreFibered`, `q.IsIsofibration`, `f.IsEquivalence`, and fiberwise
  equivalences.
* `CategoryTheory.Functor.isEquivalence_mapSquare`: conversely, if `p` is an isofibration, `F` is an
  equivalence and `f` is fully faithful, then `F` restricts to equivalences on all fibers.
* `CategoryTheory.Functor.Fiber.isEquivalence_mapSquare_asSmall`: the fibers of a functor are
  equivalent to those of its conjugate by `AsSmall.down` and `AsSmall.up`, without any assumption on
  the functor.
* `CategoryTheory.Functor.CompatibleEquivalence`: equivalence `𝒳 ≌ 𝒴` strictly compatible
  with `e₀ : 𝒮 ≌ 𝒯`.
* `CategoryTheory.Functor.CompatibleEquivalence.isStronglyCartesian_map_iff` and
  `CategoryTheory.Functor.CompatibleEquivalence.isStronglyCocartesian_map_iff`: invariance of
  strongly cartesian and strongly cocartesian morphisms.
* `CategoryTheory.Functor.CompatibleEquivalence.isFibered_iff_of_isIsofibration` and
  `CategoryTheory.Functor.CompatibleEquivalence.isFibered_op_iff_of_isIsofibration`: transfer of
  fibrations and opfibrations across a compatible equivalence of isofibrations.
* `CategoryTheory.Functor.CompatibleEquivalence.exists_compatibleEquivalence_iff` and
  `CompatibleEquivalence.exists_compatibleEquivalence_iff_of_isPreFibered_op`:
  full fiberwise equivalence criteria for fibrations and opfibrations.

## References

* A. Grothendieck and M. Raynaud, *SGA 1* (Exposé VI).
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §7.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Category IsHomLift Opposite

namespace CategoryTheory

namespace Functor

section FiberCriteria

variable {𝒮 𝒯 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒯] [Category* 𝒳] [Category* 𝒴]
variable {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯}

/-- A cartesian functor from a prefibered category over a faithful base functor that is faithful on
all fibers is faithful. -/
lemma faithful_of_mapSquare (w : F ⋙ q = p ⋙ f) [p.IsPreFibered] [f.Faithful]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (f.map u) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.mapSquare w S).Faithful) : F.Faithful where
  map_injective {a b g₁ g₂} h := by
    let _inst : HasFibers p := HasFibers.canonical p
    have hu : p.map g₁ = p.map g₂ := f.map_injective <| by
      have := IsHomLift.map_of_comp_eq w (p.map g₁) g₁
      have := IsHomLift.map_of_comp_eq w (p.map g₂) g₂
      exact (IsHomLift.fac q (f.map (p.map g₁)) (F.map g₁)).trans
        (by simpa [h] using (IsHomLift.fac q (f.map (p.map g₂)) (F.map g₂)).symm)
    let ψ := IsPreFibered.pullbackMap (p := p) (a := b) rfl (p.map g₁)
    let a' : Fiber p (p.obj a) := Fiber.mk rfl
    let b' : Fiber p (p.obj a) :=
      Fiber.mk (IsPreFibered.pullbackObj_proj (p := p) rfl (p.map g₁))
    let ψ' : Fiber.fiberInclusion.obj b' ⟶ b := ψ
    have : p.IsCartesian (p.map g₁) ψ' := inferInstanceAs (p.IsCartesian (p.map g₁) ψ)
    let g₁' : Fiber.fiberInclusion.obj a' ⟶ b := g₁
    let g₂' : Fiber.fiberInclusion.obj a' ⟶ b := g₂
    have : p.IsHomLift (p.map g₁) g₁' := IsHomLift.map g₁
    have : p.IsHomLift (p.map g₁) g₂' := hu ▸ IsHomLift.map g₂
    let k₁ : a' ⟶ b' := HasFibers.inducedMap (p := p) (b := a') (b' := b') (p.map g₁) ψ' g₁'
    let k₂ : a' ⟶ b' := HasFibers.inducedMap (p := p) (b := a') (b' := b') (p.map g₁) ψ' g₂'
    have hk₁_fac : Fiber.fiberInclusion.map k₁ ≫ ψ' = g₁' :=
      HasFibers.inducedMap_comp (p := p) (b := a') (b' := b') (p.map g₁) ψ' g₁'
    have hk₂_fac : Fiber.fiberInclusion.map k₂ ≫ ψ' = g₂' :=
      HasFibers.inducedMap_comp (p := p) (b := a') (b' := b') (p.map g₁) ψ' g₂'
    have hk₁_F : F.map (Fiber.fiberInclusion.map k₁) ≫ F.map ψ' = F.map g₁' :=
      (F.map_comp (Fiber.fiberInclusion.map k₁) ψ').symm.trans (congrArg F.map hk₁_fac)
    have hk₂_F : F.map (Fiber.fiberInclusion.map k₂) ≫ F.map ψ' = F.map g₂' :=
      (F.map_comp (Fiber.fiberInclusion.map k₂) ψ').symm.trans (congrArg F.map hk₂_fac)
    have hq : q.IsCartesian (f.map (p.map g₁)) (F.map ψ') := hcart (p.map g₁) ψ'
    have hq₁ : q.IsHomLift (𝟙 (f.obj (p.obj a))) (F.map (Fiber.fiberInclusion.map k₁)) :=
      IsHomLift.map_lift_id_of_comp_eq w (Fiber.fiberInclusion.map k₁)
    have hq₂ : q.IsHomLift (𝟙 (f.obj (p.obj a))) (F.map (Fiber.fiberInclusion.map k₂)) :=
      IsHomLift.map_lift_id_of_comp_eq w (Fiber.fiberInclusion.map k₂)
    have hk : k₁ = k₂ := (hfib (p.obj a)).map_injective <| Fiber.hom_ext <| by
      rw [Fiber.fiberInclusion_map_mapSquare_map, Fiber.fiberInclusion_map_mapSquare_map]
      exact IsCartesian.ext q (f.map (p.map g₁)) (F.map ψ')
        (F.map (Fiber.fiberInclusion.map k₁)) (F.map (Fiber.fiberInclusion.map k₂))
        (hk₁_F.trans (h.trans hk₂_F.symm))
    exact (hk₁_fac.symm.trans (congrArg (fun k => Fiber.fiberInclusion.map k ≫ ψ') hk)).trans
      hk₂_fac

/-- A cartesian functor from a prefibered category over a full base functor that is full on all
fibers is full. -/
lemma full_of_mapSquare (w : F ⋙ q = p ⋙ f) [p.IsPreFibered] [f.Full]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (f.map u) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.mapSquare w S).Full) : F.Full where
  map_surjective {a b} φ := by
    let _inst : HasFibers q := HasFibers.canonical q
    let u₀ : f.obj (p.obj a) ⟶ f.obj (p.obj b) :=
      eqToHom (Functor.congr_obj w a).symm ≫ q.map φ ≫ eqToHom (Functor.congr_obj w b)
    let u : p.obj a ⟶ p.obj b := f.preimage u₀
    have hφlift : q.IsHomLift (f.map u) φ :=
      IsHomLift.of_commsq q (f.map u) φ (Functor.congr_obj w a) (Functor.congr_obj w b)
        (by simp [u, u₀])
    let ψ := IsPreFibered.pullbackMap (p := p) (a := b) rfl u
    let a' : Fiber p (p.obj a) := Fiber.mk rfl
    let b' : Fiber p (p.obj a) := Fiber.mk (IsPreFibered.pullbackObj_proj (p := p) rfl u)
    let ψ' : Fiber.fiberInclusion.obj b' ⟶ b := ψ
    have : p.IsCartesian u ψ' := inferInstanceAs (p.IsCartesian u ψ)
    let Fψ : Fiber.fiberInclusion.obj ((Fiber.mapSquare w (p.obj a)).obj b') ⟶ F.obj b :=
      F.map ψ'
    have hq : q.IsCartesian (f.map u) Fψ := hcart u ψ'
    let φ' : Fiber.fiberInclusion.obj ((Fiber.mapSquare w (p.obj a)).obj a') ⟶ F.obj b := φ
    have hφ'lift : q.IsHomLift (f.map u) φ' := hφlift
    let χ' : (Fiber.mapSquare w (p.obj a)).obj a' ⟶ (Fiber.mapSquare w (p.obj a)).obj b' :=
      HasFibers.inducedMap (p := q)
        (b := (Fiber.mapSquare w (p.obj a)).obj a')
        (b' := (Fiber.mapSquare w (p.obj a)).obj b') (f.map u) Fψ φ'
    obtain ⟨k, hk⟩ := (hfib (p.obj a)).map_surjective χ'
    let k' : a ⟶ IsPreFibered.pullbackObj (p := p) (a := b) rfl u :=
      Fiber.fiberInclusion.map k
    refine ⟨k' ≫ ψ, ?_⟩
    have hfac : F.map (Fiber.fiberInclusion.map k) ≫ Fψ = φ' := by
      rw [← Fiber.fiberInclusion_map_mapSquare_map w (p.obj a) k, hk]
      exact HasFibers.inducedMap_comp (p := q)
        (b := (Fiber.mapSquare w (p.obj a)).obj a')
        (b' := (Fiber.mapSquare w (p.obj a)).obj b') (f.map u) Fψ φ'
    exact (F.map_comp k' ψ).trans hfac

private structure FiberPreimageLift {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯}
    (S : 𝒮) (y : 𝒴) (i : f.obj S ≅ q.obj y) where
  obj : Fiber p S
  iso : F.obj obj.val ≅ y
  isHomLift : q.IsHomLift i.hom iso.hom

private noncomputable def mkFiberPreimageLift (w : F ⋙ q = p ⋙ f) [q.IsIsofibration]
    {S : 𝒮} [(Fiber.mapSquare w S).EssSurj] {y : 𝒴} (i : f.obj S ≅ q.obj y) :
    FiberPreimageLift (p := p) (q := q) (F := F) S y i := by
  let φ₁ := IsIsofibration.exists_iso_lift q (R := f.obj S) rfl i
  let y₀ : 𝒴 := φ₁.choose
  let e₁ : y₀ ≅ y := φ₁.choose_spec.choose
  have he₁ : q.IsHomLift i.hom e₁.hom := φ₁.choose_spec.choose_spec
  let y₀_fib : Fiber q (f.obj S) := Fiber.mk (IsHomLift.domain_eq q i.hom e₁.hom)
  let x_fib : Fiber p S := (Fiber.mapSquare w S).objPreimage y₀_fib
  let e₂ : F.obj x_fib.val ≅ y₀ :=
    Fiber.fiberInclusion.mapIso ((Fiber.mapSquare w S).objObjPreimageIso y₀_fib)
  have he₂ : q.IsHomLift (𝟙 (f.obj S)) e₂.hom :=
    ((Fiber.mapSquare w S).objObjPreimageIso y₀_fib).hom.property
  exact
    { obj := x_fib
      iso := e₂ ≪≫ e₁
      isHomLift := by
        simpa using (inferInstance : q.IsHomLift (𝟙 (f.obj S) ≫ i.hom) (e₂.hom ≫ e₁.hom)) }

/-- When `q` is an isofibration and `f` is essentially surjective, essential surjectivity on all
fibers implies essential surjectivity of `F`. -/
lemma essSurj_of_mapSquare (w : F ⋙ q = p ⋙ f) [q.IsIsofibration] [f.EssSurj]
    (hfib : ∀ S : 𝒮, (Fiber.mapSquare w S).EssSurj) : F.EssSurj where
  mem_essImage y :=
    let S := f.objPreimage (q.obj y)
    have := hfib S
    let d := mkFiberPreimageLift w (f.objObjPreimageIso (q.obj y))
    ⟨d.obj.val, ⟨d.iso⟩⟩

/-- Fiberwise detection of equivalences: a cartesian functor over a base equivalence, from a
prefibered category to an isofibration, is an equivalence when every fiber functor is an
equivalence. -/
lemma isEquivalence_of_mapSquare (w : F ⋙ q = p ⋙ f) [p.IsPreFibered] [q.IsIsofibration]
    [f.IsEquivalence]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (f.map u) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.mapSquare w S).IsEquivalence) : F.IsEquivalence :=
  have : F.Faithful := faithful_of_mapSquare w hcart fun _ => inferInstance
  have : F.Full := full_of_mapSquare w hcart fun _ => inferInstance
  have : F.EssSurj := essSurj_of_mapSquare w fun _ => inferInstance
  {}

/-- Conversely, an equivalence over a fully faithful base functor, out of an isofibration, restricts
to an equivalence on every fiber. -/
lemma isEquivalence_mapSquare (w : F ⋙ q = p ⋙ f) [p.IsIsofibration] [F.IsEquivalence] [f.Full]
    [f.Faithful] (S : 𝒮) : (Fiber.mapSquare w S).IsEquivalence where
  faithful := Fiber.faithful_mapSquare w S
  full := Fiber.full_mapSquare w S
  essSurj := ⟨fun y => by
    let _inst : HasFibers q := HasFibers.canonical q
    -- Lift the image in the base of an isomorphism from an object `F x` to `y`.
    let e : F.obj (F.objPreimage y.val) ≅ y.val := F.objObjPreimageIso y.val
    let i₀ : f.obj (p.obj (F.objPreimage y.val)) ≅ f.obj S :=
      eqToIso (Functor.congr_obj w _).symm ≪≫ q.mapIso e ≪≫ eqToIso y.property
    obtain ⟨x, φ, hφ⟩ := IsIsofibration.exists_iso_lift_dom p rfl (f.preimageIso i₀)
    have he : q.IsHomLift i₀.hom e.hom :=
      IsHomLift.of_commsq q _ _ (Functor.congr_obj w _) y.property (by simp [i₀])
    have hφ' : q.IsHomLift i₀.inv (F.map φ.inv) := by
      have : p.IsHomLift (f.preimageIso i₀).inv φ.inv := IsHomLift.inv_lift_inv p _ φ
      simpa using IsHomLift.map_of_comp_eq w (f.preimageIso i₀).inv φ.inv
    have h : q.IsHomLift (𝟙 (f.obj S)) (F.map φ.inv ≫ e.hom) := by
      simpa using (inferInstance : q.IsHomLift (i₀.inv ≫ i₀.hom) (F.map φ.inv ≫ e.hom))
    let ψ : Fiber.fiberInclusion.obj ((Fiber.mapSquare w S).obj
        (Fiber.mk (IsHomLift.codomain_eq p (f.preimageIso i₀).hom φ.hom))) ≅
        Fiber.fiberInclusion.obj y := (F.mapIso φ).symm ≪≫ e
    exact ⟨_, ⟨HasFibers.Fib.isoMk (p := q) (S := f.obj S) ψ h⟩⟩⟩

end FiberCriteria

/-- The fibers of a functor `F : C ⥤ D` are equivalent, by `AsSmall.up`, to the fibers of the
functor `AsSmall C ⥤ AsSmall D` which `F` induces. Here `F` need not be an isofibration, unlike in
`CategoryTheory.Functor.isEquivalence_mapSquare`, since `AsSmall.up` has a strict inverse. -/
instance Fiber.isEquivalence_mapSquare_asSmall {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) (d : D) :
    (Fiber.mapSquare (AsSmall.up_comp_down_comp_comp_up.{w₁, w₂} F) d).IsEquivalence :=
  let E := Fiber.mapSquare (AsSmall.up_comp_down_comp_comp_up.{w₁, w₂} F) d
  let G := Fiber.mapSquare (AsSmall.down_comp_comp_up_comp_down.{w₁, w₂} F).symm (AsSmall.up.obj d)
  -- Both composites fix objects and morphisms, since `AsSmall.up` and `AsSmall.down` are strict
  -- inverses of each other by definition.
  (CategoryTheory.Equivalence.mk E G (Iso.refl _) (Iso.refl _)).isEquivalence_functor

section CompatibleEquivalence

variable {𝒮 𝒯 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒯] [Category* 𝒳] [Category* 𝒴]

/-- An equivalence `𝒳 ≌ 𝒴` strictly compatible with a base equivalence `e₀ : 𝒮 ≌ 𝒯`,
including lifts of the unit and counit isomorphisms. -/
@[ext]
structure CompatibleEquivalence (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (e₀ : 𝒮 ≌ 𝒯) where
  /-- The underlying equivalence of total categories. -/
  equiv : 𝒳 ≌ 𝒴
  /-- Strict commutativity of the forward square. -/
  functor_comp : equiv.functor ⋙ q = p ⋙ e₀.functor
  /-- Strict commutativity of the inverse square. -/
  inverse_comp : equiv.inverse ⋙ p = q ⋙ e₀.inverse
  /-- The unit of `equiv` lifts the unit of `e₀`. -/
  unit_isHomLift (x : 𝒳) : p.IsHomLift (e₀.unit.app (p.obj x)) (equiv.unit.app x)
  /-- The counit of `equiv` lifts the counit of `e₀`. -/
  counit_isHomLift (y : 𝒴) : q.IsHomLift (e₀.counit.app (q.obj y)) (equiv.counit.app y)

namespace CompatibleEquivalence

variable {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {e₀ : 𝒮 ≌ 𝒯}

/-- The inverse unit of `equiv` lifts the inverse unit of `e₀`. -/
lemma unitInv_isHomLift (e : CompatibleEquivalence p q e₀) (x : 𝒳) :
    p.IsHomLift (e₀.unitInv.app (p.obj x)) (e.equiv.unitInv.app x) := by
  have : p.IsHomLift (e₀.unitIso.app (p.obj x)).hom (e.equiv.unitIso.app x).hom :=
    e.unit_isHomLift x
  exact IsHomLift.inv_lift_inv p (e₀.unitIso.app (p.obj x)) (e.equiv.unitIso.app x)

/-- The inverse counit of `equiv` lifts the inverse counit of `e₀`. -/
lemma counitInv_isHomLift (e : CompatibleEquivalence p q e₀) (y : 𝒴) :
    q.IsHomLift (e₀.counitInv.app (q.obj y)) (e.equiv.counitInv.app y) := by
  have : q.IsHomLift (e₀.counitIso.app (q.obj y)).hom (e.equiv.counitIso.app y).hom :=
    e.counit_isHomLift y
  exact IsHomLift.inv_lift_inv q (e₀.counitIso.app (q.obj y)) (e.equiv.counitIso.app y)

/-- The identity compatible equivalence on `p : 𝒳 ⥤ 𝒮`. -/
def refl (p : 𝒳 ⥤ 𝒮) : CompatibleEquivalence p p Equivalence.refl where
  equiv := Equivalence.refl
  functor_comp := rfl
  inverse_comp := rfl
  unit_isHomLift _ := IsHomLift.id rfl
  counit_isHomLift _ := IsHomLift.id rfl

/-- The underlying equivalence of `refl p` is `Equivalence.refl`. -/
@[simp]
lemma refl_equiv (p : 𝒳 ⥤ 𝒮) : (refl p).equiv = Equivalence.refl :=
  (rfl)

/-- The symmetric compatible equivalence `q` to `p` over `e₀.symm`. -/
def symm (e : CompatibleEquivalence p q e₀) : CompatibleEquivalence q p e₀.symm where
  equiv := e.equiv.symm
  functor_comp := e.inverse_comp
  inverse_comp := e.functor_comp
  unit_isHomLift y := e.counitInv_isHomLift y
  counit_isHomLift x := e.unitInv_isHomLift x

/-- The underlying equivalence of `e.symm` is `e.equiv.symm`. -/
@[simp]
lemma symm_equiv (e : CompatibleEquivalence p q e₀) : e.symm.equiv = e.equiv.symm :=
  (rfl)

/-- Composition of compatible equivalences. -/
def trans {𝒵 𝒰 : Type*} [Category* 𝒵] [Category* 𝒰] {r : 𝒵 ⥤ 𝒰} {e₀' : 𝒯 ≌ 𝒰}
    (e₁ : CompatibleEquivalence p q e₀) (e₂ : CompatibleEquivalence q r e₀') :
    CompatibleEquivalence p r (e₀.trans e₀') where
  equiv := e₁.equiv.trans e₂.equiv
  functor_comp := Functor.comp_square e₁.functor_comp e₂.functor_comp
  inverse_comp := Functor.comp_square e₂.inverse_comp e₁.inverse_comp
  unit_isHomLift x := by
    have hu₁ := e₁.unit_isHomLift x
    have h1 : q.IsHomLift (e₀'.unit.app (e₀.functor.obj (p.obj x)))
        (e₂.equiv.unit.app (e₁.equiv.functor.obj x)) :=
      IsHomLift.of_app_eq e₀'.unit (Functor.congr_obj e₁.functor_comp x)
        (e₂.unit_isHomLift (e₁.equiv.functor.obj x))
    have h2 : p.IsHomLift (e₀.inverse.map (e₀'.unit.app (e₀.functor.obj (p.obj x))))
        (e₁.equiv.inverse.map (e₂.equiv.unit.app (e₁.equiv.functor.obj x))) :=
      IsHomLift.map_of_comp_eq e₁.inverse_comp _ _
    have hc : p.IsHomLift (e₀.unit.app (p.obj x) ≫
        e₀.inverse.map (e₀'.unit.app (e₀.functor.obj (p.obj x))))
        (e₁.equiv.unit.app x ≫
          e₁.equiv.inverse.map (e₂.equiv.unit.app (e₁.equiv.functor.obj x))) :=
      inferInstance
    simpa only [Equivalence.trans_unit_app] using hc
  counit_isHomLift y := by
    have hc₂ := e₂.counit_isHomLift y
    have h1 : q.IsHomLift (e₀.counit.app (e₀'.inverse.obj (r.obj y)))
        (e₁.equiv.counit.app (e₂.equiv.inverse.obj y)) :=
      IsHomLift.of_app_eq e₀.counit (Functor.congr_obj e₂.inverse_comp y)
        (e₁.counit_isHomLift (e₂.equiv.inverse.obj y))
    have h2 : r.IsHomLift (e₀'.functor.map (e₀.counit.app (e₀'.inverse.obj (r.obj y))))
        (e₂.equiv.functor.map (e₁.equiv.counit.app (e₂.equiv.inverse.obj y))) :=
      IsHomLift.map_of_comp_eq e₂.functor_comp _ _
    have hc : r.IsHomLift (e₀'.functor.map (e₀.counit.app (e₀'.inverse.obj (r.obj y))) ≫
        e₀'.counit.app (r.obj y))
        (e₂.equiv.functor.map (e₁.equiv.counit.app (e₂.equiv.inverse.obj y)) ≫
          e₂.equiv.counit.app y) :=
      inferInstance
    simpa only [Equivalence.trans_counit_app] using hc

/-- The underlying equivalence of `e₁.trans e₂` is `e₁.equiv.trans e₂.equiv`. -/
@[simp]
lemma trans_equiv {𝒵 𝒰 : Type*} [Category* 𝒵] [Category* 𝒰] {r : 𝒵 ⥤ 𝒰} {e₀' : 𝒯 ≌ 𝒰}
    (e₁ : CompatibleEquivalence p q e₀) (e₂ : CompatibleEquivalence q r e₀') :
    (e₁.trans e₂).equiv = e₁.equiv.trans e₂.equiv :=
  (rfl)

/-- The opposite of a compatible equivalence. -/
def op (e : CompatibleEquivalence p q e₀) : CompatibleEquivalence p.op q.op e₀.op where
  equiv := e.equiv.op
  functor_comp := congrArg Functor.op e.functor_comp
  inverse_comp := congrArg Functor.op e.inverse_comp
  unit_isHomLift x := by
    have : p.IsHomLift (e₀.unitInv.app (p.obj x.unop)) (e.equiv.unitInv.app x.unop) :=
      e.unitInv_isHomLift x.unop
    simpa [Equivalence.unit, Equivalence.unitInv] using IsHomLift.op (p := p)
      (e₀.unitInv.app (p.obj x.unop)) (e.equiv.unitInv.app x.unop)
  counit_isHomLift y := by
    have : q.IsHomLift (e₀.counitInv.app (q.obj y.unop)) (e.equiv.counitInv.app y.unop) :=
      e.counitInv_isHomLift y.unop
    simpa [Equivalence.counit, Equivalence.counitInv] using IsHomLift.op (p := q)
      (e₀.counitInv.app (q.obj y.unop)) (e.equiv.counitInv.app y.unop)

/-- The underlying equivalence of `e.op` is `e.equiv.op`. -/
@[simp]
lemma op_equiv (e : CompatibleEquivalence p q e₀) : e.op.equiv = e.equiv.op :=
  (rfl)

/-- The unopposite of a compatible equivalence between opposite functors. -/
def unop (e : CompatibleEquivalence p.op q.op e₀.op) : CompatibleEquivalence p q e₀ where
  equiv := e.equiv.unop
  functor_comp := by
    rw [Equivalence.unop_functor]
    exact congrArg Functor.unop e.functor_comp
  inverse_comp := by
    rw [Equivalence.unop_inverse]
    exact congrArg Functor.unop e.inverse_comp
  unit_isHomLift x := by
    have hu : p.op.IsHomLift (e₀.op.unitInv.app (Opposite.op (p.obj x)))
        (e.equiv.unitInv.app (Opposite.op x)) :=
      e.unitInv_isHomLift (Opposite.op x)
    have hbase : e₀.op.unitInv.app (Opposite.op (p.obj x)) = (e₀.unit.app (p.obj x)).op := by
      simp [Equivalence.op, Equivalence.unitInv, Equivalence.unit]
    have htot : e.equiv.unitInv.app (Opposite.op x) = (e.equiv.unop.unit.app x).op := by
      simp [Equivalence.unop, Equivalence.unitInv, Equivalence.unit]
    rw [hbase, htot] at hu
    exact IsHomLift.of_op (p := p) (e₀.unit.app (p.obj x)) (e.equiv.unop.unit.app x)
  counit_isHomLift y := by
    have hc : q.op.IsHomLift (e₀.op.counitInv.app (Opposite.op (q.obj y)))
        (e.equiv.counitInv.app (Opposite.op y)) :=
      e.counitInv_isHomLift (Opposite.op y)
    have hbase : e₀.op.counitInv.app (Opposite.op (q.obj y)) = (e₀.counit.app (q.obj y)).op := by
      simp [Equivalence.op, Equivalence.counitInv, Equivalence.counit]
    have htot : e.equiv.counitInv.app (Opposite.op y) = (e.equiv.unop.counit.app y).op := by
      simp [Equivalence.unop, Equivalence.counitInv, Equivalence.counit]
    rw [hbase, htot] at hc
    exact IsHomLift.of_op (p := q) (e₀.counit.app (q.obj y)) (e.equiv.unop.counit.app y)

/-- The underlying equivalence of `e.unop` is `e.equiv.unop`. -/
@[simp]
lemma unop_equiv (e : CompatibleEquivalence p.op q.op e₀.op) : e.unop.equiv = e.equiv.unop :=
  (rfl)

/-- Replace the forward functor of a compatible equivalence by an equal functor. -/
def changeFunctor (e : CompatibleEquivalence p q e₀) {G : 𝒳 ⥤ 𝒴} (h : e.equiv.functor = G) :
    CompatibleEquivalence p q e₀ where
  equiv := e.equiv.changeFunctor (eqToIso h)
  functor_comp := h ▸ e.functor_comp
  inverse_comp := e.inverse_comp
  unit_isHomLift x :=
    IsHomLift.changeFunctor_unit e.equiv h (e₀.unit.app (p.obj x)) x (e.unit_isHomLift x)
  counit_isHomLift y :=
    IsHomLift.changeFunctor_counit e.equiv h (e₀.counit.app (q.obj y)) y (e.counit_isHomLift y)

/-- The forward functor of `e.changeFunctor h` is `G`. -/
@[simp]
lemma changeFunctor_equiv_functor (e : CompatibleEquivalence p q e₀) {G : 𝒳 ⥤ 𝒴}
    (h : e.equiv.functor = G) : (e.changeFunctor h).equiv.functor = G :=
  (rfl)

/-- A compatible equivalence preserves strongly cartesian morphisms. -/
lemma isStronglyCartesian_map (e : CompatibleEquivalence p q e₀) {R S : 𝒮} {a b : 𝒳}
    (u : R ⟶ S) (φ : a ⟶ b) [p.IsStronglyCartesian u φ] :
    q.IsStronglyCartesian (e₀.functor.map u) (e.equiv.functor.map φ) :=
  IsStronglyCartesian.map_of_comp_eq e.functor_comp u φ

/-- A compatible equivalence preserves and reflects strongly cartesian morphisms. -/
lemma isStronglyCartesian_map_iff (e : CompatibleEquivalence p q e₀) {R S : 𝒮} {a b : 𝒳}
    (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ] :
    q.IsStronglyCartesian (e₀.functor.map u) (e.equiv.functor.map φ) ↔
      p.IsStronglyCartesian u φ :=
  IsStronglyCartesian.map_of_comp_eq_iff e.functor_comp u φ

/-- A compatible equivalence preserves strongly cocartesian morphisms. -/
lemma isStronglyCocartesian_map (e : CompatibleEquivalence p q e₀) {R S : 𝒮} {a b : 𝒳}
    (u : R ⟶ S) (φ : a ⟶ b) [p.IsStronglyCocartesian u φ] :
    q.IsStronglyCocartesian (e₀.functor.map u) (e.equiv.functor.map φ) :=
  IsStronglyCocartesian.map_of_comp_eq e.functor_comp u φ

/-- A compatible equivalence preserves and reflects strongly cocartesian morphisms. -/
lemma isStronglyCocartesian_map_iff (e : CompatibleEquivalence p q e₀) {R S : 𝒮} {a b : 𝒳}
    (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ] :
    q.IsStronglyCocartesian (e₀.functor.map u) (e.equiv.functor.map φ) ↔
      p.IsStronglyCocartesian u φ :=
  IsStronglyCocartesian.map_of_comp_eq_iff e.functor_comp u φ

/-- Across a compatible equivalence, if `q` is fibered and `p` is an isofibration, then `p` is
fibered. -/
lemma isFibered_of_isIsofibration (e : CompatibleEquivalence p q e₀) [q.IsFibered]
    [p.IsIsofibration] : p.IsFibered := by
  refine (IsFibered.iff_exists_isStronglyCartesian p).mpr fun a R u => ?_
  obtain ⟨y, ψ, hψ⟩ :=
    IsPreFibered.exists_isCartesian q (Functor.congr_obj e.functor_comp a) (e₀.functor.map u)
  have hψcart : p.IsStronglyCartesian (e₀.inverse.map (e₀.functor.map u))
      (e.equiv.inverse.map ψ) :=
    e.symm.isStronglyCartesian_map (e₀.functor.map u) ψ
  have hua : p.IsHomLift (e₀.unitInv.app (p.obj a)) (e.equiv.unitInv.app a) :=
    e.unitInv_isHomLift a
  have hua_cart : p.IsStronglyCartesian (e₀.unitInv.app (p.obj a)) (e.equiv.unitInv.app a) :=
    IsStronglyCartesian.of_isIso p (e₀.unitInv.app (p.obj a)) (e.equiv.unitInv.app a)
  have hcomp : p.IsStronglyCartesian (e₀.unitInv.app R ≫ u)
      (e.equiv.inverse.map ψ ≫ e.equiv.unitInv.app a) := by
    simpa [e₀.inv_fun_map] using
      (inferInstance : p.IsStronglyCartesian
        (e₀.inverse.map (e₀.functor.map u) ≫ e₀.unitInv.app (p.obj a))
        (e.equiv.inverse.map ψ ≫ e.equiv.unitInv.app a))
  have hy : p.obj (e.equiv.inverse.obj y) = e₀.inverse.obj (e₀.functor.obj R) := by
    rw [← Functor.comp_obj, Functor.congr_obj e.inverse_comp y, Functor.comp_obj,
      IsHomLift.domain_eq q (e₀.functor.map u) ψ]
  obtain ⟨b, φ₀, hφ₀⟩ := IsIsofibration.exists_iso_lift p hy (e₀.unitIso.app R)
  have hφ₀_lift : p.IsHomLift (e₀.unit.app R) φ₀.hom := hφ₀
  have hφ₀_cart : p.IsStronglyCartesian (e₀.unit.app R) φ₀.hom :=
    IsStronglyCartesian.of_iso p (e₀.unit.app R) φ₀
  refine ⟨b, φ₀.hom ≫ e.equiv.inverse.map ψ ≫ e.equiv.unitInv.app a, ?_⟩
  simpa using (inferInstance : p.IsStronglyCartesian (e₀.unit.app R ≫ e₀.unitInv.app R ≫ u)
    (φ₀.hom ≫ e.equiv.inverse.map ψ ≫ e.equiv.unitInv.app a))

/-- Across a compatible equivalence between isofibrations, `p` is fibered iff `q` is fibered. -/
lemma isFibered_iff_of_isIsofibration (e : CompatibleEquivalence p q e₀) [p.IsIsofibration]
    [q.IsIsofibration] : p.IsFibered ↔ q.IsFibered :=
  ⟨fun _ => e.symm.isFibered_of_isIsofibration, fun _ => e.isFibered_of_isIsofibration⟩

/-- Across a compatible equivalence, if `q.op` is fibered and `p` is an isofibration, then
`p.op` is fibered. -/
lemma isFibered_op_of_isIsofibration (e : CompatibleEquivalence p q e₀) [q.op.IsFibered]
    [p.IsIsofibration] : p.op.IsFibered :=
  e.op.isFibered_of_isIsofibration

/-- Across a compatible equivalence between isofibrations, `p.op` is fibered iff `q.op` is
fibered. -/
lemma isFibered_op_iff_of_isIsofibration (e : CompatibleEquivalence p q e₀) [p.IsIsofibration]
    [q.IsIsofibration] : p.op.IsFibered ↔ q.op.IsFibered :=
  ⟨fun _ => e.symm.isFibered_op_of_isIsofibration, fun _ => e.isFibered_op_of_isIsofibration⟩

/-- A compatible equivalence out of an isofibration induces an equivalence on every fiber. -/
lemma isEquivalence_mapSquare (e : CompatibleEquivalence p q e₀) [p.IsIsofibration] (S : 𝒮) :
    (Fiber.mapSquare e.functor_comp S).IsEquivalence :=
  Functor.isEquivalence_mapSquare e.functor_comp S

/-- A compatible equivalence out of an isofibration preserves cartesian morphisms. -/
lemma isCartesian_map (e : CompatibleEquivalence p q e₀) [p.IsIsofibration] {R S : 𝒮}
    {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ] :
    q.IsCartesian (e₀.functor.map u) (e.equiv.functor.map φ) :=
  have : (Fiber.mapSquare e.functor_comp R).EssSurj := (e.isEquivalence_mapSquare R).essSurj
  IsCartesian.map_of_comp_eq e.functor_comp u φ

/-- A compatible equivalence out of an isofibration preserves and reflects cartesian morphisms. -/
lemma isCartesian_map_iff (e : CompatibleEquivalence p q e₀) [p.IsIsofibration] {R S : 𝒮}
    {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ] :
    q.IsCartesian (e₀.functor.map u) (e.equiv.functor.map φ) ↔ p.IsCartesian u φ :=
  ⟨fun _ => IsCartesian.of_map_of_comp_eq e.functor_comp u φ, fun _ => e.isCartesian_map u φ⟩

/-- A compatible equivalence out of an isofibration preserves cocartesian morphisms. -/
lemma isCocartesian_map (e : CompatibleEquivalence p q e₀) [p.IsIsofibration] {R S : 𝒮}
    {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCocartesian u φ] :
    q.IsCocartesian (e₀.functor.map u) (e.equiv.functor.map φ) := by
  have : q.op.IsCartesian (e₀.functor.map u).op (e.equiv.functor.map φ).op := by
    have h := e.op.isCartesian_map u.op φ.op
    dsimp only [op_equiv, Equivalence.op_functor, Functor.op_obj, Functor.op_map] at h
    exact h
  exact IsCocartesian.of_isCartesian_op (e₀.functor.map u) (e.equiv.functor.map φ)

/-- A compatible equivalence out of an isofibration preserves and reflects cocartesian
morphisms. -/
lemma isCocartesian_map_iff (e : CompatibleEquivalence p q e₀) [p.IsIsofibration] {R S : 𝒮}
    {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ] :
    q.IsCocartesian (e₀.functor.map u) (e.equiv.functor.map φ) ↔ p.IsCocartesian u φ :=
  ⟨fun _ => IsCocartesian.of_map_of_comp_eq e.functor_comp u φ,
    fun _ => e.isCocartesian_map u φ⟩

private noncomputable def compatibleHomEquiv {F : 𝒳 ⥤ 𝒴} [F.Full] [F.Faithful]
    (d : ∀ y : 𝒴, FiberPreimageLift (p := p) (q := q) (F := F)
      (e₀.inverse.obj (q.obj y)) y (e₀.counitIso.app (q.obj y)))
    (x : 𝒳) (y : 𝒴) : (F.obj x ⟶ y) ≃ (x ⟶ (d y).obj.val) where
  toFun g := F.preimage (g ≫ (d y).iso.inv)
  invFun h := F.map h ≫ (d y).iso.hom
  left_inv g := by simp
  right_inv h := by simp

private lemma compatibleHomEquiv_naturality {F : 𝒳 ⥤ 𝒴} [F.Full] [F.Faithful]
    (d : ∀ y : 𝒴, FiberPreimageLift (p := p) (q := q) (F := F)
      (e₀.inverse.obj (q.obj y)) y (e₀.counitIso.app (q.obj y)))
    (x' x : 𝒳) (y : 𝒴) (f : x' ⟶ x) (g : F.obj x ⟶ y) :
    compatibleHomEquiv d x' y (F.map f ≫ g) = f ≫ compatibleHomEquiv d x y g :=
  F.map_injective (by simp [compatibleHomEquiv])

private lemma compatibleInverse_comp {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor)
    [F.Full] [F.Faithful]
    (d : ∀ y : 𝒴, FiberPreimageLift (p := p) (q := q) (F := F)
      (e₀.inverse.obj (q.obj y)) y (e₀.counitIso.app (q.obj y))) :
    Adjunction.rightAdjointOfEquiv (compatibleHomEquiv d) (compatibleHomEquiv_naturality d) ⋙ p =
      q ⋙ e₀.inverse := by
  refine Functor.ext (fun y => (d y).obj.property) fun {y₁ y₂} g => ?_
  let G := Adjunction.rightAdjointOfEquiv (compatibleHomEquiv d) (compatibleHomEquiv_naturality d)
  have hG : G.map g = F.preimage ((d y₁).iso.hom ≫ g ≫ (d y₂).iso.inv) := by
    simp [G, compatibleHomEquiv]
  have : q.IsHomLift (e₀.counit.app (q.obj y₁)) (d y₁).iso.hom := (d y₁).isHomLift
  have hc₂' : q.IsHomLift (e₀.counitIso.app (q.obj y₂)).hom (d y₂).iso.hom :=
    (d y₂).isHomLift
  have : q.IsHomLift (e₀.counitInv.app (q.obj y₂)) (d y₂).iso.inv :=
    IsHomLift.inv_lift_inv q (e₀.counitIso.app (q.obj y₂)) (d y₂).iso
  have hq : q.IsHomLift (e₀.functor.map (e₀.inverse.map (q.map g))) (F.map (G.map g)) := by
    have hcomp : q.IsHomLift (e₀.counit.app (q.obj y₁) ≫ q.map g ≫ e₀.counitInv.app (q.obj y₂))
        ((d y₁).iso.hom ≫ g ≫ (d y₂).iso.inv) := inferInstance
    simpa [hG, e₀.fun_inv_map] using hcomp
  have hp : p.IsHomLift (e₀.inverse.map (q.map g)) (G.map g) :=
    IsHomLift.of_map_of_comp_eq w (e₀.inverse.map (q.map g)) _
      (d y₁).obj.property (d y₂).obj.property
  simpa [G] using IsHomLift.fac' p (e₀.inverse.map (q.map g)) (G.map g)

/-- Extend a full, faithful, fiberwise essentially surjective functor `F : 𝒳 ⥤ 𝒴` over
`e₀.functor` (into an isofibration `q`) to a `CompatibleEquivalence`. -/
noncomputable def ofFullyFaithfulOfFiberwiseEssSurj {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor)
    [F.Full] [F.Faithful] [q.IsIsofibration] (hfib : ∀ S : 𝒮, (Fiber.mapSquare w S).EssSurj) :
    CompatibleEquivalence p q e₀ :=
  let d : ∀ y : 𝒴, FiberPreimageLift (p := p) (q := q) (F := F)
      (e₀.inverse.obj (q.obj y)) y (e₀.counitIso.app (q.obj y)) :=
    fun y => have := hfib (e₀.inverse.obj (q.obj y)); mkFiberPreimageLift w _
  let adj := Adjunction.adjunctionOfEquivRight (compatibleHomEquiv d)
    (compatibleHomEquiv_naturality d)
  have hcounit (y : 𝒴) : adj.counit.app y = (d y).iso.hom := by
    simp [adj, compatibleHomEquiv]
  have hunit (x : 𝒳) : F.map (adj.unit.app x) = (d (F.obj x)).iso.inv := by
    simp [adj, compatibleHomEquiv]
  haveI (y : 𝒴) : IsIso (adj.counit.app y) := by
    rw [hcounit]
    infer_instance
  haveI (x : 𝒳) : IsIso (adj.unit.app x) := by
    have : IsIso (F.map (adj.unit.app x)) := by
      rw [hunit]
      infer_instance
    exact isIso_of_fully_faithful F (adj.unit.app x)
  { equiv := adj.toEquivalence
    functor_comp := w
    inverse_comp := compatibleInverse_comp w d
    unit_isHomLift := fun x => by
      have hc : q.IsHomLift (e₀.counitIso.app (q.obj (F.obj x))).hom (d (F.obj x)).iso.hom :=
        (d (F.obj x)).isHomLift
      have hcinv := IsHomLift.inv_lift_inv q (e₀.counitIso.app (q.obj (F.obj x)))
        (d (F.obj x)).iso
      have hq : q.IsHomLift (e₀.functor.map (e₀.unit.app (p.obj x)))
          (F.map (adj.toEquivalence.unit.app x)) := by
        have hcomp : q.IsHomLift (e₀.counitInv.app (e₀.functor.obj (p.obj x)))
            (d (F.obj x)).iso.inv :=
          IsHomLift.of_app_eq e₀.counitInv (Functor.congr_obj w x) hcinv
        simpa [Adjunction.toEquivalence, hunit, e₀.counitInv_app_functor] using hcomp
      exact IsHomLift.of_map_of_comp_eq w (e₀.unit.app (p.obj x)) (adj.toEquivalence.unit.app x)
        rfl ((d (F.obj x)).obj.property.trans (congrArg e₀.inverse.obj (Functor.congr_obj w x)))
    counit_isHomLift := fun y => by
      simpa [Adjunction.toEquivalence, hcounit] using (d y).isHomLift }

/-- The underlying forward functor of `ofFullyFaithfulOfFiberwiseEssSurj w hfib` is `F`. -/
@[simp]
lemma ofFullyFaithfulOfFiberwiseEssSurj_equiv_functor {F : 𝒳 ⥤ 𝒴}
    (w : F ⋙ q = p ⋙ e₀.functor) [F.Full] [F.Faithful] [q.IsIsofibration]
    (hfib : ∀ S : 𝒮, (Fiber.mapSquare w S).EssSurj) :
    (ofFullyFaithfulOfFiberwiseEssSurj w hfib).equiv.functor = F :=
  (rfl)

/-- Extend a cartesian functor `F : 𝒳 ⥤ 𝒴` over `e₀.functor` (from a prefibered category `p`
to an isofibration `q`) that is an equivalence on every fiber to a `CompatibleEquivalence`. -/
noncomputable def ofMapSquare {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor) [p.IsPreFibered]
    [q.IsIsofibration]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (e₀.functor.map u) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.mapSquare w S).IsEquivalence) : CompatibleEquivalence p q e₀ :=
  have : F.Full := full_of_mapSquare w hcart fun S => (hfib S).full
  have : F.Faithful := faithful_of_mapSquare w hcart fun S => (hfib S).faithful
  ofFullyFaithfulOfFiberwiseEssSurj w fun S => (hfib S).essSurj

/-- The underlying forward functor of `ofMapSquare w hcart hfib` is `F`. -/
@[simp]
lemma ofMapSquare_equiv_functor {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor) [p.IsPreFibered]
    [q.IsIsofibration]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (e₀.functor.map u) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.mapSquare w S).IsEquivalence) :
    (ofMapSquare w hcart hfib).equiv.functor = F :=
  (rfl)

/-- Between isofibrations with prefibered domain (in particular, between fibrations), a functor
`F` over a base equivalence `e₀` extends to a compatible equivalence iff `F` preserves cartesian
morphisms and every induced fiber functor is an equivalence. -/
lemma exists_compatibleEquivalence_over_iff {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor)
    [p.IsPreFibered] [p.IsIsofibration] [q.IsIsofibration] :
    (∃ e : CompatibleEquivalence p q e₀, e.equiv.functor = F) ↔
      (∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
        q.IsCartesian (e₀.functor.map u) (F.map φ)) ∧
        ∀ S : 𝒮, (Fiber.mapSquare w S).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨fun u φ => e.isCartesian_map u φ, fun S => e.isEquivalence_mapSquare S⟩
  · rintro ⟨hcart, hfib⟩
    exact ⟨ofMapSquare w hcart hfib, rfl⟩

/-- Between isofibrations with prefibered domain (in particular, between fibrations), a functor
`F` over `f` extends to a compatible equivalence over some base equivalence extending `f` iff `f`
is an equivalence, `F` preserves cartesian morphisms, and every fiber functor is an equivalence
(Shulman [Sh, Corollary 7.9]). -/
lemma exists_compatibleEquivalence_iff {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f)
    [p.IsPreFibered] [p.IsIsofibration] [q.IsIsofibration] :
    (∃ (e₀ : 𝒮 ≌ 𝒯) (_ : e₀.functor = f) (e : CompatibleEquivalence p q e₀),
        e.equiv.functor = F) ↔
      f.IsEquivalence ∧
        (∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
          q.IsCartesian (f.map u) (F.map φ)) ∧
        ∀ S : 𝒮, (Fiber.mapSquare w S).IsEquivalence := by
  constructor
  · rintro ⟨e₀, rfl, e, rfl⟩
    exact ⟨e₀.isEquivalence_functor, fun u φ => e.isCartesian_map u φ,
      fun S => e.isEquivalence_mapSquare S⟩
  · rintro ⟨hf, hcart, hfib⟩
    exact ⟨f.asEquivalence, rfl,
      (exists_compatibleEquivalence_over_iff (e₀ := f.asEquivalence) w).mpr ⟨hcart, hfib⟩⟩

/-- Dual over a base equivalence for isofibrations with `p.op.IsPreFibered` (in particular,
opfibrations): a functor `F` over `e₀` extends to a compatible equivalence iff `F` preserves
cocartesian morphisms and every induced fiber functor is an equivalence. -/
lemma exists_compatibleEquivalence_over_iff_of_isPreFibered_op {F : 𝒳 ⥤ 𝒴}
    (w : F ⋙ q = p ⋙ e₀.functor) [p.op.IsPreFibered] [p.IsIsofibration] [q.IsIsofibration] :
    (∃ e : CompatibleEquivalence p q e₀, e.equiv.functor = F) ↔
      (∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCocartesian u φ],
        q.IsCocartesian (e₀.functor.map u) (F.map φ)) ∧
        ∀ S : 𝒮, (Fiber.mapSquare w S).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨fun u φ => e.isCocartesian_map u φ, fun S => e.isEquivalence_mapSquare S⟩
  · rintro ⟨hcocart, hfib⟩
    have hcart : ∀ {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (u : R ⟶ S) (φ : a ⟶ b) [p.op.IsCartesian u φ],
        q.op.IsCartesian (e₀.op.functor.map u) (F.op.map φ) := by
      intro R S a b u φ hφ
      have : p.IsCocartesian u.unop φ.unop := IsCocartesian.unop_of_isCartesian u φ
      have : q.IsCocartesian (e₀.functor.map u.unop) (F.map φ.unop) := hcocart u.unop φ.unop
      exact IsCartesian.op_of_isCocartesian (e₀.functor.map u.unop) (F.map φ.unop)
    have wop : F.op ⋙ q.op = p.op ⋙ e₀.op.functor := congrArg Functor.op w
    have hfibop : ∀ S : 𝒮ᵒᵖ, (Fiber.mapSquare wop S).IsEquivalence :=
      fun S => (Fiber.isEquivalence_mapSquare_op_iff w S.unop wop).mpr (hfib S.unop)
    let eop := ofMapSquare (e₀ := e₀.op) wop hcart hfibop
    have hfun : eop.unop.equiv.functor = F := by
      rw [unop_equiv, Equivalence.unop_functor, ofMapSquare_equiv_functor]
      exact Functor.ext (fun _ => rfl) (by intros; simp)
    exact ⟨eop.unop.changeFunctor hfun, rfl⟩

/-- Dual for isofibrations with `p.op.IsPreFibered` (in particular, opfibrations): a functor `F`
over `f` extends to a compatible equivalence over some base equivalence extending `f` iff `f` is an
equivalence, `F` preserves cocartesian morphisms, and every fiber functor is an equivalence. -/
lemma exists_compatibleEquivalence_iff_of_isPreFibered_op {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯}
    (w : F ⋙ q = p ⋙ f) [p.op.IsPreFibered] [p.IsIsofibration] [q.IsIsofibration] :
    (∃ (e₀ : 𝒮 ≌ 𝒯) (_ : e₀.functor = f) (e : CompatibleEquivalence p q e₀),
        e.equiv.functor = F) ↔
      f.IsEquivalence ∧
        (∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCocartesian u φ],
          q.IsCocartesian (f.map u) (F.map φ)) ∧
        ∀ S : 𝒮, (Fiber.mapSquare w S).IsEquivalence := by
  constructor
  · rintro ⟨e₀, rfl, e, rfl⟩
    exact ⟨e₀.isEquivalence_functor, fun u φ => e.isCocartesian_map u φ,
      fun S => e.isEquivalence_mapSquare S⟩
  · rintro ⟨hf, hcocart, hfib⟩
    exact ⟨f.asEquivalence, rfl,
      (exists_compatibleEquivalence_over_iff_of_isPreFibered_op
        (e₀ := f.asEquivalence) w).mpr ⟨hcocart, hfib⟩⟩

end CompatibleEquivalence

end CompatibleEquivalence

end Functor

end CategoryTheory
