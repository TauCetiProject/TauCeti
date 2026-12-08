/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import TauCeti.CategoryTheory.FiberedCategory.Fiber

/-!
# Equivalences of fibered categories

Given a strictly commuting square `F ⋙ q = p ⋙ F₀` of functors (`p : 𝒳 ⥤ 𝒮`, `q : 𝒴 ⥤ 𝒯`),
`F` restricts to functors `Fiber.mapOfComm hcomm S : Fiber p S ⥤ Fiber q (F₀.obj S)` between
the fibers. This file develops the equivalence theory for such squares:

* **Forward direction**: when `F` is an equivalence and `F₀` is fully faithful, `F` preserves
  strongly cartesian morphisms (and, when `p` is fibered, cartesian morphisms), and induces
  equivalences `Fiber.mapOfComm hcomm S` on all fibers.
* **Fiberwise criterion**: when `p` and `q` are fibered and `F₀` is an equivalence, `F` is an
  equivalence if and only if `F` preserves cartesian morphisms and every fiber functor
  `Fiber.mapOfComm hcomm S` is an equivalence.
* **Strictly fibered equivalence lift**: given a base equivalence `e₀ : 𝒮 ≌ 𝒯`, a fibered
  category `p : 𝒳 ⥤ 𝒮`, and an equivalence `F : 𝒳 ⥤ 𝒴` over `e₀.functor`, replacing the
  quasi-inverse of `F` on objects by cartesian pullbacks yields a strictly fibered equivalence
  `e₀.liftFibered hcomm : 𝒳 ≌ 𝒴` whose inverse commutes strictly with `q` and `e₀.inverse`,
  and whose unit and counit components lift the unit and counit components of `e₀`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  Propositions 7.5, 7.7, Theorem 7.8, and Corollary 7.9.
* A. Grothendieck and M. Raynaud, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé VI.
* A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent theory*, §3.
-/

public section

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

namespace CategoryTheory

open CategoryTheory.Category CategoryTheory.Functor

namespace Functor

section CommSq

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]
  {𝒯 : Type u₃} {𝒴 : Type u₄} [Category.{v₃} 𝒯] [Category.{v₄} 𝒴]
  {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴} {F₀ : 𝒮 ⥤ 𝒯}

/-- In a strictly commuting square `F ⋙ q = p ⋙ F₀`, `F` sends `p`-lifts of `f` to `q`-lifts
of `F₀.map f`. -/
lemma isHomLift_map_of_comm (hcomm : F ⋙ q = p ⋙ F₀) {R S : 𝒮} {a b : 𝒳}
    (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f φ] : q.IsHomLift (F₀.map f) (F.map φ) := by
  subst_hom_lift p f φ
  exact IsHomLift.of_fac' q (F₀.map (p.map φ)) (F.map φ)
    (Functor.congr_obj hcomm _) (Functor.congr_obj hcomm _)
    (by simpa using Functor.congr_hom hcomm φ)

/-- When `F₀` is faithful in a strictly commuting square `F ⋙ q = p ⋙ F₀`, a morphism `φ`
whose image `F.map φ` lifts `F₀.map f` already lifts `f`. -/
lemma isHomLift_of_map_of_comm (hcomm : F ⋙ q = p ⋙ F₀) [F₀.Faithful]
    {R S : 𝒮} {a b : 𝒳} (ha : p.obj a = R) (hb : p.obj b = S)
    (f : R ⟶ S) (φ : a ⟶ b) [q.IsHomLift (F₀.map f) (F.map φ)] : p.IsHomLift f φ := by
  subst ha hb
  rw [isHomLift_iff_map_eq]
  apply F₀.map_injective
  have : q.IsHomLift (F₀.map (p.map φ)) (F.map φ) := isHomLift_map_of_comm hcomm (p.map φ) φ
  have h₁ := IsHomLift.fac' q (F₀.map (p.map φ)) (F.map φ)
  have h₂ := IsHomLift.fac' q (F₀.map f) (F.map φ)
  exact (cancel_mono (eqToHom _)).mp ((cancel_epi (eqToHom _)).mp (h₁.symm.trans h₂))

/-- In a fibered category, any isomorphism into the image of an object lifts to an isomorphism in
the total category. -/
lemma IsFibered.exists_iso_isHomLift (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {R S : 𝒮} {a : 𝒳} (ha : p.obj a = S) (e : R ≅ S) :
    ∃ (b : 𝒳) (φ : b ≅ a), p.IsHomLift e.hom φ.hom := by
  let φ₀ := IsPreFibered.pullbackMap ha e.hom
  have : IsIso φ₀ := IsStronglyCartesian.isIso_of_base_isIso p e.hom φ₀
  exact ⟨IsPreFibered.pullbackObj ha e.hom, asIso φ₀,
    by simpa using (inferInstance : p.IsHomLift e.hom φ₀)⟩

namespace Fiber

/-- The induced functor between fibers `Fiber p S ⥤ Fiber q (F₀.obj S)` from a strictly
commuting square `F ⋙ q = p ⋙ F₀`. -/
-- Exposed so `fiberInclusion_obj_mapOfComm_obj` and `fiberInclusion_map_mapOfComm_map` hold.
@[expose]
def mapOfComm (hcomm : F ⋙ q = p ⋙ F₀) (S : 𝒮) : Fiber p S ⥤ Fiber q (F₀.obj S) :=
  Fiber.inducedFunctor (F := fiberInclusion ⋙ F)
    (by
      rw [Functor.assoc, hcomm, ← Functor.assoc, fiberInclusion_comp_eq_const]
      exact Functor.ext_of_iso (Functor.constComp (Fiber p S) S F₀) (fun _ => rfl))

@[simp]
lemma fiberInclusion_obj_mapOfComm_obj (hcomm : F ⋙ q = p ⋙ F₀) (S : 𝒮) (X : Fiber p S) :
    fiberInclusion.obj ((mapOfComm hcomm S).obj X) = F.obj (fiberInclusion.obj X) := (rfl)

@[simp]
lemma fiberInclusion_map_mapOfComm_map (hcomm : F ⋙ q = p ⋙ F₀) (S : 𝒮)
    {X Y : Fiber p S} (φ : X ⟶ Y) :
    fiberInclusion.map ((mapOfComm hcomm S).map φ) = F.map (fiberInclusion.map φ) := (rfl)

/-- `mapOfComm hcomm S` commutes strictly with the fiber inclusions and `F`. -/
lemma mapOfComm_comp_fiberInclusion (hcomm : F ⋙ q = p ⋙ F₀) (S : 𝒮) :
    mapOfComm hcomm S ⋙ fiberInclusion = fiberInclusion ⋙ F :=
  (rfl)

/-- On the identity square, `mapOfComm` is the identity functor on the fiber. -/
@[simp]
lemma mapOfComm_id (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    mapOfComm (p := p) (q := p) (F := 𝟭 𝒳) (F₀ := 𝟭 𝒮) rfl S = 𝟭 (Fiber p S) :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

/-- On a vertical composition of commuting squares, `mapOfComm` is the composite of the induced
fiber functors. -/
lemma mapOfComm_comp {𝒰 : Type u₅} {𝒵 : Type u₆} [Category.{v₅} 𝒰] [Category.{v₆} 𝒵]
    {r : 𝒵 ⥤ 𝒰} {G : 𝒴 ⥤ 𝒵} {G₀ : 𝒯 ⥤ 𝒰}
    (hcomm₁ : F ⋙ q = p ⋙ F₀) (hcomm₂ : G ⋙ r = q ⋙ G₀) (S : 𝒮) :
    mapOfComm (by rw [Functor.assoc, hcomm₂, ← Functor.assoc, hcomm₁, Functor.assoc] :
        (F ⋙ G) ⋙ r = p ⋙ (F₀ ⋙ G₀)) S =
      mapOfComm hcomm₁ S ⋙ mapOfComm hcomm₂ (F₀.obj S) :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

end Fiber

end CommSq

/-! ### Forward direction: equivalences induce fiber equivalences and preserve cartesianness -/

section Forward

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]
  {𝒯 : Type u₃} {𝒴 : Type u₄} [Category.{v₃} 𝒯] [Category.{v₄} 𝒴]
  {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴} {F₀ : 𝒮 ⥤ 𝒯}

namespace Fiber

/-- If `F` is faithful in a strictly commuting square `F ⋙ q = p ⋙ F₀`, then every induced
fiber functor `mapOfComm hcomm S` is faithful. -/
instance faithful_mapOfComm (hcomm : F ⋙ q = p ⋙ F₀) [F.Faithful] (S : 𝒮) :
    (mapOfComm hcomm S).Faithful where
  map_injective h := by
    ext
    exact F.map_injective (congrArg Fiber.fiberInclusion.map h)

/-- If `F` is full and `F₀` is faithful in `F ⋙ q = p ⋙ F₀`, then every induced fiber functor
`mapOfComm hcomm S` is full. -/
instance full_mapOfComm (hcomm : F ⋙ q = p ⋙ F₀) [F.Full] [F₀.Faithful] (S : 𝒮) :
    (mapOfComm hcomm S).Full where
  map_surjective {X Y} ψ := by
    obtain ⟨φ, hφ⟩ := F.map_surjective (fiberInclusion.map ψ : F.obj X.val ⟶ F.obj Y.val)
    have hψ : q.IsHomLift (F₀.map (𝟙 S)) (F.map φ) := by
      rw [hφ, F₀.map_id]
      exact ψ.property
    have hpφ : p.IsHomLift (𝟙 S) φ :=
      @isHomLift_of_map_of_comm _ _ _ _ _ _ _ _ _ _ _ _ hcomm _ _ _ _ _
        X.property Y.property (𝟙 S) φ hψ
    exact ⟨⟨φ, hpφ⟩, by ext; exact hφ⟩

/-- When `F` is essentially surjective, `F₀` is fully faithful, and isomorphisms into the image
of `p` admit lifts, the induced fiber functor `mapOfComm hcomm S` is essentially surjective. -/
lemma essSurj_mapOfComm_of_exists_iso_isHomLift (hcomm : F ⋙ q = p ⋙ F₀)
    [F.EssSurj] [F₀.Full] [F₀.Faithful] (S : 𝒮)
    (hiso : ∀ {a : 𝒳} (e : S ≅ p.obj a), ∃ (b : 𝒳) (φ : b ≅ a), p.IsHomLift e.hom φ.hom) :
    (mapOfComm hcomm S).EssSurj where
  mem_essImage Y := by
    let a := F.objPreimage Y.val
    let α : F.obj a ≅ Y.val := F.objObjPreimageIso Y.val
    let e𝒯 : F₀.obj (p.obj a) ≅ F₀.obj S :=
      eqToIso (Functor.congr_obj hcomm a).symm ≪≫ q.mapIso α ≪≫ eqToIso Y.property
    let e : S ≅ p.obj a := (F₀.preimageIso e𝒯).symm
    obtain ⟨b, β, hβ⟩ := hiso e
    have hb : p.obj b = S := IsHomLift.domain_eq p e.hom β.hom
    have : q.IsHomLift (F₀.map e.hom) (F.map β.hom) :=
      isHomLift_map_of_comm hcomm e.hom β.hom
    have hα : q.IsHomLift e𝒯.hom α.hom :=
      IsHomLift.of_fac' q e𝒯.hom α.hom (Functor.congr_obj hcomm a) Y.property (by simp [e𝒯])
    have hcomp : q.IsHomLift (F₀.map e.hom ≫ e𝒯.hom) (F.map β.hom ≫ α.hom) :=
      IsHomLift.comp q (F₀.map e.hom) e𝒯.hom (F.map β.hom) α.hom
    have hbase : F₀.map e.hom ≫ e𝒯.hom = 𝟙 (F₀.obj S) := by
      simp [e]
    have hγ : q.IsHomLift (𝟙 (F₀.obj S)) (F.map β.hom ≫ α.hom) := hbase ▸ hcomp
    let γ : (mapOfComm hcomm S).obj (Fiber.mk hb) ⟶ Y := ⟨F.map β.hom ≫ α.hom, hγ⟩
    have : IsIso (fiberInclusion.map γ) := inferInstanceAs (IsIso (F.map β.hom ≫ α.hom))
    have : IsIso γ := isIso_of_reflects_iso γ fiberInclusion
    exact ⟨Fiber.mk hb, ⟨asIso γ⟩⟩

/-- If `F` is essentially surjective, `F₀` is fully faithful, and `p` is fibered, then every
induced fiber functor `mapOfComm hcomm S` is essentially surjective. -/
instance essSurj_mapOfComm (hcomm : F ⋙ q = p ⋙ F₀)
    [F.EssSurj] [F₀.Full] [F₀.Faithful] [p.IsFibered] (S : 𝒮) :
    (mapOfComm hcomm S).EssSurj :=
  essSurj_mapOfComm_of_exists_iso_isHomLift hcomm S
    (fun e => IsFibered.exists_iso_isHomLift p rfl e)

/-- If `F` is an equivalence, `F₀` is fully faithful, and `p` is fibered, then every induced fiber
functor `mapOfComm hcomm S` is an equivalence. -/
instance isEquivalence_mapOfComm (hcomm : F ⋙ q = p ⋙ F₀)
    [F.IsEquivalence] [F₀.Full] [F₀.Faithful] [p.IsFibered] (S : 𝒮) :
    (mapOfComm hcomm S).IsEquivalence where

end Fiber

/-- An equivalence `F` over a fully faithful functor `F₀` preserves strongly cartesian
morphisms. -/
lemma isStronglyCartesian_map_of_isEquivalence (hcomm : F ⋙ q = p ⋙ F₀)
    [F.IsEquivalence] [F₀.Full] [F₀.Faithful] {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b)
    [p.IsStronglyCartesian f φ] : q.IsStronglyCartesian (F₀.map f) (F.map φ) := by
  have : q.IsHomLift (F₀.map f) (F.map φ) := isHomLift_map_of_comm hcomm f φ
  refine ⟨fun {y} g φ' hφ' => ?_⟩
  let a' := F.objPreimage y
  let α : F.obj a' ≅ y := F.objObjPreimageIso y
  let g₀ : p.obj a' ⟶ R :=
    F₀.preimage (eqToHom (Functor.congr_obj hcomm a').symm ≫ q.map α.hom ≫ g)
  have hψ' : q.IsHomLift (F₀.map (g₀ ≫ f)) (F.map (F.preimage (α.hom ≫ φ'))) := by
    rw [F.map_preimage]
    refine IsHomLift.of_fac' q (F₀.map (g₀ ≫ f)) (α.hom ≫ φ') (Functor.congr_obj hcomm a')
      (IsHomLift.codomain_eq q (F₀.map f) (F.map φ)) ?_
    rw [q.map_comp, IsHomLift.fac' q (g ≫ F₀.map f) φ']
    simp [g₀]
  have : p.IsHomLift (g₀ ≫ f) (F.preimage (α.hom ≫ φ')) :=
    isHomLift_of_map_of_comm hcomm rfl (IsHomLift.codomain_eq p f φ) (g₀ ≫ f) _
  let χ₀ : a' ⟶ a := IsStronglyCartesian.map p f φ (g := g₀) rfl (F.preimage (α.hom ≫ φ'))
  have hχ₀ : q.IsHomLift (F₀.map g₀) (F.map χ₀) := isHomLift_map_of_comm hcomm g₀ χ₀
  have hχ : q.IsHomLift g (α.inv ≫ F.map χ₀) :=
    IsHomLift.of_fac' q g (α.inv ≫ F.map χ₀) rfl (IsHomLift.domain_eq q (F₀.map f) (F.map φ))
      (by rw [q.map_comp, IsHomLift.fac' q (F₀.map g₀) (F.map χ₀)]; simp [g₀])
  refine ⟨α.inv ≫ F.map χ₀, ⟨hχ, ?_⟩, ?_⟩
  · rw [assoc, ← F.map_comp, IsStronglyCartesian.fac, F.map_preimage, Iso.inv_hom_id_assoc]
  · rintro τ ⟨hτ₁, hτ₂⟩
    rw [Iso.eq_inv_comp, ← F.map_preimage (α.hom ≫ τ)]
    congr 1
    have hτ' : q.IsHomLift (F₀.map g₀) (F.map (F.preimage (α.hom ≫ τ))) := by
      rw [F.map_preimage]
      refine IsHomLift.of_fac' q (F₀.map g₀) (α.hom ≫ τ) (Functor.congr_obj hcomm a')
        (IsHomLift.domain_eq q (F₀.map f) (F.map φ)) ?_
      rw [q.map_comp, IsHomLift.fac' q g τ]
      simp [g₀]
    have : p.IsHomLift g₀ (F.preimage (α.hom ≫ τ)) :=
      isHomLift_of_map_of_comm hcomm rfl (IsHomLift.domain_eq p f φ) g₀ _
    exact IsStronglyCartesian.map_uniq p f φ rfl (F.preimage (α.hom ≫ φ'))
      (F.preimage (α.hom ≫ τ)) (F.map_injective (by simp [hτ₂]))

/-- When `p` is fibered, an equivalence `F` over a fully faithful functor `F₀` preserves
cartesian morphisms. -/
lemma isCartesian_map_of_isEquivalence (hcomm : F ⋙ q = p ⋙ F₀)
    [F.IsEquivalence] [F₀.Full] [F₀.Faithful] [p.IsFibered]
    {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian f φ] :
    q.IsCartesian (F₀.map f) (F.map φ) := by
  have : p.IsStronglyCartesian f φ := inferInstance
  have : q.IsStronglyCartesian (F₀.map f) (F.map φ) :=
    isStronglyCartesian_map_of_isEquivalence hcomm f φ
  infer_instance

end Forward

/-! ### Backward direction and fiberwise equivalence criterion -/

section Backward

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]
  {𝒯 : Type u₃} {𝒴 : Type u₄} [Category.{v₃} 𝒯] [Category.{v₄} 𝒴]
  {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴} {F₀ : 𝒮 ⥤ 𝒯}

/-- If `p` is prefibered, `F₀` is faithful, `F` preserves cartesian morphisms, and every
induced fiber functor `Fiber.mapOfComm hcomm S` is faithful, then `F` is faithful. -/
lemma faithful_of_faithful_mapOfComm (hcomm : F ⋙ q = p ⋙ F₀) [p.IsPreFibered] [F₀.Faithful]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian f φ],
      q.IsCartesian (F₀.map f) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.mapOfComm hcomm S).Faithful) : F.Faithful where
  map_injective {a b} φ ψ h := by
    have hp : p.map φ = p.map ψ := by
      apply F₀.map_injective
      have : q.IsHomLift (F₀.map (p.map φ)) (F.map φ) := isHomLift_map_of_comm hcomm _ φ
      have : q.IsHomLift (F₀.map (p.map ψ)) (F.map ψ) := isHomLift_map_of_comm hcomm _ ψ
      have h₁ := IsHomLift.fac' q (F₀.map (p.map φ)) (F.map φ)
      have h₂ := IsHomLift.fac' q (F₀.map (p.map ψ)) (F.map ψ)
      have heq := h₁.symm.trans ((congrArg q.map h).trans h₂)
      exact (cancel_mono (eqToHom _)).mp ((cancel_epi (eqToHom _)).mp heq)
    let f : p.obj a ⟶ p.obj b := p.map φ
    let c := IsPreFibered.pullbackObj (p := p) rfl f
    let χ : c ⟶ b := IsPreFibered.pullbackMap (p := p) rfl f
    have hc : p.obj c = p.obj a := IsPreFibered.pullbackObj_proj (p := p) rfl f
    have : p.IsCartesian f χ := IsPreFibered.pullbackMap.IsCartesian rfl f
    have : p.IsHomLift f φ := IsHomLift.map φ
    have : p.IsHomLift f ψ := by rw [isHomLift_iff_map_eq, ← hp]
    let φ₁ : a ⟶ c := IsCartesian.map p f χ φ
    let ψ₁ : a ⟶ c := IsCartesian.map p f χ ψ
    let φ₀ : Fiber.mk (p := p) rfl ⟶ Fiber.mk hc :=
      ⟨φ₁, IsCartesian.map_isHomLift p f χ φ⟩
    let ψ₀ : Fiber.mk (p := p) rfl ⟶ Fiber.mk hc :=
      ⟨ψ₁, IsCartesian.map_isHomLift p f χ ψ⟩
    have hfac : F.map φ₁ ≫ F.map χ = F.map ψ₁ ≫ F.map χ := by
      simp only [← F.map_comp, φ₁, ψ₁, IsCartesian.fac, h]
    have : q.IsCartesian (F₀.map f) (F.map χ) := hcart f χ
    have : q.IsHomLift (𝟙 (F₀.obj (p.obj a))) (F.map φ₁) := by
      simpa using isHomLift_map_of_comm hcomm (𝟙 (p.obj a)) φ₁
    have : q.IsHomLift (𝟙 (F₀.obj (p.obj a))) (F.map ψ₁) := by
      simpa using isHomLift_map_of_comm hcomm (𝟙 (p.obj a)) ψ₁
    have hfib_eq : (Fiber.mapOfComm hcomm (p.obj a)).map φ₀ =
        (Fiber.mapOfComm hcomm (p.obj a)).map ψ₀ := by
      ext
      exact IsCartesian.ext q (F₀.map f) (F.map χ) (F.map φ₁) (F.map ψ₁) hfac
    have h₀ : φ₁ = ψ₁ :=
      congrArg Fiber.fiberInclusion.map ((hfib (p.obj a)).map_injective hfib_eq)
    rw [← IsCartesian.fac p f χ φ, ← IsCartesian.fac p f χ ψ]
    exact congrArg (· ≫ χ) h₀

/-- If `p` is prefibered, `F₀` is full, `F` preserves cartesian morphisms, and every induced
fiber functor `Fiber.mapOfComm hcomm S` is full, then `F` is full. -/
lemma full_of_full_mapOfComm (hcomm : F ⋙ q = p ⋙ F₀) [p.IsPreFibered] [F₀.Full]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian f φ],
      q.IsCartesian (F₀.map f) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.mapOfComm hcomm S).Full) : F.Full where
  map_surjective {a b} ψ := by
    let g : F₀.obj (p.obj a) ⟶ F₀.obj (p.obj b) :=
      eqToHom (Functor.congr_obj hcomm a).symm ≫ q.map ψ ≫ eqToHom (Functor.congr_obj hcomm b)
    let f : p.obj a ⟶ p.obj b := F₀.preimage g
    have : q.IsHomLift (F₀.map f) ψ :=
      IsHomLift.of_fac' q (F₀.map f) ψ (Functor.congr_obj hcomm a) (Functor.congr_obj hcomm b)
        (by simp [f, g])
    let c := IsPreFibered.pullbackObj (p := p) rfl f
    let χ : c ⟶ b := IsPreFibered.pullbackMap (p := p) rfl f
    have hc : p.obj c = p.obj a := IsPreFibered.pullbackObj_proj (p := p) rfl f
    have : q.IsCartesian (F₀.map f) (F.map χ) := hcart f χ
    let τ : F.obj a ⟶ F.obj c := IsCartesian.map q (F₀.map f) (F.map χ) ψ
    let τ₀ : (Fiber.mapOfComm hcomm (p.obj a)).obj (Fiber.mk rfl) ⟶
        (Fiber.mapOfComm hcomm (p.obj a)).obj (Fiber.mk hc) :=
      ⟨τ, IsCartesian.map_isHomLift q (F₀.map f) (F.map χ) ψ⟩
    obtain ⟨τ', hτ'⟩ := (hfib (p.obj a)).map_surjective τ₀
    let τ₁ : a ⟶ c := Fiber.fiberInclusion.map τ'
    refine ⟨τ₁ ≫ χ, ?_⟩
    have hτ'' : F.map τ₁ = τ := congrArg Fiber.fiberInclusion.map hτ'
    rw [F.map_comp, hτ'']
    exact IsCartesian.fac q (F₀.map f) (F.map χ) ψ

/-- When `F₀` is essentially surjective, isomorphisms into the image of `q` admit lifts, and
every induced fiber functor `Fiber.mapOfComm hcomm S` is essentially surjective, `F` is
essentially surjective. -/
lemma essSurj_of_essSurj_mapOfComm_of_exists_iso_isHomLift (hcomm : F ⋙ q = p ⋙ F₀)
    [F₀.EssSurj]
    (hiso : ∀ {y : 𝒴} {T : 𝒯} (e : T ≅ q.obj y), ∃ (y' : 𝒴) (ψ : y' ≅ y), q.IsHomLift e.hom ψ.hom)
    (hfib : ∀ S : 𝒮, (Fiber.mapOfComm hcomm S).EssSurj) : F.EssSurj where
  mem_essImage y := by
    let S := F₀.objPreimage (q.obj y)
    let e₀ : F₀.obj S ≅ q.obj y := F₀.objObjPreimageIso (q.obj y)
    obtain ⟨y', ψ, hψ⟩ := hiso e₀
    have hy' : q.obj y' = F₀.obj S := IsHomLift.domain_eq q e₀.hom ψ.hom
    obtain ⟨X, ⟨α⟩⟩ := (hfib S).mem_essImage (Fiber.mk hy')
    exact ⟨X.val, ⟨Fiber.fiberInclusion.mapIso α ≪≫ ψ⟩⟩

/-- If `F₀` is essentially surjective, `q` is fibered, and every induced fiber functor
`Fiber.mapOfComm hcomm S` is essentially surjective, then `F` is essentially surjective. -/
lemma essSurj_of_essSurj_mapOfComm (hcomm : F ⋙ q = p ⋙ F₀)
    [F₀.EssSurj] [q.IsFibered] (hfib : ∀ S : 𝒮, (Fiber.mapOfComm hcomm S).EssSurj) :
    F.EssSurj :=
  essSurj_of_essSurj_mapOfComm_of_exists_iso_isHomLift hcomm
    (fun e => IsFibered.exists_iso_isHomLift q rfl e) hfib

/-- If `p` is prefibered, `q` is fibered, `F₀` is an equivalence, `F` preserves cartesian
morphisms, and every induced fiber functor `Fiber.mapOfComm hcomm S` is an equivalence, then `F`
is an equivalence. -/
lemma isEquivalence_of_isEquivalence_mapOfComm (hcomm : F ⋙ q = p ⋙ F₀)
    [p.IsPreFibered] [q.IsFibered] [F₀.IsEquivalence]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian f φ],
      q.IsCartesian (F₀.map f) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.mapOfComm hcomm S).IsEquivalence) : F.IsEquivalence where
  faithful := faithful_of_faithful_mapOfComm hcomm hcart (fun S => (hfib S).faithful)
  full := full_of_full_mapOfComm hcomm hcart (fun S => (hfib S).full)
  essSurj := essSurj_of_essSurj_mapOfComm hcomm (fun S => (hfib S).essSurj)

/-- For a cartesian-preserving functor `F` over a base equivalence `F₀` between fibered
categories, `F` is an equivalence iff every induced fiber functor is an equivalence. -/
theorem isEquivalence_iff_forall_isEquivalence_mapOfComm (hcomm : F ⋙ q = p ⋙ F₀)
    [p.IsFibered] [q.IsFibered] [F₀.IsEquivalence]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian f φ],
      q.IsCartesian (F₀.map f) (F.map φ)) :
    F.IsEquivalence ↔ ∀ S : 𝒮, (Fiber.mapOfComm hcomm S).IsEquivalence :=
  ⟨fun _ _ => inferInstance, fun hfib => isEquivalence_of_isEquivalence_mapOfComm hcomm hcart hfib⟩

/-- For a functor `F` over a base equivalence `F₀` between fibered categories, `F` is an
equivalence iff `F` preserves cartesian morphisms and every induced fiber functor is an
equivalence. -/
theorem isEquivalence_iff_isCartesian_and_forall_isEquivalence_mapOfComm
    (hcomm : F ⋙ q = p ⋙ F₀) [p.IsFibered] [q.IsFibered] [F₀.IsEquivalence] :
    F.IsEquivalence ↔
      (∀ {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian f φ],
        q.IsCartesian (F₀.map f) (F.map φ)) ∧
      ∀ S : 𝒮, (Fiber.mapOfComm hcomm S).IsEquivalence :=
  ⟨fun _ => ⟨fun f φ _ => isCartesian_map_of_isEquivalence hcomm f φ, fun _ => inferInstance⟩,
    fun ⟨hcart, hfib⟩ => isEquivalence_of_isEquivalence_mapOfComm hcomm hcart hfib⟩

end Backward

end Functor

/-! ### Strictly fibered equivalence lift over a base equivalence -/

namespace Equivalence

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]
  {𝒯 : Type u₃} {𝒴 : Type u₄} [Category.{v₃} 𝒯] [Category.{v₄} 𝒴]
  {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴}

private noncomputable def liftFiberedBaseIso (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [F.IsEquivalence] (Y : 𝒴) :
    p.obj (F.asEquivalence.inverse.obj Y) ≅ e₀.inverse.obj (q.obj Y) :=
  let a := F.asEquivalence.inverse.obj Y
  e₀.unitIso.app (p.obj a) ≪≫
    e₀.inverse.mapIso (eqToIso (Functor.congr_obj hcomm a).symm ≪≫
      q.mapIso (F.asEquivalence.counitIso.app Y))

private noncomputable def liftFiberedObj (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] (Y : 𝒴) : 𝒳 :=
  Functor.IsPreFibered.pullbackObj (p := p) rfl (liftFiberedBaseIso e₀ hcomm Y).inv

private noncomputable def liftFiberedIso (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] (Y : 𝒴) :
    liftFiberedObj e₀ hcomm Y ≅ F.asEquivalence.inverse.obj Y :=
  let φ := Functor.IsPreFibered.pullbackMap (p := p) rfl (liftFiberedBaseIso e₀ hcomm Y).inv
  have : p.IsCartesian (liftFiberedBaseIso e₀ hcomm Y).inv φ :=
    Functor.IsPreFibered.pullbackMap.IsCartesian rfl (liftFiberedBaseIso e₀ hcomm Y).inv
  @asIso _ _ _ _ φ
    (Functor.IsStronglyCartesian.isIso_of_base_isIso p (liftFiberedBaseIso e₀ hcomm Y).inv φ)

private lemma liftFiberedIso_hom_isHomLift (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] (Y : 𝒴) :
    p.IsHomLift (liftFiberedBaseIso e₀ hcomm Y).inv (liftFiberedIso e₀ hcomm Y).hom :=
  (Functor.IsPreFibered.pullbackMap.IsCartesian rfl
    (liftFiberedBaseIso e₀ hcomm Y).inv).toIsHomLift

private noncomputable def liftFiberedInverse (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] : 𝒴 ⥤ 𝒳 where
  obj Y := liftFiberedObj e₀ hcomm Y
  map {Y Z} ψ :=
    (liftFiberedIso e₀ hcomm Y).hom ≫ F.asEquivalence.inverse.map ψ ≫
      (liftFiberedIso e₀ hcomm Z).inv
  map_id Y := by simp
  map_comp ψ₁ ψ₂ := by simp

private noncomputable def liftFiberedInverseIso (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] :
    F.asEquivalence.inverse ≅ liftFiberedInverse e₀ hcomm :=
  NatIso.ofComponents (fun Y => (liftFiberedIso e₀ hcomm Y).symm)
    (fun {Y Z} ψ => by simp [liftFiberedInverse])

/-- Given a base equivalence `e₀ : 𝒮 ≌ 𝒯`, a fibered category `p : 𝒳 ⥤ 𝒮`, and an equivalence
`F : 𝒳 ⥤ 𝒴` over `e₀.functor`, lift `F` to an equivalence `𝒳 ≌ 𝒴` whose inverse commutes
strictly with `q` and `e₀.inverse` and whose unit and counit lift those of `e₀`. -/
noncomputable def liftFibered (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] : 𝒳 ≌ 𝒴 :=
  F.asEquivalence.changeInverse (liftFiberedInverseIso e₀ hcomm)

/-- The forward functor of `e₀.liftFibered hcomm` is `F`. -/
@[simp]
lemma liftFibered_functor (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] :
    (e₀.liftFibered hcomm).functor = F := (rfl)

/-- Every counit component of `e₀.liftFibered hcomm` lifts the corresponding counit component of
`e₀` through `q`. -/
lemma liftFibered_counitIso_hom_isHomLift (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] (Y : 𝒴) :
    q.IsHomLift (e₀.counitIso.hom.app (q.obj Y)) ((e₀.liftFibered hcomm).counitIso.hom.app Y) := by
  have : p.IsHomLift (liftFiberedBaseIso e₀ hcomm Y).inv (liftFiberedIso e₀ hcomm Y).hom :=
    liftFiberedIso_hom_isHomLift e₀ hcomm Y
  have : q.IsHomLift (e₀.functor.map (liftFiberedBaseIso e₀ hcomm Y).inv)
      (F.map (liftFiberedIso e₀ hcomm Y).hom) :=
    Functor.isHomLift_map_of_comm hcomm _ _
  have hcomp : q.IsHomLift (e₀.counitIso.hom.app (q.obj Y))
      (F.map (liftFiberedIso e₀ hcomm Y).hom ≫ F.asEquivalence.counitIso.hom.app Y) := by
    refine IsHomLift.of_fac' q _ _
      ((Functor.congr_obj hcomm (liftFiberedObj e₀ hcomm Y)).trans
        (congrArg e₀.functor.obj (Functor.IsPreFibered.pullbackObj_proj rfl _))) rfl ?_
    rw [q.map_comp, IsHomLift.fac' q (e₀.functor.map (liftFiberedBaseIso e₀ hcomm Y).inv)
      (F.map (liftFiberedIso e₀ hcomm Y).hom)]
    simp [liftFiberedBaseIso]
  have hcounit : (e₀.liftFibered hcomm).counitIso.hom.app Y =
      F.map (liftFiberedIso e₀ hcomm Y).hom ≫ F.asEquivalence.counitIso.hom.app Y :=
    rfl
  rw [hcounit]
  exact hcomp

/-- Every inverse counit component of `e₀.liftFibered hcomm` lifts the corresponding inverse
counit component of `e₀` through `q`. -/
lemma liftFibered_counitIso_inv_isHomLift (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] (Y : 𝒴) :
    q.IsHomLift (e₀.counitIso.inv.app (q.obj Y)) ((e₀.liftFibered hcomm).counitIso.inv.app Y) :=
  @IsHomLift.inv_lift_inv _ _ _ _ q _ _ _ _
    (e₀.counitIso.app (q.obj Y)) ((e₀.liftFibered hcomm).counitIso.app Y)
    (liftFibered_counitIso_hom_isHomLift e₀ hcomm Y)

/-- The inverse functor of `e₀.liftFibered hcomm` commutes strictly with `q` and `e₀.inverse`. -/
lemma liftFibered_inverse_comp (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] :
    (e₀.liftFibered hcomm).inverse ⋙ p = q ⋙ e₀.inverse := by
  refine Functor.ext (fun Y => Functor.IsPreFibered.pullbackObj_proj rfl _) (fun {Y Z} ψ => ?_)
  let eL := e₀.liftFibered hcomm
  have hobjY : p.obj (eL.inverse.obj Y) = e₀.inverse.obj (q.obj Y) :=
    Functor.IsPreFibered.pullbackObj_proj rfl _
  have hobjZ : p.obj (eL.inverse.obj Z) = e₀.inverse.obj (q.obj Z) :=
    Functor.IsPreFibered.pullbackObj_proj rfl _
  have hmap : q.IsHomLift (e₀.functor.map (e₀.inverse.map (q.map ψ)))
      (F.map (eL.inverse.map ψ)) := by
    have heq : F.map (eL.inverse.map ψ) =
        eL.counitIso.hom.app Y ≫ ψ ≫ eL.counitIso.inv.app Z :=
      (NatIso.naturality_2 eL.counitIso ψ).symm
    have hbase : e₀.functor.map (e₀.inverse.map (q.map ψ)) =
        e₀.counitIso.hom.app (q.obj Y) ≫ q.map ψ ≫ e₀.counitIso.inv.app (q.obj Z) :=
      (NatIso.naturality_2 e₀.counitIso (q.map ψ)).symm
    rw [heq, hbase]
    exact @IsHomLift.comp _ _ _ _ q _ _ _ _ _ _ _ _ _ _
      (liftFibered_counitIso_hom_isHomLift e₀ hcomm Y)
      (@IsHomLift.comp _ _ _ _ q _ _ _ _ _ _ _ _ _ _ (IsHomLift.map q ψ)
        (liftFibered_counitIso_inv_isHomLift e₀ hcomm Z))
  have : p.IsHomLift (e₀.inverse.map (q.map ψ)) (eL.inverse.map ψ) :=
    Functor.isHomLift_of_map_of_comm hcomm hobjY hobjZ
      (e₀.inverse.map (q.map ψ)) (eL.inverse.map ψ)
  simpa only [Functor.comp_map] using
    IsHomLift.fac' p (e₀.inverse.map (q.map ψ)) (eL.inverse.map ψ)

/-- Every unit component of `e₀.liftFibered hcomm` lifts the corresponding unit component of `e₀`
through `p`. -/
lemma liftFibered_unitIso_hom_isHomLift (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] (X : 𝒳) :
    p.IsHomLift (e₀.unitIso.hom.app (p.obj X)) ((e₀.liftFibered hcomm).unitIso.hom.app X) := by
  let eL := e₀.liftFibered hcomm
  have hobj : p.obj (eL.inverse.obj (F.obj X)) = e₀.inverse.obj (e₀.functor.obj (p.obj X)) :=
    (Functor.congr_obj (liftFibered_inverse_comp e₀ hcomm) (F.obj X)).trans
      (congrArg e₀.inverse.obj (Functor.congr_obj hcomm X))
  have hq_unit : q.IsHomLift (e₀.functor.map (e₀.unitIso.hom.app (p.obj X)))
      (F.map ((e₀.liftFibered hcomm).unitIso.hom.app X)) := by
    have hmap : F.map (eL.unitIso.hom.app X) = eL.counitIso.inv.app (F.obj X) :=
      ((e₀.liftFibered hcomm).counitInv_app_functor X).symm
    have hq : q.IsHomLift (e₀.counitIso.inv.app (q.obj (F.obj X)))
        (F.map (eL.unitIso.hom.app X)) := by
      rw [hmap]
      exact liftFibered_counitIso_inv_isHomLift e₀ hcomm (F.obj X)
    have hbase : e₀.functor.map (e₀.unitIso.hom.app (p.obj X)) =
        e₀.counitIso.inv.app (e₀.functor.obj (p.obj X)) :=
      (e₀.counitInv_app_functor (p.obj X)).symm
    rw [hbase]
    have hnat : e₀.counitIso.inv.app (q.obj (F.obj X)) ≫
          eqToHom (congrArg (fun t => e₀.functor.obj (e₀.inverse.obj t))
            (Functor.congr_obj hcomm X)) =
        eqToHom (Functor.congr_obj hcomm X) ≫
          e₀.counitIso.inv.app (e₀.functor.obj (p.obj X)) := by
      have hn := (e₀.counitIso.inv.naturality (eqToHom (Functor.congr_obj hcomm X))).symm
      simpa only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj,
        eqToHom_map] using hn
    rw [← IsHomLift.lift_eqToHom_comp_iff (p := q) _ _ (Functor.congr_obj hcomm X), ← hnat,
      IsHomLift.lift_comp_eqToHom_iff]
    exact hq
  exact @Functor.isHomLift_of_map_of_comm _ _ _ _ _ _ _ _ _ _ _ _ hcomm _ _ _ _ _ rfl hobj
    (e₀.unitIso.hom.app (p.obj X)) _ hq_unit

/-- Every inverse unit component of `e₀.liftFibered hcomm` lifts the corresponding inverse unit
component of `e₀` through `p`. -/
lemma liftFibered_unitIso_inv_isHomLift (e₀ : 𝒮 ≌ 𝒯) (hcomm : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [F.IsEquivalence] (X : 𝒳) :
    p.IsHomLift (e₀.unitIso.inv.app (p.obj X)) ((e₀.liftFibered hcomm).unitIso.inv.app X) :=
  @IsHomLift.inv_lift_inv _ _ _ _ p _ _ _ _
    (e₀.unitIso.app (p.obj X)) ((e₀.liftFibered hcomm).unitIso.app X)
    (liftFibered_unitIso_hom_isHomLift e₀ hcomm X)

end Equivalence

end CategoryTheory
