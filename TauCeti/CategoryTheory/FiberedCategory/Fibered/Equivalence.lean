/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Equivalence
public import TauCeti.CategoryTheory.FiberedCategory.Fiber
public import TauCeti.CategoryTheory.FiberedCategory.Fibered.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration
public import TauCeti.CategoryTheory.FiberedCategory.Opposite

/-!
# Fiberwise equivalence criterion and equivalences of fibered categories

Given a strictly commuting square `w : F ⋙ q = p ⋙ f` of functors, `F` restricts to fiber
functors `CategoryTheory.Functor.Fiber.map w S : Fiber p S ⥤ Fiber q (f.obj S)`.

This module develops two closely related pieces of fibered-category theory:

1. **Fiberwise detection of equivalences**: when `p` is prefibered, `q` is an isofibration,
   `f` is an equivalence, and `F` sends `p`-cartesian morphisms to `q`-cartesian morphisms, `F` is
   an equivalence whenever every fiber functor `Fiber.map w S` is an equivalence.
2. **Strictly compatible equivalences (`CompatibleEquivalence`)**: an equivalence `𝒳 ≌ 𝒴`
   commuting strictly with a base equivalence `e₀ : 𝒮 ≌ 𝒯` on both functors and lifts of units
   and counits preserves and reflects strongly cartesian and strongly cocartesian morphisms,
   transports `IsFibered` and `IsFibered p.op` whenever both projections are isofibrations, and
   induces equivalences on all fibers when `p` is an isofibration. Conversely, between fibrations
   (or opfibrations), a morphism `F` over `f` extends to a `CompatibleEquivalence` iff `f` is an
   equivalence and every fiber functor `Fiber.map w S` is an equivalence (Grothendieck–Raynaud
   *SGA 1* Exposé VI; Shulman, *Framed bicategories and monoidal fibrations*, Propositions 7.5,
   7.7, and Corollary 7.9).

Sharpness examples at the end of the file show that `IsIsofibration` cannot be dropped from either
transfer of fibrations or the fiberwise essential-surjectivity criterion.

## Main declarations

* `CategoryTheory.Functor.Fiber.map`: the fiber functor `Fiber p S ⥤ Fiber q (f.obj S)`
  induced by `w : F ⋙ q = p ⋙ f`.
* `CategoryTheory.Functor.isEquivalence_of_fiberMap`: `F` is an equivalence from cartesian
  preservation, `p.IsPreFibered`, `q.IsIsofibration`, `f.IsEquivalence`, and fiberwise
  equivalences.
* `CategoryTheory.Functor.CompatibleEquivalence`: equivalence `𝒳 ≌ 𝒴` strictly compatible
  with `e₀ : 𝒮 ≌ 𝒯`.
* `CategoryTheory.Functor.CompatibleEquivalence.isStronglyCartesian_map_iff` and
  `CategoryTheory.Functor.CompatibleEquivalence.isStronglyCocartesian_map_iff`: invariance of
  strongly cartesian and strongly cocartesian morphisms.
* `CategoryTheory.Functor.CompatibleEquivalence.isFibered_iff_of_isIsofibration` and
  `CategoryTheory.Functor.CompatibleEquivalence.isFibered_op_iff_of_isIsofibration`: transfer of
  fibrations and opfibrations across a compatible equivalence of isofibrations.
* `CategoryTheory.Functor.CompatibleEquivalence.exists_compatibleEquivalence_iff` and
  `CategoryTheory.Functor.CompatibleEquivalence.exists_compatibleEquivalence_op_iff`: full
  fiberwise equivalence criteria for fibrations and opfibrations.

## References

* A. Grothendieck and M. Raynaud, *SGA 1* (Exposé VI).
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §7.
-/

public section

open CategoryTheory Category IsHomLift Opposite

namespace CategoryTheory

section SquareLifts

variable {𝒮 𝒯 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒯] [Category* 𝒳] [Category* 𝒴]
variable {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯}

private lemma comp_obj_eq {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f) (a : 𝒳) :
    q.obj (F.obj a) = f.obj (p.obj a) :=
  Functor.congr_obj w a

namespace IsHomLift

/-- A commuting square `w : F ⋙ q = p ⋙ f` carries a `p`-lift of `u` to a `q`-lift of
`f.map u`. -/
lemma map_of_comp_eq {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f) {R S : 𝒮} {a b : 𝒳}
    (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ] : q.IsHomLift (f.map u) (F.map φ) := by
  subst_hom_lift p u φ
  refine IsHomLift.of_commsq q (f.map (p.map φ)) (F.map φ) (comp_obj_eq w _)
    (comp_obj_eq w _) ?_
  simpa using (eqToIso w).hom.naturality φ

/-- A commuting square `w : F ⋙ q = p ⋙ f` sends vertical morphisms over `S` to vertical
morphisms over `f.obj S`. -/
lemma map_id_of_comp_eq {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f) {S : 𝒮} {a b : 𝒳}
    (φ : a ⟶ b) [p.IsHomLift (𝟙 S) φ] : q.IsHomLift (𝟙 (f.obj S)) (F.map φ) := by
  simpa using map_of_comp_eq w (𝟙 S) φ

/-- When `f` is faithful, a commuting square `w : F ⋙ q = p ⋙ f` reflects `IsHomLift` along
known endpoint equalities. -/
lemma of_map_of_comp_eq {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} [f.Faithful] (w : F ⋙ q = p ⋙ f)
    {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) (ha : p.obj a = R) (hb : p.obj b = S)
    [q.IsHomLift (f.map u) (F.map φ)] : p.IsHomLift u φ := by
  subst ha hb
  have : q.IsHomLift (f.map (p.map φ)) (F.map φ) := map_of_comp_eq w (p.map φ) φ
  have hmap : f.map (p.map φ) = f.map u :=
    (IsHomLift.fac q (f.map (p.map φ)) (F.map φ)).trans
      (IsHomLift.fac q (f.map u) (F.map φ)).symm
  exact (f.map_injective hmap) ▸ IsHomLift.map (p := p) φ

private lemma of_app_eq {C : Type*} [Category* C] {F G : C ⥤ 𝒮} (α : F ⟶ G)
    {A B : C} {a b : 𝒳} {φ : a ⟶ b} (h : A = B) (hφ : p.IsHomLift (α.app A) φ) :
    p.IsHomLift (α.app B) φ := by
  subst h
  exact hφ

end IsHomLift

namespace Functor.Fiber

/-- The functor `Fiber p S ⥤ Fiber q (f.obj S)` induced by a strictly commuting square
`w : F ⋙ q = p ⋙ f`. -/
-- Exposed: `fiberInclusion_map_map_map` and `opFunctor_comp_map_op` only typecheck when
-- `map` unfolds.
@[expose]
def map {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f) (S : 𝒮) :
    Fiber p S ⥤ Fiber q (f.obj S) :=
  Fiber.inducedFunctor (F := fiberInclusion ⋙ F)
    (by
      rw [Functor.assoc, w, ← Functor.assoc, fiberInclusion_comp_eq_const]
      exact Functor.ext (fun _ => rfl) (fun _ => by simp))

section Map

variable {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f) (S : 𝒮)

/-- `Fiber.map w S` acts on underlying objects by `F`. -/
@[simp]
lemma fiberInclusion_obj_map_obj (x : Fiber p S) :
    fiberInclusion.obj ((Fiber.map w S).obj x) = F.obj (fiberInclusion.obj x) :=
  (rfl)

/-- `Fiber.map w S` acts on underlying morphisms by `F`. -/
@[simp]
lemma fiberInclusion_map_map_map {x y : Fiber p S} (φ : x ⟶ y) :
    fiberInclusion.map ((Fiber.map w S).map φ) = F.map (fiberInclusion.map φ) :=
  (rfl)

/-- `Fiber.map w S` intertwines the fiber inclusions with `F`. -/
lemma map_comp_fiberInclusion : Fiber.map w S ⋙ fiberInclusion = fiberInclusion ⋙ F :=
  (rfl)

/-- `Fiber.map` on the identity square is the identity functor on the fiber. -/
@[simp]
lemma map_id (p : 𝒳 ⥤ 𝒮) (S : 𝒮) :
    Fiber.map (p := p) (q := p) (F := 𝟭 𝒳) (f := 𝟭 𝒮) rfl S = 𝟭 (Fiber p S) :=
  (rfl)

/-- `Fiber.map` respects vertical composition of commuting squares. -/
lemma map_comp {𝒵 𝒰 : Type*} [Category* 𝒵] [Category* 𝒰] {r : 𝒵 ⥤ 𝒰}
    {G : 𝒴 ⥤ 𝒵} {g : 𝒯 ⥤ 𝒰} (w₂ : G ⋙ r = q ⋙ g)
    (w₁₂ : (F ⋙ G) ⋙ r = p ⋙ (f ⋙ g)) :
    Fiber.map w S ⋙ Fiber.map w₂ (f.obj S) = Fiber.map w₁₂ S :=
  (rfl)

/-- If `F` is faithful, every induced fiber functor `Fiber.map w S` is faithful. -/
lemma map_faithful [F.Faithful] : (Fiber.map w S).Faithful where
  map_injective h := Fiber.hom_ext <| F.map_injective <| congrArg fiberInclusion.map h

/-- If `F` is full and `f` is faithful, every induced fiber functor `Fiber.map w S` is full. -/
lemma map_full [F.Full] [f.Faithful] : (Fiber.map w S).Full where
  map_surjective {x y} ψ := by
    let ψ' : F.obj (fiberInclusion.obj x) ⟶ F.obj (fiberInclusion.obj y) :=
      fiberInclusion.map ψ
    have hpre : F.map (F.preimage ψ') = ψ' := F.map_preimage ψ'
    have hq0 : q.IsHomLift (𝟙 (f.obj S)) ψ' := ψ.property
    have hq : q.IsHomLift (f.map (𝟙 S)) (F.map (F.preimage ψ')) := by
      rw [hpre]
      simpa using hq0
    have hlift : p.IsHomLift (𝟙 S) (F.preimage ψ') :=
      IsHomLift.of_map_of_comp_eq w (𝟙 S) _ x.property y.property
    refine ⟨Fiber.homOfLift (F.preimage ψ'), Fiber.hom_ext ?_⟩
    simp only [fiberInclusion_map_map_map, Fiber.fiberInclusion_map_homOfLift]
    rw [hpre]

/-- Under `Fiber.opFunctor`, `Fiber.map` of the opposite square intertwines with
`(Fiber.map w S).op`. -/
lemma opFunctor_comp_map_op (wop : F.op ⋙ q.op = p.op ⋙ f.op) :
    opFunctor p S ⋙ Fiber.map wop (op S) =
      (Fiber.map w S).op ⋙ opFunctor q (f.obj S) :=
  (rfl)

/-- A fiber functor `Fiber.map w S` is an equivalence iff the opposite fiber functor is an
equivalence. -/
lemma isEquivalence_map_op_iff (wop : F.op ⋙ q.op = p.op ⋙ f.op) :
    (Fiber.map wop (op S)).IsEquivalence ↔ (Fiber.map w S).IsEquivalence := by
  have hqop : (opFunctor q (f.obj S)).IsEquivalence :=
    (opEquivalence q (f.obj S)).isEquivalence_functor
  have hpop : (opFunctor p S).IsEquivalence :=
    (opEquivalence p S).isEquivalence_functor
  constructor
  · intro _
    have h1 : ((Fiber.map w S).op ⋙ opFunctor q (f.obj S)).IsEquivalence :=
      (opFunctor_comp_map_op w S wop) ▸ inferInstance
    have h2 : (Fiber.map w S).op.IsEquivalence :=
      Functor.isEquivalence_of_comp_right (Fiber.map w S).op (opFunctor q (f.obj S))
    have h3 : (Fiber.map w S).op.unop.IsEquivalence :=
      (Functor.asEquivalence (Fiber.map w S).op).unop.isEquivalence_functor
    exact Functor.isEquivalence_of_iso (Functor.opUnopIso (Fiber.map w S))
  · intro _
    have h1 : (opFunctor p S ⋙ Fiber.map wop (op S)).IsEquivalence :=
      (opFunctor_comp_map_op w S wop).symm ▸ inferInstance
    exact Functor.isEquivalence_of_comp_left (opFunctor p S) (Fiber.map wop (op S))

end Map

end Functor.Fiber

end SquareLifts

namespace Functor

section FiberCriteria

variable {𝒮 𝒯 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒯] [Category* 𝒳] [Category* 𝒴]
variable {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯}

/-- When `F` and `f` are faithful and `F` is full, a commuting square reflects cartesian
morphisms. -/
lemma IsCartesian.of_map_of_comp_eq [F.Full] [F.Faithful] [f.Faithful] (w : F ⋙ q = p ⋙ f)
    {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ]
    [q.IsCartesian (f.map u) (F.map φ)] : p.IsCartesian u φ where
  universal_property {a'} φ' hφ' := by
    have : q.IsHomLift (f.map u) (F.map φ') := IsHomLift.map_of_comp_eq w u φ'
    let χ := IsCartesian.map q (f.map u) (F.map φ) (F.map φ')
    have : q.IsHomLift (f.map (𝟙 R)) (F.map (F.preimage χ)) := by
      simpa using (inferInstance : q.IsHomLift (𝟙 (f.obj R)) χ)
    have hlift : p.IsHomLift (𝟙 R) (F.preimage χ) :=
      IsHomLift.of_map_of_comp_eq w (𝟙 R) (F.preimage χ)
        (IsHomLift.domain_eq p u φ') (IsHomLift.domain_eq p u φ)
    refine ⟨F.preimage χ, ⟨hlift, F.map_injective (by simp [χ])⟩, ?_⟩
    intro τ ⟨hτ₁, hτ₂⟩
    apply F.map_injective
    have := hτ₁
    have : q.IsHomLift (𝟙 (f.obj R)) (F.map τ) := IsHomLift.map_id_of_comp_eq w τ
    have huniq := IsCartesian.map_uniq q (f.map u) (F.map φ) (F.map φ') (F.map τ)
      (by rw [← F.map_comp, hτ₂])
    simpa [χ] using huniq

/-- When `F` and `f` are faithful and `F` is full, a commuting square reflects strongly cartesian
morphisms. -/
lemma IsStronglyCartesian.of_map_of_comp_eq [F.Full] [F.Faithful] [f.Faithful]
    (w : F ⋙ q = p ⋙ f) {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ]
    [q.IsStronglyCartesian (f.map u) (F.map φ)] : p.IsStronglyCartesian u φ where
  universal_property' {a'} g φ' hφ' := by
    have : q.IsHomLift (f.map g ≫ f.map u) (F.map φ') := by
      rw [← f.map_comp]
      exact IsHomLift.map_of_comp_eq w (g ≫ u) φ'
    let χ := IsStronglyCartesian.map q (f.map u) (F.map φ) (f' := f.map g ≫ f.map u) rfl (F.map φ')
    have : q.IsHomLift (f.map g) (F.map (F.preimage χ)) := by
      simpa using (inferInstance : q.IsHomLift (f.map g) χ)
    have hlift : p.IsHomLift g (F.preimage χ) :=
      IsHomLift.of_map_of_comp_eq w g (F.preimage χ) rfl (IsHomLift.domain_eq p u φ)
    refine ⟨F.preimage χ, ⟨hlift, F.map_injective (by simp [χ])⟩, ?_⟩
    intro τ ⟨hτ₁, hτ₂⟩
    apply F.map_injective
    have := hτ₁
    have : q.IsHomLift (f.map g) (F.map τ) := IsHomLift.map_of_comp_eq w g τ
    have huniq := IsStronglyCartesian.map_uniq q (f.map u) (F.map φ) (g := f.map g) rfl
      (F.map φ') (F.map τ) (by rw [← F.map_comp, hτ₂])
    simpa [χ] using huniq

private lemma fiberMap_pullback_factor_comp {𝒮 𝒯 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒯]
    [Category* 𝒳] [Category* 𝒴] {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯}
    (w : F ⋙ q = p ⋙ f) [p.IsPreFibered] {a b : 𝒳} {u : p.obj a ⟶ p.obj b} (g : a ⟶ b)
    (hg : p.IsHomLift u g) :
    let ψ := IsPreFibered.pullbackMap (p := p) (a := b) rfl u
    let a' : Fiber p (p.obj a) := Fiber.mk rfl
    let b' : Fiber p (p.obj a) := Fiber.mk (IsPreFibered.pullbackObj_proj (p := p) rfl u)
    let m : Fiber.fiberInclusion.obj a' ⟶ Fiber.fiberInclusion.obj b' :=
      @IsCartesian.map _ _ _ _ p _ _ _ _ u ψ _ a g hg
    let k : a' ⟶ b' := @Fiber.homOfLift _ _ _ _ p (p.obj a) a' b' m
      (@IsCartesian.map_isHomLift _ _ _ _ p _ _ _ _ u ψ _ a g hg)
    Fiber.fiberInclusion.map ((Fiber.map w (p.obj a)).map k) ≫ F.map ψ = F.map g := by
  intro ψ a' b' m k
  have hk : Fiber.fiberInclusion.map k = m :=
    @Fiber.fiberInclusion_map_homOfLift _ _ _ _ p (p.obj a) a' b' m
      (@IsCartesian.map_isHomLift _ _ _ _ p _ _ _ _ u ψ _ a g hg)
  have hstep : Fiber.fiberInclusion.map ((Fiber.map w (p.obj a)).map k) = F.map m :=
    (Fiber.fiberInclusion_map_map_map w (p.obj a) k).trans (congrArg F.map hk)
  have hm : F.map m ≫ F.map ψ = F.map g :=
    (F.map_comp m ψ).symm.trans
      (congrArg F.map (@IsCartesian.fac _ _ _ _ p _ _ _ _ u ψ _ a g hg))
  exact (congrArg (fun φ : F.obj a ⟶ F.obj (IsPreFibered.pullbackObj rfl u) =>
    φ ≫ F.map ψ) hstep).trans hm

/-- A cartesian functor over a faithful base functor that is faithful on all fibers is faithful. -/
lemma faithful_of_fiberMap (w : F ⋙ q = p ⋙ f) [p.IsPreFibered] [f.Faithful]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (f.map u) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.map w S).Faithful) : F.Faithful where
  map_injective {a b g₁ g₂} h := by
    have hu : p.map g₁ = p.map g₂ := f.map_injective <| by
      have := IsHomLift.map_of_comp_eq w (p.map g₁) g₁
      have := IsHomLift.map_of_comp_eq w (p.map g₂) g₂
      exact (IsHomLift.fac q (f.map (p.map g₁)) (F.map g₁)).trans
        (by simpa [h] using (IsHomLift.fac q (f.map (p.map g₂)) (F.map g₂)).symm)
    let ψ := IsPreFibered.pullbackMap (p := p) (a := b) rfl (p.map g₁)
    let b' : Fiber p (p.obj a) := Fiber.mk (IsPreFibered.pullbackObj_proj (p := p) rfl (p.map g₁))
    let a' : Fiber p (p.obj a) := Fiber.mk rfl
    have h₁ : p.IsHomLift (p.map g₁) g₁ := IsHomLift.map g₁
    have h₂ : p.IsHomLift (p.map g₁) g₂ := hu ▸ IsHomLift.map g₂
    let m₁ := @IsCartesian.map _ _ _ _ p _ _ _ _ (p.map g₁) ψ _ a g₁ h₁
    let m₂ := @IsCartesian.map _ _ _ _ p _ _ _ _ (p.map g₁) ψ _ a g₂ h₂
    let k₁ : a' ⟶ b' := @Fiber.homOfLift _ _ _ _ p (p.obj a) a' b' m₁
      (@IsCartesian.map_isHomLift _ _ _ _ p _ _ _ _ (p.map g₁) ψ _ a g₁ h₁)
    let k₂ : a' ⟶ b' := @Fiber.homOfLift _ _ _ _ p (p.obj a) a' b' m₂
      (@IsCartesian.map_isHomLift _ _ _ _ p _ _ _ _ (p.map g₁) ψ _ a g₂ h₂)
    have hq : q.IsCartesian (f.map (p.map g₁)) (F.map ψ) := hcart (p.map g₁) ψ
    have hq₁ : q.IsHomLift (𝟙 (f.obj (p.obj a)))
        (Fiber.fiberInclusion.map ((Fiber.map w (p.obj a)).map k₁)) :=
      IsHomLift.map_id_of_comp_eq w (Fiber.fiberInclusion.map k₁)
    have hq₂ : q.IsHomLift (𝟙 (f.obj (p.obj a)))
        (Fiber.fiberInclusion.map ((Fiber.map w (p.obj a)).map k₂)) :=
      IsHomLift.map_id_of_comp_eq w (Fiber.fiberInclusion.map k₂)
    have hk : k₁ = k₂ := (hfib (p.obj a)).map_injective <| Fiber.hom_ext <|
      @IsCartesian.ext _ _ _ _ q _ _ _ _ (f.map (p.map g₁)) (F.map ψ) hq _ _ _ hq₁ hq₂
        ((fiberMap_pullback_factor_comp w g₁ h₁).trans
          (h.trans (fiberMap_pullback_factor_comp w g₂ h₂).symm))
    have hk₁ : Fiber.fiberInclusion.map k₁ = m₁ :=
      @Fiber.fiberInclusion_map_homOfLift _ _ _ _ p (p.obj a) a' b' m₁
        (@IsCartesian.map_isHomLift _ _ _ _ p _ _ _ _ (p.map g₁) ψ _ a g₁ h₁)
    have hk₂ : Fiber.fiberInclusion.map k₂ = m₂ :=
      @Fiber.fiberInclusion_map_homOfLift _ _ _ _ p (p.obj a) a' b' m₂
        (@IsCartesian.map_isHomLift _ _ _ _ p _ _ _ _ (p.map g₁) ψ _ a g₂ h₂)
    have hval : m₁ = m₂ := by
      have hk' := congrArg Fiber.fiberInclusion.map hk
      rwa [hk₁, hk₂] at hk'
    rw [← @IsCartesian.fac _ _ _ _ p _ _ _ _ (p.map g₁) ψ _ a g₁ h₁,
      ← @IsCartesian.fac _ _ _ _ p _ _ _ _ (p.map g₁) ψ _ a g₂ h₂]
    exact congrArg (· ≫ ψ) hval

/-- A cartesian functor over a full base functor that is full on all fibers is full. -/
lemma full_of_fiberMap (w : F ⋙ q = p ⋙ f) [p.IsPreFibered] [f.Full]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (f.map u) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.map w S).Full) : F.Full where
  map_surjective {a b} φ := by
    let u₀ : f.obj (p.obj a) ⟶ f.obj (p.obj b) :=
      eqToHom (comp_obj_eq w a).symm ≫ q.map φ ≫ eqToHom (comp_obj_eq w b)
    let u : p.obj a ⟶ p.obj b := f.preimage u₀
    have hφlift : q.IsHomLift (f.map u) φ :=
      IsHomLift.of_commsq q (f.map u) φ (comp_obj_eq w a) (comp_obj_eq w b) (by simp [u, u₀])
    let ψ := IsPreFibered.pullbackMap (p := p) (a := b) rfl u
    have hq : q.IsCartesian (f.map u) (F.map ψ) := hcart u ψ
    let χ := IsCartesian.map q (f.map u) (F.map ψ) φ
    let a' : Fiber p (p.obj a) := Fiber.mk rfl
    let b' : Fiber p (p.obj a) := Fiber.mk (IsPreFibered.pullbackObj_proj (p := p) rfl u)
    have hχlift : q.IsHomLift (𝟙 (f.obj (p.obj a))) χ := by
      have := IsCartesian.map_isHomLift q (f.map u) (F.map ψ) φ
      simpa using this
    let χ' : (Fiber.map w (p.obj a)).obj a' ⟶ (Fiber.map w (p.obj a)).obj b' :=
      @Fiber.homOfLift _ _ _ _ q (f.obj (p.obj a)) _ _ χ hχlift
    obtain ⟨k, hk⟩ := (hfib (p.obj a)).map_surjective χ'
    let k' : a ⟶ IsPreFibered.pullbackObj (p := p) (a := b) rfl u :=
      Fiber.fiberInclusion.map k
    refine ⟨k' ≫ ψ, ?_⟩
    have hval : F.map k' = χ := by
      have hχ : Fiber.fiberInclusion.map χ' = χ :=
        @Fiber.fiberInclusion_map_homOfLift _ _ _ _ q (f.obj (p.obj a))
          ((Fiber.map w (p.obj a)).obj a') ((Fiber.map w (p.obj a)).obj b') χ hχlift
      have hk' := congrArg Fiber.fiberInclusion.map hk
      rw [Fiber.fiberInclusion_map_map_map, hχ] at hk'
      exact hk'
    rw [F.map_comp, hval, IsCartesian.fac]

/-- When `q` is an isofibration and `f` is essentially surjective, essential surjectivity on all
fibers implies essential surjectivity of `F`. -/
lemma essSurj_of_fiberMap (w : F ⋙ q = p ⋙ f) [q.IsIsofibration] [f.EssSurj]
    (hfib : ∀ S : 𝒮, (Fiber.map w S).EssSurj) : F.EssSurj where
  mem_essImage y := by
    let S := f.objPreimage (q.obj y)
    let e : f.obj S ≅ q.obj y := f.objObjPreimageIso (q.obj y)
    obtain ⟨y', φ₁, hφ₁⟩ := IsIsofibration.exists_iso_lift q rfl e
    have hy' : q.obj y' = f.obj S := IsHomLift.domain_eq q e.hom φ₁.hom
    let y'_fib : Fiber q (f.obj S) := Fiber.mk hy'
    have := hfib S
    let x_fib : Fiber p S := (Fiber.map w S).objPreimage y'_fib
    let φ₂ : F.obj (Fiber.fiberInclusion.obj x_fib) ≅ y' :=
      Fiber.fiberInclusion.mapIso ((Fiber.map w S).objObjPreimageIso y'_fib)
    exact ⟨Fiber.fiberInclusion.obj x_fib, ⟨φ₂ ≪≫ φ₁⟩⟩

/-- Fiberwise detection of equivalences: a cartesian functor over a base equivalence, from a
prefibered category to an isofibration, is an equivalence when every fiber functor is an
equivalence. -/
lemma isEquivalence_of_fiberMap (w : F ⋙ q = p ⋙ f) [p.IsPreFibered] [q.IsIsofibration]
    [f.IsEquivalence]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (f.map u) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.map w S).IsEquivalence) : F.IsEquivalence :=
  have : F.Faithful := faithful_of_fiberMap w hcart fun _ => inferInstance
  have : F.Full := full_of_fiberMap w hcart fun _ => inferInstance
  have : F.EssSurj := essSurj_of_fiberMap w fun _ => inferInstance
  {}

end FiberCriteria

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
  functor_comp := by
    rw [Equivalence.trans_functor, Functor.assoc, e₂.functor_comp, ← Functor.assoc,
      e₁.functor_comp, Functor.assoc]
    rfl
  inverse_comp := by
    rw [Equivalence.trans_inverse, Functor.assoc, e₁.inverse_comp, ← Functor.assoc,
      e₂.inverse_comp, Functor.assoc]
    rfl
  unit_isHomLift x := by
    have hu₁ := e₁.unit_isHomLift x
    have h1 : q.IsHomLift (e₀'.unit.app (e₀.functor.obj (p.obj x)))
        (e₂.equiv.unit.app (e₁.equiv.functor.obj x)) :=
      IsHomLift.of_app_eq e₀'.unit (comp_obj_eq e₁.functor_comp x)
        (e₂.unit_isHomLift (e₁.equiv.functor.obj x))
    have h2 : p.IsHomLift (e₀.inverse.map (e₀'.unit.app (e₀.functor.obj (p.obj x))))
        (e₁.equiv.inverse.map (e₂.equiv.unit.app (e₁.equiv.functor.obj x))) :=
      IsHomLift.map_of_comp_eq e₁.inverse_comp _ _
    have hc : p.IsHomLift (e₀.unit.app (p.obj x) ≫
        e₀.inverse.map (e₀'.unit.app (e₀.functor.obj (p.obj x))))
        (e₁.equiv.unit.app x ≫
          e₁.equiv.inverse.map (e₂.equiv.unit.app (e₁.equiv.functor.obj x))) :=
      inferInstance
    simpa [Equivalence.trans] using hc
  counit_isHomLift y := by
    have hc₂ := e₂.counit_isHomLift y
    have h1 : q.IsHomLift (e₀.counit.app (e₀'.inverse.obj (r.obj y)))
        (e₁.equiv.counit.app (e₂.equiv.inverse.obj y)) :=
      IsHomLift.of_app_eq e₀.counit (comp_obj_eq e₂.inverse_comp y)
        (e₁.counit_isHomLift (e₂.equiv.inverse.obj y))
    have h2 : r.IsHomLift (e₀'.functor.map (e₀.counit.app (e₀'.inverse.obj (r.obj y))))
        (e₂.equiv.functor.map (e₁.equiv.counit.app (e₂.equiv.inverse.obj y))) :=
      IsHomLift.map_of_comp_eq e₂.functor_comp _ _
    have hc : r.IsHomLift (e₀'.functor.map (e₀.counit.app (e₀'.inverse.obj (r.obj y))) ≫
        e₀'.counit.app (r.obj y))
        (e₂.equiv.functor.map (e₁.equiv.counit.app (e₂.equiv.inverse.obj y)) ≫
          e₂.equiv.counit.app y) :=
      inferInstance
    simpa [Equivalence.trans] using hc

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
    simpa [Equivalence.op] using IsHomLift.op (p := p)
      (e₀.unitInv.app (p.obj x.unop)) (e.equiv.unitInv.app x.unop)
  counit_isHomLift y := by
    have : q.IsHomLift (e₀.counitInv.app (q.obj y.unop)) (e.equiv.counitInv.app y.unop) :=
      e.counitInv_isHomLift y.unop
    simpa [Equivalence.op] using IsHomLift.op (p := q)
      (e₀.counitInv.app (q.obj y.unop)) (e.equiv.counitInv.app y.unop)

/-- The underlying equivalence of `e.op` is `e.equiv.op`. -/
@[simp]
lemma op_equiv (e : CompatibleEquivalence p q e₀) : e.op.equiv = e.equiv.op :=
  (rfl)

private lemma isHomLift_transpose_right {R : 𝒮} {a : 𝒳} {c : 𝒴}
    (e : CompatibleEquivalence p q e₀) (ha : p.obj a = R) (g : q.obj c ⟶ e₀.functor.obj R)
    (τ : c ⟶ e.equiv.functor.obj a) [q.IsHomLift g τ] :
    p.IsHomLift (e₀.inverse.map g ≫ e₀.unitInv.app R)
      (e.equiv.inverse.map τ ≫ e.equiv.unitInv.app a) := by
  have : p.IsHomLift (e₀.inverse.map g) (e.equiv.inverse.map τ) :=
    IsHomLift.map_of_comp_eq e.inverse_comp g τ
  have : p.IsHomLift (e₀.unitInv.app R) (e.equiv.unitInv.app a) := by
    subst ha
    exact e.unitInv_isHomLift a
  exact inferInstance

private lemma isHomLift_transpose_left {R : 𝒮} {a : 𝒳} {c : 𝒴}
    (e : CompatibleEquivalence p q e₀) (g : q.obj c ⟶ e₀.functor.obj R)
    (χ₀ : e.equiv.inverse.obj c ⟶ a)
    [p.IsHomLift (e₀.inverse.map g ≫ e₀.unitInv.app R) χ₀] :
    q.IsHomLift g (e.equiv.counitInv.app c ≫ e.equiv.functor.map χ₀) := by
  have h1 : q.IsHomLift (e₀.counitInv.app (q.obj c)) (e.equiv.counitInv.app c) :=
    e.counitInv_isHomLift c
  have h2 : q.IsHomLift (e₀.functor.map (e₀.inverse.map g ≫ e₀.unitInv.app R))
      (e.equiv.functor.map χ₀) :=
    IsHomLift.map_of_comp_eq e.functor_comp _ χ₀
  have hcomp : q.IsHomLift (e₀.counitInv.app (q.obj c) ≫
      e₀.functor.map (e₀.inverse.map g ≫ e₀.unitInv.app R))
      (e.equiv.counitInv.app c ≫ e.equiv.functor.map χ₀) :=
    inferInstance
  simpa [e₀.fun_inv_map, e₀.counit_app_functor] using hcomp

/-- A compatible equivalence preserves strongly cartesian morphisms. -/
lemma isStronglyCartesian_map (e : CompatibleEquivalence p q e₀) {R S : 𝒮} {a b : 𝒳}
    (u : R ⟶ S) (φ : a ⟶ b) [p.IsStronglyCartesian u φ] :
    q.IsStronglyCartesian (e₀.functor.map u) (e.equiv.functor.map φ) where
  toIsHomLift := IsHomLift.map_of_comp_eq e.functor_comp u φ
  universal_property' {c} g ψ hψ := by
    have hψlift : p.IsHomLift ((e₀.inverse.map g ≫ e₀.unitInv.app R) ≫ u)
        (e.equiv.inverse.map ψ ≫ e.equiv.unitInv.app b) := by
      have : p.IsHomLift (e₀.inverse.map (g ≫ e₀.functor.map u)) (e.equiv.inverse.map ψ) :=
        IsHomLift.map_of_comp_eq e.inverse_comp _ ψ
      have : p.IsHomLift (e₀.unitInv.app S) (e.equiv.unitInv.app b) :=
        (IsHomLift.codomain_eq p u φ) ▸ e.unitInv_isHomLift b
      simpa [e₀.inv_fun_map] using
        (inferInstance : p.IsHomLift
          (e₀.inverse.map (g ≫ e₀.functor.map u) ≫ e₀.unitInv.app S)
          (e.equiv.inverse.map ψ ≫ e.equiv.unitInv.app b))
    let g' := e₀.inverse.map g ≫ e₀.unitInv.app R
    let ψ' := e.equiv.inverse.map ψ ≫ e.equiv.unitInv.app b
    let χ₀ := IsStronglyCartesian.map p u φ (f' := g' ≫ u) rfl ψ'
    have hχlift := isHomLift_transpose_left e g χ₀
    have hχfac : (e.equiv.counitInv.app c ≫ e.equiv.functor.map χ₀) ≫ e.equiv.functor.map φ =
        ψ := by
      rw [assoc, ← e.equiv.functor.map_comp, IsStronglyCartesian.fac p u φ rfl ψ']
      simp [ψ']
    refine ⟨e.equiv.counitInv.app c ≫ e.equiv.functor.map χ₀, ⟨hχlift, hχfac⟩, ?_⟩
    intro τ ⟨hτ₁, hτ₂⟩
    have hτlift := isHomLift_transpose_right e (IsHomLift.domain_eq p u φ) g τ
    have hτ' : e.equiv.inverse.map τ ≫ e.equiv.unitInv.app a = χ₀ := by
      apply IsStronglyCartesian.map_uniq p u φ rfl ψ'
      simp [ψ', ← hτ₂]
    have hinv := congrArg (fun k => e.equiv.counitInv.app c ≫ e.equiv.functor.map k) hτ'
    simpa using hinv

/-- A compatible equivalence preserves and reflects strongly cartesian morphisms. -/
lemma isStronglyCartesian_map_iff (e : CompatibleEquivalence p q e₀) {R S : 𝒮} {a b : 𝒳}
    (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ] :
    q.IsStronglyCartesian (e₀.functor.map u) (e.equiv.functor.map φ) ↔
      p.IsStronglyCartesian u φ :=
  ⟨fun _ => IsStronglyCartesian.of_map_of_comp_eq e.functor_comp u φ,
    fun _ => e.isStronglyCartesian_map u φ⟩

/-- A compatible equivalence preserves strongly cocartesian morphisms. -/
lemma isStronglyCocartesian_map (e : CompatibleEquivalence p q e₀) {R S : 𝒮} {a b : 𝒳}
    (u : R ⟶ S) (φ : a ⟶ b) [p.IsStronglyCocartesian u φ] :
    q.IsStronglyCocartesian (e₀.functor.map u) (e.equiv.functor.map φ) := by
  have : p.op.IsStronglyCartesian u.op φ.op := inferInstance
  have : q.op.IsStronglyCartesian (e₀.op.functor.map u.op) (e.op.equiv.functor.map φ.op) :=
    e.op.isStronglyCartesian_map u.op φ.op
  have : q.op.IsStronglyCartesian (e₀.functor.map u).op (e.equiv.functor.map φ).op := this
  exact IsStronglyCocartesian.of_isStronglyCartesian_op (e₀.functor.map u)
    (e.equiv.functor.map φ)

/-- A compatible equivalence preserves and reflects strongly cocartesian morphisms. -/
lemma isStronglyCocartesian_map_iff (e : CompatibleEquivalence p q e₀) {R S : 𝒮} {a b : 𝒳}
    (u : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift u φ] :
    q.IsStronglyCocartesian (e₀.functor.map u) (e.equiv.functor.map φ) ↔
      p.IsStronglyCocartesian u φ :=
  ⟨fun _ => by
      have : q.op.IsStronglyCartesian (e₀.op.functor.map u.op) (e.op.equiv.functor.map φ.op) :=
        inferInstanceAs (q.op.IsStronglyCartesian (e₀.functor.map u).op (e.equiv.functor.map φ).op)
      have : p.op.IsHomLift u.op φ.op := inferInstance
      have : p.op.IsStronglyCartesian u.op φ.op :=
        (e.op.isStronglyCartesian_map_iff u.op φ.op).mp inferInstance
      exact IsStronglyCocartesian.of_isStronglyCartesian_op u φ,
    fun _ => e.isStronglyCocartesian_map u φ⟩

/-- Across a compatible equivalence, if `q` is fibered and `p` is an isofibration, then `p` is
fibered. -/
lemma isFibered_of_isIsofibration (e : CompatibleEquivalence p q e₀) [q.IsFibered]
    [p.IsIsofibration] : p.IsFibered := by
  refine (IsFibered.iff_exists_isStronglyCartesian p).mpr fun a R u => ?_
  obtain ⟨y, ψ, hψ⟩ :=
    IsPreFibered.exists_isCartesian q (comp_obj_eq e.functor_comp a) (e₀.functor.map u)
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
    rw [comp_obj_eq e.inverse_comp y, IsHomLift.domain_eq q (e₀.functor.map u) ψ]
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

private lemma essSurj_fiberMap (e : CompatibleEquivalence p q e₀) [p.IsIsofibration] (S : 𝒮) :
    (Fiber.map e.functor_comp S).EssSurj := by
  refine ⟨fun y => ?_⟩
  have hx : p.obj (e.equiv.inverse.obj y.val) = e₀.inverse.obj (e₀.functor.obj S) := by
    rw [comp_obj_eq e.inverse_comp y.val, y.property]
  obtain ⟨x, φ, hφ⟩ := IsIsofibration.exists_iso_lift p hx (e₀.unitIso.app S)
  have hlift_φ : p.IsHomLift (e₀.unit.app S) φ.hom := hφ
  have hxS : p.obj x = S := IsHomLift.domain_eq p (e₀.unit.app S) φ.hom
  have h1 : q.IsHomLift (e₀.functor.map (e₀.unit.app S)) (e.equiv.functor.map φ.hom) :=
    IsHomLift.map_of_comp_eq e.functor_comp _ φ.hom
  have h2 : q.IsHomLift (e₀.counit.app (e₀.functor.obj S)) (e.equiv.counit.app y.val) :=
    IsHomLift.of_app_eq e₀.counit y.property (e.counit_isHomLift y.val)
  have hlift : q.IsHomLift (𝟙 (e₀.functor.obj S))
      (e.equiv.functor.map φ.hom ≫ e.equiv.counit.app y.val) := by
    simpa using (inferInstance : q.IsHomLift
      (e₀.functor.map (e₀.unit.app S) ≫ e₀.counit.app (e₀.functor.obj S))
      (e.equiv.functor.map φ.hom ≫ e.equiv.counit.app y.val))
  let ψ_amb : (e.equiv.functor.obj x) ≅ y.val :=
    e.equiv.functor.mapIso φ ≪≫ e.equiv.counitIso.app y.val
  have hψ_amb : q.IsHomLift (Iso.refl (e₀.functor.obj S)).hom ψ_amb.hom := hlift
  have hinv : q.IsHomLift (𝟙 (e₀.functor.obj S))
      (e.equiv.counitInv.app y.val ≫ e.equiv.functor.map φ.inv) := by
    simpa [ψ_amb] using IsHomLift.inv_lift_inv q (Iso.refl (e₀.functor.obj S)) ψ_amb
  let z := (Fiber.map e.functor_comp S).obj (Fiber.mk hxS)
  let ψ_hom : z ⟶ y := @Fiber.homOfLift _ _ _ _ q (e₀.functor.obj S) z y _ hlift
  let ψ_inv : y ⟶ z := @Fiber.homOfLift _ _ _ _ q (e₀.functor.obj S) y z _ hinv
  have hm1 : Fiber.fiberInclusion.map ψ_hom =
      e.equiv.functor.map φ.hom ≫ e.equiv.counit.app y.val :=
    @Fiber.fiberInclusion_map_homOfLift _ _ _ _ q (e₀.functor.obj S) z y _ hlift
  have hm2 : Fiber.fiberInclusion.map ψ_inv =
      e.equiv.counitInv.app y.val ≫ e.equiv.functor.map φ.inv :=
    @Fiber.fiberInclusion_map_homOfLift _ _ _ _ q (e₀.functor.obj S) y z _ hinv
  let ψ : z ≅ y :=
    { hom := ψ_hom, inv := ψ_inv
      hom_inv_id := Fiber.hom_ext <| by
        rw [Fiber.fiberInclusion.map_comp, Fiber.fiberInclusion.map_id, hm1, hm2]
        exact ψ_amb.hom_inv_id
      inv_hom_id := Fiber.hom_ext <| by
        rw [Fiber.fiberInclusion.map_comp, Fiber.fiberInclusion.map_id, hm1, hm2]
        exact ψ_amb.inv_hom_id }
  exact ⟨Fiber.mk hxS, ⟨ψ⟩⟩

/-- A compatible equivalence out of an isofibration induces an equivalence on every fiber. -/
lemma isEquivalence_fiberMap (e : CompatibleEquivalence p q e₀) [p.IsIsofibration] (S : 𝒮) :
    (Fiber.map e.functor_comp S).IsEquivalence :=
  have : (Fiber.map e.functor_comp S).Faithful := Fiber.map_faithful e.functor_comp S
  have : (Fiber.map e.functor_comp S).Full := Fiber.map_full e.functor_comp S
  have : (Fiber.map e.functor_comp S).EssSurj := essSurj_fiberMap e S
  {}

private structure PreimageFibData (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (e₀ : 𝒮 ≌ 𝒯)
    {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor) [q.IsIsofibration]
    (hfib : ∀ S : 𝒮, (Fiber.map w S).EssSurj) (y : 𝒴) where
  obj : Fiber p (e₀.inverse.obj (q.obj y))
  counit : F.obj obj.val ≅ y
  counit_isHomLift : q.IsHomLift (e₀.counit.app (q.obj y)) counit.hom

private noncomputable def mkPreimageFibData {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor)
    [q.IsIsofibration] (hfib : ∀ S : 𝒮, (Fiber.map w S).EssSurj) (y : 𝒴) :
    PreimageFibData p q e₀ w hfib y := by
  let S := e₀.inverse.obj (q.obj y)
  have := hfib S
  let φ₁ :=
    IsIsofibration.exists_iso_lift q (R := e₀.functor.obj S) rfl (e₀.counitIso.app (q.obj y))
  let y₀ : 𝒴 := φ₁.choose
  let e₁ : y₀ ≅ y := φ₁.choose_spec.choose
  have he₁ : q.IsHomLift (e₀.counit.app (q.obj y)) e₁.hom := φ₁.choose_spec.choose_spec
  let y₀_fib : Fiber q (e₀.functor.obj S) :=
    Fiber.mk (@IsHomLift.domain_eq _ _ _ _ q _ _ _ _ (e₀.counit.app (q.obj y)) e₁.hom he₁)
  let x_fib : Fiber p S := (Fiber.map w S).objPreimage y₀_fib
  let e₂ : F.obj x_fib.val ≅ y₀ :=
    Fiber.fiberInclusion.mapIso ((Fiber.map w S).objObjPreimageIso y₀_fib)
  have he₂ : q.IsHomLift (𝟙 (e₀.functor.obj S)) e₂.hom :=
    ((Fiber.map w S).objObjPreimageIso y₀_fib).hom.property
  exact
    { obj := x_fib
      counit := e₂ ≪≫ e₁
      counit_isHomLift := by
        simpa using (inferInstance : q.IsHomLift
          (𝟙 (e₀.functor.obj S) ≫ e₀.counit.app (q.obj y)) (e₂.hom ≫ e₁.hom)) }

private noncomputable def ofFullyFaithfulInverse {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor)
    [F.Full] [F.Faithful] [q.IsIsofibration] (hfib : ∀ S : 𝒮, (Fiber.map w S).EssSurj)
    (d : ∀ y : 𝒴, PreimageFibData p q e₀ w hfib y) : 𝒴 ⥤ 𝒳 where
  obj y := (d y).obj.val
  map {y₁ y₂} g := F.preimage ((d y₁).counit.hom ≫ g ≫ (d y₂).counit.inv)
  map_id y := F.map_injective (by simp)
  map_comp f g := F.map_injective (by simp)

private lemma ofFullyFaithful_inverse_comp {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor)
    [F.Full] [F.Faithful] [q.IsIsofibration] (hfib : ∀ S : 𝒮, (Fiber.map w S).EssSurj)
    (d : ∀ y : 𝒴, PreimageFibData p q e₀ w hfib y) :
    ofFullyFaithfulInverse w hfib d ⋙ p = q ⋙ e₀.inverse := by
  refine Functor.ext (fun y => (d y).obj.property) fun {y₁ y₂} g => ?_
  have : q.IsHomLift (e₀.counit.app (q.obj y₁)) (d y₁).counit.hom := (d y₁).counit_isHomLift
  have hc₂' : q.IsHomLift (e₀.counitIso.app (q.obj y₂)).hom (d y₂).counit.hom :=
    (d y₂).counit_isHomLift
  have : q.IsHomLift (e₀.counitInv.app (q.obj y₂)) (d y₂).counit.inv :=
    IsHomLift.inv_lift_inv q (e₀.counitIso.app (q.obj y₂)) (d y₂).counit
  have hq : q.IsHomLift (e₀.functor.map (e₀.inverse.map (q.map g)))
      (F.map ((ofFullyFaithfulInverse w hfib d).map g)) := by
    have hcomp : q.IsHomLift (e₀.counit.app (q.obj y₁) ≫ q.map g ≫ e₀.counitInv.app (q.obj y₂))
        ((d y₁).counit.hom ≫ g ≫ (d y₂).counit.inv) := inferInstance
    simpa [ofFullyFaithfulInverse, e₀.fun_inv_map] using hcomp
  have hp : p.IsHomLift (e₀.inverse.map (q.map g))
      ((ofFullyFaithfulInverse w hfib d).map g) :=
    IsHomLift.of_map_of_comp_eq w (e₀.inverse.map (q.map g)) _
      (d y₁).obj.property (d y₂).obj.property
  simpa using IsHomLift.fac' p (e₀.inverse.map (q.map g))
    ((ofFullyFaithfulInverse w hfib d).map g)

/-- Extend a full, faithful, fiberwise essentially surjective functor `F : 𝒳 ⥤ 𝒴` over
`e₀.functor` (into an isofibration `q`) to a `CompatibleEquivalence`. -/
noncomputable def ofFullyFaithful {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor) [F.Full]
    [F.Faithful] [q.IsIsofibration] (hfib : ∀ S : 𝒮, (Fiber.map w S).EssSurj) :
    CompatibleEquivalence p q e₀ :=
  let d := mkPreimageFibData w hfib
  let G := ofFullyFaithfulInverse w hfib d
  let counitIso : G ⋙ F ≅ 𝟭 𝒴 :=
    NatIso.ofComponents (fun y => (d y).counit) fun {y₁ y₂} g => by
      simp [G, ofFullyFaithfulInverse]
  let unitIso : 𝟭 𝒳 ≅ F ⋙ G :=
    NatIso.ofComponents (fun x => (F.preimageIso (d (F.obj x)).counit).symm) fun {x₁ x₂} g => by
      apply F.map_injective
      simp [G, ofFullyFaithfulInverse]
  { equiv :=
      { functor := F
        inverse := G
        unitIso := unitIso
        counitIso := counitIso
        functor_unitIso_comp := fun x => by
          have h1 : unitIso.hom.app x = (F.preimageIso (d (F.obj x)).counit).inv := rfl
          have h2 : counitIso.hom.app (F.obj x) = (d (F.obj x)).counit.hom := rfl
          rw [h1, h2]
          erw [F.map_preimage]
          exact Iso.inv_hom_id _ }
    functor_comp := w
    inverse_comp := ofFullyFaithful_inverse_comp w hfib d
    unit_isHomLift := fun x => by
      have hc : q.IsHomLift (e₀.counitIso.app (q.obj (F.obj x))).hom (d (F.obj x)).counit.hom :=
        (d (F.obj x)).counit_isHomLift
      have hcinv := IsHomLift.inv_lift_inv q (e₀.counitIso.app (q.obj (F.obj x)))
        (d (F.obj x)).counit
      have hunit : F.map (unitIso.hom.app x) = (d (F.obj x)).counit.inv := by
        have h1 : unitIso.hom.app x = (F.preimageIso (d (F.obj x)).counit).inv := rfl
        rw [h1]
        exact F.map_preimage _
      have hq : q.IsHomLift (e₀.functor.map (e₀.unit.app (p.obj x)))
          (F.map (unitIso.hom.app x)) := by
        have hcomp : q.IsHomLift (e₀.counitInv.app (e₀.functor.obj (p.obj x)))
            (d (F.obj x)).counit.inv :=
          IsHomLift.of_app_eq e₀.counitInv (comp_obj_eq w x) hcinv
        have hq' : q.IsHomLift (e₀.functor.map (e₀.unit.app (p.obj x)))
            (d (F.obj x)).counit.inv := by
          simpa [e₀.counitInv_app_functor] using hcomp
        rw [hunit]
        exact hq'
      exact IsHomLift.of_map_of_comp_eq w (e₀.unit.app (p.obj x)) (unitIso.hom.app x)
        rfl ((d (F.obj x)).obj.property.trans (congrArg e₀.inverse.obj (comp_obj_eq w x)))
    counit_isHomLift := fun y => (d y).counit_isHomLift }

/-- The underlying forward functor of `ofFullyFaithful w hfib` is `F`. -/
@[simp]
lemma ofFullyFaithful_equiv_functor {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor) [F.Full]
    [F.Faithful] [q.IsIsofibration] (hfib : ∀ S : 𝒮, (Fiber.map w S).EssSurj) :
    (ofFullyFaithful w hfib).equiv.functor = F :=
  (rfl)

/-- Extend a cartesian functor `F : 𝒳 ⥤ 𝒴` over `e₀.functor` (from a prefibered category `p`
to an isofibration `q`) that is an equivalence on every fiber to a `CompatibleEquivalence`. -/
noncomputable def ofFiberMap {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor) [p.IsPreFibered]
    [q.IsIsofibration]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (e₀.functor.map u) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.map w S).IsEquivalence) : CompatibleEquivalence p q e₀ :=
  have : F.Full := full_of_fiberMap w hcart fun S => (hfib S).full
  have : F.Faithful := faithful_of_fiberMap w hcart fun S => (hfib S).faithful
  ofFullyFaithful w fun S => (hfib S).essSurj

/-- The underlying forward functor of `ofFiberMap w hcart hfib` is `F`. -/
@[simp]
lemma ofFiberMap_equiv_functor {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor) [p.IsPreFibered]
    [q.IsIsofibration]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (e₀.functor.map u) (F.map φ))
    (hfib : ∀ S : 𝒮, (Fiber.map w S).IsEquivalence) :
    (ofFiberMap w hcart hfib).equiv.functor = F :=
  (rfl)

/-- Between fibrations, a cartesian functor `F` over a base equivalence `e₀` extends to a
compatible equivalence iff every induced fiber functor is an equivalence. -/
lemma exists_compatibleEquivalence_over_iff {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor)
    [p.IsFibered] [q.IsFibered]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (e₀.functor.map u) (F.map φ)) :
    (∃ e : CompatibleEquivalence p q e₀, e.equiv.functor = F) ↔
      ∀ S : 𝒮, (Fiber.map w S).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩ S
    exact e.isEquivalence_fiberMap S
  · intro hfib
    exact ⟨ofFiberMap w hcart hfib, rfl⟩

/-- Between fibrations, a cartesian functor `F` over `f` extends to a compatible equivalence over
some base equivalence extending `f` iff `f` is an equivalence and every fiber functor is an
equivalence (Shulman [Sh, Corollary 7.9]). -/
lemma exists_compatibleEquivalence_iff {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f)
    [p.IsFibered] [q.IsFibered]
    (hcart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCartesian u φ],
      q.IsCartesian (f.map u) (F.map φ)) :
    (∃ (e₀ : 𝒮 ≌ 𝒯) (_ : e₀.functor = f) (e : CompatibleEquivalence p q e₀),
        e.equiv.functor = F) ↔
      f.IsEquivalence ∧ ∀ S : 𝒮, (Fiber.map w S).IsEquivalence := by
  constructor
  · rintro ⟨e₀, rfl, e, rfl⟩
    exact ⟨e₀.isEquivalence_functor, fun S => e.isEquivalence_fiberMap S⟩
  · rintro ⟨hf, hfib⟩
    refine ⟨f.asEquivalence, rfl, ?_⟩
    exact ⟨ofFiberMap (e₀ := f.asEquivalence) w hcart hfib, rfl⟩

private lemma isHomLift_changeFunctor_unit {𝒮 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒳]
    [Category* 𝒴] {p : 𝒳 ⥤ 𝒮} (e : 𝒳 ≌ 𝒴) {G : 𝒳 ⥤ 𝒴} (h : e.functor = G)
    {R S : 𝒮} (u : R ⟶ S) (x : 𝒳) (hu : p.IsHomLift u (e.unit.app x)) :
    p.IsHomLift u ((e.changeFunctor (eqToIso h)).unit.app x) := by
  subst h
  simpa using hu

private lemma isHomLift_changeFunctor_counit {𝒯 𝒳 𝒴 : Type*} [Category* 𝒯] [Category* 𝒳]
    [Category* 𝒴] {q : 𝒴 ⥤ 𝒯} (e : 𝒳 ≌ 𝒴) {G : 𝒳 ⥤ 𝒴} (h : e.functor = G)
    {R S : 𝒯} (u : R ⟶ S) (y : 𝒴) (hc : q.IsHomLift u (e.counit.app y)) :
    q.IsHomLift u ((e.changeFunctor (eqToIso h)).counit.app y) := by
  subst h
  simpa using hc

/-- Dual over a base equivalence for opfibrations (`p.op.IsFibered`, `q.op.IsFibered`): a
cocartesian-preserving functor `F` over `e₀` extends to a compatible equivalence iff every induced
fiber functor is an equivalence. -/
lemma exists_compatibleEquivalence_over_op_iff {F : 𝒳 ⥤ 𝒴} (w : F ⋙ q = p ⋙ e₀.functor)
    [p.op.IsFibered] [q.op.IsFibered]
    (hcocart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCocartesian u φ],
      q.IsCocartesian (e₀.functor.map u) (F.map φ)) :
    (∃ e : CompatibleEquivalence p q e₀, e.equiv.functor = F) ↔
      ∀ S : 𝒮, (Fiber.map w S).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩ S
    exact e.isEquivalence_fiberMap S
  · intro hfib
    have hcart : ∀ {R S : 𝒮ᵒᵖ} {a b : 𝒳ᵒᵖ} (u : R ⟶ S) (φ : a ⟶ b) [p.op.IsCartesian u φ],
        q.op.IsCartesian (e₀.op.functor.map u) (F.op.map φ) := by
      intro R S a b u φ hφ
      have : p.IsCocartesian u.unop φ.unop := IsCocartesian.unop_of_isCartesian u φ
      have : q.IsCocartesian (e₀.functor.map u.unop) (F.map φ.unop) := hcocart u.unop φ.unop
      exact IsCartesian.op_of_isCocartesian (e₀.functor.map u.unop) (F.map φ.unop)
    have wop : F.op ⋙ q.op = p.op ⋙ e₀.op.functor := congrArg Functor.op w
    have hfibop : ∀ S : 𝒮ᵒᵖ, (Fiber.map wop S).IsEquivalence :=
      fun S => (Fiber.isEquivalence_map_op_iff w S.unop wop).mpr (hfib S.unop)
    let eop := ofFiberMap (e₀ := e₀.op) wop hcart hfibop
    have hfun : eop.equiv.unop.functor = F := by
      rw [Equivalence.unop_functor, ofFiberMap_equiv_functor]
      exact Functor.ext (fun _ => rfl) (by intros; simp)
    let hcompat : CompatibleEquivalence p q e₀ :=
      { equiv := eop.equiv.unop.changeFunctor (eqToIso hfun)
        functor_comp := w
        inverse_comp := congrArg Functor.unop eop.inverse_comp
        unit_isHomLift := fun x => by
          have hu : p.op.IsHomLift (e₀.unit.app (p.obj x)).op (eop.equiv.unop.unit.app x).op :=
            eop.unitInv_isHomLift (Opposite.op x)
          have hu' : p.IsHomLift (e₀.unit.app (p.obj x)) (eop.equiv.unop.unit.app x) :=
            @IsHomLift.of_op _ _ _ _ p _ _ _ _ (e₀.unit.app (p.obj x))
              (eop.equiv.unop.unit.app x) hu
          exact isHomLift_changeFunctor_unit eop.equiv.unop hfun (e₀.unit.app (p.obj x)) x hu'
        counit_isHomLift := fun y => by
          have hc : q.op.IsHomLift (e₀.counit.app (q.obj y)).op (eop.equiv.unop.counit.app y).op :=
            eop.counitInv_isHomLift (Opposite.op y)
          have hc' : q.IsHomLift (e₀.counit.app (q.obj y)) (eop.equiv.unop.counit.app y) :=
            @IsHomLift.of_op _ _ _ _ q _ _ _ _ (e₀.counit.app (q.obj y))
              (eop.equiv.unop.counit.app y) hc
          exact isHomLift_changeFunctor_counit eop.equiv.unop hfun (e₀.counit.app (q.obj y)) y
            hc' }
    exact ⟨hcompat, rfl⟩

/-- Dual for opfibrations (`p.op.IsFibered`, `q.op.IsFibered`): a cocartesian-preserving functor
`F` over `f` extends to a compatible equivalence over some base equivalence extending `f` iff `f`
is an equivalence and every fiber functor is an equivalence. -/
lemma exists_compatibleEquivalence_op_iff {F : 𝒳 ⥤ 𝒴} {f : 𝒮 ⥤ 𝒯} (w : F ⋙ q = p ⋙ f)
    [p.op.IsFibered] [q.op.IsFibered]
    (hcocart : ∀ {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) (φ : a ⟶ b) [p.IsCocartesian u φ],
      q.IsCocartesian (f.map u) (F.map φ)) :
    (∃ (e₀ : 𝒮 ≌ 𝒯) (_ : e₀.functor = f) (e : CompatibleEquivalence p q e₀),
        e.equiv.functor = F) ↔
      f.IsEquivalence ∧ ∀ S : 𝒮, (Fiber.map w S).IsEquivalence := by
  constructor
  · rintro ⟨e₀, rfl, e, rfl⟩
    exact ⟨e₀.isEquivalence_functor, fun S => e.isEquivalence_fiberMap S⟩
  · rintro ⟨hf, hfib⟩
    refine ⟨f.asEquivalence, rfl, ?_⟩
    exact (exists_compatibleEquivalence_over_op_iff (e₀ := f.asEquivalence) w hcocart).mpr hfib

end CompatibleEquivalence

end CompatibleEquivalence

section SharpnessExamples

private def codiscBoolEquiv : Codiscrete Bool ≌ Codiscrete Unit where
  functor := Codiscrete.functor fun _ => ()
  inverse := Codiscrete.functor fun _ => false
  unitIso := Codiscrete.natIso
  counitIso := Codiscrete.natIso

/-- Sharpness of `isFibered_of_isIsofibration` and `isEquivalence_fiberMap`: the diagonal
`Codiscrete Bool ⥤ Codiscrete Bool × Codiscrete Bool` is compatibly equivalent to the diagonal on
`Codiscrete Unit`, which is fibered, yet the diagonal is neither an isofibration nor fibered,
and its fiber over `(⟨false⟩, ⟨true⟩)` is empty while the target fiber is nonempty. -/
example :
    let p : Codiscrete Bool ⥤ Codiscrete Bool × Codiscrete Bool := Functor.diag (Codiscrete Bool)
    let q : Codiscrete Unit ⥤ Codiscrete Unit × Codiscrete Unit :=
      Functor.diag (Codiscrete Unit)
    let e₀ := codiscBoolEquiv.prod codiscBoolEquiv
    ∃ (e : CompatibleEquivalence p q e₀),
      q.IsFibered ∧ ¬ p.IsIsofibration ∧ ¬ p.IsFibered ∧
        ¬ (Fiber.map e.functor_comp (Codiscrete.mk false, Codiscrete.mk true)).IsEquivalence := by
  let p : Codiscrete Bool ⥤ Codiscrete Bool × Codiscrete Bool := Functor.diag (Codiscrete Bool)
  let q : Codiscrete Unit ⥤ Codiscrete Unit × Codiscrete Unit :=
    Functor.diag (Codiscrete Unit)
  let e₀ := codiscBoolEquiv.prod codiscBoolEquiv
  let e : CompatibleEquivalence p q e₀ :=
    { equiv := codiscBoolEquiv
      functor_comp := rfl
      inverse_comp := rfl
      unit_isHomLift := fun x =>
        IsHomLift.of_fac p (e₀.unit.app (p.obj x)) (codiscBoolEquiv.unit.app x) rfl rfl rfl
      counit_isHomLift := fun y =>
        IsHomLift.of_fac q (e₀.counit.app (q.obj y)) (codiscBoolEquiv.counit.app y) rfl rfl rfl }
  have hnot : ¬ p.IsIsofibration := by
    intro hp
    let iso : (Codiscrete.mk false, Codiscrete.mk true) ≅ p.obj (Codiscrete.mk false) :=
      (Codiscrete.iso _ _).prod (Codiscrete.iso _ _)
    obtain ⟨b, φ, hφ⟩ := IsIsofibration.exists_iso_lift' (p := p) iso
    have hdom := IsHomLift.domain_eq p iso.hom φ.hom
    have h1 := congrArg (fun z : Codiscrete Bool × Codiscrete Bool => z.1.as) hdom
    have h2 := congrArg (fun z : Codiscrete Bool × Codiscrete Bool => z.2.as) hdom
    dsimp only [p] at h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)
  refine ⟨e, ?_, hnot, ?_, ?_⟩
  · refine IsFibered.of_exists_isStronglyCartesian fun a R f => ?_
    have hR : q.obj ⟨()⟩ = R := by rcases R with ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩⟩; rfl
    have hf : q.IsHomLift f (PUnit.unit : (⟨()⟩ : Codiscrete Unit) ⟶ a) :=
      IsHomLift.of_fac q f _ hR rfl rfl
    exact ⟨⟨()⟩, PUnit.unit, IsStronglyCartesian.of_iso q f (Codiscrete.iso ⟨()⟩ a)⟩
  · intro hp
    have : p.IsIsofibration := inferInstance
    exact hnot this
  · intro hfib
    let y : Fiber q (e₀.functor.obj (Codiscrete.mk false, Codiscrete.mk true)) := Fiber.mk rfl
    let x := (Fiber.map e.functor_comp (Codiscrete.mk false, Codiscrete.mk true)).objPreimage y
    have h1 := congrArg (fun z : Codiscrete Bool × Codiscrete Bool => z.1.as) x.property
    have h2 := congrArg (fun z : Codiscrete Bool × Codiscrete Bool => z.2.as) x.property
    dsimp only [p] at h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)

private lemma sharpExample_fiber_isEquivalence (S : Discrete Unit) :
    let p : Discrete Unit ⥤ Discrete Unit := 𝟭 (Discrete Unit)
    let q : Discrete Bool ⥤ Codiscrete Bool := { obj b := Codiscrete.mk b.as, map _ := ⟨⟩ }
    let f : Discrete Unit ⥤ Codiscrete Bool := Codiscrete.functor fun _ => false
    let F : Discrete Unit ⥤ Discrete Bool := { obj _ := ⟨false⟩, map _ := 𝟙 _ }
    (Fiber.map (p := p) (q := q) (F := F) (f := f) rfl S).IsEquivalence := by
  intro p q f F
  let invS : Fiber q (f.obj S) ⥤ Fiber p S :=
    { obj _ := Fiber.mk (p := p) (a := S) (Subsingleton.elim _ _), map _ := 𝟙 _ }
  let mapS := Fiber.map (p := p) (q := q) (F := F) (f := f) rfl S
  let unitH (x : Fiber p S) : (x ⟶ (mapS ⋙ invS).obj x) :=
    @Fiber.homOfLift _ _ _ _ p S _ _ (Discrete.eqToHom (Subsingleton.elim _ _))
      (IsHomLift.of_fac p _ _ (Subsingleton.elim _ _)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  let unitI (x : Fiber p S) : ((mapS ⋙ invS).obj x ⟶ x) :=
    @Fiber.homOfLift _ _ _ _ p S _ _ (Discrete.eqToHom (Subsingleton.elim _ _))
      (IsHomLift.of_fac p _ _ (Subsingleton.elim _ _)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  let counitH (y : Fiber q (f.obj S)) : (invS ⋙ mapS).obj y ⟶ y :=
    have hy0 : (invS ⋙ mapS).obj y = Fiber.mk (p := q) (a := (⟨false⟩ : Discrete Bool)) rfl :=
      Subtype.ext rfl
    have hy : ((invS ⋙ mapS).obj y).val.as = y.val.as :=
      (congrArg (fun z : q.Fiber (f.obj S) => z.val.as) hy0).trans
        (congrArg Codiscrete.as y.property).symm
    @Fiber.homOfLift _ _ _ _ q (f.obj S) _ _ (Discrete.eqToHom hy)
      (IsHomLift.of_fac q _ _ ((invS ⋙ mapS).obj y).property y.property (Subsingleton.elim _ _))
  let counitI (y : Fiber q (f.obj S)) : y ⟶ (invS ⋙ mapS).obj y :=
    have hy0 : (invS ⋙ mapS).obj y = Fiber.mk (p := q) (a := (⟨false⟩ : Discrete Bool)) rfl :=
      Subtype.ext rfl
    have hy : y.val.as = ((invS ⋙ mapS).obj y).val.as :=
      (congrArg Codiscrete.as y.property).trans
        (congrArg (fun z : q.Fiber (f.obj S) => z.val.as) hy0).symm
    @Fiber.homOfLift _ _ _ _ q (f.obj S) _ _ (Discrete.eqToHom hy)
      (IsHomLift.of_fac q _ _ y.property ((invS ⋙ mapS).obj y).property (Subsingleton.elim _ _))
  let eS : Fiber p S ≌ Fiber q (f.obj S) :=
    { functor := mapS, inverse := invS
      unitIso := NatIso.ofComponents
        (fun x => ⟨unitH x, unitI x, Fiber.hom_ext (Subsingleton.elim _ _),
          Fiber.hom_ext (Subsingleton.elim _ _)⟩)
        (fun _ => Fiber.hom_ext (Subsingleton.elim _ _))
      counitIso := NatIso.ofComponents
        (fun y => ⟨counitH y, counitI y, Fiber.hom_ext (Subsingleton.elim _ _),
          Fiber.hom_ext (Subsingleton.elim _ _)⟩)
        (fun _ => Fiber.hom_ext (Subsingleton.elim _ _)) }
  exact eS.isEquivalence_functor

/-- Sharpness of `essSurj_of_fiberMap`: `Discrete Bool ⥤ Codiscrete Bool` is not an isofibration,
and including `Discrete Unit` at `false` preserves cartesian morphisms and induces an equivalence
on every fiber over `Discrete Unit`, yet is not essentially surjective. -/
example :
    let p : Discrete Unit ⥤ Discrete Unit := 𝟭 (Discrete Unit)
    let q : Discrete Bool ⥤ Codiscrete Bool := { obj b := Codiscrete.mk b.as, map _ := ⟨⟩ }
    let f : Discrete Unit ⥤ Codiscrete Bool := Codiscrete.functor fun _ => false
    let F : Discrete Unit ⥤ Discrete Bool := { obj _ := ⟨false⟩, map _ := 𝟙 _ }
    ∃ (w : F ⋙ q = p ⋙ f),
      p.IsFibered ∧ f.IsEquivalence ∧
        (∀ {R S : Discrete Unit} {a b : Discrete Unit} (u : R ⟶ S) (φ : a ⟶ b)
          [p.IsCartesian u φ], q.IsCartesian (f.map u) (F.map φ)) ∧
        (∀ S : Discrete Unit, (Fiber.map w S).IsEquivalence) ∧
        ¬ q.IsIsofibration ∧ ¬ F.IsEquivalence := by
  let p : Discrete Unit ⥤ Discrete Unit := 𝟭 (Discrete Unit)
  let q : Discrete Bool ⥤ Codiscrete Bool := { obj b := Codiscrete.mk b.as, map _ := ⟨⟩ }
  let f : Discrete Unit ⥤ Codiscrete Bool := Codiscrete.functor fun _ => false
  let F : Discrete Unit ⥤ Discrete Bool := { obj _ := ⟨false⟩, map _ := 𝟙 _ }
  refine ⟨rfl, ?_, ?_, ?_, sharpExample_fiber_isEquivalence, ?_, ?_⟩
  · refine IsFibered.of_exists_isStronglyCartesian fun a R u => ?_
    have : p.IsHomLift u u := IsHomLift.map (p := p) u
    exact ⟨R, u, IsStronglyCartesian.of_isIso p u u⟩
  · exact
      ({ functor := f
         inverse := { obj _ := ⟨()⟩, map _ := 𝟙 _ }
         unitIso := NatIso.ofComponents fun _ => Discrete.eqToIso rfl
         counitIso := Codiscrete.natIso } : Discrete Unit ≌ Codiscrete Bool).isEquivalence_functor
  · intro R S a b u φ _
    have : q.IsHomLift (f.map u) (F.map φ) := IsHomLift.map_of_comp_eq (p := p) (q := q) rfl u φ
    have : q.IsStronglyCartesian (f.map u) (F.map φ) :=
      IsStronglyCartesian.of_isIso q (f.map u) (F.map φ)
    exact IsStronglyCartesian.isCartesian_of_isStronglyCartesian q (f.map u) (F.map φ)
  · intro hq
    let iso : Codiscrete.mk true ≅ q.obj ⟨false⟩ := Codiscrete.iso _ _
    obtain ⟨b, φ, hφ⟩ := IsIsofibration.exists_iso_lift' (p := q) iso
    have hdom : b.as = true := congrArg Codiscrete.as (IsHomLift.domain_eq q iso.hom φ.hom)
    have hdisc : b = ⟨false⟩ := Discrete.ext (Discrete.eq_of_hom φ.hom)
    subst hdisc
    dsimp only at hdom
    exact Bool.false_ne_true hdom
  · intro hF
    obtain ⟨x, ⟨hx⟩⟩ := Functor.EssSurj.mem_essImage (F := F) (⟨true⟩ : Discrete Bool)
    exact Bool.false_ne_true (Discrete.eq_of_hom hx.hom)

end SharpnessExamples

end Functor

end CategoryTheory
