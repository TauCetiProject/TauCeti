/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.FiberedCategory.Cleavage
public import TauCeti.CategoryTheory.FiberedCategory.Opposite

/-!
# Cocleavages and pushforward functors between fibres

Let `p : 𝒳 ⥤ 𝒮` be a functor. A *cocleavage* of `p` is a choice, for every `f : R ⟶ S` in `𝒮`
and every object `a` of the fibre `Fiber p R`, of a cocartesian morphism over `f` with domain `a`.
By opposite duality, cocleavages of `p` correspond bijectively to cleavages of `p.op`. A cocleavage
induces pushforward functors `Fiber p R ⥤ Fiber p S`. When `p` is opfibred (`p.op.IsFibered`),
these come with identity and composition isomorphisms satisfying the unit and associativity laws of
a covariant pseudofunctor `LocallyDiscrete 𝒮 ⥤ᵖ Cat`, and different cocleavages yield equivalent
pseudofunctors.

## Main declarations

* `CategoryTheory.Functor.Cocleavage`: a choice of cocartesian lifts for `p`.
* `CategoryTheory.Functor.IsPreFibered.cocleavage`: the cocleavage given by choice when `p.op` is
  prefibred.
* `CategoryTheory.Functor.cocleavageEquivOpCleavage`: the equivalence between cocleavages of `p`
  and cleavages of `p.op`.
* `CategoryTheory.Functor.Cocleavage.homEquiv`: morphisms in the fibre over `S` out of the chosen
  pushforward along `f : R ⟶ S` correspond to morphisms lying over `f`.
* `CategoryTheory.Functor.Cocleavage.pushforward`: the pushforward functor `Fiber p R ⥤ Fiber p S`.
* `CategoryTheory.Functor.Cocleavage.pushforwardId`: pushforward along `𝟙 R` is isomorphic to the
  identity.
* `CategoryTheory.Functor.Cocleavage.pushforwardComp'`: pushforward along a composite is the
  composite of the pushforwards, when `p.op` is fibred.
* `CategoryTheory.Functor.Cocleavage.isEquivalence_pushforward`: pushforward along an isomorphism is
  an equivalence, when `p.op` is fibred.
* `CategoryTheory.Functor.Cocleavage.pushforwardIso`: the pushforward functors of two cocleavages
  are isomorphic, compatibly with the identity and composition isomorphisms.
* `CategoryTheory.Functor.Cocleavage.pseudofunctor`: the covariant pseudofunctor
  `LocallyDiscrete 𝒮 ⥤ᵖ Cat` of fibres and pushforward functors.
* `CategoryTheory.Functor.Cocleavage.pushforwardCommSqIso`: the comparison of composite
  pushforwards attached to a commutative square, obtained from the pseudofunctor.
* `CategoryTheory.Functor.Cocleavage.pseudofunctorEquivalence`: the equivalence between the
  pseudofunctors of two cocleavages.

## References

* [A. Grothendieck, M. Raynaud, *SGA 1*](https://arxiv.org/abs/math/0206203), Exposé VI
* [A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent
  theory*][vistoli2004], §3
* [Stacks Project, Tags 02XJ, 02XK](https://stacks.math.columbia.edu/tag/02XJ)
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Category Opposite Bicategory Fiber Pseudofunctor.StrongTrans

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}

variable (p) in
/-- A *cocleavage* of `p : 𝒳 ⥤ 𝒮`: for every `f : R ⟶ S` and every `a` in the fibre over `R`, a
chosen object of the fibre over `S` together with a cocartesian morphism over `f` from `a` to
it. -/
@[ext]
structure Cocleavage where
  /-- The codomain of the chosen cocartesian lift of `f` with domain `a`. -/
  obj {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R) : Fiber p S
  /-- The chosen cocartesian lift of `f` with domain `a`. -/
  hom {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R) : fiberInclusion.obj a ⟶ fiberInclusion.obj (obj f a)
  isCocartesian {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R) : IsCocartesian p f (hom f a)

variable (p) in
/-- The cocleavage of an op-prefibred functor given by `IsPreFibered.pushforwardObj` and
`IsPreFibered.pushforwardMap`. Its body is exposed so that `IsPreFibered.cocleavage_hom` can be
stated, mirroring `IsPreFibered.cleavage`. -/
@[expose]
noncomputable def IsPreFibered.cocleavage [p.op.IsPreFibered] : p.Cocleavage where
  obj f a := Fiber.mk (IsPreFibered.pushforwardObj_proj a.property f)
  hom f a := IsPreFibered.pushforwardMap a.property f
  isCocartesian f a :=
    inferInstanceAs (IsCocartesian p f (IsPreFibered.pushforwardMap a.property f))

@[simp]
lemma IsPreFibered.fiberInclusion_obj_cocleavage_obj [p.op.IsPreFibered] {R S : 𝒮} (f : R ⟶ S)
    (a : Fiber p R) :
    fiberInclusion.obj ((IsPreFibered.cocleavage p).obj f a) =
      IsPreFibered.pushforwardObj a.property f :=
  (rfl)

@[simp]
lemma IsPreFibered.cocleavage_hom [p.op.IsPreFibered] {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R) :
    (IsPreFibered.cocleavage p).hom f a = IsPreFibered.pushforwardMap a.property f :=
  (rfl)

section Opposite

/-- A cocleavage of `p` induces a cleavage of `p.op`. -/
-- Exposed so that `toOpCleavage_hom` can be stated directly.
@[expose]
def Cocleavage.toOpCleavage (K : p.Cocleavage) : p.op.Cleavage where
  obj f a := (opFunctor p _).obj (op (K.obj f.unop ((unopFunctor p _).obj a).unop))
  hom f a := (K.hom f.unop ((unopFunctor p _).obj a).unop).op
  isCartesian f a :=
    have := K.isCocartesian f.unop ((unopFunctor p _).obj a).unop
    IsCartesian.op_of_isCocartesian f.unop _

/-- A cleavage of `p.op` induces a cocleavage of `p`. -/
-- Exposed so that `toCocleavage_hom` can be stated directly.
@[expose]
def Cleavage.toCocleavage (L : p.op.Cleavage) : p.Cocleavage where
  obj f a := ((unopFunctor p _).obj (L.obj f.op ((opFunctor p _).obj (op a)))).unop
  hom f a := (L.hom f.op ((opFunctor p _).obj (op a))).unop
  isCocartesian f a :=
    have := L.isCartesian f.op ((opFunctor p _).obj (op a))
    IsCocartesian.unop_of_isCartesian f.op _

@[simp]
lemma Cocleavage.toOpCleavage_obj (K : p.Cocleavage) {R S : 𝒮ᵒᵖ} (f : R ⟶ S) (a : Fiber p.op S) :
    K.toOpCleavage.obj f a =
      (opFunctor p R.unop).obj (op (K.obj f.unop ((unopFunctor p S.unop).obj a).unop)) :=
  (rfl)

@[simp]
lemma Cocleavage.toOpCleavage_hom (K : p.Cocleavage) {R S : 𝒮ᵒᵖ} (f : R ⟶ S) (a : Fiber p.op S) :
    K.toOpCleavage.hom f a = (K.hom f.unop ((unopFunctor p S.unop).obj a).unop).op :=
  (rfl)

@[simp]
lemma Cleavage.toCocleavage_obj (L : p.op.Cleavage) {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R) :
    L.toCocleavage.obj f a =
      ((unopFunctor p S).obj (L.obj f.op ((opFunctor p R).obj (op a)))).unop :=
  (rfl)

@[simp]
lemma Cleavage.toCocleavage_hom (L : p.op.Cleavage) {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R) :
    L.toCocleavage.hom f a = (L.hom f.op ((opFunctor p R).obj (op a))).unop :=
  (rfl)

variable (p) in
/-- Cocleavages of `p` correspond bijectively to cleavages of `p.op`. -/
def cocleavageEquivOpCleavage : p.Cocleavage ≃ p.op.Cleavage where
  toFun := Cocleavage.toOpCleavage
  invFun := Cleavage.toCocleavage
  left_inv K := by cases K; rfl
  right_inv L := by cases L; rfl

@[simp]
lemma cocleavageEquivOpCleavage_apply (K : p.Cocleavage) :
    cocleavageEquivOpCleavage p K = K.toOpCleavage :=
  (rfl)

@[simp]
lemma cocleavageEquivOpCleavage_symm_apply (L : p.op.Cleavage) :
    (cocleavageEquivOpCleavage p).symm L = L.toCocleavage :=
  (rfl)

end Opposite

namespace Cocleavage

variable (K : p.Cocleavage)

instance {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R) : IsCocartesian p f (K.hom f a) :=
  K.isCocartesian f a

section desc

variable {R S : 𝒮} (f : R ⟶ S) {a : Fiber p R} {b : Fiber p S}

/-- The morphism in the fibre over `S` out of the chosen pushforward of `a` along `f` induced by
a morphism lying over `f`. -/
noncomputable def desc (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b) [IsHomLift p f φ] :
    K.obj f a ⟶ b :=
  homOfLift (IsCocartesian.map p f (K.hom f a) φ)

@[reassoc (attr := simp)]
lemma desc_fac (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b) [IsHomLift p f φ] :
    K.hom f a ≫ fiberInclusion.map (K.desc f φ) = φ := by
  rw [desc, fiberInclusion_map_homOfLift, IsCocartesian.fac]

variable {f} in
/-- Morphisms in the fibre out of the chosen pushforward are determined by their composites with
the chosen cocartesian morphism. -/
lemma hom_ext {ψ ψ' : K.obj f a ⟶ b}
    (h : K.hom f a ≫ fiberInclusion.map ψ = K.hom f a ≫ fiberInclusion.map ψ') : ψ = ψ' :=
  hom_ext_of_isCocartesian f (K.hom f a) h

lemma desc_uniq (φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b) [IsHomLift p f φ]
    (ψ : K.obj f a ⟶ b) (h : K.hom f a ≫ fiberInclusion.map ψ = φ) : ψ = K.desc f φ :=
  K.hom_ext (by rw [h, desc_fac])

/-- Morphisms in the fibre over `S` out of the chosen pushforward of `a` along `f` correspond to
morphisms lying over `f`. -/
noncomputable def homEquiv :
    (K.obj f a ⟶ b) ≃ { φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b // IsHomLift p f φ } where
  toFun ψ := ⟨K.hom f a ≫ fiberInclusion.map ψ, inferInstance⟩
  invFun φ := haveI := φ.property; K.desc f φ.val
  left_inv ψ := by
    have : IsHomLift p f (K.hom f a ≫ fiberInclusion.map ψ) := inferInstance
    exact (K.desc_uniq f _ ψ rfl).symm
  right_inv φ := by
    have := φ.property
    exact Subtype.ext (K.desc_fac f φ.val)

@[simp]
lemma homEquiv_apply_coe (ψ : K.obj f a ⟶ b) :
    (K.homEquiv f ψ).val = K.hom f a ≫ fiberInclusion.map ψ :=
  (rfl)

@[simp]
lemma homEquiv_symm_apply
    (φ : { φ : fiberInclusion.obj a ⟶ fiberInclusion.obj b // IsHomLift p f φ }) :
    (K.homEquiv f).symm φ = (haveI := φ.property; K.desc f φ.val) :=
  (rfl)

end desc

/-- The pushforward functor `Fiber p R ⥤ Fiber p S` along `f : R ⟶ S` determined by a
cocleavage. -/
@[expose, implicit_reducible]
noncomputable def pushforward {R S : 𝒮} (f : R ⟶ S) : Fiber p R ⥤ Fiber p S where
  obj := K.obj f
  map {a _} φ := K.desc f (fiberInclusion.map φ ≫ K.hom f _)
  map_id a := K.hom_ext (by simp)
  map_comp φ ψ := K.hom_ext (by simp)

@[simp]
lemma pushforward_obj {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R) : (K.pushforward f).obj a = K.obj f a :=
  (rfl)

@[reassoc (attr := simp)]
lemma pushforward_map_fac {R S : 𝒮} (f : R ⟶ S) {a b : Fiber p R} (φ : a ⟶ b) :
    K.hom f a ≫ fiberInclusion.map ((K.pushforward f).map φ) = fiberInclusion.map φ ≫ K.hom f b :=
  K.desc_fac f (fiberInclusion.map φ ≫ K.hom f b)

section pushforwardId

variable (R : 𝒮)

/-- Pushforward along the identity is isomorphic to the identity functor. -/
noncomputable def pushforwardId : K.pushforward (𝟙 R) ≅ 𝟭 (Fiber p R) :=
  NatIso.ofComponents
    (fun a ↦ isoOfIsCocartesian (𝟙 R) (K.hom (𝟙 R) a) (𝟙 _))
    (fun φ ↦ K.hom_ext (by simp))

@[reassoc (attr := simp)]
lemma pushforwardId_hom_app_fac (a : Fiber p R) :
    K.hom (𝟙 R) a ≫ fiberInclusion.map ((K.pushforwardId R).hom.app a) = 𝟙 _ :=
  isoOfIsCocartesian_hom_fac (𝟙 R) (K.hom (𝟙 R) a) (𝟙 _)

@[simp]
lemma fiberInclusion_map_pushforwardId_inv_app (a : Fiber p R) :
    fiberInclusion.map ((K.pushforwardId R).inv.app a) = K.hom (𝟙 R) a :=
  fiberInclusion_map_isoOfIsCocartesian_id_inv (𝟙 R) (K.hom (𝟙 R) a)

end pushforwardId

section pushforwardComp

variable [p.op.IsFibered] {R S T : 𝒮}

lemma isCocartesian_hom_comp_hom (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (a : Fiber p R) : IsCocartesian p fg (K.hom f a ≫ K.hom g (K.obj f a)) := by
  subst h
  infer_instance

/-- Pushforward along a composite `f ≫ g = fg` is isomorphic to pushforward along `f` followed by
pushforward along `g`. -/
noncomputable def pushforwardComp' (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg) :
    K.pushforward fg ≅ K.pushforward f ⋙ K.pushforward g :=
  NatIso.ofComponents
    (fun a ↦ have := K.isCocartesian_hom_comp_hom f g fg h a
      isoOfIsCocartesian fg (K.hom fg a) (K.hom f a ≫ K.hom g (K.obj f a)))
    (fun {a b} φ ↦ K.hom_ext (by
      dsimp only [Functor.comp_obj, pushforward]
      simp))

/-- Pushforward along `f ≫ g` is isomorphic to pushforward along `f` followed by pushforward
along `g`. -/
noncomputable abbrev pushforwardComp (f : R ⟶ S) (g : S ⟶ T) :
    K.pushforward (f ≫ g) ≅ K.pushforward f ⋙ K.pushforward g :=
  K.pushforwardComp' f g _ rfl

variable (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg) (a : Fiber p R)

@[reassoc (attr := simp)]
lemma pushforwardComp'_hom_app_fac :
    K.hom fg a ≫ fiberInclusion.map ((K.pushforwardComp' f g fg h).hom.app a) =
      K.hom f a ≫ K.hom g (K.obj f a) := by
  have := K.isCocartesian_hom_comp_hom f g fg h a
  exact isoOfIsCocartesian_hom_fac fg (K.hom fg a) (K.hom f a ≫ K.hom g (K.obj f a))

@[reassoc (attr := simp)]
lemma pushforwardComp'_inv_app_fac :
    K.hom f a ≫ K.hom g (K.obj f a) ≫ fiberInclusion.map ((K.pushforwardComp' f g fg h).inv.app a) =
      K.hom fg a := by
  have := K.isCocartesian_hom_comp_hom f g fg h a
  rw [← Category.assoc]
  exact isoOfIsCocartesian_inv_fac fg (K.hom fg a) (K.hom f a ≫ K.hom g (K.obj f a))

/-- For an opfibred functor, pushforward along an isomorphism of the base is an equivalence of
fibres. -/
instance isEquivalence_pushforward [IsIso f] : (K.pushforward f).IsEquivalence :=
  (Equivalence.mk (K.pushforward f) (K.pushforward (CategoryTheory.inv f))
    ((K.pushforwardId R).symm ≪≫ K.pushforwardComp' f (CategoryTheory.inv f) _ (IsIso.hom_inv_id f))
    ((K.pushforwardComp' (CategoryTheory.inv f) f _ (IsIso.inv_hom_id f)).symm ≪≫
      K.pushforwardId S)).isEquivalence_functor

end pushforwardComp

section coherence

variable [p.op.IsFibered] {R S T U : 𝒮}

/-- The left unit law: the composition isomorphism for `𝟙 R ≫ f = f` followed by the pushforward
along `f` of the identity isomorphism of `𝟙 R` is the identity. -/
@[reassoc (attr := simp)]
lemma pushforwardComp'_hom_app_map_pushforwardId_hom_app (f : R ⟶ S) (h : 𝟙 R ≫ f = f)
    (a : Fiber p R) :
    (K.pushforwardComp' (𝟙 R) f f h).hom.app a ≫
        (K.pushforward f).map ((K.pushforwardId R).hom.app a) =
      𝟙 _ := by
  dsimp only [Functor.comp_obj, pushforward]
  apply K.hom_ext
  simp

/-- The right unit law: the composition isomorphism for `f ≫ 𝟙 S = f` followed by the identity
isomorphism of `𝟙 S` is the identity. -/
@[reassoc (attr := simp)]
lemma pushforwardComp'_hom_app_pushforwardId_hom_app (f : R ⟶ S) (h : f ≫ 𝟙 S = f)
    (a : Fiber p R) :
    (K.pushforwardComp' f (𝟙 S) f h).hom.app a ≫ (K.pushforwardId S).hom.app (K.obj f a) =
      𝟙 _ := by
  dsimp only [Functor.comp_obj, pushforward]
  apply K.hom_ext
  simp

/-- The associativity law for the composition isomorphisms of a cocleavage. -/
@[reassoc]
lemma pushforwardComp'_hom_app_map_pushforwardComp'_hom_app (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U)
    (fg : R ⟶ T) (gh : S ⟶ U) (fgh : R ⟶ U) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh) (a : Fiber p R) :
    (K.pushforwardComp' fg h fgh hfgh).hom.app a ≫
        (K.pushforward h).map ((K.pushforwardComp' f g fg hfg).hom.app a) =
      (K.pushforwardComp' f gh fgh hfgh').hom.app a ≫
        (K.pushforwardComp' g h gh hgh).hom.app ((K.pushforward f).obj a) := by
  dsimp only [Functor.comp_obj, pushforward]
  apply K.hom_ext
  simp

end coherence

section pushforwardIso

variable (K' K'' : p.Cocleavage)

/-- The pushforward functors of two cocleavages are isomorphic. -/
noncomputable def pushforwardIso {R S : 𝒮} (f : R ⟶ S) : K.pushforward f ≅ K'.pushforward f :=
  NatIso.ofComponents (fun a ↦ isoOfIsCocartesian f (K.hom f a) (K'.hom f a))
    (fun _ ↦ K.hom_ext (by simp))

@[reassoc (attr := simp)]
lemma pushforwardIso_hom_app_fac {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R) :
    K.hom f a ≫ fiberInclusion.map ((K.pushforwardIso K' f).hom.app a) = K'.hom f a :=
  isoOfIsCocartesian_hom_fac f (K.hom f a) (K'.hom f a)

@[reassoc (attr := simp)]
lemma pushforwardIso_inv_app_fac {R S : 𝒮} (f : R ⟶ S) (a : Fiber p R) :
    K'.hom f a ≫ fiberInclusion.map ((K.pushforwardIso K' f).inv.app a) = K.hom f a :=
  isoOfIsCocartesian_inv_fac f (K.hom f a) (K'.hom f a)

@[simp]
lemma pushforwardIso_self {R S : 𝒮} (f : R ⟶ S) : K.pushforwardIso K f = Iso.refl _ :=
  Iso.ext <| NatTrans.ext <| funext fun _ ↦ by
    dsimp only [pushforward]
    exact K.hom_ext (by simp)

@[simp]
lemma pushforwardIso_trans {R S : 𝒮} (f : R ⟶ S) :
    K.pushforwardIso K' f ≪≫ K'.pushforwardIso K'' f = K.pushforwardIso K'' f :=
  Iso.ext <| NatTrans.ext <| funext fun _ ↦ K.hom_ext (by simp)

@[simp]
lemma pushforwardIso_symm {R S : 𝒮} (f : R ⟶ S) :
    (K.pushforwardIso K' f).symm = K'.pushforwardIso K f :=
  Iso.ext <| NatTrans.ext <| funext fun _ ↦ K'.hom_ext (by simp)

/-- The comparison isomorphisms between cocleavages are compatible with the identity
isomorphisms. -/
@[reassoc (attr := simp)]
lemma pushforwardIso_hom_app_pushforwardId_hom_app (R : 𝒮) (a : Fiber p R) :
    (K.pushforwardIso K' (𝟙 R)).hom.app a ≫ (K'.pushforwardId R).hom.app a =
      (K.pushforwardId R).hom.app a :=
  K.hom_ext (by simp)

/-- The comparison isomorphisms between cocleavages are compatible with the composition
isomorphisms. -/
@[reassoc]
lemma pushforwardIso_hom_app_pushforwardComp'_hom_app [p.op.IsFibered] {R S T : 𝒮} (f : R ⟶ S)
    (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg) (a : Fiber p R) :
    (K.pushforwardIso K' fg).hom.app a ≫ (K'.pushforwardComp' f g fg h).hom.app a =
      (K.pushforwardComp' f g fg h).hom.app a ≫
        (K.pushforwardIso K' g).hom.app ((K.pushforward f).obj a) ≫
        (K'.pushforward g).map ((K.pushforwardIso K' f).hom.app a) := by
  dsimp only [Functor.comp_obj, pushforward]
  apply K.hom_ext
  simp

end pushforwardIso

section pseudofunctor

variable [p.op.IsFibered]

/-- The covariant pseudofunctor `LocallyDiscrete 𝒮 ⥤ᵖ Cat` determined by a cocleavage of an
opfibred functor `p`: it sends `S` to the fibre `Fiber p S`, a morphism `f` to the pushforward
functor `K.pushforward f`, and its identity and composition isomorphisms are `K.pushforwardId`
and `K.pushforwardComp'`. -/
-- Exposed so that the fibres and pushforward functors are definitionally `Fiber p S` and
-- `K.pushforward f`, mirroring `Cleavage.pseudofunctor`.
@[expose, simps! obj map mapId mapComp]
noncomputable def pseudofunctor : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{v₂, u₂} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun S ↦ Cat.of (Fiber p S))
    (fun f ↦ K.pushforward f) (fun S ↦ K.pushforwardId S)
    (fun f g fg h ↦ K.pushforwardComp' f g fg h)
    (fun _ _ _ _ _ _ _ _ _ a ↦ K.pushforwardComp'_hom_app_map_pushforwardComp'_hom_app _ _ _ _ _
      _ _ _ _ _ a)
    (fun _ a ↦ K.pushforwardComp'_hom_app_map_pushforwardId_hom_app _ _ a)
    (fun _ a ↦ K.pushforwardComp'_hom_app_pushforwardId_hom_app _ _ a)

/-- The flexible composition comparison of the pseudofunctor is the chosen pushforward
composition isomorphism, on components. -/
@[simp]
lemma pseudofunctor_mapComp'_hom_toNatTrans_app {R S T : LocallyDiscrete 𝒮}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (a : Fiber p R.as) :
    (K.pseudofunctor.mapComp' f g fg h).hom.toNatTrans.app a =
      (K.pushforwardComp' f.as g.as fg.as (by cases h; rfl)).hom.app a := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- The constructor stores this component; the Cat wrappers and LocallyDiscrete.as reduce.
  rfl

/-- The inverse flexible composition comparison of the pseudofunctor, on components. -/
@[simp]
lemma pseudofunctor_mapComp'_inv_toNatTrans_app {R S T : LocallyDiscrete 𝒮}
    (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg)
    (a : Fiber p R.as) :
    (K.pseudofunctor.mapComp' f g fg h).inv.toNatTrans.app a =
      (K.pushforwardComp' f.as g.as fg.as (by cases h; rfl)).inv.app a := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  -- The constructor stores this component; the Cat wrappers and LocallyDiscrete.as reduce.
  rfl

section CommSqIso

variable {R' R S' S : 𝒮} {h : R' ⟶ R} {f : R' ⟶ S'} {q : R ⟶ S} {u : S' ⟶ S}
  (sq : CommSq h f q u)

/-- For a commutative square `h ≫ q = f ≫ u`, the canonical isomorphism
`K.pushforward f ⋙ K.pushforward u ≅ K.pushforward h ⋙ K.pushforward q`. -/
noncomputable def pushforwardCommSqIso :
    K.pushforward f ⋙ K.pushforward u ≅ K.pushforward h ⋙ K.pushforward q :=
  Cat.Hom.toNatIso (K.pseudofunctor.isoMapOfCommSq sq.flip.toLoc)

/-- The square comparison component factors through the chosen comparison for the common
composite `f ≫ u`. -/
lemma pushforwardCommSqIso_hom_app (a : Fiber p R') :
    (K.pushforwardCommSqIso sq).hom.app a =
      (K.pushforwardComp' f u (f ≫ u) rfl).inv.app a ≫
        (K.pushforwardComp' h q (f ≫ u) sq.w).hom.app a := by
  -- Reduce the Cat endpoints once, to express the component in the chosen fibre functors.
  dsimp only [pushforwardCommSqIso, Cat.Hom.toNatIso]
  erw [Pseudofunctor.isoMapOfCommSq_eq _ _ (f ≫ u).toLoc rfl]
  dsimp only [Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatTrans_comp]
  erw [NatTrans.comp_app, pseudofunctor_mapComp'_inv_toNatTrans_app,
    pseudofunctor_mapComp'_hom_toNatTrans_app]
  simp only [Quiver.Hom.toLoc]
  rfl

@[reassoc (attr := simp)]
lemma pushforwardCommSqIso_hom_app_fac
    (a : Fiber p R') :
    K.hom f a ≫ K.hom u (K.obj f a) ≫
        fiberInclusion.map ((K.pushforwardCommSqIso sq).hom.app a) =
      K.hom h a ≫ K.hom q (K.obj h a) := by
  simp [pushforwardCommSqIso_hom_app]

@[reassoc (attr := simp)]
lemma pushforwardCommSqIso_inv_app_fac
    (a : Fiber p R') :
    K.hom h a ≫ K.hom q (K.obj h a) ≫
        fiberInclusion.map ((K.pushforwardCommSqIso sq).inv.app a) =
      K.hom f a ≫ K.hom u (K.obj f a) := by
  rw [← Category.assoc]
  exact (Iso.comp_inv_eq (fiberInclusion.mapIso ((K.pushforwardCommSqIso sq).app a))).2
    (by simpa only [Functor.mapIso_hom, Iso.app_hom, Category.assoc] using
      (K.pushforwardCommSqIso_hom_app_fac sq a).symm)

end CommSqIso

variable (K' : p.Cocleavage)

/-- The strong transformation between the pseudofunctors of two cocleavages `K` and `K'`. Its
components are identity functors and its naturality isomorphisms are given by
`K.pushforwardIso K'`. -/
-- Exposed so that the naturality isomorphisms can be stated with the identity components as
-- endpoints, mirroring `Cleavage.pseudofunctorStrongTrans`.
@[expose, simps app naturality]
noncomputable def pseudofunctorStrongTrans : K.pseudofunctor ⟶ K'.pseudofunctor where
  app _ := 𝟙 _
  naturality f := ρ_ _ ≪≫ Cat.Hom.isoMk (K.pushforwardIso K' f.as) ≪≫ (λ_ _).symm
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete K.pseudofunctor K'.pseudofunctor
      (fun _ ↦ 𝟙 _) (fun f ↦ ρ_ _ ≪≫ Cat.Hom.isoMk (K.pushforwardIso K' f.as) ≪≫ (λ_ _).symm) η
  naturality_id S :=
    Cat.rightUnitor_trans_leftUnitor_symm_naturality_id _ _ _
      (K.pushforwardIso_hom_app_pushforwardId_hom_app K' S.as)
  naturality_comp f g :=
    Cat.rightUnitor_trans_leftUnitor_symm_naturality_comp _ _ _ _ _
      (K.pushforwardIso_hom_app_pushforwardComp'_hom_app K' f.as g.as _ _)

/-- The components of the comparison strong transformation between the pseudofunctors of two
cocleavages are equivalences, indeed identities. -/
instance isEquivalence_pseudofunctorStrongTrans_app (S : LocallyDiscrete 𝒮) :
    ((K.pseudofunctorStrongTrans K').app S).toFunctor.IsEquivalence := by
  rw [pseudofunctorStrongTrans_app, Cat.Hom.id_toFunctor]
  exact Equivalence.refl.isEquivalence_functor

section equivalence

variable (K'' : p.Cocleavage)

/-- The strong transformation from the pseudofunctor of a cocleavage to itself is isomorphic to
the identity. -/
noncomputable def pseudofunctorStrongTransSelfIso :
    K.pseudofunctorStrongTrans K ≅ 𝟙 K.pseudofunctor :=
  isoMk (fun _ ↦ Iso.refl _) fun f ↦ by
    simp only [categoryStruct_id_naturality_hom]
    exact Cat.rightUnitor_trans_leftUnitor_symm_id_modification
      (Cat.Hom.isoMk (K.pushforwardIso K f.as)) fun a ↦ by simp

/-- The strong transformations between the pseudofunctors of cocleavages compose: the
transformation from `K` to `K''` is isomorphic to the composite of the transformations from `K`
to `K'` and from `K'` to `K''`. -/
noncomputable def pseudofunctorStrongTransCompIso :
    K.pseudofunctorStrongTrans K'' ≅
      K.pseudofunctorStrongTrans K' ≫ K'.pseudofunctorStrongTrans K'' :=
  isoMk (fun _ ↦ (λ_ _).symm) fun f ↦ by
    simp only [categoryStruct_comp_naturality_hom]
    exact Cat.rightUnitor_trans_leftUnitor_symm_trans_modification
      (Cat.Hom.isoMk (K.pushforwardIso K' f.as)) (Cat.Hom.isoMk (K'.pushforwardIso K'' f.as))
      (Cat.Hom.isoMk (K.pushforwardIso K'' f.as)) fun a ↦ by
        simpa only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, Iso.trans_hom,
          NatTrans.comp_app] using congr($(K.pushforwardIso_trans K' K'' f.as).hom.app a)

@[simp]
lemma pseudofunctorStrongTransSelfIso_hom_as_app (S : LocallyDiscrete 𝒮) :
    K.pseudofunctorStrongTransSelfIso.hom.as.app S = 𝟙 (𝟙 (K.pseudofunctor.obj S)) :=
  (rfl)

@[simp]
lemma pseudofunctorStrongTransSelfIso_inv_as_app (S : LocallyDiscrete 𝒮) :
    K.pseudofunctorStrongTransSelfIso.inv.as.app S = 𝟙 (𝟙 (K.pseudofunctor.obj S)) :=
  (rfl)

@[simp]
lemma pseudofunctorStrongTransCompIso_hom_as_app (S : LocallyDiscrete 𝒮) :
    (K.pseudofunctorStrongTransCompIso K' K'').hom.as.app S =
      (λ_ (𝟙 (K.pseudofunctor.obj S))).inv :=
  (rfl)

@[simp]
lemma pseudofunctorStrongTransCompIso_inv_as_app (S : LocallyDiscrete 𝒮) :
    (K.pseudofunctorStrongTransCompIso K' K'').inv.as.app S =
      (λ_ (𝟙 (K.pseudofunctor.obj S))).hom :=
  (rfl)

/-- The pseudofunctors of two cocleavages of an opfibred functor are equivalent. -/
-- Exposed so that its unit and counit can be stated with the forward and inverse transformations,
-- mirroring `Cleavage.pseudofunctorEquivalence`.
@[expose]
noncomputable def pseudofunctorEquivalence :
    Bicategory.Equivalence K.pseudofunctor K'.pseudofunctor :=
  .mkOfAdjointifyCounit
    (K.pseudofunctorStrongTransSelfIso.symm ≪≫ K.pseudofunctorStrongTransCompIso K' K)
    ((K'.pseudofunctorStrongTransCompIso K K').symm ≪≫ K'.pseudofunctorStrongTransSelfIso)

@[simp]
lemma pseudofunctorEquivalence_hom :
    (K.pseudofunctorEquivalence K').hom = K.pseudofunctorStrongTrans K' :=
  (rfl)

@[simp]
lemma pseudofunctorEquivalence_inv :
    (K.pseudofunctorEquivalence K').inv = K'.pseudofunctorStrongTrans K :=
  (rfl)

@[simp]
lemma pseudofunctorEquivalence_unit :
    (K.pseudofunctorEquivalence K').unit =
      K.pseudofunctorStrongTransSelfIso.symm ≪≫ K.pseudofunctorStrongTransCompIso K' K :=
  (rfl)

lemma pseudofunctorEquivalence_counit :
    (K.pseudofunctorEquivalence K').counit =
      Bicategory.adjointifyCounit
        (K.pseudofunctorStrongTransSelfIso.symm ≪≫ K.pseudofunctorStrongTransCompIso K' K)
        ((K'.pseudofunctorStrongTransCompIso K K').symm ≪≫ K'.pseudofunctorStrongTransSelfIso) :=
  (rfl)

end equivalence

end pseudofunctor

end Cocleavage

end CategoryTheory.Functor
