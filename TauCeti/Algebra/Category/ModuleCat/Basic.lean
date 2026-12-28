/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Module morphisms as semimodule morphisms

The standard equivalence retains the underlying linear map in the forward direction. A natural
isomorphism of module-valued functors read in `SemimoduleCat K` lifts to `ModuleCat K` with the same
underlying linear maps (`CategoryTheory.Iso.preimageEquivalenceSemimoduleCat`).

Every module over the zero ring is a zero object (`ModuleCat.isZero_of_subsingleton_ring`), and a
submodule whose only element is zero is a zero object of `ModuleCat R`
(`ModuleCat.isZero_of_forall_mem_eq_zero`).

An endomorphism that an isomorphism intertwines with an endomorphism acting by a scalar acts by
the same scalar (`ModuleCat.apply_eq_smul_of_iso`). The sign `(-1) ^ n`, taken in the
units of `ℤ`, acts on morphisms as the scalar `(-1) ^ n` of the ring
(`ModuleCat.negOnePow_units_smul_hom_apply`).

A linear map `g`, read as a morphism `eqToHom h ≫ ofHom g ≫ eqToHom h'` between objects equal to
its source and target, is injective or surjective exactly when `g` is
(`ModuleCat.hom_eqToHom_comp_ofHom_comp_eqToHom_injective_iff`,
`ModuleCat.hom_eqToHom_comp_ofHom_comp_eqToHom_surjective_iff`).

Whiskering `ModuleCat.smulNatTrans S` with a functor `Φ : C ⥤ ModuleCat S` defines the natural
`S`-action `CategoryTheory.Functor.moduleScalarAction Φ` on the underlying abelian-group functor
`Φ ⋙ forget₂ (ModuleCat S) AddCommGrpCat`.

The underlying abelian-group functor of a module-valued coefficient functor `Φ` is
`CategoryTheory.Functor.moduleCoeff Φ`, and a map `β` of coefficient functors induces the
coefficient map `CategoryTheory.Functor.moduleCoeffMap β`, whose components are the underlying
additive maps of the components of `β` (`moduleCoeffMap_app`, `moduleCoeffMap_app_apply`) and
which commutes with the scalar actions (`whiskerLeft_moduleScalarAction_comp_moduleCoeffMap`).
Applying a functor of modules `Q` to `β` first gives the coefficient map
`CategoryTheory.Functor.whiskerModuleCoeff Q β`.
Conversely, an isomorphism of coefficient functors whose components commute with the scalar
actions lifts to an isomorphism of module-valued functors with the same underlying maps
(`CategoryTheory.Functor.isoOfModuleCoeffIso`). When `Φ` and `Φ'` are `S`-linear functors on an
`S`-linear category, every isomorphism of coefficient functors commutes with the scalar actions,
because on both sides `s` acts through the image of `s • 𝟙`
(`CategoryTheory.Functor.isoOfModuleCoeffIsoOfLinear`).
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u v

/-- The forward module-to-semimodule functor retains the underlying linear map. -/
@[simp]
theorem equivalenceSemimoduleCat_map_hom {R : Type u} [Ring R] {M N : ModuleCat.{v} R}
    (f : M ⟶ N) : (equivalenceSemimoduleCat.functor.map f).hom = f.hom := (rfl)

-- Not a `simp` lemma: `equivalenceSemimoduleCat_map_hom` already simplifies its left side.
/-- The forward module-to-semimodule functor keeps the value of a morphism at each element. -/
theorem equivalenceSemimoduleCat_map_apply {R : Type u} [Ring R] {M N : ModuleCat.{v} R}
    (f : M ⟶ N) (x : M) : equivalenceSemimoduleCat.functor.map f x = f x :=
  congr($(equivalenceSemimoduleCat_map_hom f) x)

/-- Every module over the zero ring is a zero object. -/
theorem isZero_of_subsingleton_ring {R : Type u} [Ring R] [Subsingleton R] (M : ModuleCat.{v} R) :
    IsZero M :=
  have := Module.subsingleton R M
  isZero_of_subsingleton M

/-- A submodule whose only element is zero is a zero object of `ModuleCat R`. -/
theorem isZero_of_forall_mem_eq_zero {R : Type u} [Ring R] {M : Type v} [AddCommGroup M]
    [Module R M] {p : Submodule R M} (h : ∀ x ∈ p, x = 0) : IsZero (ModuleCat.of R p) :=
  have : Subsingleton p := Submodule.subsingleton_iff_eq_bot.2 ((Submodule.eq_bot_iff p).2 h)
  isZero_of_subsingleton _

/-- If an isomorphism `e : M ≅ N` intertwines an endomorphism `f` of `M` with an endomorphism `g`
of `N` that acts as multiplication by `r`, then `f` also acts as multiplication by `r`. -/
theorem apply_eq_smul_of_iso {R : Type u} [Ring R] {M N : ModuleCat.{v} R} (e : M ≅ N)
    {f : M ⟶ M} {g : N ⟶ N} {r : R} (hnat : f ≫ e.hom = e.hom ≫ g)
    (hg : ∀ y : N, g y = r • y) (z : M) : f z = r • z :=
  calc
    f z = e.inv ((f ≫ e.hom) z) := (e.hom_inv_id_apply (f z)).symm
    _ = e.inv (g (e.hom z)) := by rw [hnat, comp_apply]
    _ = r • z := by rw [hg, map_smul, e.hom_inv_id_apply]

/-- The sign `(-1) ^ n`, taken in the units of `ℤ`, acts on a morphism of modules over `R` as the
scalar `(-1) ^ n` of `R` acts on its values. -/
theorem negOnePow_units_smul_hom_apply {R : Type u} [Ring R] {M N : ModuleCat.{v} R} (n : ℕ)
    (f : M ⟶ N) (x : M) : ((-1 : ℤˣ) ^ n • f) x = (-1 : R) ^ n • f x := by
  rcases n.even_or_odd with h | h <;> simp [h.neg_one_pow]

/-- A linear map, read as a morphism of `ModuleCat` between objects equal to its source and
target, is injective exactly when the linear map is injective. -/
theorem hom_eqToHom_comp_ofHom_comp_eqToHom_injective_iff {R : Type u} [Ring R]
    {A B : ModuleCat.{v} R} {V W : Type v} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (h : A = of R V) (h' : of R W = B) (g : V →ₗ[R] W) :
    Function.Injective (eqToHom h ≫ ofHom g ≫ eqToHom h').hom ↔ Function.Injective g := by
  subst h h'
  simp

/-- A linear map, read as a morphism of `ModuleCat` between objects equal to its source and
target, is surjective exactly when the linear map is surjective. -/
theorem hom_eqToHom_comp_ofHom_comp_eqToHom_surjective_iff {R : Type u} [Ring R]
    {A B : ModuleCat.{v} R} {V W : Type v} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (h : A = of R V) (h' : of R W = B) (g : V →ₗ[R] W) :
    Function.Surjective (eqToHom h ≫ ofHom g ≫ eqToHom h').hom ↔ Function.Surjective g := by
  subst h h'
  simp

/-- Transporting an element of a submodule along `eqToHom` between the module objects of two equal
submodules does not change the underlying element. -/
theorem coe_eqToHom_submodule {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    {P Q : Submodule R M} (h : P = Q) (x : P) :
    (eqToHom (congrArg (fun P : Submodule R M ↦ ModuleCat.of R P) h) x : M) = (x : M) := by
  subst Q
  rw [eqToHom_refl, ModuleCat.id_apply]

universe w in
/-- Lowering an element through `eqToHom` onto a universe-lifted module, lifting it back with
`ULift.up` and transporting it back along `eqToHom` recovers the element. -/
theorem eqToHom_symm_up_down_eqToHom {R : Type u} [Ring R] {N : Type v} [AddCommGroup N]
    [Module R N] {X : ModuleCat.{max v w} R} (e : X = ModuleCat.of R (ULift.{w} N)) (x : X) :
    eqToHom e.symm (ULift.up (eqToHom e x).down) = x := by
  simpa only [ULift.up_down, eqToIso.hom, eqToIso.inv] using ModuleCat.inv_hom_apply (eqToIso e) x

end ModuleCat

namespace CategoryTheory.Functor

universe w v u

/-- The natural `S`-action on the underlying abelian-group functor of `Φ : C ⥤ ModuleCat S`,
obtained by whiskering `ModuleCat.smulNatTrans S` with `Φ`. -/
def moduleScalarAction {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) :
    S →+* End (Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}) where
  toFun s := End.of (Φ.whiskerLeft (ModuleCat.smulNatTrans S s).asHom)
  map_one' := End.ext <| by simp
  map_mul' _ _ := End.ext <| by simp
  map_zero' := End.ext <| by ext c; simp
  map_add' _ _ := End.ext <| by ext c; simp

/-- Evaluation of `moduleScalarAction` on an object is `ModuleCat.smul`. -/
@[simp]
theorem moduleScalarAction_app {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) (s : S) (c : C) :
    (moduleScalarAction Φ s).asHom.app c = ((Φ.obj c).smul s).asHom := by rfl

/-- Evaluation of `moduleScalarAction` on an element is the scalar multiplication. -/
theorem moduleScalarAction_app_apply {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) (s : S) (c : C) (x : Φ.obj c) :
    ((moduleScalarAction Φ s).asHom.app c) x = s • x := by
  rw [moduleScalarAction_app]
  rfl

universe u' v'

/-- The functor of abelian groups underlying a functor `Φ : C ⥤ ModuleCat S` of module-valued
coefficients. -/
abbrev moduleCoeff {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) : C ⥤ AddCommGrpCat.{w} :=
  Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}

/-- The map of abelian-group-valued coefficient functors induced by a map `β : φ ⋙ Φ ⟶ Φ'`
of module-valued coefficient functors. -/
abbrev moduleCoeffMap {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') :
    φ ⋙ moduleCoeff Φ ⟶ moduleCoeff Φ' :=
  Functor.whiskerRight β (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w})

/-- The components of the coefficient map induced by `β` are the underlying additive maps
of the components of `β`. -/
@[simp]
lemma moduleCoeffMap_app {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') (A : C') :
    (moduleCoeffMap β).app A =
      (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}).map (β.app A) :=
  rfl

/-- The coefficient map induced by `β`, applied to an element, is the component of `β`
applied to that element. -/
@[simp]
lemma moduleCoeffMap_app_apply {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') (A : C') (x : (φ ⋙ moduleCoeff Φ).obj A) :
    (moduleCoeffMap β).app A x = (β.app A).hom x :=
  rfl

/-- The coefficient map obtained by applying a functor of modules `Q` to `β : φ ⋙ Φ ⟶ Φ'` and
then forgetting to abelian groups. -/
abbrev whiskerModuleCoeff {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {R S : Type*} [Ring R] [Ring S] {Φ : C ⥤ ModuleCat.{w} R} {Φ' : C' ⥤ ModuleCat.{w} R}
    {φ : C' ⥤ C} (Q : ModuleCat.{w} R ⥤ ModuleCat.{w} S) (β : φ ⋙ Φ ⟶ Φ') :
    φ ⋙ moduleCoeff (Φ ⋙ Q) ⟶ moduleCoeff (Φ' ⋙ Q) :=
  moduleCoeffMap ((Functor.associator φ Φ Q).inv ≫ Functor.whiskerRight β Q)

/-- The coefficient map induced by `β` commutes with the scalar endomorphisms: `β` is a map
of module-valued functors, so each of its components is `S`-linear. -/
lemma whiskerLeft_moduleScalarAction_comp_moduleCoeffMap {C : Type u} [Category.{v} C]
    {C' : Type u'}
    [Category.{v'} C'] {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S}
    {Φ' : C' ⥤ ModuleCat.{w} S} {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') {a : S} :
    φ.whiskerLeft (moduleScalarAction Φ a).asHom ≫ moduleCoeffMap β =
      moduleCoeffMap β ≫ (moduleScalarAction Φ' a).asHom := by
  exact CategoryTheory.NatTrans.ext
    (funext fun A => (ModuleCat.smul_naturality (β.app A) a).symm)

/-- A natural isomorphism of the underlying abelian-group functors of `Φ Φ' : C ⥤ ModuleCat S`
whose components commute with the scalar actions lifts to a natural isomorphism `Φ ≅ Φ'`, with
the same underlying maps (`isoOfModuleCoeffIso_hom_app_apply`). -/
def isoOfModuleCoeffIso {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    {Φ Φ' : C ⥤ ModuleCat.{w} S} (e : moduleCoeff Φ ≅ moduleCoeff Φ')
    (he : ∀ (X : C) (s : S) (x : Φ.obj X), e.hom.app X (s • x) =
      HSMul.hSMul (β := Φ'.obj X) s (e.hom.app X x)) :
    Φ ≅ Φ' :=
  NatIso.ofComponents
    (fun X ↦ ModuleCat.isoMk (e.app X) fun s ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (he X s x).symm)
    fun f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ConcreteCategory.congr_hom
      (e.hom.naturality f) x

/-- The lift `isoOfModuleCoeffIso e he` has the underlying maps of `e`. -/
@[simp]
lemma isoOfModuleCoeffIso_hom_app_apply {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    {Φ Φ' : C ⥤ ModuleCat.{w} S} (e : moduleCoeff Φ ≅ moduleCoeff Φ')
    (he : ∀ (X : C) (s : S) (x : Φ.obj X), e.hom.app X (s • x) =
      HSMul.hSMul (β := Φ'.obj X) s (e.hom.app X x)) (X : C)
    (x : Φ.obj X) : (isoOfModuleCoeffIso e he).hom.app X x = e.hom.app X x :=
  (rfl)

/-- The inverse of the lift `isoOfModuleCoeffIso e he` has the underlying maps of `e.inv`. -/
@[simp]
lemma isoOfModuleCoeffIso_inv_app_apply {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    {Φ Φ' : C ⥤ ModuleCat.{w} S} (e : moduleCoeff Φ ≅ moduleCoeff Φ')
    (he : ∀ (X : C) (s : S) (x : Φ.obj X), e.hom.app X (s • x) =
      HSMul.hSMul (β := Φ'.obj X) s (e.hom.app X x)) (X : C)
    (x : Φ'.obj X) : (isoOfModuleCoeffIso e he).inv.app X x = e.inv.app X x :=
  (rfl)

/-- For `S`-linear functors `Φ Φ' : C ⥤ ModuleCat S` on an `S`-linear category `C`, every natural
isomorphism of the underlying abelian-group functors commutes with the scalar actions, since on
both sides `s` acts on the value at `X` through the image of `s • 𝟙 X`. It therefore lifts to a
natural isomorphism `Φ ≅ Φ'` with the same underlying maps
(`isoOfModuleCoeffIsoOfLinear_hom_app_apply`). -/
def isoOfModuleCoeffIsoOfLinear {C : Type u} [Category.{v} C] [Preadditive C] {S : Type*}
    [CommRing S] [CategoryTheory.Linear S C] {Φ Φ' : C ⥤ ModuleCat.{w} S} [Φ.Additive] [Φ'.Additive]
    [Φ.Linear S] [Φ'.Linear S] (e : moduleCoeff Φ ≅ moduleCoeff Φ') : Φ ≅ Φ' :=
  isoOfModuleCoeffIso e fun X s x ↦ by
    have h (Ψ : C ⥤ ModuleCat.{w} S) [Ψ.Additive] [Ψ.Linear S] (y : Ψ.obj X) :
        Ψ.map (s • 𝟙 X) y = s • y := by
      simp only [Ψ.map_smul, Ψ.map_id, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq]
    rw [← h Φ x, ← h Φ']
    exact ConcreteCategory.congr_hom (e.hom.naturality (s • 𝟙 X)) x

/-- The lift `isoOfModuleCoeffIsoOfLinear e` has the underlying maps of `e`. -/
@[simp]
lemma isoOfModuleCoeffIsoOfLinear_hom_app_apply {C : Type u} [Category.{v} C] [Preadditive C]
    {S : Type*} [CommRing S] [CategoryTheory.Linear S C] {Φ Φ' : C ⥤ ModuleCat.{w} S}
    [Φ.Additive] [Φ'.Additive] [Φ.Linear S] [Φ'.Linear S] (e : moduleCoeff Φ ≅ moduleCoeff Φ')
    (X : C) (x : Φ.obj X) :
    (isoOfModuleCoeffIsoOfLinear e).hom.app X x = e.hom.app X x :=
  (rfl)

/-- The inverse of the lift `isoOfModuleCoeffIsoOfLinear e` has the underlying maps of `e.inv`. -/
@[simp]
lemma isoOfModuleCoeffIsoOfLinear_inv_app_apply {C : Type u} [Category.{v} C] [Preadditive C]
    {S : Type*} [CommRing S] [CategoryTheory.Linear S C] {Φ Φ' : C ⥤ ModuleCat.{w} S}
    [Φ.Additive] [Φ'.Additive] [Φ.Linear S] [Φ'.Linear S] (e : moduleCoeff Φ ≅ moduleCoeff Φ')
    (X : C) (x : Φ'.obj X) :
    (isoOfModuleCoeffIsoOfLinear e).inv.app X x = e.inv.app X x :=
  (rfl)

end CategoryTheory.Functor

namespace CategoryTheory.Iso

universe w v u t

variable {K : Type u} [Ring K] {C : Type v} [Category.{w} C]
  {F ω : C ⥤ ModuleCat.{t} K}
  (ι : F ⋙ ModuleCat.equivalenceSemimoduleCat.functor ≅
    ω ⋙ ModuleCat.equivalenceSemimoduleCat.functor)

/-- The comparison `ι` of module-valued functors read in `ModuleCat K`: the isomorphism whose
image under the equivalence `ModuleCat.equivalenceSemimoduleCat` is `ι`
(`isoWhiskerRight_preimageEquivalenceSemimoduleCat`). Its components are those of `ι` on
underlying linear maps. -/
noncomputable def preimageEquivalenceSemimoduleCat :
    F ≅ ω :=
  (ModuleCat.equivalenceSemimoduleCat.fullyFaithfulFunctor.whiskeringRight C).preimageIso ι

/-- Read in `SemimoduleCat K`, `preimageEquivalenceSemimoduleCat ι` is `ι`. -/
@[simp]
theorem isoWhiskerRight_preimageEquivalenceSemimoduleCat :
    Functor.isoWhiskerRight (preimageEquivalenceSemimoduleCat ι)
      ModuleCat.equivalenceSemimoduleCat.functor = ι :=
  Iso.ext <|
    (ModuleCat.equivalenceSemimoduleCat.fullyFaithfulFunctor.whiskeringRight C).map_preimage
      (X := F) (Y := ω) ι.hom

/-- `preimageEquivalenceSemimoduleCat` recovers an isomorphism of module-valued functors from its
image in `SemimoduleCat K`. -/
@[simp]
theorem preimageEquivalenceSemimoduleCat_isoWhiskerRight (β : F ≅ ω) :
    preimageEquivalenceSemimoduleCat
      (Functor.isoWhiskerRight β ModuleCat.equivalenceSemimoduleCat.functor) = β :=
  Iso.ext <|
    (ModuleCat.equivalenceSemimoduleCat.fullyFaithfulFunctor.whiskeringRight C).preimage_map
      (X := F) (Y := ω) β.hom

/-- The components of `preimageEquivalenceSemimoduleCat ι` are those of `ι` on underlying
linear maps. -/
@[simp]
theorem preimageEquivalenceSemimoduleCat_hom_app_hom (X : C) :
    ((preimageEquivalenceSemimoduleCat ι).hom.app X).hom = (ι.hom.app X).hom :=
  -- `ModuleCat.equivalenceSemimoduleCat.functor.map f` is `SemimoduleCat.ofHom f.hom` by
  -- definition, so whiskering keeps the linear maps of the components.
  congrArg (fun α ↦ (α.hom.app X).hom) (isoWhiskerRight_preimageEquivalenceSemimoduleCat ι)

/-- The components of the inverse of `preimageEquivalenceSemimoduleCat ι` are those of the
inverse of `ι` on underlying linear maps. -/
@[simp]
theorem preimageEquivalenceSemimoduleCat_inv_app_hom (X : C) :
    ((preimageEquivalenceSemimoduleCat ι).inv.app X).hom = (ι.inv.app X).hom :=
  -- As above, `ModuleCat.equivalenceSemimoduleCat.functor` keeps the underlying linear maps by
  -- definition.
  congrArg (fun α ↦ (α.inv.app X).hom) (isoWhiskerRight_preimageEquivalenceSemimoduleCat ι)

end CategoryTheory.Iso
