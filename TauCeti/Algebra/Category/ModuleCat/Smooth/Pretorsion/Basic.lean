/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Smooth.Coinduction

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Category.ModuleCat.Quotient

/-!
# Hereditary pretorsion classes of modules

Let `A` be a ring. A class `P` of `A`-modules that is closed under submodules, quotients and direct
sums is a *hereditary pretorsion class* (`ObjectProperty.IsHereditaryPretorsionClass`). This file
proves that such a class is the class of smooth modules (`TauCeti.smoothModules`) for the left
ideals `I` of `A` with `A ⧸ I` in `P`, and that these left ideals are directed downwards, because
`A ⧸ (I ⊓ K)` embeds in `A ⧸ I × A ⧸ K`. Conversely the smooth modules for a nonempty directed
family form a hereditary pretorsion class.

So the constructions for smooth modules apply to every hereditary pretorsion class `P`. In
particular every `A`-module `M` has a largest submodule in `P`, namely `P.pretorsionPart M`.
Moreover `P` is an abelian category, with enough injectives if the category of all `A`-modules has
them.

The left ideals and the submodule `P.pretorsionPart M` are defined for every class `P`; for a
hereditary pretorsion class it is the largest submodule in `P`. That the left ideals are directed,
and the description of the vectors in `P.pretorsionPart M`, need only closure under submodules and
finite direct sums, so they hold for instance for the modules of finite length. Such a class is also
closed under finite limits, so it is an abelian category if it is closed under quotients too.

## Main definitions

The definitions are in the namespace `CategoryTheory.ObjectProperty`.

* `IsHereditaryPretorsionClass`: closure under submodules, quotients and direct sums.
* `idealFilter`: the left ideals `I` of `A` with `A ⧸ I` in `P`.
* `pretorsionPart`: for a hereditary pretorsion class `P`, the largest submodule of `M` in `P`.

## Main results

The results other than `TauCeti.isHereditaryPretorsionClass_smoothModules` are in the namespace
`CategoryTheory.ObjectProperty`.

* `smoothModules_idealFilter`: a hereditary pretorsion class `P` is the class of smooth modules for
  `P.idealFilter`.
* `TauCeti.isHereditaryPretorsionClass_smoothModules`: the converse.
* `isClosedUnderFiniteLimits_of_isClosedUnderSubobjects`: a class closed under submodules and finite
  direct sums is closed under finite limits, so instance search finds that a hereditary pretorsion
  class is an abelian category.
* `le_pretorsionPart_iff`: a submodule lies in `P.pretorsionPart M` exactly when it is in `P`.
* `mem_pretorsionPart_iff`: a vector lies in `P.pretorsionPart M` exactly when it is killed by a
  left ideal `I` with `A ⧸ I` in `P`.
* `IsHereditaryPretorsionClass.enoughInjectives`: a hereditary pretorsion class has enough
  injectives if the category of all `A`-modules has, for instance if `A` is small in the universe of
  the modules.

## References

* B. Stenström, *Rings of Quotients*, Springer, 1975, Chapter VI.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits TauCeti

universe v w u

variable {A : Type u} [Ring A]

/-- A class of `A`-modules is a *hereditary pretorsion class* if it is closed under submodules,
quotients and direct sums. -/
class IsHereditaryPretorsionClass (P : ObjectProperty (ModuleCat.{v} A)) : Prop extends
    P.IsClosedUnderSubobjects, P.IsClosedUnderQuotients where
  isClosedUnderCoproducts (P) (κ : Type v) : P.IsClosedUnderColimitsOfShape (Discrete κ)

attribute [instance] IsHereditaryPretorsionClass.isClosedUnderCoproducts

/-- A module spanned by the images of linear maps out of modules in a hereditary pretorsion class
lies in the class. -/
theorem IsHereditaryPretorsionClass.prop_of_iSup_range_eq_top {P : ObjectProperty (ModuleCat.{v} A)}
    [IsHereditaryPretorsionClass P] {κ : Type v} {M : κ → ModuleCat.{v} A} {N : ModuleCat.{v} A}
    (f : ∀ i, M i ⟶ N) (hf : ⨆ i, LinearMap.range (f i).hom = ⊤) (hM : ∀ i, P (M i)) : P N := by
  have : Epi (Sigma.desc f) := by
    rw [ModuleCat.epi_iff_range_eq_top, ← top_le_iff, ← hf]
    refine iSup_le fun i => ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨Sigma.ι M i m, by rw [← ModuleCat.comp_apply, Sigma.ι_comp_desc]⟩
  exact P.prop_of_epi (Sigma.desc f) (P.prop_colimit _ fun i => hM i.as)

instance (P : ObjectProperty (ModuleCat.{v} A)) [IsHereditaryPretorsionClass P] :
    P.IsClosedUnderFiniteCoproducts :=
  .of_isClosedUnderColimitsOfShape fun _ _ => inferInstance

/-- A hereditary pretorsion class contains the zero module, the empty direct sum. -/
instance (P : ObjectProperty (ModuleCat.{v} A)) [IsHereditaryPretorsionClass P] :
    P.ContainsZero where
  exists_zero := ⟨ModuleCat.of A PUnit, ModuleCat.isZero_of_subsingleton _,
    P.prop_of_isInitial _ (ModuleCat.isZero_of_subsingleton (ModuleCat.of A PUnit)).isInitial⟩

/-- A class of modules closed under finite direct sums is closed under finite products, which are
finite direct sums. -/
instance isClosedUnderFiniteProducts_of_isClosedUnderFiniteCoproducts
    (P : ObjectProperty (ModuleCat.{v} A)) [P.IsClosedUnderFiniteCoproducts] :
    P.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape κ _ := ⟨by
    rintro N ⟨p⟩
    let e : p.diag ≅ Discrete.functor fun j => p.diag.obj ⟨j⟩ := Discrete.natIsoFunctor
    have := Fintype.ofFinite κ
    exact P.prop_of_isColimit_cofan (biconeIsBilimitOfLimitConeOfIsLimit
      ((IsLimit.postcomposeHomEquiv e _).symm p.isLimit)).isColimit fun j => p.prop_diag_obj ⟨j⟩⟩

/-- A class of modules closed under submodules and finite direct sums is closed under finite limits,
because a limit is a submodule of a product. So the full subcategory of a hereditary pretorsion
class is abelian. -/
instance isClosedUnderFiniteLimits_of_isClosedUnderSubobjects
    (P : ObjectProperty (ModuleCat.{v} A)) [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderFiniteCoproducts] : P.IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape K _ _ := ⟨by
    rintro N ⟨p⟩
    have : Mono (Pi.lift p.π.app) := ⟨fun g h hgh => p.isLimit.hom_ext fun k => by
      simpa using congrArg (· ≫ Pi.π p.diag.obj k) hgh⟩
    exact P.prop_of_mono (Pi.lift p.π.app) (P.prop_product p.prop_diag_obj)⟩

/-- The modules in a hereditary pretorsion class have enough injectives if all modules have. This
applies if `A` is small in the universe of the modules. A module in `P` embeds in an injective
module `E`, hence in the sum of the submodules of `E` that are in `P`, and that sum is injective in
`P`. -/
instance IsHereditaryPretorsionClass.enoughInjectives (P : ObjectProperty (ModuleCat.{v} A))
    [IsHereditaryPretorsionClass P] [EnoughInjectives (ModuleCat.{v} A)] :
    EnoughInjectives P.FullSubcategory where
  presentation M := by
    let E : ModuleCat.{v} A := Injective.under M.obj
    let T : Submodule A E := ⨆ p : {p : Submodule A E // P (ModuleCat.of A p)}, p.val
    have hT : P (ModuleCat.of A T) := by
      refine prop_of_iSup_range_eq_top
        (M := fun p : {p : Submodule A E // P (ModuleCat.of A p)} => ModuleCat.of A p.val)
        (fun p => ModuleCat.ofHom (Submodule.inclusion (le_iSup Subtype.val p))) ?_
        fun p => p.property
      apply Submodule.map_injective_of_injective T.injective_subtype
      simp_rw [Submodule.map_iSup, ModuleCat.hom_ofHom, ← LinearMap.range_comp,
        Submodule.subtype_comp_inclusion, Submodule.range_subtype, Submodule.map_top,
        Submodule.range_subtype]
      rfl
    -- The image of a module in `P` is a quotient of it, so it lies in `T`.
    have hle {N : ModuleCat.{v} A} (hN : P N) (f : N ⟶ E) (n : N) : f.hom n ∈ T := by
      have : Epi (ModuleCat.ofHom f.hom.rangeRestrict) :=
        (ModuleCat.epi_iff_surjective _).2 f.hom.surjective_rangeRestrict
      exact le_iSup (Subtype.val : {p : Submodule A E // P (ModuleCat.of A p)} → _)
        ⟨_, P.prop_of_epi (ModuleCat.ofHom f.hom.rangeRestrict) hN⟩ (LinearMap.mem_range_self _ n)
    let i : ModuleCat.of A T ⟶ E := ModuleCat.ofHom T.subtype
    let lift {N : ModuleCat.{v} A} (hN : P N) (f : N ⟶ E) : N ⟶ ModuleCat.of A T :=
      ModuleCat.ofHom (f.hom.codRestrict T (hle hN f))
    have lift_i {N : ModuleCat.{v} A} (hN : P N) (f : N ⟶ E) : lift hN f ≫ i = f := rfl
    have : Mono i := (ModuleCat.mono_iff_injective _).2 T.injective_subtype
    have hinj : Injective (⟨ModuleCat.of A T, hT⟩ : P.FullSubcategory) := by
      refine ⟨fun {X Y} g f hf => ?_⟩
      have : Mono f.hom := inferInstanceAs (Mono (P.ι.map f))
      refine ⟨P.homMk (lift Y.property (Injective.factorThru (g.hom ≫ i) f.hom)), ?_⟩
      ext1
      rw [← cancel_mono i]
      exact Injective.comp_factorThru (g.hom ≫ i) f.hom
    have hmono : Mono (lift M.property (Injective.ι M.obj)) :=
      mono_of_mono_fac (lift_i M.property (Injective.ι M.obj))
    have : Mono (P.homMk (Y := ⟨ModuleCat.of A T, hT⟩) (lift M.property (Injective.ι M.obj))) :=
      P.ι.mono_of_mono_map hmono
    exact ⟨⟨_, hinj, P.homMk (lift M.property (Injective.ι M.obj)), this⟩⟩

/-- The smooth modules for a nonempty family of left ideals that is directed downwards form a
hereditary pretorsion class. -/
theorem _root_.TauCeti.isHereditaryPretorsionClass_smoothModules {ι : Type*} [Nonempty ι]
    {J : ι → Submodule A A} (hJ : Directed (· ≥ ·) J) :
    IsHereditaryPretorsionClass (smoothModules.{v} J) where
  isClosedUnderCoproducts _ := isClosedUnderColimitsOfShape_smoothModules hJ _

/-! ### The left ideals of a hereditary pretorsion class -/

/-- The left ideals `I` of `A` whose quotient `A ⧸ I` lies in the class `P` of `A`-modules. For a
hereditary pretorsion class this is the filter of left ideals attached to `P`, called a left linear
filter by Stenström. -/
def idealFilter (P : ObjectProperty (ModuleCat.{max u w} A)) : Set (Submodule A A) :=
  {I | P (ModuleCat.of A (ULift.{w} (A ⧸ I)))}

variable {P : ObjectProperty (ModuleCat.{max u w} A)}

@[simp]
theorem mem_idealFilter {I : Submodule A A} :
    I ∈ idealFilter.{w} P ↔ P (ModuleCat.of A (ULift.{w} (A ⧸ I))) :=
  Iff.rfl

/-- If `P` is closed under submodules, the annihilator of a vector of a module in `P` is one of the
left ideals of `P`. -/
theorem ker_toSpanSingleton_mem_idealFilter [P.IsClosedUnderSubobjects]
    {M : ModuleCat.{max u w} A} (hM : P M) (m : M) :
    LinearMap.ker (LinearMap.toSpanSingleton A M m) ∈ idealFilter.{w} P := by
  have : Mono (ModuleCat.ofHom (A ∙ m).subtype) :=
    (ModuleCat.mono_iff_injective _).2 (A ∙ m).injective_subtype
  -- The quotient of `A` by the annihilator of `m` is isomorphic to the span of `m`.
  exact P.prop_of_iso (ULift.moduleEquiv.trans
    (Ideal.quotTorsionOfEquivSpanSingleton A M m)).symm.toModuleIso
      (P.prop_of_mono (ModuleCat.ofHom (A ∙ m).subtype) hM)

/-- If `P` is closed under submodules and finite direct sums, then the left ideals of `P` are
directed downwards. -/
theorem directed_idealFilter [P.IsClosedUnderSubobjects] [P.IsClosedUnderFiniteCoproducts] :
    Directed (· ≥ ·) (Subtype.val : idealFilter.{w} P → Submodule A A) := by
  rintro ⟨I, hI⟩ ⟨K, hK⟩
  refine ⟨⟨I ⊓ K, ?_⟩, inf_le_left, inf_le_right⟩
  have hprod : P (ModuleCat.of A (ULift.{w} (A ⧸ I) × ULift.{w} (A ⧸ K))) :=
    P.prop_of_iso ((biprod.isoCoprod _ _).symm ≪≫ ModuleCat.biprodIsoProd _ _)
      (P.prop_coprod (ModuleCat.of A (ULift.{w} (A ⧸ I))) (ModuleCat.of A (ULift.{w} (A ⧸ K)))
        hI hK)
  -- `A ⧸ (I ⊓ K)` embeds in the product of `A ⧸ I` and `A ⧸ K`.
  let j : A ⧸ I ⊓ K →ₗ[A] (A ⧸ I) × (A ⧸ K) :=
    (Submodule.factor inf_le_left).prod (Submodule.factor inf_le_right)
  have hj : Function.Injective j :=
    (Submodule.shortExact_quotientInfSupShortComplex I K).moduleCat_injective_f
  let e : ((A ⧸ I) × (A ⧸ K)) ≃ₗ[A] ULift.{w} (A ⧸ I) × ULift.{w} (A ⧸ K) :=
    ULift.moduleEquiv.symm.prodCongr ULift.moduleEquiv.symm
  have : Mono (ModuleCat.ofHom (e.toLinearMap ∘ₗ j ∘ₗ ULift.moduleEquiv.toLinearMap)) :=
    (ModuleCat.mono_iff_injective _).2
      (e.injective.comp (hj.comp ULift.moduleEquiv.injective))
  exact P.prop_of_mono
    (ModuleCat.ofHom (e.toLinearMap ∘ₗ j ∘ₗ ULift.moduleEquiv.toLinearMap)) hprod

/-- If `P` is closed under finite direct sums, it has a left ideal, the unit ideal. -/
instance [P.IsClosedUnderFiniteCoproducts] : Nonempty (idealFilter.{w} P) :=
  ⟨⟨⊤, P.prop_of_isInitial _ (ModuleCat.isZero_of_subsingleton
    (ModuleCat.of A (ULift.{w} (A ⧸ (⊤ : Submodule A A))))).isInitial⟩⟩

variable (P) in
/-- The largest submodule of `M` in the hereditary pretorsion class `P`
(`CategoryTheory.ObjectProperty.le_pretorsionPart_iff`). It is the smooth part of `M` for the left
ideals of `P`. -/
@[expose]
def pretorsionPart (M : Type*) [AddCommGroup M] [Module A M] : Submodule A M :=
  smoothPart (Subtype.val : idealFilter.{w} P → Submodule A A) M

/-- Let `P` be closed under submodules and finite direct sums. A vector lies in `P.pretorsionPart M`
exactly when it is killed by a left ideal `I` with `A ⧸ I` in `P`. -/
theorem mem_pretorsionPart_iff [P.IsClosedUnderSubobjects] [P.IsClosedUnderFiniteCoproducts]
    {M : Type*} [AddCommGroup M] [Module A M] {m : M} :
    m ∈ pretorsionPart.{w} P M ↔ ∃ I ∈ idealFilter.{w} P, ∀ a ∈ I, a • m = 0 := by
  refine (mem_smoothPart_iff_of_mul_mem directed_idealFilter fun b I => ?_).trans (by simp)
  -- The `a` with `a * b ∈ I` form the annihilator of the class of `b` in `A ⧸ I`.
  refine ⟨⟨_, ker_toSpanSingleton_mem_idealFilter I.property
    (ULift.up (Submodule.Quotient.mk b) : ULift.{w} (A ⧸ I.val))⟩, fun a ha => ?_⟩
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at ha
  have hab : (Submodule.Quotient.mk (a • b) : A ⧸ I.val) = 0 := by
    rw [Submodule.Quotient.mk_smul]
    simpa only [ULift.smul_down, ULift.zero_down] using congrArg ULift.down ha
  exact (Submodule.Quotient.mk_eq_zero I.val).1 hab

variable [IsHereditaryPretorsionClass P]

variable (P) in
/-- **A hereditary pretorsion class is a class of smooth modules.** A module lies in `P` exactly
when every vector is killed by a left ideal `I` with `A ⧸ I` in `P`. -/
theorem smoothModules_idealFilter :
    smoothModules (Subtype.val : idealFilter.{w} P → Submodule A A) = P := by
  ext M
  rw [smoothModules_iff]
  refine ⟨fun hM => ?_, fun hM m => ⟨⟨_, ker_toSpanSingleton_mem_idealFilter hM m⟩,
    fun a ha => by simpa using ha⟩⟩
  -- `M` is spanned by the images of the modules `A ⧸ I m`, where `I m` kills `m`.
  choose I hI using hM
  refine IsHereditaryPretorsionClass.prop_of_iSup_range_eq_top
    (M := fun m : M => ModuleCat.of A (ULift.{w} (A ⧸ (I m).val)))
    (fun m => ModuleCat.ofHom ((Submodule.liftQ _ (LinearMap.toSpanSingleton A M m)
      fun a ha => by simpa using hI m a ha).comp ULift.moduleEquiv.toLinearMap))
    (eq_top_iff.2 fun m _ => Submodule.mem_iSup_of_mem m ⟨⟨Submodule.Quotient.mk 1⟩, ?_⟩)
    fun m => (I m).property
  simp

/-! ### The largest submodule in a hereditary pretorsion class -/

/-- A submodule lies in `P.pretorsionPart M` exactly when it is in `P`. -/
theorem le_pretorsionPart_iff {M : Type (max u w)} [AddCommGroup M] [Module A M]
    {p : Submodule A M} : p ≤ pretorsionPart.{w} P M ↔ P (ModuleCat.of A p) := by
  rw [pretorsionPart, le_smoothPart_iff directed_idealFilter]
  conv_rhs => rw [← smoothModules_idealFilter P, smoothModules_iff]
  refine ⟨fun h m => (h m m.property).imp fun i hi a ha => Subtype.ext (hi a ha), fun h m hm =>
    (h ⟨m, hm⟩).imp fun i hi a ha => congrArg Subtype.val (hi a ha)⟩

/-- `M` is in `P` exactly when its largest submodule in `P` is `M`. -/
theorem pretorsionPart_eq_top_iff {M : Type (max u w)} [AddCommGroup M] [Module A M] :
    pretorsionPart.{w} P M = ⊤ ↔ P (ModuleCat.of A M) := by
  rw [← top_le_iff, le_pretorsionPart_iff]
  exact P.prop_iff_of_iso Submodule.topEquiv.toModuleIso

/-- The largest submodule of `M` in `P` is in `P`. -/
theorem prop_pretorsionPart (M : Type (max u w)) [AddCommGroup M] [Module A M] :
    P (ModuleCat.of A (pretorsionPart.{w} P M)) :=
  le_pretorsionPart_iff.1 le_rfl

end CategoryTheory.ObjectProperty
