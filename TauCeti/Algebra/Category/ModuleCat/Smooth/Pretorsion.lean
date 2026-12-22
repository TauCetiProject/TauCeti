/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Smooth.Coinduction

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Hereditary pretorsion classes of modules

Let `A` be a ring. A class `P` of `A`-modules that is closed under submodules, quotients and direct
sums is a *hereditary pretorsion class* (`TauCeti.IsHereditaryPretorsion`). This file proves that
such a class is the class of smooth modules (`TauCeti.smoothModules`) for the left ideals `I` of
`A` with `A ⧸ I` in `P`, and that these left ideals are directed downwards, because `A ⧸ (I ⊓ K)`
embeds in `A ⧸ I × A ⧸ K`. Conversely the smooth modules for a nonempty directed family form a
hereditary pretorsion class.

So the constructions for smooth modules apply to every hereditary pretorsion class `P`. In
particular `P` is an abelian category with enough injectives, and every `A`-module `M` has a
largest submodule in `P`, namely `TauCeti.pretorsionPart P M`.

## Main definitions

* `TauCeti.IsHereditaryPretorsion P`: closure under submodules, quotients and direct sums.
* `TauCeti.quotientLeftIdeals P`: the left ideals `I` of `A` with `A ⧸ I` in `P`.
* `TauCeti.pretorsionPart P M`: the largest submodule of `M` in `P`.

## Main results

* `TauCeti.smoothModules_quotientLeftIdeals`: a hereditary pretorsion class `P` is the class of
  smooth modules for `quotientLeftIdeals P`.
* `TauCeti.isHereditaryPretorsion_smoothModules`: the converse.
* `TauCeti.le_pretorsionPart_iff`: a submodule lies in `pretorsionPart P M` exactly when it is
  in `P`.
* `TauCeti.mem_pretorsionPart_iff`: a vector lies in `pretorsionPart P M` exactly when it is
  killed by a left ideal `I` with `A ⧸ I` in `P`.
* `TauCeti.IsHereditaryPretorsion.enoughInjectives`: a hereditary pretorsion class has enough
  injectives.

## References

* B. Stenström, *Rings of Quotients*, Springer, 1975, Chapter VI.
-/

public section

namespace TauCeti

open CategoryTheory Limits

universe v w u

variable {A : Type u} [Ring A]

/-- A class of `A`-modules is a *hereditary pretorsion class* if it is closed under submodules,
quotients and direct sums. -/
class IsHereditaryPretorsion (P : ObjectProperty (ModuleCat.{v} A)) : Prop extends
    P.IsClosedUnderSubobjects, P.IsClosedUnderQuotients where
  isClosedUnderCoproducts (P) (κ : Type v) : P.IsClosedUnderColimitsOfShape (Discrete κ)

/-- A module spanned by the images of linear maps out of modules in a hereditary pretorsion class
lies in the class. -/
theorem IsHereditaryPretorsion.prop_of_iSup_range_eq_top {P : ObjectProperty (ModuleCat.{v} A)}
    [IsHereditaryPretorsion P] {κ : Type v} {M : κ → ModuleCat.{v} A} {N : ModuleCat.{v} A}
    (f : ∀ i, M i ⟶ N) (hf : ⨆ i, LinearMap.range (f i).hom = ⊤) (hM : ∀ i, P (M i)) : P N := by
  have := IsHereditaryPretorsion.isClosedUnderCoproducts P κ
  have : Epi (Sigma.desc f) := by
    rw [ModuleCat.epi_iff_range_eq_top, ← top_le_iff, ← hf]
    refine iSup_le fun i => ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨Sigma.ι M i m, by rw [← ModuleCat.comp_apply, Sigma.ι_comp_desc]⟩
  exact P.prop_of_epi (Sigma.desc f) (P.prop_colimit _ fun i => hM i.as)

instance (P : ObjectProperty (ModuleCat.{v} A)) [IsHereditaryPretorsion P] :
    P.IsClosedUnderFiniteCoproducts :=
  .of_isClosedUnderColimitsOfShape fun κ _ => IsHereditaryPretorsion.isClosedUnderCoproducts P κ

/-- A hereditary pretorsion class contains the zero module, the empty direct sum. -/
instance (P : ObjectProperty (ModuleCat.{v} A)) [IsHereditaryPretorsion P] : P.ContainsZero where
  exists_zero := ⟨ModuleCat.of A PUnit, ModuleCat.isZero_of_subsingleton _,
    P.prop_of_isInitial _ (ModuleCat.isZero_of_subsingleton (ModuleCat.of A PUnit)).isInitial⟩

/-- The smooth modules for a nonempty family of left ideals that is directed downwards form a
hereditary pretorsion class. -/
theorem isHereditaryPretorsion_smoothModules {ι : Type*} [Nonempty ι] {J : ι → Submodule A A}
    (hJ : Directed (· ≥ ·) J) : IsHereditaryPretorsion (smoothModules.{v} J) where
  isClosedUnderCoproducts _ := isClosedUnderColimitsOfShape_smoothModules hJ _

/-! ### The left ideals of a hereditary pretorsion class -/

/-- The left ideals `I` of `A` whose quotient `A ⧸ I` lies in the class `P` of `A`-modules. -/
def quotientLeftIdeals (P : ObjectProperty (ModuleCat.{max u w} A)) : Set (Submodule A A) :=
  {I | P (ModuleCat.of A (ULift.{w} (A ⧸ I)))}

variable {P : ObjectProperty (ModuleCat.{max u w} A)}

@[simp]
theorem mem_quotientLeftIdeals {I : Submodule A A} :
    I ∈ quotientLeftIdeals.{w} P ↔ P (ModuleCat.of A (ULift.{w} (A ⧸ I))) :=
  Iff.rfl

/-- If `P` is closed under submodules, the annihilator of a vector of a module in `P` is one of the
left ideals of `P`. -/
theorem ker_toSpanSingleton_mem_quotientLeftIdeals [P.IsClosedUnderSubobjects]
    {M : ModuleCat.{max u w} A} (hM : P M) (m : M) :
    LinearMap.ker (LinearMap.toSpanSingleton A M m) ∈ quotientLeftIdeals.{w} P := by
  have : Mono (ModuleCat.ofHom (A ∙ m).subtype) :=
    (ModuleCat.mono_iff_injective _).2 (A ∙ m).injective_subtype
  -- The quotient of `A` by the annihilator of `m` is isomorphic to the span of `m`.
  exact P.prop_of_iso (ULift.moduleEquiv.trans
    (Ideal.quotTorsionOfEquivSpanSingleton A M m)).symm.toModuleIso
      (P.prop_of_mono (ModuleCat.ofHom (A ∙ m).subtype) hM)

variable [IsHereditaryPretorsion P]

/-- The left ideals of a hereditary pretorsion class are directed downwards. -/
theorem directed_quotientLeftIdeals :
    Directed (· ≥ ·) (Subtype.val : quotientLeftIdeals.{w} P → Submodule A A) := by
  rintro ⟨I, hI⟩ ⟨K, hK⟩
  refine ⟨⟨I ⊓ K, ?_⟩, inf_le_left, inf_le_right⟩
  have hprod : P (ModuleCat.of A (ULift.{w} (A ⧸ I) × ULift.{w} (A ⧸ K))) :=
    P.prop_of_iso ((biprod.isoCoprod _ _).symm ≪≫ ModuleCat.biprodIsoProd _ _)
      (P.prop_coprod (ModuleCat.of A (ULift.{w} (A ⧸ I))) (ModuleCat.of A (ULift.{w} (A ⧸ K)))
        hI hK)
  -- `A ⧸ (I ⊓ K)` embeds in the product of `A ⧸ I` and `A ⧸ K`.
  let g : ULift.{w} (A ⧸ I ⊓ K) →ₗ[A] ULift.{w} (A ⧸ I) × ULift.{w} (A ⧸ K) :=
    (LinearMap.prod (ULift.moduleEquiv.symm.toLinearMap ∘ₗ Submodule.factor inf_le_left)
      (ULift.moduleEquiv.symm.toLinearMap ∘ₗ Submodule.factor inf_le_right)) ∘ₗ
        ULift.moduleEquiv.toLinearMap
  have : Mono (ModuleCat.ofHom g) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    rintro ⟨x⟩ hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hxI : x ∈ I :=
      (Submodule.Quotient.mk_eq_zero I).1 (congrArg (fun z => ULift.down z.1) hx)
    have hxK : x ∈ K :=
      (Submodule.Quotient.mk_eq_zero K).1 (congrArg (fun z => ULift.down z.2) hx)
    exact congrArg ULift.up ((Submodule.Quotient.mk_eq_zero (I ⊓ K)).2 ⟨hxI, hxK⟩)
  exact P.prop_of_mono (ModuleCat.ofHom g) hprod

/-- A hereditary pretorsion class has a left ideal, the unit ideal. -/
instance : Nonempty (quotientLeftIdeals.{w} P) :=
  ⟨⟨⊤, P.prop_of_isInitial _ (ModuleCat.isZero_of_subsingleton
    (ModuleCat.of A (ULift.{w} (A ⧸ (⊤ : Submodule A A))))).isInitial⟩⟩

variable (P) in
/-- **A hereditary pretorsion class is a class of smooth modules.** A module lies in `P` exactly
when every vector is killed by a left ideal `I` with `A ⧸ I` in `P`. -/
theorem smoothModules_quotientLeftIdeals :
    smoothModules (Subtype.val : quotientLeftIdeals.{w} P → Submodule A A) = P := by
  ext M
  rw [smoothModules_iff]
  refine ⟨fun hM => ?_, fun hM m => ⟨⟨_, ker_toSpanSingleton_mem_quotientLeftIdeals hM m⟩,
    fun a ha => by simpa using ha⟩⟩
  -- `M` is spanned by the images of the modules `A ⧸ I m`, where `I m` kills `m`.
  choose I hI using hM
  refine IsHereditaryPretorsion.prop_of_iSup_range_eq_top
    (M := fun m : M => ModuleCat.of A (ULift.{w} (A ⧸ (I m).val)))
    (fun m => ModuleCat.ofHom ((Submodule.liftQ _ (LinearMap.toSpanSingleton A M m)
      fun a ha => by simpa using hI m a ha).comp ULift.moduleEquiv.toLinearMap))
    (eq_top_iff.2 fun m _ => Submodule.mem_iSup_of_mem m ⟨⟨Submodule.Quotient.mk 1⟩, ?_⟩)
    fun m => (I m).property
  simp

variable (P) in
/-- A hereditary pretorsion class is closed under finite limits. So its full subcategory is
abelian. -/
theorem IsHereditaryPretorsion.isClosedUnderFiniteLimits : P.IsClosedUnderFiniteLimits := by
  rw [← smoothModules_quotientLeftIdeals P]
  exact isClosedUnderFiniteLimits_smoothModules directed_quotientLeftIdeals

/-- The modules in a hereditary pretorsion class form an abelian category. -/
example : Abelian P.FullSubcategory :=
  have := IsHereditaryPretorsion.isClosedUnderFiniteLimits.{w} P
  inferInstance

variable (P) in
/-- The modules in a hereditary pretorsion class have enough injectives. -/
theorem IsHereditaryPretorsion.enoughInjectives : EnoughInjectives P.FullSubcategory := by
  rw [← smoothModules_quotientLeftIdeals P]
  exact enoughInjectives_smoothModules.{w} directed_quotientLeftIdeals

/-! ### The largest submodule in a hereditary pretorsion class -/

variable (P) in
omit [IsHereditaryPretorsion P] in
/-- The largest submodule of `M` in the hereditary pretorsion class `P`
(`TauCeti.le_pretorsionPart_iff`). It is the smooth part of `M` for the left ideals of `P`. -/
@[expose]
def pretorsionPart (M : Type*) [AddCommGroup M] [Module A M] : Submodule A M :=
  smoothPart (Subtype.val : quotientLeftIdeals.{w} P → Submodule A A) M

/-- A submodule lies in `pretorsionPart P M` exactly when it is in `P`. -/
theorem le_pretorsionPart_iff {M : Type (max u w)} [AddCommGroup M] [Module A M]
    {p : Submodule A M} : p ≤ pretorsionPart.{w} P M ↔ P (ModuleCat.of A p) := by
  rw [pretorsionPart, le_smoothPart_iff directed_quotientLeftIdeals]
  conv_rhs => rw [← smoothModules_quotientLeftIdeals P, smoothModules_iff]
  refine ⟨fun h m => (h m m.property).imp fun i hi a ha => Subtype.ext (hi a ha), fun h m hm =>
    (h ⟨m, hm⟩).imp fun i hi a ha => congrArg Subtype.val (hi a ha)⟩

/-- A vector lies in `pretorsionPart P M` exactly when it is killed by a left ideal `I` with `A ⧸ I`
in `P`. -/
theorem mem_pretorsionPart_iff {M : Type*} [AddCommGroup M] [Module A M] {m : M} :
    m ∈ pretorsionPart.{w} P M ↔ ∃ I ∈ quotientLeftIdeals.{w} P, ∀ a ∈ I, a • m = 0 := by
  refine (mem_smoothPart_iff_of_mul_mem directed_quotientLeftIdeals fun b I => ?_).trans (by simp)
  -- The `a` with `a * b ∈ I` form the annihilator of the class of `b` in `A ⧸ I`.
  refine ⟨⟨_, ker_toSpanSingleton_mem_quotientLeftIdeals I.property
    (ULift.up (Submodule.Quotient.mk b) : ULift.{w} (A ⧸ I.val))⟩, fun a ha => ?_⟩
  exact (Submodule.Quotient.mk_eq_zero I.val).1 (congrArg ULift.down (LinearMap.mem_ker.1 ha))

/-- `M` is in `P` exactly when its largest submodule in `P` is `M`. -/
theorem pretorsionPart_eq_top_iff {M : Type (max u w)} [AddCommGroup M] [Module A M] :
    pretorsionPart.{w} P M = ⊤ ↔ P (ModuleCat.of A M) := by
  rw [← top_le_iff, le_pretorsionPart_iff]
  exact P.prop_iff_of_iso Submodule.topEquiv.toModuleIso

/-- The largest submodule of `M` in `P` is in `P`. -/
theorem prop_pretorsionPart (M : Type (max u w)) [AddCommGroup M] [Module A M] :
    P (ModuleCat.of A (pretorsionPart.{w} P M)) :=
  le_pretorsionPart_iff.1 le_rfl

end TauCeti
