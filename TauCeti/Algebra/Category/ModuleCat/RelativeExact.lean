/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import TauCeti.CategoryTheory.Exact.Induced

/-!
# The relative exact structure of a ring homomorphism

Let `f : A →+* B` be a ring homomorphism. The **relative exact structure**
`f.relativeExactStructure` on the category of `B`-modules has as conflations the short exact
sequences of `B`-modules which split as sequences of `A`-modules: the maps of the sequence are
`B`-linear, and only the splitting is `A`-linear. This is the exact structure of Hochschild's
relative homological algebra. Its projective objects are the relatively projective `B`-modules,
and its extension groups are the relative `Ext` groups.

It is induced, in the sense of `TauCeti.ExactStructure.induced`, from the split exact structure
on `A`-modules along restriction of scalars, which is an exact functor.

The two extreme cases are the canonical and the split exact structures on `B`-modules. When `A` is
semisimple, for instance a field, every short exact sequence of `A`-modules splits and the relative
exact structure is the canonical one. When every `A`-linear map of `B`-modules is `B`-linear, for
instance when `f` is surjective, it is the split one.

In hopfological algebra, `A` is a module algebra over a finite-dimensional Hopf algebra `H` and
`f` is the inclusion `a ↦ a # 1` of `A` in the smash product `A # H`. The relative exact structure
of this inclusion is the exact structure underlying Qi's homotopy category of `A # H`-modules.

The API is dot notation on the ring homomorphism: use `f.relativeExactStructure_conflation_iff S`.

## Main definitions

* `RingHom.relativeExactStructure`: the relative exact structure on `ModuleCat B` of a ring
  homomorphism `f : A →+* B`.

## Main results

* `RingHom.relativeExactStructure_conflation_iff`: a short complex of `B`-modules is a
  conflation exactly when its restriction to `A` splits.
* `RingHom.relativeExactStructure_conflation_iff_shortExact_and_isSplitMono` and
  `RingHom.relativeExactStructure_conflation_iff_shortExact_and_isSplitEpi`: the conflations
  are the short exact sequences whose first map has an `A`-linear retraction, equivalently whose
  second map has an `A`-linear section.
* `RingHom.relativeExactStructure_isInflation_iff` and
  `RingHom.relativeExactStructure_isDeflation_iff`: the inflations are the `B`-linear maps with
  an `A`-linear retraction, and the deflations those with an `A`-linear section.
* `RingHom.isConflationExact_id_relativeExactStructure` and
  `RingHom.isConflationExact_restrictScalars_relativeExactStructure`: relative conflations are
  short exact, and restriction of scalars sends them to split sequences.
* `RingHom.isConflationExact_restrictScalars_of_comp_eq`: the relative exact structure is
  functorial in commutative squares of ring homomorphisms.
* `RingHom.relativeExactStructure_eq_abelian`: over a semisimple ring `A` every short exact
  sequence of `B`-modules is a conflation.
* `RingHom.relativeExactStructure_eq_split`: when restriction of scalars is full, only the split
  sequences of `B`-modules are conflations.

## References

* G. Hochschild, *Relative homological algebra*, Transactions of the American Mathematical
  Society **82** (1956), 246--269.
* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1--69,
  <https://arxiv.org/abs/0811.1480>, Remark 5.4.
* You Qi, *Hopfological algebra*, Compositio Mathematica **150** (2014), 1--45.
-/

public section

namespace RingHom

open CategoryTheory CategoryTheory.Limits TauCeti ModuleCat

universe v u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} [Ring A] [Ring B] (f : A →+* B)

/-- The **relative exact structure** of a ring homomorphism `f : A →+* B`, on the category of
`B`-modules: a short complex of `B`-modules is a conflation when it is short exact and its
restriction of scalars along `f` is a split short complex of `A`-modules
(`RingHom.relativeExactStructure_conflation_iff_shortExact_and_isSplitMono`). Short exactness
follows from the splitting (`RingHom.relativeExactStructure_conflation_iff`). -/
noncomputable def relativeExactStructure : ExactStructure (ModuleCat.{v} B) :=
  (ExactStructure.abelian (ModuleCat.{v} B)).induced
    (ExactStructure.isConflationExact_abelian (restrictScalars.{v} f))
    (ExactStructure.split (ModuleCat.{v} A))

/-- The relative exact structure is induced from the split exact structure on `A`-modules, along
restriction of scalars from the canonical exact structure on `B`-modules. -/
theorem relativeExactStructure_def :
    f.relativeExactStructure =
      (ExactStructure.abelian (ModuleCat.{v} B)).induced
        (ExactStructure.isConflationExact_abelian (restrictScalars.{v} f))
        (ExactStructure.split (ModuleCat.{v} A)) :=
  (rfl)

/-- A short complex of `B`-modules is a conflation of the relative exact structure exactly when
its restriction of scalars to `A` splits. -/
@[simp]
theorem relativeExactStructure_conflation_iff (S : ShortComplex (ModuleCat.{v} B)) :
    f.relativeExactStructure.Conflation S ↔
      Nonempty (S.map (restrictScalars.{v} f)).Splitting := by
  rw [relativeExactStructure_def, ExactStructure.induced_conflation_iff,
    ExactStructure.split_conflation, ExactStructure.abelian_conflation]
  exact ⟨fun h ↦ h.2, fun ⟨s⟩ ↦
    ⟨ShortExact.reflects_shortExact_of_faithful (restrictScalars.{v} f) s.shortExact, ⟨s⟩⟩⟩

/-- The identity functor is conflation-exact from the relative exact structure to the canonical
one: relative conflations are short exact. -/
theorem isConflationExact_id_relativeExactStructure :
    f.relativeExactStructure.IsConflationExact (ExactStructure.abelian (ModuleCat.{v} B))
      (𝟭 (ModuleCat.{v} B)) := by
  rw [relativeExactStructure_def]
  exact ExactStructure.isConflationExact_id_induced _ _

/-- Restriction of scalars is conflation-exact from the relative exact structure to the split
one. -/
theorem isConflationExact_restrictScalars_relativeExactStructure :
    f.relativeExactStructure.IsConflationExact (ExactStructure.split (ModuleCat.{v} A))
      (restrictScalars.{v} f) := by
  rw [relativeExactStructure_def]
  exact ExactStructure.isConflationExact_induced _ _

/-- The conflations of the relative exact structure are the short exact sequences of `B`-modules
whose first map has an `A`-linear retraction. -/
theorem relativeExactStructure_conflation_iff_shortExact_and_isSplitMono
    (S : ShortComplex (ModuleCat.{v} B)) :
    f.relativeExactStructure.Conflation S ↔
      S.ShortExact ∧ IsSplitMono ((restrictScalars.{v} f).map S.f) := by
  rw [relativeExactStructure_conflation_iff]
  refine ⟨fun ⟨s⟩ ↦ ⟨ShortExact.reflects_shortExact_of_faithful _ s.shortExact, ⟨⟨s.r, s.f_r⟩⟩⟩,
    fun ⟨hS, ⟨⟨r⟩⟩⟩ ↦ ?_⟩
  have hS' := hS.map_of_exact (restrictScalars.{v} f)
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction _ hS'.exact r.retraction r.id hS'.epi_g⟩

/-- The conflations of the relative exact structure are the short exact sequences of `B`-modules
whose second map has an `A`-linear section. -/
theorem relativeExactStructure_conflation_iff_shortExact_and_isSplitEpi
    (S : ShortComplex (ModuleCat.{v} B)) :
    f.relativeExactStructure.Conflation S ↔
      S.ShortExact ∧ IsSplitEpi ((restrictScalars.{v} f).map S.g) := by
  rw [relativeExactStructure_conflation_iff]
  refine ⟨fun ⟨s⟩ ↦ ⟨ShortExact.reflects_shortExact_of_faithful _ s.shortExact, ⟨⟨s.s, s.s_g⟩⟩⟩,
    fun ⟨hS, ⟨⟨s⟩⟩⟩ ↦ ?_⟩
  have hS' := hS.map_of_exact (restrictScalars.{v} f)
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ hS'.exact s.section_ s.id hS'.mono_f⟩

/-- The inflations of the relative exact structure are the `B`-linear maps with an `A`-linear
retraction. -/
@[simp]
theorem relativeExactStructure_isInflation_iff {M N : ModuleCat.{v} B} (i : M ⟶ N) :
    f.relativeExactStructure.IsInflation i ↔ IsSplitMono ((restrictScalars.{v} f).map i) := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · obtain ⟨_, _, _, hS⟩ := (ConflationClass.isInflation_iff _ _).mp hi
    exact ((relativeExactStructure_conflation_iff_shortExact_and_isSplitMono f _).mp hS).2
  have : Mono i := (restrictScalars.{v} f).mono_of_mono_map inferInstance
  exact f.relativeExactStructure.isInflation_f
    ((relativeExactStructure_conflation_iff_shortExact_and_isSplitMono f
      (ShortComplex.mk i (cokernel.π i) (cokernel.condition i))).mpr
        ⟨.mk (ShortComplex.exact_cokernel i), hi⟩)

/-- The deflations of the relative exact structure are the `B`-linear maps with an `A`-linear
section. -/
@[simp]
theorem relativeExactStructure_isDeflation_iff {M N : ModuleCat.{v} B} (p : M ⟶ N) :
    f.relativeExactStructure.IsDeflation p ↔ IsSplitEpi ((restrictScalars.{v} f).map p) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨_, _, _, hS⟩ := (ConflationClass.isDeflation_iff _ _).mp hp
    exact ((relativeExactStructure_conflation_iff_shortExact_and_isSplitEpi f _).mp hS).2
  have : Epi p := (restrictScalars.{v} f).epi_of_epi_map inferInstance
  exact f.relativeExactStructure.isDeflation_g
    ((relativeExactStructure_conflation_iff_shortExact_and_isSplitEpi f
      (ShortComplex.mk (kernel.ι p) p (kernel.condition p))).mpr
        ⟨.mk (ShortComplex.exact_kernel p), hp⟩)

/-- The relative exact structure is functorial in commutative squares of ring homomorphisms: if
`b ∘ f = f' ∘ a`, then restriction of scalars along `b` sends the conflations of `f'` to
conflations of `f`.

For `a` the identity this restricts scalars along `b : B →+* B'` between the relative exact
structures of `f` and `b ∘ f`; for `b` the identity it says that a sequence which splits over `A'`
splits over `A`. -/
theorem isConflationExact_restrictScalars_of_comp_eq {A' : Type u₃} {B' : Type u₄} [Ring A']
    [Ring B'] {f' : A' →+* B'} (a : A →+* A') (b : B →+* B') (h : b.comp f = f'.comp a) :
    f'.relativeExactStructure.IsConflationExact f.relativeExactStructure
      (restrictScalars.{v} b) := by
  rw [f.relativeExactStructure_def, ExactStructure.isConflationExact_induced_iff]
  refine ⟨((isConflationExact_id_relativeExactStructure f').comp
    (ExactStructure.isConflationExact_abelian (restrictScalars.{v} b))).of_iso
      (Functor.leftUnitor _), ?_⟩
  exact ((isConflationExact_restrictScalars_relativeExactStructure f').comp
    (ExactStructure.isConflationExact_split (restrictScalars.{v} a))).of_iso
      ((restrictScalarsComp'.{v} a f' _ rfl).symm ≪≫ restrictScalarsComp'.{v} f b _ h.symm)

/-- Over a semisimple ring `A`, every short exact sequence of `A`-modules splits, so the relative
exact structure of `f : A →+* B` is the canonical exact structure of the abelian category of
`B`-modules. -/
theorem relativeExactStructure_eq_abelian [IsSemisimpleRing A] :
    f.relativeExactStructure = ExactStructure.abelian (ModuleCat.{v} B) := by
  refine ExactStructure.ext _ _ fun S ↦ ?_
  rw [relativeExactStructure_conflation_iff_shortExact_and_isSplitEpi,
    ExactStructure.abelian_conflation]
  refine ⟨fun h ↦ h.1, fun hS ↦ ⟨hS, ?_⟩⟩
  have := hS.epi_g
  have : Module.Projective A ((restrictScalars.{v} f).obj S.X₃) :=
    Module.projective_of_isSemisimpleRing _ _
  exact ⟨⟨Projective.factorThru (𝟙 _) ((restrictScalars.{v} f).map S.g),
    Projective.factorThru_comp _ _⟩⟩

/-- When restriction of scalars along `f : A →+* B` is full, that is, when every `A`-linear map
of `B`-modules is `B`-linear, the relative exact structure is the split exact structure. This
applies to a surjective `f`, by `RingHom.full_restrictScalars`. -/
theorem relativeExactStructure_eq_split [(restrictScalars.{v} f).Full] :
    f.relativeExactStructure = ExactStructure.split (ModuleCat.{v} B) := by
  refine ExactStructure.ext _ _ fun S ↦ ?_
  rw [relativeExactStructure_conflation_iff, ExactStructure.split_conflation]
  refine ⟨fun ⟨s⟩ ↦ ⟨?_⟩, fun ⟨s⟩ ↦ ⟨s.map _⟩⟩
  -- The retraction and the section of the restricted complex are `B`-linear by fullness.
  exact
    { r := (restrictScalars.{v} f).preimage s.r
      s := (restrictScalars.{v} f).preimage s.s
      f_r := (restrictScalars.{v} f).map_injective (by simpa using s.f_r)
      s_g := (restrictScalars.{v} f).map_injective (by simpa using s.s_g)
      id := (restrictScalars.{v} f).map_injective (by simpa using s.id) }

end RingHom
