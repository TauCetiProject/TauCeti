/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.TorAmplitude
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Flat.CompletelyFlat
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Complete flatness in the derived category

Let `A` be a commutative ring and `I` an ideal of `A`. For an object `M` of the derived category
`D(A)` of `A`-modules, the *derived reduction* `M ⊗^L_A A/I` is the derived extension of scalars
along `A → A/I`, an object of `D(A/I)`. The object `M` is `I`-*completely flat* when its derived
reduction is a flat `A/I`-module placed in degree zero, and `I`-*completely faithfully flat* when
that module is faithfully flat. Neither predicate asks `M` to be derived `I`-complete. The object
`M` has `I`-*complete Tor-amplitude* in `[a, b]` when, for every `A/I`-module `N`, the derived
tensor product `(M ⊗^L_A A/I) ⊗^L_{A/I} N` has cohomology only in degrees `a ≤ n ≤ b`.

A flat module `M` placed in degree zero is `I`-completely flat for every ideal `I`: it is K-flat, so
its derived reduction is the ordinary scalar extension `A/I ⊗_A M` in degree zero, which is flat
over `A/I`. Likewise a faithfully flat module is `I`-completely faithfully flat. A completely flat
object has complete Tor-amplitude `[0, 0]`, since a flat `A/I`-module in degree zero has Tor
amplitude in `[0, 0]`.

## Main definitions

* `TauCeti.DerivedDeRham.derivedReduction I`: the derived reduction `M ↦ M ⊗^L_A A/I`.
* `TauCeti.DerivedDeRham.IsCompletelyFlat I M`: `M` is `I`-completely flat.
* `TauCeti.DerivedDeRham.IsCompletelyFaithfullyFlat I M`: `M` is `I`-completely faithfully flat.
* `TauCeti.DerivedDeRham.HasCompleteTorAmplitude I a b M`: `M` has `I`-complete Tor-amplitude in
  `[a, b]`.

## Main results

* `TauCeti.DerivedDeRham.isCompletelyFlat_iff`,
  `TauCeti.DerivedDeRham.isCompletelyFaithfullyFlat_iff` and
  `TauCeti.DerivedDeRham.hasCompleteTorAmplitude_iff`: the defining conditions.
* `TauCeti.DerivedDeRham.isCompletelyFlat_iff_homology`,
  `TauCeti.DerivedDeRham.isCompletelyFaithfullyFlat_iff_homology`: complete (faithful) flatness
  in terms of the cohomology of the derived reduction.
* `TauCeti.DerivedDeRham.IsCompletelyFlat.hasCompleteTorAmplitude`: completely flat objects have
  complete Tor-amplitude `[0, 0]`.
* `ModuleCat.isCompletelyFlat_single`: flat modules are `I`-completely flat.
* `ModuleCat.isCompletelyFaithfullyFlat_single`: faithfully flat modules are `I`-completely
  faithfully flat.

The derived reduction of a flat module in degree zero is computed by
`RingHom.derivedExtendScalarsSingleIso`, and its flatness over `A/I` by
`ModuleCat.flat_extendScalars` and `ModuleCat.faithfullyFlat_extendScalars`. For arbitrary modules
in degree zero, `ModuleCat.isCompletelyFlat_single_iff` and
`ModuleCat.isCompletelyFaithfullyFlat_single_iff` in `CompletelyFlat/Tor.lean` compare these
predicates with `TauCeti.DerivedDeRham.IsCompletelyFlatModule` and
`TauCeti.DerivedDeRham.IsCompletelyFaithfullyFlatModule`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Topological Hochschild homology and integral `p`-adic
  Hodge theory*, Publ. Math. IHÉS 129 (2019), Definition 4.1.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §1.2.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory

universe w w' u

namespace TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] (I : Ideal A)
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ I))]

/-- **The derived reduction** `M ↦ M ⊗^L_A A/I` from `D(A)` to `D(A/I)`: the derived extension
of scalars along the quotient map `A → A/I`. -/
abbrev derivedReduction :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} (A ⧸ I)) :=
  derivedExtendScalars.{u, w, w'} (Ideal.Quotient.mk I)

/-- **Complete flatness.** An object `M` of `D(A)` is `I`-completely flat when its derived
reduction `M ⊗^L_A A/I` is isomorphic to a flat `A/I`-module placed in degree zero. The predicate
does not ask `M` to be derived `I`-complete (Bhatt, Morrow and Scholze, *Topological Hochschild
homology and integral `p`-adic Hodge theory*, Definition 4.1, for `I = (p)`). -/
def IsCompletelyFlat (M : DerivedCategory (ModuleCat.{u} A)) : Prop :=
  ∃ F : ModuleCat.{u} (A ⧸ I), Module.Flat (A ⧸ I) F ∧
    Nonempty ((derivedReduction I).obj M ≅ (singleFunctor _ 0).obj F)

/-- **Complete faithful flatness.** An object `M` of `D(A)` is `I`-completely faithfully flat when
its derived reduction `M ⊗^L_A A/I` is isomorphic to a faithfully flat `A/I`-module placed in
degree zero. -/
def IsCompletelyFaithfullyFlat (M : DerivedCategory (ModuleCat.{u} A)) : Prop :=
  ∃ F : ModuleCat.{u} (A ⧸ I), Module.FaithfullyFlat (A ⧸ I) F ∧
    Nonempty ((derivedReduction I).obj M ≅ (singleFunctor _ 0).obj F)

/-- **Complete Tor-amplitude.** An object `M` of `D(A)` has `I`-complete Tor-amplitude in
`[a, b]` when its derived reduction `M ⊗^L_A A/I` has Tor amplitude in `[a, b]`: for every
`A/I`-module `N` the derived tensor product `(M ⊗^L_A A/I) ⊗^L_{A/I} N[0]` has vanishing cohomology
outside the degrees `a ≤ n ≤ b`. This is the inverse image of `DerivedCategory.torAmplitude` under
the derived reduction, so invariance under isomorphisms is `ObjectProperty.prop_of_iso`, and
enlarging the interval is `ObjectProperty.inverseImage_monotone` applied to
`DerivedCategory.torAmplitude_mono`. -/
abbrev HasCompleteTorAmplitude (a b : ℤ) : ObjectProperty (DerivedCategory (ModuleCat.{u} A)) :=
  (torAmplitude (ModuleCat.{u} (A ⧸ I)) a b).inverseImage (derivedReduction I)

variable {I}

/-- The defining condition of `I`-complete flatness. -/
theorem isCompletelyFlat_iff {M : DerivedCategory (ModuleCat.{u} A)} :
    IsCompletelyFlat I M ↔ ∃ F : ModuleCat.{u} (A ⧸ I), Module.Flat (A ⧸ I) F ∧
      Nonempty ((derivedReduction I).obj M ≅ (singleFunctor _ 0).obj F) :=
  Iff.rfl

/-- The defining condition of `I`-complete faithful flatness. -/
theorem isCompletelyFaithfullyFlat_iff {M : DerivedCategory (ModuleCat.{u} A)} :
    IsCompletelyFaithfullyFlat I M ↔ ∃ F : ModuleCat.{u} (A ⧸ I), Module.FaithfullyFlat (A ⧸ I) F ∧
      Nonempty ((derivedReduction I).obj M ≅ (singleFunctor _ 0).obj F) :=
  Iff.rfl

/-- **Complete flatness by cohomology.** An object `M` of `D(A)` is `I`-completely flat exactly when
its derived reduction `M ⊗^L_A A/I` has cohomology only in degree zero, and that cohomology is flat
over `A/I`. -/
theorem isCompletelyFlat_iff_homology {M : DerivedCategory (ModuleCat.{u} A)} :
    IsCompletelyFlat I M ↔
      (∀ n : ℤ, n ≠ 0 → IsZero ((homologyFunctor _ n).obj ((derivedReduction I).obj M))) ∧
        Module.Flat (A ⧸ I) ((homologyFunctor (ModuleCat.{u} (A ⧸ I)) 0).obj
          ((derivedReduction I).obj M)) :=
  let P : ObjectProperty (ModuleCat.{u} (A ⧸ I)) := fun F ↦ Module.Flat (A ⧸ I) F
  have : P.IsClosedUnderIsomorphisms := ⟨fun e (_ : Module.Flat _ _) ↦
    Module.Flat.of_linearEquiv e.symm.toLinearEquiv⟩
  isCompletelyFlat_iff.trans (exists_iso_singleFunctor_iff P _ 0)

/-- **Complete faithful flatness by cohomology.** An object `M` of `D(A)` is `I`-completely
faithfully flat exactly when its derived reduction `M ⊗^L_A A/I` has cohomology only in degree zero,
and that cohomology is faithfully flat over `A/I`. -/
theorem isCompletelyFaithfullyFlat_iff_homology {M : DerivedCategory (ModuleCat.{u} A)} :
    IsCompletelyFaithfullyFlat I M ↔
      (∀ n : ℤ, n ≠ 0 → IsZero ((homologyFunctor _ n).obj ((derivedReduction I).obj M))) ∧
        Module.FaithfullyFlat (A ⧸ I) ((homologyFunctor (ModuleCat.{u} (A ⧸ I)) 0).obj
          ((derivedReduction I).obj M)) :=
  let P : ObjectProperty (ModuleCat.{u} (A ⧸ I)) := fun F ↦ Module.FaithfullyFlat (A ⧸ I) F
  have : P.IsClosedUnderIsomorphisms := ⟨fun e (_ : Module.FaithfullyFlat _ _) ↦
    Module.FaithfullyFlat.of_linearEquiv _ _ e.symm.toLinearEquiv⟩
  isCompletelyFaithfullyFlat_iff.trans (exists_iso_singleFunctor_iff P _ 0)

/-- The defining condition of `I`-complete Tor-amplitude in `[a, b]`: the derived reduction has Tor
amplitude in `[a, b]`. -/
theorem hasCompleteTorAmplitude_iff {a b : ℤ} {M : DerivedCategory (ModuleCat.{u} A)} :
    HasCompleteTorAmplitude I a b M ↔
      torAmplitude (ModuleCat.{u} (A ⧸ I)) a b ((derivedReduction I).obj M) :=
  Iff.rfl

/-- A completely faithfully flat object is completely flat. -/
theorem IsCompletelyFaithfullyFlat.isCompletelyFlat {M : DerivedCategory (ModuleCat.{u} A)}
    (h : IsCompletelyFaithfullyFlat I M) : IsCompletelyFlat I M := by
  obtain ⟨F, _, e⟩ := h
  exact ⟨F, inferInstance, e⟩

/-- Complete flatness is invariant under isomorphism in `D(A)`. -/
theorem IsCompletelyFlat.of_iso {M M' : DerivedCategory (ModuleCat.{u} A)}
    (h : IsCompletelyFlat I M) (e : M ≅ M') : IsCompletelyFlat I M' := by
  obtain ⟨F, hF, ⟨e'⟩⟩ := h
  exact ⟨F, hF, ⟨(derivedReduction I).mapIso e.symm ≪≫ e'⟩⟩

/-- Complete faithful flatness is invariant under isomorphism in `D(A)`. -/
theorem IsCompletelyFaithfullyFlat.of_iso {M M' : DerivedCategory (ModuleCat.{u} A)}
    (h : IsCompletelyFaithfullyFlat I M) (e : M ≅ M') :
    IsCompletelyFaithfullyFlat I M' := by
  obtain ⟨F, hF, ⟨e'⟩⟩ := h
  exact ⟨F, hF, ⟨(derivedReduction I).mapIso e.symm ≪≫ e'⟩⟩

/-- **Completely flat objects have complete Tor-amplitude `[0, 0]`.** If the derived reduction
of `M` is a flat `A/I`-module in degree zero, then it has Tor amplitude in `[0, 0]`. -/
theorem IsCompletelyFlat.hasCompleteTorAmplitude {M : DerivedCategory (ModuleCat.{u} A)}
    (h : IsCompletelyFlat I M) : HasCompleteTorAmplitude I 0 0 M := by
  obtain ⟨F, hF, ⟨e⟩⟩ := h
  exact (torAmplitude _ 0 0).prop_of_iso e.symm (torAmplitude_singleFunctor_obj_of_flat F 0)

end TauCeti.DerivedDeRham

/-! ### Flat modules -/

namespace ModuleCat

open TauCeti TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {I : Ideal A}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ I))]

/-- **Flat modules are completely flat.** A flat `A`-module placed in degree zero is
`I`-completely flat for every ideal `I`. -/
theorem isCompletelyFlat_single (M : ModuleCat.{u} A) [Module.Flat A M] :
    IsCompletelyFlat I ((singleFunctor _ 0).obj M) :=
  ⟨_, inferInstance, ⟨RingHom.derivedExtendScalarsSingleIso _ M 0⟩⟩

/-- **Faithfully flat modules are completely faithfully flat.** A faithfully flat `A`-module
placed in degree zero is `I`-completely faithfully flat for every ideal `I`. -/
theorem isCompletelyFaithfullyFlat_single (M : ModuleCat.{u} A) [Module.FaithfullyFlat A M] :
    IsCompletelyFaithfullyFlat I ((singleFunctor _ 0).obj M) :=
  ⟨_, inferInstance, ⟨RingHom.derivedExtendScalarsSingleIso _ M 0⟩⟩

end ModuleCat
