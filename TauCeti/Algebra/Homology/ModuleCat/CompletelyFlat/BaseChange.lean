/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalarsComp
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Completion
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.ExtendScalars

/-!
# Complete flatness under completion and base change

Let `I` be an ideal of a commutative ring `A` and `M` an object of `D(A)`.

If `I` is finitely generated, the unit `M ⟶ Λ_I M` of the derived `I`-completion induces an
isomorphism on derived reductions `M ⊗^L_A A/I ≅ Λ_I M ⊗^L_A A/I`
(`TauCeti.isIso_derivedExtendScalars_map_derivedCompletionUnit_app`): derived reduction is left
adjoint to restriction of scalars along `A → A/I`, and restrictions of scalars are derived
`I`-complete, since `I` kills their cohomology. So `Λ_I M` is `I`-completely flat exactly when `M`
is, and likewise for complete faithful flatness and complete Tor-amplitude. In particular the
derived `I`-completion of a flat module is `I`-completely flat.

For a homomorphism `f : A →+* B` and an ideal `J` of `B` containing the image of `I`, the derived
extension of scalars `M ⊗^L_A B` of an `I`-completely (faithfully) flat object is `J`-completely
(faithfully) flat, since its derived reduction is
`(M ⊗^L_A A/I) ⊗^L_(A/I) B/J`. When `J` is finitely generated the same follows for the derived
`J`-completion of `M ⊗^L_A B`.

## Main results

* `TauCeti.DerivedDeRham.isCompletelyFlat_derivedCompletion_iff`,
  `TauCeti.DerivedDeRham.isCompletelyFaithfullyFlat_derivedCompletion_iff`,
  `TauCeti.DerivedDeRham.hasCompleteTorAmplitude_derivedCompletion_iff`: the predicates do not
  change under derived `I`-completion.
* `TauCeti.DerivedDeRham.IsCompletelyFlat.derivedExtendScalars`,
  `TauCeti.DerivedDeRham.IsCompletelyFaithfullyFlat.derivedExtendScalars`: stability under derived
  base change.
* `TauCeti.DerivedDeRham.IsCompletelyFlat.derivedCompletion_derivedExtendScalars`,
  `TauCeti.DerivedDeRham.IsCompletelyFaithfullyFlat.derivedCompletion_derivedExtendScalars`:
  stability under derived base change followed by completion.
* `ModuleCat.isCompletelyFlat_derivedCompletion_single`,
  `ModuleCat.isCompletelyFaithfullyFlat_derivedCompletion_single`: the derived completion of a
  (faithfully) flat module is completely (faithfully) flat.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Topological Hochschild homology and integral `p`-adic
  Hodge theory*, Publ. Math. IHÉS 129 (2019), Lemmas 4.4 and 4.5.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §1.2.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory

universe w w' w₁ w₂ u

namespace TauCeti

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

namespace DerivedDeRham

/-! ### Derived completion -/

section Completion

variable [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ I))] (hI : I.FG)
  (M : DerivedCategory (ModuleCat.{u} A))

/-- The unit of the derived `I`-completion induces an isomorphism on derived reductions. -/
def derivedReductionCompletionIso :
    (derivedReduction.{w, w'} I).obj M ≅
      (derivedReduction.{w, w'} I).obj ((derivedCompletion I hI).obj M) :=
  have := isIso_derivedExtendScalars_map_derivedCompletionUnit_app (Ideal.Quotient.mk I) hI
    (k := 1) (by rw [pow_one, Ideal.mk_ker]) M
  asIso ((derivedReduction.{w, w'} I).map ((derivedCompletionUnit I hI).app M))

@[simp]
lemma derivedReductionCompletionIso_hom :
    (derivedReductionCompletionIso.{w, w'} hI M).hom =
      (derivedReduction.{w, w'} I).map ((derivedCompletionUnit I hI).app M) := (rfl)

variable {M}

/-- **Complete flatness does not change under derived completion.** -/
theorem isCompletelyFlat_derivedCompletion_iff :
    IsCompletelyFlat I ((derivedCompletion I hI).obj M) ↔ IsCompletelyFlat I M := by
  rw [isCompletelyFlat_iff, isCompletelyFlat_iff]
  let e := derivedReductionCompletionIso hI M
  exact exists_congr fun F ↦ and_congr_right' ⟨fun ⟨e'⟩ ↦ ⟨e ≪≫ e'⟩, fun ⟨e'⟩ ↦ ⟨e.symm ≪≫ e'⟩⟩

/-- **Complete faithful flatness does not change under derived completion.** -/
theorem isCompletelyFaithfullyFlat_derivedCompletion_iff :
    IsCompletelyFaithfullyFlat I ((derivedCompletion I hI).obj M) ↔
      IsCompletelyFaithfullyFlat I M := by
  rw [isCompletelyFaithfullyFlat_iff, isCompletelyFaithfullyFlat_iff]
  let e := derivedReductionCompletionIso hI M
  exact exists_congr fun F ↦ and_congr_right' ⟨fun ⟨e'⟩ ↦ ⟨e ≪≫ e'⟩, fun ⟨e'⟩ ↦ ⟨e.symm ≪≫ e'⟩⟩

/-- **Complete Tor-amplitude does not change under derived completion.** -/
theorem hasCompleteTorAmplitude_derivedCompletion_iff {a b : ℤ} :
    HasCompleteTorAmplitude I a b ((derivedCompletion I hI).obj M) ↔
      HasCompleteTorAmplitude I a b M := by
  rw [hasCompleteTorAmplitude_iff, hasCompleteTorAmplitude_iff]
  exact forall₃_congr fun N n _ ↦ ((homologyFunctor _ n).mapIso
    (((derivedTensor _).mapIso (derivedReductionCompletionIso hI M)).app _)).isZero_iff.symm

end Completion

/-! ### Derived base change -/

section BaseChange

variable (f : A →+* B) {J : Ideal B} (hIJ : I ≤ J.comap f)
  [HasDerivedCategory.{w₁} (ModuleCat.{u} (A ⧸ I))]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} (B ⧸ J))]
  {M : DerivedCategory (ModuleCat.{u} A)}

/-- The derived reduction modulo `J` of the derived extension of scalars of `M` along `f : A →+* B`
is the derived extension of scalars along `A/I → B/J` of the derived reduction of `M` modulo
`I`. -/
def derivedReductionExtendScalarsIso (M : DerivedCategory (ModuleCat.{u} A)) :
    (derivedReduction.{w', w₂} J).obj ((derivedExtendScalars.{u, w, w'} f).obj M) ≅
      (derivedExtendScalars.{u, w₁, w₂} (Ideal.quotientMap J f hIJ)).obj
        ((derivedReduction.{w, w₁} I).obj M) :=
  ((derivedExtendScalarsComp f (Ideal.Quotient.mk J)).symm ≪≫
    eqToIso (congrArg (fun φ ↦ TauCeti.derivedExtendScalars.{u, w, w₂} φ)
      (Ideal.quotientMap_comp_mk hIJ).symm) ≪≫
    derivedExtendScalarsComp (Ideal.Quotient.mk I) (Ideal.quotientMap J f hIJ)).app M

/-- The forward map of `derivedReductionExtendScalarsIso`, through the transitivity isomorphisms
of derived extension of scalars along `A → B → B/J` and `A → A/I → B/J`. -/
@[simp]
lemma derivedReductionExtendScalarsIso_hom (M : DerivedCategory (ModuleCat.{u} A)) :
    (derivedReductionExtendScalarsIso.{w, w', w₁, w₂} f hIJ M).hom =
      (derivedExtendScalarsComp f (Ideal.Quotient.mk J)).inv.app M ≫
        eqToHom (congrArg (fun φ ↦ (TauCeti.derivedExtendScalars.{u, w, w₂} φ).obj M)
          (Ideal.quotientMap_comp_mk hIJ).symm) ≫
        (derivedExtendScalarsComp (Ideal.Quotient.mk I) (Ideal.quotientMap J f hIJ)).hom.app M := by
  simp [derivedReductionExtendScalarsIso, eqToHom_app]

include hIJ in
/-- **Derived base change preserves complete flatness.** If `M` is `I`-completely flat and `J`
contains the image of `I` under `f : A →+* B`, then `M ⊗^L_A B` is `J`-completely flat. -/
theorem IsCompletelyFlat.derivedExtendScalars (h : IsCompletelyFlat.{w, w₁} I M) :
    IsCompletelyFlat.{w', w₂} J ((derivedExtendScalars.{u, w, w'} f).obj M) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := isCompletelyFlat_iff.1 h
  exact isCompletelyFlat_iff.2 ⟨_, ModuleCat.flat_extendScalars (Ideal.quotientMap J f hIJ) F,
    ⟨derivedReductionExtendScalarsIso f hIJ M ≪≫ (TauCeti.derivedExtendScalars _).mapIso e ≪≫
      RingHom.derivedExtendScalarsSingleIso _ F 0⟩⟩

include hIJ in
/-- **Derived base change preserves complete faithful flatness.** If `M` is `I`-completely
faithfully flat and `J` contains the image of `I` under `f : A →+* B`, then `M ⊗^L_A B` is
`J`-completely faithfully flat. -/
theorem IsCompletelyFaithfullyFlat.derivedExtendScalars
    (h : IsCompletelyFaithfullyFlat.{w, w₁} I M) :
    IsCompletelyFaithfullyFlat.{w', w₂} J ((derivedExtendScalars.{u, w, w'} f).obj M) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := isCompletelyFaithfullyFlat_iff.1 h
  exact isCompletelyFaithfullyFlat_iff.2 ⟨_,
    ModuleCat.faithfullyFlat_extendScalars (Ideal.quotientMap J f hIJ) F,
    ⟨derivedReductionExtendScalarsIso f hIJ M ≪≫ (TauCeti.derivedExtendScalars _).mapIso e ≪≫
      RingHom.derivedExtendScalarsSingleIso _ F 0⟩⟩

include hIJ in
/-- **Completed derived base change preserves complete flatness.** If `M` is `I`-completely flat and
the finitely generated ideal `J` contains the image of `I` under `f : A →+* B`, then the derived
`J`-completion of `M ⊗^L_A B` is `J`-completely flat. -/
theorem IsCompletelyFlat.derivedCompletion_derivedExtendScalars (hJ : J.FG)
    (h : IsCompletelyFlat.{w, w₁} I M) :
    IsCompletelyFlat.{w', w₂} J
      ((derivedCompletion J hJ).obj ((TauCeti.derivedExtendScalars.{u, w, w'} f).obj M)) :=
  (isCompletelyFlat_derivedCompletion_iff hJ).2 (h.derivedExtendScalars f hIJ)

include hIJ in
/-- **Completed derived base change preserves complete faithful flatness.** If `M` is `I`-completely
faithfully flat and the finitely generated ideal `J` contains the image of `I` under `f : A →+* B`,
then the derived `J`-completion of `M ⊗^L_A B` is `J`-completely faithfully flat. -/
theorem IsCompletelyFaithfullyFlat.derivedCompletion_derivedExtendScalars (hJ : J.FG)
    (h : IsCompletelyFaithfullyFlat.{w, w₁} I M) :
    IsCompletelyFaithfullyFlat.{w', w₂} J
      ((derivedCompletion J hJ).obj ((TauCeti.derivedExtendScalars.{u, w, w'} f).obj M)) :=
  (isCompletelyFaithfullyFlat_derivedCompletion_iff hJ).2 (h.derivedExtendScalars f hIJ)

end BaseChange

end DerivedDeRham

end TauCeti

namespace ModuleCat

open TauCeti TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {I : Ideal A} (hI : I.FG)
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ I))]

/-- **The derived completion of a flat module is completely flat.** -/
theorem isCompletelyFlat_derivedCompletion_single (M : ModuleCat.{u} A) [Module.Flat A M] :
    IsCompletelyFlat I ((derivedCompletion I hI).obj ((singleFunctor _ 0).obj M)) :=
  (isCompletelyFlat_derivedCompletion_iff hI).2 (isCompletelyFlat_single M)

/-- **The derived completion of a faithfully flat module is completely faithfully flat.** -/
theorem isCompletelyFaithfullyFlat_derivedCompletion_single (M : ModuleCat.{u} A)
    [Module.FaithfullyFlat A M] :
    IsCompletelyFaithfullyFlat I ((derivedCompletion I hI).obj ((singleFunctor _ 0).obj M)) :=
  (isCompletelyFaithfullyFlat_derivedCompletion_iff hI).2 (isCompletelyFaithfullyFlat_single M)

end ModuleCat
