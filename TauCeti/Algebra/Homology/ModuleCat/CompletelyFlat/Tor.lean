/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Tor

/-!
# Complete flatness of modules and of objects of the derived category

Let `I` be an ideal of a commutative ring `A`. An object `M` of `D(A)` is `I`-completely flat
exactly when its derived reduction `M ⊗^L_A A/I` has cohomology only in degree zero, and that
cohomology is flat over `A/I`; likewise for complete faithful flatness.

For an `A`-module `M` placed in degree zero, the cohomology of the derived reduction in degree `-n`
is `Tor_n^A(M, A/I)`, and in degree zero it is `A/I ⊗_A M`. So `M` is `I`-completely flat in `D(A)`
exactly when it is `I`-completely flat as a module: the higher `Tor_n^A(M, A/I)` vanish and
`A/I ⊗_A M` is flat over `A/I`. No flatness of `M` and no finiteness of `I` is assumed.

## Main results

* `TauCeti.DerivedDeRham.isCompletelyFlat_iff_homology`,
  `TauCeti.DerivedDeRham.isCompletelyFaithfullyFlat_iff_homology`: complete (faithful) flatness
  in terms of the cohomology of the derived reduction.
* `ModuleCat.isCompletelyFlat_single_iff`, `ModuleCat.isCompletelyFaithfullyFlat_single_iff`: for a
  module in degree zero, complete (faithful) flatness in `D(A)` is
  `TauCeti.DerivedDeRham.IsCompletelyFlatModule`
  (`TauCeti.DerivedDeRham.IsCompletelyFaithfullyFlatModule`).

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

variable {A : Type u} [CommRing A] {I : Ideal A}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ I))]
  {M : DerivedCategory (ModuleCat.{u} A)}

omit [HasDerivedCategory.{w} (ModuleCat.{u} A)] in
/-- An object `D` of `D(A/I)` is isomorphic to a module in degree zero with a property `P` invariant
under isomorphism exactly when its cohomology is concentrated in degree zero and has `P`. -/
private lemma exists_iso_singleFunctor_iff (P : ObjectProperty (ModuleCat.{u} (A ⧸ I)))
    [P.IsClosedUnderIsomorphisms] (D : DerivedCategory (ModuleCat.{u} (A ⧸ I))) :
    (∃ F, P F ∧ Nonempty (D ≅ (singleFunctor _ 0).obj F)) ↔
      (∀ n : ℤ, n ≠ 0 → IsZero ((homologyFunctor _ n).obj D)) ∧
        P ((homologyFunctor _ 0).obj D) := by
  refine ⟨fun ⟨F, hF, ⟨e⟩⟩ ↦ ⟨fun n hn ↦ ?_, ?_⟩, fun ⟨h, hP⟩ ↦ ⟨_, hP, ?_⟩⟩
  · refine IsZero.of_iso ?_ ((homologyFunctor _ n).mapIso e)
    rcases lt_or_gt_of_ne hn with hn | hn
    · exact isZero_of_isGE _ 0 n hn
    · exact isZero_of_isLE _ 0 n hn
  · exact P.prop_of_iso ((homologyFunctor _ 0).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app F).symm hF
  · have : D.IsGE 0 := (isGE_iff D 0).2 fun n hn ↦ h n hn.ne
    have : D.IsLE 0 := (isLE_iff D 0).2 fun n hn ↦ h n hn.ne'
    exact ⟨isoSingleFunctorHomology D 0⟩

/-- **Complete flatness by cohomology.** An object `M` of `D(A)` is `I`-completely flat exactly when
its derived reduction `M ⊗^L_A A/I` has cohomology only in degree zero, and that cohomology is flat
over `A/I`. -/
theorem isCompletelyFlat_iff_homology :
    IsCompletelyFlat I M ↔
      (∀ n : ℤ, n ≠ 0 → IsZero ((homologyFunctor _ n).obj ((derivedReduction I).obj M))) ∧
        Module.Flat (A ⧸ I) ((homologyFunctor (ModuleCat.{u} (A ⧸ I)) 0).obj
          ((derivedReduction I).obj M)) :=
  let P : ObjectProperty (ModuleCat.{u} (A ⧸ I)) := fun F ↦ Module.Flat (A ⧸ I) F
  have : P.IsClosedUnderIsomorphisms := ⟨fun e (_ : Module.Flat _ _) ↦
    Module.Flat.of_linearEquiv e.symm.toLinearEquiv⟩
  isCompletelyFlat_iff.trans (exists_iso_singleFunctor_iff P _)

/-- **Complete faithful flatness by cohomology.** An object `M` of `D(A)` is `I`-completely
faithfully flat exactly when its derived reduction `M ⊗^L_A A/I` has cohomology only in degree zero,
and that cohomology is faithfully flat over `A/I`. -/
theorem isCompletelyFaithfullyFlat_iff_homology :
    IsCompletelyFaithfullyFlat I M ↔
      (∀ n : ℤ, n ≠ 0 → IsZero ((homologyFunctor _ n).obj ((derivedReduction I).obj M))) ∧
        Module.FaithfullyFlat (A ⧸ I) ((homologyFunctor (ModuleCat.{u} (A ⧸ I)) 0).obj
          ((derivedReduction I).obj M)) :=
  let P : ObjectProperty (ModuleCat.{u} (A ⧸ I)) := fun F ↦ Module.FaithfullyFlat (A ⧸ I) F
  have : P.IsClosedUnderIsomorphisms := ⟨fun e (_ : Module.FaithfullyFlat _ _) ↦
    Module.FaithfullyFlat.of_linearEquiv _ _ e.symm.toLinearEquiv⟩
  isCompletelyFaithfullyFlat_iff.trans (exists_iso_singleFunctor_iff P _)

end TauCeti.DerivedDeRham

namespace ModuleCat

open TauCeti TauCeti.DerivedDeRham

variable {A : Type u} [CommRing A] {I : Ideal A}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ I))]
  (M : ModuleCat.{u} A)

/-- The derived reduction of a module in degree zero is concentrated in degree zero exactly when the
higher `Tor_n^A(M, A/I)` vanish. -/
private lemma forall_isZero_homology_derivedReduction_single_iff :
    (∀ n : ℤ, n ≠ 0 → IsZero ((homologyFunctor _ n).obj
      ((derivedReduction I).obj ((singleFunctor _ 0).obj M)))) ↔
      ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} A) n).obj M).obj (ModuleCat.of A (A ⧸ I))) := by
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · exact (isZero_homology_derivedExtendScalars_single_iff _ M n).1 (h (-n) (by lia))
  · rcases lt_or_gt_of_ne hn with hn | hn
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn.le
      exact (isZero_homology_derivedExtendScalars_single_iff _ M k).2 (h k (by lia))
    · exact isZero_homology_derivedExtendScalars_single _ M hn

/-- The cohomology of the derived reduction of a module in degree zero is `A/I ⊗_A M`. -/
private def homologyZeroDerivedReductionSingleEquiv :
    (homologyFunctor (ModuleCat.{u} (A ⧸ I)) 0).obj
        ((derivedReduction I).obj ((singleFunctor _ 0).obj M)) ≃ₗ[A ⧸ I]
      TensorProduct A (A ⧸ I) M :=
  -- `Ideal.Quotient.mk I` is `algebraMap A (A ⧸ I)` by definition.
  (homologyZeroDerivedExtendScalarsSingleIso (algebraMap A (A ⧸ I)) M ≪≫
    extendScalarsAlgebraMapIso (S := A ⧸ I) M).toLinearEquiv

/-- **The module and derived forms of complete flatness agree.** An `A`-module `M` placed in degree
zero is `I`-completely flat in `D(A)` exactly when it is so as a module: the higher
`Tor_n^A(M, A/I)` vanish and `A/I ⊗_A M` is flat over `A/I`. -/
theorem isCompletelyFlat_single_iff :
    IsCompletelyFlat I ((singleFunctor _ 0).obj M) ↔ IsCompletelyFlatModule A I M := by
  rw [isCompletelyFlat_iff_homology, isCompletelyFlatModule_iff,
    forall_isZero_homology_derivedReduction_single_iff,
    Module.Flat.equiv_iff (homologyZeroDerivedReductionSingleEquiv M)]

/-- **The module and derived forms of complete faithful flatness agree.** An `A`-module `M` placed
in degree zero is `I`-completely faithfully flat in `D(A)` exactly when it is so as a module: the
higher `Tor_n^A(M, A/I)` vanish and `A/I ⊗_A M` is faithfully flat over `A/I`. -/
theorem isCompletelyFaithfullyFlat_single_iff :
    IsCompletelyFaithfullyFlat I ((singleFunctor _ 0).obj M) ↔
      IsCompletelyFaithfullyFlatModule A I M := by
  let e := homologyZeroDerivedReductionSingleEquiv (I := I) M
  rw [isCompletelyFaithfullyFlat_iff_homology, isCompletelyFaithfullyFlatModule_iff,
    isCompletelyFlatModule_iff, forall_isZero_homology_derivedReduction_single_iff]
  refine ⟨fun ⟨h, h'⟩ ↦ ?_, fun ⟨h, h'⟩ ↦ ⟨h.1, Module.FaithfullyFlat.of_linearEquiv _ _ e⟩⟩
  have := Module.FaithfullyFlat.of_linearEquiv _ _ e.symm
  exact ⟨⟨h, this.toFlat⟩, this⟩

end ModuleCat
