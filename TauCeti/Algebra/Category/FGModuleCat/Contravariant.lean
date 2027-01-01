/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.FGModuleCat.CompositionFactors
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import TauCeti.Algebra.Category.FGModuleCat.Essential
import TauCeti.Algebra.Category.FGModuleCat.Simple
import TauCeti.Algebra.Module.ProjectiveCover.Reciprocity
import TauCeti.CategoryTheory.Simple.Opposite

/-!
# Composition multiplicities under a contravariant equivalence

Let `A` and `B` be Artinian rings. A contravariant equivalence from finitely generated
`A`-modules to finitely generated `B`-modules reverses composition series, so it preserves the
Jordan–Hölder multiplicities. No linearity over a base is used.

For a contravariant autoequivalence `F` fixing two simple modules `S` and `T` up to isomorphism,
`F` carries the projective cover of `T` to the injective envelope of `T`. Weighted Cartan
reciprocity then shows that there are equally many maps, in the sense of length, between the
projective covers of `S` and `T` in the two directions.

## Main results

* `TauCeti.jordanHolderMultiplicity_obj_op`: contravariant equivalences preserve Jordan–Hölder
  multiplicities.
* `TauCeti.IsProjectiveCover.length_linearMap_comm_of_contravariant`: symmetry of Hom lengths
  between projective covers of simple modules fixed by a contravariant autoequivalence.
-/

public section

open CategoryTheory Opposite

namespace TauCeti

universe u u' v v'

variable {A : Type u} [Ring A] [IsArtinianRing A] {B : Type u'} [Ring B] [IsArtinianRing B]

/-- A contravariant equivalence between categories of finitely generated modules over Artinian
rings preserves Jordan–Hölder multiplicities. -/
theorem jordanHolderMultiplicity_obj_op
    (F : (FGModuleCat.{v} A)ᵒᵖ ⥤ FGModuleCat.{v'} B) [F.IsEquivalence]
    (X S : FGModuleCat.{v} A) :
    jordanHolderMultiplicity B (F.obj (op X)) (F.obj (op S)) = jordanHolderMultiplicity A X S := by
  have isSimple (T : FGModuleCat.{v} A) [IsSimpleModule A T] :
      IsSimpleModule B (F.obj (op T)) := by
    have : Simple (op T) :=
      simple_op_iff.mpr ((FGModuleCat.simple_iff_isSimpleModule T).mpr inferInstance)
    exact (FGModuleCat.simple_iff_isSimpleModule _).mp (simple_obj F (op T))
  have hX : IsFiniteLength A X :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  refine IsFiniteLength.rec (motive := fun (M : Type v) _ _ _ ↦ ∀ [Module.Finite A M],
    jordanHolderMultiplicity B (F.obj (op (FGModuleCat.of A M))) (F.obj (op S)) =
      jordanHolderMultiplicity A M S) ?_ ?_ hX
  · intro M _ _ _ _
    have hM : Limits.IsZero (FGModuleCat.of A M) :=
      Limits.IsZero.of_full_of_faithful_of_isZero (ModuleCat.isFG A).ι _
        (ModuleCat.isZero_of_subsingleton (ModuleCat.of A M))
    have := ModuleCat.subsingleton_of_isZero
      ((ModuleCat.isFG B).ι.map_isZero (F.map_isZero hM.op))
    have : Subsingleton (F.obj (op (FGModuleCat.of A M))) := this
    rw [jordanHolderMultiplicity_eq_zero_of_subsingleton,
      jordanHolderMultiplicity_eq_zero_of_subsingleton]
  · intro M _ _ N _ _ ih _
    let C : ShortComplex (FGModuleCat.{v} A) :=
      .mk (FGModuleCat.ofHom N.subtype) (FGModuleCat.ofHom N.mkQ) (by ext; simp)
    have hC : C.ShortExact := by
      rw [← shortExact_map_isFG_ι_iff]
      exact ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ N)
        N.injective_subtype N.mkQ_surjective
    have hF := hC.op.map_of_exact F
    have quotient : jordanHolderMultiplicity B (F.obj (op C.X₃)) (F.obj (op S)) =
        jordanHolderMultiplicity A C.X₃ S := by
      have : IsSimpleModule A C.X₃ := inferInstanceAs (IsSimpleModule A (M ⧸ N))
      have := isSimple C.X₃
      by_cases h : Nonempty (C.X₃ ≃ₗ[A] S)
      · let e : C.X₃ ≅ S := h.some.toFGModuleCatIso
        rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv S h.some,
          jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _
            (FGModuleCat.isoToLinearEquiv (F.mapIso e.symm.op))]
      · rw [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule S
            (not_nonempty_iff.mp h),
          jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule]
        exact ⟨fun e ↦ h ⟨FGModuleCat.isoToLinearEquiv
          (F.preimageIso e.toFGModuleCatIso).symm.unop⟩⟩
    have h₁ := jordanHolderMultiplicity_eq_add_of_shortExact B hF (F.obj (op S))
    have h₂ := jordanHolderMultiplicity_eq_add_of_shortExact A hC S
    exact h₁.trans ((add_comm _ _).trans ((congrArg₂ _ ih quotient).trans h₂.symm))

open scoped ModuleCat.Algebra in
/-- **A duality fixing simple modules makes Hom lengths between projective covers symmetric.**
Let `F` be a contravariant autoequivalence of the finitely generated modules over an Artinian
algebra, with `F S ≅ S` and `F T ≅ T` for simple modules `S` and `T`. If `P` and `Q` are their
projective covers, then `Hom(P, Q)` and `Hom(Q, P)` have the same length over the base. The
functor need not be linear over the base. -/
theorem IsProjectiveCover.length_linearMap_comm_of_contravariant (R : Type*) [CommRing R]
    [Algebra R A] [Small.{v} A] (F : (FGModuleCat.{v} A)ᵒᵖ ⥤ FGModuleCat.{v} A) [F.IsEquivalence]
    {S T P Q : FGModuleCat.{v} A} [IsSimpleModule A S] [IsSimpleModule A T]
    {p : P ⟶ S} {q : Q ⟶ T} (hp : IsProjectiveCover p.hom.hom) (hq : IsProjectiveCover q.hom.hom)
    (a : F.obj (op S) ≅ S) (b : F.obj (op T) ≅ T) :
    Module.length R (P →ₗ[A] Q) = Module.length R (Q →ₗ[A] P) := by
  obtain ⟨hQ, hq'⟩ := isProjectiveCover_iff_projective_and_isEssentialEpi.mp hq
  have : Projective Q := (FGModuleCat.projective_obj_iff Q).mp hQ
  have hqF : IsEssentialMono (F.map q.op) := (F.isEssentialMono_map_iff _).mpr
    (isEssentialMono_op_iff.mpr ((FGModuleCat.isEssentialEpi_hom_iff q).mp hq'))
  have he : IsInjectiveEnvelope (b.inv ≫ F.map q.op).hom.hom := by
    refine (isInjectiveEnvelope_iff_injective_and_isEssentialMono _).mpr
      ⟨(FGModuleCat.injective_obj_iff _).mpr
        ((F.asEquivalence.map_injective_iff _).mpr inferInstance),
        (FGModuleCat.isEssentialMono_hom_iff _).mpr ((isEssentialMono_of_isIso b.inv).comp hqF)⟩
  have hm : jordanHolderMultiplicity A (F.obj (op Q)) S = jordanHolderMultiplicity A Q S :=
    (jordanHolderMultiplicity_congr (FGModuleCat.isoToLinearEquiv a).symm).trans
      (jordanHolderMultiplicity_obj_op F Q S)
  rw [hp.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end,
    hq.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end, ← hm]
  exact hp.jordanHolderMultiplicity_mul_length_end_eq R he

end TauCeti
