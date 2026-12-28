/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Intrinsic
public import TauCeti.RingTheory.Grassmannian.Interval.BaseChange

/-!
# Refinements under change of affine chart

Let `f : M → N` exhibit `N` as the base change of an `A`-module `M` to an `A`-algebra `B`.
Suppose `f` carries the retained kernels and the bounds `U ≤ V` of a gap into the
corresponding kernels in `N`, with the same quotient ranks. This gives a gap in
`N` with bounds `U' ≤ V'` (`Gap.baseChange_of_span_le`).

A flag in `V' / U'` over any further algebra gives a refinement in the new chart.
Changing charts before or after filling the gap gives the same ambient flag
(`Gap.flagEquiv_intrinsicEquiv_apply_val`). At the inserted steps the kernels correspond
under the change of chart of the interval `V / U → V' / U'`.

The square of universal lifts commutes (`Gap.flagSchemeHom_comp_intrinsicFamilyEquiv_lift`)
and is Cartesian (`Gap.isPullback_flagSchemeHom_intrinsicFamilyEquiv_lift`). In particular,
for restriction of sections of a quasi-coherent sheaf on nested affine opens, the lifts agree
on overlaps. The ring map need not be flat.

Adapted from Richard Eager's unpublished `Grassmannians.Refinement.IntrinsicNaturality`.
Compare Qingyuan Jiang, *Derived Grassmannians and derived Schur functors*,
Corollary 4.34(3) (arXiv:2212.10488v3), for the refinement formula in the derived setting.
-/

public section

open CategoryTheory AlgebraicGeometry Module.Grassmannian
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.FlagRefinement.Gap

universe u v w

variable {n m k a d : ℕ} {q : Fin n → ℕ} {e : Fin m → Fin n}
  {t : Fin k → Fin n} {r : Fin k → ℕ}

section Points

variable {A B : Type u} {M : Type v} {N : Type w} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  {F : GrassmannianFlag A M (q ∘ e)} {U : G(a + d, M; A)} {V : G(d, M; A)}
  (g : Gap (F.baseChange A) t (U.baseChange A) (V.baseChange A) r)
  {F' : GrassmannianFlag B N (q ∘ e)} {U' : G(a + d, N; B)} {V' : G(d, N; B)}
  {f : M →ₗ[A] N} (hs : Function.Surjective (f.liftBaseChange B)) (hf : IsBaseChange B f)
  (hF : ∀ j, Submodule.span B (f '' (F.val j).toSubmodule) ≤ (F'.val j).toSubmodule)
  (hU : Submodule.span B (f '' U.toSubmodule) ≤ U'.toSubmodule)
  (hV : Submodule.span B (f '' V.toSubmodule) ≤ V'.toSubmodule)

include g hs hF hU hV in
/-- If `B ⊗[A] M → N` is surjective and respects the retained kernels and both bounds,
the same indices and quotient ranks specify a gap for the flag in `N`. -/
theorem baseChange_of_span_le :
    Gap (F'.baseChange B) t (U'.baseChange B) (V'.baseChange B) r := by
  -- Test both bounds together by taking inverse images under the surjection over C.
  have bounds (C : Type u) [CommRing C] [Algebra B C] (i : Fin k) (W : Submodule C (C ⊗[B] N)) :
      ((U'.baseChange C).toSubmodule ≤ W ↔
        ∀ j, e j < t i → ((F'.val j).baseChange C).toSubmodule ≤ W) ∧
      (W ≤ (V'.baseChange C).toSubmodule ↔
        ∀ j, t i < e j → W ≤ ((F'.val j).baseChange C).toSubmodule) := by
    let _ : Algebra A C := Algebra.restrictScalars A B C
    have := IsScalarTower.restrictScalars A B C
    let p := (f.liftBaseChange B).baseChange C ∘ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A B C C M).symm.toLinearMap
    have hp : Function.Surjective p := by
      rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
      exact ((f.liftBaseChange B).baseChange_surjective C hs).comp (LinearEquiv.surjective _)
    have hF' (j) := toSubmodule_baseChange_eq_comap_of_span_le hs (hF j) C
    dsimp only [p] at hp
    simpa only [p, GrassmannianFlag.baseChange_val, map_baseChange, hF',
      toSubmodule_baseChange_eq_comap_of_span_le hs hU C,
      toSubmodule_baseChange_eq_comap_of_span_le hs hV C,
      Submodule.comap_le_comap_iff_of_surjective hp] using
      And.intro (g.lower C (Algebra.ofId A C) i (W.comap p))
        (g.upper C (Algebra.ofId A C) i (W.comap p))
  refine ⟨g.toIsShuffle, g.rank_eq, ?_, ?_, ?_⟩
  · rw [toSubmodule_baseChange, toSubmodule_baseChange, toSubmodule_eq_span_of_span_le hs hU]
    exact Submodule.baseChange_mono B
      ((Submodule.span_mono (Set.image_mono g.intrinsic_le)).trans hV)
  · intro C _ _ φ i W
    simpa only [GrassmannianFlag.baseChange_val, map_baseChange] using (bounds C i W).1
  · intro C _ _ φ i W
    simpa only [GrassmannianFlag.baseChange_val, map_baseChange] using (bounds C i W).2

local notation "g'" =>
  baseChange_of_span_le g (And.right (IsBaseChange.liftBaseChange_bijective hf)) hF hU hV
local notation "hq" => isBaseChange_flagIntervalRestrict (intrinsic_le g)
  (intrinsic_le g') hU
  (toSubmodule_eq_span_of_span_le (And.right (IsBaseChange.liftBaseChange_bijective hf)) hV)

/-- Cancelling a change of chart after refining gives the same flag as refining
after cancelling the induced change of chart of the quotient. -/
theorem flagEquiv_intrinsicEquiv_apply_val {C : Type u} [CommRing C]
    [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    (S : GrassmannianFlag C (C ⊗[B] flagIntervalModule U' V' (g').intrinsic_le) r) :
    hf.flagEquiv q C ((g').intrinsicEquiv C S).val =
      (g.intrinsicEquiv C ((hq).flagEquiv r C S)).val := by
  refine GrassmannianFlag.ext fun i ↦ ?_
  rw [IsBaseChange.flagEquiv_apply_coe]
  rcases g.mem_range_or_mem_range i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [intrinsicEquiv_apply_val_retained, intrinsicEquiv_apply_val_retained,
      hf.grassmannianEquiv_baseChange_of_span_le (hF j)]
  · -- Compare kernels so that the transport of the inserted quotient rank disappears.
    have h := hf.grassmannianEquiv_flagIntervalEquiv g.intrinsic_le hU hV (S.val j)
    simpa only [IsBaseChange.toSubmodule_grassmannianEquiv,
      toSubmodule_intrinsicEquiv_apply_val_inserted, IsBaseChange.flagEquiv_apply_coe] using
      congrArg toSubmodule h

end Points

variable {A B M N : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  {F : GrassmannianFlag A M (q ∘ e)} {U : G(a + d, M; A)} {V : G(d, M; A)}
  (g : Gap (F.baseChange A) t (U.baseChange A) (V.baseChange A) r)
  {F' : GrassmannianFlag B N (q ∘ e)} {U' : G(a + d, N; B)} {V' : G(d, N; B)}
  {f : M →ₗ[A] N} (hf : IsBaseChange B f)
  (hF : ∀ j, Submodule.span B (f '' (F.val j).toSubmodule) ≤ (F'.val j).toSubmodule)
  (hU : Submodule.span B (f '' U.toSubmodule) ≤ U'.toSubmodule)
  (hV : Submodule.span B (f '' V.toSubmodule) ≤ V'.toSubmodule)

local notation "g'" =>
  baseChange_of_span_le g (And.right (IsBaseChange.liftBaseChange_bijective hf)) hF hU hV
local notation "hq" => isBaseChange_flagIntervalRestrict (intrinsic_le g)
  (intrinsic_le g') hU
  (toSubmodule_eq_span_of_span_le (And.right (IsBaseChange.liftBaseChange_bijective hf)) hV)

/-- The universal lift filling a gap commutes with the two change-of-chart morphisms. -/
@[reassoc]
theorem flagSchemeHom_comp_intrinsicFamilyEquiv_lift :
    (hq).flagSchemeHom r ≫ g.intrinsicFamilyEquiv.lift =
      (g').intrinsicFamilyEquiv.lift ≫ hf.flagSchemeHom q := by
  apply Scheme.hom_ext_of_forall_spec_over (flagScheme B _ r).hom
  intro C _ _ b hb
  let _ : Algebra A C := Algebra.restrictScalars A B C
  have := IsScalarTower.restrictScalars A B C
  let w : Over.mk (Spec.algebraMap B C) ⟶ flagScheme B _ r := Over.homMk b hb
  obtain ⟨S, hS⟩ := flagSchemeHomEquiv.symm.surjective w
  have hs : (flagSchemeHomEquiv.symm S).left = b := by
    simpa only [w, Over.homMk_left] using congrArg Over.Hom.left hS
  rw [← hs]
  -- Evaluate the two lifts at the classifying points, then compare the refined flags.
  simp [← Category.assoc, g.flagEquiv_intrinsicEquiv_apply_val hf hF hU hV]

/-- The universal lift in the new chart is the pullback of the original lift along
the change of chart of the ambient flag scheme. -/
theorem isPullback_flagSchemeHom_intrinsicFamilyEquiv_lift :
    IsPullback ((hq).flagSchemeHom r) (g').intrinsicFamilyEquiv.lift
      g.intrinsicFamilyEquiv.lift (hf.flagSchemeHom q) := by
  refine IsPullback.of_bot ?_ (g.flagSchemeHom_comp_intrinsicFamilyEquiv_lift hf hF hU hV)
    (hf.isPullback_flagSchemeHom q)
  rw [intrinsicFamilyEquiv_lift_toSpec, intrinsicFamilyEquiv_lift_toSpec]
  exact (hq).isPullback_flagSchemeHom r

end TauCeti.AlgebraicGeometry.FlagRefinement.Gap
