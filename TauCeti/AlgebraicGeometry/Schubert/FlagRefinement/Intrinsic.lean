/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Gap
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.BaseChange
import TauCeti.Algebra.Algebra.Tower

/-!
# Refinements of a flag in a module on an affine chart

A flag `F` in an `A`-module `M` determines a section of its flag scheme via
`F.baseChange A`. Suppose two kernels `U ≤ V` in `M` bound a gap in this section.
`Gap.intrinsicEquiv` describes the refinements of `F` by flags in the quotient
`V / U` formed inside `M`. The flag scheme of this quotient is the pullback of
the forgetful morphism along the section (`Gap.intrinsicFamilyEquiv`).

For example, retaining a line and a hyperplane in rank five leaves a rank-three
quotient. The two intermediate kernels of coranks three and two correspond to a
flag of quotient ranks two and one in that quotient.
-/

public section

open CategoryTheory AlgebraicGeometry Module.Grassmannian
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.FlagRefinement.Gap

noncomputable section

universe u v

variable {n m k a d : ℕ} {q : Fin n → ℕ} {e : Fin m → Fin n}
  {t : Fin k → Fin n} {r : Fin k → ℕ}

section Points

variable {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
  {F : GrassmannianFlag A M (q ∘ e)} {U : G(a + d, M; A)} {V : G(d, M; A)}
  (g : Gap (F.baseChange A) t (U.baseChange A) (V.baseChange A) r)
  (B : Type u) [CommRing B] [Algebra A B]

include g in
/-- The bounds of the gap are nested in the original module. -/
theorem intrinsic_le : U.toSubmodule ≤ V.toSubmodule := by
  have h := (LinearEquiv.toSubmodule_grassmannianCongr_le_iff
    (TensorProduct.lid A M) _ _).mpr g.le
  simpa only [grassmannianCongr_lid_baseChange] using h

/-- Flags in the intrinsic quotient `V / U` classify refinements over every test algebra. -/
def intrinsicEquiv :
    GrassmannianFlag B (B ⊗[A] flagIntervalModule U V g.intrinsic_le) r ≃
      Refinements (F.baseChange A) B := by
  refine (flagIntervalFlagEquiv U V g.intrinsic_le r B).trans
    ((Equiv.subtypeEquivRight ?_).trans (g.fillEquiv B))
  intro W
  simp only [map_baseChange]

/-- At a retained index the original quotient is extended directly to `B`. -/
@[simp]
theorem intrinsicEquiv_apply_val_retained
    (S : GrassmannianFlag B (B ⊗[A] flagIntervalModule U V g.intrinsic_le) r) (j : Fin m) :
    (g.intrinsicEquiv B S).val.val (e j) = (F.val j).baseChange B := by
  rw [(g.intrinsicEquiv B S).property, GrassmannianFlag.baseChange_val, map_baseChange]

/-- At an inserted index the kernel is the image of the corresponding quotient
step under the interval correspondence. -/
@[simp]
theorem toSubmodule_intrinsicEquiv_apply_val_inserted
    (S : GrassmannianFlag B (B ⊗[A] flagIntervalModule U V g.intrinsic_le) r) (i : Fin k) :
    ((g.intrinsicEquiv B S).val.val (t i)).toSubmodule =
      (flagIntervalEquiv U V g.intrinsic_le (r i) B (S.val i)).val.toSubmodule := by
  simp only [intrinsicEquiv, Equiv.trans_apply, toSubmodule_fillEquiv_apply_val_inserted,
    Equiv.subtypeEquivRight_apply, flagIntervalFlagEquiv_apply_val]

/-- The inverse projects each inserted step to the interval quotient. -/
@[simp]
theorem intrinsicEquiv_symm_apply_val (Z : Refinements (F.baseChange A) B) (i : Fin k) :
    ((g.intrinsicEquiv B).symm Z).val i =
      (flagIntervalEquiv U V g.intrinsic_le (r i) B).symm
        ⟨((g.fillEquiv B).symm Z).val.val i, by
          simpa only [map_baseChange] using ((g.fillEquiv B).symm Z).property i⟩ := by
  simp only [intrinsicEquiv, Equiv.symm_trans_apply, flagIntervalFlagEquiv_symm_apply_val,
    Equiv.subtypeEquivRight_symm_apply]

/-- Filling the gap in an intrinsic flag commutes with maps of test algebras. -/
theorem intrinsicEquiv_apply_val_eq_map {C : Type u} [CommRing C] [Algebra A C]
    (φ : B →ₐ[A] C)
    (S : GrassmannianFlag B (B ⊗[A] flagIntervalModule U V g.intrinsic_le) r)
    (S' : GrassmannianFlag C (C ⊗[A] flagIntervalModule U V g.intrinsic_le) r)
    (hS : ∀ i, S'.val i = map φ (S.val i)) (i : Fin n) :
    (g.intrinsicEquiv C S').val.val i = map φ ((g.intrinsicEquiv B S).val.val i) := by
  simp only [intrinsicEquiv, Equiv.trans_apply]
  rw [← AlgHom.restrictScalars_self φ]
  refine g.fillEquiv_apply_val_eq_map B φ _ _ (fun j ↦ ?_) i
  simp only [AlgHom.restrictScalars_self, Equiv.subtypeEquivRight_apply]
  exact (flagIntervalFlagEquiv_apply_val_eq_map_iff U V g.intrinsic_le r φ S S' j).mpr (hS j)

end Points

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
  {F : GrassmannianFlag A M (q ∘ e)} {U : G(a + d, M; A)} {V : G(d, M; A)}
  (g : Gap (F.baseChange A) t (U.baseChange A) (V.baseChange A) r)

/-- The flag scheme of the intrinsic quotient represents refinements of the section
classified by `F`. Its universal lift is Cartesian by `AffineLiftEquiv.isPullback_lift`. -/
def intrinsicFamilyEquiv :
    AffineLiftEquiv (flagScheme A (flagIntervalModule U V g.intrinsic_le) r)
      (flagSchemeForget A M q g.left_strictMono.monotone).left
      (flagSchemeHomEquiv.symm (F.baseChange A)).left := by
  -- flagFamilyEquiv asks for two algebra structures on each test ring, one for each
  -- level of the tower A → A → B. Restriction along the identity identifies them.
  have self (B : Type u) [CommRing B] [b : Algebra A B] :
      Algebra.restrictScalars A A B = b := Algebra.restrictScalars_eq
  have same {B : Type u} [CommRing B] (b b' : Algebra A B)
      (h : @IsScalarTower A A B _ b.toSMul b'.toSMul) : b = b' :=
    (@self B _ b).symm.trans (@Algebra.restrictScalars_eq A A B _ _ _ _ b b' h)
  refine flagFamilyEquiv g.left_strictMono.monotone (F.baseChange A) r
    (fun B _ b b' h ↦ by
      cases same b b' h
      exact g.intrinsicEquiv B) ?_
  intro B C _ b b' hb _ c c' hc
  cases same b b' hb
  cases same c c' hc
  intro φ S S' hS i
  rw [AlgHom.restrictScalars_self]
  exact g.intrinsicEquiv_apply_val_eq_map B φ S S' hS i

/-- Over a test algebra the intrinsic classification sends each affine flag point
to the lift classified by its refinement. -/
@[simp]
theorem intrinsicFamilyEquiv_equiv (B : Type u) [CommRing B] [Algebra A B] :
    g.intrinsicFamilyEquiv.equiv B = flagSchemeHomEquiv.trans
      ((g.intrinsicEquiv B).trans
        (refinementsEquiv g.left_strictMono.monotone (F.baseChange A) B).symm) := by
  -- Both algebra structures are the given one, so the equality transport is trivial.
  rw [intrinsicFamilyEquiv, flagFamilyEquiv_equiv]

/-- The intrinsic lift followed by the target structure map is the source structure map. -/
@[reassoc (attr := simp)]
theorem intrinsicFamilyEquiv_lift_toSpec :
    g.intrinsicFamilyEquiv.lift ≫ (flagScheme A M q).hom =
      (flagScheme A (flagIntervalModule U V g.intrinsic_le) r).hom := by
  simpa only [Over.w, Over.mk_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id,
    Spec.map_id, Category.comp_id] using
      g.intrinsicFamilyEquiv.lift_comp_assoc (flagScheme A M (q ∘ e)).hom

end
end TauCeti.AlgebraicGeometry.FlagRefinement.Gap
