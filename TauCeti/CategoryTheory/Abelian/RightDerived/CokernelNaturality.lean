/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Naturality of the cokernel presentation of the first right derived functor

For a left exact functor, the cokernel presentation of its first right derived functor
commutes with maps between short exact sequences with injective middle terms.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
  [Injective S.X₂] [Injective T.X₂] (φ : S ⟶ T)
  (R : InjectiveResolution S.X₃) (Q : InjectiveResolution T.X₃)

/-- A comparison between the extended injective resolutions, using the prescribed map of
middle terms and the comparison of resolutions on the quotients in positive degrees. -/
private noncomputable def compareExtended :
    (R.ofShortExact hS).cocomplex ⟶ (Q.ofShortExact hT).cocomplex where
  f
    | 0 => φ.τ₂
    | n + 1 => (InjectiveResolution.desc φ.τ₃ Q R).f n
  comm' i j hij := by
    have hj : j = i + 1 := Eq.symm hij
    subst j
    cases i with
    | zero =>
      change φ.τ₂ ≫ T.g ≫ Q.ι₀ = (S.g ≫ R.ι₀) ≫ (InjectiveResolution.desc φ.τ₃ Q R).f 0
      rw [← Category.assoc, φ.comm₂₃, Category.assoc, Category.assoc,
        ← R.ι_f_zero, InjectiveResolution.desc_commutes_zero, Q.ι_f_zero]
    | succ n => exact (InjectiveResolution.desc φ.τ₃ Q R).comm n (n + 1)

variable [HasInjectiveResolutions C] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

/-- The inverse of the cokernel presentation of `R¹ G` is natural in a map between short exact
sequences with injective middle terms. -/
@[reassoc]
theorem rightDerivedOneIsoCokernel_inv_naturality :
    cokernel.map (G.map S.g) (G.map T.g) (G.map φ.τ₂) (G.map φ.τ₃)
        (by rw [← G.map_comp, φ.comm₂₃, G.map_comp]) ≫
      (G.rightDerivedOneIsoCokernel hT).inv =
        (G.rightDerivedOneIsoCokernel hS).inv ≫ (G.rightDerived 1).map φ.τ₁ := by
  let R := injectiveResolution S.X₃
  let Q := injectiveResolution T.X₃
  let ψ := compareExtended hS hT φ R Q
  have hψ : (R.ofShortExact hS).ι.f 0 ≫ ψ.f 0 =
      φ.τ₁ ≫ (Q.ofShortExact hT).ι.f 0 := by
    rw [(R.ofShortExact hS).ι_f_zero, (Q.ofShortExact hT).ι_f_zero,
      R.ofShortExact_ι₀, Q.ofShortExact_ι₀]
    exact φ.comm₁₂.symm
  rw [← cancel_epi (cokernel.π (G.map S.g)), cokernel.map, cokernel.π_desc_assoc,
    Category.assoc, G.π_rightDerivedOneIsoCokernel_inv_assoc hS,
    G.π_rightDerivedOneIsoCokernel_inv hT]
  -- The degree-one objects of the extended resolutions unfold to degree zero in their tails.
  erw [(R.ofShortExact hS).isoRightDerivedObj_inv_naturality φ.τ₁ _ ψ hψ G 1]
  erw [Functor.comp_map, homologyπ_naturality_assoc, liftCycles_comp_cyclesMap_assoc]
  -- Both maps into the target cycles have the same composite with the cycle inclusion.
  simp only [← Category.assoc]
  apply congrArg (· ≫ _)
  apply congrArg (· ≫ _)
  erw [← cancel_mono (((G.mapHomologicalComplex _).obj (Q.ofShortExact hT).cocomplex).iCycles 1),
    Category.assoc, liftCycles_i, liftCycles_i]
  -- The degree-one component of the extended comparison is the degree-zero tail comparison.
  change G.map φ.τ₃ ≫ G.map Q.ι₀ =
    G.map R.ι₀ ≫ G.map ((InjectiveResolution.desc φ.τ₃ Q R).f 0)
  rw [← G.map_comp, ← G.map_comp, ← R.ι_f_zero, InjectiveResolution.desc_commutes_zero,
    Q.ι_f_zero]

end CategoryTheory.Functor
