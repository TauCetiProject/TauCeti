/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Coordinates
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Homogeneous coefficients of the Rees module sheaf

The affine decompositions of the direct image of the Rees module sheaf agree under
restriction. Thus each coefficient defines a morphism to the original module on the
whole scheme, and projection onto each degree gives orthogonal idempotents.
The coefficient map’s image on affine sections is the corresponding ideal power acting
on sections, as required for the graded cohomology argument in formal functions
(Stacks Project, Lemma 30.20.1, Tag 02O8).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) [M.IsQuasicoherent]
  {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)

local notation "P" => Functor.obj (Modules.pushforward (reesSpecToBase I)) (reesModuleSheaf I M)

private def coeffLinearMap (n : ℕ) :
    Γ(P, U) →ₗ[Γ(X, U)] Γ(M, U) :=
  letI : Module Γ(X, U) Γ(I.reesModuleSheaf M, I.reesSpecToBase ⁻¹ᵁ U) :=
    inferInstanceAs (Module Γ(X, U) Γ(P, U))
  let A := fun i : ℕ ↦ I.ideal ⟨U, hU⟩ ^ i • (⊤ : Submodule Γ(X, U) Γ(M, U))
  (A n).subtype ∘ₗ DirectSum.component Γ(X, U) ℕ (fun i ↦ ↥(A i)) n ∘ₗ
    (I.reesModuleSheafSectionsEquiv M hU).toLinearMap

private theorem coeffLinearMap_apply (n : ℕ) (s : Γ(P, U)) :
    I.coeffLinearMap M hU n s = (I.reesModuleSheafSectionsEquiv M hU s n : Γ(M, U)) := by
  rw [coeffLinearMap, LinearMap.comp_apply, Submodule.subtype_apply]
  -- The inner composite takes preimage sections, definitionally Γ(P, U).
  rewrite (transparency := default) [LinearMap.comp_apply]
  rw [← DirectSum.apply_eq_component]

private theorem coeffLinearMap_naturality (n : ℕ) (j : V ⟶ U) (s : Γ(P, U)) :
    I.coeffLinearMap M hV n ((P).presheaf.map j.op s) =
      M.presheaf.map j.op (I.coeffLinearMap M hU n s) := by
  rw [coeffLinearMap_apply, coeffLinearMap_apply]
  exact I.reesModuleSheafSectionsEquiv_naturality M hU hV j s n

/-- The degree-`n` coefficient of a section of the direct image of the Rees module sheaf. -/
def reesModuleCoeff (n : ℕ) : P ⟶ M :=
  TauCeti.SheafOfModules.homOfIsBasis X.isBasis_range_affineOpens
    (fun U ↦ I.coeffLinearMap M U.property n)
    (fun {U V} j ↦ I.coeffLinearMap_naturality M V.property U.property n j)

/-- On affine opens the coefficient morphism is projection onto the indicated summand
followed by inclusion. -/
theorem reesModuleCoeff_app (n : ℕ) (s : Γ(P, U)) :
    (I.reesModuleCoeff M n).app U s =
      (I.reesModuleSheafSectionsEquiv M hU s n : Γ(M, U)) :=
  -- Modules.Hom.app U is the underlying sheaf morphism's .val.app (op U) on sections.
  (TauCeti.SheafOfModules.homOfIsBasis_app (M := P) (N := M) X.isBasis_range_affineOpens
    (fun W ↦ I.coeffLinearMap M W.property n)
    (fun {W Z} j ↦ I.coeffLinearMap_naturality M Z.property W.property n j)
    ⟨U, hU⟩ s).trans (I.coeffLinearMap_apply M hU n s)

/-- A homogeneous section of degree `n` has just its given coefficient in that degree. -/
@[simp↓]
theorem reesModuleCoeff_app_symm_lof (n k : ℕ)
    (m : ↥(I.ideal ⟨U, hU⟩ ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)))) :
    (I.reesModuleCoeff M k).app U ((I.reesModuleSheafSectionsEquiv M hU).symm
      (DirectSum.lof Γ(X, U) ℕ
        (fun i ↦ ↥(I.ideal ⟨U, hU⟩ ^ i • (⊤ : Submodule Γ(X, U) Γ(M, U)))) n m)) =
      if k = n then (m : Γ(M, U)) else 0 := by
  -- The inverse equivalence returns sections on the preimage, definitionally Γ(P, U).
  erw [reesModuleCoeff_app I M hU]
  rw [LinearEquiv.apply_symm_apply]
  by_cases h : k = n
  · subst k
    rw [DirectSum.lof_apply, ite_eq_left rfl]
  · simp [DirectSum.lof_eq_of, DirectSum.of_apply, h, Ne.symm h]

/-- The image of the coefficient map on affine sections is the corresponding power
of the ideal acting on sections. -/
theorem range_reesModuleCoeff_appₗ (n : ℕ) :
    LinearMap.range ((I.reesModuleCoeff M n).appₗ U) =
      I.ideal ⟨U, hU⟩ ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)) := by
  let A := fun i : ℕ ↦ I.ideal ⟨U, hU⟩ ^ i • (⊤ : Submodule Γ(X, U) Γ(M, U))
  refine le_antisymm (LinearMap.range_le_iff_comap.mpr ?_) ?_
  · apply top_unique
    intro s _
    rw [Submodule.mem_comap, Modules.Hom.appₗ_apply, reesModuleCoeff_app I M hU]
    exact (I.reesModuleSheafSectionsEquiv M hU s n).property
  · intro m hm
    let a : A n := ⟨m, hm⟩
    let z := DirectSum.lof Γ(X, U) ℕ (fun i ↦ ↥(A i)) n a
    refine ⟨(I.reesModuleSheafSectionsEquiv M hU).symm z, ?_⟩
    -- The witness is a section on the preimage, definitionally a pushforward section.
    erw [Modules.Hom.appₗ_apply]
    exact (I.reesModuleCoeff_app_symm_lof M hU n n a).trans (ite_eq_left rfl)

private def projLinearMap (n : ℕ) : Γ(P, U) →ₗ[Γ(X, U)] Γ(P, U) :=
  letI : Module Γ(X, U) Γ(I.reesModuleSheaf M, I.reesSpecToBase ⁻¹ᵁ U) :=
    inferInstanceAs (Module Γ(X, U) Γ(P, U))
  let A := fun i : ℕ ↦ ↥(I.ideal ⟨U, hU⟩ ^ i • (⊤ : Submodule Γ(X, U) Γ(M, U)))
  let e := I.reesModuleSheafSectionsEquiv M hU
  e.symm.conj (DFinsupp.filterLinearMap Γ(X, U) A (· = n))

private theorem coeff_projLinearMap (n k : ℕ) (s : Γ(P, U)) :
    (I.reesModuleCoeff M k).app U (I.projLinearMap M hU n s) =
      if k = n then (I.reesModuleCoeff M k).app U s else 0 := by
  rw [reesModuleCoeff_app I M hU, reesModuleCoeff_app I M hU]
  let : Module Γ(X, U) Γ(I.reesModuleSheaf M, I.reesSpecToBase ⁻¹ᵁ U) :=
    inferInstanceAs (Module Γ(X, U) Γ(P, U))
  rw [projLinearMap]
  -- Conjugation uses the module structure on preimage sections inherited from Γ(P, U).
  erw [LinearEquiv.conj_apply_apply (I.reesModuleSheafSectionsEquiv M hU).symm]
  rw [LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, DFinsupp.filterLinearMap_apply, DFinsupp.filter_apply]
  rw [apply_ite Subtype.val, Submodule.coe_zero]

/-- Sections on any open are determined by their homogeneous coefficients. -/
theorem reesModuleCoeff_app_ext {s t : Γ(P, U)}
    (h : ∀ k, (I.reesModuleCoeff M k).app U s = (I.reesModuleCoeff M k).app U t) : s = t := by
  refine Modules.sections_ext_of_isAffineOpen (M := P) fun W hW hWU ↦ ?_
  apply (I.reesModuleSheafSectionsEquiv M hW).injective
  refine DFinsupp.ext fun k ↦ Subtype.ext ?_
  have e := congrArg (M.presheaf.map (homOfLE hWU).op) (h k)
  rw [← (I.reesModuleCoeff M k).naturality_apply, ← (I.reesModuleCoeff M k).naturality_apply,
    reesModuleCoeff_app I M hW, reesModuleCoeff_app I M hW] at e
  exact e

private theorem projLinearMap_naturality (n : ℕ) (j : V ⟶ U) (s : Γ(P, U)) :
    I.projLinearMap M hV n ((P).presheaf.map j.op s) =
      (P).presheaf.map j.op (I.projLinearMap M hU n s) := by
  refine I.reesModuleCoeff_app_ext M (fun k ↦ ?_)
  rw [coeff_projLinearMap, (I.reesModuleCoeff M k).naturality_apply,
    (I.reesModuleCoeff M k).naturality_apply, coeff_projLinearMap]
  split <;> simp

/-- Projection onto the homogeneous part of degree `n` in the direct image of the Rees
module sheaf. -/
def reesModuleProj (n : ℕ) : P ⟶ P :=
  TauCeti.SheafOfModules.homOfIsBasis X.isBasis_range_affineOpens
    (fun U ↦ I.projLinearMap M U.property n)
    (fun {U V} j ↦ I.projLinearMap_naturality M V.property U.property n j)

/-- The projections preserve the specified coefficient and kill all others. -/
@[reassoc (attr := simp)]
theorem reesModuleProj_comp_reesModuleCoeff (n k : ℕ) :
    I.reesModuleProj M n ≫ I.reesModuleCoeff M k = if k = n then I.reesModuleCoeff M k else 0 := by
  refine TauCeti.SheafOfModules.hom_ext_of_isBasis X.isBasis_range_affineOpens fun U s ↦ ?_
  -- The basis criterion uses .val.app (op U.val). Both changes express this component
  -- using Modules.Hom.app and its domain of sections on U.val.
  change Γ(P, U.val) at s
  have hp : (I.reesModuleProj M n).app U.val s = I.projLinearMap M U.property n s :=
    TauCeti.SheafOfModules.homOfIsBasis_app (M := P) (N := P) X.isBasis_range_affineOpens
      (fun W ↦ I.projLinearMap M W.property n)
      (fun {W Z} j ↦ I.projLinearMap_naturality M Z.property W.property n j) U s
  change (I.reesModuleProj M n ≫ I.reesModuleCoeff M k).app U.val s =
    (if k = n then I.reesModuleCoeff M k else 0).app U.val s
  rw [Modules.Hom.comp_app_apply, hp]
  refine (I.coeff_projLinearMap M U.property n k s).trans ?_
  split <;> simp only [Modules.Hom.zero_app, AddCommGrpCat.zero_apply]

/-- On any open, projecting onto degree `n` preserves that coefficient and kills the others. -/
@[simp↓]
theorem reesModuleCoeff_app_reesModuleProj_app (n k : ℕ) (s : Γ(P, U)) :
    (I.reesModuleCoeff M k).app U ((I.reesModuleProj M n).app U s) =
      if k = n then (I.reesModuleCoeff M k).app U s else 0 := by
  rw [← Modules.Hom.comp_app_apply, reesModuleProj_comp_reesModuleCoeff]
  split <;> simp only [Modules.Hom.zero_app, AddCommGrpCat.zero_apply]

/-- A morphism into the direct image of the Rees module sheaf is determined by its
homogeneous coefficients. -/
theorem reesModuleCoeff_ext {N : X.Modules} {f g : N ⟶ P}
    (h : ∀ n, f ≫ I.reesModuleCoeff M n = g ≫ I.reesModuleCoeff M n) : f = g :=
  Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    I.reesModuleCoeff_app_ext M fun n ↦ Modules.Hom.app_app_eq_of_comp_eq (U := U) (h n) s

/-- The homogeneous projections are pairwise orthogonal idempotents. -/
@[reassoc (attr := simp)]
theorem reesModuleProj_comp (n k : ℕ) :
    I.reesModuleProj M n ≫ I.reesModuleProj M k = if k = n then I.reesModuleProj M n else 0 := by
  apply I.reesModuleCoeff_ext M
  intro i
  rw [Category.assoc, reesModuleProj_comp_reesModuleCoeff]
  by_cases h : i = k
  · subst i
    split_ifs <;> simp_all
  · simp only [ite_eq_right h, Limits.comp_zero]
    split <;> simp_all

/-- On any open, a second projection preserves a section projected to the same degree
and kills it in every other degree. -/
@[simp↓]
theorem reesModuleProj_app_reesModuleProj_app (n k : ℕ) (s : Γ(P, U)) :
    (I.reesModuleProj M k).app U ((I.reesModuleProj M n).app U s) =
      if k = n then (I.reesModuleProj M n).app U s else 0 := by
  rw [← Modules.Hom.comp_app_apply, reesModuleProj_comp]
  split <;> simp only [Modules.Hom.zero_app, AddCommGrpCat.zero_apply]

end

end AlgebraicGeometry.Scheme.IdealSheafData
