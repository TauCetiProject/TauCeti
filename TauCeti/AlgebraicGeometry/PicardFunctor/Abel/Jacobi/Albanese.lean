/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.Curves.Picard.Albanese
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Jacobi.Morphism

/-!
# The Abel–Jacobi morphism after extension of the field

The pullback of the normalized Abel–Jacobi morphism has the Albanese property over the
larger field. This characterizes the Jacobian base change isomorphism as the unique
comparison carrying one normalized Abel–Jacobi morphism to the other.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 _)

private theorem comp_abelJacobi_jacobian_toOver :
    abelJacobi f hx₀ (jacobianRepresentableBy f) ≫ eqToHom (jacobian_toOver f) =
      abelJacobi f hx₀ (picardComponentZeroRepresentableBy f) := by
  apply (picardComponentZeroRepresentableBy f).homEquiv.injective
  rw [← jacobianRepresentableBy_homEquiv, homEquiv_abelJacobi, homEquiv_abelJacobi]

/-- The normalized Abel–Jacobi morphism into the Jacobian has the Albanese property. -/
theorem isAlbanese_abelJacobi_jacobian :
    AbelianVariety.IsAlbanese (basePoint hx₀ (𝟙_ (Over (Spec (.of k)))))
      (abelJacobi f hx₀ (jacobianRepresentableBy f)) :=
  -- The structure map of the chosen `Over` instance is `f`.
  @isAlbanese_abelJacobi k _ X ⟨f⟩ ‹IsProper f› ‹SmoothOfRelativeDimension 1 f›
    ‹GeometricallyConnected f› x₀ hx₀ _ (jacobianRepresentableBy f)
    (jacobianRepresentableBy_homEquiv_mul f)

variable (K : Type u) [Field K] [Algebra k K]

local notation "g" => Spec.algebraMap k K
local notation "fK" => pullback.fst g f
local notation "hK" => baseChangeSection_fst f x₀ hx₀ (Over.mk g)

/-- The pullback of the normalized Abel–Jacobi morphism into the base-changed Jacobian. -/
def abelJacobiBaseChange : Over.mk fK ⟶ ((jacobian f).baseChange K).toOver :=
  (AbelianVariety.baseChangePointMulEquiv (jacobian f) K (Over.mk fK)).symm
    (baseChangePointToBase f g (𝟙 _) ≫ abelJacobi f hx₀ (jacobianRepresentableBy f))

/-- On points over the larger field, the base-changed Abel–Jacobi map agrees with the
original map on the same point regarded over the original field. -/
theorem baseChangePointMulEquiv_comp_abelJacobiBaseChange {T : Over (Spec (.of K))}
    (x : T ⟶ Over.mk fK) :
    AbelianVariety.baseChangePointMulEquiv (jacobian f) K T
      (x ≫ abelJacobiBaseChange f hx₀ K) =
      baseChangePointToBase f g x ≫ abelJacobi f hx₀ (jacobianRepresentableBy f) := by
  rw [AbelianVariety.baseChangePointMulEquiv_naturality_left, abelJacobiBaseChange,
    MulEquiv.apply_symm_apply, comp_baseChangePointToBase_assoc, Category.comp_id]

/-- The canonical Jacobian comparison carries the normalized Abel–Jacobi morphism of the
base-changed curve to the pullback of the original Abel–Jacobi morphism. -/
theorem abelJacobi_comp_jacobianBaseChangeIso_hom :
    abelJacobi fK hK (jacobianRepresentableBy fK) ≫
      AbelianVariety.Hom.toOverHom (jacobianBaseChangeIso f K).hom =
      abelJacobiBaseChange f hx₀ K := by
  rw [← AbelianVariety.isoToOver_hom, isoToOver_jacobianBaseChangeIso]
  simp only [Iso.trans_hom, eqToIso.hom, ← Category.assoc]
  rw [comp_abelJacobi_jacobian_toOver, abelJacobi_comp_baseChangeIso_hom]
  simp only [Category.assoc, eqToIso_map, eqToIso.hom, abelJacobiBaseChange,
    AbelianVariety.baseChangePointMulEquiv_symm_apply, Adjunction.homEquiv_naturality_right,
    Equiv.trans_apply, baseChangePointEquiv_apply]
  rw [← comp_abelJacobi_jacobian_toOver f hx₀]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- The pullback of the normalized Abel–Jacobi morphism has the Albanese property for the
base-changed curve with its base-changed point. -/
theorem isAlbanese_abelJacobiBaseChange :
    AbelianVariety.IsAlbanese (basePoint hK (𝟙_ (Over (Spec (.of K)))))
      (abelJacobiBaseChange f hx₀ K) := by
  rw [← abelJacobi_comp_jacobianBaseChangeIso_hom]
  exact (isAlbanese_abelJacobi_jacobian fK hK).of_iso (jacobianBaseChangeIso f K)

/-- On every test scheme, the pulled-back base point maps to the identity of the
base-changed Jacobian. -/
-- Apply this before simp rewrites the structure map of the pulled-back base point.
@[simp↓]
theorem basePoint_comp_abelJacobiBaseChange (T : Over (Spec (.of K))) :
    basePoint hK T ≫ abelJacobiBaseChange f hx₀ K =
      toUnit T ≫ η[((jacobian f).baseChange K).toOver] := by
  rw [← comp_basePoint hK (toUnit T), Category.assoc,
    (isAlbanese_abelJacobiBaseChange f hx₀ K).comp_eq_one]

/-- The Picard comparison is the canonical Albanese comparison. -/
theorem jacobianBaseChangeIso_eq_uniqueUpToIso :
    jacobianBaseChangeIso f K = (isAlbanese_abelJacobi_jacobian fK hK).uniqueUpToIso
      (isAlbanese_abelJacobiBaseChange f hx₀ K) := by
  apply Iso.ext
  exact (isAlbanese_abelJacobi_jacobian fK hK).eq_uniqueUpToIso_hom
    (isAlbanese_abelJacobiBaseChange f hx₀ K) (abelJacobi_comp_jacobianBaseChangeIso_hom f hx₀ K)

end

end TauCeti.AlgebraicGeometry
