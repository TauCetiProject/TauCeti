/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Norm.Finite
public import TauCeti.AlgebraicGeometry.GroupScheme.TranslatedAffineCover.Chart
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineComplement
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Cartier ideals for finite families of translates

Pull back an effective Cartier ideal by translation along a chart, and take its norm along
the finite flat parameter map. The support complement is the translated fibre-containment
open.

Over an algebraically closed field, this supplies a Cartier family whose rational fibre
complements are affine and cover any smooth integral group scheme.

## References

* J. S. Milne, *Abelian Varieties*, Chapter I, §6, Theorem 6.4.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry Scheme.IdealSheafData TopologicalSpace

namespace TauCeti.GroupScheme

universe u

section Norm

variable {S : Scheme.{u}} (G : Over S) {C T : Over S} [MonObj G]
  (i : C ⟶ G) (p : C ⟶ T) [IsFinite p.left] (I : G.left.IdealSheafData)

/-- Pull back an ideal along multiplication by a chart and take its norm along the parameter
map. -/
def translatedNormIdeal : (G ⊗ T).left.IdealSheafData :=
  (I.comap ((G ◁ i) ≫ μ[G]).left).normIdeal (G ◁ p).left

/-- The translated norm ideal is the norm of the pullback of `I` along multiplication by the
chart. -/
theorem translatedNormIdeal_def :
    translatedNormIdeal G i p I = (I.comap ((G ◁ i) ≫ μ[G]).left).normIdeal (G ◁ p).left :=
  (rfl)

/-- The complement of the translated norm ideal is the locus where the entire parameter fibre
translates into the complement of the original ideal. -/
@[simp↓]
theorem support_compl_translatedNormIdeal :
    (translatedNormIdeal G i p I).support.compl =
      translatedFiberSubsetOpen G i p I.support.compl := by
  apply SetLike.coe_injective
  simp only [coe_translatedFiberSubsetOpen, translatedNormIdeal_def, Closeds.coe_compl,
    support_normIdeal, support_comap, Closeds.coe_preimage, Set.preimage_compl, compl_compl]

/-- A finite locally free parameter map and a flat multiplication map give a Cartier norm of a
Cartier ideal. -/
theorem isEffectiveCartier_translatedNormIdeal [Flat p.left] [LocallyOfFinitePresentation p.left]
    [Flat ((G ◁ i) ≫ μ[G]).left] (hI : I.IsEffectiveCartier) :
    (translatedNormIdeal G i p I).IsEffectiveCartier := by
  rw [translatedNormIdeal_def]
  exact (hI.comap ((G ◁ i) ≫ μ[G]).left).normIdeal (G ◁ p).left

end Norm

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- There is an effective Cartier ideal on the product with a nonempty principal open of affine
space whose complements on the rational fibres are affine and cover the smooth integral group.
The nonempty complements come from effective Cartier ideals on the fibres. -/
theorem exists_translatedCartierCover (G : Over (Spec (.of k))) [GrpObj G]
    [Smooth G.hom] [IsIntegral G.left] :
    ∃ (n : ℕ) (r : MvPolynomial (Fin n) k), r ≠ 0 ∧
      let T := Over.mk (Spec.algebraMap k (Localization.Away r))
      ∃ J : (G ⊗ T).left.IdealSheafData, J.IsEffectiveCartier ∧
        (∀ q : 𝟙_ (Over (Spec (.of k))) ⟶ T, IsAffineOpen
          ((lift (𝟙 G) (toUnit G ≫ q)).left ⁻¹ᵁ J.support.compl)) ∧
        (⨆ q : 𝟙_ (Over (Spec (.of k))) ⟶ T,
          (lift (𝟙 G) (toUnit G ≫ q)).left ⁻¹ᵁ J.support.compl) = ⊤ ∧
        ∀ q : 𝟙_ (Over (Spec (.of k))) ⟶ T,
          let j := (lift (𝟙 G) (toUnit G ≫ q)).left
          ((j ⁻¹ᵁ J.support.compl : G.left.Opens) : Set G.left).Nonempty →
            (J.comap j).IsEffectiveCartier := by
  obtain ⟨x⟩ := (inferInstance : Nonempty G.left)
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hUnonempty : (U : Set G.left).Nonempty := ⟨x, hx⟩
  obtain ⟨n, r, C, i, p, hfinite, hr, -, -, hflat, -, ha, hcover⟩ :=
    exists_translatedAffineCover G hU hUnonempty
  let I : G.left.IdealSheafData := vanishingIdeal U.compl
  have hI : I.IsEffectiveCartier :=
    G.hom.isEffectiveCartier_vanishingIdeal_compl_of_isAffineOpen hU hUnonempty
  have hcom : I.support.compl = U := support_compl_vanishingIdeal_compl U
  have : IsLocallyNoetherian (Over.mk (Spec.algebraMap k (Localization.Away r))).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (Localization.Away r))))
  have : LocallyOfFinitePresentation p.left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let J := translatedNormIdeal G i p I
  have hJ : J.IsEffectiveCartier := isEffectiveCartier_translatedNormIdeal G i p I hI
  refine ⟨n, r, hr, J, hJ, ?_, ?_, ?_⟩
  · simpa only [J, support_compl_translatedNormIdeal, hcom] using ha
  · simpa only [J, support_compl_translatedNormIdeal, hcom] using hcover
  · intro q j hne
    have : Nonempty (j ⁻¹ᵁ J.support.compl) := hne.to_subtype
    exact hJ.comap_of_isIntegral j
      (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (j ⁻¹ᵁ J.support.compl))

end TauCeti.GroupScheme
