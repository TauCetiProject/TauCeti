/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Tower.Terminal
public import TauCeti.Examples.Algebra.Homology.SpectralObject.Tower.TimesTwo
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Stabilization

/-!
# The stabilisation page of the complex `ℤ →(×2) ℤ`

For the spectral object of the stupid filtration `0 ⊆ K^1 ⊆ K` of `K = (ℤ →(×2) ℤ)`
(`TauCeti.Examples.TimesTwo.spectralObject`, read as the increasing filtration `G_{-2} = 0`,
`G_{-1} = K^1`, `G_t = K` for `t ≥ 0`) and the recipe `coreE₂Cohomological`, consider the native
position `(3, -2)`, so `q = -2` and `n = 1`. Both hypotheses of
`CategoryTheory.Abelian.SpectralObject.stabilisesAt_of_vanishing_of_mono` hold:

* the cycle side with `i = -2`: `H^2(⊥ ≤ -2) = H^2(G_{-2}) = 0`;
* the boundary side with `j = 0`: `H^0(0 ≤ ⊤) = H^0(K/G_0) = 0`, since `G_0 = K`.

So `E` stabilises at `(3, -2)` from the page `max (-2 + 2 + 2) (0 + 2 + 1) = 3`. This is the page
where `E` stops changing: `B_2 = 0`, while `B_3` is the image of the connecting map
`δ : H^0(-1 ≤ 0) ⟶ H^1(-2 ≤ -1)`, a monomorphism (`TauCeti.Examples.TimesTwo.mono_δ`) out of
`H^0(K/K^1) ≠ 0`. We do not compute `H^0(K/K^1) = ℤ`: it is enough that the quotient `K/K^1`
vanishes in degrees `-1` and `1` and not in degree `0`.

## Main declarations

* `TauCeti.Examples.TimesTwo.not_isZero_H_neg_one_zero`: `H^0(-1 ≤ 0) ≠ 0`.
* `TauCeti.Examples.TimesTwo.stabilisesAt_three`: `E` stabilises at `(3, -2)` from page `3`.
* `TauCeti.Examples.TimesTwo.not_stabilisesAt_two`: it does not stabilise there from page `2`.
-/

public section

noncomputable section

namespace TauCeti.Examples.TimesTwo

open CategoryTheory Limits ComposableArrows CategoryTheory.Abelian CochainComplex
  HomologicalComplex

/-- A cochain complex that vanishes in degrees `-1` and `1` has `H^0 = 0` only if it vanishes in
degree `0`. -/
private theorem isZero_X_zero_of_isZero_homology_zero {Q : CochainComplex (ModuleCat ℤ) ℤ}
    (hm : IsZero (Q.X (-1))) (hp : IsZero (Q.X 1)) (h : IsZero (Q.homology 0)) :
    IsZero (Q.X 0) :=
  h.of_iso ((Q.iCyclesIso 0 1 (by simp) (hp.eq_of_tgt _ _)).symm ≪≫
    Q.isoHomologyπ (-1) 0 (by simp) (hm.eq_of_src _ _))

/-- The piece `G_0` is `K`, as the subobject of the identity. -/
private theorem filtration_zero : filtration 0 = Subobject.mk (𝟙 complex) := by
  rw [filtration_of_nonneg le_rfl, Subobject.top_eq_id]

/-- **`H^0(-1 ≤ 0) ≠ 0`**: it is `H^0(K/K^1)`, and `K/K^1` is `ℤ` in degree `0` and zero in
degrees `-1` and `1`. -/
theorem not_isZero_H_neg_one_zero :
    ¬ IsZero ((spectralObject.H 0).obj
      (mk₁ (homOfLE (WithBotTop.coe_le_coe.2 (by norm_num : (-1 : ℤ) ≤ 0))))) := by
  set f : ((-1 : ℤ) : EInt) ⟶ ((0 : ℤ) : EInt) := homOfLE (WithBotTop.coe_le_coe.2 (by norm_num))
  set φ := filtrationFunctor.map f
  set e₁ := filtrationFunctorObjIsoOfEqMk filtration monotone_filtration _ filtration_neg_one
  set e₀ := filtrationFunctorObjIsoOfEqMk filtration monotone_filtration _ filtration_zero
  have hφ : φ ≫ e₀.hom = e₁.hom ≫ complex.ιStupidTrunc (ComplexShape.embeddingUpIntGE 1) := by
    have h₀ := filtrationFunctorObjIsoOfEqMk_hom_comp filtration monotone_filtration _
      filtration_zero
    rw [Category.comp_id] at h₀
    rw [h₀, filtrationFunctorObjIsoOfEqMk_hom_comp]
    exact filtrationFunctor_map_comp_arrow _ _ f
  -- The source of `φ` vanishes in degree `0`.
  have hne (i : ℕ) : (ComplexShape.embeddingUpIntGE 1).f i ≠ 0 := by
    simp only [ComplexShape.embeddingUpIntGE_f]
    lia
  have hs₀ : IsZero ((filtrationFunctor.obj ((-1 : ℤ) : EInt)).X 0) :=
    (complex.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE 1) 0 hne).of_iso
      ((HomologicalComplex.eval _ _ 0).mapIso e₁)
  have hK : (ComplexShape.up ℤ).Rel 0 1 := ComplexShape.up_mk 0 1 (zero_add 1)
  -- The target of `φ` is `K`: `ℤ` in degree `0` and zero in degree `-1`.
  have ht₀ : ¬ IsZero ((filtrationFunctor.obj ((0 : ℤ) : EInt)).X 0) := by
    intro h
    have := ModuleCat.isZero_iff_subsingleton.1
      (h.of_iso ((doubleXIso₀ (2 • 𝟙 (ModuleCat.of ℤ ℤ)) hK).symm ≪≫
        (HomologicalComplex.eval _ _ 0).mapIso e₀.symm))
    exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)
  have htm : IsZero ((filtrationFunctor.obj ((0 : ℤ) : EInt)).X (-1)) :=
    (isZero_double_X (2 • 𝟙 (ModuleCat.of ℤ ℤ)) hK (-1) (by norm_num) (by norm_num)).of_iso
      ((HomologicalComplex.eval _ _ (-1)).mapIso e₀)
  -- In degree `1`, `φ` is an isomorphism.
  have h₁ : IsIso (φ.f 1) := by
    have hc := congrArg (fun g ↦ g.f 1) hφ
    simp only [HomologicalComplex.comp_f] at hc
    have : IsIso ((complex.ιStupidTrunc (ComplexShape.embeddingUpIntGE 1)).f 1) :=
      isIso_ιStupidTrunc_f _ _ (i := 0) (by simp)
    have : IsIso (φ.f 1 ≫ e₀.hom.f 1) := by rw [hc]; infer_instance
    exact IsIso.of_isIso_comp_right _ (e₀.hom.f 1)
  intro h
  have hQ := h.of_iso (spectralObjectHIsoCokernel filtrationFunctor f 0).symm
  have hX (n : ℤ) := PreservesCokernel.iso (HomologicalComplex.eval _ (ComplexShape.up ℤ) n) φ
  have hm : IsZero ((cokernel φ).X (-1)) :=
    (IsZero.of_epi_eq_zero (cokernel.π (φ.f (-1))) (htm.eq_of_src _ _)).of_iso (hX (-1))
  have hp : IsZero ((cokernel φ).X 1) := (isZero_cokernel_of_epi (φ.f 1)).of_iso (hX 1)
  have : Epi (φ.f 0) := Preadditive.epi_of_isZero_cokernel _
    ((isZero_X_zero_of_isZero_homology_zero hm hp hQ).of_iso (hX 0).symm)
  exact ht₀ (IsZero.of_epi_eq_zero (φ.f 0) (hs₀.eq_of_src _ _))

/-- The cycle-side hypothesis at `i = -2`: `H^m(⊥ ≤ -2) = H^m(G_{-2}) = 0`. -/
theorem isZero_H_bot_neg_two (m : ℤ) :
    IsZero ((spectralObject.H m).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((-2 : ℤ) : EInt))))) :=
  isZero_spectralObject_H_bot filtration monotone_filtration (-2) m
    (Subobject.isZero_homology_of_eq_bot _ (filtration_of_le_neg_two le_rfl) m)

/-- The boundary-side hypothesis at `j = 0`: `H^m(0 ≤ ⊤) = H^m(K/G_0) = 0`, since `G_0 = K`. -/
theorem isZero_H_zero_top (m : ℤ) :
    IsZero ((spectralObject.H m).obj (mk₁ (homOfLE (le_top : ((0 : ℤ) : EInt) ≤ ⊤)))) := by
  have := isIso_filtrationFunctor_map_of_eq filtration monotone_filtration
    (homOfLE (le_top : ((0 : ℤ) : EInt) ≤ ⊤)) (by simp [filtration_of_nonneg])
  exact ((acyclic_of_isZero _ (isZero_cokernel_of_epi _) m).isZero_homology).of_iso
    (spectralObjectHIsoCokernel filtrationFunctor _ m)

/-- **`E` stabilises at `(3, -2)` from page `3`**, the page `max (q - i + 2) (j - q + 1)` for
`q = -2`, `i = -2` and `j = 0`. -/
theorem stabilisesAt_three :
    (spectralObject.spectralSequence SpectralObject.coreE₂Cohomological).StabilisesAt
      ((3 : ℤ), (-2 : ℤ)) 3 := by
  have h := spectralObject.stabilisesAt_of_vanishing_of_mono ((3 : ℤ), (-2 : ℤ)) (i := -2)
    (j := 0) (i' := ⊥) le_rfl bot_le (by norm_num) (isZero_H_bot_neg_two _)
    (spectralObject.mono_H_map_twoδ₂Toδ₁' (3 + -2 - 1) (3 + -2) (by norm_num) ⊥ (0 : ℤ) ⊤
      bot_le le_top (isZero_H_zero_top _))
  exact h.of_le (by norm_num)

/-- **`E` does not stabilise at `(3, -2)` from page `2`**: `B_2 = 0`, but `B_3` is the image of
the monomorphism `δ : H^0(-1 ≤ 0) ⟶ H^1(-2 ≤ -1)` out of a nonzero object. -/
theorem not_stabilisesAt_two :
    ¬ (spectralObject.spectralSequence SpectralObject.coreE₂Cohomological).StabilisesAt
      ((3 : ℤ), (-2 : ℤ)) 2 := fun h ↦ by
  have hB := h.boundariesSubobject_eq 3 (by norm_num)
  rw [SpectralSequence.boundariesSubobject_self,
    spectralObject.boundariesSubobject_spectralSequence_eq_imageSubobject_δ
      SpectralObject.coreE₂Cohomological ((3 : ℤ), (-2 : ℤ)) 3 (by norm_num)
      ((-2 : ℤ) : EInt) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt) rfl (by norm_num) (by norm_num) (0 + 1)
      (by norm_num)] at hB
  rw [imageSubobject, Subobject.mk_eq_bot_iff_zero, ← cancel_epi (factorThruImage _),
    Limits.image.fac, comp_zero] at hB
  have : Mono (spectralObject.δ
      (homOfLE (WithBotTop.coe_le_coe.2 (by norm_num : (-2 : ℤ) ≤ -1)))
      (homOfLE (WithBotTop.coe_le_coe.2 (by norm_num : (-1 : ℤ) ≤ 0))) (0 + 1 - 1) (0 + 1)) :=
    mono_δ
  exact not_isZero_H_neg_one_zero
    (IsZero.of_mono_eq_zero _ ((cancel_mono _).1 (hB.trans zero_comp.symm)))

end TauCeti.Examples.TimesTwo
