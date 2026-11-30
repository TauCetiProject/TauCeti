/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Tower.Terminal
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.SpectralObject
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Stabilization
import TauCeti.Algebra.Homology.Subobject
import TauCeti.CategoryTheory.Subobject.Image

/-!
# The boundary-side condition can fail for a filtration that is not exhaustive

Let `K = (ℤ →(id) ℤ)` in degrees `-1, 0`, the mapping cone of the identity of the complex `ℤ`
concentrated in degree `0` (`mappingCone.inr` includes it as the degree-`0` term `K^0`). Take the
increasing filtration `G_t = 0` for `t < 0` and `G_t = K^0` for `t ≥ 0`. It is not exhaustive:
the functor of a filtration (`CochainComplex.filtrationFunctor`) puts `K ≠ K^0` at `⊤`. In
decreasing form this is `F^p K^0 = ℤ` for `p ≤ 0`, `F^p K^0 = 0` for `p > 0` and `F^p K^{-1} = 0`.

For the spectral object of this filtration and the recipe `coreE₂Cohomological`, at the native
position `(1, -1)` (so `q = -1`, `n = 0`):

* every boundary subobject `B_r` is `⊥`, being the image of
  `δ : H^{-1}(0 ≤ r - 2) ⟶ H^0(-1 ≤ 0)` with source `H^{-1}(G_{r-2} / G_0) = 0`, so the infinite
  boundaries `B_∞` are `⊥`;
* the terminal boundaries `Bᵗ`, the image of `δ : H^{-1}(0 ≤ ⊤) ⟶ H^0(-1 ≤ 0)`, are `⊤`: this `δ`
  is an epimorphism, since the next term `H^0(-1 ≤ ⊤) = H^0(K)` vanishes, `K` being contractible;
* `E_2 = H^0(-1 ≤ 0) = H^0(K^0) = ℤ` is nonzero, so `B_∞ ≠ Bᵗ`.

Every cycle subobject `Z_r` is `⊤`, so the limit page exists, and the projection from the
terminal cycles to the spectral object's `EInfty` is not an isomorphism: weak convergence fails.

## Main declarations

* `TauCeti.Examples.NonExhaustive.filtrationFunctor`: the functor of the filtration.
* `TauCeti.Examples.NonExhaustive.boundariesSubobject_eq_bot`: `B_r(1, -1) = ⊥` for every `r ≥ 2`.
* `TauCeti.Examples.NonExhaustive.infiniteBoundaries_eq_bot`: `B_∞(1, -1) = ⊥`.
* `TauCeti.Examples.NonExhaustive.terminalBoundaries_eq_top`: `Bᵗ(1, -1) = ⊤`.
* `TauCeti.Examples.NonExhaustive.terminalBoundaries_ne_infiniteBoundaries`: `Bᵗ ≠ B_∞`.
* `TauCeti.Examples.NonExhaustive.not_isIso_terminalCyclesToEInfty`: the projection to `EInfty`
  is not an isomorphism.
-/

public section

noncomputable section

namespace TauCeti.Examples.NonExhaustive

open CategoryTheory Limits ComposableArrows CategoryTheory.Abelian CochainComplex
  HomologicalComplex

/-- The complex `ℤ` concentrated in degree `0`. -/
abbrev degreeZero : CochainComplex (ModuleCat ℤ) ℤ :=
  (single (ModuleCat ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- The complex `K = (ℤ →(id) ℤ)` in degrees `-1, 0`, as the mapping cone of the identity of the
complex `ℤ` concentrated in degree `0`. -/
abbrev complex : CochainComplex (ModuleCat ℤ) ℤ :=
  mappingCone (𝟙 degreeZero)

/-- The filtration `G_t = 0` for `t < 0` and `G_t = K^0` for `t ≥ 0`. -/
def filtration (t : ℤ) : Subobject complex :=
  if t < 0 then ⊥ else Subobject.mk (mappingCone.inr (𝟙 degreeZero))

/-- The filtration `0 ⊆ K^0` is increasing. -/
theorem monotone_filtration : Monotone filtration := by
  intro s t hst
  unfold filtration
  split_ifs <;> first | exact bot_le | exact le_rfl | lia

/-- The pieces `G_t` for `t < 0` are zero. -/
theorem filtration_of_neg {t : ℤ} (ht : t < 0) : filtration t = ⊥ := by
  simp [filtration, ht]

/-- The pieces `G_t` for `t ≥ 0` are `K^0`. -/
theorem filtration_of_nonneg {t : ℤ} (ht : 0 ≤ t) :
    filtration t = Subobject.mk (mappingCone.inr (𝟙 degreeZero)) := by
  simp [filtration, not_lt.2 ht]

/-- The functor `EInt ⥤ CochainComplex` of the filtration `0 ⊆ K^0`, with `K` at `⊤`. -/
abbrev filtrationFunctor : EInt ⥤ CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.filtrationFunctor filtration monotone_filtration

/-- The spectral object of the filtration `0 ⊆ K^0`. -/
abbrev spectralObject : SpectralObject (ModuleCat ℤ) EInt :=
  CochainComplex.spectralObject filtrationFunctor

/-- The spectral sequence of the filtration `0 ⊆ K^0`. -/
abbrev E := spectralObject.spectralSequence SpectralObject.coreE₂Cohomological

/-- `H^m(a ≤ b) = 0` when the pieces `G_a` and `G_b` agree. -/
private theorem isZero_H_of_eq {a b : ℤ} (hab : a ≤ b) (h : filtration a = filtration b) (m : ℤ) :
    IsZero ((spectralObject.H m).obj (mk₁ (eIntHomOfLE hab))) := by
  have := isIso_filtrationFunctor_map_of_eq filtration monotone_filtration (eIntHomOfLE hab)
    (by rw [filtrationEInt_coe, filtrationEInt_coe, h])
  exact ((acyclic_of_isZero _ (isZero_cokernel_of_epi _) m).isZero_homology).of_iso
    (spectralObjectHIsoCokernel filtrationFunctor _ m)

/-- `H^m(K) = 0`: `K` is contractible. -/
theorem isZero_homology_complex (m : ℤ) : IsZero (complex.homology m) :=
  (exactAt_iff_isZero_homology _ _).1 ((mappingCone.homotopyToZeroOfId degreeZero).acyclic m)

/-- `H^m(-1 ≤ ⊤) = H^m(K) = 0`, since `G_{-1} = 0`. -/
theorem isZero_H_neg_one_top (m : ℤ) :
    IsZero ((spectralObject.H m).obj (mk₁ (homOfLE (le_top : ((-1 : ℤ) : EInt) ≤ ⊤)))) := by
  refine isZero_spectralObject_H_top filtration monotone_filtration (-1) m ?_
  have h0 : (filtration (-1)).arrow = 0 := by
    rw [filtration_of_neg (by norm_num)]
    exact Subobject.bot_arrow
  exact (isZero_homology_complex m).of_iso
    ((HomologicalComplex.homologyFunctor _ _ m).mapIso
      (cokernelIsoOfEq h0 ≪≫ cokernelZeroIsoTarget))

/-- **`E_2^{1,-1} = H^0(-1 ≤ 0) ≠ 0`**: it contains `H^0(⊥ ≤ 0) = H^0(K^0) = ℤ`, since
`H^0(⊥ ≤ -1) = H^0(G_{-1}) = 0`. -/
theorem not_isZero_H_neg_one_zero :
    ¬ IsZero ((spectralObject.H 0).obj (mk₁ (eIntHomOfLE (by norm_num : (-1 : ℤ) ≤ 0)))) := by
  intro h
  have hb : IsZero ((spectralObject.H 0).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((-1 : ℤ) : EInt))))) :=
    isZero_spectralObject_H_bot filtration monotone_filtration (-1) 0
      (Subobject.isZero_homology_of_eq_bot _ (filtration_of_neg (by norm_num)) 0)
  have hz : IsZero ((spectralObject.H 0).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt))))) :=
    (spectralObject.exact₂ (homOfLE (bot_le : (⊥ : EInt) ≤ ((-1 : ℤ) : EInt)))
      (eIntHomOfLE (by norm_num : (-1 : ℤ) ≤ 0)) _ (Subsingleton.elim _ _) 0).isZero_X₂
      (hb.eq_of_src _ _) (h.eq_of_tgt _ _)
  -- `H^0(⊥ ≤ 0)` is `H^0(G_0) = H^0(K^0) = ℤ`.
  have e₀ := filtrationFunctorObjIsoOfEqMk filtration monotone_filtration _
    (filtration_of_nonneg le_rfl)
  have := ModuleCat.isZero_iff_subsingleton.1 (hz.of_iso
    ((singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm ≪≫
      homologyMapIso e₀.symm 0 ≪≫
      ((HomologicalComplex.homologyFunctor _ _ 0).mapIso
        (cokernelIsoOfEq (filtrationFunctor_map_bot filtration monotone_filtration 0) ≪≫
          cokernelZeroIsoTarget)).symm ≪≫
      (spectralObjectHIsoCokernel filtrationFunctor _ 0).symm))
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-! ### Boundaries -/

/-- **`B_r(1, -1) = ⊥` for every `r ≥ 2`**: the source `H^{-1}(0 ≤ r - 2)` of the `δ` whose image
is `B_r` vanishes, because `G_{r-2} = G_0`. -/
theorem boundariesSubobject_eq_bot (r : ℤ) (hr : 2 ≤ r) :
    E.boundariesSubobject ((1 : ℤ), (-1 : ℤ)) r hr = ⊥ := by
  rw [spectralObject.boundariesSubobject_spectralSequence_eq_imageSubobject_δ
    SpectralObject.coreE₂Cohomological ((1 : ℤ), (-1 : ℤ)) r hr ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt)
    ((r - 2 : ℤ) : EInt) rfl (by norm_num) (congrArg _ (by lia)) 0 (by norm_num)]
  have hz := isZero_H_of_eq (by lia : (0 : ℤ) ≤ r - 2)
    (by rw [filtration_of_nonneg le_rfl, filtration_of_nonneg (by lia)]) (0 - 1)
  rw [imageSubobject, Subobject.mk_eq_bot_iff_zero, ← cancel_epi (factorThruImage _),
    Limits.image.fac, comp_zero]
  exact hz.eq_of_src _ _

/-- The boundary tower at `(1, -1)` has the least upper bound `⊥`. -/
instance instHasInfiniteBoundariesAt : E.HasInfiniteBoundariesAt ((1 : ℤ), (-1 : ℤ)) :=
  ⟨⊥, by
    refine ⟨?_, fun B _ ↦ bot_le⟩
    rintro _ ⟨r, rfl⟩
    exact (boundariesSubobject_eq_bot r.val r.property).le⟩

/-- **`B_∞(1, -1) = ⊥`.** -/
theorem infiniteBoundaries_eq_bot : E.infiniteBoundaries ((1 : ℤ), (-1 : ℤ)) = ⊥ :=
  le_bot_iff.1 ((E.isLUB_infiniteBoundaries _).2 fun _ ⟨r, hr⟩ ↦
    hr ▸ (boundariesSubobject_eq_bot r.val r.property).le)

/-- **`Bᵗ(1, -1) = ⊤`**: the connecting map `δ : H^{-1}(0 ≤ ⊤) ⟶ H^0(-1 ≤ 0)` is an epimorphism,
the next term `H^0(-1 ≤ ⊤)` of the exact sequence vanishing. -/
theorem terminalBoundaries_eq_top : spectralObject.terminalBoundaries ((1 : ℤ), (-1 : ℤ)) = ⊤ := by
  rw [SpectralObject.terminalBoundaries_eq_imageSubobject, imageSubobject_eq_top_iff_epi,
    SpectralObject.terminalShortComplex_f]
  refine @epi_comp _ _ _ _ _ _ ?_ _ inferInstance
  exact (spectralObject.exact₁ _ _ (homOfLE (le_top : ((-1 : ℤ) : EInt) ≤ ⊤))
    (Subsingleton.elim _ _) _ _).epi_f ((isZero_H_neg_one_top _).eq_of_tgt _ _)

/-- The initial page at `(1, -1)` is nonzero. -/
theorem not_isZero_page_two : ¬ IsZero ((E.page 2).X ((1 : ℤ), (-1 : ℤ))) := fun h ↦
  not_isZero_H_neg_one_zero (h.of_iso (spectralObject.spectralSequenceFirstPageXIso
    SpectralObject.coreE₂Cohomological ((1 : ℤ), (-1 : ℤ)) ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt) rfl
    (by norm_num) 0 (by norm_num)).symm)

/-- **`Bᵗ(1, -1) ≠ B_∞(1, -1)`**: they are `⊤` and `⊥` in the nonzero object `E_2^{1,-1}`. -/
theorem terminalBoundaries_ne_infiniteBoundaries :
    spectralObject.terminalBoundaries ((1 : ℤ), (-1 : ℤ)) ≠
      E.infiniteBoundaries ((1 : ℤ), (-1 : ℤ)) := by
  have := Subobject.nontrivial_of_not_isZero not_isZero_page_two
  rw [terminalBoundaries_eq_top, infiniteBoundaries_eq_bot]
  exact top_ne_bot

/-! ### Cycles and the limit page -/

/-- **`Z_r(1, -1) = ⊤` for every `r ≥ 2`**: the target `H^1(1 - r ≤ -1)` of the `δ` cutting out
`Z_r` vanishes, because `G_{1-r} = G_{-1} = 0`. -/
theorem cyclesSubobject_eq_top (r : ℤ) (hr : 2 ≤ r) :
    E.cyclesSubobject ((1 : ℤ), (-1 : ℤ)) r hr = ⊤ := by
  rw [spectralObject.cyclesSubobject_spectralSequence_eq_kernelSubobject_δ
    SpectralObject.coreE₂Cohomological ((1 : ℤ), (-1 : ℤ)) r hr ((1 - r : ℤ) : EInt)
    ((-1 : ℤ) : EInt) ((0 : ℤ) : EInt) (congrArg _ (by lia)) rfl (by norm_num) 0 (by norm_num)]
  convert kernelSubobject_zero using 2
  exact (isZero_H_of_eq (by lia : 1 - r ≤ -1)
    (by rw [filtration_of_neg (by lia), filtration_of_neg (by norm_num)]) (0 + 1)).eq_of_tgt _ _

/-- The cycle tower at `(1, -1)` has the greatest lower bound `⊤`. -/
instance instHasInfiniteCyclesAt : E.HasInfiniteCyclesAt ((1 : ℤ), (-1 : ℤ)) :=
  ⟨⊤, by
    refine ⟨?_, fun Z _ ↦ le_top⟩
    rintro _ ⟨r, rfl⟩
    exact (cyclesSubobject_eq_top r.val r.property).ge⟩

/-- The limit page exists at `(1, -1)`. -/
instance instHasLimitPageAt : E.HasLimitPageAt ((1 : ℤ), (-1 : ℤ)) where

/-- **Weak convergence fails at `(1, -1)`**: the projection from the terminal cycles in the limit
page to the spectral object's `EInfty` is not an isomorphism, since `Bᵗ ≠ B_∞`. -/
theorem not_isIso_terminalCyclesToEInfty :
    ¬ IsIso (spectralObject.terminalCyclesToEInfty ((1 : ℤ), (-1 : ℤ))) := by
  rw [SpectralObject.isIso_terminalCyclesToEInfty_iff]
  exact terminalBoundaries_ne_infiniteBoundaries

end TauCeti.Examples.NonExhaustive
