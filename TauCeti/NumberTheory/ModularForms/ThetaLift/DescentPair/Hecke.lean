/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.SplitHeckeLevel
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic

/-!
# The Hecke polynomials on the forms of a descent pair commute

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) and `w` a place off the level
(`O.liftPlaces`: split, with neither `w` nor `conj w` a level place). Then `K_w` lies in the level
`K_O`, the level character is trivial on `K_w` and `K_O` is integral, so the Hecke operators
`T_{w,j}` and the Hecke polynomial `H_w(X) = ∑_{0 ≤ i ≤ n} (-X)^i q^{i(i-1)/2} T_{w,i}`, with `q`
the norm of `w`, act on the forms `O.formsV` of the pair. This is the operator of
`TauCeti.ThetaLift.DescentPair.HasLiftHeckePolynomial` (`coe_formsHeckePolynomial_apply`). For two
places `w`, `u` off the level, equal, conjugate or neither, `H_w(X) H_u(Y) = H_u(Y) H_w(X)`
(`commute_formsHeckePolynomial`).

## Main definitions

* `TauCeti.ThetaLift.DescentPair.formsSplitHecke`: `T_{w,j}` on `O.formsV`.
* `TauCeti.ThetaLift.DescentPair.formsHeckePolynomial`: `H_w(X)` on `O.formsV`.

## Main results

* `TauCeti.ThetaLift.DescentPair.sphericalSubgroup_le_levelGroup`,
  `TauCeti.ThetaLift.DescentPair.levelChar_eq_one_of_mem_sphericalSubgroup`,
  `TauCeti.ThetaLift.DescentPair.levelGroup_le_integralOn`: the level at a place off the level.
* `TauCeti.ThetaLift.DescentPair.commute_formsHeckePolynomial`: the Hecke polynomials commute.

## Attribution

Adapted from `New.DescentPair.heckePolyOnForms` in `src/New/UpperBound/Objects/AuxiliaryPair.lean`
and `New.DescentPair.heckePolyOnForms_comm` in `src/New/OneLift/TestedForms.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain NumberField Representation
open TauCeti.finiteAdelicUnitaryGroup TauCeti.integralAdelicUnitaryGroup

namespace TauCeti.ThetaLift.DescentPair

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)
  {w : HeightOneSpectrum (𝓞 E)}

/-- An element of `K_w` reduces to `1` at every level place, for `w` off the level. -/
theorem residueProj_eq_one_of_mem_sphericalSubgroup (hw : w ∈ O.liftPlaces)
    {g : integralAdelicUnitaryGroup E (Fin n)}
    (hg : (g : finiteAdelicUnitaryGroup E (Fin n)) ∈
      sphericalSubgroup E (Fin n) w (O.conjPlace_ne_of_mem_liftPlaces hw))
    {u : HeightOneSpectrum (𝓞 E)} (hu : u ∈ O.levelPlaces) :
    residueProj E (Fin n) u g = 1 := by
  obtain ⟨-, hwL, hwL'⟩ := O.mem_liftPlaces.mp hw
  have hs := ((sphericalSubgroup_eq _).le hg).2
  have hu' : u ∉ ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) := by
    rintro (rfl | rfl)
    exacts [hwL hu, hwL' hu]
  rw [residueProj_apply, integralProj_eq_iff.2 ((mem_supportedOn_iff.1 hs u hu').trans
    (map_one _).symm), map_one]

open Classical in
/-- For `w` off the level, `K_w` lies in the level `K_O`. -/
theorem sphericalSubgroup_le_levelGroup (hw : w ∈ O.liftPlaces) :
    sphericalSubgroup E (Fin n) w (O.conjPlace_ne_of_mem_liftPlaces hw) ≤ O.levelGroup := by
  intro g hg
  have hg₀ := sphericalSubgroup_le_integralAdelicUnitaryGroup _ hg
  have h1 (u : HeightOneSpectrum (𝓞 E)) (hu : u ∈ O.levelPlaces) :=
    O.residueProj_eq_one_of_mem_sphericalSubgroup hw (g := ⟨g, hg₀⟩) hg hu
  have key : ((⟨g, hg₀⟩ : integralAdelicUnitaryGroup E (Fin n)) :
      finiteAdelicUnitaryGroup E (Fin n)) ∈ columnFixingLevel O.chosen O.twist
        (Set.range O.embedding) (descentLabel (Set.range O.embedding)) := by
    refine coe_mem_columnFixingLevel_iff.mpr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [h1 u (O.mem_levelPlaces.mpr (.inl hu))]
      exact one_mem _
    · rw [h1 u (O.mem_levelPlaces.mpr (.inr hu)), Units.val_one]
      exact Matrix.blockTriangular_one
  exact key

/-- For `w` off the level, the level character is trivial on `K_w`. -/
theorem levelChar_eq_one_of_mem_sphericalSubgroup (hw : w ∈ O.liftPlaces) (k : O.levelGroup)
    (hk : (k : finiteAdelicUnitaryGroup E (Fin n)) ∈
      sphericalSubgroup E (Fin n) w (O.conjPlace_ne_of_mem_liftPlaces hw)) :
    O.levelChar k = 1 := by
  rw [levelChar_apply]
  refine Finset.prod_eq_one fun u _ ↦ ?_
  have : columnFixingLevelResidue u k = 1 := by
    apply Subtype.ext
    rw [coe_columnFixingLevelResidue_apply]
    exact O.residueProj_eq_one_of_mem_sphericalSubgroup hw hk
      (O.mem_levelPlaces.mpr (.inr u.property))
  simp [this]

/-- The level `K_O` is integral at every set of places. -/
theorem levelGroup_le_integralOn (S : Set (HeightOneSpectrum (𝓞 E))) :
    O.levelGroup ≤ integralOn E (Fin n) S :=
  (isUnitaryLevel_columnFixingLevel _ _ _ _).le_integralAdelicUnitaryGroup.trans
    (integralAdelicUnitaryGroup_le_integralOn S)

/-- `T_{w,j}` on the forms of the pair, at a place `w` off the level. -/
noncomputable def formsSplitHecke (w : O.liftPlaces) (j : ℕ) : Module.End ℂ O.formsV :=
  (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevelSplitHecke O.weightRep
    (O.conjPlace_ne_of_mem_liftPlaces w.property) (O.sphericalSubgroup_le_levelGroup w.property)
    (O.levelChar_eq_one_of_mem_sphericalSubgroup w.property) (O.levelGroup_le_integralOn _) j

/-- `formsSplitHecke w j` acts as `T_{w,j}`. -/
@[simp]
theorem coe_formsSplitHecke_apply (w : O.liftPlaces) (j : ℕ) (y : O.formsV) :
    (O.formsSplitHecke w j y : coindV
        (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)) =
      (coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)).splitHeckeOperator
          w.val (O.conjPlace_ne_of_mem_liftPlaces w.property) j y :=
  FramedHermitianSpace.coe_algebraicModularFormsOfLevelSplitHecke_apply _ _ _ _ _ _ _ _

/-- The Hecke polynomial `H_w(X) = ∑_{0 ≤ i ≤ n} (-X)^i q^{i(i-1)/2} T_{w,i}` on the forms of the
pair, at a place `w` off the level of norm `q`. -/
noncomputable def formsHeckePolynomial (w : O.liftPlaces) (X : ℂ) : Module.End ℂ O.formsV :=
  (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevelHeckePolynomial
    O.weightRep (O.conjPlace_ne_of_mem_liftPlaces w.property)
    (O.sphericalSubgroup_le_levelGroup w.property)
    (O.levelChar_eq_one_of_mem_sphericalSubgroup w.property) (O.levelGroup_le_integralOn _)
    (Nat.card (𝓞 E ⧸ w.val.asIdeal)) X

/-- `formsHeckePolynomial w X` acts as the operator of `HasLiftHeckePolynomial`. -/
theorem coe_formsHeckePolynomial_apply (w : O.liftPlaces) (X : ℂ) (y : O.formsV) :
    (O.formsHeckePolynomial w X y : coindV
        (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
        ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)) =
      glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.val.asIdeal) : ℂ) (fun i : Fin (n + 1) ↦
        (coind (FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding
          ((FramedHermitianSpace.standard E (Fin n)).coefficientRep O.weightRep)).splitHeckeOperator
            w.val (O.conjPlace_ne_of_mem_liftPlaces w.property) i) X y :=
  FramedHermitianSpace.coe_algebraicModularFormsOfLevelHeckePolynomial_apply _ _ _ _ _ _ _ _ _

/-- **The Hecke polynomials of a descent pair commute**: for places `w`, `u` off the level
(equal, conjugate or neither) and `X, Y ∈ ℂ`, `H_w(X) H_u(Y) = H_u(Y) H_w(X)` on the forms of the
pair. -/
theorem commute_formsHeckePolynomial (w u : O.liftPlaces) (X Y : ℂ) :
    Commute (O.formsHeckePolynomial w X) (O.formsHeckePolynomial u Y) := by
  unfold formsHeckePolynomial
  exact FramedHermitianSpace.commute_algebraicModularFormsOfLevelHeckePolynomial _ _ _ _ _ _ _ _ _
    _ _ _ X Y

end TauCeti.ThetaLift.DescentPair
