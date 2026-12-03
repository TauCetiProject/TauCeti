/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.GroupTheory.DoubleCoset.Reduction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceKernel.AdicCompletion
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Topology.Algebra.Group.FiniteType
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Free residue levels on definite unitary groups

For framed Hermitian spaces with discrete finite rational points, reduction of integral
matrices at an odd unramified place is faithful on each class stabilizer. This includes
definite spaces, whose archimedean unitary group is compact. A level that is trivial at
that place has no stabilizer denominators in its class sums. This uses the torsion-free
congruence kernel (Serre's lemma), rather than a bound on the archimedean size of traces.

The application to chosen levels is the one in `New.Data.classAut_eq_bot_of_le_levelOf_chosenPlace`
in `New/UpperBound/Objects/LiftChains.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public section

open IsDedekindDomain IsLocalRing Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- The projection at any single finite place is faithful on the rational points of a framed
Hermitian space. -/
theorem injOn_proj_finiteRationalPoints (V : FramedHermitianSpace E s)
    (w : HeightOneSpectrum (𝓞 E)) :
    Set.InjOn (finiteAdelicUnitaryGroup.proj E ι w) V.finiteRationalPoints := by
  intro a ha b hb hab
  rw [V.finiteRationalPoints_def] at ha hb
  obtain ⟨γ, rfl⟩ := ha
  obtain ⟨δ, rfl⟩ := hb
  let f : 𝔸ᶠ[E] →+* w.adicCompletion E := FiniteAdeleRing.proj E w
  have hcomp : f.comp (algebraMap E 𝔸ᶠ[E]) = algebraMap E (w.adicCompletion E) :=
    RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, f, RingHom.coe_coe, FiniteAdeleRing.proj_apply]
      exact FiniteAdeleRing.algebraMap_apply (𝓞 E) E x w
  have hproj (α : unitaryGroupOf V.gram) : finiteAdelicUnitaryGroup.proj E ι w
      (V.finiteRationalEmbedding α) =
      GeneralLinearGroup.map f V.frame.2⁻¹ *
        GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) (α : GL ι E) *
        GeneralLinearGroup.map f V.frame.2 := by
    have he := finiteAdelicUnitaryGroup.proj_eq_map w (V.finiteRationalEmbedding α)
    rw [coe_finiteRationalEmbedding] at he
    rw [he]
    simp only [map_mul, ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp]
    rw [hcomp]
  rw [hproj, hproj] at hab
  have hγδ : (γ : GL ι E) = δ :=
    GeneralLinearGroup.map_injective (algebraMap E (w.adicCompletion E)).injective
      (mul_left_cancel (mul_right_cancel hab))
  exact congrArg V.finiteRationalEmbedding (Subtype.ext hγδ)

/-- At an odd unramified place, reduction is injective on the stabilizer in integral level
coordinates when the framed space has discrete finite rational points, as in the definite case. -/
theorem injective_residueProj_mackeySubgroup (V : FramedHermitianSpace E s)
    [DiscreteTopology V.finiteRationalPoints] (g : finiteAdelicUnitaryGroup E ι)
    (w : HeightOneSpectrum (𝓞 E)) {p : ℕ} [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hp : Odd p) (hw : w.asIdeal.ramificationIdx ℤ = 1) :
    Function.Injective ((integralAdelicUnitaryGroup.residueProj E ι w).comp
      (mackeyToK g⁻¹ V.finiteRationalPoints (integralAdelicUnitaryGroup E ι))) := by
  let K := integralAdelicUnitaryGroup E ι
  let R := w.adicCompletionIntegers E
  have := w.isMulTorsionFree_ker_map_residue (ι := ι) hp hw
  let := V.finiteRationalPoints.finite_mackeySubgroup_of_isCompact K
    (isCompact_integralAdelicUnitaryGroup E ι) g
  let S := mackeySubgroup g⁻¹ V.finiteRationalPoints K
  have : Finite (S.subgroupOf K) := Nat.finite_of_card_ne_zero (by
    rw [natCard_mackeySubgroup_inv_subgroupOf]; exact Nat.card_pos.ne')
  let := Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe (H := S) mackeySubgroup_le_right).toEquiv
  let t := mackeyToK g⁻¹ V.finiteRationalPoints K
  have hρ : (GeneralLinearGroup.map R.subtype).comp
      ((integralAdelicUnitaryGroup.integralProj E ι w).comp t) =
      (finiteAdelicUnitaryGroup.proj E ι w).domRestrict _ := by
    refine MonoidHom.ext fun z ↦ ?_
    simpa only [MonoidHom.comp_apply, MonoidHom.domRestrict_apply, t, coe_mackeyToK_apply] using
      integralAdelicUnitaryGroup.map_subtype_integralProj w (t z)
  have hinj := injective_mackey_reduction_of_isMulTorsionFree_ker
    (V.injOn_proj_finiteRationalPoints w) hρ (GeneralLinearGroup.map (residue R))
    isMulTorsion_of_finite
  intro a b hab
  apply hinj
  simpa only [MonoidHom.comp_apply, integralAdelicUnitaryGroup.residueProj_apply, t] using hab

/-- For a framed space with discrete finite rational points (in particular, a definite space),
a residue level whose allowed residue tuples are trivial at one odd unramified place is free,
as is every subgroup of it. -/
theorem mackeySubgroup_eq_bot_of_le_residueLevel (V : FramedHermitianSpace E s)
    [DiscreteTopology V.finiteRationalPoints] {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E)) (i : σ)
    {p : ℕ} [(w i).asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hp : Odd p)
    (hw : (w i).asIdeal.ramificationIdx ℤ = 1)
    {H : Subgroup (∀ j, GL ι (ResidueField ((w j).adicCompletionIntegers E)))}
    (hH : ∀ a ∈ H, a i = 1) {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : J ≤ residueLevel E ι w H) (g : finiteAdelicUnitaryGroup E ι) :
    mackeySubgroup g J V.finiteRationalPoints = ⊥ := by
  refine mackeySubgroup_eq_bot_of_le_ker
    (hJ.trans (residueLevel_le_integralAdelicUnitaryGroup E ι w H))
    (V.injective_residueProj_mackeySubgroup g (w i) hp hw) fun a ha ↦ ?_
  apply MonoidHom.mem_ker.mpr
  simpa only [integralAdelicUnitaryGroup.residuePi_apply] using
    hH _ (coe_mem_residueLevel_iff.mp (hJ ha))

end TauCeti.FramedHermitianSpace
