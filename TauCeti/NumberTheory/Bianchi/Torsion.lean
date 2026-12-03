/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.Bianchi.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Kleinian.Basic
import TauCeti.NumberTheory.Bianchi.Discrete
import TauCeti.NumberTheory.NumberField.Ideal.Norm
import TauCeti.NumberTheory.NumberField.ProjectiveCongruence

/-!
# Torsion-freeness of Bianchi principal congruence subgroups

The integral projective torsion-freeness criterion passes to `bianchiGamma` by injective
scalar extension. In degree at most two it applies when the level contains neither `2` nor `3`.
For an imaginary quadratic field the Bianchi group is moreover discrete, so such a principal
congruence subgroup is a torsion-free Kleinian group (`TauCeti.isTorsionFreeKleinian_bianchiGamma`):
it acts properly discontinuously and freely on hyperbolic three-space.
-/

public section

open NumberField
open scoped MatrixGroups

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- The Bianchi principal congruence subgroup is torsion-free at level zero or when the
absolute level norm is at least `2 ^ [K : ℚ]`. -/
theorem isMulTorsionFree_bianchiGamma_of_absNorm (ι : K →+* ℂ) {I : Ideal (𝓞 K)}
    (hI : I.absNorm = 0 ∨ 2 ^ Module.finrank ℚ K ≤ I.absNorm) :
    IsMulTorsionFree (bianchiGamma K ι I) := by
  have := SpecialLinearGroup.isMulTorsionFree_projectiveImage_principalCongruence_of_absNorm hI
  have hf := SpecialLinear.projectiveMap_injective 2 (f := ι.comp (algebraMap (𝓞 K) K))
    (ι.injective.comp RingOfIntegers.coe_injective)
  let e := Subgroup.equivMapOfInjective
    ((Matrix.SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker.map
      (QuotientGroup.mk' (Subgroup.center SL(2, 𝓞 K)))) _ hf
  rw [bianchiGamma_def, bianchiMap_def, ← SpecialLinear.projectiveMap_comp_mk', ← Subgroup.map_map]
  exact e.symm.injective.isMulTorsionFree e.symm.toMonoidHom

/-- In degree at most two, the Bianchi principal congruence subgroup is torsion-free if
the level contains neither `2` nor `3`. -/
theorem isMulTorsionFree_bianchiGamma_of_finrank_le_two (ι : K →+* ℂ)
    (hK : Module.finrank ℚ K ≤ 2) {I : Ideal (𝓞 K)} (h₂ : (2 : 𝓞 K) ∉ I) (h₃ : (3 : 𝓞 K) ∉ I) :
    IsMulTorsionFree (bianchiGamma K ι I) :=
  isMulTorsionFree_bianchiGamma_of_absNorm ι
    (I.absNorm_eq_zero_or_pow_finrank_le_of_finrank_le_two hK h₂ h₃)

/-- For an imaginary quadratic field `K`, the Bianchi principal congruence subgroup at a level
containing neither `2` nor `3` is a torsion-free Kleinian group: it is a subgroup of the discrete
group `bianchi K ι`, and it is torsion free. -/
theorem isTorsionFreeKleinian_bianchiGamma [IsTotallyComplex K] (ι : K →+* ℂ)
    (hK : Module.finrank ℚ K = 2) {I : Ideal (𝓞 K)} (h₂ : (2 : 𝓞 K) ∉ I) (h₃ : (3 : 𝓞 K) ∉ I) :
    (bianchiGamma K ι I).IsTorsionFreeKleinian := by
  have := discreteTopology_bianchi_of_isTotallyComplex ι hK
  have hle : bianchiGamma K ι I ≤ bianchi K ι := bianchiGamma_top K ι ▸ bianchiGamma_mono K ι le_top
  have := isMulTorsionFree_bianchiGamma_of_finrank_le_two ι hK.le h₂ h₃
  exact Subgroup.isTorsionFreeKleinian_iff_discreteTopology_and_isMulTorsionFree.2
    ⟨.of_subset (s := (bianchi K ι : Set PSL(2, ℂ))) ‹_› hle, this⟩

end TauCeti
