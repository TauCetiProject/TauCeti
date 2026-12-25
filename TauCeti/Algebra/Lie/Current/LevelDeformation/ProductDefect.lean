/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.LevelDeformation.Expansion
public import TauCeti.RingTheory.HochschildCohomology.ProductDefect

/-!
# The product defect of the ordered PBW section

Let `s : Û_a → A_ℏ` be the ordered PBW section of the specialization `π : A_ℏ → Û_a` at `ℏ = 0` of
the deformation in the level of the completed enveloping algebra at the central value `a`, over a
field (`TauCeti.CurrentAlgebra.levelSection`). The section is in general multiplicative only
modulo `ℏ`. This file studies its **product defect**

`δ(z, w) = (s(z w) - s(z) s(w)) / ℏ mod ℏ`,

a bilinear map `Û_a × Û_a → Û_a` (`TauCeti.CurrentAlgebra.levelProductDefect`). It is the instance
of `AlgHom.sectionProductDefect` for `s`. So it is computed by any division by `ℏ`
(`AlgHom.sectionProductDefect_eq_of_mul_eq`), vanishes if one of the arguments is `1`, and is a
Hochschild `2`-cocycle of `Û_a`
(`AlgHom.sectionProductDefect_mem_hochschildBimoduleCocycles`). Here it is shown to be jointly
continuous.

The bracket `{z, w} = [z', w'] / ℏ mod ℏ` on the center of `Û_a` defined by the deformation is
the antisymmetrized product defect: `{z, w} = δ(w, z) - δ(z, w)`. This expresses the bracket through
continuous maps which are defined on all of `Û_a`, so the bracket is jointly continuous on the
center. On two currents `u` and `v` the antisymmetrization is the residue pairing `Res(u dv)`, the
coefficient of `K` in their bracket.

## Main definitions

* `TauCeti.CurrentAlgebra.levelProductDefect`: the product defect `δ`.

## Main results

* `TauCeti.CurrentAlgebra.levelProductDefect_eq_neg_levelCoeff`: `δ(z, w)` is the negative of the
  coefficient of `ℏ` in `s(z) s(w)`.
* `TauCeti.CurrentAlgebra.exists_levelSection_mul_levelSection_eq`: the product `s(z) s(w)` modulo
  `ℏ²`.
* `TauCeti.CurrentAlgebra.continuous_levelProductDefect`: joint continuity.
* `TauCeti.CurrentAlgebra.levelProductDefect_envelopingι_sub`: the antisymmetrization on currents.
* `TauCeti.CurrentAlgebra.continuous_completedCenterBracket`: joint continuity of the bracket on the
  center.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §8.1.4, for the bracket on the center at
  the critical level defined by the deformation.
-/

public section

noncomputable section

open LieAlgebra Module
open LieAlgebra.ofTwoCocycle (envelopingι)

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)
  {ι : Type*} [LinearOrder ι] (b : Basis ι K L)

local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Aℏ" => LevelDeformation Φ hΦ hΦs a
local notation "ℏ" => levelParameter Φ hΦ hΦs a
local notation "π" => levelSpecialization Φ hΦ hΦs a
local notation "s" => levelSection Φ hΦ hΦs a b

/-- **The product defect** `δ(z, w) = (s(z w) - s(z) s(w)) / ℏ mod ℏ` of the ordered PBW section, as
a bilinear map. Its general properties, among them that it is a Hochschild `2`-cocycle, are those of
`AlgHom.sectionProductDefect`, of which it is an instance. -/
abbrev levelProductDefect : Û →ₗ[K] Û →ₗ[K] Û :=
  (π).sectionProductDefect ℏ (s).toLinearMap (isLeftRegular_levelParameter Φ hΦ hΦs a)
    levelSpecialization_levelSection
    fun _ hx ↦ (levelSpecialization_eq_zero_iff.1 hx).imp fun _ ↦ Eq.symm

local notation "δ" => levelProductDefect Φ hΦ hΦs a b

variable {Φ hΦ hΦs a b}

/-- Since `s(z w)` has no coefficient of `ℏ`, the product defect is the negative of the coefficient
of `ℏ` in `s(z) s(w)`. -/
theorem levelProductDefect_eq_neg_levelCoeff (z w : Û) :
    δ z w = -levelCoeff Φ hΦ hΦs a b 1 (s z * s w) := by
  obtain ⟨q, hq⟩ := levelSpecialization_eq_zero_iff.1
    (show π (s (z * w) - s z * s w) = 0 by simp)
  have h := congrArg (levelCoeff Φ hΦ hΦs a b 1) hq
  rw [levelCoeff_succ_levelParameter_mul, levelCoeff_zero] at h
  rw [show -levelCoeff Φ hΦ hΦs a b 1 (s z * s w) = π q by simpa using h]
  exact AlgHom.sectionProductDefect_eq_of_mul_eq _ _ _ hq.symm

/-- **The product to first order in `ℏ`**: `s(z) s(w) = s(z w) - ℏ s(δ(z, w))` modulo `ℏ²`. -/
theorem exists_levelSection_mul_levelSection_eq (z w : Û) :
    ∃ q, s z * s w = s (z * w) - ℏ * s (δ z w) + ℏ ^ 2 * q := by
  refine ⟨(levelDivision Φ hΦ hΦs a b ^ 2) (s z * s w), ?_⟩
  conv_lhs => rw [eq_sum_levelParameter_pow_mul_levelSection_add (b := b) (s z * s w) 2]
  simp [Finset.sum_range_succ, levelProductDefect_eq_neg_levelCoeff, sub_eq_add_neg]

variable (Φ hΦ hΦs a b) in
/-- **The product defect is jointly continuous.** -/
theorem continuous_levelProductDefect : Continuous fun p : Û × Û ↦ δ p.1 p.2 := by
  simp only [levelProductDefect_eq_neg_levelCoeff]
  fun_prop

/-- **The product defect on currents**: its antisymmetrization on the images of two formal currents
`u` and `v` is the residue pairing `Res(u dv)`, by which the level enters their commutator. -/
theorem levelProductDefect_envelopingι_sub (u v : currentAlgebra K L) :
    δ (toCompletedEnveloping Φ hΦ hΦs a (envelopingι c a v))
          (toCompletedEnveloping Φ hΦ hΦs a (envelopingι c a u)) -
        δ (toCompletedEnveloping Φ hΦ hΦs a (envelopingι c a u))
          (toCompletedEnveloping Φ hΦ hΦs a (envelopingι c a v)) =
      algebraMap K Û (residuePairing K L Φ u v) := by
  have h1 : levelCoeff Φ hΦ hΦs a b 1 (1 : Aℏ) = 0 := by
    simpa using levelCoeff_succ_levelSection (b := b) 0 (1 : Û)
  have hs (w : currentAlgebra K L) : levelCoeff Φ hΦ hΦs a b 1 (toLevelDeformation Φ hΦ hΦs a
      (UniversalEnvelopingAlgebra.ι K (ofProd c (w, 0)))) = 0 := by
    rw [← levelSection_envelopingι (b := b), levelCoeff_succ_levelSection]
  have hℏ : levelCoeff Φ hΦ hΦs a b 1 ℏ = 1 := by
    simpa using levelCoeff_succ_levelParameter_mul (b := b) 0 (1 : Aℏ)
  rw [levelProductDefect_eq_neg_levelCoeff, levelProductDefect_eq_neg_levelCoeff, neg_sub_neg,
    ← map_sub]
  simp only [levelSection_envelopingι]
  rw [toLevelDeformation_ι_ofProd_mul_sub_mul]
  simp only [map_add, map_smul, hs, h1, hℏ, Algebra.algebraMap_eq_smul_one, smul_zero, zero_add]

variable (Φ hΦ hΦs a) in
/-- **The bracket on the center is jointly continuous.** -/
theorem continuous_completedCenterBracket :
    Continuous fun p : Subalgebra.center K Û × Subalgebra.center K Û ↦
      completedCenterBracket Φ hΦ hΦs a p.1 p.2 := by
  let _ : LinearOrder (Module.Free.ChooseBasisIndex K L) := IsWellOrder.linearOrder WellOrderingRel
  refine continuous_induced_rng.2 ?_
  have h := continuous_levelProductDefect Φ hΦ hΦs a (Module.Free.chooseBasis K L)
  have hval : Continuous fun p : Subalgebra.center K Û × Subalgebra.center K Û ↦
      ((p.1 : Û), (p.2 : Û)) := continuous_subtypeVal.prodMap continuous_subtypeVal
  exact ((h.comp (hval.comp continuous_swap)).sub (h.comp hval)).congr fun p ↦
    (AlgHom.centerDividedCommutator_eq_sectionProductDefect_sub _ _ _ _ _ p.1 p.2).symm

end TauCeti.CurrentAlgebra
