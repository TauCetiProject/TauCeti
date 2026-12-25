/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.LevelDeformation.Expansion
public import TauCeti.RingTheory.HochschildCohomology.Bimodule
import Mathlib.Tactic.NoncommRing

/-!
# The product defect of the ordered PBW section

Let `s : Û_a → A_ℏ` be the ordered PBW section of the specialization `π : A_ℏ → Û_a` at `ℏ = 0` of
the deformation in the level of the completed enveloping algebra at the central value `a`, over a
field (`TauCeti.CurrentAlgebra.levelSection`). The section is in general multiplicative only
modulo `ℏ`. This file studies its **product defect**

`δ(z, w) = (s(z w) - s(z) s(w)) / ℏ mod ℏ`,

a bilinear map `Û_a × Û_a → Û_a` (`TauCeti.CurrentAlgebra.levelProductDefect`). It is jointly
continuous, vanishes if one of the arguments is `1`, and is a Hochschild `2`-cocycle of `Û_a`, by
associativity of `A_ℏ`: it describes `A_ℏ` modulo `ℏ²` on the vector space `Û_a ⊕ ℏ Û_a`.

Its antisymmetrization does not depend on the chosen section on central elements, where it is the
bracket `{z, w} = [z', w'] / ℏ mod ℏ` defined by the deformation:
`{z, w} = δ(w, z) - δ(z, w)`. This expresses the bracket through continuous maps which are defined
on all of `Û_a`, so the bracket is jointly continuous on the center. On two currents `u` and `v` the
antisymmetrization is the residue pairing `Res(u dv)`, the coefficient of `K` in their bracket.

## Main definitions

* `TauCeti.CurrentAlgebra.levelProductDefect`: the product defect `δ`.

## Main results

* `TauCeti.CurrentAlgebra.levelProductDefect_eq_levelSpecialization`: `δ(z, w) = π q` for any `q`
  with `ℏ q = s(z w) - s(z) s(w)`.
* `TauCeti.CurrentAlgebra.exists_levelSection_mul_levelSection_eq`: the product `s(z) s(w)` modulo
  `ℏ²`.
* `TauCeti.CurrentAlgebra.continuous_levelProductDefect`: joint continuity.
* `TauCeti.CurrentAlgebra.levelProductDefect_mem_hochschildBimoduleCocycles`: the product defect is
  a Hochschild `2`-cocycle.
* `TauCeti.CurrentAlgebra.levelProductDefect_envelopingι_sub`: the antisymmetrization on currents.
* `TauCeti.CurrentAlgebra.completedCenterBracket_eq_levelProductDefect_sub`,
  `TauCeti.CurrentAlgebra.continuous_completedCenterBracket`: the bracket on the center through the
  product defect, and its joint continuity.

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
a bilinear map. Since `s(z w)` has no coefficient of `ℏ`, it is the negative of the coefficient of
`ℏ` in `s(z) s(w)`; the defining formula is
`TauCeti.CurrentAlgebra.levelProductDefect_eq_levelSpecialization`. -/
def levelProductDefect : Û →ₗ[K] Û →ₗ[K] Û :=
  LinearMap.mk₂ K (fun z w ↦ -levelCoeff Φ hΦ hΦs a b 1 (s z * s w))
    (fun z z' w ↦ by simp only [map_add, add_mul, neg_add])
    (fun r z w ↦ by simp only [map_smul, smul_mul_assoc, smul_neg])
    (fun z w w' ↦ by simp only [map_add, mul_add, neg_add])
    (fun r z w ↦ by simp only [map_smul, mul_smul_comm, smul_neg])

local notation "δ" => levelProductDefect Φ hΦ hΦs a b

variable {Φ hΦ hΦs a b}

/-- The product defect is the negative of the coefficient of `ℏ` in `s(z) s(w)`. -/
theorem levelProductDefect_apply (z w : Û) :
    δ z w = -levelCoeff Φ hΦ hΦs a b 1 (s z * s w) :=
  (rfl)

/-- The section is multiplicative modulo `ℏ`. -/
theorem exists_levelParameter_mul_eq_levelSection_mul_sub (z w : Û) :
    ∃ q, ℏ * q = s (z * w) - s z * s w := by
  obtain ⟨q, hq⟩ := levelSpecialization_eq_zero_iff.1
    (show π (s (z * w) - s z * s w) = 0 by simp)
  exact ⟨q, hq.symm⟩

/-- **The product defect is computed by division by `ℏ`**: `δ(z, w)` is the specialization of the
solution `q` of `ℏ q = s(z w) - s(z) s(w)`. -/
theorem levelProductDefect_eq_levelSpecialization {z w : Û} {q : Aℏ}
    (h : ℏ * q = s (z * w) - s z * s w) : δ z w = π q := by
  have h1 := congrArg (levelCoeff Φ hΦ hΦs a b 1) h
  rw [levelCoeff_succ_levelParameter_mul, levelCoeff_zero, map_sub,
    levelCoeff_succ_levelSection, zero_sub] at h1
  exact h1.symm

/-- **The product to first order in `ℏ`**: `s(z) s(w) = s(z w) - ℏ s(δ(z, w))` modulo `ℏ²`. -/
theorem exists_levelSection_mul_levelSection_eq (z w : Û) :
    ∃ q, s z * s w = s (z * w) - ℏ * s (δ z w) + ℏ ^ 2 * q := by
  refine ⟨(levelDivision Φ hΦ hΦs a b ^ 2) (s z * s w), ?_⟩
  conv_lhs => rw [eq_sum_levelParameter_pow_mul_levelSection_add (b := b) (s z * s w) 2]
  simp [Finset.sum_range_succ, levelProductDefect_apply, sub_eq_add_neg]

/-- The product defect vanishes if the first argument is `1`. -/
@[simp]
theorem levelProductDefect_one_left (z : Û) : δ 1 z = 0 := by
  simp [levelProductDefect_apply]

/-- The product defect vanishes if the second argument is `1`. -/
@[simp]
theorem levelProductDefect_one_right (z : Û) : δ z 1 = 0 := by
  simp [levelProductDefect_apply]

variable (Φ hΦ hΦs a b) in
/-- **The product defect is jointly continuous.** -/
theorem continuous_levelProductDefect : Continuous fun p : Û × Û ↦ δ p.1 p.2 := by
  simp only [levelProductDefect_apply]
  fun_prop

variable (Φ hΦ hΦs a b) in
/-- **The product defect is a Hochschild `2`-cocycle** of `Û_a` with coefficients in `Û_a`, by
associativity of `A_ℏ`. -/
theorem levelProductDefect_mem_hochschildBimoduleCocycles :
    (MultilinearMap.ofSubsingletonₗ K (RingHom.id K) Û Û (0 : Fin 1) ∘ₗ δ).uncurryLeft ∈
      hochschildBimoduleCocycles K Û Û 2 := by
  refine (mem_hochschildBimoduleCocycles_two_iff _).2 fun x y z ↦ ?_
  suffices h : x * δ y z - δ (x * y) z + δ x (y * z) - δ x y * z = 0 by
    simpa [LinearMap.uncurryLeft_apply, Fin.tail] using h
  obtain ⟨p, hp⟩ := exists_levelParameter_mul_eq_levelSection_mul_sub (b := b) y z
  obtain ⟨q, hq⟩ := exists_levelParameter_mul_eq_levelSection_mul_sub (b := b) (x * y) z
  obtain ⟨r, hr⟩ := exists_levelParameter_mul_eq_levelSection_mul_sub (b := b) x (y * z)
  obtain ⟨t, ht⟩ := exists_levelParameter_mul_eq_levelSection_mul_sub (b := b) x y
  have hc : ℏ * s x = s x * ℏ :=
    (Subalgebra.mem_center_iff.1 (levelParameter_mem_center Φ hΦ hΦs a) _).symm
  have h : s x * p - q + r - t * s z = 0 := isLeftRegular_levelParameter Φ hΦ hΦs a <| by
    have hp' : ℏ * (s x * p) = s x * (s (y * z) - s y * s z) := by
      rw [← mul_assoc, hc, mul_assoc, hp]
    have ht' : ℏ * (t * s z) = (s (x * y) - s x * s y) * s z := by rw [← mul_assoc, ht]
    simp only [mul_sub ℏ, mul_add ℏ, mul_zero, hp', hq, hr, ht', mul_assoc x y z]
    noncomm_ring
  simpa [levelProductDefect_eq_levelSpecialization hp, levelProductDefect_eq_levelSpecialization hq,
    levelProductDefect_eq_levelSpecialization hr, levelProductDefect_eq_levelSpecialization ht]
    using congrArg π h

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
  rw [levelProductDefect_apply, levelProductDefect_apply, neg_sub_neg, ← map_sub]
  simp only [levelSection_envelopingι]
  rw [toLevelDeformation_ι_ofProd_mul_sub_mul]
  simp only [map_add, map_smul, hs, h1, hℏ, Algebra.algebraMap_eq_smul_one, smul_zero, zero_add]

/-- **The bracket on the center is the antisymmetrized product defect**:
`{z, w} = δ(w, z) - δ(z, w)`. -/
theorem completedCenterBracket_eq_levelProductDefect_sub
    (z w : Subalgebra.center K Û) :
    (completedCenterBracket Φ hΦ hΦs a z w : Û) = δ w z - δ z w := by
  obtain ⟨p, hp⟩ := exists_levelParameter_mul_eq_levelSection_mul_sub (b := b) (w : Û) z
  obtain ⟨q, hq⟩ := exists_levelParameter_mul_eq_levelSection_mul_sub (b := b) (z : Û) w
  rw [levelProductDefect_eq_levelSpecialization hp, levelProductDefect_eq_levelSpecialization hq,
    ← map_sub]
  refine completedCenterBracket_eq_levelSpecialization (levelSpecialization_levelSection (b := b) _)
    (levelSpecialization_levelSection (b := b) _) ?_
  rw [mul_sub, hp, hq, Subalgebra.mem_center_iff.1 z.property]
  abel

variable (Φ hΦ hΦs a) in
/-- **The bracket on the center is jointly continuous.** -/
theorem continuous_completedCenterBracket :
    Continuous fun p : Subalgebra.center K Û × Subalgebra.center K Û ↦
      completedCenterBracket Φ hΦ hΦs a p.1 p.2 := by
  let _ : LinearOrder (Module.Free.ChooseBasisIndex K L) := IsWellOrder.linearOrder WellOrderingRel
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def,
    completedCenterBracket_eq_levelProductDefect_sub (b := Module.Free.chooseBasis K L)]
  have h := continuous_levelProductDefect Φ hΦ hΦs a (Module.Free.chooseBasis K L)
  have hval : Continuous fun p : Subalgebra.center K Û × Subalgebra.center K Û ↦
      ((p.1 : Û), (p.2 : Û)) := continuous_subtypeVal.prodMap continuous_subtypeVal
  exact (h.comp (hval.comp continuous_swap)).sub (h.comp hval)

end TauCeti.CurrentAlgebra
