/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Affine Deligne–Lusztig point loci

The set `affineDeligneLusztigPoints` lies in the left-coset space `H ⧸ I`, with no normality
assumption on `I`. We use `MonoidHom.twistedConjAction` to define `twistedConjugate`.
The criterion `mem_affineDeligneLusztigPoints_iff` uses invariance of
`DoubleCoset.doubleCoset` under multiplication by subgroup elements.
-/

public section

namespace TauCeti.ADLV

variable {H : Type*} [Group H]

/-- The twisted conjugate of `b` by `g`: the `σ`-twisted action of `g⁻¹` on `b`. -/
def twistedConjugate (σ : H →* H) (b g : H) : H :=
  letI := σ.twistedConjAction.toSMul
  g⁻¹ • b

/-- For the endomorphism `σ`, the twisted conjugate is `g⁻¹ * b * σ g`. -/
@[simp] theorem twistedConjugate_apply (σ : H →* H) (b g : H) :
    twistedConjugate σ b g = g⁻¹ * b * σ g := by
  rw [twistedConjugate, MonoidHom.twistedConjAction_smul, map_inv, inv_inv]

/-- Right multiplication of the conjugating element gives a two-sided translation
of the twisted conjugate. -/
theorem twistedConjugate_mul (σ : H →* H) (b g i : H) :
    twistedConjugate σ b (g * i) = i⁻¹ * twistedConjugate σ b g * σ i := by
  simp only [twistedConjugate_apply, mul_inv_rev, map_mul, mul_assoc]

/-- Right multiplication of the representative by `i ∈ I` preserves the double-coset
condition when `σ i` also lies in `I`. -/
theorem twistedConjugate_mul_iff_mem_stableSubgroup (σ : H →* H) {I : Subgroup H}
    {i : H} (hi : i ∈ I) (hσi : σ i ∈ I) (b w g : H) :
    twistedConjugate σ b (g * i) ∈ DoubleCoset.doubleCoset w I I ↔
      twistedConjugate σ b g ∈ DoubleCoset.doubleCoset w I I := by
  rw [twistedConjugate_mul, DoubleCoset.mul_mem_doubleCoset_iff_right hσi,
    DoubleCoset.mul_mem_doubleCoset_iff (I.inv_mem hi)]

/-- Left cosets with a representative whose twisted conjugate of `b` lies in `I w I`.
For a loop group with Frobenius and an Iwahori subgroup this is the usual affine
Deligne–Lusztig point condition (He, 2014, Definition 1.1). -/
def affineDeligneLusztigPoints (σ : H →* H) (I : Subgroup H) (b w : H) : Set (H ⧸ I) :=
  QuotientGroup.mk '' {g | twistedConjugate σ b g ∈ DoubleCoset.doubleCoset w I I}

/-- For a subgroup `I` preserved by `σ`, membership in the point locus can be checked
on any representative `g` of the left coset. -/
@[simp] theorem mem_affineDeligneLusztigPoints_iff (σ : H →* H) {I : Subgroup H}
    (hσ : Set.MapsTo σ (I : Set H) I) (b w g : H) :
    (g : H ⧸ I) ∈ affineDeligneLusztigPoints σ I b w ↔
      twistedConjugate σ b g ∈ DoubleCoset.doubleCoset w I I := by
  constructor
  · rintro ⟨g', hg', hq⟩
    have hi : g⁻¹ * g' ∈ I := QuotientGroup.eq.mp hq.symm
    have heq : g * (g⁻¹ * g') = g' := mul_inv_cancel_left g g'
    have hmem : twistedConjugate σ b (g * (g⁻¹ * g')) ∈ DoubleCoset.doubleCoset w I I :=
      heq.symm ▸ hg'
    exact (twistedConjugate_mul_iff_mem_stableSubgroup σ hi (hσ hi) b w g).mp hmem
  · intro hg
    exact ⟨g, hg, rfl⟩

end TauCeti.ADLV
