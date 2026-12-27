/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.Chain.Basic

import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Map

/-!
# He's comparison of affine Deligne–Lusztig points through chains

Let `σ` be an automorphism of a group `H` preserving a subgroup `I`, let `b ∈ H`, and let `F` be the
permutation `gI ↦ bσ(g)I` of `H ⧸ I`. He compares the affine Deligne–Lusztig varieties of
`w = w₁AB` and of `ad` through five spaces of chains of flags, where `σ(cd)` occurs in the product
of the double cosets of `B` and `σ(w₁)`, and `σ(a)` in the product of those of `A` and `σ(c)`. This
file carries out the comparison on points, for arbitrary elements of `H` with these properties. In
terms of `TauCeti.ADLV.threeStepChains`, its subsets with a prescribed span and
`TauCeti.ADLV.twoStepChains`, the five spaces are

* `X₁`: the chains `g₁ →_A g₃ →_B g₂ →_{σ(w₁)} F g₁`;
* `X₂`: the chains in `X₁` such that `g₃, F g₁` are in the relative position of `σ(cd)`;
* `X₃`: the chains `g₁ →_A g₃ →_{σ(c)} g₄ →_{σ(d)} F g₁`;
* `X₄`: the chains in `X₃` such that `g₁, g₄` are in the relative position of `σ(a)`;
* `X₅`: the chains `g₁ →_{σ(a)} g₄ →_{σ(d)} F g₁`.

If the products `AB`, `w₁(AB)`, `cd` and `ad` are exact in the sense of `DoubleCoset.IsExactMul`,
then `X₁` is in bijection with the points for `w₁AB` and `X₅` with those for `ad`. The inclusions
`X₂ ⊆ X₁` and `X₄ ⊆ X₃` are in general strict. The map `X₂ → X₃` keeps `g₁` and `g₃` and replaces
`g₂` by the coset `g₄` determined by them, and the map `X₄ → X₅` forgets `g₃`. Both are surjective,
so a point for `ad` gives a point for `w₁AB`.

In He's application `I` is an Iwahori subgroup, `w₁`, `A`, `B`, `c`, `d` represent elements of the
Iwahori–Weyl group, `d` is a translation, and `a` represents the Demazure product `σ⁻¹(A) ⋆ c`.

## Main results

* `TauCeti.ADLV.bijOn_threeStepChains_affineDeligneLusztigPoints`: `X₁` and the points for `w₁AB`.
* `TauCeti.ADLV.existsUnique_mem_threeStepChains_of_mem_threeStepChainsRight` and
  `TauCeti.ADLV.exists_mem_threeStepChainsRight_of_mem_threeStepChains`: the surjection `X₂ → X₃`.
* `TauCeti.ADLV.image_threeStepChainsLeft`, in the file on chains: the surjection `X₄ → X₅`.
* `TauCeti.ADLV.bijOn_twoStepChains_affineDeligneLusztigPoints`: `X₅` and the points for `ad`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_nonempty`: if there is a point for `ad`, then
  there is one for `w₁AB`.

## References

* [He21] X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*,
  Forum Math. Pi 9 (2021), e9, §5.4.
-/

public section

open DoubleCoset

open scoped Pointwise

namespace TauCeti.ADLV

variable {H : Type*} [Group H] {σ : H ≃* H} {I : Subgroup H} {hI : I.map (σ : H →* H) = I} {b : H}
  {w₁ A B c d a : H}

local notation "F" => twistedTranslation σ hI b

/-- **The space `X₁`.** If the products `AB` and `w₁(AB)` are exact, then
`(g₁, g₃, g₂) ↦ F⁻¹ g₂` is a bijection from the chains `g₁ →_A g₃ →_B g₂ →_{σ(w₁)} F g₁` to the
affine Deligne–Lusztig points for `w₁AB`. -/
theorem bijOn_threeStepChains_affineDeligneLusztigPoints (hAB : IsExactMul I A B)
    (hw : IsExactMul I w₁ (A * B)) :
    Set.BijOn (fun x ↦ (F).symm x.2.2) (threeStepChains σ hI b A B (σ w₁))
      (affineDeligneLusztigPoints (σ : H →* H) I b (w₁ * (A * B))) := by
  -- Forget `g₃`, undo the rotation of `F⁻¹ g₂ → g₁ → g₂`, and forget `g₁`.
  have hrot := bijOn_rotate_twoStepChains σ hI b w₁ (A * B)
  refine ((bijOn_fst_twoStepChains (hI := hI) hw).comp
    (hrot.symm (g := fun x ↦ ((F).symm x.2, x.1)) ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩)).comp
    (bijOn_threeStepChains_left hAB)

/-- **The map `X₂ → X₃` is defined.** If the product `cd` is exact, then every chain
`g₁ →_A g₃ → g₂ → F g₁` whose last two steps span the relative position of `cd` determines a unique
chain `g₁ →_A g₃ →_c g₄ →_d F g₁` with the same `g₁` and `g₃`. For `X₂` and `X₃` this is applied to
`σ(c)` and `σ(d)` in place of `c` and `d`. -/
theorem existsUnique_mem_threeStepChains_of_mem_threeStepChainsRight {v w : H}
    (hcd : IsExactMul I c d) {g₁ g₃ g₂ : H ⧸ I}
    (h : (g₁, g₃, g₂) ∈ threeStepChainsRight σ hI b A v w (c * d)) :
    ∃! g₄, (g₁, g₃, g₄) ∈ threeStepChains σ hI b A c d := by
  rw [mem_threeStepChainsRight_iff, mem_threeStepChains_iff] at h
  simpa only [mem_threeStepChains_iff, h.1.1, true_and] using hcd.existsUnique_relPosition_eq h.2

/-- **The map `X₂ → X₃` is surjective.** If the product of the double cosets of `c` and `d` is the
double coset of `cd`, and `cd` lies in the product of the double cosets of `v` and `w`, then for
every chain `g₁ →_A g₃ →_c g₄ →_d F g₁` there is a chain `g₁ →_A g₃ →ᵥ g₂ →_w F g₁` with the same
`g₁` and `g₃` whose last two steps span the relative position of `cd`. For `X₂` and `X₃` this is
applied to `σ(c)`, `σ(d)`, `B` and `σ(w₁)` in place of `c`, `d`, `v` and `w`. -/
theorem exists_mem_threeStepChainsRight_of_mem_threeStepChains {v w : H}
    (hcd : doubleCoset c I I * doubleCoset d I I ⊆ doubleCoset (c * d) I I)
    (hvw : c * d ∈ doubleCoset v I I * doubleCoset w I I) {g₁ g₃ g₄ : H ⧸ I}
    (h : (g₁, g₃, g₄) ∈ threeStepChains σ hI b A c d) :
    ∃ g₂, (g₁, g₃, g₂) ∈ threeStepChainsRight σ hI b A v w (c * d) := by
  rw [mem_threeStepChains_iff] at h
  have h' := relPosition_eq_of_mul_subset hcd h.2.1 h.2.2
  obtain ⟨g₂, hg₂⟩ := exists_relPosition_eq_iff.mpr ⟨_, hvw, h'⟩
  exact ⟨g₂, mem_threeStepChainsRight_iff.mpr ⟨mem_threeStepChains_iff.mpr ⟨h.1, hg₂⟩, h'⟩⟩

/-- **The space `X₅`.** If the product `ad` is exact, then `(g₁, g₄) ↦ F⁻¹ g₁` is a bijection from
the chains `g₁ →_{σ(a)} g₄ →_{σ(d)} F g₁` to the affine Deligne–Lusztig points for `ad`. -/
theorem bijOn_twoStepChains_affineDeligneLusztigPoints (had : IsExactMul I a d) :
    Set.BijOn (fun x ↦ (F).symm x.1) (twoStepChains σ hI b (σ a) (σ d))
      (affineDeligneLusztigPoints (σ : H →* H) I b (a * d)) := by
  refine Set.BijOn.comp (t := affineDeligneLusztigPoints (σ : H →* H) I b (σ (a * d))) ?_
    (by simpa using bijOn_fst_twoStepChains (hI := hI) (b := b) (had.map_mulEquiv σ hI))
  refine ⟨fun q hq ↦ ?_, (F).symm.injective.injOn, fun q hq ↦ ⟨F q, ?_, by simp⟩⟩
  · rwa [← twistedTranslation_mem_affineDeligneLusztigPoints_iff σ hI, Equiv.apply_symm_apply]
  · rwa [twistedTranslation_mem_affineDeligneLusztigPoints_iff]

/-- **He's comparison on points.** Let the products of the double cosets of `A` and `B`, of `w₁` and
`AB`, and of `c` and `d` be single double cosets. Let `σ(cd)` lie in the product of the double
cosets of `B` and `σ(w₁)`, and let `σ(a)` lie in the product of those of `A` and `σ(c)`. If there is
an affine Deligne–Lusztig point for `ad`, then there is one for `w₁AB`. -/
theorem affineDeligneLusztigPoints_nonempty_of_nonempty (hI : I.map (σ : H →* H) = I)
    (hAB : doubleCoset A I I * doubleCoset B I I ⊆ doubleCoset (A * B) I I)
    (hw : doubleCoset w₁ I I * doubleCoset (A * B) I I ⊆ doubleCoset (w₁ * (A * B)) I I)
    (hcd : doubleCoset c I I * doubleCoset d I I ⊆ doubleCoset (c * d) I I)
    (hBw : σ (c * d) ∈ doubleCoset B I I * doubleCoset (σ w₁) I I)
    (hAc : σ a ∈ doubleCoset A I I * doubleCoset (σ c) I I)
    (h : (affineDeligneLusztigPoints (σ : H →* H) I b (a * d)).Nonempty) :
    (affineDeligneLusztigPoints (σ : H →* H) I b (w₁ * (A * B))).Nonempty := by
  obtain ⟨q, hq⟩ := h
  -- A point of `X₅`, since `ad` lies in the product of the double cosets of `a` and `d`.
  have hq' : twistedTranslation σ hI b q ∈ Prod.fst '' twoStepChains σ hI b (σ a) (σ d) := by
    rw [image_fst_twoStepChains]
    refine Set.mem_biUnion (Set.mul_mem_mul (mem_doubleCoset_self I I _)
      (mem_doubleCoset_self I I _)) ?_
    rwa [← map_mul, twistedTranslation_mem_affineDeligneLusztigPoints_iff]
  obtain ⟨x, hx, -⟩ := hq'
  -- Lift it to `X₄ ⊆ X₃`, then to `X₂ ⊆ X₁`.
  rw [← image_threeStepChainsLeft hAc] at hx
  obtain ⟨⟨g₁, g₃, g₄⟩, hy, -⟩ := hx
  have hσ : σ '' (I : Set H) = I := by simpa using congrArg ((↑) : Subgroup H → Set H) hI
  have hcd' : doubleCoset (σ c) I I * doubleCoset (σ d) I I ⊆ doubleCoset (σ c * σ d) I I := by
    simpa [Set.image_mul, image_doubleCoset, hσ] using Set.image_mono (f := σ) hcd
  obtain ⟨g₂, hg₂⟩ := exists_mem_threeStepChainsRight_of_mem_threeStepChains hcd'
    (map_mul σ c d ▸ hBw) (threeStepChainsLeft_subset hy)
  -- Forget `g₃` and rotate, which gives the chain `F⁻¹ g₂ → g₁ → g₂` with steps `w₁` and `AB`.
  have hx₁ := threeStepChainsRight_subset hg₂
  rw [← threeStepChainsLeft_eq hAB] at hx₁
  refine ⟨_, mem_affineDeligneLusztigPoints_of_mem_twoStepChains (hI := hI)
    (q := (twistedTranslation σ hI b).symm g₂) (r := g₁) hw ?_⟩
  rw [← rotate_mem_twoStepChains_iff, Equiv.apply_symm_apply, mem_twoStepChains_iff]
  rw [mem_threeStepChainsLeft_iff, mem_threeStepChains_iff] at hx₁
  exact ⟨hx₁.2, hx₁.1.2.2⟩

end TauCeti.ADLV
