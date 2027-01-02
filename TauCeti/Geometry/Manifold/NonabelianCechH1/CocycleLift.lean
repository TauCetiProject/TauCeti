/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.NonabelianCechH1

/-!
# Lifts of cocycles with central defect

Let `φ : G →* H` be a covering homomorphism of Lie groups with kernel the central subgroup `χ(A)`,
and let `c` be an `H`-valued cocycle on a cover `U` of a manifold, for example the transition
cocycle of a principal `H`-bundle. Lifts `d i j` of the `c i j` to `G` satisfy the cocycle identity
up to a defect, `d j k * d i j = χ (ε i j k) * d i k` (`TauCeti.IsCocycleLift`). The defect `ε` is a
`2`-cocycle with values in `A` (`TauCeti.IsCocycleLift.defect_add`), which represents the
obstruction to lifting `c` to a cocycle with values in `G`. Multiplying the lifts by constants in
the kernel changes it by a coboundary (`TauCeti.IsCocycleLift.twist`), and the lifts form a cocycle
when it vanishes (`TauCeti.IsCocycleLift.isContMDiffGroupCocycle`). For the double cover
`SU(2) → SO(3)` the class of `ε` is the second Stiefel-Whitney class.

On a smooth good cover such lifts always exist (`TauCeti.SmoothGoodCover.exists_isCocycleLift`, in
`TauCeti.Geometry.Manifold.SmoothGoodCover.CocycleLift`).

## Main definitions

* `TauCeti.IsCocycleLift`: a family of `C^n` lifts of a cocycle, with its defect.

## Main results

* `TauCeti.IsCocycleLift.defect_add`: the defect is a cocycle.
* `TauCeti.IsCocycleLift.twist`: the change of the defect under central constants.
* `TauCeti.IsCocycleLift.isContMDiffGroupCocycle`: lifts with vanishing defect form a cocycle.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §1 and Appendix A (the obstruction to lifting a cocycle through a covering of structure groups).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {n : ℕ∞ω}
  {ι B G H A : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [Group H] [AddCommGroup A]

variable (IB IG n) in
/-- **Lifts of a cocycle with central defect.** Let `φ : G →* H` and `χ : A →* G` be homomorphisms,
in applications with `χ` an isomorphism onto a central kernel of `φ`. The family `d` is a lift of
the `H`-valued family `c` on the cover `U`, with defect `ε`, when each `d i j` is `C^n` on
`U i ∩ U j` and lifts `c i j` there, and `d j k * d i j = χ (ε i j k) * d i k` on the triple
overlaps. The group `A` of defects is written additively. -/
structure IsCocycleLift (φ : G →* H) (χ : Multiplicative A →* G) (U : ι → Set B)
    (c : ι → ι → B → H) (d : ι → ι → B → G) (ε : ι → ι → ι → A) : Prop where
  /-- The lifts are `C^n` on the overlaps. -/
  contMDiffOn : ∀ i j, ContMDiffOn IB IG n (d i j) (U i ∩ U j)
  /-- The lifts cover the given family. -/
  map_eq : ∀ i j, ∀ b ∈ U i ∩ U j, φ (d i j b) = c i j b
  /-- The lifts satisfy the cocycle identity up to the defect. -/
  mul_eq : ∀ i j k, ∀ b ∈ U i ∩ U j ∩ U k,
    d j k b * d i j b = χ (.ofAdd (ε i j k)) * d i k b

namespace IsCocycleLift

variable {φ : G →* H} {χ : Multiplicative A →* G} {U : ι → Set B}
    {c : ι → ι → B → H} {d : ι → ι → B → G} {ε : ι → ι → ι → A}

/-- **The defect is a cocycle**: on a nonempty quadruple overlap the defect of a family of lifts
satisfies `ε j k l + ε i j l = ε i k l + ε i j k`, when `χ` is injective with central image. -/
theorem defect_add (h : IsCocycleLift IB IG n φ χ U c d ε) (hχ : Function.Injective χ)
    (hcen : ∀ a g, Commute (χ a) g) {i j k l : ι} {b : B} (hi : b ∈ U i) (hj : b ∈ U j)
    (hk : b ∈ U k) (hl : b ∈ U l) : ε j k l + ε i j l = ε i k l + ε i j k := by
  have h₁ := h.mul_eq i j k b ⟨⟨hi, hj⟩, hk⟩
  have h₂ := h.mul_eq i k l b ⟨⟨hi, hk⟩, hl⟩
  have h₃ := h.mul_eq j k l b ⟨⟨hj, hk⟩, hl⟩
  have h₄ := h.mul_eq i j l b ⟨⟨hi, hj⟩, hl⟩
  have hassoc : χ (.ofAdd (ε j k l + ε i j l)) * d i l b =
      χ (.ofAdd (ε i k l + ε i j k)) * d i l b := by
    simp only [ofAdd_add, map_mul]
    calc χ (.ofAdd (ε j k l)) * χ (.ofAdd (ε i j l)) * d i l b
        = χ (.ofAdd (ε j k l)) * d j l b * d i j b := by rw [mul_assoc, ← h₄, mul_assoc]
      _ = d k l b * (d j k b * d i j b) := by rw [← h₃, mul_assoc]
      _ = d k l b * χ (.ofAdd (ε i j k)) * d i k b := by rw [h₁, mul_assoc]
      _ = χ (.ofAdd (ε i j k)) * (d k l b * d i k b) := by rw [← (hcen _ _).eq, mul_assoc]
      _ = χ (.ofAdd (ε i j k)) * χ (.ofAdd (ε i k l)) * d i l b := by rw [h₂, mul_assoc]
      _ = χ (.ofAdd (ε i k l)) * χ (.ofAdd (ε i j k)) * d i l b := by rw [(hcen _ _).eq]
  exact Multiplicative.ofAdd.injective (hχ (mul_right_cancel hassoc))

/-- **Twisting changes the defect by a coboundary**: multiplying the lift `d i j` by the central
constant `χ (v i j)` adds `v j k - v i k + v i j` to the defect. -/
theorem twist [ContMDiffMul IG n G] (h : IsCocycleLift IB IG n φ χ U c d ε)
    (hφχ : ∀ a, φ (χ a) = 1)
    (hcen : ∀ a g, Commute (χ a) g) (v : ι → ι → A) :
    IsCocycleLift IB IG n φ χ U c (fun i j b ↦ χ (.ofAdd (v i j)) * d i j b)
      fun i j k ↦ ε i j k + (v j k - v i k + v i j) where
  contMDiffOn i j := contMDiffOn_const.mul (h.contMDiffOn i j)
  map_eq i j b hb := by rw [map_mul, hφχ, one_mul, h.map_eq i j b hb]
  mul_eq i j k b hb := by
    have hcomb (a a' : A) (g : G) :
        χ (.ofAdd a) * (χ (.ofAdd a') * g) = χ (.ofAdd (a + a')) * g := by
      rw [ofAdd_add, map_mul, mul_assoc]
    rw [hcomb, mul_assoc, ← mul_assoc (d j k b), ← (hcen _ (d j k b)).eq, mul_assoc,
      h.mul_eq i j k b hb, hcomb, hcomb]
    congr 3
    abel

/-- Lifts whose defect vanishes on the triple overlaps form a cocycle. -/
theorem isContMDiffGroupCocycle (h : IsCocycleLift IB IG n φ χ U c d ε)
    (hε : ∀ i j k, ∀ b ∈ U i ∩ U j ∩ U k, ε i j k = 0) :
    IsContMDiffGroupCocycle IB IG n U d where
  mul_eq i j k b hb := by rw [h.mul_eq i j k b hb, hε i j k b hb, ofAdd_zero, map_one, one_mul]
  contMDiffOn := h.contMDiffOn

end IsCocycleLift

end TauCeti
