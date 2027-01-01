/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.NonabelianCechH1
public import TauCeti.Geometry.Manifold.SmoothGoodCover.ConstantSheaf
public import TauCeti.Topology.Covering.LiftOn
import TauCeti.Geometry.Manifold.Topology

/-!
# Lifting cocycles through a covering homomorphism

Let `φ : G →* H` be a covering homomorphism of Lie groups with kernel the central subgroup `χ(A)`,
and let `c` be an `H`-valued cocycle on a cover `U` of a manifold, for example the transition
cocycle of a principal `H`-bundle. Lifts `d i j` of the `c i j` to `G` satisfy the cocycle identity
up to a defect, `d j k * d i j = χ (ε i j k) * d i k` (`TauCeti.IsCocycleLift`). The defect `ε` is a
`2`-cocycle with values in `A` (`TauCeti.IsCocycleLift.defect_add`), which represents the
obstruction to lifting `c` to a cocycle with values in `G`. Multiplying the lifts by constants in
the kernel changes it by a coboundary (`TauCeti.IsCocycleLift.twist`), and the lifts form a cocycle
when it vanishes (`TauCeti.IsCocycleLift.isContMDiffGroupCocycle`). For the double cover
`SU(2) → SO(3)` the class of `ε` is the second Stiefel-Whitney class.

On a smooth good cover such lifts always exist
(`TauCeti.SmoothGoodCover.exists_isCocycleLift`).

## Main definitions

* `TauCeti.IsCocycleLift`: a family of `C^n` lifts of a cocycle, with its defect.

## Main results

* `TauCeti.IsCocycleLift.defect_add`, `TauCeti.IsCocycleLift.twist`: the defect is a cocycle, and
  its change under central constants.
* `TauCeti.SmoothGoodCover.exists_isCocycleLift`: existence of lifts on a smooth good cover.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §1 and Appendix A (the obstruction to lifting a cocycle through a covering of structure groups).
-/

public section

open Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

section Algebra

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
  refine Multiplicative.ofAdd.injective (hχ (mul_right_cancel (b := d i l b) ?_))
  rw [ofAdd_add, ofAdd_add, map_mul, map_mul, mul_assoc, ← h₄, ← mul_assoc, ← h₃, mul_assoc, h₁,
    (hcen _ _).eq, mul_assoc, ← mul_assoc (d k l b), h₂, mul_assoc, (hcen _ (d i l b)).symm.eq,
    ← mul_assoc]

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

end Algebra

section Existence

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH] {HH : Type*} [TopologicalSpace HH]
  {IH : ModelWithCorners ℝ EH HH} {n : ℕ∞ω}
  {B G H A : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [ChartedSpace HH H] [AddCommGroup A]
  (C : SmoothGoodCover IB (M := B))

/-- **Cocycles on a good cover lift up to a constant defect.** Let `φ : G →* H` be a surjective
covering homomorphism which is a local diffeomorphism of class `C^n`, and let `χ` be a homomorphism
onto its kernel. Then every `C^n` cocycle with values in `H` on a smooth good cover has a family of
`C^n` lifts to `G`, whose defect on each triple overlap is a constant in the kernel: the double
overlaps are simply connected and the triple overlaps are connected. -/
theorem SmoothGoodCover.exists_isCocycleLift {φ : G →* H} (hcov : IsCoveringMap φ)
    (hsurj : Function.Surjective φ)
    (hφ : IsLocalDiffeomorph IG IH n φ) {χ : Multiplicative A →* G} (hχ : χ.range = φ.ker)
    {c : C.Index → C.Index → B → H}
    (hc : IsContMDiffGroupCocycle IB IH n (fun i ↦ (C.openSet i : Set B)) c) :
    ∃ (d : C.Index → C.Index → B → G) (ε : C.Index → C.Index → C.Index → A),
      IsCocycleLift IB IG n φ χ (fun i ↦ (C.openSet i : Set B)) c d ε := by
  classical
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  -- The transition functions lift over the double overlaps, which are empty or contractible.
  have hlift (i j : C.Index) : ∃ g : B → G,
      ContMDiffOn IB IG n g ((C.openSet i : Set B) ∩ C.openSet j) ∧
        ∀ b ∈ (C.openSet i : Set B) ∩ C.openSet j, φ (g b) = c i j b := by
    rcases ((C.openSet i : Set B) ∩ C.openSet j).eq_empty_or_nonempty with h | ⟨b₀, hb₀⟩
    · exact ⟨fun _ ↦ 1, contMDiffOn_const, fun b hb ↦ by simp [h] at hb⟩
    have hs : ((({i, j} : Finset C.Index).inf C.openSet : Opens B) : Set B) =
        (C.openSet i : Set B) ∩ C.openSet j := by simp
    have := (hs ▸ C.contractibleSpace_inf {i, j} (by simp) (hs ▸ ⟨b₀, hb₀⟩) :
      ContractibleSpace ↥((C.openSet i : Set B) ∩ C.openSet j))
    have : SimplyConnectedSpace ↥((C.openSet i : Set B) ∩ C.openSet j) := .ofContractible _
    have : LocallyPathConnectedSpace ↥((C.openSet i : Set B) ∩ C.openSet j) :=
      ((C.openSet i).isOpen.inter (C.openSet j).isOpen).locallyPathConnectedSpace
    obtain ⟨y, hy⟩ := hsurj (c i j b₀)
    obtain ⟨g, hg, -, hgc⟩ :=
      hcov.exists_continuousOn_lift (hc.contMDiffOn i j).continuousOn hb₀ hy
    exact ⟨g, (hφ.comp_contMDiffOn_iff hg).1 ((hc.contMDiffOn i j).congr hgc), hgc⟩
  choose d hd hdc using hlift
  -- On a triple overlap the defect is a continuous map from a connected set to the kernel.
  have hdef (i j k : C.Index) : ∃ a : A,
      ∀ b ∈ (C.openSet i : Set B) ∩ C.openSet j ∩ C.openSet k,
        d j k b * d i j b = χ (.ofAdd a) * d i k b := by
    rcases ((C.openSet i : Set B) ∩ C.openSet j ∩ C.openSet k).eq_empty_or_nonempty with
      h | ⟨b₀, hb₀⟩
    · exact ⟨0, fun b hb ↦ by simp [h] at hb⟩
    have hs : ((({i, j, k} : Finset C.Index).inf C.openSet : Opens B) : Set B) =
        (C.openSet i : Set B) ∩ C.openSet j ∩ C.openSet k := by simp [inter_assoc]
    have hconn : IsPreconnected ((C.openSet i : Set B) ∩ C.openSet j ∩ C.openSet k) :=
      hs ▸ (C.isConnected_inf {i, j, k} (by simp) (hs ▸ ⟨b₀, hb₀⟩)).isPreconnected
    have hker (b) (hb : b ∈ (C.openSet i : Set B) ∩ C.openSet j ∩ C.openSet k) :
        φ (d j k b * d i j b * (d i k b)⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, hdc j k b ⟨hb.1.2, hb.2⟩, hdc i j b hb.1,
        hdc i k b ⟨hb.1.1, hb.2⟩, hc.mul_eq i j k b hb, mul_inv_cancel]
    have hcont : ContinuousOn (fun b ↦ d j k b * d i j b * (d i k b)⁻¹)
        ((C.openSet i : Set B) ∩ C.openSet j ∩ C.openSet k) :=
      (((hd j k).continuousOn.mono (inter_subset_inter_left _ inter_subset_right)).mul
        ((hd i j).continuousOn.mono inter_subset_left)).mul
          ((hd i k).continuousOn.mono (inter_subset_inter_left _ inter_subset_left)).inv
    obtain ⟨a, ha⟩ : d j k b₀ * d i j b₀ * (d i k b₀)⁻¹ ∈ χ.range := by
      rw [hχ]; exact hker b₀ hb₀
    refine ⟨a.toAdd, fun b hb ↦ ?_⟩
    rw [ofAdd_toAdd, ha, ← mul_inv_eq_iff_eq_mul]
    exact hcov.constOn_of_comp hconn hcont
      (fun b hb b' hb' ↦ (hker b hb).trans (hker b' hb').symm) hb hb₀
  choose ε hε using hdef
  exact ⟨d, ε, hd, hdc, hε⟩

end Existence

end TauCeti
