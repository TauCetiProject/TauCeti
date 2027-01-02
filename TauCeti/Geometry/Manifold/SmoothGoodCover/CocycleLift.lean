/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.NonabelianCechH1.CocycleLift
public import TauCeti.Geometry.Manifold.SmoothGoodCover.CoveringLift

/-!
# Lifting cocycles through a covering homomorphism on a good cover

Let `φ : G →* H` be a surjective covering homomorphism of Lie groups with kernel the subgroup
`χ(A)`, and let `c` be an `H`-valued cocycle on a smooth good cover, for example the transition
cocycle of a principal `H`-bundle. The double overlaps are empty or contractible, so the `c i j`
lift to `G`; the triple overlaps are connected, so the defect of these lifts is constant on each of
them. Hence `c` has a family of lifts in the sense of `TauCeti.IsCocycleLift`.

## Main results

* `TauCeti.SmoothGoodCover.exists_isCocycleLift`: existence of lifts on a smooth good cover.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §1 and Appendix A (the obstruction to lifting a cocycle through a covering of structure groups).
-/

public section

open Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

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
`C^n` lifts to `G`, whose defect on each triple overlap is a constant in the kernel. -/
theorem SmoothGoodCover.exists_isCocycleLift {φ : G →* H} (hcov : IsCoveringMap φ)
    (hsurj : Function.Surjective φ)
    (hφ : IsLocalDiffeomorph IG IH n φ) {χ : Multiplicative A →* G} (hχ : χ.range = φ.ker)
    {c : C.Index → C.Index → B → H}
    (hc : IsContMDiffGroupCocycle IB IH n (fun i ↦ (C.openSet i : Set B)) c) :
    ∃ (d : C.Index → C.Index → B → G) (ε : C.Index → C.Index → C.Index → A),
      IsCocycleLift IB IG n φ χ (fun i ↦ (C.openSet i : Set B)) c d ε := by
  classical
  -- The transition functions lift over the double overlaps, by contractibility.
  have hlift (i j : C.Index) : ∃ g : B → G,
      ContMDiffOn IB IG n g ((C.openSet i : Set B) ∩ C.openSet j) ∧
        ∀ b ∈ (C.openSet i : Set B) ∩ C.openSet j, φ (g b) = c i j b := by
    obtain ⟨g, hg, hgc⟩ := C.exists_continuousOn_inter_lift hcov hsurj i j
      (hc.contMDiffOn i j).continuousOn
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

end TauCeti
