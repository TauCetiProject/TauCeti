/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.PartitionOfUnity

/-!
# Every Čech one-cocycle of closed one-forms comes from a closed two-form

Let `B` be a Hausdorff σ-compact manifold modelled on a finite-dimensional space, and let `Z¹` be
the sheaf of closed one-forms on `B` (`TauCeti.closedFormModPresheaf J fun _ ↦ ⊥`). A closed
two-form `η` with local primitives `α i` on the members `U i` of a cover determines the Čech
one-cocycle `[α j - α i]` with values in `Z¹` (`TauCeti.primitiveCocycle`), whose class only
depends on the de Rham class of `η` and vanishes exactly when `η` is exact
(`TauCeti.toHomology_primitiveCocycle_bot_eq_zero_iff`). This file proves the converse direction
of the Čech–de Rham comparison `H²_dR(B) ≅ H¹(B; Z¹)`: every one-cocycle `c` of `Z¹` on an open
cover `U` of `B` is, on a shrinking `V i ⊆ U i` of the cover, the primitive cocycle of a closed
two-form (`TauCeti.exists_primitiveCochain_eq_cochainsMap₁`).

The proof is the partition-of-unity argument of Bott and Tu. Choose a smooth partition of unity
`ρ` subordinate to `U`. On `U i` the one-form `Σₖ ρₖ c k i` satisfies

`Σₖ ρₖ c k j - Σₖ ρₖ c k i = Σₖ ρₖ (c k j - c k i) = Σₖ ρₖ c i j = c i j`

on `U i ∩ U j`, by the cocycle identity `c k j - c k i = c i j` on `U k ∩ U i ∩ U j`. The
primitive cocycle needs global one-forms, so this sum is multiplied by a cutoff function equal to
`1` on the closed support of `ρ i` and supported in `U i`, giving a smooth one-form `α i` on `B`.
On the open set `V i = {ρ i ≠ 0}` the differences `α j - α i = c i j` are closed, so the exterior
derivatives `dα i` agree on the overlaps, and `η = Σᵢ ρᵢ dα i` is a closed two-form equal to
`dα i` on `V i`. Its primitive cochain on the cover `V` is the restriction of `c`.

Since `V` refines `U`, this identifies the class of `c`, restricted to `V`, with the class of `η`
in the Čech cohomology of `V`
(`TauCeti.exists_toHomology_primitiveCocycle_eq_toHomology_cocyclesMap₁`). The statement is made
on a shrinking of the cover because the primitive cocycle uses one-forms defined on all of `B`,
while the one-forms `Σₖ ρₖ c k i` live on the `U i` and need not extend to `B`. Only the
coefficient sheaf `Z¹` is treated: modulo a nonzero family of subgroups `Λ`, as for the period
lattices of a Lagrangian torus fibration, a cocycle of `Z¹/Λ` need not come from a two-form.

## Main results

* `TauCeti.exists_primitiveCochain_eq_cochainsMap₁`: a one-cocycle of `Z¹` on an open cover is,
  on a shrinking of the cover, the primitive cocycle of a closed two-form.
* `TauCeti.exists_toHomology_primitiveCocycle_eq_toHomology_cocyclesMap₁`: the same statement for
  classes in degree one Čech cohomology, the surjectivity half of `H²_dR(B) ≅ H¹(B; Z¹)`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Section 8 (the Čech–de Rham isomorphism), in particular Proposition 8.5
  (the generalized Mayer–Vietoris principle).
* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Filter Set
open scoped ContDiff Manifold Topology

universe u v w

namespace TauCeti

variable {F : Type v} {H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J ∞ B]

/-! ### Representatives of sections of `Z¹` -/

open Classical in
/-- The covector field of a section `τ` of `Z¹` over an open set `W`: at the points of `W` the
covector whose class modulo `0` the section is, and zero elsewhere. -/
private def sectionRep {W : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) (y : B) : TangentSpace J y →L[ℝ] ℝ :=
  if hy : y ∈ W then QuotientAddGroup.quotientBot (closedFormModPresheaf.val τ ⟨y, hy⟩) else 0

/-- Near each point of `W`, the covector field of a section of `Z¹` over `W` is the section of a
smooth one-form closed near that point. -/
private theorem exists_eventually_sectionRep_eq {W : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) {y : B} (hy : y ∈ W) :
    ∃ γ : SmoothForm J B ℝ 1, (∀ᶠ z in 𝓝 y, (mextDerivₗ J 1 γ).val z = 0) ∧
      ∀ᶠ z in 𝓝 y, sectionRep τ z = SmoothForm.degreeOneEquiv γ z := by
  obtain ⟨γ, hγ, hτγ⟩ := closedFormModPresheaf.exists_eventually_val_eq τ ⟨y, hy⟩
  rw [nhds_subtype, eventually_comap] at hτγ
  refine ⟨γ, hγ, (hτγ.and (W.isOpen.mem_nhds hy)).mono fun z hz ↦ ?_⟩
  have hzW : z ∈ W := hz.2
  rw [sectionRep, dite_eq_left hzW, ← AddEquiv.eq_symm_apply,
    QuotientAddGroup.quotientBot_symm_apply]
  exact hz.1 ⟨z, hzW⟩ rfl

/-- The covector field of a section of `Z¹` over `W` is smooth at every point of `W`. -/
private theorem contMDiffAt_sectionRep {W : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op W)) {y : B} (hy : y ∈ W) :
    ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun z ↦ Bundle.TotalSpace.mk' (F →L[ℝ] ℝ) z (sectionRep τ z)) y := by
  obtain ⟨γ, -, hγ⟩ := exists_eventually_sectionRep_eq τ hy
  exact ((SmoothForm.degreeOneEquiv γ).contMDiff y).congr_of_eventuallyEq
    (hγ.mono fun z hz ↦ congrArg (Bundle.TotalSpace.mk' (F →L[ℝ] ℝ) z) hz)

/-! ### The partition-of-unity primitives -/

section Construction

variable {ι : Type w} {U : ι → Opens (TopCat.of B)}
  (c : Topology.CechOne.cocycles₁
    (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) U)
  (ρ : SmoothPartitionOfUnity ι J B univ) (f : ι → B → ℝ)

/-- The covector field `f i • Σₖ ρₖ c k i`: the partition-of-unity primitive of the cocycle `c` on
`U i`, multiplied by the cutoff function `f i`. -/
private def cutoffPrimitive (i : ι) (y : B) : TangentSpace J y →L[ℝ] ℝ :=
  ∑ᶠ k, (f i y * ρ k y) • sectionRep (c.val k i) y

variable {c ρ f}

/-- The covector field `f i • Σₖ ρₖ c k i` is smooth when `f i` is smooth and supported in `U i`
and `ρ` is subordinate to `U`. -/
private theorem contMDiff_cutoffPrimitive (hρ : ρ.IsSubordinate fun i ↦ (U i : Set B))
    (hf : ∀ i, ContMDiff J 𝓘(ℝ) ∞ (f i)) (hfU : ∀ i, tsupport (f i) ⊆ U i) (i : ι) :
    ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' (F →L[ℝ] ℝ) y (cutoffPrimitive c ρ f i y)) := by
  refine ContMDiff.finsum_section_of_locallyFinite
    (t := fun k y ↦ (f i y * ρ k y) • sectionRep (c.val k i) y) ?_ fun k ↦ ?_
  · refine ρ.locallyFinite.subset fun k y hy ↦ ?_
    exact right_ne_zero_of_mul (left_ne_zero_of_smul hy)
  · -- The product `f i * ρ k` is supported in `U k ∩ U i`, where the representative is smooth.
    refine ContMDiffOn.smul_section_of_tsupport (u := ((U k ⊓ U i : Opens (TopCat.of B)) : Set B))
      (ψ := fun y ↦ f i y * ρ k y) ((hf i).mul (ρ k).contMDiff).contMDiffOn
      (U k ⊓ U i).isOpen
      (subset_inter (tsupport_mul_subset_right.trans (hρ k))
        (tsupport_mul_subset_left.trans (hfU i)))
      fun y hy ↦ (contMDiffAt_sectionRep _ hy).contMDiffWithinAt

/-- Where the cutoff `f i` is `1`, the covector field `f i • Σₖ ρₖ c k i` is the finite sum
`Σₖ ρₖ c k i` over the indices whose bump does not vanish. -/
private theorem cutoffPrimitive_eq_sum {i : ι} {y : B} (hfy : f i y = 1) :
    cutoffPrimitive c ρ f i y =
      ∑ k ∈ ρ.finsupport y, ρ k y • sectionRep (c.val k i) y := by
  rw [cutoffPrimitive, ρ.sum_finsupport_smul_eq_finsum y fun k _ ↦ sectionRep (c.val k i) y]
  simp only [hfy, one_mul]

/-- **The cocycle identity at a point**: `c k j - c k i = c i j` at a point of
`U k ∩ U i ∩ U j`. -/
private theorem sectionRep_sub_sectionRep {i j k : ι} {y : B} (hk : y ∈ U k) (hi : y ∈ U i)
    (hj : y ∈ U j) :
    sectionRep (c.val k j) y - sectionRep (c.val k i) y = sectionRep (c.val i j) y := by
  have hc := congrArg (closedFormModPresheaf.val · ⟨y, show y ∈ U k ⊓ U i ⊓ U j from
    ⟨⟨hk, hi⟩, hj⟩⟩)
    ((Topology.CechOne.mem_cocycles₁_iff _ U).1 c.property k i j)
  simp only [closedFormModPresheaf_add_apply, closedFormModPresheaf_sub_apply,
    closedFormModPresheaf_map_apply, closedFormModPresheaf_zero_apply] at hc
  have hki : y ∈ U k ⊓ U i := ⟨hk, hi⟩
  have hkj : y ∈ U k ⊓ U j := ⟨hk, hj⟩
  have hij : y ∈ U i ⊓ U j := ⟨hi, hj⟩
  rw [sectionRep, sectionRep, sectionRep, dite_eq_left hki, dite_eq_left hkj, dite_eq_left hij,
    ← map_sub]
  congr 1
  rw [eq_comm, ← sub_eq_zero, ← hc]
  abel

variable (hρ : ρ.IsSubordinate fun i ↦ (U i : Set B))
include hρ

/-- On the set where both cutoffs are `1`, the difference of the covector fields
`f j • Σₖ ρₖ c k j` and `f i • Σₖ ρₖ c k i` is the cocycle `c i j`. -/
private theorem cutoffPrimitive_sub_cutoffPrimitive {i j : ι} {y : B} (hi : y ∈ U i)
    (hj : y ∈ U j) (hfi : f i y = 1) (hfj : f j y = 1) :
    cutoffPrimitive c ρ f j y - cutoffPrimitive c ρ f i y = sectionRep (c.val i j) y := by
  rw [cutoffPrimitive_eq_sum hfj, cutoffPrimitive_eq_sum hfi, ← Finset.sum_sub_distrib]
  calc ∑ k ∈ ρ.finsupport y, (ρ k y • sectionRep (c.val k j) y - ρ k y • sectionRep (c.val k i) y)
      = ∑ k ∈ ρ.finsupport y, ρ k y • sectionRep (c.val i j) y := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hyk : y ∈ U k :=
          hρ k (subset_tsupport _ ((ρ.mem_finsupport y).1 hk))
        rw [← sectionRep_sub_sectionRep hyk hi hj, smul_sub]
    _ = sectionRep (c.val i j) y := by
        rw [← Finset.sum_smul, ρ.sum_finsupport y (mem_univ y), one_smul]

variable {hf : ∀ i, ContMDiff J 𝓘(ℝ) ∞ (f i)} {hfU : ∀ i, tsupport (f i) ⊆ U i}

variable (c hf hfU) in
/-- The smooth one-form on `B` of the covector field `f i • Σₖ ρₖ c k i`. -/
private def cutoffForm (i : ι) : SmoothForm J B ℝ 1 :=
  SmoothForm.degreeOneEquiv.symm ⟨cutoffPrimitive c ρ f i, contMDiff_cutoffPrimitive hρ hf hfU i⟩

/-- The one-form `α i` evaluates as the covector field `f i • Σₖ ρₖ c k i`. -/
private theorem degreeOneEquiv_cutoffForm (i : ι) (y : B) :
    SmoothForm.degreeOneEquiv (cutoffForm c hρ hf hfU i) y = cutoffPrimitive c ρ f i y := by
  rw [cutoffForm, LinearEquiv.apply_symm_apply, ContMDiffSection.coeFn_mk]

/-- Where both cutoffs are `1`, the difference of the one-forms `α j - α i` is `c i j`. -/
private theorem degreeOneEquiv_cutoffForm_sub {i j : ι} {y : B} (hi : y ∈ U i) (hj : y ∈ U j)
    (hfi : f i y = 1) (hfj : f j y = 1) :
    SmoothForm.degreeOneEquiv (cutoffForm c hρ hf hfU j - cutoffForm c hρ hf hfU i) y =
      sectionRep (c.val i j) y := by
  rw [SmoothForm.degreeOneEquiv_sub_apply, degreeOneEquiv_cutoffForm, degreeOneEquiv_cutoffForm,
    cutoffPrimitive_sub_cutoffPrimitive hρ hi hj hfi hfj]

/-- **The primitives have the same exterior derivative on the overlaps.** If the cutoffs are `1`
wherever the bumps do not vanish, then at a point where `ρ i` and `ρ j` do not vanish,
`dα i = dα j`: near that point `α j - α i` is the closed one-form `c i j`. -/
private theorem mextDerivₗ_cutoffForm_eq (hf1 : ∀ i y, ρ i y ≠ 0 → f i y = 1) {i j : ι} {y : B}
    (hi : ρ i y ≠ 0) (hj : ρ j y ≠ 0) :
    (mextDerivₗ J 1 (cutoffForm c hρ hf hfU j)).val y =
      (mextDerivₗ J 1 (cutoffForm c hρ hf hfU i)).val y := by
  have hiU : y ∈ U i := hρ i (subset_tsupport _ hi)
  have hjU : y ∈ U j := hρ j (subset_tsupport _ hj)
  obtain ⟨γ, hγ, hcγ⟩ := exists_eventually_sectionRep_eq (c.val i j) (show y ∈ U i ⊓ U j from
    ⟨hiU, hjU⟩)
  -- Near `y`, both bumps are nonzero, so `α j - α i` is the closed one-form `γ`.
  have hnhds : ∀ᶠ z in 𝓝 y, ρ i z ≠ 0 ∧ ρ j z ≠ 0 :=
    Filter.Eventually.and ((ρ i).contMDiff.continuous.isOpen_support.mem_nhds hi)
      ((ρ j).contMDiff.continuous.isOpen_support.mem_nhds hj)
  have hαγ : ∀ᶠ z in 𝓝 y,
      (cutoffForm c hρ hf hfU j - cutoffForm c hρ hf hfU i).val z = γ.val z :=
    (hnhds.and hcγ).mono fun z hz ↦ SmoothForm.degreeOneEquiv_apply_inj.1 <| by
      rw [degreeOneEquiv_cutoffForm_sub hρ (hρ i (subset_tsupport _ hz.1.1))
        (hρ j (subset_tsupport _ hz.1.2)) (hf1 i z hz.1.1) (hf1 j z hz.1.2), hz.2]
  have hd : (mextDerivₗ J 1 (cutoffForm c hρ hf hfU j - cutoffForm c hρ hf hfU i)).val y = 0 := by
    rw [mextDerivₗ_apply, mextDeriv_congr_of_eventuallyEq hαγ, ← mextDerivₗ_apply]
    exact hγ.self_of_nhds
  rwa [SmoothForm.mextDerivₗ_sub_apply, sub_eq_zero] at hd

variable (c hf hfU) in
/-- The two-form `Σᵢ ρᵢ dα i` glued from the exterior derivatives of the primitives. -/
private def gluedForm : SmoothForm J B ℝ 2 :=
  ⟨fun y ↦ ∑ i ∈ ρ.finsupport y, ρ i y • (mextDerivₗ J 1 (cutoffForm c hρ hf hfU i)).val y,
    (isSmoothForm_sum_finsupport_smul hρ (fun i ↦ (U i).isOpen) contMDiff_id
      fun i x _ ↦ (mextDerivₗ J 1 (cutoffForm c hρ hf hfU i)).contMDiff x).mem_smoothBundleForms⟩

private theorem gluedForm_apply (y : B) :
    (gluedForm c hρ hf hfU).val y =
      ∑ i ∈ ρ.finsupport y, ρ i y • (mextDerivₗ J 1 (cutoffForm c hρ hf hfU i)).val y :=
  (rfl)

/-- Where `ρ i` does not vanish, the glued two-form is `dα i`. -/
private theorem gluedForm_apply_of_ne_zero (hf1 : ∀ i y, ρ i y ≠ 0 → f i y = 1) {i : ι} {y : B}
    (hi : ρ i y ≠ 0) :
    (gluedForm c hρ hf hfU).val y = (mextDerivₗ J 1 (cutoffForm c hρ hf hfU i)).val y := by
  rw [gluedForm_apply, Finset.sum_congr rfl fun k hk ↦ by
      rw [mextDerivₗ_cutoffForm_eq hρ hf1 hi ((ρ.mem_finsupport y).1 hk)],
    ← Finset.sum_smul, ρ.sum_finsupport y (mem_univ y), one_smul]

/-- The glued two-form is closed, being near every point the exterior derivative `dα i`. -/
private theorem isClosed_gluedForm (hf1 : ∀ i y, ρ i y ≠ 0 → f i y = 1) :
    (gluedForm c hρ hf hfU).IsClosed := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro y
  obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ y)
  have hη : ∀ᶠ z in 𝓝 y,
      (gluedForm c hρ hf hfU).val z = (mextDerivₗ J 1 (cutoffForm c hρ hf hfU i)).val z :=
    Filter.mem_of_superset ((ρ i).contMDiff.continuous.isOpen_support.mem_nhds hi.ne')
      fun z hz ↦ gluedForm_apply_of_ne_zero hρ hf1 hz
  rw [mextDeriv_congr_of_eventuallyEq hη, mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv,
    Pi.zero_apply]

end Construction

/-! ### Surjectivity of the Čech–de Rham map -/

variable [FiniteDimensional ℝ F] [T2Space B] [SigmaCompactSpace B]

/-- **Every Čech one-cocycle of closed one-forms is a primitive cocycle on a shrinking of the
cover.** Let `c` be a one-cocycle of the sheaf `Z¹` of closed one-forms on an open cover `U` of
`B`. Then there are opens `V i ⊆ U i` still covering `B`, a closed two-form `η` and one-forms
`α i` on `B` with `dα i = η` on `V i`, such that the primitive cocycle `[α j - α i]` of `η` on `V`
is the restriction of `c` to `V`. -/
theorem exists_primitiveCochain_eq_cochainsMap₁ {ι : Type w} {U : ι → Opens (TopCat.of B)}
    (hU : ∀ b, ∃ i, b ∈ U i)
    (c : Topology.CechOne.cocycles₁
      (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) U) :
    ∃ (V : ι → Opens (TopCat.of B)) (hVU : ∀ i, V i ≤ U i) (η : SmoothForm J B ℝ 2)
      (α : ι → SmoothForm J B ℝ 1)
      (hα : ∀ i, ∀ y ∈ V i, (mextDerivₗ J 1 (α i)).val y = η.val y),
      (∀ b, ∃ i, b ∈ V i) ∧ η.IsClosed ∧
        primitiveCochain (fun _ ↦ ⊥) V α η hα =
          Topology.CechOne.cochainsMap₁
            (⟨id, fun i ↦ homOfLE (hVU i)⟩ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U)
            (c : ∀ i j, (closedFormModPresheaf J fun _ ↦ ⊥).obj (op (U i ⊓ U j))) := by
  have : LocallyCompactSpace H := J.locallyCompactSpace
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace H B
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate J isClosed_univ
    (fun i ↦ (U i : Set B)) (fun i ↦ (U i).isOpen) fun b _ ↦ mem_iUnion.2 (hU b)
  -- Cutoff functions equal to `1` on the closed support of `ρ i` and supported in `U i`.
  have hcut (i : ι) : ∃ g : B → ℝ, ContMDiff J 𝓘(ℝ) ∞ g ∧ tsupport g ⊆ U i ∧
      ∀ y, ρ i y ≠ 0 → g y = 1 := by
    obtain ⟨W, hWo, hsW, hWU⟩ :=
      normal_exists_closure_subset (isClosed_tsupport (ρ i)) (U i).isOpen (hρ i)
    obtain ⟨g, hg, -, hgW, hg1⟩ :=
      exists_contMDiff_support_eq_eq_one_iff J (n := ⊤) hWo (isClosed_tsupport (ρ i)) hsW
    exact ⟨g, hg, by rw [tsupport, hgW]; exact hWU, fun y hy ↦ (hg1 y).1 (subset_tsupport _ hy)⟩
  choose f hf hfU hf1 using hcut
  -- The shrinking `V i = {ρ i ≠ 0}`.
  let V : ι → Opens (TopCat.of B) :=
    fun i ↦ ⟨Function.support (ρ i), (ρ i).contMDiff.continuous.isOpen_support⟩
  have hVU (i : ι) : V i ≤ U i := fun y hy ↦ hρ i (subset_tsupport _ hy)
  refine ⟨V, hVU, gluedForm c hρ hf hfU, cutoffForm c hρ hf hfU,
    fun i y hy ↦ (gluedForm_apply_of_ne_zero hρ hf1 hy).symm, fun b ↦ ?_,
    isClosed_gluedForm hρ hf1, ?_⟩
  · obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ b)
    exact ⟨i, hi.ne'⟩
  · funext i j
    refine closedFormModPresheaf.ext fun y ↦ ?_
    obtain ⟨hyi, hyj⟩ := y.property
    have hyU : (y : B) ∈ U i ⊓ U j := ⟨hVU i hyi, hVU j hyj⟩
    rw [primitiveCochain_apply, Topology.CechOne.cochainsMap₁_apply,
      closedFormModPresheaf_map_apply, degreeOneEquiv_cutoffForm_sub hρ (hVU i hyi) (hVU j hyj)
        (hf1 i y hyi) (hf1 j y hyj), sectionRep, dite_eq_left hyU,
      ← QuotientAddGroup.quotientBot_symm_apply, AddEquiv.symm_apply_apply]
    -- The refinement `V ≤ U` has the identity as its map of indices.
    rfl

/-- **Surjectivity of the Čech–de Rham map in degree two.** Every class in the degree one Čech
cohomology of an open cover `U` of `B` with values in the sheaf `Z¹` of closed one-forms becomes,
after restriction to a shrinking `V i ⊆ U i` of the cover, the class of the primitive cocycle of a
closed two-form `η` with primitives `α i` on the `V i`. -/
theorem exists_toHomology_primitiveCocycle_eq_toHomology_cocyclesMap₁ {ι : Type u}
    {U : ι → Opens (TopCat.of B)} (hU : ∀ b, ∃ i, b ∈ U i)
    (c : Topology.CechOne.cocycles₁
      (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) U) :
    ∃ (V : ι → Opens (TopCat.of B)) (hVU : ∀ i, V i ≤ U i) (η : SmoothForm J B ℝ 2)
      (α : ι → SmoothForm J B ℝ 1)
      (hα : ∀ i, ∀ y ∈ V i, (mextDerivₗ J 1 (α i)).val y = η.val y),
      (∀ b, ∃ i, b ∈ V i) ∧ η.IsClosed ∧
        Topology.CechOne.toHomology (closedFormModPresheaf J fun _ ↦ ⊥) V
            (primitiveCocycle (fun _ ↦ ⊥) hα) =
          Topology.CechOne.toHomology (closedFormModPresheaf J fun _ ↦ ⊥) V
            (Topology.CechOne.cocyclesMap₁
              (⟨id, fun i ↦ homOfLE (hVU i)⟩ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U)
              c) := by
  obtain ⟨V, hVU, η, α, hα, hV, hη, h⟩ := exists_primitiveCochain_eq_cochainsMap₁ hU c
  refine ⟨V, hVU, η, α, hα, hV, hη, congrArg _ (Subtype.ext ?_)⟩
  rw [coe_primitiveCocycle, Topology.CechOne.cocyclesMap₁_apply_coe]
  exact h

end TauCeti
