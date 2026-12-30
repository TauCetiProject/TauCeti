/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Data.Finset.NoncommProd
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# The modular character of a product of groups

For locally compact groups `G` and `H` the modular character of `G × H` is
`Δ (g, h) = Δ g * Δ h`, and for a finite family of locally compact groups `G i` the modular
character of `Π i, G i` is `Δ x = ∏ i, Δ (x i)`. In particular finite products of unimodular groups
are unimodular. No countability is assumed, so the product of Borel measures need not be a Borel
measure on the product group.

The analogue for restricted products is `RestrictedProduct.modularCharacter_eq_finprod`.

## Main results

* `MeasureTheory.Measure.modularCharacter_prod`, `MeasureTheory.Measure.modularCharacter_pi`: the
  modular character of a product of two groups, and of a finite product of groups.
* `MeasureTheory.Measure.modularCharacter_prod_eq_one`,
  `MeasureTheory.Measure.modularCharacter_pi_eq_one`: products of unimodular groups are unimodular.
-/

public section

open Set Topology
open scoped NNReal

namespace MeasureTheory.Measure

/-- Let `f : G →* H` be a continuous homomorphism with a section `s`, and let `C` be a closed set
with nonempty interior, stable under translation on both sides by the image of `s`, on which `f` is
proper. Then `Δ (s a) = Δ a`. This applies to the inclusion `s` of a direct factor, where `C` is the
product of `H` with a compact neighbourhood in the complementary factor. -/
private theorem modularCharacter_section {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] {f : G →* H} (hf : Continuous f) {s : H →* G}
    (hfs : ∀ a, f (s a) = a) {C : Set G} (hC : IsClosed C)
    (hleft : ∀ a x, s a * x ∈ C ↔ x ∈ C) (hright : ∀ a x, x * s a ∈ C ↔ x ∈ C)
    (hint : (interior C).Nonempty)
    (hproper : ∀ K : Set H, IsCompact K → IsClosed K → IsCompact (f ⁻¹' K ∩ C)) (a : H) :
    modularCharacter (s a) = modularCharacter a := by
  borelize G
  borelize H
  let μ : Measure G := haar
  let ν : Measure H := (μ.restrict C).map f
  -- The image `ν` of Haar measure on `C` is left invariant and finite on compact sets.
  have : ν.IsMulLeftInvariant := ⟨fun b ↦ by
    have hμ : MeasurePreserving (s b * ·) (μ.restrict C) (μ.restrict C) := by
      simpa only [preimage, hleft, ofPred_mem_eq] using
        (measurePreserving_mul_left μ (s b)).restrict_preimage hC.measurableSet
    have hcomp : (b * ·) ∘ f = f ∘ (s b * ·) := funext fun x ↦ by simp [hfs]
    rw [map_map (measurable_const_mul b) hf.measurable, hcomp,
      ← map_map hf.measurable (measurable_const_mul (s b)), hμ.map_eq]⟩
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK ↦ by
    refine (measure_mono subset_closure).trans_lt ?_
    rw [map_apply hf.measurable isClosed_closure.measurableSet,
      restrict_apply (hf.measurable isClosed_closure.measurableSet)]
    exact (hproper _ hK.closure isClosed_closure).measure_lt_top⟩
  -- Compare the effect of the two right translations on the integral of a test function.
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨φ, hφc, hφn, hφ⟩ := exists_continuous_nonneg_pos (f x₀)
  have hν : 0 < ∫ y, φ y ∂ν := by
    rw [integral_pos_iff_support_of_nonneg hφn (φ.continuous.integrable_of_hasCompactSupport hφc),
      map_apply hf.measurable φ.continuous.isOpen_support.measurableSet,
      restrict_apply (hf.measurable φ.continuous.isOpen_support.measurableSet)]
    exact (((φ.continuous.isOpen_support.preimage hf).inter isOpen_interior).measure_pos μ
      ⟨x₀, hφ, hx₀⟩).trans_le (measure_mono (inter_subset_inter_right _ interior_subset))
  have hint' (ψ : H → ℝ) (hψ : Continuous ψ) :
      ∫ y, ψ y ∂ν = ∫ x, C.indicator (ψ ∘ f) x ∂μ := by
    rw [integral_map hf.aemeasurable hψ.aestronglyMeasurable, integral_indicator hC.measurableSet]
    rfl
  have h := TauCeti.integral_mul_right_eq_modularCharacter_smul (μ := ν) φ.continuous hφc a
  have h' := TauCeti.integral_mul_right_eq_modularCharacter_smul_of_regular (μ := μ)
    (C.indicator (φ ∘ f)) (s a)
  have hshift (x : G) :
      C.indicator (φ ∘ f) (x * s a) = C.indicator ((fun y ↦ φ (y * a)) ∘ f) x := by
    by_cases hx : x ∈ C
    · simp [indicator_of_mem, hx, (hright a x).2 hx, hfs]
    · simp [indicator_of_notMem, hx, (hright a x).not.2 hx]
  simp_rw [hshift] at h'
  rw [← hint' _ (by fun_prop), ← hint' _ φ.continuous, h, smul_eq_mul, smul_eq_mul] at h'
  exact NNReal.coe_injective (mul_right_cancel₀ hν.ne' h').symm

section Prod

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H]

private theorem modularCharacter_inl (g : G) :
    modularCharacter (g, (1 : H)) = modularCharacter g := by
  obtain ⟨D, hD1, hDc, hD⟩ := exists_mem_nhds_isCompact_isClosed (1 : H)
  refine modularCharacter_section (f := .fst G H) (s := .inl G H) continuous_fst (fun _ ↦ rfl)
    (hD.preimage continuous_snd) (by simp) (by simp)
    ⟨1, mem_interior_iff_mem_nhds.2 (continuous_snd.continuousAt.preimage_mem_nhds hD1)⟩
    (fun K hK _ ↦ ?_) g
  exact hK.prod hDc

/-- **The modular character of a product of two groups** is `Δ (g, h) = Δ g * Δ h`. -/
@[simp]
theorem modularCharacter_prod (x : G × H) :
    modularCharacter x = modularCharacter x.1 * modularCharacter x.2 := by
  have hinr : modularCharacter ((1 : G), x.2) = modularCharacter x.2 := by
    rw [← modularCharacter_inl (H := G) x.2]
    exact (ContinuousMulEquiv.mk' (.prodComm H G) fun _ _ ↦ rfl).modularCharacter_apply (x.2, 1)
  rw [← modularCharacter_inl (H := H) x.1, ← hinr, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- **A product of two unimodular groups is unimodular.** -/
theorem modularCharacter_prod_eq_one (hG : (modularCharacter : G →* ℝ≥0) = 1)
    (hH : (modularCharacter : H →* ℝ≥0) = 1) : (modularCharacter : G × H →* ℝ≥0) = 1 := by
  ext x
  simp [hG, hH]

end Prod

section Pi

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)]

private theorem modularCharacter_mulSingle [Finite ι] [DecidableEq ι] (i : ι) (g : G i) :
    modularCharacter (Pi.mulSingle i g : ∀ i, G i) = modularCharacter g := by
  choose D hD1 hDc hD using fun j ↦ exists_mem_nhds_isCompact_isClosed (1 : G j)
  have hne {j : ι} (hj : j ∈ ({i}ᶜ : Set ι)) (b : G i) : Pi.mulSingle i b j = 1 :=
    Pi.mulSingle_eq_of_ne hj b
  refine modularCharacter_section (f := Pi.evalMonoidHom G i) (s := MonoidHom.mulSingle G i)
    (C := ({i}ᶜ : Set ι).pi D) (continuous_apply i) (by simp) (isClosed_set_pi fun j _ ↦ hD j)
    (fun b x ↦ forall₂_congr fun j hj ↦ by simp [hne hj])
    (fun b x ↦ forall₂_congr fun j hj ↦ by simp [hne hj])
    ⟨1, mem_interior_iff_mem_nhds.2 (set_pi_mem_nhds (toFinite _) fun j _ ↦ hD1 j)⟩
    (fun K hK _ ↦ ?_) g
  convert isCompact_univ_pi (s := Function.update D i K) fun j ↦ ?_ using 1
  · ext x
    simp [Set.mem_pi, Function.forall_update_iff D fun j s ↦ x j ∈ s]
  · obtain rfl | hj := eq_or_ne j i
    · simpa using hK
    · simpa [hj] using hDc j

/-- **The modular character of a finite product of groups** is `Δ x = ∏ i, Δ (x i)`. -/
@[simp]
theorem modularCharacter_pi [Fintype ι] (x : ∀ i, G i) :
    modularCharacter x = ∏ i, modularCharacter (x i) := by
  classical
  have h : (modularCharacter : (∀ i, G i) →* ℝ≥0) =
      ∏ i, modularCharacter.comp (Pi.evalMonoidHom G i) := by
    refine MonoidHom.pi_ext fun i g ↦ ?_
    rw [modularCharacter_mulSingle, _root_.prod_apply, Finset.prod_eq_single i] <;>
      simp +contextual [Pi.mulSingle_eq_of_ne]
  simp [h]

/-- **A finite product of unimodular groups is unimodular.** -/
theorem modularCharacter_pi_eq_one [Finite ι]
    (h : ∀ i, (modularCharacter : G i →* ℝ≥0) = 1) :
    (modularCharacter : (∀ i, G i) →* ℝ≥0) = 1 := by
  cases nonempty_fintype ι
  ext x
  simp [h]

end Pi

end MeasureTheory.Measure
