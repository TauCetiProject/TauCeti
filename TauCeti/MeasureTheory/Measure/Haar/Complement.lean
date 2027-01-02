/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.GroupTheory.Complement.Local
public import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.SemidirectGraph
import TauCeti.Topology.Algebra.Group.Complement

/-!
# Haar measure along a semidirect decomposition

Let `G` be a second countable locally compact Hausdorff group and let `N` and `M` be closed
complementary subgroups of `G` such that `M` normalises `N`, so that `G = N ⋊ M`. Conjugation by
`m ∈ M` scales the Haar measures of `N` by a factor `χ(m) > 0` (`Subgroup.conjHaarChar`). For left
Haar measures `dn` on `N` and `dm` on `M`:

* `dn dm` is a left Haar measure of `G` in the coordinates `(n, m) ↦ m * n`
  (`Subgroup.IsComplement'.isHaarMeasure_map_mul_swap`);
* `χ(m)⁻¹ dn dm` is a left Haar measure of `G` in the coordinates `(n, m) ↦ n * m`
  (`Subgroup.IsComplement'.isHaarMeasure_map_mul_prod_withDensity`), and it is the same measure
  (`MeasureTheory.Measure.map_mul_prod_withDensity`).

For right invariant measures `dn` and `dm`, the measure `dn dm` is right invariant in the
coordinates `(n, m) ↦ n * m` (`Subgroup.IsComplement'.isMulRightInvariant_map_mul`); if `dn` and
`dm` are right Haar measures, so is `dn dm`. The modular characters are related by
`Δ_G(n * m) = Δ_N(n) Δ_M(m) χ(m)` (`Subgroup.IsComplement'.modularCharacter_mul`), in the
normalisation of `MeasureTheory.Measure.modularCharacter`: the image of a left Haar measure `μ`
under right translation by `g` is `Δ(g) • μ`.

The left Haar measure `χ(m)⁻¹ dn dm` in the coordinates `(n, m) ↦ n * m` and the formula for the
modular character are also proved when `P = N ⋊ M` is a closed subgroup of an ambient group `G`,
with `N` and `M` given as subgroups of `G` (`Subgroup.IsLocalComplement`). The factor `χ` is then
computed in `G`, and is the quotient of the modular characters of `P` and `M` on `M`.

The left Haar measure in the coordinates `(n, m) ↦ m * n` is obtained from the one on the semidirect
graph `{(m * n, m)} ⊆ G × M` (`TauCeti.isMulLeftInvariant_map_semidirectGraphHomeomorph`).

## Main results

* `Subgroup.IsComplement'.isHaarMeasure_map_mul_swap`,
  `Subgroup.IsComplement'.isHaarMeasure_map_mul_prod_withDensity`: left Haar measures of `G`.
* `Subgroup.IsComplement'.isMulRightInvariant_map_mul`,
  `Subgroup.IsComplement'.isFiniteMeasureOnCompacts_map_mul`,
  `Subgroup.IsComplement'.isOpenPosMeasure_map_mul`: the right Haar measure of `G`.
* `Subgroup.IsComplement'.modularCharacter_mul`: the modular character of `G`.
* `Subgroup.IsComplement'.conjHaarChar_inclusion_eq_div`,
  `Subgroup.IsComplement'.continuous_conjHaarChar_inclusion`: the factor `χ` is the quotient of the
  modular characters of `G` and `M` on `M`, so it is continuous.
* `Subgroup.IsLocalComplement.isHaarMeasure_map_mul_prod_withDensity`,
  `Subgroup.IsLocalComplement.modularCharacter_mul`,
  `Subgroup.IsLocalComplement.conjHaarChar_inclusion_eq_div`,
  `Subgroup.IsLocalComplement.continuous_conjHaarChar_inclusion`: the corresponding results for a
  semidirect product `P = N ⋊ M` inside an ambient group.
* `Subgroup.IsLocalComplement.conjHaarChar_inclusion_eq_modularCharacter`: if `M` is unimodular,
  then conjugation by `p ∈ P` scales the Haar measures of `N` by the modular character of `P` at
  `p`.

## References

* N. Bourbaki, *Integration II* (2004), Chapter VII, §2.
* A. W. Knapp, *Lie groups beyond an introduction*, second edition (2002), Theorem 8.32.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Subgroup Topology
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] {N M : Subgroup G}

namespace MeasureTheory.Measure

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace N] [BorelSpace N] [MeasurableSpace M]
  [BorelSpace M]

/-- Inversion exchanges the coordinates `(n, m) ↦ n * m` and `(n, m) ↦ m * n` on the product of two
subgroups, and inverts the measures on the factors. -/
theorem inv_map_mul_prod (ν : Measure N) (μ : Measure M) [SFinite μ] :
    ((ν.prod μ).map fun x : N × M ↦ (x.1 : G) * x.2).inv =
      (ν.inv.prod μ.inv).map fun x : N × M ↦ (x.2 : G) * x.1 := by
  rw [Measure.inv_def, Measure.inv_def, Measure.inv_def,
    map_prod_map _ _ measurable_inv measurable_inv, Measure.map_map measurable_inv (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp

/-- **Changing the order of the factors.** Let `M` normalise `N`, let `ν` be a left Haar measure on
`N` and let `χ(m)` be the factor by which conjugation by `m ∈ M` scales it. Then the measure
`χ(m)⁻¹ dν(n) dμ(m)` in the coordinates `n * m` is the measure `dν(n) dμ(m)` in the coordinates
`m * n`. The factor `χ` is continuous for closed complementary subgroups `N` and `M`, by
`Subgroup.IsComplement'.continuous_conjHaarChar_inclusion`. -/
theorem map_mul_prod_withDensity [LocallyCompactSpace N] (ν : Measure N) (μ : Measure M)
    [ν.IsHaarMeasure] [SFinite μ] (hMN : M ≤ normalizer (N : Set G))
    (hχ : Measurable fun m : M ↦ N.conjHaarChar (Subgroup.inclusion hMN m)) :
    (ν.prod (μ.withDensity fun m ↦ (N.conjHaarChar (Subgroup.inclusion hMN m) : ℝ≥0∞)⁻¹)).map
        (fun x : N × M ↦ (x.1 : G) * x.2) =
      (ν.prod μ).map fun x : N × M ↦ (x.2 : G) * x.1 := by
  ext S hS
  have h₁ : MeasurableSet ((fun x : N × M ↦ (x.1 : G) * x.2) ⁻¹' S) := by measurability
  have h₂ : MeasurableSet ((fun x : N × M ↦ (x.2 : G) * x.1) ⁻¹' S) := by measurability
  rw [map_apply (by fun_prop) hS, map_apply (by fun_prop) hS, prod_apply_symm h₁,
    prod_apply_symm h₂, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (measurable_measure_prodMk_right h₁)]
  refine lintegral_congr fun m ↦ ?_
  -- The slice `{n | m * n ∈ S}` is the preimage of `{n | n * m ∈ S}` under conjugation by `m`.
  let c := N.normalizerConj (Subgroup.inclusion hMN m)
  have hc : Measurable c := c.continuous.measurable
  have hslice : (fun n : N ↦ (n, m)) ⁻¹' ((fun x : N × M ↦ (x.2 : G) * x.1) ⁻¹' S) =
      c ⁻¹' ((fun n : N ↦ (n, m)) ⁻¹' ((fun x : N × M ↦ (x.1 : G) * x.2) ⁻¹' S)) := by
    ext n
    simp [c]
  rw [Pi.mul_apply, hslice, ← map_apply hc (measurable_prodMk_right h₁),
    map_normalizerConj_eq_inv_conjHaarChar_smul, smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv (conjHaarChar_pos _).ne']

end MeasureTheory.Measure

namespace Subgroup.IsComplement'

section Measure

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace N] [BorelSpace N] [MeasurableSpace M]
  [BorelSpace M]

/-- Let `N` and `M` be complementary subgroups such that `M` normalises `N`. For left invariant
measures `dn` and `dm` on `N` and `M`, the measure `dn dm` is left invariant in the coordinates
`(n, m) ↦ m * n`. -/
theorem isMulLeftInvariant_map_mul_swap (h : N.IsComplement' M) (hMN : M ≤ normalizer (N : Set G))
    (ν : Measure N) (μ : Measure M) [SFinite ν] [ν.IsMulLeftInvariant] [μ.IsMulLeftInvariant] :
    ((ν.prod μ).map fun x : N × M ↦ (x.2 : G) * x.1).IsMulLeftInvariant := by
  -- Compare with the semidirect graph `{(m * n, m)}` in `G × M`, which projects onto `G`.
  let S := N.semidirectGraph M.subtype fun m ↦ hMN m.property
  borelize ↥S
  let Φ : N × M ≃ₜ S := N.semidirectGraphHomeomorph M.subtype _ continuous_subtypeVal
  let f : S →* G := (MonoidHom.fst G M).comp S.subtype
  have hf : Measurable f := (continuous_fst.comp continuous_subtypeVal).measurable
  have hfΦ : f ∘ Φ = fun x : N × M ↦ (x.2 : G) * x.1 := funext fun x ↦
    congrArg Prod.fst (semidirectGraphHomeomorph_apply_val x)
  have := TauCeti.isMulLeftInvariant_map_semidirectGraphHomeomorph (U := N) (ι := M.subtype)
    (fun m ↦ hMN m.property) continuous_subtypeVal ν μ
    (measurable_semidirectGraphAction_inv_apply_mul _ continuous_subtypeVal)
  have hsurj : Function.Surjective f := by
    refine .of_comp (g := Φ) (hfΦ ▸ fun g ↦ ?_)
    obtain ⟨x, hx⟩ := h.symm.surjective g
    exact ⟨x.swap, hx⟩
  rw [← hfΦ, ← Measure.map_map hf Φ.measurable]
  exact isMulLeftInvariant_map f.toMulHom hf hsurj

/-- **The right invariant measure of a semidirect product.** Let `N` and `M` be complementary
subgroups such that `M` normalises `N`. For right invariant measures `dn` and `dm` on `N` and `M`,
the measure `dn dm` is right invariant in the coordinates `(n, m) ↦ n * m`. -/
theorem isMulRightInvariant_map_mul (h : N.IsComplement' M) (hMN : M ≤ normalizer (N : Set G))
    (ν : Measure N) (μ : Measure M) [SFinite ν] [SFinite μ] [ν.IsMulRightInvariant]
    [μ.IsMulRightInvariant] :
    ((ν.prod μ).map fun x : N × M ↦ (x.1 : G) * x.2).IsMulRightInvariant := by
  have := h.isMulLeftInvariant_map_mul_swap hMN ν.inv μ.inv
  rw [← Measure.inv_inv ((ν.prod μ).map _), inv_map_mul_prod]
  infer_instance

/-- Let `N` and `M` be complementary subgroups, not necessarily normalising each other. For measures
`dn` and `dm` positive on nonempty open sets, the measure `dn dm` in the coordinates
`(n, m) ↦ n * m` is positive on nonempty open sets. -/
theorem isOpenPosMeasure_map_mul (h : N.IsComplement' M) (ν : Measure N) (μ : Measure M)
    [SFinite μ] [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure] :
    ((ν.prod μ).map fun x : N × M ↦ (x.1 : G) * x.2).IsOpenPosMeasure :=
  (show Continuous fun x : N × M ↦ (x.1 : G) * x.2 by fun_prop).isOpenPosMeasure_map h.surjective

variable [T2Space G] [LocallyCompactSpace G] [LocallyCompactSpace N] [LocallyCompactSpace M]

/-- Let `N` and `M` be closed complementary subgroups, not necessarily normalising each other. For
measures `dn` and `dm` finite on compact sets, the measure `dn dm` in the coordinates
`(n, m) ↦ n * m` is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_map_mul (h : N.IsComplement' M) (ν : Measure N) (μ : Measure M)
    [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts ((ν.prod μ).map fun x : N × M ↦ (x.1 : G) * x.2) := by
  let e : N × M ≃ₜ G := (h.homeomorphOfIsClosed N.isClosed_of_weaklyLocallyCompactSpace
    M.isClosed_of_weaklyLocallyCompactSpace).symm
  have he : ⇑e = fun x ↦ (x.1 : G) * x.2 := funext fun x ↦ by simp [e]
  exact he ▸ Measure.IsFiniteMeasureOnCompacts.map _ e

/-- Let `N` and `M` be closed complementary subgroups such that `M` normalises `N`. For left Haar
measures `dn` and `dm` on `N` and `M`, the measure `dn dm` is a left Haar measure in the coordinates
`(n, m) ↦ m * n`. -/
theorem isHaarMeasure_map_mul_swap (h : N.IsComplement' M) (hMN : M ≤ normalizer (N : Set G))
    (ν : Measure N) (μ : Measure M) [ν.IsHaarMeasure] [μ.IsHaarMeasure] :
    ((ν.prod μ).map fun x : N × M ↦ (x.2 : G) * x.1).IsHaarMeasure := by
  have hswap : (ν.prod μ).map (fun x : N × M ↦ (x.2 : G) * x.1) =
      (μ.prod ν).map fun x : M × N ↦ (x.1 : G) * x.2 := by
    rw [← prod_swap, Measure.map_map (by fun_prop) measurable_swap]
    rfl
  exact
    { toIsMulLeftInvariant := h.isMulLeftInvariant_map_mul_swap hMN ν μ
      toIsFiniteMeasureOnCompacts := hswap ▸ h.symm.isFiniteMeasureOnCompacts_map_mul μ ν
      toIsOpenPosMeasure := hswap ▸ h.symm.isOpenPosMeasure_map_mul μ ν }

end Measure

variable [T2Space G] [LocallyCompactSpace G] [LocallyCompactSpace N] [LocallyCompactSpace M]

/-- **The modular character of a semidirect product.** Let `N` and `M` be closed complementary
subgroups of `G` such that `M` normalises `N`. Then `Δ_G(n * m) = Δ_N(n) Δ_M(m) χ(m)`, where `χ(m)`
is the factor by which conjugation by `m` scales the Haar measures of `N`. -/
theorem modularCharacter_mul (h : N.IsComplement' M) (hMN : M ≤ normalizer (N : Set G))
    (n : N) (m : M) :
    modularCharacter ((n : G) * m) =
      modularCharacter n * modularCharacter m * N.conjHaarChar (inclusion hMN m) := by
  borelize G ↥N ↥M
  let ν : Measure N := haar
  let μ : Measure M := haar
  let c := N.normalizerConj (inclusion hMN m⁻¹)
  have hcm : Measurable c := c.continuous.measurable
  let Φ : N × M → G := fun x ↦ x.2 * x.1
  have hΦ : Measurable Φ := by fun_prop
  have := h.isHaarMeasure_map_mul_swap hMN ν μ
  have hc : ν.map c = N.conjHaarChar (inclusion hMN m) • ν := by
    rw [map_normalizerConj_eq_inv_conjHaarChar_smul, map_inv, map_inv, inv_inv]
  -- In the coordinates `m' * n'`, right translation by `n * m` is right translation by `m` on `M`,
  -- and right translation by `n` followed by conjugation by `m⁻¹` on `N`.
  have hsemi : (· * ((n : G) * m)) ∘ Φ = Φ ∘ Prod.map (c ∘ (· * n)) (· * m) := by
    ext x
    simp [Φ, c, mul_assoc]
  have key : ((ν.prod μ).map Φ).map (· * ((n : G) * m)) =
      (modularCharacter n * modularCharacter m * N.conjHaarChar (inclusion hMN m)) •
        (ν.prod μ).map Φ := by
    rw [Measure.map_map (by fun_prop) hΦ, hsemi, ← Measure.map_map hΦ (by fun_prop),
      ← map_prod_map _ _ (by fun_prop) (by fun_prop), ← Measure.map_map hcm (by fun_prop),
      map_right_mul_eq_modularCharacter_smul_of_regular,
      map_right_mul_eq_modularCharacter_smul_of_sigmaCompactSpace,
      Measure.map_smul _ hcm.aemeasurable, hc]
    simp only [prod_smul_left, prod_smul_right, smul_smul]
    rw [Measure.map_smul _ hΦ.aemeasurable]
    congr 1
    ring
  rw [TauCeti.modularCharacter_apply, modularCharacterFun_eq_haarScalarFactor ((ν.prod μ).map Φ)]
  simp_rw [key]
  rw [haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one]

/-- The factor by which conjugation by `m ∈ M` scales the Haar measures of `N` is the quotient of
the modular characters of `G` and of `M` at `m`. -/
theorem conjHaarChar_inclusion_eq_div (h : N.IsComplement' M) (hMN : M ≤ normalizer (N : Set G))
    (m : M) :
    N.conjHaarChar (inclusion hMN m) = modularCharacter (m : G) / modularCharacter m := by
  have hm := h.modularCharacter_mul hMN 1 m
  rw [OneMemClass.coe_one, one_mul, map_one, one_mul] at hm
  exact (eq_div_iff_mul_eq (modularCharacterFun_pos m).ne').2 ((mul_comm _ _).trans hm.symm)

/-- The factor by which conjugation by `m ∈ M` scales the Haar measures of `N` is continuous
in `m`. -/
theorem continuous_conjHaarChar_inclusion (h : N.IsComplement' M)
    (hMN : M ≤ normalizer (N : Set G)) :
    Continuous fun m : M ↦ N.conjHaarChar (inclusion hMN m) := by
  simp_rw [h.conjHaarChar_inclusion_eq_div hMN]
  exact (TauCeti.continuous_modularCharacter.comp continuous_subtypeVal).div₀
    TauCeti.continuous_modularCharacter fun m ↦ (modularCharacterFun_pos m).ne'

/-- **The left Haar measure of a semidirect product.** Let `N` and `M` be closed complementary
subgroups of `G` such that `M` normalises `N`. For left Haar measures `dn` and `dm` on `N` and `M`,
the measure `χ(m)⁻¹ dn dm` is a left Haar measure in the coordinates `(n, m) ↦ n * m`, where `χ(m)`
is the factor by which conjugation by `m` scales `dn`. -/
theorem isHaarMeasure_map_mul_prod_withDensity [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace N] [BorelSpace N] [MeasurableSpace M] [BorelSpace M]
    (h : N.IsComplement' M) (hMN : M ≤ normalizer (N : Set G)) (ν : Measure N) (μ : Measure M)
    [ν.IsHaarMeasure] [μ.IsHaarMeasure] :
    ((ν.prod (μ.withDensity fun m ↦ (N.conjHaarChar (inclusion hMN m) : ℝ≥0∞)⁻¹)).map
      fun x : N × M ↦ (x.1 : G) * x.2).IsHaarMeasure := by
  rw [ν.map_mul_prod_withDensity μ hMN (h.continuous_conjHaarChar_inclusion hMN).measurable]
  exact h.isHaarMeasure_map_mul_swap hMN ν μ

end Subgroup.IsComplement'

namespace Subgroup.IsLocalComplement

variable [T2Space G] {P : Subgroup G} [LocallyCompactSpace N] [LocallyCompactSpace M]
  [LocallyCompactSpace P]

/-- **The modular character of a semidirect product inside an ambient group.** Let `N`, `M` and `P`
be closed subgroups of `G` such that `M` normalises `N` and `P = N ⋊ M`. Then
`Δ_P(n * m) = Δ_N(n) Δ_M(m) χ(m)`, where `χ(m)` is the factor by which conjugation by `m` scales the
Haar measures of `N`. -/
theorem modularCharacter_mul (h : N.IsLocalComplement M P) (hMN : M ≤ normalizer (N : Set G))
    (n : N) (m : M) :
    modularCharacter (inclusion h.left_le n * inclusion h.right_le m) =
      modularCharacter n * modularCharacter m * N.conjHaarChar (inclusion hMN m) := by
  have := h.normal_subgroupOf_iff_right_le_normalizer.2 hMN
  have := locallyCompactSpace_subgroupOf h.left_le
  have := locallyCompactSpace_subgroupOf h.right_le
  have hc := h.isComplement'_subgroupOf
  let eN := (subgroupOfContinuousMulEquivOfLe h.left_le).symm
  let eM := (subgroupOfContinuousMulEquivOfLe h.right_le).symm
  have hm := hc.modularCharacter_mul le_normalizer_of_normal (eN n) (eM m)
  have heN : (eN n : P) = inclusion h.left_le n := Subtype.ext <| by simp [eN]
  have heM : (eM m : P) = inclusion h.right_le m := Subtype.ext <| by simp [eM]
  have hχ : (N.subgroupOf P).conjHaarChar (inclusion le_normalizer_of_normal (eM m)) =
      N.conjHaarChar (inclusion hMN m) := by
    rw [conjHaarChar_subgroupOf h.left_le _ (by simpa [eM] using hMN m.property)]
    exact congrArg N.conjHaarChar <| Subtype.ext <| by simp [eM]
  rwa [hχ, heN, heM, eN.modularCharacter_apply, eM.modularCharacter_apply] at hm

/-- Let `P = N ⋊ M` be a semidirect product inside a group `G`. The factor by which conjugation by
`m ∈ M` scales the Haar measures of `N` is the quotient of the modular characters of `P` and of `M`
at `m`. -/
theorem conjHaarChar_inclusion_eq_div (h : N.IsLocalComplement M P)
    (hMN : M ≤ normalizer (N : Set G)) (m : M) :
    N.conjHaarChar (inclusion hMN m) =
      modularCharacter (inclusion h.right_le m) / modularCharacter m := by
  have hm := h.modularCharacter_mul hMN 1 m
  simp only [map_one, one_mul] at hm
  exact (eq_div_iff_mul_eq (modularCharacterFun_pos m).ne').2 ((mul_comm _ _).trans hm.symm)

/-- Let `P = N ⋊ M` be a semidirect product inside a group `G`, with `M` unimodular. The factor by
which conjugation by `p ∈ P` scales the Haar measures of `N` is the modular character of `P` at
`p`. -/
theorem conjHaarChar_inclusion_eq_modularCharacter (h : N.IsLocalComplement M P)
    (hPN : P ≤ normalizer (N : Set G)) (hM : (modularCharacter : M →* ℝ≥0) = 1) (p : P) :
    N.conjHaarChar (inclusion hPN p) = modularCharacter p := by
  have := h.normal_subgroupOf_iff_right_le_normalizer.2 (h.right_le.trans hPN)
  obtain ⟨⟨n, m⟩, hnm, -⟩ := h.existsUnique p
  have hp : p = inclusion h.left_le n * inclusion h.right_le m :=
    Subtype.ext <| by simpa using hnm.symm
  have hp' : inclusion hPN p = inclusion le_normalizer n * inclusion (h.right_le.trans hPN) m :=
    Subtype.ext <| by simp [hp]
  rw [hp', hp, h.modularCharacter_mul (h.right_le.trans hPN), map_mul,
    Subgroup.conjHaarChar_inclusion_eq_modularCharacter, hM, one_apply, mul_one]

/-- Let `P = N ⋊ M` be a semidirect product inside a group `G`. The factor by which conjugation by
`m ∈ M` scales the Haar measures of `N` is continuous in `m`. -/
theorem continuous_conjHaarChar_inclusion (h : N.IsLocalComplement M P)
    (hMN : M ≤ normalizer (N : Set G)) :
    Continuous fun m : M ↦ N.conjHaarChar (inclusion hMN m) := by
  simp_rw [h.conjHaarChar_inclusion_eq_div hMN]
  exact (TauCeti.continuous_modularCharacter.comp (continuous_inclusion h.right_le)).div₀
    TauCeti.continuous_modularCharacter fun m ↦ (modularCharacterFun_pos m).ne'

/-- **The left Haar measure of a semidirect product inside an ambient group.** Let `N`, `M` and `P`
be closed subgroups of `G` such that `M` normalises `N` and `P = N ⋊ M`. For left Haar measures `dn`
and `dm` on `N` and `M`, the measure `χ(m)⁻¹ dn dm` is a left Haar measure of `P` in the coordinates
`(n, m) ↦ n * m`, where `χ(m)` is the factor by which conjugation by `m` scales `dn`. -/
theorem isHaarMeasure_map_mul_prod_withDensity [MeasurableSpace G] [BorelSpace G]
    (h : N.IsLocalComplement M P) (hMN : M ≤ normalizer (N : Set G)) (ν : Measure N)
    (μ : Measure M) [ν.IsHaarMeasure] [μ.IsHaarMeasure] :
    ((ν.prod (μ.withDensity fun m ↦ (N.conjHaarChar (inclusion hMN m) : ℝ≥0∞)⁻¹)).map
      fun x : N × M ↦ inclusion h.left_le x.1 * inclusion h.right_le x.2).IsHaarMeasure := by
  have := h.normal_subgroupOf_iff_right_le_normalizer.2 hMN
  have := locallyCompactSpace_subgroupOf h.left_le
  have := locallyCompactSpace_subgroupOf h.right_le
  have hc := h.isComplement'_subgroupOf
  let eN := (subgroupOfContinuousMulEquivOfLe h.left_le).symm
  let eM := (subgroupOfContinuousMulEquivOfLe h.right_le).symm
  -- In the coordinates `m * n` no density is needed, so the statement is transported from `P`.
  have hP := hc.isHaarMeasure_map_mul_swap le_normalizer_of_normal (ν.map eN) (μ.map eM)
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hP
  -- The order of the factors is changed in `G`.
  have hi : MeasurableEmbedding ((↑) : P → G) :=
    P.isClosed_of_weaklyLocallyCompactSpace.isClosedEmbedding_subtypeVal.measurableEmbedding
  have := continuous_inclusion h.left_le
  have := continuous_inclusion h.right_le
  convert hP using 1
  refine hi.map_injective ?_
  rw [Measure.map_map hi.measurable (by fun_prop), Measure.map_map hi.measurable (by fun_prop)]
  convert ν.map_mul_prod_withDensity μ hMN (h.continuous_conjHaarChar_inclusion hMN).measurable
    using 2
  · ext x
    simp
  · ext x
    simp [eN, eM]

end Subgroup.IsLocalComplement
