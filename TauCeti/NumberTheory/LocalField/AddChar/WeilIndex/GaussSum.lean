/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.Norm
import TauCeti.MeasureTheory.Group.CosetAverage
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The Weil index as a normalized Gauss sum

Let `K` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `K` and
`Q` a quadratic form on `K^ι` with nondegenerate polar form `B_Q`. Let `L` be an open subgroup of
`K^ι` on which `ψ ∘ Q` is trivial, and `L' = {x | ψ (B_Q (l, x)) = 1 for all l ∈ L}` its dual
lattice. Then `L ≤ L'`, `L'` is compact
(`AddChar.isCompact_characterAnnihilator_polarBilin`; so `L`, being closed, is compact too) and
`ψ ∘ Q` is invariant under translation by `L` on `L'`. The integral of `ψ ∘ Q` over any large
compact subgroup containing `L'` is its integral over `L'`
(`QuadraticMap.setIntegral_char_eq_of_le`), so the Weil index is
`γ_ψ(Q) = |det B_Q|^{1/2} ∫_{L'} ψ (Q x) dx`
(`AddChar.weilIndex_eq_setIntegral_characterAnnihilator`). Cutting `L'` into its finitely many
cosets of `L` turns the integral into `vol L · ∑_{x ∈ L'/L} ψ (Q x)`
(`MeasureTheory.setIntegral_addSubgroup_eq_smul_finsum`), and since `|γ_ψ(Q)| = 1`, the Weil
index is the unit normalization `S / |S|` of the Gauss sum `S = ∑_{x ∈ L'/L} ψ (Q x)`
(`AddChar.weilIndex_eq_finsum_div_norm`).

## Main results

* `AddChar.weilIndex_eq_setIntegral_characterAnnihilator`:
  `γ_ψ(Q) = |det B_Q|^{1/2} ∫_{L'} ψ (Q x) dx`.
* `AddChar.weilIndex_eq_mul_finsum`: `γ_ψ(Q) = |det B_Q|^{1/2} vol L ∑_{x ∈ L'/L} ψ (Q x)`.
* `AddChar.weilIndex_eq_finsum_div_norm`: `γ_ψ(Q) = S / |S|`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2.
-/

public section

open MeasureTheory Measure Topology ValuativeRel TauCeti Set Function Matrix
open scoped ENNReal

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*} {ψ : AddChar K Circle}
  {Q : QuadraticForm K (ι → K)} {L : AddSubgroup (ι → K)}

variable [Fintype ι] [DecidableEq ι]

variable [MeasurableSpace K] [BorelSpace K]

/-- **The Weil index as an integral over the dual lattice.** Let `L` be an open subgroup
of `K^ι` on which `ψ ∘ Q` is trivial, and `L'` its dual lattice for `ψ ∘ B_Q`. Then
`γ_ψ(Q) = |det B_Q|^{1/2} ∫_{L'} ψ (Q x) dx`. -/
theorem weilIndex_eq_setIntegral_characterAnnihilator (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (hLo : IsOpen (L : Set (ι → K)))
    (hQL : ∀ x ∈ L, ψ (Q x) = 1) :
    ψ.weilIndex Q =
      (√(normalizedAbsoluteValue K
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ) : ℂ) *
        ∫ x in (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) : Set (ι → K)),
          (ψ (Q x) : ℂ) ∂Measure.pi fun _ : ι ↦ ψ.selfDualMeasure := by
  set L' := L.characterAnnihilator ψ (QuadraticMap.polarBilin Q)
  have hL'c := isCompact_characterAnnihilator_polarBilin hψ h1 hQ hLo
  obtain ⟨m₁, hm₁⟩ := exists_weilIndex_eq hψ h1 hQ
  obtain ⟨n, hn⟩ := hL'c.exists_subset_valuationBox
  set m := min n m₁
  have hL'm : L' ≤ valuationBox K ι m := fun x hx ↦ valuationBox_anti (min_le_left _ _) (hn hx)
  rw [hm₁ m (min_le_right _ _)]
  congr 1
  rw [quadraticGaussIntegral_def, ← coe_valuationBox]
  exact QuadraticMap.setIntegral_char_eq_of_le ψ Q _ hLo.measurableSet
    hL'c.isClosed.measurableSet (isOpen_valuationBox m).measurableSet
    (QuadraticMap.le_characterAnnihilator_polarBilin hQL) hL'm hQL le_rfl
    (hLo.measure_ne_zero _ ⟨0, L.zero_mem⟩) (isCompact_valuationBox m).measure_ne_top
    (continuous_subtypeVal.comp (hψ.comp (QuadraticMap.continuous Q))).measurable

/-- **The Weil index as a Gauss sum.** Let `L` be an open subgroup of `K^ι` on which
`ψ ∘ Q` is trivial, and `L'` its dual lattice for `ψ ∘ B_Q`. Then
`γ_ψ(Q) = |det B_Q|^{1/2} vol L ∑_{x ∈ L'/L} ψ (Q x)`. -/
theorem weilIndex_eq_mul_finsum (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (hLo : IsOpen (L : Set (ι → K)))
    (hQL : ∀ x ∈ L, ψ (Q x) = 1) :
    ψ.weilIndex Q =
      (√(normalizedAbsoluteValue K
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ) : ℂ) *
        (((Measure.pi fun _ : ι ↦ ψ.selfDualMeasure).real L : ℝ) : ℂ) *
        ∑ᶠ c : L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) ⧸
          L.addSubgroupOf (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q)),
          (ψ (Q (c.out : ι → K)) : ℂ) := by
  set L' := L.characterAnnihilator ψ (QuadraticMap.polarBilin Q)
  have hLL' := QuadraticMap.le_characterAnnihilator_polarBilin hQL
  have hL'c := isCompact_characterAnnihilator_polarBilin hψ h1 hQ hLo
  have hLc : IsCompact (L : Set (ι → K)) :=
    hL'c.of_isClosed_subset (L.isClosed_of_isOpen hLo) hLL'
  have : Finite (L' ⧸ L.addSubgroupOf L') := by
    have : CompactSpace L' := isCompact_iff_compactSpace.mp hL'c
    exact AddSubgroup.quotient_finite_of_isOpen _
      (hLo.preimage continuous_subtypeVal)
  rw [weilIndex_eq_setIntegral_characterAnnihilator hψ h1 hQ hLo hQL,
    setIntegral_addSubgroup_eq_smul_finsum hLL' hLo.measurableSet hLc.measure_ne_top
      fun _ hx _ hl ↦
        congrArg ((↑) : Circle → ℂ)
          (QuadraticMap.char_apply_add_of_mem_characterAnnihilator hQL hx hl),
    Complex.real_smul, mul_assoc]

/-- **The Weil index is the unit normalization of a Gauss sum.** Let `L` be an open
subgroup of `K^ι` on which `ψ ∘ Q` is trivial, `L'` its dual lattice for `ψ ∘ B_Q`, and
`S = ∑_{x ∈ L'/L} ψ (Q x)`. Then `γ_ψ(Q) = S / |S|`. -/
theorem weilIndex_eq_finsum_div_norm (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (hLo : IsOpen (L : Set (ι → K)))
    (hQL : ∀ x ∈ L, ψ (Q x) = 1) :
    ψ.weilIndex Q =
      (∑ᶠ c : L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) ⧸
          L.addSubgroupOf (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q)),
          (ψ (Q (c.out : ι → K)) : ℂ)) /
        ‖∑ᶠ c : L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) ⧸
          L.addSubgroupOf (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q)),
          (ψ (Q (c.out : ι → K)) : ℂ)‖ := by
  set S := ∑ᶠ c : L.characterAnnihilator ψ (QuadraticMap.polarBilin Q) ⧸
    L.addSubgroupOf (L.characterAnnihilator ψ (QuadraticMap.polarBilin Q)),
    (ψ (Q (c.out : ι → K)) : ℂ)
  set r : ℝ := √(normalizedAbsoluteValue K
      (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det : ℝ) *
    (Measure.pi fun _ : ι ↦ ψ.selfDualMeasure).real L
  have hγ : ψ.weilIndex Q = (r : ℂ) * S := by
    rw [weilIndex_eq_mul_finsum hψ h1 hQ hLo hQL]
    push_cast [r]
    ring
  have hr : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg
  have hnorm := norm_weilIndex hψ h1 hQ
  rw [hγ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr] at hnorm
  have hS : ‖S‖ = r⁻¹ := eq_inv_of_mul_eq_one_right hnorm
  rw [hγ, hS, Complex.ofReal_inv, div_inv_eq_mul, mul_comm]

end AddChar
