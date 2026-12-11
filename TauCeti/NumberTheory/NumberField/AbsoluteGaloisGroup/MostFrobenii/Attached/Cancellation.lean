/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.CharacterCancellation

/-!
# Cancelling character strings from attached Galois representations

Let `F` be a field and `K` a normed field. Suppose two continuous representations `ρ₀` and `ρ₁` of
`G_F = Field.absoluteGaloisGroup F` are attached (`TauCeti.ContinuousRep.IsAttached`) to
`w ↦ P w * ∏ l, (X - C (cᵢ l w))` where, along `mostFrobenii F`, `P w` is monic and `cᵢ l w`
agrees with the value of a continuous character `ψᵢ l : G_F →* Kˣ` at `y.frob`.

* `TauCeti.ContinuousRep.IsAttached.tendsto_neg_nextCoeff` shows that for an attached
  representation `ρ` and an eventually monic polynomial system `P`, `-(P y.place).nextCoeff`
  converges along `mostFrobeniiAt F g` to `tr (ρ g)`.
* `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_mul_prod` deduces that any representation
  `r` attached to `P` has `tr (r g) = tr (ρ g) - ∑ l, ψ l g` for every `g` with
  `NeBot (mostFrobeniiAt F g)`.
* `TauCeti.ContinuousRep.IsAttached.exists_subrepresentation_isAttached_of_mul_prod` packages
  `TauCeti.ContinuousRep.exists_subrepresentation_mostFrobenii_approx_of_mul_prod` into
  `IsAttached`: when `K` is characteristic zero and ultrametric and the character strings `ψ₀`,
  `ψ₁` are disjoint, `ρ₀` has a semisimple subrepresentation of dimension
  `Module.finrank K M - Fintype.card ι₀` attached to `P`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.tendsto_neg_nextCoeff`: convergence of
  `-(P y.place).nextCoeff` to `tr (ρ g)` for an attached representation and eventually monic `P`.
* `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_mul_prod`: trace identity
  `tr (r g) = tr (ρ g) - ∑ l, ψ l g` for any representation `r` attached to `P`.
* `TauCeti.ContinuousRep.IsAttached.exists_subrepresentation_isAttached_of_mul_prod`: existence of
  a subrepresentation of `ρ₀` of dimension `Module.finrank K M - Fintype.card ι₀` attached to `P`
  when two attached representations carry disjoint character strings.

## Provenance

Adapted and generalized from `New.GaloisRep.Attached.tendsto_trace_sub`,
`New.GaloisRep.Attached.of_trace_sub`, and `New.GaloisRep.Attached.exists_attached_of_mul_prod` in
`src/Lib/GaloisRep/Main/AllRanks.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace TauCeti.ContinuousRep.IsAttached

open GaloisRep

variable {F K M : Type*} [Field F] [NormedField K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]

private theorem eventually_coeff_norm_sub_mul_prod_le {ι : Type*} [Fintype ι]
    {ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
    {P : HeightOneSpectrum (𝓞 F) → K[X]} {c : ι → HeightOneSpectrum (𝓞 F) → K}
    {ψ : ι → Field.absoluteGaloisGroup F →* Kˣ}
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι, (X - C (c l w))) id)
    (hc : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      ∀ l : ι, c l y.place = (ψ l y.frob : K)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ i : ℕ,
      ‖((ρ y.frob).charpoly - P y.place * ∏ l : ι, (X - C (ψ l y.frob : K))).coeff i‖ ≤ η := by
  obtain ⟨-, -, hρ_approx⟩ := isAttached_iff_supNorm_le.mp hρ
  filter_upwards [hρ_approx η hη, hc] with y hy hcy i
  have hprod : ∏ l : ι, (X - C (c l y.place)) = ∏ l : ι, (X - C (ψ l y.frob : K)) :=
    Finset.prod_congr rfl fun l _ ↦ by rw [hcy l]
  rw [← hprod]
  exact Polynomial.supNorm_le_iff.mp (hy y.frob rfl) i

private theorem eventually_monic_and_natDegree_eq {ι : Type*} [Fintype ι]
    {ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
    {P : HeightOneSpectrum (𝓞 F) → K[X]} {c : ι → HeightOneSpectrum (𝓞 F) → K}
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι, (X - C (c l w))) id)
    (hP_monic : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, (P y.place).Monic) :
    ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      (P y.place).Monic ∧ (P y.place).natDegree = Module.finrank K M - Fintype.card ι := by
  obtain ⟨-, -, hρ_approx⟩ := isAttached_iff_supNorm_le.mp hρ
  filter_upwards [hP_monic, hρ_approx (1 / 2) (by norm_num)] with y hmon hy
  refine ⟨hmon, ?_⟩
  have hR : (∏ l : ι, (X - C (c l y.place))).Monic := Polynomial.monic_prod_X_sub_C _ _
  set Q := P y.place * ∏ l : ι, (X - C (c l y.place))
  have hQmon : Q.Monic := hmon.mul hR
  have hQdeg : Q.natDegree = (P y.place).natDegree + Fintype.card ι := by
    rw [hmon.natDegree_mul hR, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have heq : (ρ y.frob).charpoly.natDegree = Q.natDegree := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := Polynomial.supNorm_le_iff.mp (hy y.frob rfl) Q.natDegree
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, hQmon.coeff_natDegree] at h
      linarith
    · have h := Polynomial.supNorm_le_iff.mp (hy y.frob rfl) (ρ y.frob).charpoly.natDegree
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
        (ρ y.frob).charpoly_monic.coeff_natDegree] at h
      linarith
  rw [LinearMap.charpoly_natDegree, hQdeg] at heq
  omega

variable [IsModuleTopology K M]

/-- If `ρ` is attached to an eventually monic polynomial system `P` along `mostFrobenii F`, then
`-(P y.place).nextCoeff` converges along `mostFrobeniiAt F g` to `LinearMap.trace K M (ρ g)`. -/
theorem tendsto_neg_nextCoeff
    {ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    (hρ : ρ.IsAttached P id)
    (hP_monic : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, (P y.place).Monic)
    (g : Field.absoluteGaloisGroup F) :
    Tendsto (fun y : FrobeniusDatum F ↦ -(P y.place).nextCoeff) (mostFrobeniiAt F g)
      (𝓝 (LinearMap.trace K M (ρ g))) := by
  have hρ' : ρ.IsAttached (fun w ↦ P w * ∏ l : Empty, (X - C (Empty.elim l))) id := by
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using hρ
  have hlim := tendsto_neg_nextCoeff_of_mostFrobenii_approx ρ
    (ψ := fun l : Empty ↦ Empty.elim l) (fun l ↦ Empty.elim l)
    (hρ'.eventually_monic_and_natDegree_eq hP_monic)
    (fun _ hη ↦ hρ'.eventually_coeff_norm_sub_mul_prod_le
      (Eventually.of_forall fun _ l ↦ Empty.elim l) hη) g
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using hlim

/-- If `r` is attached to `P` and `ρ` is attached to `w ↦ P w * ∏ l, (X - C (c l w))`, where along
`mostFrobenii F` the polynomial `P y.place` is monic and `c l y.place = ψ l y.frob` for continuous
characters `ψ`, then `tr (r g) = tr (ρ g) - ∑ l, ψ l g` at every `g` with
`NeBot (mostFrobeniiAt F g)`. -/
theorem trace_eq_sub_sum_of_mul_prod {N ι : Type*}
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] [TopologicalSpace N]
    [IsModuleTopology K N] [Fintype ι]
    {r : ContinuousRep (Field.absoluteGaloisGroup F) K N}
    {ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
    {P : HeightOneSpectrum (𝓞 F) → K[X]} {c : ι → HeightOneSpectrum (𝓞 F) → K}
    {ψ : ι → Field.absoluteGaloisGroup F →* Kˣ}
    (hr : r.IsAttached P id)
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι, (X - C (c l w))) id)
    (hψ : ∀ l, Continuous fun g ↦ (ψ l g : K))
    (hP_monic : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, (P y.place).Monic)
    (hc : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι, c l y.place = (ψ l y.frob : K))
    (g : Field.absoluteGaloisGroup F) [NeBot (mostFrobeniiAt F g)] :
    LinearMap.trace K N (r g) = LinearMap.trace K M (ρ g) - ∑ l : ι, (ψ l g : K) :=
  tendsto_nhds_unique (hr.tendsto_neg_nextCoeff hP_monic g) <|
    tendsto_neg_nextCoeff_of_mostFrobenii_approx ρ hψ
      (hρ.eventually_monic_and_natDegree_eq hP_monic)
      (fun _ hη ↦ hρ.eventually_coeff_norm_sub_mul_prod_le hc hη) g

/-- **Cancelling disjoint character strings from attached representations.** If `ρ₀` and `ρ₁` are
attached to `w ↦ P w * ∏ l, (X - C (cᵢ l w))` over a characteristic-zero ultrametric normed field
`K`, where along `mostFrobenii F` the polynomial `P y.place` is monic and
`cᵢ l y.place = ψᵢ l y.frob` for disjoint strings of continuous characters `ψ₀`, `ψ₁`, then `ρ₀`
has a subrepresentation of dimension `Module.finrank K M - Fintype.card ι₀` attached to `P`. -/
theorem exists_subrepresentation_isAttached_of_mul_prod {M₁ ι₀ ι₁ : Type*}
    [∀ g : Field.absoluteGaloisGroup F, NeBot (mostFrobeniiAt F g)]
    [CharZero K] [IsUltrametricDist K]
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁] [TopologicalSpace M₁]
    [IsModuleTopology K M₁] [Fintype ι₀] [Fintype ι₁]
    {ρ₀ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
    {ρ₁ : ContinuousRep (Field.absoluteGaloisGroup F) K M₁}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {c₀ : ι₀ → HeightOneSpectrum (𝓞 F) → K} {c₁ : ι₁ → HeightOneSpectrum (𝓞 F) → K}
    {ψ₀ : ι₀ → Field.absoluteGaloisGroup F →* Kˣ}
    {ψ₁ : ι₁ → Field.absoluteGaloisGroup F →* Kˣ}
    (hρ₀ : ρ₀.IsAttached (fun w ↦ P w * ∏ l : ι₀, (X - C (c₀ l w))) id)
    (hρ₁ : ρ₁.IsAttached (fun w ↦ P w * ∏ l : ι₁, (X - C (c₁ l w))) id)
    (hψ₀ : ∀ l, Continuous fun g ↦ (ψ₀ l g : K))
    (hψ₁ : ∀ l, Continuous fun g ↦ (ψ₁ l g : K))
    (hne : ∀ l₀ l₁, ψ₀ l₀ ≠ ψ₁ l₁)
    (hP_monic : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, (P y.place).Monic)
    (hc₀ : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι₀, c₀ l y.place = (ψ₀ l y.frob : K))
    (hc₁ : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι₁, c₁ l y.place = (ψ₁ l y.frob : K)) :
    ∃ σ : Subrepresentation ρ₀.toRepresentation,
      Module.finrank K σ.toSubmodule = Module.finrank K M - Fintype.card ι₀ ∧
      (ρ₀.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule).IsAttached P id := by
  have : ρ₀.toRepresentation.IsSemisimpleRepresentation := hρ₀.isSemisimple
  obtain ⟨σ, hσ_ss, hσ_dim, -, hσ_approx⟩ :=
    exists_subrepresentation_mostFrobenii_approx_of_mul_prod ρ₀ ρ₁ hψ₀ hψ₁ hne
      (hρ₀.eventually_monic_and_natDegree_eq hP_monic)
      (fun _ hη ↦ hρ₀.eventually_coeff_norm_sub_mul_prod_le hc₀ hη)
      (fun _ hη ↦ hρ₁.eventually_coeff_norm_sub_mul_prod_le hc₁ hη)
  refine ⟨σ, hσ_dim, isAttached_iff_supNorm_le.mpr ⟨?_, IsOpenMap.id, fun η hη ↦ ?_⟩⟩
  · simpa only [ρ₀.toRepresentation_subrepresentation_toSubmodule σ] using hσ_ss
  · filter_upwards [hσ_approx η hη] with y hy x hx
    subst hx
    exact Polynomial.supNorm_le_iff.mpr hy

end TauCeti.ContinuousRep.IsAttached
