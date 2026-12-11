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
`w ↦ P w * ∏ l, (X - C (cᵢ l w))` where, along `mostFrobenii F`, `P w` is monic of degree `n` and
`cᵢ l w` agrees with the value of a continuous character `ψᵢ l : G_F →* Kˣ` at `y.frob`.

* `TauCeti.ContinuousRep.IsAttached.eventually_coeff_norm_sub_mul_prod_le` converts attachment to
  `w ↦ P w * ∏ l, (X - C (c l w))` together with `c l y.place = ψ l y.frob` along `mostFrobenii F`
  into coefficientwise approximation of `(ρ y.frob).charpoly` by
  `P y.place * ∏ l, (X - C (ψ l y.frob))`.
* `TauCeti.ContinuousRep.IsAttached.tendsto_neg_nextCoeff_of_mul_prod` shows that
  `-(P y.place).nextCoeff` converges along `mostFrobeniiAt F g` to `tr (ρ g) - ∑ l, ψ l g`.
* `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_mul_prod` deduces that any representation
  `r` attached to `P` has `tr (r g) = tr (ρ g) - ∑ l, ψ l g` for every `g` with
  `NeBot (mostFrobeniiAt F g)`.
* `TauCeti.ContinuousRep.IsAttached.exists_subrepresentation_isAttached_of_mul_prod` packages
  `TauCeti.ContinuousRep.exists_subrepresentation_mostFrobenii_approx_of_mul_prod` into
  `IsAttached`: when `K` is characteristic zero and ultrametric and the character strings `ψ₀`,
  `ψ₁` are disjoint, `ρ₀` has a semisimple `n`-dimensional subrepresentation attached to `P`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.eventually_coeff_norm_sub_mul_prod_le`: coefficientwise
  approximation of `(ρ y.frob).charpoly` by `P y.place * ∏ l, (X - C (ψ l y.frob))`.
* `TauCeti.ContinuousRep.IsAttached.tendsto_neg_nextCoeff_of_mul_prod`: convergence of
  `-(P y.place).nextCoeff` to `tr (ρ g) - ∑ l, ψ l g` for an attached representation.
* `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_mul_prod`: trace identity
  `tr (r g) = tr (ρ g) - ∑ l, ψ l g` for any representation `r` attached to `P`.
* `TauCeti.ContinuousRep.IsAttached.exists_subrepresentation_isAttached_of_mul_prod`: existence of
  an `n`-dimensional subrepresentation of `ρ₀` attached to `P` when two attached representations
  carry disjoint character strings.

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

/-- If `ρ` is attached to `w ↦ P w * ∏ l, (X - C (c l w))` and `c l y.place = ψ l y.frob` along
`mostFrobenii F`, then for every `η > 0` the coefficients of `(ρ y.frob).charpoly` eventually lie
within `η` of those of `P y.place * ∏ l, (X - C (ψ l y.frob : K))`. -/
theorem eventually_coeff_norm_sub_mul_prod_le {ι : Type*} [Fintype ι]
    {ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
    {P : HeightOneSpectrum (𝓞 F) → K[X]} {c : ι → HeightOneSpectrum (𝓞 F) → K}
    {ψ : ι → Field.absoluteGaloisGroup F →* Kˣ}
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι, (X - C (c l w))) id)
    (hc : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι, c l y.place = (ψ l y.frob : K))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ i : ℕ,
      ‖((ρ y.frob).charpoly - P y.place * ∏ l : ι, (X - C (ψ l y.frob : K))).coeff i‖ ≤ η := by
  obtain ⟨-, -, hρ_approx⟩ := isAttached_iff_supNorm_le.mp hρ
  filter_upwards [hρ_approx η hη, hc] with y hy hcy i
  have hprod : ∏ l : ι, (X - C (c l y.place)) = ∏ l : ι, (X - C (ψ l y.frob : K)) :=
    Finset.prod_congr rfl fun l _ ↦ by rw [hcy l]
  rw [← hprod]
  exact Polynomial.supNorm_le_iff.mp (hy y.frob rfl) i

variable [IsModuleTopology K M]

/-- If `ρ` is attached to `w ↦ P w * ∏ l, (X - C (c l w))` along `mostFrobenii F`, where
eventually `P y.place` is monic of degree `n` and `c l y.place = ψ l y.frob` for continuous
characters `ψ`, then `-(P y.place).nextCoeff` converges along `mostFrobeniiAt F g` to
`LinearMap.trace K M (ρ g) - ∑ l, (ψ l g : K)`. -/
theorem tendsto_neg_nextCoeff_of_mul_prod {ι : Type*} [Fintype ι]
    {ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
    {P : HeightOneSpectrum (𝓞 F) → K[X]} {c : ι → HeightOneSpectrum (𝓞 F) → K}
    {ψ : ι → Field.absoluteGaloisGroup F →* Kˣ} {n : ℕ}
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι, (X - C (c l w))) id)
    (hψ : ∀ l, Continuous fun g ↦ (ψ l g : K))
    (hP_monic : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      (P y.place).Monic ∧ (P y.place).natDegree = n)
    (hc : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι, c l y.place = (ψ l y.frob : K))
    (g : Field.absoluteGaloisGroup F) :
    Tendsto (fun y : FrobeniusDatum F ↦ -(P y.place).nextCoeff) (mostFrobeniiAt F g)
      (𝓝 (LinearMap.trace K M (ρ g) - ∑ l : ι, (ψ l g : K))) :=
  tendsto_neg_nextCoeff_of_mostFrobenii_approx ρ hψ hP_monic
    (fun _ hη ↦ hρ.eventually_coeff_norm_sub_mul_prod_le hc hη) g

/-- If `r` is attached to `P` and `ρ` is attached to `w ↦ P w * ∏ l, (X - C (c l w))`, where along
`mostFrobenii F` the polynomial `P y.place` is monic of degree `n` and `c l y.place = ψ l y.frob`
for continuous characters `ψ`, then `tr (r g) = tr (ρ g) - ∑ l, ψ l g` at every `g` with
`NeBot (mostFrobeniiAt F g)`. -/
theorem trace_eq_sub_sum_of_mul_prod {N ι : Type*}
    [AddCommGroup N] [Module K N] [FiniteDimensional K N] [TopologicalSpace N]
    [IsModuleTopology K N] [Fintype ι]
    {r : ContinuousRep (Field.absoluteGaloisGroup F) K N}
    {ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M}
    {P : HeightOneSpectrum (𝓞 F) → K[X]} {c : ι → HeightOneSpectrum (𝓞 F) → K}
    {ψ : ι → Field.absoluteGaloisGroup F →* Kˣ} {n : ℕ}
    (hr : r.IsAttached P id)
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι, (X - C (c l w))) id)
    (hψ : ∀ l, Continuous fun g ↦ (ψ l g : K))
    (hP_monic : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      (P y.place).Monic ∧ (P y.place).natDegree = n)
    (hc : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι, c l y.place = (ψ l y.frob : K))
    (g : Field.absoluteGaloisGroup F) [NeBot (mostFrobeniiAt F g)] :
    LinearMap.trace K N (r g) = LinearMap.trace K M (ρ g) - ∑ l : ι, (ψ l g : K) := by
  have hr' : r.IsAttached (fun w ↦ P w * ∏ l : Empty, (X - C (Empty.elim l))) id := by
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using hr
  have hlim_r := hr'.tendsto_neg_nextCoeff_of_mul_prod
    (ψ := fun l : Empty ↦ Empty.elim l) (fun l ↦ Empty.elim l) hP_monic
    (Eventually.of_forall fun _ l ↦ Empty.elim l) g
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hlim_r
  exact tendsto_nhds_unique hlim_r (hρ.tendsto_neg_nextCoeff_of_mul_prod hψ hP_monic hc g)

/-- **Cancelling disjoint character strings from attached representations.** If `ρ₀` and `ρ₁` are
attached to `w ↦ P w * ∏ l, (X - C (cᵢ l w))` over a characteristic-zero ultrametric normed field
`K`, where along `mostFrobenii F` the polynomial `P y.place` is monic of degree `n` and
`cᵢ l y.place = ψᵢ l y.frob` for disjoint strings of continuous characters `ψ₀`, `ψ₁`, then `ρ₀`
has an `n`-dimensional subrepresentation attached to `P`. -/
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
    {ψ₁ : ι₁ → Field.absoluteGaloisGroup F →* Kˣ} {n : ℕ}
    (hρ₀ : ρ₀.IsAttached (fun w ↦ P w * ∏ l : ι₀, (X - C (c₀ l w))) id)
    (hρ₁ : ρ₁.IsAttached (fun w ↦ P w * ∏ l : ι₁, (X - C (c₁ l w))) id)
    (hψ₀ : ∀ l, Continuous fun g ↦ (ψ₀ l g : K))
    (hψ₁ : ∀ l, Continuous fun g ↦ (ψ₁ l g : K))
    (hne : ∀ l₀ l₁, ψ₀ l₀ ≠ ψ₁ l₁)
    (hP_monic : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F,
      (P y.place).Monic ∧ (P y.place).natDegree = n)
    (hc₀ : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι₀, c₀ l y.place = (ψ₀ l y.frob : K))
    (hc₁ : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι₁, c₁ l y.place = (ψ₁ l y.frob : K)) :
    ∃ σ : Subrepresentation ρ₀.toRepresentation,
      Module.finrank K σ.toSubmodule = n ∧
      (ρ₀.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule).IsAttached P id := by
  have : ρ₀.toRepresentation.IsSemisimpleRepresentation := hρ₀.isSemisimple
  obtain ⟨σ, hσ_ss, hσ_dim, -, hσ_approx⟩ :=
    exists_subrepresentation_mostFrobenii_approx_of_mul_prod ρ₀ ρ₁ hψ₀ hψ₁ hne hP_monic
      (fun _ hη ↦ hρ₀.eventually_coeff_norm_sub_mul_prod_le hc₀ hη)
      (fun _ hη ↦ hρ₁.eventually_coeff_norm_sub_mul_prod_le hc₁ hη)
  refine ⟨σ, hσ_dim, isAttached_iff_supNorm_le.mpr ⟨?_, IsOpenMap.id, fun η hη ↦ ?_⟩⟩
  · simpa only [ρ₀.toRepresentation_subrepresentation_toSubmodule σ] using hσ_ss
  · filter_upwards [hσ_approx η hη] with y hy x hx
    subst hx
    exact Polynomial.supNorm_le_iff.mpr hy

end TauCeti.ContinuousRep.IsAttached
