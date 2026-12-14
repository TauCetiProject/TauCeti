/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.RepresentationTheory.Character.Charpoly.Ultrametric
import TauCeti.RepresentationTheory.Semisimple.CharacterCancellation
import TauCeti.Topology.Algebra.Polynomial.Basic

/-!
# Cancelling character strings from attached Galois representations

Let `F` be a field and `K` a topological field. This file studies attached continuous
representations (`TauCeti.ContinuousRep.IsAttached`) whose Frobenius characteristic polynomials
carry linear factors coming from continuous characters `ψᵢ l : G_F →* Kˣ`.

* `TauCeti.ContinuousRep.IsAttached.charpoly_mul_prod_eq` proves over any Hausdorff topological
  field `K` (without assuming `P` is monic) that if `ρ` and `σ` are attached through `j` and `j'`
  to `w ↦ P w * ∏ l, (X - C (c₀ l w))` and `w ↦ P w * ∏ l, (X - C (c₁ l w))`, where along
  `mostFrobeniiAt F (j x)` (`j x = j' x'`) the roots `cᵢ l y.place` agree with continuous
  characters `ψᵢ l y.frob`, then the cross-products of characteristic polynomials agree:
  `(ρ x).charpoly * ∏ l, (X - C (ψ₁ l (j x))) = (σ x').charpoly * ∏ l, (X - C (ψ₀ l (j x)))`.
* `TauCeti.ContinuousRep.IsAttached.trace_sub_sum_eq` and
  `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_mul_prod` read off the resulting trace
  identities by comparing next coefficients.
* `TauCeti.ContinuousRep.IsAttached.exists_subrepresentation_isAttached_of_mul_prod` cancels
  disjoint character strings `ψ₀`, `ψ₁` over a characteristic-zero ultrametric normed field `K`
  (again without assuming `P` is monic), producing a subrepresentation of `ρ₀` of dimension
  `Module.finrank K M - Fintype.card ι₀` attached to `P`.

## Main results

* `TauCeti.ContinuousRep.IsAttached.charpoly_mul_prod_eq`: pointwise cross-product identity
  for characteristic polynomials of two representations attached to common factor `P` times
  character strings.
* `TauCeti.ContinuousRep.IsAttached.trace_sub_sum_eq`: trace identity
  `tr (ρ x) - ∑ l, ψ₀ l (j x) = tr (σ x') - ∑ l, ψ₁ l (j x)`.
* `TauCeti.ContinuousRep.IsAttached.trace_eq_sub_sum_of_mul_prod`: specialization to `ι₁ = Empty`,
  giving `tr (r x') = tr (ρ x) - ∑ l, ψ l (j x)` for any representation `r` attached to `P`.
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

section Topological

variable {F H H' K M N : Type*} [Field F] [Monoid H] [TopologicalSpace H] [Monoid H']
  [TopologicalSpace H'] [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  [IsModuleTopology K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] [TopologicalSpace N]

variable [T2Space K] [IsModuleTopology K N]

/-- Pointwise cross-product identity for two representations attached through `j` and `j'` to a
common polynomial system `P` (not necessarily monic) multiplied by character strings `ψ₀` and `ψ₁`:
at any `x : H` and `x' : H'` with `j x = j' x'` and `NeBot (mostFrobeniiAt F (j x))`,
`(ρ x).charpoly * ∏ l, (X - C (ψ₁ l (j x))) = (σ x').charpoly * ∏ l, (X - C (ψ₀ l (j x)))`. -/
theorem charpoly_mul_prod_eq {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    {ρ : ContinuousRep H K M} {σ : ContinuousRep H' K N}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {c₀ : ι₀ → HeightOneSpectrum (𝓞 F) → K} {c₁ : ι₁ → HeightOneSpectrum (𝓞 F) → K}
    {ψ₀ : ι₀ → Field.absoluteGaloisGroup F →* Kˣ}
    {ψ₁ : ι₁ → Field.absoluteGaloisGroup F →* Kˣ}
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι₀, (X - C (c₀ l w))) j)
    (hσ : σ.IsAttached (fun w ↦ P w * ∏ l : ι₁, (X - C (c₁ l w))) j')
    (hψ₀ : ∀ l, Continuous fun g ↦ (ψ₀ l g : K))
    (hψ₁ : ∀ l, Continuous fun g ↦ (ψ₁ l g : K))
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x')
    (hc₀ : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ l : ι₀, c₀ l y.place = (ψ₀ l y.frob : K))
    (hc₁ : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ l : ι₁, c₁ l y.place = (ψ₁ l y.frob : K)) :
    (ρ x).charpoly * ∏ l : ι₁, (X - C (ψ₁ l (j x) : K)) =
      (σ x').charpoly * ∏ l : ι₀, (X - C (ψ₀ l (j x) : K)) := by
  have hc₀_lim : ∀ l : ι₀,
      Tendsto (fun y : FrobeniusDatum F ↦ c₀ l y.place) (mostFrobeniiAt F (j x))
        (𝓝 (ψ₀ l (j x) : K)) := fun l ↦
    ((hψ₀ l).continuousAt.tendsto.comp (tendsto_frob_mostFrobeniiAt (j x))).congr'
      (hc₀.mono fun _ hy ↦ (hy l).symm)
  have hc₁_lim : ∀ l : ι₁,
      Tendsto (fun y : FrobeniusDatum F ↦ c₁ l y.place) (mostFrobeniiAt F (j x))
        (𝓝 (ψ₁ l (j x) : K)) := fun l ↦
    ((hψ₁ l).continuousAt.tendsto.comp (tendsto_frob_mostFrobeniiAt (j x))).congr'
      (hc₁.mono fun _ hy ↦ (hy l).symm)
  ext i
  have hL := Polynomial.tendsto_coeff_mul (i := i) (fun k _ ↦ hρ.tendsto_charpoly_coeff x k)
    (fun k _ ↦ ((TauCeti.Polynomial.continuous_coeff_prod_X_sub_C Finset.univ k).tendsto _).comp
      (tendsto_pi_nhds.mpr hc₁_lim))
  have hR := Polynomial.tendsto_coeff_mul (i := i) (fun k _ ↦ hxx' ▸ hσ.tendsto_charpoly_coeff x' k)
    (fun k _ ↦ ((TauCeti.Polynomial.continuous_coeff_prod_X_sub_C Finset.univ k).tendsto _).comp
      (tendsto_pi_nhds.mpr hc₀_lim))
  have hEq : (fun y : FrobeniusDatum F ↦
      ((P y.place * ∏ l : ι₀, (X - C (c₀ l y.place))) *
        ∏ l : ι₁, (X - C (c₁ l y.place))).coeff i) =
      (fun y : FrobeniusDatum F ↦
      ((P y.place * ∏ l : ι₁, (X - C (c₁ l y.place))) *
        ∏ l : ι₀, (X - C (c₀ l y.place))).coeff i) := by
    ext y; rw [mul_right_comm]
  exact tendsto_nhds_unique (hEq ▸ hL) hR

/-- Pointwise trace identity for two representations attached through `j` and `j'` to a common
polynomial system `P` (not necessarily monic) multiplied by character strings `ψ₀` and `ψ₁`. -/
theorem trace_sub_sum_eq {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    {ρ : ContinuousRep H K M} {σ : ContinuousRep H' K N}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {c₀ : ι₀ → HeightOneSpectrum (𝓞 F) → K} {c₁ : ι₁ → HeightOneSpectrum (𝓞 F) → K}
    {ψ₀ : ι₀ → Field.absoluteGaloisGroup F →* Kˣ}
    {ψ₁ : ι₁ → Field.absoluteGaloisGroup F →* Kˣ}
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι₀, (X - C (c₀ l w))) j)
    (hσ : σ.IsAttached (fun w ↦ P w * ∏ l : ι₁, (X - C (c₁ l w))) j')
    (hψ₀ : ∀ l, Continuous fun g ↦ (ψ₀ l g : K))
    (hψ₁ : ∀ l, Continuous fun g ↦ (ψ₁ l g : K))
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x')
    (hc₀ : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ l : ι₀, c₀ l y.place = (ψ₀ l y.frob : K))
    (hc₁ : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ l : ι₁, c₁ l y.place = (ψ₁ l y.frob : K)) :
    LinearMap.trace K M (ρ x) - ∑ l : ι₀, (ψ₀ l (j x) : K) =
      LinearMap.trace K N (σ x') - ∑ l : ι₁, (ψ₁ l (j x) : K) := by
  have hcp := charpoly_mul_prod_eq hρ hσ hψ₀ hψ₁ hxx' hc₀ hc₁
  have hnext := congrArg Polynomial.nextCoeff hcp
  rw [(ρ x).charpoly_monic.nextCoeff_mul (Polynomial.monic_prod_X_sub_C _ _),
    (σ x').charpoly_monic.nextCoeff_mul (Polynomial.monic_prod_X_sub_C _ _),
    Polynomial.prod_X_sub_C_nextCoeff, Polynomial.prod_X_sub_C_nextCoeff] at hnext
  have htrρ : (ρ x).charpoly.nextCoeff = -LinearMap.trace K M (ρ x) := by
    rw [LinearMap.trace_eq_neg_charpoly_nextCoeff, neg_neg]
  have htrσ : (σ x').charpoly.nextCoeff = -LinearMap.trace K N (σ x') := by
    rw [LinearMap.trace_eq_neg_charpoly_nextCoeff, neg_neg]
  rw [htrρ, htrσ] at hnext
  linear_combination -hnext

/-- If `r` is attached to `P` through `j'` and `ρ` is attached to
`w ↦ P w * ∏ l, (X - C (c l w))` through `j` over a Hausdorff topological field `K`, where along
`mostFrobeniiAt F (j x)` (`j x = j' x'`) we have `c l y.place = ψ l y.frob` for continuous
characters `ψ`, then `tr (r x') = tr (ρ x) - ∑ l, ψ l (j x)`. -/
theorem trace_eq_sub_sum_of_mul_prod {ι : Type*} [Fintype ι]
    {r : ContinuousRep H' K N} {ρ : ContinuousRep H K M}
    {P : HeightOneSpectrum (𝓞 F) → K[X]}
    {j : H → Field.absoluteGaloisGroup F} {j' : H' → Field.absoluteGaloisGroup F}
    {c : ι → HeightOneSpectrum (𝓞 F) → K}
    {ψ : ι → Field.absoluteGaloisGroup F →* Kˣ}
    (hr : r.IsAttached P j')
    (hρ : ρ.IsAttached (fun w ↦ P w * ∏ l : ι, (X - C (c l w))) j)
    (hψ : ∀ l, Continuous fun g ↦ (ψ l g : K))
    {x : H} {x' : H'} [NeBot (mostFrobeniiAt F (j x))] (hxx' : j x = j' x')
    (hc : ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ l : ι, c l y.place = (ψ l y.frob : K)) :
    LinearMap.trace K N (r x') = LinearMap.trace K M (ρ x) - ∑ l : ι, (ψ l (j x) : K) := by
  have hr' : r.IsAttached (fun w ↦ P w * ∏ l : Empty, (X - C (l.elim : K))) j' := by
    simpa using hr
  have h := trace_sub_sum_eq (c₁ := fun (l : Empty) _ ↦ l.elim)
    (ψ₁ := fun (l : Empty) ↦ l.elim) hρ hr' hψ (fun l ↦ l.elim) hxx' hc
    (Eventually.of_forall fun _ l ↦ l.elim)
  simpa using h.symm

end Topological

section Normed

variable {F K M M₁ : Type*} [Field F] [NormedField K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
  [IsModuleTopology K M]
  [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁] [TopologicalSpace M₁]
  [IsModuleTopology K M₁]

/-- **Cancelling disjoint character strings from attached representations.** If `ρ₀` and `ρ₁` are
attached to `w ↦ P w * ∏ l, (X - C (cᵢ l w))` over a characteristic-zero ultrametric normed field
`K`, where along `mostFrobenii F` we have `cᵢ l y.place = ψᵢ l y.frob` for disjoint strings of
continuous characters `ψ₀`, `ψ₁`, then `ρ₀` has a subrepresentation of dimension
`Module.finrank K M - Fintype.card ι₀` attached to `P`. -/
theorem exists_subrepresentation_isAttached_of_mul_prod {ι₀ ι₁ : Type*}
    [∀ g : Field.absoluteGaloisGroup F, NeBot (mostFrobeniiAt F g)]
    [CharZero K] [IsUltrametricDist K]
    [Fintype ι₀] [Fintype ι₁]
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
    (hc₀ : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι₀, c₀ l y.place = (ψ₀ l y.frob : K))
    (hc₁ : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ l : ι₁, c₁ l y.place = (ψ₁ l y.frob : K)) :
    ∃ σ : Subrepresentation ρ₀.toRepresentation,
      Module.finrank K σ.toSubmodule = Module.finrank K M - Fintype.card ι₀ ∧
      (ρ₀.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule).IsAttached P id := by
  have : ρ₀.toRepresentation.IsSemisimpleRepresentation := hρ₀.isSemisimple
  have hchar : ∀ g : Field.absoluteGaloisGroup F,
      ρ₀.toRepresentation.character g - ∑ l : ι₀, (ψ₀ l g : K) =
        ρ₁.toRepresentation.character g - ∑ l : ι₁, (ψ₁ l g : K) := fun g ↦ by
    simpa only [Representation.character, ContinuousRep.coe_toRepresentation, id_eq] using
      trace_sub_sum_eq hρ₀ hρ₁ hψ₀ hψ₁ (x := g) (x' := g) rfl
        (mostFrobeniiAt_le_mostFrobenii g hc₀) (mostFrobeniiAt_le_mostFrobenii g hc₁)
  obtain ⟨σ, hσ_ss, hσ_dim, hσ_char⟩ :=
    Representation.exists_subrepresentation_character_eq_sub_sum hne hchar
  obtain ⟨-, -, hρ₀_approx⟩ := isAttached_iff_supNorm_le.mp hρ₀
  refine ⟨σ, by omega, isAttached_iff_supNorm_le.mpr ⟨?_, IsOpenMap.id, fun η hη ↦ ?_⟩⟩
  · simpa only [ρ₀.toRepresentation_subrepresentation_toSubmodule σ] using hσ_ss
  · have htr : ∀ g, LinearMap.trace K σ.toSubmodule
        ((ρ₀.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule).toRepresentation g) =
          LinearMap.trace K M (ρ₀.toRepresentation g) -
            ∑ l : ι₀, ((Units.coeHom K).comp (ψ₀ l)) g := fun g ↦ by
      simpa only [Representation.character, ρ₀.toRepresentation_subrepresentation_toSubmodule σ,
        MonoidHom.comp_apply, Units.coeHom_apply] using hσ_char g
    filter_upwards [hρ₀_approx η hη, hc₀] with y hy hcy x hx
    subst hx
    have hprod : ∏ l : ι₀, (X - C (c₀ l y.place)) = ∏ l : ι₀, (X - C (ψ₀ l y.frob : K)) :=
      Finset.prod_congr rfl fun l _ ↦ by rw [hcy l]
    refine Polynomial.supNorm_le_iff.mpr fun i ↦ by
      simpa only [ContinuousRep.coe_toRepresentation] using
        Representation.norm_coeff_charpoly_sub_le_of_trace_eq_sub_sum ρ₀.toRepresentation
          (ρ₀.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule).toRepresentation htr
          (fun j ↦ by
            simpa only [ContinuousRep.coe_toRepresentation, MonoidHom.comp_apply,
              Units.coeHom_apply, ← hprod] using Polynomial.supNorm_le_iff.mp (hy y.frob rfl) j) i

end Normed

end TauCeti.ContinuousRep.IsAttached
