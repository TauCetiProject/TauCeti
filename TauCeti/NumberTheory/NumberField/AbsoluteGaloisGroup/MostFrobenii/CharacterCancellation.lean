/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Charpoly
public import TauCeti.RepresentationTheory.Semisimple.CharacterCancellation
import Mathlib.Analysis.Normed.Ring.Lemmas
import TauCeti.Analysis.Polynomial.Monic.Ultrametric
import TauCeti.RepresentationTheory.Character.Charpoly

/-!
# Cancellation of linear characters along the filter of most Frobenii

Combines characteristic-polynomial approximation along `TauCeti.GaloisRep.mostFrobenii` with
semisimple character cancellation and ultrametric monic factor cancellation.

## Main results

* `TauCeti.ContinuousRep.tendsto_neg_nextCoeff_mostFrobeniiAt_of_mul_prod`: along
  `mostFrobeniiAt F (j x)`, if `ρ` of rank `n + card T` is approximated at the trace index by
  `P y * ∏ l, (X - C (c l y))` with `P y` monic of degree `n` and `c l → a l`, then
  `-(P y).nextCoeff` converges to `tr (ρ x) - ∑ l, a l`.
* `TauCeti.ContinuousRep.finrank_eq_add_card_of_mostFrobenii_approx`: approximation of `ρ` along
  `mostFrobenii F` by `P y * ∏ l : ι, (X - C (ψ l y.frob : K))` with `P y` monic of degree `n`
  forces `Module.finrank K M = n + Fintype.card ι`.
* `TauCeti.ContinuousRep.tendsto_neg_nextCoeff_of_mostFrobenii_approx`: along
  `mostFrobeniiAt F g`, `-(P y).nextCoeff` converges to `tr (ρ g) - ∑ l, ψ l g` for any
  continuous representation `ρ` approximated along `mostFrobenii F` by
  `P y * ∏ l, (X - C (ψ l y.frob : K))`.
* `TauCeti.ContinuousRep.norm_coeff_subrepresentation_charpoly_sub_le`: over a characteristic-zero
  ultrametric normed field, a coefficientwise bound on `(ρ g).charpoly - Q * ∏ l, (X - C (ψ l g))`
  passes to `(σ g).charpoly - Q` for any subrepresentation `σ` with character `χ_ρ - ∑ l, ψ l`.
* `TauCeti.ContinuousRep.exists_subrepresentation_mostFrobenii_approx_of_mul_prod`: given
  approximations of `ρ₀` and `ρ₁` along `mostFrobenii F` by `P y * ∏ l, (X - C (ψᵢ l y.frob))`
  for disjoint families of continuous characters `ψ₀, ψ₁`, `ρ₀` has a semisimple `n`-dimensional
  subrepresentation approximated along `mostFrobenii F` by `P y`.

Adapted and generalized from `New.GaloisRep.Attached.tendsto_trace_sub`,
`New.GaloisRep.Attached.of_trace_sub`, and `New.GaloisRep.Attached.exists_attached_of_mul_prod`
(`grh/src/Lib/GaloisRep/Main/AllRanks.lean`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
open Filter Polynomial Topology
open scoped Polynomial
namespace TauCeti

namespace ContinuousRep
open GaloisRep

/-- Along `mostFrobeniiAt F (j x)`, if `ρ` of rank `n + card T` is approximated at the trace index
by `P y * ∏ l, (X - C (c l y))` (`P y` monic of degree `n`, `c l → a l`), then `-(P y).nextCoeff`
tends to `tr (ρ x) - ∑ l, a l`. -/
theorem tendsto_neg_nextCoeff_mostFrobeniiAt_of_mul_prod {F H K M T : Type*} [Field F] [Monoid H]
    [TopologicalSpace H] [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [AddCommGroup M]
    [Module K M] [Module.Free K M] [Module.Finite K M] [TopologicalSpace M] [IsModuleTopology K M]
    [Fintype T] (ρ : ContinuousRep H K M) {j : H → Field.absoluteGaloisGroup F} {x : H}
    (hj : ∀ s ∈ 𝓝 x, j '' s ∈ 𝓝 (j x)) {P : FrobeniusDatum F → K[X]} {c : T → FrobeniusDatum F → K}
    {a : T → K} {n : ℕ} (hdim : Module.finrank K M = n + Fintype.card T)
    (hP_monic : ∀ᶠ y in mostFrobeniiAt F (j x), (P y).Monic ∧ (P y).natDegree = n)
    (hc : ∀ l : T, Tendsto (c l) (mostFrobeniiAt F (j x)) (𝓝 (a l)))
    (h_approx : ∀ U ∈ 𝓝 (0 : K), ∀ᶠ y : FrobeniusDatum F in mostFrobeniiAt F (j x),
      ∀ z : H, j z = y.frob →
        ((ρ z).charpoly - P y * ∏ l : T, (X - C (c l y))).coeff (Module.finrank K M - 1) ∈ U) :
    Tendsto (fun y : FrobeniusDatum F ↦ -(P y).nextCoeff) (mostFrobeniiAt F (j x))
      (𝓝 (LinearMap.trace K M (ρ x) - ∑ l : T, a l)) := by
  by_cases hK : Subsingleton K
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  have _ : Nontrivial K := not_subsingleton_iff_nontrivial.mp hK
  rcases Nat.eq_zero_or_pos (Module.finrank K M) with hdim0 | hdim_pos
  · have hn0 : n = 0 := by omega
    have hcard0 : Fintype.card T = 0 := by omega
    have : Subsingleton M := (Module.finrank_eq_zero_iff_of_free K M).mp hdim0
    have : IsEmpty T := Fintype.card_eq_zero_iff.mp hcard0
    have hlim : LinearMap.trace K M (ρ x) - ∑ l : T, a l = 0 := by
      simp [Subsingleton.elim ((ρ x) : M →ₗ[K] M) 0]
    rw [hlim]
    exact tendsto_const_nhds.congr' (hP_monic.mono fun y ⟨_, hdeg⟩ ↦ by
      simp [Polynomial.nextCoeff, hdeg, hn0])
  have htr := ρ.tendsto_neg_coeff_trace_mostFrobeniiAt hj hdim_pos h_approx
  refine (htr.sub ((by fun_prop : Continuous fun f : T → K ↦ ∑ l : T, f l).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hc))).congr' (hP_monic.mono fun y ⟨hmon, hdeg⟩ ↦ ?_)
  let R : K[X] := ∏ l : T, (X - C (c l y))
  have hR_mon : R.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hPR_deg : (P y * R).natDegree = Module.finrank K M := by
    rw [hmon.natDegree_mul hR_mon, hdeg, hdim, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    simp
  rw [← hPR_deg, ← Polynomial.nextCoeff_of_natDegree_pos (hPR_deg.symm ▸ hdim_pos),
    hmon.nextCoeff_mul hR_mon]
  simp only [R, Polynomial.prod_X_sub_C_nextCoeff, Function.comp_apply]
  ring

/-- If a finite-dimensional continuous representation `ρ` of `Gal(F^alg/F)` over a normed field `K`
has Frobenius characteristic polynomials approximated along `mostFrobenii F` by
`P y * ∏ l : ι, (X - C (ψ l y.frob : K))` where `P y` is monic of degree `n`, then
`Module.finrank K M = n + Fintype.card ι`. -/
theorem finrank_eq_add_card_of_mostFrobenii_approx {F K M ι : Type*}
    [Field F] [NeBot (mostFrobenii F)] [NormedField K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
    [Fintype ι] (ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M)
    {ψ : ι → Field.absoluteGaloisGroup F →* Kˣ} {P : FrobeniusDatum F → K[X]} {n : ℕ}
    (hP_monic : ∀ᶠ y in mostFrobenii F, (P y).Monic ∧ (P y).natDegree = n)
    (hρ : ∀ η > 0, ∀ᶠ y in mostFrobenii F, ∀ i : ℕ,
      ‖((ρ y.frob).charpoly - P y * ∏ l : ι, (X - C (ψ l y.frob : K))).coeff i‖ ≤ η) :
    Module.finrank K M = n + Fintype.card ι := by
  obtain ⟨y, ⟨hmon, hdeg⟩, hy⟩ := (hP_monic.and (hρ (1 / 2) (by norm_num))).exists
  have hR : (∏ l : ι, (X - C (ψ l y.frob : K))).Monic :=
    Polynomial.monic_prod_X_sub_C _ _
  set Q := P y * ∏ l : ι, (X - C (ψ l y.frob : K))
  have hQmon : Q.Monic := hmon.mul hR
  have hQdeg : Q.natDegree = n + Fintype.card ι := by
    rw [hmon.natDegree_mul hR, hdeg, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    simp
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlead : ((ρ y.frob).charpoly - Q).coeff Q.natDegree = -1 := by
      simp [coeff_eq_zero_of_natDegree_lt ((ρ y.frob).charpoly_natDegree.trans_lt (hQdeg ▸ hlt)),
        hQmon.coeff_natDegree]
    have h := hy Q.natDegree
    rw [hlead, norm_neg, norm_one] at h
    linarith
  · have hlead : ((ρ y.frob).charpoly - Q).coeff (ρ y.frob).charpoly.natDegree = 1 := by
      simp [coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt ((ρ y.frob).charpoly_natDegree ▸ hgt)),
        (ρ y.frob).charpoly_monic.coeff_natDegree]
    have h := hy (ρ y.frob).charpoly.natDegree
    rw [hlead, norm_one] at h
    linarith

/-- If a finite-dimensional continuous representation `ρ` of `Gal(F^alg/F)` over a normed field `K`
has Frobenius characteristic polynomials approximated along `mostFrobenii F` by
`P y * ∏ l : ι, (X - C (ψ l y.frob : K))` for continuous characters `ψ` and monic degree-`n`
polynomials `P y`, then `-(P y).nextCoeff` converges along `mostFrobeniiAt F g` to
`tr (ρ g) - ∑ l, ψ l g`. -/
theorem tendsto_neg_nextCoeff_of_mostFrobenii_approx {F K M ι : Type*} [Field F] [NormedField K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M]
    [IsModuleTopology K M] [Fintype ι] (ρ : ContinuousRep (Field.absoluteGaloisGroup F) K M)
    {ψ : ι → Field.absoluteGaloisGroup F →* Kˣ} (hψ : ∀ l, Continuous fun g ↦ (ψ l g : K))
    {P : FrobeniusDatum F → K[X]} {n : ℕ}
    (hP_monic : ∀ᶠ y in mostFrobenii F, (P y).Monic ∧ (P y).natDegree = n)
    (hρ : ∀ η > 0, ∀ᶠ y in mostFrobenii F, ∀ i : ℕ,
      ‖((ρ y.frob).charpoly - P y * ∏ l : ι, (X - C (ψ l y.frob : K))).coeff i‖ ≤ η)
    (g : Field.absoluteGaloisGroup F) :
    Tendsto (fun y : FrobeniusDatum F ↦ -(P y).nextCoeff) (mostFrobeniiAt F g)
      (𝓝 (LinearMap.trace K M (ρ g) - ∑ l : ι, (ψ l g : K))) := by
  by_cases hbot : mostFrobeniiAt F g = ⊥
  · simp [hbot]
  have : NeBot (mostFrobeniiAt F g) := ⟨hbot⟩
  have : NeBot (mostFrobenii F) := neBot_of_le (mostFrobeniiAt_le_mostFrobenii g)
  exact ρ.tendsto_neg_nextCoeff_mostFrobeniiAt_of_mul_prod (j := id) (fun _ hs ↦ by simpa using hs)
    (finrank_eq_add_card_of_mostFrobenii_approx ρ hP_monic hρ)
    (mostFrobeniiAt_le_mostFrobenii g hP_monic)
    (fun l ↦ (hψ l).continuousAt.tendsto.comp (tendsto_frob_mostFrobeniiAt g)) fun U hU ↦
    (Filter.Eventually.mono
      ((Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun η hη ↦
        (hρ η hη).mono fun _ hy ↦ mem_closedBall_zero_iff.mpr (hy _)).mono_left
        (mostFrobeniiAt_le_mostFrobenii g) hU)
      fun _ hy _ hzy ↦ by subst hzy; exact hy)

/-- If `σ` is a subrepresentation of `ρ` whose character equals `χ_ρ - ∑ l, ψ l` over a
characteristic-zero ultrametric normed field `K`, then any coefficientwise bound on
`(ρ g).charpoly - Q * ∏ l, (X - C (ψ l g))` passes to `(σ g).charpoly - Q`. -/
theorem norm_coeff_subrepresentation_charpoly_sub_le {G K M ι : Type*} [Monoid G]
    [TopologicalSpace G] [NormedField K] [CharZero K] [IsUltrametricDist K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M] [Fintype ι]
    (ρ : ContinuousRep G K M) (σ : Subrepresentation ρ.toRepresentation)
    {ψ : ι → G →* Kˣ}
    (hσ_char : ∀ g, σ.toRepresentation.character g =
      ρ.toRepresentation.character g - ∑ l : ι, (ψ l g : K))
    {g : G} {Q : K[X]} {η : ℝ}
    (hbound : ∀ i : ℕ, ‖((ρ g).charpoly - Q * ∏ l : ι, (X - C (ψ l g : K))).coeff i‖ ≤ η)
    (i : ℕ) :
    ‖((ρ.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule g).charpoly - Q).coeff i‖ ≤
      η := by
  have hcp := Representation.charpoly_eq_mul_prod_of_trace_eq_sub_sum (ρ := ρ.toRepresentation)
    (σ := (ρ.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule).toRepresentation)
    (ψ := fun l ↦ (Units.coeHom K).comp (ψ l)) (fun x ↦ by
      rw [ρ.toRepresentation_subrepresentation_toSubmodule σ]
      simpa [Representation.character] using hσ_char x) g
  simp only [ContinuousRep.coe_toRepresentation, MonoidHom.comp_apply, Units.coeHom_apply] at hcp
  refine Polynomial.Monic.norm_coeff_le_of_mul (q := ∏ l : ι, (X - C (ψ l g : K)))
    (Polynomial.monic_prod_X_sub_C _ _) (fun j ↦ ?_) i
  rw [sub_mul, ← hcp]
  exact hbound j

/-- If continuous representations `ρ₀` and `ρ₁` of `Gal(F^alg/F)` over a characteristic-zero
ultrametric normed field `K` (with `ρ₀` semisimple) have Frobenius characteristic polynomials
approximated along `mostFrobenii F` by `P y * ∏ l, (X - C (ψᵢ l y.frob))`, where `P y` is monic of
degree `n` and `ψ₀`, `ψ₁` are continuous characters with no common member, then `ρ₀` has a
semisimple `n`-dimensional subrepresentation `σ` with character `tr ρ₀ - ∑ l, ψ₀ l` whose
Frobenius characteristic polynomials are approximated along `mostFrobenii F` by `P y`. -/
theorem exists_subrepresentation_mostFrobenii_approx_of_mul_prod {F K M₀ M₁ ι₀ ι₁ : Type*}
    [Field F] [∀ g : Field.absoluteGaloisGroup F, NeBot (mostFrobeniiAt F g)] [NormedField K]
    [CharZero K] [IsUltrametricDist K] [AddCommGroup M₀] [Module K M₀] [FiniteDimensional K M₀]
    [TopologicalSpace M₀] [IsModuleTopology K M₀] [AddCommGroup M₁] [Module K M₁]
    [FiniteDimensional K M₁] [TopologicalSpace M₁] [IsModuleTopology K M₁] [Fintype ι₀] [Fintype ι₁]
    (ρ₀ : ContinuousRep (Field.absoluteGaloisGroup F) K M₀)
    (ρ₁ : ContinuousRep (Field.absoluteGaloisGroup F) K M₁)
    [ρ₀.toRepresentation.IsSemisimpleRepresentation] {ψ₀ : ι₀ → Field.absoluteGaloisGroup F →* Kˣ}
    {ψ₁ : ι₁ → Field.absoluteGaloisGroup F →* Kˣ} (hψ₀ : ∀ l, Continuous fun g ↦ (ψ₀ l g : K))
    (hψ₁ : ∀ l, Continuous fun g ↦ (ψ₁ l g : K)) (hne : ∀ l₀ l₁, ψ₀ l₀ ≠ ψ₁ l₁)
    {P : FrobeniusDatum F → K[X]} {n : ℕ}
    (hP_monic : ∀ᶠ y in mostFrobenii F, (P y).Monic ∧ (P y).natDegree = n)
    (hρ₀ : ∀ η > 0, ∀ᶠ y in mostFrobenii F, ∀ i : ℕ,
      ‖((ρ₀ y.frob).charpoly - P y * ∏ l : ι₀, (X - C (ψ₀ l y.frob : K))).coeff i‖ ≤ η)
    (hρ₁ : ∀ η > 0, ∀ᶠ y in mostFrobenii F, ∀ i : ℕ,
      ‖((ρ₁ y.frob).charpoly - P y * ∏ l : ι₁, (X - C (ψ₁ l y.frob : K))).coeff i‖ ≤ η) :
    ∃ σ : Subrepresentation ρ₀.toRepresentation,
      σ.toRepresentation.IsSemisimpleRepresentation ∧ Module.finrank K σ.toSubmodule = n ∧
      (∀ g, σ.toRepresentation.character g =
        ρ₀.toRepresentation.character g - ∑ l : ι₀, (ψ₀ l g : K)) ∧
      ∀ η > 0, ∀ᶠ y in mostFrobenii F, ∀ i : ℕ,
        ‖((ρ₀.subrepresentation σ.toSubmodule σ.apply_mem_toSubmodule y.frob).charpoly -
          P y).coeff i‖ ≤ η := by
  have : NeBot (mostFrobenii F) := neBot_of_le (mostFrobeniiAt_le_mostFrobenii (F := F) 1)
  have hlim₀ := tendsto_neg_nextCoeff_of_mostFrobenii_approx ρ₀ hψ₀ hP_monic hρ₀
  have hdim₀ := finrank_eq_add_card_of_mostFrobenii_approx ρ₀ hP_monic hρ₀
  have hlim₁ := tendsto_neg_nextCoeff_of_mostFrobenii_approx ρ₁ hψ₁ hP_monic hρ₁
  obtain ⟨σ, hσ_ss, hσ_dim, hσ_char⟩ := Representation.exists_subrepresentation_character_eq_sub_sum
    hne fun g ↦ tendsto_nhds_unique (hlim₀ g) (hlim₁ g)
  exact ⟨σ, hσ_ss, by omega, hσ_char, fun η hη ↦ (hρ₀ η hη).mono fun _ hy i ↦
    ρ₀.norm_coeff_subrepresentation_charpoly_sub_le σ hσ_char hy i⟩
end ContinuousRep
end TauCeti
