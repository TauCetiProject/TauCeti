/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
public import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.DecompositionGroup
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Index
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.Norm.Subgroup
public import TauCeti.RingTheory.NormTrace.BaseChange
public import TauCeti.RingTheory.NormTrace.Pi

/-!
# Norm equations in the local étale algebras

For a number-field extension `L/K`, the local norm is the norm of `K_v ⊗[K] L`.
The semilocal comparisons identify its image with products of norms from all completions
above the place, including split algebras and real and complex places.

## Main results

* `TauCeti.mem_range_normUnits_adicCompletion_iff` and
  `TauCeti.mem_range_normUnits_completion_iff`: the local norm range as products of norms.
* `TauCeti.exists_unit_preimages_of_isUnramifiedAt`: a unit has integral unit preimages
  if one completion above the place is unramified.
* `TauCeti.mem_range_normUnits_adicCompletion_of_finrank_eq_one`: every element is a local norm
  if one completion above the place has degree one, and
  `TauCeti.mem_range_normUnits_completion_of_finrank_eq_one` is its infinite counterpart.
* `TauCeti.pow_mem_range_normUnits_completion`: for finite Galois `L/K`, every `n`-th power is
  a norm at every infinite place if `Monoid.exponent Gal(L/K) ∣ n`.
* `TauCeti.ClassFieldTheory.index_normGroup_completion_baseChange_dvd_two` bounds the norm index
  at infinity for every nonzero finite algebra.
* `TauCeti.mem_range_normUnits_completion_of_pos`: at an infinite place every unit that is positive
  when the place is real is a local norm, for every finite extension `L/K`.
* `TauCeti.mem_range_normUnits_completion_of_isComplex`: at a complex place every unit is a local
  norm, for every finite extension `L/K`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, (8.4), and Chapter VI, §2.

The local decompositions are `IsDedekindDomain.HeightOneSpectrum.adicCompletionSemilocalEquiv` and
`TauCeti.GlobalNumberFields.infiniteSemilocalEquiv`; unit-norm surjectivity is
`TauCeti.map_normUnits_unitFiltration`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  WithZeroMulInt
open scoped TensorProduct AdicCompletionExtension WithZero
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- A unit is a finite local norm exactly when it is a product of norms from the completions
above the place. This includes split local algebras. -/
theorem mem_range_normUnits_adicCompletion_iff (v : HeightOneSpectrum (𝓞 K))
    (a : (v.adicCompletion K)ˣ) :
    a ∈ (Algebra.normUnits (v.adicCompletion K) (S := v.adicCompletion K ⊗[K] L)).range ↔
      ∃ u : (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) →
          (w.val.adicCompletion L)ˣ,
        (∏ᶠ w, Algebra.normUnits (v.adicCompletion K) (u w)) = a :=
  Algebra.mem_range_normUnits_iff_of_algEquiv (v.adicCompletionSemilocalEquiv K (𝓞 L) L) a

/-- A unit is an infinite local norm exactly when it is a product of norms from the completions
above the place. Real and complex places are both retained. -/
theorem mem_range_normUnits_completion_iff (v : InfinitePlace K) (a : v.Completionˣ) :
    a ∈ (Algebra.normUnits v.Completion (S := v.Completion ⊗[K] L)).range ↔
      ∃ u : (w : {w : InfinitePlace L // w.LiesOver v}) → w.val.Completionˣ,
        (∏ᶠ w, Algebra.normUnits v.Completion (u w)) = a :=
  Algebra.mem_range_normUnits_iff_of_algEquiv (GlobalNumberFields.infiniteSemilocalEquiv L v) a

/-- A unit of the base completion is a product of norms of integral units of the completions
above it whenever at least one of those extensions is unramified. -/
theorem exists_unit_preimages_of_isUnramifiedAt (v : HeightOneSpectrum (𝓞 K))
    (a : (v.adicCompletion K)ˣ) (ha : Valued.v (a : v.adicCompletion K) = 1)
    (hU : ∃ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
      Algebra.IsUnramifiedAt (𝓞 K) w.val.asIdeal) :
    ∃ u : (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}) →
        (w.val.adicCompletion L)ˣ,
      (∏ᶠ w, Algebra.normUnits (v.adicCompletion K) (u w)) = a ∧
        ∀ w, Valued.v (u w : w.val.adicCompletion L) = 1 := by
  classical
  obtain ⟨w, hw⟩ := hU
  let : Algebra.IsUnramifiedAt (𝓞 K) w.val.asIdeal := hw
  have haU : a ∈ unitFiltration (v.adicCompletion K) 0 := by
    apply (mem_unitFiltration_adicCompletion_iff v).mpr
    refine ⟨ha, ?_⟩
    simpa [ha] using (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).map_sub
      (a : v.adicCompletion K) 1
  rw [← map_normUnits_unitFiltration (v.adicCompletion K) (w.val.adicCompletion L) 0] at haU
  obtain ⟨b, hb, hba⟩ := Subgroup.mem_map.mp haU
  refine ⟨Pi.mulSingle w b, ?_, ?_⟩
  · rw [finprod_eq_single _ w]
    · simpa using hba
    · intro w' hw'
      simp [Pi.mulSingle_eq_of_ne hw']
  · intro w'
    by_cases hw' : w' = w
    · subst w'
      simp only [Pi.mulSingle_eq_same]
      exact ((mem_unitFiltration_adicCompletion_iff w.val).mp hb).1
    · simp [Pi.mulSingle_eq_of_ne hw']

/-- **Local norms at a finite place of degree one.** If some completion `L_w` of `L` above the
finite place `v` has degree one over `K_v`, then every element of `K_vˣ` is a norm from the local
étale algebra `K_v ⊗[K] L`. -/
theorem mem_range_normUnits_adicCompletion_of_finrank_eq_one (v : HeightOneSpectrum (𝓞 K))
    (hv : ∃ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
      Module.finrank (v.adicCompletion K) (w.val.adicCompletion L) = 1)
    (a : (v.adicCompletion K)ˣ) :
    a ∈ (Algebra.normUnits (v.adicCompletion K) (S := v.adicCompletion K ⊗[K] L)).range := by
  obtain ⟨w, hw⟩ := hv
  rw [← normGroup_def]
  exact ((v.adicCompletionSemilocalEquiv K (𝓞 L) L).normGroup_eq_top_of_pi_of_finrank_eq_one
    w hw).ge (Subgroup.mem_top _)

/-- **Local norms at an infinite place of degree one.** If some completion `L_w` of `L` above the
infinite place `v` has degree one over `K_v`, then every element of `K_vˣ` is a norm from the local
étale algebra `K_v ⊗[K] L`. -/
theorem mem_range_normUnits_completion_of_finrank_eq_one (v : InfinitePlace K)
    (hv : ∃ w : {w : InfinitePlace L // w.LiesOver v},
      Module.finrank v.Completion w.val.Completion = 1)
    (a : v.Completionˣ) :
    a ∈ (Algebra.normUnits v.Completion (S := v.Completion ⊗[K] L)).range := by
  obtain ⟨w, hw⟩ := hv
  rw [← normGroup_def]
  exact ((GlobalNumberFields.infiniteSemilocalEquiv L v).normGroup_eq_top_of_pi_of_finrank_eq_one
    w hw).ge (Subgroup.mem_top _)

/-- For finite Galois `L/K`, if `Monoid.exponent Gal(L/K) ∣ n`, every `n`-th power is a norm
at every infinite place. -/
theorem pow_mem_range_normUnits_completion [IsGalois K L] {n : ℕ}
    (hn : Monoid.exponent Gal(L/K) ∣ n) (v : InfinitePlace K) (a : v.Completionˣ) :
    a ^ n ∈ (Algebra.normUnits v.Completion (S := v.Completion ⊗[K] L)).range := by
  classical
  obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (k := K) (K := L) v
  have : w.LiesOver v := hw ▸ inferInstance
  have hcyc : IsCyclic (MulAction.stabilizer Gal(L/K) w) :=
    isCyclic_of_card_dvd_prime (p := 2) ((Nat.dvd_prime Nat.prime_two).mpr
      (InfinitePlace.nat_card_stabilizer_eq_one_or_two K w))
  have hd : Module.finrank v.Completion w.Completion ∣ n := by
    rw [← card_stabilizer_eq_finrank_completion v w, ← IsCyclic.exponent_eq_card]
    exact (Monoid.exponent_dvd_of_monoidHom (Subgroup.subtype _) Subtype.val_injective).trans hn
  rw [← normGroup_def]
  apply (GlobalNumberFields.infiniteSemilocalEquiv L v).normGroup_le_normGroup_of_pi ⟨w, this⟩
  rw [normGroup_def]
  exact Algebra.range_powMonoidHom_le_range_normUnits v.Completion hd
    (MonoidHom.mem_range.mpr ⟨a, powMonoidHom_apply n a⟩)

/-- At infinity a nonzero finite algebra has norm index dividing two after base change.
At a real place one of a unit and its negative is positive. Every positive unit is an
`n`-th power, where `n` is the rank of the algebra. -/
theorem ClassFieldTheory.index_normGroup_completion_baseChange_dvd_two
    (K L : Type*) [Field K] [Ring L] [Algebra K L] [Module.Finite K L] [Nontrivial L]
    (v : InfinitePlace K) : (normGroup v.Completion (v.Completion ⊗[K] L)).index ∣ 2 := by
  rw [normGroup_def]
  refine (Subgroup.index_dvd_of_le
    (Algebra.range_powMonoidHom_le_range_normUnits_baseChange K L v.Completion)).trans ?_
  rw [Subgroup.index_dvd_two_iff]
  refine ⟨-1, fun a ↦ ?_⟩
  have hn : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
  by_cases h : ∀ hv : v.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hv a
  · exact .inr (Completion.mem_range_powMonoidHom hn a h)
  push Not at h
  obtain ⟨hv, ha⟩ := h
  refine .inl (Completion.mem_range_powMonoidHom hn _ fun _ ↦ ?_)
  simpa using lt_of_le_of_ne ha ((map_ne_zero _).mpr a.ne_zero)

end TauCeti

/-! ### Complex places -/

namespace TauCeti

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Positive units are local norms at an infinite place.** For a finite extension `L/K` and an
infinite place `w` of `K`, a unit `a` of `K_w` that is positive under `K_w ≅ ℝ` when `w` is real is
the norm of a unit of the local étale algebra `K_w ⊗[K] L`: it is an `[L : K]`-th power, and the
`[L : K]`-th power of `b ∈ K_wˣ` is the norm of `b ⊗ 1`. At a complex place the hypothesis is
empty. -/
theorem mem_range_normUnits_completion_of_pos {w : InfinitePlace K} (a : w.Completionˣ)
    (ha : ∀ hw : w.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hw a) :
    a ∈ (Algebra.normUnits w.Completion (S := w.Completion ⊗[K] L)).range :=
  Algebra.range_powMonoidHom_le_range_normUnits_baseChange K L w.Completion <|
    Completion.mem_range_powMonoidHom Module.finrank_pos.ne' a ha

/-- **Every unit is a local norm at a complex place.** At a complex place `w` of `K` every unit of
`K_w ≅ ℂ` is the norm of a unit of the local étale algebra `K_w ⊗[K] L`: it is an `[L : K]`-th
power, and the `[L : K]`-th power of `b ∈ K_wˣ` is the norm of `b ⊗ 1`. -/
theorem mem_range_normUnits_completion_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex)
    (a : w.Completionˣ) :
    a ∈ (Algebra.normUnits w.Completion (S := w.Completion ⊗[K] L)).range :=
  mem_range_normUnits_completion_of_pos L a fun hr ↦ (not_isReal_iff_isComplex.mpr hw hr).elim

end TauCeti
