/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.MeasureTheory.Constructions.Cylinder.Events
import TauCeti.Probability.Independence.InfinitePi

/-!
# K-systems

An invertible map `e` is a K-system for a measure `μ` when some sub-σ-algebra `K` is
mapped into itself by pulling back along `e`, generates the whole σ-algebra modulo `μ`-null sets
after pulling back along the backward iterates of `e`, and has a tail
`⨅ n, K.comap (e^[n])` that is trivial modulo `μ`-null sets.

* `TauCeti.IsKSigmaAlgebra e μ K`: the three conditions on `K`.
* `TauCeti.IsKSystem e μ`: some sub-σ-algebra satisfies them.
* `TauCeti.not_isKSystem_refl`: the identity is not a K-system as soon as some measurable set
  and its complement both have positive measure.
* `TauCeti.isKSigmaAlgebra_cylinderEvents_Ici`: for the two-sided Bernoulli shift
  `(T x) n = x (n + 1)` on `ℤ → A`, the future `σ(x n : n ≥ 0)` (Mathlib's
  `cylinderEvents (Ici 0)`) satisfies the three conditions, its tail being trivial by
  Kolmogorov's zero-one law. Hence two-sided Bernoulli shifts are K-systems
  (`TauCeti.isKSystem_shiftEquiv_infinitePi`).
* `TauCeti.not_comap_shiftEquiv_cylinderEvents_Iic_le`: on an alphabet with measurable
  singletons and two distinct points, the past `σ(x n : n ≤ 0)` is not mapped into itself by
  the shift.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Definition 3.8 and Proposition 3.5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift

namespace TauCeti

variable {X : Type*} [mX : MeasurableSpace X]

/-- A sub-σ-algebra `K` witnesses that the invertible map `e` is a K-system for `μ`: pulling
back along `e` maps `K` into itself, the pullbacks of `K` along the backward iterates of `e`
generate every measurable set modulo `μ`-null sets, and every set of the tail
`⨅ n, K.comap (e^[n])` is null or conull. -/
structure IsKSigmaAlgebra (e : X ≃ X) (μ : Measure X) (K : MeasurableSpace X) : Prop where
  /-- `K` is a sub-σ-algebra. -/
  le : K ≤ mX
  /-- Pulling back along `e` maps `K` into itself. -/
  comap_le : MeasurableSpace.comap e K ≤ K
  /-- The pullbacks of `K` along the backward iterates generate modulo null sets. -/
  generates : ∀ s, MeasurableSet[mX] s →
    ∃ t, MeasurableSet[⨆ n : ℕ, MeasurableSpace.comap (e.symm^[n]) K] t ∧ s =ᵐ[μ] t
  /-- The tail of `K` is trivial modulo null sets. -/
  tail_trivial : ∀ s, MeasurableSet[⨅ n : ℕ, MeasurableSpace.comap (e^[n]) K] s →
    μ s = 0 ∨ μ sᶜ = 0

/-- An invertible map is a **K-system** for `μ` when some sub-σ-algebra is mapped
into itself by `e`, generates modulo null sets along the backward iterates, and has a trivial
tail. -/
def IsKSystem (e : X ≃ X) (μ : Measure X) : Prop :=
  ∃ K : MeasurableSpace X, IsKSigmaAlgebra (mX := mX) e μ K

/-- Unfolding `TauCeti.IsKSystem`. -/
theorem isKSystem_iff {e : X ≃ X} {μ : Measure X} :
    IsKSystem e μ ↔ ∃ K : MeasurableSpace X, IsKSigmaAlgebra (mX := mX) e μ K :=
  (Iff.rfl)

/-- The identity is not a K-system for `μ` when some measurable set and its complement both have
positive measure. -/
theorem not_isKSystem_refl {μ : Measure X} {s : Set X} (hs : MeasurableSet s) (h₀ : μ s ≠ 0)
    (h₁ : μ sᶜ ≠ 0) : ¬ IsKSystem (Equiv.refl X) μ := by
  rintro ⟨K, hK⟩
  obtain ⟨t, ht, hst⟩ := hK.generates (mX := mX) s hs
  have hgen : (⨆ n : ℕ, MeasurableSpace.comap ((Equiv.refl X).symm^[n]) K) = K := by
    simp [MeasurableSpace.comap_id]
  have htail : (⨅ n : ℕ, MeasurableSpace.comap ((Equiv.refl X)^[n]) K) = K := by
    simp [MeasurableSpace.comap_id]
  rw [hgen] at ht
  rcases hK.tail_trivial (mX := mX) t (by rw [htail]; exact ht) with h | h
  · exact h₀ (by rw [measure_congr hst, h])
  · exact h₁ (by rw [measure_congr hst.compl, h])

variable {A : Type*} [mA : MeasurableSpace A]

/-- **Two-sided Bernoulli shifts.** For every probability law `p` on `A`, the future
`σ(x n : n ≥ 0)` is a K σ-algebra for the two-sided shift `(T x) n = x (n + 1)` on
`infinitePi p`. (When `p` is not a probability measure, `infinitePi p` is `0` and the statement
holds trivially.) -/
theorem isKSigmaAlgebra_cylinderEvents_Ici (p : Measure A) :
    IsKSigmaAlgebra (shiftEquiv (A := A) (1 : ℤ)).toEquiv (Measure.infinitePi fun _ : ℤ ↦ p)
      (cylinderEvents (Ici 0)) where
  le := cylinderEvents_le_pi
  comap_le := by
    rw [MeasurableEquiv.coe_toEquiv, coe_shiftEquiv, comap_shift_cylinderEvents]
    refine cylinderEvents_mono ?_
    rintro _ ⟨i, hi, rfl⟩
    simp only [mem_Ici] at hi ⊢
    omega
  generates s hs := by
    refine ⟨s, ?_, Eventually.of_forall fun _ ↦ Iff.rfl⟩
    rw [← cylinderEvents_univ] at hs
    refine MeasureTheory.cylinderEvents_le_iff.2 (fun k _ ↦ ?_) s hs
    refine Measurable.mono ?_ (le_iSup _ k.natAbs) le_rfl
    rw [MeasurableEquiv.coe_toEquiv_symm, coe_shiftEquiv_symm, shift_iterate,
      comap_shift_cylinderEvents]
    refine measurable_cylinderEvent_apply ⟨k + k.natAbs, ?_, ?_⟩
    · rw [mem_Ici]
      omega
    · simp only [smul_neg, nsmul_one]
      omega
  tail_trivial s hs := by
    by_cases hp : IsProbabilityMeasure p
    swap
    · have hp' : ¬ ∀ _ : ℤ, IsProbabilityMeasure p := fun h ↦ hp (h 0)
      left
      rw [Measure.infinitePi, dite_eq_right hp', FunLike.coe_zero, Pi.zero_apply]
    have hle (i : ℕ) : MeasurableSpace.comap (fun x : ℤ → A ↦ x i) mA ≤ MeasurableSpace.pi :=
      (measurable_pi_apply (i : ℤ)).comap_le
    have hind : iIndep (fun i : ℕ ↦ MeasurableSpace.comap (fun x : ℤ → A ↦ x i) mA)
        (Measure.infinitePi fun _ : ℤ ↦ p) :=
      ((Probability.iIndepFun_eval_infinitePi fun _ : ℤ ↦ p).precomp Nat.cast_injective).iIndep
    -- The tail lies in the tail σ-algebra of the coordinates at nonnegative times.
    have htail : MeasurableSet[limsup (fun i : ℕ ↦
        MeasurableSpace.comap (fun x : ℤ → A ↦ x i) mA) atTop] s := by
      rw [limsup_eq_iInf_iSup_of_nat', MeasurableSpace.measurableSet_iInf]
      intro n
      have hn := MeasurableSpace.measurableSet_iInf.1 hs n
      rw [MeasurableEquiv.coe_toEquiv, coe_shiftEquiv, shift_iterate,
        comap_shift_cylinderEvents] at hn
      suffices h : cylinderEvents ((n • (1 : ℤ) + ·) '' Ici 0) ≤
          ⨆ i : ℕ, MeasurableSpace.comap (fun x : ℤ → A ↦ x ↑(i + n)) mA from h s hn
      refine MeasureTheory.cylinderEvents_le_iff.2 fun j hj ↦ ?_
      obtain ⟨i, hi, rfl⟩ := hj
      lift i to ℕ using hi
      refine Measurable.of_comap_le (le_iSup_of_le i (le_of_eq ?_))
      rw [nsmul_one, Nat.cast_add, add_comm]
    rcases measure_zero_or_one_of_measurableSet_limsup_atTop hle hind htail with h | h
    · exact Or.inl h
    · exact Or.inr ((prob_compl_eq_zero_iff (limsup_le_iSup.trans (iSup_le hle) s htail)).2 h)

/-- **Two-sided Bernoulli shifts are K-systems** (Sarig2023, Proposition 3.5). -/
theorem isKSystem_shiftEquiv_infinitePi (p : Measure A) :
    IsKSystem (shiftEquiv (A := A) (1 : ℤ)).toEquiv (Measure.infinitePi fun _ : ℤ ↦ p) :=
  ⟨cylinderEvents (Ici 0), isKSigmaAlgebra_cylinderEvents_Ici p⟩

/-- On an alphabet with measurable singletons and two distinct points, the past
`σ(x n : n ≤ 0)` is not mapped into itself by pulling back along the two-sided shift
`(T x) n = x (n + 1)`. -/
theorem not_comap_shiftEquiv_cylinderEvents_Iic_le [MeasurableSingletonClass A] {a b : A}
    (hab : a ≠ b) :
    ¬ MeasurableSpace.comap (shiftEquiv (A := A) (1 : ℤ)).toEquiv (cylinderEvents (Iic 0)) ≤
      cylinderEvents (Iic 0) := by
  intro h
  rw [MeasurableEquiv.coe_toEquiv, coe_shiftEquiv, comap_shift_cylinderEvents] at h
  have h1 : (1 : ℤ) ∈ (1 + ·) '' Iic (0 : ℤ) := ⟨0, mem_Iic.2 le_rfl, add_zero 1⟩
  have hmem : MeasurableSet[cylinderEvents (Iic 0)] {x : ℤ → A | x 1 = a} :=
    h _ (measurable_cylinderEvent_apply (X := fun _ : ℤ ↦ A) h1 (measurableSet_singleton a))
  have hdep := hmem.dependsOn_of_cylinderEvents (x := fun _ ↦ a)
    (y := Function.update (fun _ ↦ a) 1 b) fun i hi ↦ ?_
  · simp only [mem_ofPred_eq, Function.update_self, eq_iff_iff] at hdep
    exact hab (hdep.1 trivial).symm
  · rw [mem_Iic] at hi
    rw [Function.update_of_ne (by omega)]

end TauCeti
