/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Dynamics.SymbolicDynamics.Shift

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
* `TauCeti.isKSigmaAlgebra_futureSigma`: for the two-sided Bernoulli shift
  `(T x) n = x (n + 1)` on `ℤ → A`, the future `σ(x n : n ≥ 0)` satisfies the three conditions,
  its tail being trivial by Kolmogorov's zero-one law. Hence two-sided Bernoulli shifts are
  K-systems (`TauCeti.isKSystem_shiftEquiv_infinitePi`).
* `TauCeti.not_comap_shiftEquiv_pastSigma_le`: on an alphabet with two distinct points, the past
  `σ(x n : n ≤ 0)` is not mapped into itself by the shift.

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

/-- **Check.** The identity is not a K-system when some measurable set and its complement both
have positive measure: a K σ-algebra for the identity is its own tail, so it is trivial, yet it
must generate every measurable set modulo null sets. -/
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

/-- The future σ-algebra `σ(x n : n ≥ 0)` on two-sided sequences. -/
@[instance_reducible]
def futureSigma (A : Type*) [MeasurableSpace A] : MeasurableSpace (ℤ → A) :=
  ⨆ i : ℕ, MeasurableSpace.comap (fun x : ℤ → A ↦ x i) inferInstance

/-- Unfolding `TauCeti.futureSigma`. -/
theorem futureSigma_def :
    futureSigma A = ⨆ i : ℕ, MeasurableSpace.comap (fun x : ℤ → A ↦ x i) mA :=
  (rfl)

/-- The past σ-algebra `σ(x n : n ≤ 0)` on two-sided sequences. -/
@[instance_reducible]
def pastSigma (A : Type*) [MeasurableSpace A] : MeasurableSpace (ℤ → A) :=
  ⨆ i : ℕ, MeasurableSpace.comap (fun x : ℤ → A ↦ x (-i)) inferInstance

/-- Unfolding `TauCeti.pastSigma`. -/
theorem pastSigma_def :
    pastSigma A = ⨆ i : ℕ, MeasurableSpace.comap (fun x : ℤ → A ↦ x (-i)) mA :=
  (rfl)

/-- Pulling the future σ-algebra back along the shift by `k` gives `σ(x (k + i) : i ≥ 0)`. -/
theorem comap_shift_futureSigma (k : ℤ) :
    MeasurableSpace.comap (shift k) (futureSigma A) =
      ⨆ i : ℕ, MeasurableSpace.comap (fun x : ℤ → A ↦ x (k + i)) mA := by
  simp only [futureSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

/-- The `n`th iterate of the two-sided shift is the shift by `n`. -/
theorem coe_shiftEquiv_one_iterate (n : ℕ) :
    (⇑(shiftEquiv (A := A) (1 : ℤ)).toEquiv)^[n] = shift (n : ℤ) := by
  rw [MeasurableEquiv.coe_toEquiv, coe_shiftEquiv, shift_iterate, nsmul_one]

/-- The `n`th iterate of the inverse two-sided shift is the shift by `-n`. -/
theorem coe_shiftEquiv_one_symm_iterate (n : ℕ) :
    (⇑(shiftEquiv (A := A) (1 : ℤ)).toEquiv.symm)^[n] = shift (-(n : ℤ)) := by
  rw [MeasurableEquiv.coe_toEquiv_symm, coe_shiftEquiv_symm, shift_iterate, smul_neg, nsmul_one]

/-- The tail of the future σ-algebra under the two-sided shift is the tail σ-algebra of the
coordinates at nonnegative times. -/
theorem iInf_comap_shiftEquiv_iterate_futureSigma :
    (⨅ n : ℕ, MeasurableSpace.comap ((⇑(shiftEquiv (A := A) (1 : ℤ)).toEquiv)^[n])
      (futureSigma A)) =
      limsup (fun i : ℕ ↦ MeasurableSpace.comap (fun x : ℤ → A ↦ x i) mA) atTop := by
  rw [limsup_eq_iInf_iSup_of_nat']
  refine iInf_congr fun n ↦ ?_
  rw [coe_shiftEquiv_one_iterate, comap_shift_futureSigma]
  refine iSup_congr fun i ↦ ?_
  congr 2
  funext x
  push_cast
  rw [add_comm]

/-- **Two-sided Bernoulli shifts.** For the shift `(T x) n = x (n + 1)` on `ℤ → A` with an
i.i.d. law, the future `σ(x n : n ≥ 0)` is a K σ-algebra: the shift maps it into itself, its
pullbacks along the backward shifts generate the product σ-algebra, and its tail is trivial by
Kolmogorov's zero-one law. -/
theorem isKSigmaAlgebra_futureSigma (p : Measure A) [IsProbabilityMeasure p] :
    IsKSigmaAlgebra (shiftEquiv (A := A) (1 : ℤ)).toEquiv (Measure.infinitePi fun _ : ℤ ↦ p)
      (futureSigma A) where
  le := iSup_le fun i ↦ (measurable_pi_apply (i : ℤ)).comap_le
  comap_le := by
    rw [MeasurableEquiv.coe_toEquiv, coe_shiftEquiv, comap_shift_futureSigma]
    refine iSup_le fun i ↦ le_iSup_of_le (i + 1) ?_
    simp only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)]
    exact le_rfl
  generates s hs := by
    refine ⟨s, ?_, Eventually.of_forall fun _ ↦ Iff.rfl⟩
    have hle : (MeasurableSpace.pi : MeasurableSpace (ℤ → A)) ≤
        ⨆ n : ℕ, MeasurableSpace.comap
          ((⇑(shiftEquiv (A := A) (1 : ℤ)).toEquiv.symm)^[n]) (futureSigma A) := by
      refine iSup_le fun k ↦ le_iSup_of_le k.natAbs ?_
      rw [coe_shiftEquiv_one_symm_iterate, comap_shift_futureSigma]
      refine le_iSup_of_le (k + k.natAbs).toNat ?_
      have hk : -(k.natAbs : ℤ) + ((k + k.natAbs).toNat : ℤ) = k := by omega
      simp only [hk]
      exact le_rfl
    exact hle s hs
  tail_trivial s hs := by
    let ρ := Measure.infinitePi fun _ : ℤ ↦ p
    have hle (i : ℕ) : MeasurableSpace.comap (fun x : ℤ → A ↦ x i) mA ≤ MeasurableSpace.pi :=
      (measurable_pi_apply (i : ℤ)).comap_le
    have hind : iIndep (fun i : ℕ ↦ MeasurableSpace.comap (fun x : ℤ → A ↦ x i) mA) ρ :=
      ((iIndepFun_infinitePi (P := fun _ : ℤ ↦ p) (X := fun _ ↦ id)
        fun _ ↦ measurable_id).precomp Nat.cast_injective).iIndep
    rw [iInf_comap_shiftEquiv_iterate_futureSigma] at hs
    have hsm : MeasurableSet s :=
      limsup_le_iSup.trans (iSup_le hle) s hs
    rcases measure_zero_or_one_of_measurableSet_limsup_atTop hle hind hs with h | h
    · exact Or.inl h
    · exact Or.inr ((prob_compl_eq_zero_iff hsm).2 h)

/-- **Two-sided Bernoulli shifts are K-systems** (Sarig2023, Proposition 3.5). -/
theorem isKSystem_shiftEquiv_infinitePi (p : Measure A) [IsProbabilityMeasure p] :
    IsKSystem (shiftEquiv (A := A) (1 : ℤ)).toEquiv (Measure.infinitePi fun _ : ℤ ↦ p) :=
  ⟨futureSigma A, isKSigmaAlgebra_futureSigma p⟩

/-- **Check.** On an alphabet with two distinct points, the past `σ(x n : n ≤ 0)` is not mapped
into itself by the two-sided shift `(T x) n = x (n + 1)`: the pullback contains the event
`x 1 = a`, which the past cannot see. -/
theorem not_comap_shiftEquiv_pastSigma_le [MeasurableSingletonClass A] {a b : A} (hab : a ≠ b) :
    ¬ MeasurableSpace.comap (shiftEquiv (A := A) (1 : ℤ)).toEquiv (pastSigma A) ≤
      pastSigma A := by
  intro h
  have hmem : MeasurableSet[MeasurableSpace.comap (shiftEquiv (A := A) (1 : ℤ)).toEquiv
      (pastSigma A)] {x : ℤ → A | x 1 = a} := by
    refine ⟨{y | y 0 = a}, ?_, ?_⟩
    · refine (le_iSup (fun i : ℕ ↦
        MeasurableSpace.comap (fun x : ℤ → A ↦ x (-i)) mA) 0) _ ?_
      exact ⟨{a}, measurableSet_singleton a, by ext; simp⟩
    · ext x
      simp [coe_shiftEquiv]
  have hpast : pastSigma A =
      MeasurableSpace.comap (fun (x : ℤ → A) (i : ℕ) ↦ x (-i)) MeasurableSpace.pi := by
    simp only [pastSigma, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp]
    rfl
  have hs := h _ hmem
  rw [hpast] at hs
  obtain ⟨t, -, ht⟩ := hs
  let x : ℤ → A := fun _ ↦ a
  let y : ℤ → A := Function.update x 1 b
  have hxy : (fun i : ℕ ↦ x (-i)) = fun i : ℕ ↦ y (-i) := by
    funext i
    simp only [y]
    rw [Function.update_of_ne (by omega)]
  have hx : x ∈ {x : ℤ → A | x 1 = a} := rfl
  have hy : y ∉ {x : ℤ → A | x 1 = a} := by
    simpa [y] using hab.symm
  rw [← ht] at hx hy
  exact hy (by simpa [Set.mem_preimage, ← hxy] using hx)

end TauCeti
