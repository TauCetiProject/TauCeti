/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import TauCeti.MeasureTheory.Function.AEEqOfIntegral.ProductTestFunction

/-!
# Moment functionals and Schwinger functions

Let `T` be a family of real random variables `T_f` indexed by the compactly supported continuous
functions `f` on a space `X`, such as a random field on `ℝ^d`. Its moment functionals are
`M_n(f₁, …, f_n) = E[T_{f₁} ⋯ T_{f_n}]`. A locally integrable function `S_n` on `X^n` is an
*`n`-point Schwinger function* of `T` if `M_n(f₁, …, f_n) = ∫ S_n(x₁, …, x_n) ∏ f_i(x_i) dx` for all
test functions: it is the density of the moment functional.

## Main declarations

* `TauCeti.momentFunctional T P f`: the moment `E[∏_i T_{f_i}]`. It is symmetric
  (`momentFunctional_comp_perm`) and depends only on the law of `T`
  (`momentFunctional_eq_of_identDistrib`).
* `TauCeti.IsSchwingerFunction T P S`: `S` is an `n`-point Schwinger function of `T`.
  Schwinger functions are unique almost everywhere (`IsSchwingerFunction.ae_eq`), symmetric almost
  everywhere (`IsSchwingerFunction.ae_eq_comp_perm`), and a two-point function is a nonnegative
  quadratic form (`IsSchwingerFunction.integral_two_nonneg`).
* `TauCeti.HasOffDiagonalDecay S`: a function `S` of two points tends to zero, uniformly up to null
  sets, as the distance of the points tends to infinity. This is invariant under changing `S` on a
  null set, and equivalent to the existence of a representative that tends to zero uniformly
  (`hasOffDiagonalDecay_iff_exists_ae_eq`).

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (1.5), (1.6) and (1.10).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped CompactlySupported Topology

namespace TauCeti

/-! ### Moment functionals -/

section Moment

variable {F Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n : ℕ}

/-- The `n`-th moment functional `M_n(f₁, …, f_n) = E[T_{f₁} ⋯ T_{f_n}]` of a family `T` of real
random variables. It is meaningful when the product is integrable. -/
def momentFunctional (T : F → Ω → ℝ) (P : Measure Ω) (f : Fin n → F) : ℝ :=
  ∫ ω, ∏ i, T (f i) ω ∂P

variable (T : F → Ω → ℝ) (P : Measure Ω)

/-- The moment functional as an expectation. -/
theorem momentFunctional_def (f : Fin n → F) :
    momentFunctional T P f = ∫ ω, ∏ i, T (f i) ω ∂P := by
  rw [momentFunctional]

/-- The first moment functional is the mean. -/
theorem momentFunctional_one (f : Fin 1 → F) : momentFunctional T P f = ∫ ω, T (f 0) ω ∂P := by
  simp [momentFunctional]

/-- The second moment functional is the expectation of the product of two field values. -/
theorem momentFunctional_two (f : Fin 2 → F) :
    momentFunctional T P f = ∫ ω, T (f 0) ω * T (f 1) ω ∂P := by
  simp [momentFunctional, Fin.prod_univ_two]

/-- Moment functionals are symmetric. -/
@[simp]
theorem momentFunctional_comp_perm (σ : Equiv.Perm (Fin n)) (f : Fin n → F) :
    momentFunctional T P (f ∘ σ) = momentFunctional T P f := by
  simp only [momentFunctional, Function.comp_apply]
  congr with ω
  exact Equiv.prod_comp σ fun i ↦ T (f i) ω

variable {T P} in
/-- Moment functionals depend only on the law. -/
theorem momentFunctional_eq_of_identDistrib {T' : F → Ω' → ℝ} {P' : Measure Ω'}
    (h : IdentDistrib (fun ω f ↦ T f ω) (fun ω f ↦ T' f ω) P P') (f : Fin n → F) :
    momentFunctional T P f = momentFunctional T' P' f :=
  (h.comp (u := fun ω : F → ℝ ↦ ∏ i, ω (f i)) (by fun_prop)).integral_eq

end Moment

/-! ### Schwinger functions -/

section Schwinger

variable {X Ω Ω' : Type*} [TopologicalSpace X] [MeasureSpace X] [MeasurableSpace Ω]
  [MeasurableSpace Ω'] {n : ℕ}

/-- A locally integrable function `S` of `n` points is an *`n`-point Schwinger function* of the
family `T` if `E[∏ i, T (f i)] = ∫ x, S x * ∏ i, f i (x i)` for all compactly supported continuous
functions `f i`. -/
structure IsSchwingerFunction (T : C_c(X, ℝ) → Ω → ℝ) (P : Measure Ω) (S : (Fin n → X) → ℝ) :
    Prop where
  /-- A Schwinger function is locally integrable. -/
  locallyIntegrable : LocallyIntegrable S
  /-- A Schwinger function is the density of the moment functional. -/
  momentFunctional_eq (f : Fin n → C_c(X, ℝ)) :
    momentFunctional T P f = ∫ x, S x * ∏ i, f i (x i)

namespace IsSchwingerFunction

variable {T : C_c(X, ℝ) → Ω → ℝ} {P : Measure Ω} {S S' : (Fin n → X) → ℝ}

/-- Schwinger functions depend only on the law of the family. -/
theorem of_identDistrib {T' : C_c(X, ℝ) → Ω' → ℝ} {P' : Measure Ω'}
    (hS : IsSchwingerFunction T P S)
    (h : IdentDistrib (fun ω f ↦ T f ω) (fun ω f ↦ T' f ω) P P') : IsSchwingerFunction T' P' S where
  locallyIntegrable := hS.locallyIntegrable
  momentFunctional_eq f :=
    (momentFunctional_eq_of_identDistrib h f).symm.trans (hS.momentFunctional_eq f)

/-- Changing a Schwinger function on a null set gives a Schwinger function. -/
theorem congr_ae (hS : IsSchwingerFunction T P S) (h : S =ᵐ[volume] S') :
    IsSchwingerFunction T P S' where
  locallyIntegrable := hS.locallyIntegrable.congr h
  momentFunctional_eq f := (hS.momentFunctional_eq f).trans <| integral_congr_ae <| by
    filter_upwards [h] with x hx
    rw [hx]

/-- For the two-point function of a family, `∫ f (x₀) S(x₀, x₁) f (x₁) = E[T_f²]`. -/
theorem integral_two {S : (Fin 2 → X) → ℝ} (hS : IsSchwingerFunction T P S) (f : C_c(X, ℝ)) :
    ∫ x, f (x 0) * S x * f (x 1) = ∫ ω, T f ω ^ 2 ∂P := by
  have h := hS.momentFunctional_eq fun _ ↦ f
  rw [momentFunctional_two] at h
  simp_rw [sq, h, Fin.prod_univ_two]
  congr with x
  ring

/-- A two-point Schwinger function is a nonnegative quadratic form on test functions. -/
theorem integral_two_nonneg {S : (Fin 2 → X) → ℝ} (hS : IsSchwingerFunction T P S)
    (f : C_c(X, ℝ)) : 0 ≤ ∫ x, f (x 0) * S x * f (x 1) :=
  hS.integral_two f ▸ integral_nonneg fun _ ↦ sq_nonneg _

variable [SecondCountableTopology X] [BorelSpace X]

/-- **Uniqueness.** Two `n`-point Schwinger functions of the same family agree almost
everywhere. -/
theorem ae_eq [LocallyCompactSpace X] [T2Space X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)] (hS : IsSchwingerFunction T P S)
    (hS' : IsSchwingerFunction T P S') :
    S =ᵐ[volume] S' :=
  ae_eq_of_forall_integral_mul_prod_eq hS.locallyIntegrable hS'.locallyIntegrable fun f ↦
    (hS.momentFunctional_eq f).symm.trans (hS'.momentFunctional_eq f)

/-- Permuting the arguments of a Schwinger function gives a Schwinger function. -/
theorem comp_perm [SigmaFinite (volume : Measure X)]
    (hS : IsSchwingerFunction T P S) (σ : Equiv.Perm (Fin n)) :
    IsSchwingerFunction T P fun x ↦ S (x ∘ σ) := by
  let e : (Fin n → X) ≃ₜ (Fin n → X) := (Homeomorph.piCongrLeft (Y := fun _ ↦ X) σ).symm
  have he (x : Fin n → X) : e x = x ∘ σ := rfl
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ X) σ |>.symm
  refine ⟨?_, fun f ↦ ?_⟩
  · have h := hS.locallyIntegrable
    rw [← hmp.map_eq, locallyIntegrable_map_homeomorph] at h
    exact h
  · rw [← momentFunctional_comp_perm T P σ, hS.momentFunctional_eq,
      ← hmp.integral_comp e.measurableEmbedding]
    congr with x
    rw [he, ← Equiv.prod_comp σ fun i ↦ f i (x i)]
    rfl

/-- **Symmetry.** Schwinger functions are symmetric almost everywhere under permutations of their
arguments. -/
theorem ae_eq_comp_perm [LocallyCompactSpace X] [T2Space X]
    [IsFiniteMeasureOnCompacts (volume : Measure X)]
    (hS : IsSchwingerFunction T P S) (σ : Equiv.Perm (Fin n)) :
    (fun x ↦ S (x ∘ σ)) =ᵐ[volume] S :=
  (hS.comp_perm σ).ae_eq hS

end IsSchwingerFunction

end Schwinger

/-! ### Decay away from the diagonal -/

section Decay

variable {X : Type*} [PseudoMetricSpace X] [MeasureSpace X] {S S' : (Fin 2 → X) → ℝ}

/-- A function `S` of two points *decays away from the diagonal* if for every `ε > 0` there is `r`
with `|S(x₀, x₁)| ≤ ε` for almost every pair of points at distance at least `r`. -/
def HasOffDiagonalDecay (S : (Fin 2 → X) → ℝ) : Prop :=
  ∀ ε > 0, ∃ r : ℝ, ∀ᵐ x : Fin 2 → X, r ≤ dist (x 0) (x 1) → |S x| ≤ ε

/-- The definition of decay away from the diagonal. -/
theorem hasOffDiagonalDecay_iff :
    HasOffDiagonalDecay S ↔
      ∀ ε > 0, ∃ r : ℝ, ∀ᵐ x : Fin 2 → X, r ≤ dist (x 0) (x 1) → |S x| ≤ ε :=
  Iff.rfl

/-- Decay away from the diagonal is convergence to zero along pairs of points whose distance tends
to infinity, outside null sets. -/
theorem hasOffDiagonalDecay_iff_tendsto :
    HasOffDiagonalDecay S ↔
      Tendsto S (comap (fun x : Fin 2 → X ↦ dist (x 0) (x 1)) atTop ⊓ ae volume) (𝓝 0) := by
  rw [Metric.nhds_basis_closedBall.tendsto_right_iff, hasOffDiagonalDecay_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  constructor
  · rintro ⟨r, hr⟩
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop r)),
      mem_inf_of_right hr] with x h1 h2 using h2 h1
  · intro h
    obtain ⟨t, ht, u, hu, htu⟩ := mem_inf_iff_superset.mp h
    obtain ⟨s, hs, hst⟩ := mem_comap.mp ht
    obtain ⟨r, hr⟩ := mem_atTop_sets.mp hs
    exact ⟨r, by filter_upwards [hu] with x hx hrx using htu ⟨hst (hr _ hrx), hx⟩⟩

/-- Decay away from the diagonal is not affected by changing the function on a null set. -/
theorem hasOffDiagonalDecay_congr_ae (h : S =ᵐ[volume] S') :
    HasOffDiagonalDecay S ↔ HasOffDiagonalDecay S' := by
  refine forall₂_congr fun ε _ ↦ exists_congr fun r ↦ eventually_congr ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- A function decays away from the diagonal exactly when it has a representative `S'` that decays
uniformly: for every `ε > 0` there is `r` with `|S'(x₀, x₁)| ≤ ε` for *every* pair of points at
distance at least `r`. -/
theorem hasOffDiagonalDecay_iff_exists_ae_eq :
    HasOffDiagonalDecay S ↔ ∃ S' : (Fin 2 → X) → ℝ, S =ᵐ[volume] S' ∧
      ∀ ε > 0, ∃ r : ℝ, ∀ x, r ≤ dist (x 0) (x 1) → |S' x| ≤ ε := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨S', hS', h⟩ ↦ (hasOffDiagonalDecay_congr_ae hS').mpr fun ε hε ↦ ?_⟩
  · -- Set `S` to zero where one of the bounds for `ε = 1 / (k + 1)` fails.
    choose r hr using fun k : ℕ ↦ h (1 / (k + 1)) Nat.one_div_pos_of_nat
    let S' : (Fin 2 → X) → ℝ := fun x ↦
      if ∀ k, r k ≤ dist (x 0) (x 1) → |S x| ≤ 1 / (k + 1) then S x else 0
    refine ⟨S', ?_, fun ε hε ↦ ?_⟩
    · filter_upwards [ae_all_iff.mpr hr] with x hx
      exact (ite_eq_left hx).symm
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨r k, fun x hx ↦ ?_⟩
      by_cases hall : ∀ k, r k ≤ dist (x 0) (x 1) → |S x| ≤ 1 / (k + 1)
      · simpa only [S', ite_eq_left hall] using (hall k hx).trans hk.le
      · simpa only [S', ite_eq_right hall, abs_zero] using hε.le
  · obtain ⟨r, hr⟩ := h ε hε
    exact ⟨r, ae_of_all _ hr⟩

end Decay

end TauCeti
