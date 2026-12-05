/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Topology.Algebra.Group.Quotient.Density

/-!
# Bounds from the finite slice of an adelic quotient

The image of the finite adeles in the additive adele class group is dense: the diagonal
number field projects densely to the infinite adeles. Consequently one can control the
mean square of a continuous adelic function with diagonally invariant modulus by its values
on the finite slice alone. This applies to theta values, whose rational translation law
multiplies them by a phase of modulus one rather than fixing the values themselves.

The mean-square application follows `New.Parameters.norm_dataInner_self_le` in
[lsernau/grh-lean, IntegralVacuum.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean).
-/

public section

open IsDedekindDomain MeasureTheory NumberField Topology
open scoped NumberField.AdeleRing

variable {K : Type*} [Field K] [NumberField K]

local notation "A" => 𝔸[K]
local notation "Af" => FiniteAdeleRing (𝓞 K) K
local notation "Q" => A ⧸ AdeleRing.principalSubgroup (𝓞 K) K

namespace NumberField.AdeleRing

/-- The finite adeles have dense image in the additive adele class group. -/
theorem denseRange_quotient_mk_finite : DenseRange (fun z : Af ↦ (↑((0, z) : A) : Q)) := by
  refine ((principalSubgroup (𝓞 K) K).denseRange_quotient_mk_zero_prod_iff).2 ?_
  refine (InfiniteAdeleRing.denseRange_algebraMap K).mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨algebraMap K A x, ⟨x, rfl⟩⟩, algebraMap_fst_def (𝓞 K) K x⟩

end NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {ι V : Type*} [SeminormedAddGroup V]

local notation "q" => (ContinuousMap.piMap fun _ : ι ↦
  (ContinuousMap.mk (QuotientAddGroup.mk : A → Q) QuotientAddGroup.continuous_mk))

/-- The coordinatewise projection to the additive adele class group is a quotient map. -/
private theorem isQuotientMap_adeleClassPi : IsQuotientMap q :=
  (IsOpenQuotientMap.piMap fun _ : ι ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

/-- The squared norm is constant on the fibres of the coordinatewise quotient when the norm
is invariant under translation by every diagonal vector. -/
private theorem norm_sq_factorsThrough {f : (ι → A) → V}
    (hperiod : ∀ (γ : ι → K) x, ‖f ((fun i ↦ algebraMap K A (γ i)) + x)‖ = ‖f x‖) :
    Function.FactorsThrough (fun x ↦ ‖f x‖ ^ 2) q := by
  intro x y hxy
  have hmem (i : ι) : x i - y i ∈ AdeleRing.principalSubgroup (𝓞 K) K :=
    QuotientAddGroup.eq_iff_sub_mem.mp (congrFun hxy i)
  choose γ hγ using hmem
  have he : (fun i ↦ algebraMap K A (γ i)) + y = x :=
    funext fun i ↦ by simp only [Pi.add_apply, hγ, sub_add_cancel]
  exact congrArg (· ^ 2) (he ▸ hperiod γ y)

/-- The squared norm of an adelic function with continuous, diagonally invariant norm, as a
continuous function on the product of additive adele class groups. -/
noncomputable def normSqOnQuotient (f : (ι → A) → V) (hf : Continuous (fun x ↦ ‖f x‖))
    (hperiod : ∀ (γ : ι → K) x, ‖f ((fun i ↦ algebraMap K A (γ i)) + x)‖ = ‖f x‖) :
    C(ι → Q, ℝ) :=
  isQuotientMap_adeleClassPi.lift ⟨fun x ↦ ‖f x‖ ^ 2, hf.pow 2⟩ (norm_sq_factorsThrough hperiod)

/-- Evaluation on a representative recovers the squared norm. -/
@[simp] theorem normSqOnQuotient_mk (f : (ι → A) → V) (hf : Continuous (fun x ↦ ‖f x‖))
    (hperiod : ∀ (γ : ι → K) x, ‖f ((fun i ↦ algebraMap K A (γ i)) + x)‖ = ‖f x‖)
    (x : ι → A) : normSqOnQuotient f hf hperiod (fun i ↦ (x i : Q)) = ‖f x‖ ^ 2 := by
  calc
    normSqOnQuotient f hf hperiod (fun i ↦ (x i : Q)) =
        ((normSqOnQuotient f hf hperiod).comp q) x := rfl
    _ = ‖f x‖ ^ 2 := by
      rw [normSqOnQuotient, IsQuotientMap.lift_comp]
      rfl

/-- The descended squared norm is nonnegative. -/
@[simp] theorem normSqOnQuotient_nonneg {f : (ι → A) → V} (hf : Continuous (fun x ↦ ‖f x‖))
    (hperiod : ∀ (γ : ι → K) x, ‖f ((fun i ↦ algebraMap K A (γ i)) + x)‖ = ‖f x‖)
    (x : ι → Q) : 0 ≤ normSqOnQuotient f hf hperiod x := by
  have hq : Function.Surjective q := isQuotientMap_adeleClassPi.surjective
  obtain ⟨y, rfl⟩ := hq x
  exact (normSqOnQuotient_mk f hf hperiod y).symm ▸ sq_nonneg ‖f y‖

/-- The squared norm is bounded on the quotient if and only if it is bounded by the same
constant on the finite slice. -/
theorem forall_normSqOnQuotient_le_iff {f : (ι → A) → V} (hf : Continuous (fun x ↦ ‖f x‖))
    (hperiod : ∀ (γ : ι → K) x, ‖f ((fun i ↦ algebraMap K A (γ i)) + x)‖ = ‖f x‖) {M : ℝ} :
    (∀ x, normSqOnQuotient f hf hperiod x ≤ M) ↔ ∀ z : ι → Af, ‖f (fun i ↦ (0, z i))‖ ^ 2 ≤ M := by
  have hd : DenseRange (fun z : ι → Af ↦ q (fun i ↦ (0, z i))) :=
    DenseRange.piMap fun _ : ι ↦ AdeleRing.denseRange_quotient_mk_finite (K := K)
  exact ⟨fun h z ↦ by simpa only [normSqOnQuotient_mk] using h (fun i ↦ ((0, z i) : A)),
    fun h ↦ isClosed_property hd (isClosed_le (map_continuous _) continuous_const) fun z ↦
      (normSqOnQuotient_mk f hf hperiod (fun i ↦ (0, z i))).symm ▸ h z⟩

/-- A bound for the norm on vectors with zero archimedean part bounds the quotient mean square.
Any probability measure on the quotient works, in particular normalized Haar measure. -/
theorem integral_normSqOnQuotient_le_sq [MeasurableSpace (ι → Q)] {μ : Measure (ι → Q)}
    [IsProbabilityMeasure μ] {f : (ι → A) → V} (hf : Continuous (fun x ↦ ‖f x‖))
    (hperiod : ∀ (γ : ι → K) x, ‖f ((fun i ↦ algebraMap K A (γ i)) + x)‖ = ‖f x‖) {M : ℝ}
    (hM : ∀ z : ι → Af, ‖f (fun i ↦ (0, z i))‖ ≤ M) :
    (∫ x, normSqOnQuotient f hf hperiod x ∂μ) ≤ M ^ 2 := by
  have hle : ∀ x, ‖normSqOnQuotient f hf hperiod x‖ ≤ M ^ 2 := by
    intro x
    rw [Real.norm_of_nonneg (normSqOnQuotient_nonneg hf hperiod x)]
    exact (forall_normSqOnQuotient_le_iff hf hperiod).2
      (fun z ↦ pow_le_pow_left₀ (norm_nonneg _) (hM z) 2) x
  have h := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hle)
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h)

end TauCeti.GlobalNumberFields
