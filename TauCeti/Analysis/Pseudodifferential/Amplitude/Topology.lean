/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Analysis.Normed.Module.Seminorm.WeightedSup
public import TauCeti.Analysis.Pseudodifferential.Amplitude.Basic
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# The topological vector space of amplitudes

Amplitudes `a(x, y, ξ)` of order `m` form a complex vector space. For a compact set `K` of pairs
of positions and words `α`, `γ`, `β` of coordinate indices, the seminorm
`TauCeti.Amplitude.seminorm K α γ β a` is the best constant `C` in the estimate

`‖∂_x^α ∂_y^γ ∂_ξ^β a(x, y, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)` for `(x, y) ∈ K` and all `ξ`,

which the definition of `TauCeti.Amplitude` asserts to be finite. These seminorms make
`TauCeti.Amplitude n V W m` a Hausdorff, first countable, locally convex space over `ℂ`, just as
the seminorms `TauCeti.Symbol.seminorm` do for the symbols of order `m`.

## Main declarations

* `TauCeti.Amplitude.seminorm`, with `TauCeti.Amplitude.le_seminorm` and
  `TauCeti.Amplitude.seminorm_le_iff`: the seminorm is the best constant of the estimate.
* `TauCeti.Amplitude.withSeminorms`: the topology of `TauCeti.Amplitude n V W m` is the one induced
  by the family `TauCeti.Amplitude.seminormFamily` of all these seminorms.
* `TauCeti.Amplitude.spatialDerivFstCLM`, `TauCeti.Amplitude.spatialDerivSndCLM`,
  `TauCeti.Amplitude.frequencyDerivCLM`: the derivatives `∂_{x_j}`, `∂_{y_j}` and `∂_{ξ_j}` as
  continuous linear maps. The seminorms of a derivative are seminorms of the amplitude
  (`TauCeti.Amplitude.seminorm_spatialDerivFst` and its companions).
* `TauCeti.Amplitude.HasProperInputSupport.add` and its companions: the amplitudes with proper
  input support form a subspace.
* `TauCeti.Amplitude.exists_continuous_seminorm_mixedDeriv_le_of_leibniz`: estimates of a family of
  functions of `(x, ξ)` built from amplitudes by continuous seminorms of the amplitude, from its
  Leibniz rules and one such bound without derivatives.
* `TauCeti.Amplitude.exists_norm_fourier_slice_le_seminorm`: the rapid decay
  `‖â(x, θ, ξ)‖ ≤ q(a) ⟨ξ⟩^m ⟨θ⟩^(-r)` of the Fourier transform `â(x, θ, ξ)` of the input slice
  `y ↦ a(x, y, ξ)`, for a continuous seminorm `q` and all amplitudes `a` vanishing for `x ∈ K` and
  `y ∉ L`, with `K` and `L` compact; for a single amplitude with proper input support this is
  `TauCeti.Amplitude.HasProperInputSupport.exists_norm_fourier_slice_le`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Definition 7.8.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (1.21)–(1.28).
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open TopologicalSpace (Compacts)
open scoped ContDiff Topology

namespace TauCeti

namespace Amplitude

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-! ### The vector space of amplitudes -/

section Module

theorem coefficient_injective :
    Function.Injective (coefficient : Amplitude n V W m → _) := fun _ _ ↦ Amplitude.ext

instance : Zero (Amplitude n V W m) where
  zero :=
    { coefficient := 0
      contDiff_coefficient := contDiff_const
      exists_bound := fun _ _ α γ β ↦ ⟨0, le_rfl, fun x y _ ↦ by simp⟩ }

instance : Add (Amplitude n V W m) where
  add a b :=
    { coefficient := a.coefficient + b.coefficient
      contDiff_coefficient := a.contDiff_coefficient.add b.contDiff_coefficient
      exists_bound := fun K hK α γ β ↦ by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hK α γ β
        obtain ⟨D, hD, hb⟩ := b.exists_bound K hK α γ β
        refine ⟨C + D, add_nonneg hC hD, fun x y hxy ξ ↦ ?_⟩
        rw [iteratedFDerivAlong_add a.contDiff_coefficient b.contDiff_coefficient _ (by simp),
          Pi.add_apply, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (ha x y hxy ξ) (hb x y hxy ξ)) }

instance : SMul ℂ (Amplitude n V W m) where
  smul c a :=
    { coefficient := c • a.coefficient
      contDiff_coefficient := a.contDiff_coefficient.const_smul c
      exists_bound := fun K hK α γ β ↦ by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hK α γ β
        refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun x y hxy ξ ↦ ?_⟩
        rw [iteratedFDerivAlong_const_smul a.contDiff_coefficient c _ (by simp), Pi.smul_apply,
          norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ha x y hxy ξ) (norm_nonneg c) }

instance : Neg (Amplitude n V W m) where
  neg a :=
    { coefficient := -a.coefficient
      contDiff_coefficient := a.contDiff_coefficient.neg
      exists_bound := fun K hK α γ β ↦ by
        simpa only [iteratedFDerivAlong_neg, Pi.neg_apply, norm_neg] using
          a.exists_bound K hK α γ β }

instance : Sub (Amplitude n V W m) where
  sub a b := a + -b

instance : SMul ℕ (Amplitude n V W m) where
  smul k a := (k : ℂ) • a

instance : SMul ℤ (Amplitude n V W m) where
  smul k a := (k : ℂ) • a

@[simp]
theorem coefficient_zero : (0 : Amplitude n V W m).coefficient = 0 := (rfl)

@[simp]
theorem coefficient_add (a b : Amplitude n V W m) :
    (a + b).coefficient = a.coefficient + b.coefficient := (rfl)

@[simp]
theorem coefficient_smul (c : ℂ) (a : Amplitude n V W m) :
    (c • a).coefficient = c • a.coefficient := (rfl)

@[simp]
theorem coefficient_neg (a : Amplitude n V W m) : (-a).coefficient = -a.coefficient := (rfl)

@[simp]
theorem coefficient_sub (a b : Amplitude n V W m) :
    (a - b).coefficient = a.coefficient - b.coefficient := (sub_eq_add_neg _ _).symm

@[simp]
theorem coefficient_nsmul (k : ℕ) (a : Amplitude n V W m) :
    (k • a).coefficient = k • a.coefficient := Nat.cast_smul_eq_nsmul ℂ k a.coefficient

@[simp]
theorem coefficient_zsmul (k : ℤ) (a : Amplitude n V W m) :
    (k • a).coefficient = k • a.coefficient := Int.cast_smul_eq_zsmul ℂ k a.coefficient

instance : AddCommGroup (Amplitude n V W m) :=
  coefficient_injective.addCommGroup _ coefficient_zero coefficient_add coefficient_neg
    coefficient_sub (fun a k ↦ coefficient_nsmul k a) (fun a k ↦ coefficient_zsmul k a)

instance : Module ℂ (Amplitude n V W m) :=
  coefficient_injective.module ℂ ⟨⟨coefficient, coefficient_zero⟩, coefficient_add⟩
    coefficient_smul

@[simp]
theorem coefficient_sum {ι : Type*} (s : Finset ι) (a : ι → Amplitude n V W m) :
    (∑ i ∈ s, a i).coefficient = ∑ i ∈ s, (a i).coefficient :=
  map_sum (⟨⟨coefficient, coefficient_zero⟩, coefficient_add⟩ : Amplitude n V W m →+ _) a s

@[simp]
theorem spatialDerivFst_add (j : Fin n) (a b : Amplitude n V W m) :
    spatialDerivFst j (a + b) = spatialDerivFst j a + spatialDerivFst j b := by
  ext1
  simp only [coefficient_add, coefficient_spatialDerivFst_eq_iteratedFDerivAlong]
  exact iteratedFDerivAlong_add a.contDiff_coefficient b.contDiff_coefficient _ (by simp)

@[simp]
theorem spatialDerivFst_smul (j : Fin n) (c : ℂ) (a : Amplitude n V W m) :
    spatialDerivFst j (c • a) = c • spatialDerivFst j a := by
  ext1
  simp only [coefficient_smul, coefficient_spatialDerivFst_eq_iteratedFDerivAlong]
  exact iteratedFDerivAlong_const_smul a.contDiff_coefficient c _ (by simp)

@[simp]
theorem spatialDerivSnd_add (j : Fin n) (a b : Amplitude n V W m) :
    spatialDerivSnd j (a + b) = spatialDerivSnd j a + spatialDerivSnd j b := by
  ext1
  simp only [coefficient_add, coefficient_spatialDerivSnd_eq_iteratedFDerivAlong]
  exact iteratedFDerivAlong_add a.contDiff_coefficient b.contDiff_coefficient _ (by simp)

@[simp]
theorem spatialDerivSnd_smul (j : Fin n) (c : ℂ) (a : Amplitude n V W m) :
    spatialDerivSnd j (c • a) = c • spatialDerivSnd j a := by
  ext1
  simp only [coefficient_smul, coefficient_spatialDerivSnd_eq_iteratedFDerivAlong]
  exact iteratedFDerivAlong_const_smul a.contDiff_coefficient c _ (by simp)

@[simp]
theorem frequencyDeriv_add (j : Fin n) (a b : Amplitude n V W m) :
    frequencyDeriv j (a + b) = frequencyDeriv j a + frequencyDeriv j b := by
  ext1
  simp only [coefficient_add, coefficient_frequencyDeriv_eq_iteratedFDerivAlong]
  exact iteratedFDerivAlong_add a.contDiff_coefficient b.contDiff_coefficient _ (by simp)

@[simp]
theorem frequencyDeriv_smul (j : Fin n) (c : ℂ) (a : Amplitude n V W m) :
    frequencyDeriv j (c • a) = c • frequencyDeriv j a := by
  ext1
  simp only [coefficient_smul, coefficient_frequencyDeriv_eq_iteratedFDerivAlong]
  exact iteratedFDerivAlong_const_smul a.contDiff_coefficient c _ (by simp)

/-- The restriction to the diagonal is additive. -/
@[simp]
theorem diagonal_add (a b : Amplitude n V W m) :
    (a + b).diagonal = a.diagonal + b.diagonal := by
  ext1
  funext ⟨x, ξ⟩
  simp

/-- The restriction to the diagonal is homogeneous. -/
@[simp]
theorem diagonal_smul (c : ℂ) (a : Amplitude n V W m) : (c • a).diagonal = c • a.diagonal := by
  ext1
  funext ⟨x, ξ⟩
  simp

theorem hasProperInputSupport_zero : (0 : Amplitude n V W m).HasProperInputSupport :=
  hasProperInputSupport_iff.2 fun _ _ ↦ ⟨∅, isCompact_empty, fun _ _ _ _ _ ↦ by simp⟩

theorem HasProperInputSupport.add {a b : Amplitude n V W m} (ha : a.HasProperInputSupport)
    (hb : b.HasProperInputSupport) : (a + b).HasProperInputSupport := by
  refine hasProperInputSupport_iff.2 fun K hK ↦ ?_
  obtain ⟨L, hL, hLa⟩ := hasProperInputSupport_iff.1 ha K hK
  obtain ⟨M, hM, hMb⟩ := hasProperInputSupport_iff.1 hb K hK
  refine ⟨L ∪ M, hL.union hM, fun x hx y hy ξ ↦ ?_⟩
  rw [Set.mem_union, not_or] at hy
  simp [hLa x hx y hy.1 ξ, hMb x hx y hy.2 ξ]

theorem HasProperInputSupport.smul {a : Amplitude n V W m} (ha : a.HasProperInputSupport)
    (c : ℂ) : (c • a).HasProperInputSupport :=
  hasProperInputSupport_iff.2 fun K hK ↦ (hasProperInputSupport_iff.1 ha K hK).imp
    fun _ hL ↦ ⟨hL.1, fun x hx y hy ξ ↦ by simp [hL.2 x hx y hy ξ]⟩

theorem HasProperInputSupport.neg {a : Amplitude n V W m} (ha : a.HasProperInputSupport) :
    (-a).HasProperInputSupport :=
  hasProperInputSupport_iff.2 fun K hK ↦ (hasProperInputSupport_iff.1 ha K hK).imp
    fun _ hL ↦ ⟨hL.1, fun x hx y hy ξ ↦ by simp [hL.2 x hx y hy ξ]⟩

theorem HasProperInputSupport.sub {a b : Amplitude n V W m} (ha : a.HasProperInputSupport)
    (hb : b.HasProperInputSupport) : (a - b).HasProperInputSupport :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

end Module

/-! ### The seminorms -/

section Seminorm

/-- The mixed derivative `a ↦ ∂_x^α ∂_y^γ ∂_ξ^β a(x, y, ξ)` at a fixed point, as a linear map. -/
private def mixedDerivLinearMap (α γ β : List (Fin n))
    (p : CoordinateSpace n × CoordinateSpace n × CoordinateSpace n) :
    Amplitude n V W m →ₗ[ℂ] V →L[ℂ] W where
  toFun a := iteratedFDerivAlong ℝ (amplitudeDirections α γ β) a.coefficient p
  map_add' a b := congrFun
    (iteratedFDerivAlong_add a.contDiff_coefficient b.contDiff_coefficient _ (by simp)) p
  map_smul' c a := congrFun
    (iteratedFDerivAlong_const_smul a.contDiff_coefficient c _ (by simp)) p

/-- The seminorm `p_{K,α,γ,β}` on the amplitudes of order `m`: the best constant `C` in the
estimate `‖∂_x^α ∂_y^γ ∂_ξ^β a(x, y, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)` for all pairs of positions
`(x, y) ∈ K` and all frequencies `ξ`, where `⟨ξ⟩^t = (1 + ‖ξ‖²)^(t/2)`. -/
protected def seminorm (K : Compacts (CoordinateSpace n × CoordinateSpace n))
    (α γ β : List (Fin n)) : Seminorm ℂ (Amplitude n V W m) :=
  Seminorm.weightedSup
    (fun i : K × CoordinateSpace n ↦ mixedDerivLinearMap α γ β (i.1.val.1, i.1.val.2, i.2))
    (fun i ↦ (1 + ‖i.2‖ ^ 2) ^ ((m - β.length) / 2)) (fun i ↦ rpow_weight_pos i.2 _)

/-- The seminorm `p_{K,α,γ,β}(a)` is a constant in the estimate of `∂_x^α ∂_y^γ ∂_ξ^β a` on
`K`. -/
theorem le_seminorm (K : Compacts (CoordinateSpace n × CoordinateSpace n)) (α γ β : List (Fin n))
    (a : Amplitude n V W m) {x y : CoordinateSpace n} (hxy : (x, y) ∈ K)
    (ξ : CoordinateSpace n) :
    ‖iteratedFDerivAlong ℝ (amplitudeDirections α γ β) a.coefficient (x, y, ξ)‖ ≤
      Amplitude.seminorm K α γ β a * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
  Seminorm.norm_le_weightedSup
    (fun i : K × CoordinateSpace n ↦ mixedDerivLinearMap α γ β (i.1.val.1, i.1.val.2, i.2)) _ _
    (fun a ↦ let ⟨C, _, h⟩ := a.exists_bound K K.isCompact α γ β
      ⟨C, fun i ↦ h _ _ i.1.property i.2⟩) a (⟨(x, y), hxy⟩, ξ)

/-- A constant in the estimate of `∂_x^α ∂_y^γ ∂_ξ^β a` on `K` bounds the seminorm
`p_{K,α,γ,β}(a)`. -/
theorem seminorm_le_bound (K : Compacts (CoordinateSpace n × CoordinateSpace n))
    (α γ β : List (Fin n)) (a : Amplitude n V W m) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, (x, y) ∈ K → ∀ ξ,
      ‖iteratedFDerivAlong ℝ (amplitudeDirections α γ β) a.coefficient (x, y, ξ)‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) :
    Amplitude.seminorm K α γ β a ≤ C :=
  Seminorm.weightedSup_le _ _ _ hC fun i ↦ h _ _ i.1.property i.2

/-- The seminorm `p_{K,α,γ,β}(a)` is at most `C ≥ 0` exactly when `C` is a constant in the
estimate of `∂_x^α ∂_y^γ ∂_ξ^β a` on `K`. -/
theorem seminorm_le_iff {K : Compacts (CoordinateSpace n × CoordinateSpace n)}
    {α γ β : List (Fin n)} {a : Amplitude n V W m} {C : ℝ} (hC : 0 ≤ C) :
    Amplitude.seminorm K α γ β a ≤ C ↔ ∀ x y, (x, y) ∈ K → ∀ ξ,
      ‖iteratedFDerivAlong ℝ (amplitudeDirections α γ β) a.coefficient (x, y, ξ)‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  refine ⟨fun h x y hxy ξ ↦ (le_seminorm K α γ β a hxy ξ).trans ?_, seminorm_le_bound K α γ β a hC⟩
  gcongr

/-- The seminorm `p_{K,[],[],[]}(a)` bounds `‖a(x, y, ξ)‖ / ⟨ξ⟩^m` for `(x, y) ∈ K`. -/
theorem norm_coefficient_le_seminorm (K : Compacts (CoordinateSpace n × CoordinateSpace n))
    (a : Amplitude n V W m) {x y : CoordinateSpace n} (hxy : (x, y) ∈ K)
    (ξ : CoordinateSpace n) :
    ‖a.coefficient (x, y, ξ)‖ ≤
      Amplitude.seminorm K [] [] [] a * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  simpa [amplitudeDirections_def] using le_seminorm K [] [] [] a hxy ξ

/-- The seminorms are monotone in the compact set. -/
theorem seminorm_mono {K L : Compacts (CoordinateSpace n × CoordinateSpace n)} (hKL : K ≤ L)
    (α γ β : List (Fin n)) (a : Amplitude n V W m) :
    Amplitude.seminorm K α γ β a ≤ Amplitude.seminorm L α γ β a :=
  seminorm_le_bound K α γ β a (apply_nonneg _ _) fun _ _ hxy ξ ↦
    le_seminorm L α γ β a (hKL hxy) ξ

/-- Two amplitudes whose mixed derivatives `∂_x^α ∂_y^γ ∂_ξ^β a` and `∂_x^α' ∂_y^γ' ∂_ξ^β' b`
agree and have the same weight have the same corresponding seminorms. -/
private theorem seminorm_congr {m' : ℝ} (K : Compacts (CoordinateSpace n × CoordinateSpace n))
    {α γ β α' γ' β' : List (Fin n)} {a : Amplitude n V W m} {b : Amplitude n V W m'}
    (h : iteratedFDerivAlong ℝ (amplitudeDirections α γ β) a.coefficient =
      iteratedFDerivAlong ℝ (amplitudeDirections α' γ' β') b.coefficient)
    (hm : m - β.length = m' - β'.length) :
    Amplitude.seminorm K α γ β a = Amplitude.seminorm K α' γ' β' b := by
  refine le_antisymm (seminorm_le_bound K α γ β a (apply_nonneg _ _) fun x y hxy ξ ↦ ?_)
    (seminorm_le_bound K α' γ' β' b (apply_nonneg _ _) fun x y hxy ξ ↦ ?_)
  · rw [h, hm]
    exact le_seminorm K α' γ' β' b hxy ξ
  · rw [← h, ← hm]
    exact le_seminorm K α γ β a hxy ξ

/-- The seminorms of `∂_{x_j} a` are seminorms of `a` with one more derivative in the output
position. -/
@[simp]
theorem seminorm_spatialDerivFst (j : Fin n)
    (K : Compacts (CoordinateSpace n × CoordinateSpace n)) (α γ β : List (Fin n))
    (a : Amplitude n V W m) :
    Amplitude.seminorm K α γ β (spatialDerivFst j a) =
      Amplitude.seminorm K (α ++ [j]) γ β a := by
  refine seminorm_congr K ?_ rfl
  rw [coefficient_spatialDerivFst_eq_iteratedFDerivAlong, ← iteratedFDerivAlong_append]
  refine List.Perm.iteratedFDerivAlong_eq ?_ a.contDiff_coefficient (by simp)
  simp only [amplitudeDirections_def, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc]
  exact List.Perm.append_left _ (by rw [← List.append_assoc]; exact List.perm_append_comm)

/-- The seminorms of `∂_{y_j} a` are seminorms of `a` with one more derivative in the input
position. -/
@[simp]
theorem seminorm_spatialDerivSnd (j : Fin n)
    (K : Compacts (CoordinateSpace n × CoordinateSpace n)) (α γ β : List (Fin n))
    (a : Amplitude n V W m) :
    Amplitude.seminorm K α γ β (spatialDerivSnd j a) =
      Amplitude.seminorm K α (γ ++ [j]) β a := by
  refine seminorm_congr K ?_ rfl
  rw [coefficient_spatialDerivSnd_eq_iteratedFDerivAlong, ← iteratedFDerivAlong_append]
  refine List.Perm.iteratedFDerivAlong_eq ?_ a.contDiff_coefficient (by simp)
  simp only [amplitudeDirections_def, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

/-- The seminorms of `∂_{ξ_j} a` are seminorms of `a` with one more frequency derivative. -/
@[simp]
theorem seminorm_frequencyDeriv (j : Fin n)
    (K : Compacts (CoordinateSpace n × CoordinateSpace n)) (α γ β : List (Fin n))
    (a : Amplitude n V W m) :
    Amplitude.seminorm K α γ β (frequencyDeriv j a) =
      Amplitude.seminorm K α γ (β ++ [j]) a := by
  refine seminorm_congr K ?_ ?_
  · rw [coefficient_frequencyDeriv_eq_iteratedFDerivAlong, ← iteratedFDerivAlong_append,
      amplitudeDirections_append_singleton_right]
  · simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    ring

end Seminorm

/-! ### The topology -/

section Topology

variable (n V W m) in
/-- The family of all seminorms `p_{K,α,γ,β}` on the amplitudes of order `m`, indexed by the
compact sets `K` of pairs of positions and the words `α`, `γ`, `β` of coordinate indices. -/
def seminormFamily : SeminormFamily ℂ (Amplitude n V W m)
    (Compacts (CoordinateSpace n × CoordinateSpace n) ×
      List (Fin n) × List (Fin n) × List (Fin n)) :=
  fun i ↦ Amplitude.seminorm i.1 i.2.1 i.2.2.1 i.2.2.2

@[simp]
theorem seminormFamily_apply (K : Compacts (CoordinateSpace n × CoordinateSpace n))
    (α γ β : List (Fin n)) :
    seminormFamily n V W m (K, α, γ, β) = Amplitude.seminorm K α γ β := (rfl)

/-- The topology of the space of amplitudes: the locally convex topology of the seminorms
`p_{K,α,γ,β}`. -/
instance instTopologicalSpace : TopologicalSpace (Amplitude n V W m) :=
  (seminormFamily n V W m).moduleFilterBasis.topology'

/-- The topology of the space of amplitudes is induced by the seminorms `p_{K,α,γ,β}`. -/
theorem withSeminorms : WithSeminorms (seminormFamily n V W m) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (Amplitude n V W m) :=
  (seminormFamily n V W m).addGroupFilterBasis.isTopologicalAddGroup

instance instContinuousSMul : ContinuousSMul ℂ (Amplitude n V W m) :=
  withSeminorms.continuousSMul

instance instUniformSpace : UniformSpace (Amplitude n V W m) :=
  fast_instance% (seminormFamily n V W m).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (Amplitude n V W m) :=
  (seminormFamily n V W m).addGroupFilterBasis.isUniformAddGroup

instance instPolynormableSpace : PolynormableSpace ℂ (Amplitude n V W m) :=
  withSeminorms.toPolynormableSpace

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (Amplitude n V W m) :=
  withSeminorms.toLocallyConvexSpace

/-- The seminorms `p_{K,α,γ,β}` are continuous. -/
theorem continuous_seminorm (K : Compacts (CoordinateSpace n × CoordinateSpace n))
    (α γ β : List (Fin n)) :
    Continuous (Amplitude.seminorm K α γ β : Seminorm ℂ (Amplitude n V W m)) :=
  withSeminorms.continuous_seminorm (K, α, γ, β)

/-- The space of amplitudes is T1, hence Hausdorff: the seminorms `p_{K,α,γ,β}` separate
amplitudes. -/
instance instT1Space : T1Space (Amplitude n V W m) := by
  refine withSeminorms.T1_of_separating fun a ha ↦ ?_
  obtain ⟨⟨x, y, ξ⟩, hp⟩ : ∃ p, a.coefficient p ≠ 0 := by
    by_contra! h
    exact ha (Amplitude.ext (funext h))
  refine ⟨({(x, y)}, [], [], []), fun h0 ↦ hp (norm_le_zero_iff.1 ?_)⟩
  have h := norm_coefficient_le_seminorm {(x, y)} a rfl ξ
  rwa [← seminormFamily_apply, h0, zero_mul] at h

/-- The seminorms over the closed balls `closedBall 0 k` of natural radius `k` already induce the
topology of the space of amplitudes. -/
theorem withSeminorms_closedBall :
    WithSeminorms fun i : ℕ × List (Fin n) × List (Fin n) × List (Fin n) ↦
      (Amplitude.seminorm ⟨Metric.closedBall 0 i.1, isCompact_closedBall 0 i.1⟩
        i.2.1 i.2.2.1 i.2.2.2 : Seminorm ℂ (Amplitude n V W m)) := by
  refine withSeminorms.congr (fun ⟨k, α, γ, β⟩ ↦
    ⟨{(⟨_, isCompact_closedBall 0 k⟩, α, γ, β)}, 1, by simp⟩) fun ⟨K, α, γ, β⟩ ↦ ?_
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall 0
  refine ⟨{(⌈r⌉₊, α, γ, β)}, 1, fun a ↦ ?_⟩
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_id, seminormFamily_apply]
  exact seminorm_mono (hr.trans (Metric.closedBall_subset_closedBall (Nat.le_ceil r))) α γ β a

instance instFirstCountableTopology : FirstCountableTopology (Amplitude n V W m) :=
  withSeminorms_closedBall.firstCountableTopology

/-- The derivative `∂_{x_j}` in the output position as a continuous linear map on the amplitudes of
order `m`. -/
def spatialDerivFstCLM (j : Fin n) : Amplitude n V W m →L[ℂ] Amplitude n V W m where
  toFun := spatialDerivFst j
  map_add' := spatialDerivFst_add j
  map_smul' := spatialDerivFst_smul j
  cont := withSeminorms.continuous_of_isBounded withSeminorms
    ({ toFun := spatialDerivFst j
       map_add' := spatialDerivFst_add j
       map_smul' := spatialDerivFst_smul j } : Amplitude n V W m →ₗ[ℂ] Amplitude n V W m)
    fun ⟨K, α, γ, β⟩ ↦ ⟨{(K, α ++ [j], γ, β)}, 1, fun a ↦ by simp⟩

@[simp]
theorem spatialDerivFstCLM_apply (j : Fin n) (a : Amplitude n V W m) :
    spatialDerivFstCLM j a = spatialDerivFst j a := (rfl)

/-- The derivative `∂_{y_j}` in the input position as a continuous linear map on the amplitudes of
order `m`. -/
def spatialDerivSndCLM (j : Fin n) : Amplitude n V W m →L[ℂ] Amplitude n V W m where
  toFun := spatialDerivSnd j
  map_add' := spatialDerivSnd_add j
  map_smul' := spatialDerivSnd_smul j
  cont := withSeminorms.continuous_of_isBounded withSeminorms
    ({ toFun := spatialDerivSnd j
       map_add' := spatialDerivSnd_add j
       map_smul' := spatialDerivSnd_smul j } : Amplitude n V W m →ₗ[ℂ] Amplitude n V W m)
    fun ⟨K, α, γ, β⟩ ↦ ⟨{(K, α, γ ++ [j], β)}, 1, fun a ↦ by simp⟩

@[simp]
theorem spatialDerivSndCLM_apply (j : Fin n) (a : Amplitude n V W m) :
    spatialDerivSndCLM j a = spatialDerivSnd j a := (rfl)

/-- The derivative `∂_{ξ_j}` in the frequency as a continuous linear map from the amplitudes of
order `m` to those of order `m - 1`. -/
def frequencyDerivCLM (j : Fin n) : Amplitude n V W m →L[ℂ] Amplitude n V W (m - 1) where
  toFun := frequencyDeriv j
  map_add' := frequencyDeriv_add j
  map_smul' := frequencyDeriv_smul j
  cont := withSeminorms.continuous_of_isBounded withSeminorms
    ({ toFun := frequencyDeriv j
       map_add' := frequencyDeriv_add j
       map_smul' := frequencyDeriv_smul j } : Amplitude n V W m →ₗ[ℂ] Amplitude n V W (m - 1))
    fun ⟨K, α, γ, β⟩ ↦ ⟨{(K, α, γ, β ++ [j])}, 1, fun a ↦ by simp⟩

@[simp]
theorem frequencyDerivCLM_apply (j : Fin n) (a : Amplitude n V W m) :
    frequencyDerivCLM j a = frequencyDeriv j a := (rfl)

/-- **Seminorm estimates from the Leibniz rules for amplitudes.** Let `F a ha` be a family of smooth
functions of the position and the frequency, indexed by the amplitudes `a` of order `m` satisfying
a predicate `P`, which obeys the Leibniz rules of
`TauCeti.Amplitude.exists_forall_norm_mixedDeriv_le_of_leibniz`. If for every order `m` there is a
continuous seminorm `q` with `‖F a (x, ξ)‖ ≤ q(a) ⟨ξ⟩ ^ (m - s)` for positions `x ∈ K`, then every
mixed derivative `∂_x^α ∂_ξ^β (F a)` is bounded there by `q'(a) ⟨ξ⟩ ^ (m - s - |β|)` for a
continuous seminorm `q'`. -/
theorem exists_continuous_seminorm_mixedDeriv_le_of_leibniz
    (P : ∀ {m : ℝ}, Amplitude n V W m → Prop)
    (hPfst : ∀ {m : ℝ} {a : Amplitude n V W m}, P a → ∀ j, P (spatialDerivFst j a))
    (hPsnd : ∀ {m : ℝ} {a : Amplitude n V W m}, P a → ∀ j, P (spatialDerivSnd j a))
    (hPfreq : ∀ {m : ℝ} {a : Amplitude n V W m}, P a → ∀ j, P (frequencyDeriv j a))
    (F : ∀ {m : ℝ} (a : Amplitude n V W m), P a →
      CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (hF : ∀ {m : ℝ} (a : Amplitude n V W m) (ha : P a), ContDiff ℝ ∞ (F a ha))
    (hspatial : ∀ {m : ℝ} (a : Amplitude n V W m) (ha : P a) (j : Fin n)
      (x ξ : CoordinateSpace n), coordinateDeriv [j] (fun y ↦ F a ha (y, ξ)) x =
        F (spatialDerivFst j a) (hPfst ha j) (x, ξ) + F (spatialDerivSnd j a) (hPsnd ha j) (x, ξ))
    (hfrequency : ∀ {m : ℝ} (a : Amplitude n V W m) (ha : P a) (j : Fin n)
      (x ξ : CoordinateSpace n), coordinateDeriv [j] (fun η ↦ F a ha (x, η)) ξ =
        F (frequencyDeriv j a) (hPfreq ha j) (x, ξ))
    (s : ℝ) {K : Set (CoordinateSpace n)}
    (hbound : ∀ m : ℝ, ∃ q : Seminorm ℂ (Amplitude n V W m), Continuous q ∧
      ∀ (a) (ha : P a), ∀ x ∈ K, ∀ ξ,
        ‖F a ha (x, ξ)‖ ≤ q a * (1 + ‖ξ‖ ^ 2) ^ ((m - s) / 2))
    (α β : List (Fin n)) :
    ∃ q : Seminorm ℂ (Amplitude n V W m), Continuous q ∧ ∀ (a) (ha : P a), ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (F a ha) x ξ‖ ≤ q a * (1 + ‖ξ‖ ^ 2) ^ ((m - s - β.length) / 2) := by
  obtain ⟨_, ⟨q, hq, rfl⟩, h⟩ := exists_forall_norm_mixedDeriv_le_of_leibniz P hPfst hPsnd hPfreq
    F hF hspatial hfrequency s
    (fun {m} C ↦ ∃ q : Seminorm ℂ (Amplitude n V W m), Continuous q ∧ C = q)
    (by
      rintro m _ _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
      exact ⟨q₁ + q₂, hq₁.add hq₂, rfl⟩)
    (by
      rintro m _ ⟨q, hq, rfl⟩ j
      exact ⟨q.comp (spatialDerivFstCLM j).toLinearMap, hq.comp (spatialDerivFstCLM j).cont,
        funext fun a ↦ congrArg q (spatialDerivFstCLM_apply j a).symm⟩)
    (by
      rintro m _ ⟨q, hq, rfl⟩ j
      exact ⟨q.comp (spatialDerivSndCLM j).toLinearMap, hq.comp (spatialDerivSndCLM j).cont,
        funext fun a ↦ congrArg q (spatialDerivSndCLM_apply j a).symm⟩)
    (by
      rintro m _ ⟨q, hq, rfl⟩ j
      exact ⟨q.comp (frequencyDerivCLM j).toLinearMap, hq.comp (frequencyDerivCLM j).cont,
        funext fun a ↦ congrArg q (frequencyDerivCLM_apply j a).symm⟩)
    (fun m ↦ (hbound m).elim fun q h ↦ ⟨q, ⟨q, h.1, rfl⟩, h.2⟩) α β (m := m)
  exact ⟨q, hq, h⟩

end Topology

/-! ### Rapid decay of the Fourier transform in the input position -/

section Fourier

/-- The derivatives of the input-position slices `y ↦ a(x, y, ξ)` grow at most like `⟨ξ⟩ ^ m`, with
a continuous seminorm of `a` as constant, uniformly for the output positions `x` in a compact set
`K` and for the amplitudes vanishing for `x ∈ K` and `y` outside a compact set `L`. -/
private theorem exists_norm_iteratedFDeriv_slice_le_seminorm (K L : Compacts (CoordinateSpace n))
    (k : ℕ) :
    ∃ q : Seminorm ℂ (Amplitude n V W m), Continuous q ∧ ∀ a : Amplitude n V W m,
      (∀ x ∈ K, ∀ y ∉ L, ∀ ξ, a.coefficient (x, y, ξ) = 0) → ∀ x ∈ K, ∀ y ξ,
        ‖iteratedFDeriv ℝ k (fun y ↦ a.coefficient (x, y, ξ)) y‖ ≤
          q a * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  refine ⟨∑ r : Fin k → Fin n, Amplitude.seminorm (K ×ˢ L) [] (List.ofFn r) [],
    Seminorm.continuous_finsetSum fun r _ ↦ continuous_seminorm _ _ _ _, fun a haL x hx y ξ ↦ ?_⟩
  rw [sum_apply]
  by_cases hy : y ∈ L
  · exact a.norm_iteratedFDeriv_slice_le fun r ↦ by
      simpa using le_seminorm (K ×ˢ L) [] (List.ofFn r) [] a ⟨hx, hy⟩ ξ
  · have h : (fun y ↦ a.coefficient (x, y, ξ)) =ᶠ[𝓝 y] 0 :=
      Filter.mem_of_superset (L.isCompact.isClosed.isOpen_compl.mem_nhds hy)
        fun y hy ↦ haL x hx y hy ξ
    rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]
    simp only [Pi.zero_def, iteratedFDeriv_fun_zero, norm_zero]
    positivity

/-- **Rapid decay of the Fourier transform in the input position, uniformly in the amplitude.** For
compact sets `K` and `L` and every `r` there is a continuous seminorm `q` on the amplitudes of
order `m` such that, for every amplitude `a` vanishing for output positions `x ∈ K` and input
positions `y ∉ L`, the Fourier transform `â(x, θ, ξ)` of the input slice `y ↦ a(x, y, ξ)` satisfies
`‖â(x, θ, ξ)‖ ≤ q(a) ⟨ξ⟩ ^ m ⟨θ⟩ ^ (-r)` for `x ∈ K`. -/
theorem exists_norm_fourier_slice_le_seminorm (K L : Compacts (CoordinateSpace n)) (r : ℝ) :
    ∃ q : Seminorm ℂ (Amplitude n V W m), Continuous q ∧ ∀ a : Amplitude n V W m,
      (∀ x ∈ K, ∀ y ∉ L, ∀ ξ, a.coefficient (x, y, ξ) = 0) → ∀ x ∈ K, ∀ θ ξ,
        ‖𝓕 (fun y ↦ a.coefficient (x, y, ξ)) θ‖ ≤
          q a * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖ ^ 2) ^ (-r / 2) := by
  set N := ⌈r⌉₊
  choose q hq h using exists_norm_iteratedFDeriv_slice_le_seminorm (V := V) (W := W) (m := m) K L
  set A : NNReal := 2 ^ N * (volume (L : Set (CoordinateSpace n))).toNNReal
  refine ⟨A • ∑ k ∈ Finset.range (N + 1), q k,
    (Seminorm.continuous_finsetSum fun k _ ↦ hq k).const_smul A, fun a haL x hx θ ξ ↦ ?_⟩
  set f := fun y ↦ a.coefficient (x, y, ξ)
  have hsmooth : ContDiff ℝ ∞ f := a.contDiff_coefficient.comp (by fun_prop)
  have hsupp : tsupport f ⊆ L := closure_minimal
    (fun y hy ↦ by_contra fun hyL ↦ hy (haL x hx y hyL ξ)) L.isCompact.isClosed
  have hD (k : ℕ) (hk : k ≤ N) (y : CoordinateSpace n) : ‖iteratedFDeriv ℝ k f y‖ ≤
      (∑ k ∈ Finset.range (N + 1), q k a) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
    refine (h k a haL x hx y ξ).trans ?_
    gcongr
    exact Finset.single_le_sum (f := fun k ↦ q k a) (fun _ _ ↦ apply_nonneg _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hw : (1 + ‖θ‖ ^ 2) ^ (r / 2) ≤ (1 + ‖θ‖) ^ N :=
    one_add_norm_sq_rpow_le_one_add_norm_pow_of_le θ (Nat.le_ceil r)
  rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    mul_comm]
  calc (1 + ‖θ‖ ^ 2) ^ (r / 2) * ‖𝓕 f θ‖ ≤ (1 + ‖θ‖) ^ N * ‖𝓕 f θ‖ := by gcongr
    _ ≤ 2 ^ N * ((∑ k ∈ Finset.range (N + 1), q k a) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) *
          volume.real (L : Set (CoordinateSpace n))) :=
        one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset (hsmooth.of_le (by simp))
          L.isCompact.measure_ne_top hsupp hD θ
    _ = _ := by
        simp only [A, smul_apply, sum_apply, NNReal.smul_def, NNReal.coe_mul,
          NNReal.coe_pow, NNReal.coe_ofNat, ENNReal.coe_toNNReal_eq_toReal, measureReal_def,
          smul_eq_mul]
        ring

/-- **Rapid decay of the Fourier transform in the input position.** For an amplitude `a` of order
`m` with proper input support and every `r`, the Fourier transform `â(x, θ, ξ)` of the input
slice `y ↦ a(x, y, ξ)` satisfies `‖â(x, θ, ξ)‖ ≤ C ⟨ξ⟩ ^ m ⟨θ⟩ ^ (-r)`, uniformly for output
positions `x` in a compact set. -/
theorem HasProperInputSupport.exists_norm_fourier_slice_le {a : Amplitude n V W m}
    (ha : a.HasProperInputSupport) {K : Set (CoordinateSpace n)} (hK : IsCompact K) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ θ ξ,
      ‖𝓕 (fun y ↦ a.coefficient (x, y, ξ)) θ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖ ^ 2) ^ (-r / 2) := by
  obtain ⟨L, hL, hLa⟩ := hasProperInputSupport_iff.1 ha K hK
  obtain ⟨q, -, hq⟩ :=
    exists_norm_fourier_slice_le_seminorm (V := V) (W := W) (m := m) ⟨K, hK⟩ ⟨L, hL⟩ r
  exact ⟨q a, apply_nonneg _ _, hq a hLa⟩

end Fourier

end Amplitude

end TauCeti
