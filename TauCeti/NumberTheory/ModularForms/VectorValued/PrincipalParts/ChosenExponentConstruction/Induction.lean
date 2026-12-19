/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ModularForms.VectorValued.PrincipalParts.ChosenExponentConstruction.Basic
/-!
# Termination and index formulas for the chosen-exponent construction

This file completes the conditional actual-function endpoint described in Roadmap §§2.1b–2.1c.
-/
noncomputable section
public section
open Function Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups Topology
namespace TauCeti.ModularForm.VectorValued
namespace ActualPrincipalFamily
variable {d : ℕ} {k : ℤ} {ρ : Representation d} (S : ActualPrincipalFamily k ρ)
/-- Any two compatible logarithm vectors differ by an integral vector. -/
theorem integerGauge_nonempty (e μ : Exponent ρ) : Nonempty (IntegerGauge e μ) := by
  have hdifference (j : Fin d) : ∃ n : ℤ, μ.value j = e.value j + n := by
    have hdiagonal := congrArg (fun A ↦ A j j) (μ.translation_eq.symm.trans e.translation_eq)
    simp only [Matrix.diagonal_apply_eq] at hdiagonal
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hdiagonal
    refine ⟨n, ?_⟩
    have hfactor : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) Complex.I_ne_zero
    apply mul_left_cancel₀ hfactor
    calc
      (2 * Real.pi * Complex.I : ℂ) * μ.value j =
          (2 * Real.pi * Complex.I : ℂ) * e.value j +
            (n : ℂ) * (2 * Real.pi * Complex.I : ℂ) := hn
      _ = (2 * Real.pi * Complex.I : ℂ) * (e.value j + n) := by ring
  choose m hm using hdifference
  exact ⟨⟨m, hm⟩⟩
/-- The canonical noncomputable integer gauge between compatible exponents. -/
noncomputable def integerGauge (e μ : Exponent ρ) : IntegerGauge e μ :=
  Classical.choice (integerGauge_nonempty e μ)
/-- A linear map with finite-dimensional target and kernel has finite-dimensional source. -/
private theorem finiteDimensional_of_finiteDimensional_ker
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (f : V →ₗ[ℂ] W) [FiniteDimensional ℂ (LinearMap.ker f)]
    : FiniteDimensional ℂ V := by
  let _ : FiniteDimensional ℂ (Submodule.comap f (⊤ : Submodule ℂ W)) := inferInstance
  have htop : Submodule.comap f (⊤ : Submodule ℂ W) = ⊤ := by ext; simp
  let _ : FiniteDimensional ℂ (⊤ : Submodule ℂ V) := htop ▸ inferInstance
  exact FiniteDimensional.of_injective Submodule.topEquiv.symm.toLinearMap
    Submodule.topEquiv.symm.injective
/-- Finite-dimensionality of the cokernel propagates across a forward one-row shift. -/
theorem cokernel_addRow_finiteDimensional (e : Exponent ρ) (j : Fin d)
    [FiniteDimensional ℂ (S.Cokernel e)] :
    FiniteDimensional ℂ (S.Cokernel (e.addRow j)) := by
  have hseq := S.oneRow_exactSequence e j
  let _ : FiniteDimensional ℂ (LinearMap.range (S.connectingMap e j)) :=
    LinearMap.finiteDimensional_range _
  let _ : FiniteDimensional ℂ (LinearMap.ker (S.cokernelLower e j)) :=
    hseq.exact_at_newCokernel ▸ inferInstance
  exact finiteDimensional_of_finiteDimensional_ker (S.cokernelLower e j)
/-- Finite-dimensionality of the cokernel also propagates backwards across a one-row shift. -/
theorem cokernel_finiteDimensional_of_addRow (e : Exponent ρ) (j : Fin d)
    [FiniteDimensional ℂ (S.Cokernel (e.addRow j))] :
    FiniteDimensional ℂ (S.Cokernel e) :=
  FiniteDimensional.of_surjective (S.cokernelLower e j)
    (S.oneRow_exactSequence e j).cokernelLower_surjective
/-- The Fredholm index of a finite actual degree-zero-inclusive principal map. -/
def principalIndex (e : Exponent ρ) : ℤ :=
  Module.finrank ℂ (S.Kernel e) - Module.finrank ℂ (S.Cokernel e)
/-- A forward one-row shift lowers the actual principal-map index by exactly one. -/
theorem principalIndex_addRow {e₀ e : Exponent ρ} (I : S.ConditionalInputs e₀)
    (j : Fin d) [FiniteDimensional ℂ (S.Cokernel e)] :
    S.principalIndex (e.addRow j) = S.principalIndex e - 1 := by
  let _ : FiniteDimensional ℂ (S.Kernel e) := S.kernel_finiteDimensional I e
  let _ : FiniteDimensional ℂ (S.Kernel (e.addRow j)) :=
    S.kernel_finiteDimensional I (e.addRow j)
  let _ : FiniteDimensional ℂ (S.Cokernel (e.addRow j)) :=
    S.cokernel_addRow_finiteDimensional e j
  have hseq := S.oneRow_exactSequence e j
  have hkernel := LinearMap.finrank_range_add_finrank_ker
    (K := ℂ) (V := S.Kernel e) (V₂ := ℂ) (S.kernelStepCoeff e j)
  rw [← hseq.exact_at_oldKernel,
    LinearMap.finrank_range_of_inj hseq.kernelInclusion_injective] at hkernel
  have hscalar := LinearMap.finrank_range_add_finrank_ker
    (K := ℂ) (V := ℂ) (V₂ := S.Cokernel (e.addRow j)) (S.connectingMap e j)
  rw [← hseq.exact_at_scalar] at hscalar
  have hcokernel := LinearMap.finrank_range_add_finrank_ker
    (K := ℂ) (V := S.Cokernel (e.addRow j)) (V₂ := S.Cokernel e) (S.cokernelLower e j)
  rw [LinearMap.range_eq_top.mpr hseq.cokernelLower_surjective,
    ← hseq.exact_at_newCokernel] at hcokernel
  simp only [Module.finrank_self, finrank_top] at hscalar hcokernel
  unfold principalIndex
  omega
/-- Apply a finite list of forward one-row shifts. -/
def applyRows (e : Exponent ρ) : List (Fin d) → Exponent ρ
  | [] => e
  | j :: rows => applyRows (e.addRow j) rows
/-- Finite-dimensionality of cokernels propagates along every finite forward row list. -/
theorem cokernel_applyRows_finiteDimensional (e : Exponent ρ) (rows : List (Fin d))
    [FiniteDimensional ℂ (S.Cokernel e)] :
    FiniteDimensional ℂ (S.Cokernel (applyRows e rows)) := by
  induction rows generalizing e with
  | nil => simpa [applyRows]
  | cons j rows ih =>
      let _ : FiniteDimensional ℂ (S.Cokernel (e.addRow j)) :=
        S.cokernel_addRow_finiteDimensional e j
      change FiniteDimensional ℂ (S.Cokernel (applyRows (e.addRow j) rows))
      exact ih (e.addRow j)
/-- Cokernel finite-dimensionality propagates backwards along a forward row list. -/
theorem cokernel_finiteDimensional_of_applyRows (e : Exponent ρ) (rows : List (Fin d))
    [FiniteDimensional ℂ (S.Cokernel (applyRows e rows))] :
    FiniteDimensional ℂ (S.Cokernel e) := by
  induction rows generalizing e with
  | nil => simpa [applyRows] using inferInstanceAs
      (FiniteDimensional ℂ (S.Cokernel (applyRows e [])))
  | cons j rows ih =>
      have hadd : applyRows e (j :: rows) = applyRows (e.addRow j) rows := rfl
      let _ : FiniteDimensional ℂ (S.Cokernel (applyRows (e.addRow j) rows)) :=
        hadd ▸ inferInstance
      let _ : FiniteDimensional ℂ (S.Cokernel (e.addRow j)) := ih (e.addRow j)
      exact S.cokernel_finiteDimensional_of_addRow e j
/-- Iterating forward row shifts subtracts the list length from the principal-map index. -/
theorem principalIndex_applyRows {e₀ e : Exponent ρ} (I : S.ConditionalInputs e₀)
    (rows : List (Fin d)) [FiniteDimensional ℂ (S.Cokernel e)] :
    S.principalIndex (applyRows e rows) = S.principalIndex e - rows.length := by
  induction rows generalizing e with
  | nil => simp [applyRows]
  | cons j rows ih =>
      let _ : FiniteDimensional ℂ (S.Cokernel (e.addRow j)) :=
        S.cokernel_addRow_finiteDimensional e j
      rw [applyRows, ih, S.principalIndex_addRow I j]
      simp only [List.length_cons]
      omega
/-- Applying rows changes each logarithm by its multiplicity in the list. -/
theorem applyRows_value (e : Exponent ρ) (rows : List (Fin d)) (i : Fin d) :
    (applyRows e rows).value i = e.value i + rows.count i := by
  induction rows generalizing e with
  | nil => simp [applyRows]
  | cons j rows ih =>
      rw [applyRows, ih]
      change e.value i + rowUnitInt j i + (rows.count i : ℕ) =
        e.value i + ((j :: rows).count i : ℕ)
      by_cases hji : j = i
      · simp [rowUnitInt, hji]
        ring
      · simp [rowUnitInt, hji, Ne.symm hji]
/-- A canonical row list realizing any coordinatewise natural shift. -/
def rowsOfNat : {n : ℕ} → (Fin n → ℕ) → List (Fin n)
  | 0, _ => []
  | n + 1, b =>
      List.replicate (b 0) 0 ++ (rowsOfNat fun i : Fin n ↦ b i.succ).map Fin.succ
/-- Every row occurs in `rowsOfNat b` with its prescribed multiplicity. -/
theorem rowsOfNat_count {n : ℕ} (b : Fin n → ℕ) (i : Fin n) :
    (rowsOfNat b).count i = b i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · rw [rowsOfNat, List.count_append, List.count_replicate_self]
        have hzero : (List.map Fin.succ (rowsOfNat fun i : Fin n ↦ b i.succ)).count 0 = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨j, -, hj⟩ := hmem
          exact Fin.succ_ne_zero j hj
        rw [hzero, add_zero]
      · rw [rowsOfNat, List.count_append]
        have hreplicate : (List.replicate (b 0) (0 : Fin (n + 1))).count i.succ = 0 := by
          rw [List.count_replicate]
          simp only [beq_iff_eq]
          split
          · next h => exact (Fin.succ_ne_zero i h.symm).elim
          · rfl
        rw [hreplicate, zero_add,
          List.count_map_of_injective _ Fin.succ (Fin.succ_injective n) i]
        exact ih (fun j : Fin n ↦ b j.succ) i
/-- Compatible exponents are equal when their retained logarithm vectors are equal. -/
private theorem exponent_eq_of_value_eq {e μ : Exponent ρ} (h : e.value = μ.value) : e = μ := by
  cases e
  cases μ
  cases h
  rfl
/-- Applying the canonical row list is the corresponding natural integral lift. -/
theorem applyRows_rowsOfNat (e : Exponent ρ) (b : Fin d → ℕ) :
    applyRows e (rowsOfNat b) = e.addInt fun j ↦ (b j : ℤ) := by
  apply exponent_eq_of_value_eq
  funext j
  rw [applyRows_value, rowsOfNat_count]
  rfl
/-- The canonical nonnegative integer gauge encoded by a list of forward row shifts. -/
def rowsGauge (e : Exponent ρ) (rows : List (Fin d)) : IntegerGauge e (applyRows e rows) where
  shift i := rows.count i
  value_eq i := applyRows_value e rows i
/-- A row-list gauge is coordinatewise nonnegative. -/
theorem rowsGauge_nonneg (e : Exponent ρ) (rows : List (Fin d)) :
    ∀ i, 0 ≤ (rowsGauge e rows).shift i := fun _ ↦ by simp [rowsGauge]
/-- The gauge length is exactly the number of row shifts in the list. -/
theorem rowsGauge_length (e : Exponent ρ) (rows : List (Fin d)) :
    (rowsGauge e rows).length (rowsGauge_nonneg e rows) = rows.length := by
  unfold IntegerGauge.length
  simp only [rowsGauge, Int.toNat_natCast]
  rw [← List.sum_toFinset_count_eq_length rows]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [List.count_eq_zero]
  simpa using hi
/-- The canonical row list has length equal to the sum of the requested shifts. -/
theorem rowsOfNat_length (e : Exponent ρ) (b : Fin d → ℕ) :
    (rowsOfNat b).length = ∑ j, b j := by
  have h := rowsGauge_length e (rowsOfNat b)
  unfold IntegerGauge.length at h
  simp only [rowsGauge, Int.toNat_natCast, rowsOfNat_count] at h
  exact h.symm
/-- The positive natural part of an integral gauge. -/
def IntegerGauge.positivePart {e μ : Exponent ρ} (g : IntegerGauge e μ) (j : Fin d) : ℕ :=
  (g.shift j).toNat
/-- The magnitude of the negative natural part of an integral gauge. -/
def IntegerGauge.negativePart {e μ : Exponent ρ} (g : IntegerGauge e μ) (j : Fin d) : ℕ :=
  (-g.shift j).toNat
/-- An integral gauge is its positive part minus its negative part. -/
theorem IntegerGauge.positivePart_sub_negativePart {e μ : Exponent ρ}
    (g : IntegerGauge e μ) (j : Fin d) :
    (g.positivePart j : ℤ) - g.negativePart j = g.shift j := by
  unfold positivePart negativePart
  omega
/-- A common lower exponent from which both ends of an integral gauge are forward shifts. -/
def IntegerGauge.lowerExponent {e μ : Exponent ρ} (g : IntegerGauge e μ) : Exponent ρ :=
  e.addInt fun j ↦ -(g.negativePart j : ℤ)
/-- The source exponent is the negative-part forward shift of the common lower exponent. -/
theorem IntegerGauge.applyRows_negativePart {e μ : Exponent ρ}
    (g : IntegerGauge e μ) :
    applyRows g.lowerExponent (rowsOfNat g.negativePart) = e := by
  rw [applyRows_rowsOfNat]
  apply exponent_eq_of_value_eq
  funext j
  unfold IntegerGauge.lowerExponent Exponent.addInt
  dsimp only
  push_cast
  ring
/-- The target exponent is the positive-part forward shift of the common lower exponent. -/
theorem IntegerGauge.applyRows_positivePart {e μ : Exponent ρ}
    (g : IntegerGauge e μ) :
    applyRows g.lowerExponent (rowsOfNat g.positivePart) = μ := by
  rw [applyRows_rowsOfNat]
  apply exponent_eq_of_value_eq
  funext j
  unfold IntegerGauge.lowerExponent Exponent.addInt
  dsimp only
  rw [g.value_eq, ← g.positivePart_sub_negativePart j]
  push_cast
  ring
/-- Initial surjectivity makes the initial cokernel finite-dimensional (indeed zero). -/
theorem initialCokernel_finiteDimensional {η : Exponent ρ} (I : S.ConditionalInputs η) :
    FiniteDimensional ℂ (S.Cokernel η) := by
  let _ : Subsingleton (S.Cokernel η) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr I.initial_surjective)
  apply FiniteDimensional.of_surjective (0 : ℂ →ₗ[ℂ] S.Cokernel η)
  intro x
  exact ⟨0, Subsingleton.elim _ _⟩
/-- Every compatible exponent has finite-dimensional kernel and cokernel. -/
theorem cokernel_finiteDimensional {η : Exponent ρ} (I : S.ConditionalInputs η)
    (μ : Exponent ρ) : FiniteDimensional ℂ (S.Cokernel μ) := by
  let g := integerGauge η μ
  let _ : FiniteDimensional ℂ (S.Cokernel η) := S.initialCokernel_finiteDimensional I
  have hnegative := g.applyRows_negativePart
  let _ : FiniteDimensional ℂ
      (S.Cokernel (applyRows g.lowerExponent (rowsOfNat g.negativePart))) :=
    hnegative.symm ▸ inferInstance
  let _ : FiniteDimensional ℂ (S.Cokernel g.lowerExponent) :=
    S.cokernel_finiteDimensional_of_applyRows g.lowerExponent (rowsOfNat g.negativePart)
  let _ : FiniteDimensional ℂ
      (S.Cokernel (applyRows g.lowerExponent (rowsOfNat g.positivePart))) :=
    S.cokernel_applyRows_finiteDimensional g.lowerExponent (rowsOfNat g.positivePart)
  exact g.applyRows_positivePart ▸ inferInstance
/-- The index change between compatible exponents is the total integral gauge. -/
theorem principalIndex_eq_sub_sum_integerGauge {η : Exponent ρ}
    (I : S.ConditionalInputs η) (μ : Exponent ρ) :
    S.principalIndex μ = S.principalIndex η - ∑ j, (integerGauge η μ).shift j := by
  let g := integerGauge η μ
  let _ : FiniteDimensional ℂ (S.Cokernel g.lowerExponent) :=
    S.cokernel_finiteDimensional I g.lowerExponent
  have hnegative := S.principalIndex_applyRows (e := g.lowerExponent) I
    (rowsOfNat g.negativePart)
  have hpositive := S.principalIndex_applyRows (e := g.lowerExponent) I
    (rowsOfNat g.positivePart)
  rw [g.applyRows_negativePart, rowsOfNat_length g.lowerExponent] at hnegative
  rw [g.applyRows_positivePart, rowsOfNat_length g.lowerExponent] at hpositive
  have hsum : (∑ j, g.shift j) =
      (∑ j, (g.positivePart j : ℤ)) - ∑ j, (g.negativePart j : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact (g.positivePart_sub_negativePart j).symm
  change S.principalIndex μ = S.principalIndex η - ∑ j, g.shift j
  push_cast at hnegative hpositive
  rw [hsum]
  omega
/-- The complete relative index formula, normalized by the initially surjective exponent. -/
theorem relativeIndex_formula {η : Exponent ρ} (I : S.ConditionalInputs η)
    (μ : Exponent ρ) :
    (Module.finrank ℂ (S.Kernel μ) : ℤ) - Module.finrank ℂ (S.Cokernel μ) =
      Module.finrank ℂ (S.Kernel η) - ∑ j, (integerGauge η μ).shift j := by
  let _ : FiniteDimensional ℂ (S.Cokernel η) := S.initialCokernel_finiteDimensional I
  let _ : Subsingleton (S.Cokernel η) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr I.initial_surjective)
  have hzero : Module.finrank ℂ (S.Cokernel η) = 0 :=
    finrank_zero_iff_forall_zero.mpr fun x ↦ Subsingleton.elim _ _
  have hindex := S.principalIndex_eq_sub_sum_integerGauge I μ
  unfold principalIndex at hindex
  rw [hzero, Int.ofNat_zero, sub_zero] at hindex
  exact hindex
/-- For an explicit integral lift, the canonical gauge recovers the supplied vector. -/
theorem integerGauge_addInt_shift (e : Exponent ρ) (n : Fin d → ℤ) (j : Fin d) :
    (integerGauge e (e.addInt n)).shift j = n j := by
  have hvalue := (integerGauge e (e.addInt n)).value_eq j
  change e.value j + (n j : ℂ) = e.value j + ((integerGauge e (e.addInt n)).shift j : ℂ)
    at hvalue
  have hcast : (n j : ℂ) = ((integerGauge e (e.addInt n)).shift j : ℂ) :=
    add_left_cancel hvalue
  exact_mod_cast hcast.symm
/-- The relative index formula for every explicitly specified integer shift vector. -/
theorem relativeIndex_addInt {η : Exponent ρ} (I : S.ConditionalInputs η)
    (n : Fin d → ℤ) :
    (Module.finrank ℂ (S.Kernel (η.addInt n)) : ℤ) -
        Module.finrank ℂ (S.Cokernel (η.addInt n)) =
      Module.finrank ℂ (S.Kernel η) - ∑ j, n j := by
  rw [S.relativeIndex_formula I (η.addInt n)]
  simp_rw [integerGauge_addInt_shift]
/-- Iterating the exact one-row drop terminates after the initial kernel dimension. -/
private theorem exists_terminating_rows_of_finrank_le {η : Exponent ρ}
    (I : S.ConditionalInputs η) : ∀ n e,
    Module.finrank ℂ (S.Kernel e) ≤ n → Function.Surjective (S.principalMap e) →
      ∃ rows : List (Fin d), Function.Bijective (S.principalMap (applyRows e rows)) ∧
        rows.length = Module.finrank ℂ (S.Kernel e) := by
  intro n
  induction n with
  | zero =>
      intro e hdim hsurj
      let _ := S.kernel_finiteDimensional I e
      have hz : Module.finrank ℂ (S.Kernel e) = 0 := by omega
      have hinj : Function.Injective (S.principalMap e) := by
        intro F G hFG
        have hmem : F - G ∈ LinearMap.ker (S.principalMap e) := by
          change S.principalMap e (F - G) = 0
          rw [map_sub, hFG, sub_self]
        have hzero : (⟨F - G, hmem⟩ : S.Kernel e) = 0 :=
          ((finrank_zero_iff_forall_zero (K := ℂ) (V := S.Kernel e)).mp hz) _
        apply sub_eq_zero.mp
        exact congrArg Subtype.val hzero
      exact ⟨[], ⟨hinj, hsurj⟩, by simpa using hz.symm⟩
  | succ n ih =>
      intro e hdim hsurj
      let _ := S.kernel_finiteDimensional I e
      by_cases hz : Module.finrank ℂ (S.Kernel e) = 0
      · have hinj : Function.Injective (S.principalMap e) := by
          intro F G hFG
          have hmem : F - G ∈ LinearMap.ker (S.principalMap e) := by
            change S.principalMap e (F - G) = 0
            rw [map_sub, hFG, sub_self]
          have hzero : (⟨F - G, hmem⟩ : S.Kernel e) = 0 :=
            ((finrank_zero_iff_forall_zero (K := ℂ) (V := S.Kernel e)).mp hz) _
          apply sub_eq_zero.mp
          exact congrArg Subtype.val hzero
        exact ⟨[], ⟨hinj, hsurj⟩, by simpa using hz.symm⟩
      · have hpos : 0 < Module.finrank ℂ (S.Kernel e) := Nat.pos_of_ne_zero hz
        obtain ⟨j, hsurj', hdrop⟩ :=
          S.exists_surjective_addRow_finrank_drop hsurj hpos
        obtain ⟨rows, hbij, hlength⟩ := ih (e.addRow j) (by omega) hsurj'
        refine ⟨j :: rows, ?_, ?_⟩
        · simpa [applyRows] using hbij
        · simp only [List.length_cons, hlength]
          omega
/-- The terminating construction's output, including its actual shift count. -/
structure ChosenExponentResult (η : Exponent ρ) where
  /-- The exponent produced by finitely many forward one-entry shifts. -/
  exponent : Exponent ρ
  /-- The nonnegative integer gauge from the supplied initial exponent. -/
  gauge : IntegerGauge η exponent
  gauge_nonneg : ∀ j, 0 ≤ gauge.shift j
  /-- The actual principal map at the chosen exponent is bijective. -/
  principal_bijective : Function.Bijective (S.principalMap exponent)
  /-- The number of one-entry shifts equals the initial kernel dimension. -/
  shift_count : gauge.length gauge_nonneg = Module.finrank ℂ (S.Kernel η)
/-- Initial surjectivity and eventual injectivity produce an exponent whose principal map is
bijective. -/
noncomputable def chosenExponentResult (η : Exponent ρ) (I : S.ConditionalInputs η) :
    S.ChosenExponentResult η := by
  let hex :=
    S.exists_terminating_rows_of_finrank_le I
      (Module.finrank ℂ (S.Kernel η)) η le_rfl I.initial_surjective
  let rows := Classical.choose hex
  have hrows := Classical.choose_spec hex
  exact {
    exponent := applyRows η rows
    gauge := rowsGauge η rows
    gauge_nonneg := rowsGauge_nonneg η rows
    principal_bijective := hrows.1
    shift_count := (rowsGauge_length η rows).trans hrows.2
  }
end ActualPrincipalFamily
end TauCeti.ModularForm.VectorValued
