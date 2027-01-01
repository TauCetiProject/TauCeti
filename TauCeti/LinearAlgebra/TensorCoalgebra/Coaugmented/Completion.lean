/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.EnergyFiltration
public import TauCeti.Topology.Algebra.Nonarchimedean.Completion.Energy
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Energy completion of tensor words

We complete the direct sum of tensor powers, including the empty word, for the filtration
by total energy of the letters. Every completed element agrees with a finite sum of words
modulo any prescribed cutoff. In particular, infinite length support at bounded energy is
excluded. The tensor powers themselves need not be complete or separated.

We use the general extension `LinearMap.energyMap` from
`TauCeti.Topology.Algebra.Nonarchimedean.Completion.Energy` with the total energy bounds
of `TauCeti.TensorWords.energyFiltration`.

* `hasSum_lengthProjection` and `finite_lengthProjection_notMem` describe the decomposition
  of completed words by length. The projections determine equality (`lengthProjection_ext`)
  and detect energy bounds (`mem_completedFiltration_iff_forall_lengthProjection`).
  `lengthProjection_energyMap` computes projections after extending a map that shifts word
  lengths by a fixed amount.
* `completedInsertions` extends `TauCeti.TensorWords.insertions` for a fixed insertion count.
  `completedCons` prepends one letter.
* For an exhaustive letter filtration and `a` of energy at least `ε > 0`, `insertionSeries`
  inserts arbitrarily many copies of `a`. The tail from `T` insertions onwards raises energy
  by at least `T ε`. By `insertionSeries_comp`, successive insertions compose by addition
  of letters. The resulting `insertionEquiv` has inverse given by insertion of `-a`,
  as needed to conjugate bar differentials. `lengthProjection_insertionSeries` computes
  each output length by a finite sum.

The energy convention and positive insertions follow K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono,
*Lagrangian intersection Floer theory: anomaly and obstruction, Part I*, Sections 3.2 and 3.6.

The series construction adapts `TauCeti.CurvedAInfinityAlgebra.filteredTwistTaylor` and the
convergence and truncation proofs in
[FilteredTwist.lean][twist] to completed tensor words as both inputs and outputs.

[twist]: https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/Algebra/Homology/AInfinity/Curved/FilteredTwist.lean#L224-L274
-/

public section

noncomputable section

open Antitone Filter Topology

namespace TauCeti.TensorWords

open LinearMap (energyMap energyMap_mem)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {F : ℝ → Submodule R M}

local notation "wordAnti" => energyFiltration_antitone (F := F)

section Length

variable (R F)

/-- The continuous projection onto the completed length-`n` part, viewed in the completion. -/
def lengthProjection (n : ℕ) : EnergyCompletion wordAnti →L[R] EnergyCompletion wordAnti :=
  energyMap (of R M n ∘ₗ component R M n) wordAnti wordAnti fun c ↦
    ⟨c, fun _ ↦ of_component_mem_energyFiltration n⟩

@[simp]
theorem lengthProjection_toEnergyCompletion (n : ℕ) (w : TensorWords R M) :
    lengthProjection R F n (toEnergyCompletion wordAnti w) =
      toEnergyCompletion wordAnti (of R M n (component R M n w)) := by
  simp [lengthProjection]

@[simp]
theorem lengthProjection_lengthProjection (n : ℕ) (x : EnergyCompletion wordAnti) :
    lengthProjection R F n (lengthProjection R F n x) = lengthProjection R F n x := by
  suffices (lengthProjection R F n).comp (lengthProjection R F n) = lengthProjection R F n from
    DFunLike.congr_fun this x
  apply energyCompletion_ext
  intro w
  simp

@[simp]
theorem lengthProjection_lengthProjection_of_ne {m n : ℕ} (h : m ≠ n)
    (x : EnergyCompletion wordAnti) :
    lengthProjection R F n (lengthProjection R F m x) = 0 := by
  suffices (lengthProjection R F n).comp (lengthProjection R F m) = 0 from
    DFunLike.congr_fun this x
  apply energyCompletion_ext
  intro w
  simp [component_of_of_ne R M h]

/-- Selecting a length preserves every energy bound. -/
theorem lengthProjection_mem (n : ℕ) {c : ℝ} {x : EnergyCompletion wordAnti}
    (hx : x ∈ completedFiltration wordAnti c) :
    lengthProjection R F n x ∈ completedFiltration wordAnti c :=
  energyMap_mem _ wordAnti wordAnti _ (fun _ ↦ of_component_mem_energyFiltration n) hx

/-- Every completed word is the unconditional sum of its length components. -/
theorem hasSum_lengthProjection (x : EnergyCompletion wordAnti) :
    HasSum (fun n ↦ lengthProjection R F n x) x := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, ← tendsto_sub_nhds_zero_iff]
  refine (hasBasis_nhds_zero_completedFiltration wordAnti).tendsto_right_iff.2 fun c _ ↦ ?_
  obtain ⟨w, hw⟩ := exists_sub_toEnergyCompletion_mem wordAnti x c
  filter_upwards [eventually_ge_atTop w.support] with s hs
  have he : ∑ i ∈ s, of R M i (w i) = w := by
    rw [← Finset.sum_subset hs (fun i _ hi ↦ by rw [DFinsupp.notMem_support_iff.1 hi, map_zero])]
    simpa only [of_def, DirectSum.lof_eq_of] using DirectSum.sum_support_of w
  have hsum := (completedFiltration wordAnti c).sum_mem
    (t := s) (fun n _ ↦ lengthProjection_mem R F n hw)
  simp only [map_sub, lengthProjection_toEnergyCompletion, component_apply,
    Finset.sum_sub_distrib, ← map_sum, he] at hsum
  simpa only [SetLike.mem_coe, sub_sub_sub_cancel_right] using sub_mem hsum hw

/-- Only finitely many lengths contribute below any fixed cutoff. -/
theorem finite_lengthProjection_notMem (x : EnergyCompletion wordAnti) (c : ℝ) :
    {n | lengthProjection R F n x ∉ completedFiltration wordAnti c}.Finite :=
  (hasSum_lengthProjection R F x).summable.tendsto_cofinite_zero.eventually
    ((hasBasis_nhds_zero_completedFiltration wordAnti).mem_of_mem (i := c) trivial)

end Length

/-- Two completed words agree if they agree at every length. -/
theorem lengthProjection_ext {x y : EnergyCompletion wordAnti}
    (h : ∀ n, lengthProjection R F n x = lengthProjection R F n y) : x = y := by
  apply (hasSum_lengthProjection R F x).unique
  simp_rw [h]
  exact hasSum_lengthProjection R F y

/-- A completed word satisfies an energy bound exactly when every length component does. -/
theorem mem_completedFiltration_iff_forall_lengthProjection {x : EnergyCompletion wordAnti}
    {c : ℝ} : x ∈ completedFiltration wordAnti c ↔
      ∀ n, lengthProjection R F n x ∈ completedFiltration wordAnti c :=
  ⟨fun hx n ↦ lengthProjection_mem R F n hx,
    fun h ↦ (hasSum_lengthProjection R F x).mem (isClosed_completedFiltration wordAnti c) h⟩

/-- If a map raises word lengths by `t`, only input length `n - t` can contribute to
output length `n` on the completion. For `n < t` there is no contribution. -/
theorem lengthProjection_energyMap {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {G : ℝ → Submodule S N} {f : TensorWords R M →ₛₗ[σ] TensorWords S N}
    {hf : ∀ d, ∃ c, ∀ w ∈ energyFiltration R F c, f w ∈ energyFiltration S G d}
    {t : ℕ} (h : ∀ {k w}, w ∈ LinearMap.range (of R M k) →
      f w ∈ LinearMap.range (of S N (k + t))) (n : ℕ) (x : EnergyCompletion wordAnti) :
    lengthProjection S G n (f.energyMap wordAnti (energyFiltration_antitone (F := G)) hf x) =
      if t ≤ n then
        f.energyMap wordAnti (energyFiltration_antitone (F := G)) hf
          (lengthProjection R F (n - t) x)
      else 0 := by
  let g := f.energyMap wordAnti (energyFiltration_antitone (F := G)) hf
  suffices (lengthProjection S G n).comp g =
      if t ≤ n then g.comp (lengthProjection R F (n - t)) else 0 by
    split_ifs at this ⊢ <;> exact DFunLike.congr_fun this x
  dsimp only [g]
  apply energyCompletion_ext
  intro w
  induction w using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | of k z =>
    rw [← DirectSum.lof_eq_of R, ← of_def]
    obtain ⟨y, hy⟩ := h (k := k) (w := of R M k z) ⟨z, rfl⟩
    by_cases hk : k + t = n
    · subst n
      simp [← hy]
    rw [ContinuousLinearMap.comp_apply, LinearMap.energyMap_toEnergyCompletion,
      lengthProjection_toEnergyCompletion, ← hy, component_of_of_ne S N hk, map_zero, map_zero]
    split_ifs with ht
    · simp [component_of_of_ne R M (show k ≠ n - t by omega)]
    · simp

section Insertions

variable (hF : ∀ x, ∃ c, x ∈ F c) {a : M} {ε : ℝ} (ha : a ∈ F ε)

/-- Insert exactly `t` copies of a letter at all possible positions in a completed word.
The energy bound may have either sign for a fixed number of insertions. -/
def completedInsertions (t : ℕ) : EnergyCompletion wordAnti →L[R] EnergyCompletion wordAnti :=
  energyMap (insertions R a t) wordAnti wordAnti fun c ↦ ⟨c - t * ε, fun _ hw ↦ by
    simpa only [sub_add_cancel] using insertions_mem_energyFiltration ha t hw⟩

@[simp]
theorem completedInsertions_toEnergyCompletion (t : ℕ) (w : TensorWords R M) :
    completedInsertions ha t (toEnergyCompletion wordAnti w) =
      toEnergyCompletion wordAnti (insertions R a t w) := by
  simp [completedInsertions]

@[simp]
theorem completedInsertions_zero :
    completedInsertions ha 0 = ContinuousLinearMap.id R (EnergyCompletion wordAnti) := by
  apply energyCompletion_ext
  intro w
  simp

/-- A positive number of insertions of the zero letter gives zero. -/
@[simp]
theorem zero_completedInsertions {t : ℕ} (ht : t ≠ 0) :
    completedInsertions (F ε).zero_mem t = 0 := by
  apply energyCompletion_ext
  intro w
  simp [ht]

/-- The extension of a fixed insertion count is independent of the energy bound. -/
theorem completedInsertions_eq {δ : ℝ} (ha' : a ∈ F δ) (t : ℕ) :
    completedInsertions ha t = completedInsertions ha' t := by
  apply energyCompletion_ext
  intro w
  simp

/-- Each inserted copy raises the lower energy bound by `ε`. -/
theorem completedInsertions_mem (t : ℕ) {c : ℝ} {x : EnergyCompletion wordAnti}
    (hx : x ∈ completedFiltration wordAnti c) :
    completedInsertions ha t x ∈ completedFiltration wordAnti (c + t * ε) :=
  energyMap_mem _ wordAnti wordAnti _ (fun _ ↦ insertions_mem_energyFiltration ha t) hx

/-- At output length `n ≥ t`, inserting `t` letters only uses input length `n - t`. -/
theorem lengthProjection_completedInsertions {n t : ℕ} (ht : t ≤ n)
    (x : EnergyCompletion wordAnti) :
    lengthProjection R F n (completedInsertions ha t x) =
      completedInsertions ha t (lengthProjection R F (n - t) x) := by
  rw [completedInsertions, lengthProjection_energyMap (insertions_mem_range_of a t),
    ite_eq_left ht]

/-- Inserting `t` letters cannot produce a word of length less than `t`. -/
@[simp]
theorem lengthProjection_completedInsertions_of_lt {n t : ℕ} (ht : n < t)
    (x : EnergyCompletion wordAnti) :
    lengthProjection R F n (completedInsertions ha t x) = 0 := by
  rw [completedInsertions, lengthProjection_energyMap (insertions_mem_range_of a t),
    ite_eq_right ht.not_ge]

variable (hε : 0 < ε)

include hF hε in
/-- The series over all insertion counts converges unconditionally on completed inputs. -/
theorem summable_completedInsertions (x : EnergyCompletion wordAnti) :
    Summable fun t ↦ completedInsertions ha t x := by
  have h := isEnergyFiltration_completedFiltration wordAnti (exists_mem_energyFiltration hF)
  obtain ⟨c, hc⟩ := h.exists_mem x
  exact h.summable_of_mem_add_nat_mul hε (fun t ↦ completedInsertions_mem ha t hc)

/-- The continuous sum of insertions of a positive-energy letter on the completed tensor words.
In particular, its value on the empty word includes every tensor power of the letter. -/
def insertionSeries : EnergyCompletion wordAnti →L[R] EnergyCompletion wordAnti := by
  let f : EnergyCompletion wordAnti →ₗ[R] EnergyCompletion wordAnti :=
    linearMapOfTendsto (fun x ↦ ∑' t, completedInsertions ha t x)
      (fun n ↦ ∑ t ∈ Finset.range n, (completedInsertions ha t).toLinearMap)
      (l := atTop) <| tendsto_pi_nhds.mpr fun x ↦ by
        simpa only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe] using
          (summable_completedInsertions hF ha hε x).hasSum.tendsto_sum_nat
  have h := isEnergyFiltration_completedFiltration wordAnti (exists_mem_energyFiltration hF)
  refine ⟨f, h.continuous_of_forall_mem h f.toAddMonoidHom (fun c x hx ↦ ?_)⟩
  simpa only [Finset.sum_range_zero, sub_zero, add_zero, Nat.cast_zero, zero_mul,
    Submodule.mem_toAddSubgroup, f, LinearMap.toAddMonoidHom_coe, linearMapOfTendsto_apply] using
    h.sub_sum_mem_of_hasSum hε.le (fun t ↦ completedInsertions_mem ha t hx)
      (summable_completedInsertions hF ha hε x).hasSum 0

/-- The sum defining the insertion operator, on an arbitrary completed input. -/
theorem hasSum_insertionSeries (x : EnergyCompletion wordAnti) :
    HasSum (fun t ↦ completedInsertions ha t x) (insertionSeries hF ha hε x) := by
  rw [← ContinuousLinearMap.coe_coe]
  dsimp only [insertionSeries]
  rw [linearMapOfTendsto_apply]
  exact (summable_completedInsertions hF ha hε x).hasSum

/-- At length `n`, the full insertion series is a finite sum with at most `n` insertions. -/
theorem lengthProjection_insertionSeries (n : ℕ) (x : EnergyCompletion wordAnti) :
    lengthProjection R F n (insertionSeries hF ha hε x) =
      ∑ t ∈ Finset.range (n + 1), completedInsertions ha t (lengthProjection R F (n - t) x) := by
  rw [← ((hasSum_insertionSeries hF ha hε x).mapL (lengthProjection R F n)).tsum_eq,
    tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    exact lengthProjection_completedInsertions ha (Nat.le_of_lt_succ (Finset.mem_range.mp ht)) x
  intro t ht
  rw [Finset.mem_range] at ht
  exact lengthProjection_completedInsertions_of_lt ha (by omega) x

/-- Omitting insertion counts at least `T` costs only terms of energy at least `c + T ε`. -/
theorem insertionSeries_sub_sum_mem (T : ℕ) {c : ℝ} {x : EnergyCompletion wordAnti}
    (hx : x ∈ completedFiltration wordAnti c) :
    insertionSeries hF ha hε x - ∑ t ∈ Finset.range T, completedInsertions ha t x ∈
      completedFiltration wordAnti (c + T * ε) := by
  have h := isEnergyFiltration_completedFiltration wordAnti (exists_mem_energyFiltration hF)
  exact h.sub_sum_mem_of_hasSum hε.le (fun t ↦ completedInsertions_mem ha t hx)
    (hasSum_insertionSeries hF ha hε x) T

/-- Positive insertion preserves every cutoff. -/
theorem insertionSeries_mem {c : ℝ} {x : EnergyCompletion wordAnti}
    (hx : x ∈ completedFiltration wordAnti c) :
    insertionSeries hF ha hε x ∈ completedFiltration wordAnti c := by
  simpa using insertionSeries_sub_sum_mem hF ha hε 0 hx

/-- The zero letter acts by the identity. -/
@[simp]
theorem zero_insertionSeries :
    insertionSeries hF (F ε).zero_mem hε =
      ContinuousLinearMap.id R (EnergyCompletion wordAnti) := by
  ext x
  rw [← (hasSum_insertionSeries hF (F ε).zero_mem hε x).tsum_eq, tsum_eq_single 0]
  · simp
  intro t ht
  simp [ht]

/-- The insertion operator is independent of the chosen positive lower bound. -/
theorem insertionSeries_eq {δ : ℝ} (ha' : a ∈ F δ) (hδ : 0 < δ) :
    insertionSeries hF ha hε = insertionSeries hF ha' hδ := by
  ext x
  apply (hasSum_insertionSeries hF ha hε x).unique
  simpa only [completedInsertions_eq ha ha'] using hasSum_insertionSeries hF ha' hδ x

end Insertions

section Inverse

variable (hF : ∀ x, ∃ c, x ∈ F c)

/-- Prepend a letter in the energy completion, linearly in the letter. -/
def completedCons : M →ₗ[R] EnergyCompletion wordAnti →L[R] EnergyCompletion wordAnti where
  toFun x := energyMap (cons R M x) wordAnti wordAnti (exists_cons_mem_energyFiltration (hF x))
  map_add' x y := by
    apply energyCompletion_ext
    intro w
    simp
  map_smul' r x := by
    apply energyCompletion_ext
    intro w
    simp

@[simp]
theorem completedCons_toEnergyCompletion (x : M) (w : TensorWords R M) :
    completedCons hF x (toEnergyCompletion wordAnti w) =
      toEnergyCompletion wordAnti (cons R M x w) := by
  simp [completedCons]

/-- Prepending a letter shifts the lower bound by its energy. -/
theorem completedCons_mem {x : M} {d : ℝ} (hx : x ∈ F d) {c : ℝ}
    {w : EnergyCompletion wordAnti} (hw : w ∈ completedFiltration wordAnti c) :
    completedCons hF x w ∈ completedFiltration wordAnti (d + c) :=
  energyMap_mem _ wordAnti wordAnti (exists_cons_mem_energyFiltration (hF x))
    (fun _ ↦ cons_mem_energyFiltration hx) hw

/-- Prepending a letter has no empty-word component. -/
@[simp]
theorem lengthProjection_zero_completedCons (x : M) (w : EnergyCompletion wordAnti) :
    lengthProjection R F 0 (completedCons hF x w) = 0 := by
  simp only [completedCons, LinearMap.coe_mk, AddHom.coe_mk]
  rw [lengthProjection_energyMap (cons_mem_range_of x), ite_eq_right (by decide)]

/-- Prepending a letter shifts each length component up by one. -/
@[simp]
theorem lengthProjection_succ_completedCons (n : ℕ) (x : M) (w : EnergyCompletion wordAnti) :
    lengthProjection R F (n + 1) (completedCons hF x w) =
      completedCons hF x (lengthProjection R F n w) := by
  simp only [completedCons, LinearMap.coe_mk, AddHom.coe_mk]
  rw [lengthProjection_energyMap (cons_mem_range_of x), ite_eq_left (by omega),
    Nat.add_sub_cancel]

variable {a : M} {ε : ℝ} (ha : a ∈ F ε) (hε : 0 < ε)

private theorem hasSum_insertion_tail (w : EnergyCompletion wordAnti) :
    HasSum (fun t : ℕ ↦ completedInsertions ha (t + 1) w) (insertionSeries hF ha hε w - w) := by
  simpa only [Finset.sum_range_one, completedInsertions_zero, ContinuousLinearMap.id_apply] using
    (hasSum_nat_add_iff' 1).2 (hasSum_insertionSeries hF ha hε w)

/-- Removing the terms with a leading inserted letter from the series on the empty word
leaves just the empty word. -/
theorem insertionSeries_one_sub_completedCons :
    insertionSeries hF ha hε (toEnergyCompletion wordAnti 1) -
      completedCons hF a (insertionSeries hF ha hε (toEnergyCompletion wordAnti 1)) =
      toEnergyCompletion wordAnti 1 := by
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add]
  apply (hasSum_insertion_tail hF ha hε _).unique
  simpa only [completedInsertions_toEnergyCompletion, insertions_apply_one,
    completedCons_toEnergyCompletion, pow_succ', mul_apply_eq_comp] using
    (hasSum_insertionSeries hF ha hε (toEnergyCompletion wordAnti 1)).mapL (completedCons hF a)

/-- In an insertion into `x w`, the first letter is either the original `x` or an inserted
copy of `a`. This recursion is valid also for infinite sums of words. -/
theorem insertionSeries_completedCons_sub_completedCons (x : M) (w : EnergyCompletion wordAnti) :
    insertionSeries hF ha hε (completedCons hF x w) -
      completedCons hF a (insertionSeries hF ha hε (completedCons hF x w)) =
      completedCons hF x (insertionSeries hF ha hε w) := by
  let I := insertionSeries hF ha hε
  let C := completedCons hF
  suffices I.comp (C x) = (C x).comp I + (C a).comp (I.comp (C x)) from
    sub_eq_iff_eq_add.mpr (DFunLike.congr_fun this w)
  apply energyCompletion_ext
  intro u
  have step (t : ℕ) :
      insertions R a (t + 1) (cons R M x u) =
        cons R M x (insertions R a (t + 1) u) +
        cons R M a (insertions R a t (cons R M x u)) := by
    rw [insertions_cons, Finset.Nat.sum_antidiagonal_succ, insertions_cons, map_sum]
    simp only [pow_zero, one_apply_eq_self, pow_succ', mul_apply_eq_comp]
  have h := (hasSum_insertion_tail hF ha hε (toEnergyCompletion wordAnti u)).mapL (C x)
  have k :=
    (hasSum_insertionSeries hF ha hε (toEnergyCompletion wordAnti (cons R M x u))).mapL (C a)
  have he := (hasSum_insertion_tail hF ha hε (toEnergyCompletion wordAnti (cons R M x u))).unique
    (by simpa only [C, completedInsertions_toEnergyCompletion, completedCons_toEnergyCompletion,
      step, map_add] using h.add k : HasSum _ (C x (I (toEnergyCompletion wordAnti u) -
        toEnergyCompletion wordAnti u) + C a (I (toEnergyCompletion wordAnti (cons R M x u)))))
  simp only [map_sub, C, completedCons_toEnergyCompletion, I] at he
  rw [sub_add_eq_add_sub, sub_left_inj] at he
  simpa [C, I] using he

/-- Subtracting the result of prepending a fixed letter is injective on completed words. -/
theorem sub_completedCons_injective (x : M) :
    Function.Injective fun w ↦ w - completedCons hF x w := by
  intro u v h
  apply lengthProjection_ext
  intro n
  induction n with
  | zero => simpa using congrArg (lengthProjection R F 0) h
  | succ n ih => simpa [ih] using congrArg (lengthProjection R F (n + 1)) h

/-- Inserting copies of `b` and then copies of `a` is insertion of their sum `a + b`.
Each of the three letters may have its own positive energy bound. -/
theorem insertionSeries_comp {b : M} {δ η : ℝ} (hb : b ∈ F δ) (hδ : 0 < δ)
    (hab : a + b ∈ F η) (hη : 0 < η) :
    (insertionSeries hF ha hε).comp (insertionSeries hF hb hδ) =
      insertionSeries hF hab hη := by
  let I := insertionSeries hF ha hε
  let J := insertionSeries hF hb hδ
  let L := insertionSeries hF hab hη
  let C := completedCons hF
  -- Remove the leading inserted letter, whether it came from the first or second series.
  let K := I - (C a).comp I
  have hKcons (x : M) (y : EnergyCompletion wordAnti) : K (C x y) = C x (I y) :=
    insertionSeries_completedCons_sub_completedCons hF ha hε x y
  have hK (y : EnergyCompletion wordAnti) : I y - C (a + b) (I y) = K (y - C b y) := by
    rw [map_sub, hKcons, map_add, add_apply, ← sub_sub]
    simp only [K, sub_apply, ContinuousLinearMap.comp_apply]
  have he : (I.toLinearMap ∘ₗ J.toLinearMap) ∘ₗ toEnergyCompletion wordAnti =
      L.toLinearMap ∘ₗ toEnergyCompletion wordAnti := by
    refine linearMap_ext_cons' ?_ (fun x u hu ↦ ?_)
    · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      apply sub_completedCons_injective hF (a + b)
      dsimp only
      rw [hK, insertionSeries_one_sub_completedCons hF hb hδ,
        insertionSeries_one_sub_completedCons hF hab hη]
      exact insertionSeries_one_sub_completedCons hF ha hε
    · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at hu ⊢
      rw [← completedCons_toEnergyCompletion hF]
      apply sub_completedCons_injective hF (a + b)
      dsimp only
      rw [hK, insertionSeries_completedCons_sub_completedCons hF hb hδ,
        insertionSeries_completedCons_sub_completedCons hF hab hη, hKcons, hu]
  exact energyCompletion_ext fun w ↦ LinearMap.congr_fun he w

/-- Insertion by a positive-energy letter as a continuous linear automorphism. Its inverse
inserts the negative letter. -/
def insertionEquiv : EnergyCompletion wordAnti ≃L[R] EnergyCompletion wordAnti :=
  ContinuousLinearEquiv.ofContinuousLinearMap (insertionSeries hF ha hε)
    (insertionSeries hF (neg_mem ha) hε)
    (by rw [insertionSeries_comp hF ha hε (neg_mem ha) hε (add_mem ha (neg_mem ha)) hε]; simp)
    (by rw [insertionSeries_comp hF (neg_mem ha) hε ha hε (add_mem (neg_mem ha) ha) hε]; simp)

-- Leave both application laws out of simp so that the generic inverse laws still fire.
theorem insertionEquiv_apply (x : EnergyCompletion wordAnti) :
    insertionEquiv hF ha hε x = insertionSeries hF ha hε x := by
  simp [insertionEquiv]

theorem insertionEquiv_symm_apply (x : EnergyCompletion wordAnti) :
    (insertionEquiv hF ha hε).symm x = insertionSeries hF (neg_mem ha) hε x := by
  simp [insertionEquiv]

end Inverse

end TauCeti.TensorWords
