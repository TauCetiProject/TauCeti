/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Artinian.Module

/-!
# Finite coefficient windows

Linear independence of finitely many coefficient sequences is already detected by finitely many
coefficients.  This is the compact finite-dimensional step needed before ordinary row reduction;
the separating window depends on the actual sequences and no universal coefficient bound is used.
-/

public noncomputable section

open Finset

namespace TauCeti.EchelonWronskian

/-- A finite ordered family admits a greedy linearly independent spanning subfamily.  Moreover,
every vector is spanned by selected vectors whose indices are no later than its own index. -/
theorem exists_greedy_ordered_spanning {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder ι] (v : ι → V) (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧ LinearIndepOn K v (t : Set ι) ∧
      Submodule.span K (v '' (t : Set ι)) = Submodule.span K (v '' (s : Set ι)) ∧
      ∀ k ∈ s, v k ∈ Submodule.span K (v '' {j | j ∈ t ∧ j ≤ k}) := by
  classical
  induction s using Finset.induction_on_max with
  | empty =>
      refine ⟨∅, by simp, ?_, by simp, by simp⟩
      simp
  | insert a s ha ih =>
      obtain ⟨t, hts, htli, htspan, htprefix⟩ := ih
      have has : a ∉ s := by
        intro h
        exact (ha a h).false
      by_cases hmem : v a ∈ Submodule.span K (v '' (t : Set ι))
      · refine ⟨t, hts.trans (Finset.subset_insert a s), htli, ?_, ?_⟩
        · have hmems : v a ∈ Submodule.span K (v '' (s : Set ι)) := htspan ▸ hmem
          rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert_eq_span hmems]
          exact htspan
        · intro k hk
          rw [Finset.mem_insert] at hk
          rcases hk with rfl | hk
          · apply Submodule.span_mono (Set.image_mono ?_) hmem
            intro j hj
            exact ⟨hj, (ha j (hts hj)).le⟩
          · exact htprefix k hk
      · have hat : a ∉ t := fun h ↦ has (hts h)
        refine ⟨insert a t, Finset.insert_subset_insert a hts, ?_, ?_, ?_⟩
        · simpa [Finset.coe_insert] using htli.insert hmem
        · rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq,
            Submodule.span_insert, Submodule.span_insert, htspan]
        · intro k hk
          rw [Finset.mem_insert] at hk
          rcases hk with rfl | hk
          · apply Submodule.subset_span
            exact ⟨k, ⟨by simp, le_rfl⟩, rfl⟩
          · apply Submodule.span_mono (Set.image_mono ?_) (htprefix k hk)
            intro j hj
            exact ⟨by simp [hj.1], hj.2⟩

/-- A linear functional in the span of functionals vanishing at `x` also vanishes at `x`. -/
lemma _root_.LinearMap.apply_eq_zero_of_mem_span
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Set (V →ₗ[K] K)) (f : V →ₗ[K] K) (x : V) (hf : f ∈ Submodule.span K S)
    (hS : ∀ g ∈ S, g x = 0) : f x = 0 := by
  let ev : (V →ₗ[K] K) →ₗ[K] K :=
    { toFun := fun g ↦ g x
      map_add' := fun g h ↦ by simp
      map_smul' := fun c g ↦ by simp }
  have hle : Submodule.span K S ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    intro g hg
    exact LinearMap.mem_ker.mpr (hS g hg)
  exact LinearMap.mem_ker.mp (hle hf)

/-- Evaluation of a linear combination of a finite family of coefficient sequences. -/
@[expose]
public def coefficientEval {n : ℕ} {ι : Type*} (a : Fin n → ι → ℂ) (k : ι) :
    (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ i, x i * a i k
  map_add' x y := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring

/-- Simultaneous coefficient evaluation on the integer interval `[b, N]`. -/
def coefficientWindowEval {n : ℕ} (a : Fin n → ℤ → ℂ) (b N : ℤ) :
    (Fin n → ℂ) →ₗ[ℂ] (↥(Icc b N) → ℂ) where
  toFun x k := coefficientEval a k x
  map_add' x y := by
    funext k
    exact (coefficientEval a k).map_add x y
  map_smul' c x := by
    funext k
    exact (coefficientEval a k).map_smul c x

@[simp]
theorem coefficientEval_apply {n : ℕ} {ι : Type*} (a : Fin n → ι → ℂ)
    (k : ι) (x : Fin n → ℂ) :
    coefficientEval a k x = ∑ i, x i * a i k := rfl

/-- The square coefficient minor at a selected family of positions. -/
@[expose]
public def coefficientMinor {n : ℕ} {ι : Type*} (a : Fin n → ι → ℂ) (p : Fin n → ι) :
    Matrix (Fin n) (Fin n) ℂ := fun i j ↦ a j (p i)

/-- Apply a constant row-change matrix to a family of coefficient sequences. -/
@[expose]
public def transformCoefficients {n : ℕ} {ι : Type*} (U : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin n → ι → ℂ) : Fin n → ι → ℂ := fun i k ↦ ∑ j, U i j * a j k

/-- Identity of a selected coefficient minor forces the selected positions to be distinct. -/
lemma coefficientMinor_eq_one_injective {n : ℕ} {ι : Type*} (a : Fin n → ι → ℂ)
    (p : Fin n → ι) (h : coefficientMinor a p = 1) : Function.Injective p := by
  intro i j hp
  by_contra hij
  have hi : a i (p i) = 1 := by
    simpa [coefficientMinor] using congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i i) h
  have hj : a i (p j) = 0 := by
    simpa [coefficientMinor, Ne.symm hij] using
      congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A j i) h
  rw [← hp] at hj
  exact one_ne_zero (hi.symm.trans hj)

/-- In standard coordinates, a coefficient evaluation is its coefficient row. -/
lemma dualBasis_equivFun_coefficientEval {n : ℕ} {ι : Type*} (a : Fin n → ι → ℂ) (k : ι) :
    (Pi.basisFun ℂ (Fin n)).dualBasis.equivFun (coefficientEval a k) = fun i ↦ a i k := by
  ext i
  rw [Module.Basis.dualBasis_equivFun]
  simp [coefficientEval, Pi.single_apply, eq_comm]

/-- Coefficient uniqueness on all indices is detected on a finite set of indices. -/
theorem exists_finite_separating_coefficients {n : ℕ} {ι : Type*} (a : Fin n → ι → ℂ)
    (hsep : ∀ x : Fin n → ℂ, (∀ k, coefficientEval a k x = 0) → x = 0) :
    ∃ s : Finset ι, ∀ x : Fin n → ℂ,
      (∀ k ∈ s, coefficientEval a k x = 0) → x = 0 := by
  classical
  let S : Set (Submodule ℂ (Fin n → ℂ)) :=
    {K | ∃ s : Finset ι, K = ⨅ k ∈ s, LinearMap.ker (coefficientEval a k)}
  have hS : S.Nonempty := by
    refine ⟨⊤, ∅, ?_⟩
    simp
  obtain ⟨K, ⟨s, rfl⟩, hminimal⟩ := IsArtinian.set_has_minimal S hS
  refine ⟨s, fun x hx ↦ hsep x fun k ↦ ?_⟩
  let K : Submodule ℂ (Fin n → ℂ) :=
    ⨅ j ∈ s, LinearMap.ker (coefficientEval a j)
  have hxK : x ∈ K := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
    exact hx
  have hnew : K ⊓ LinearMap.ker (coefficientEval a k) ∈ S := by
    refine ⟨insert k s, ?_⟩
    ext y
    simp only [Submodule.mem_inf, K, Submodule.mem_iInf, LinearMap.mem_ker,
      Finset.mem_insert]
    constructor
    · rintro ⟨hy, hyk⟩ j (rfl | hjs)
      · exact hyk
      · exact hy j hjs
    · intro hy
      exact ⟨fun j hjs ↦ hy j (Or.inr hjs), hy k (Or.inl rfl)⟩
  have heq : K ⊓ LinearMap.ker (coefficientEval a k) = K :=
    eq_of_le_of_not_lt inf_le_left (hminimal _ hnew)
  have : x ∈ LinearMap.ker (coefficientEval a k) := (heq.symm ▸ hxK).2
  exact this

/-- Coefficient uniqueness says precisely that the coefficient evaluations span the whole dual
of the row space. -/
theorem span_range_coefficientEval_eq_top {n : ℕ} {ι : Type*} (a : Fin n → ι → ℂ)
    (hsep : ∀ x : Fin n → ℂ, (∀ k, coefficientEval a k x = 0) → x = 0) :
    Submodule.span ℂ (Set.range (coefficientEval a)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun K ↦ ?_
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro x hx
  have hxker : ∀ k, x ∈ LinearMap.ker (coefficientEval a k) := by
    simpa only [Submodule.mem_iInf] using hx
  have hxk : ∀ k, coefficientEval a k x = 0 := by
    intro k
    exact LinearMap.mem_ker.mp (hxker k)
  rw [hsep x hxk]
  exact K.map_zero

/-- From coefficient uniqueness one can select exactly `n` actual coefficient positions whose
evaluations form a linearly independent family in the dual row space. -/
theorem exists_coefficientEval_linearIndependent {n : ℕ} {ι : Type*} (a : Fin n → ι → ℂ)
    (hsep : ∀ x : Fin n → ℂ, (∀ k, coefficientEval a k x = 0) → x = 0) :
    ∃ p : Fin n → ι, LinearIndependent ℂ (fun i ↦ coefficientEval a (p i)) := by
  classical
  let S : Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] ℂ) :=
    Submodule.span ℂ (Set.range (coefficientEval a))
  have hS : S = ⊤ := span_range_coefficientEval_eq_top a hsep
  obtain ⟨f, hfmem, _hfspan, hfli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (coefficientEval a))
  have hdim : Module.finrank ℂ S = n := by
    rw [hS]
    simp
  let e : Fin n → Fin (Module.finrank ℂ S) := Fin.cast hdim.symm
  have hfmem' : ∀ i : Fin n, f (e i) ∈ Set.range (coefficientEval a) := fun i ↦ hfmem (e i)
  choose p hp using hfmem'
  refine ⟨p, ?_⟩
  have heq : (fun i ↦ coefficientEval a (p i)) = f ∘ e := by
    funext i
    exact hp i
  rw [heq]
  exact hfli.comp e (Fin.cast_injective hdim.symm)

/-- Linearly independent coefficient evaluations give an invertible coefficient minor. -/
theorem coefficientMinor_det_ne_zero_of_linearIndependent {n : ℕ} {ι : Type*}
    (a : Fin n → ι → ℂ) (p : Fin n → ι)
    (hp : LinearIndependent ℂ (fun i ↦ coefficientEval a (p i))) :
    (coefficientMinor a p).det ≠ 0 := by
  classical
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_row
  let e := (Pi.basisFun ℂ (Fin n)).dualBasis.equivFun
  have hmap := hp.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have heq : e.toLinearMap ∘ (fun i ↦ coefficientEval a (p i)) =
      (coefficientMinor a p).row := by
    funext i
    exact dualBasis_equivFun_coefficientEval a (p i)
  rw [heq] at hmap
  exact hmap

/-- Hence some actual `n × n` coefficient minor is invertible. -/
theorem exists_coefficientMinor_det_ne_zero {n : ℕ} {ι : Type*} (a : Fin n → ι → ℂ)
    (hsep : ∀ x : Fin n → ℂ, (∀ k, coefficientEval a k x = 0) → x = 0) :
    ∃ p : Fin n → ι, (coefficientMinor a p).det ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_coefficientEval_linearIndependent a hsep
  exact ⟨p, coefficientMinor_det_ne_zero_of_linearIndependent a p hp⟩

/-- A selected invertible minor gives an explicit invertible constant row change whose transformed
coefficient minor is the identity. -/
theorem exists_normalized_coefficientMinor {n : ℕ} {ι : Type*} (a : Fin n → ι → ℂ)
    (hsep : ∀ x : Fin n → ℂ, (∀ k, coefficientEval a k x = 0) → x = 0) :
    ∃ (p : Fin n → ι) (U : Matrix (Fin n) (Fin n) ℂ),
      U.det ≠ 0 ∧ coefficientMinor (transformCoefficients U a) p = 1 := by
  classical
  obtain ⟨p, hp⟩ := exists_coefficientMinor_det_ne_zero a hsep
  let M := coefficientMinor a p
  let U := (M⁻¹).transpose
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hp
  refine ⟨p, U, ?_, ?_⟩
  · change (M⁻¹).transpose.det ≠ 0
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mp (M.isUnit_nonsing_inv_det hunit)
  · change coefficientMinor (transformCoefficients (M⁻¹).transpose a) p = 1
    have hmul := M.mul_nonsing_inv hunit
    ext i j
    have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i j) hmul
    simpa [M, coefficientMinor, transformCoefficients, Matrix.mul_apply, mul_comm] using hij

/-- If every sequence vanishes below the same integer lower bound, coefficient uniqueness is
already detected on one finite interval `[b, N]`.  The endpoint `N` depends on the actual
sequences; this theorem does not assert a universal Sturm-type bound. -/
theorem exists_integer_separating_window {n : ℕ} (a : Fin n → ℤ → ℂ) (b : ℤ)
    (hbelow : ∀ i k, k < b → a i k = 0)
    (hsep : ∀ x : Fin n → ℂ, (∀ k, coefficientEval a k x = 0) → x = 0) :
    ∃ N : ℤ, b ≤ N ∧ ∀ x : Fin n → ℂ,
      (∀ k, b ≤ k → k ≤ N → coefficientEval a k x = 0) → x = 0 := by
  classical
  obtain ⟨s, hs⟩ := exists_finite_separating_coefficients a hsep
  have hfinite : ∀ t : Finset ℤ, ∃ N₀ : ℤ, ∀ k ∈ t, k ≤ N₀ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        exact ⟨b, by simp⟩
    | @insert k t hk ih =>
        obtain ⟨N₀, hN₀⟩ := ih
        refine ⟨max k N₀, ?_⟩
        intro j hj
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact le_max_left _ _
        · exact (hN₀ j hj).trans (le_max_right _ _)
  have hbounded : ∃ N₀ : ℤ, ∀ k ∈ s, k ≤ N₀ := hfinite s
  obtain ⟨N₀, hN₀⟩ := hbounded
  refine ⟨max b N₀, le_max_left _ _, fun x hx ↦ hs x fun k hk ↦ ?_⟩
  by_cases hbk : b ≤ k
  · exact hx k hbk ((hN₀ k hk).trans (le_max_right _ _))
  · rw [show coefficientEval a k x = ∑ i, x i * a i k by rfl]
    apply Finset.sum_eq_zero
    intro i _hi
    rw [hbelow i k (lt_of_not_ge hbk)]
    simp

/-- On a separating integer window, one can choose the normalized invertible minor entirely inside
that window. -/
theorem exists_normalized_integer_window {n : ℕ} (a : Fin n → ℤ → ℂ) (b N : ℤ)
    (hwindow : ∀ x : Fin n → ℂ,
      (∀ k, b ≤ k → k ≤ N → coefficientEval a k x = 0) → x = 0) :
    ∃ (p : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℂ),
      (∀ i, b ≤ p i ∧ p i ≤ N) ∧ U.det ≠ 0 ∧
        coefficientMinor (transformCoefficients U a) p = 1 := by
  classical
  let aw : Fin n → ↥(Icc b N) → ℂ := fun i k ↦ a i k
  have hsepw : ∀ x : Fin n → ℂ, (∀ k, coefficientEval aw k x = 0) → x = 0 := by
    intro x hx
    apply hwindow x
    intro k hbk hkN
    exact hx ⟨k, mem_Icc.mpr ⟨hbk, hkN⟩⟩
  obtain ⟨p, U, hU, hp⟩ := exists_normalized_coefficientMinor aw hsepw
  refine ⟨fun i ↦ p i, U, fun i ↦ mem_Icc.mp (p i).property, hU, ?_⟩
  change coefficientMinor (transformCoefficients U aw) p = 1
  exact hp

/-- A separating integer window contains an ordered greedy basis of coefficient evaluations.
Every evaluation at `k` is spanned by the chosen evaluations at positions no later than `k`. -/
theorem exists_ordered_coefficientEval_basis {n : ℕ} (a : Fin n → ℤ → ℂ) (b N : ℤ)
    (hwindow : ∀ x : Fin n → ℂ,
      (∀ k, b ≤ k → k ≤ N → coefficientEval a k x = 0) → x = 0) :
    ∃ t : Finset (↥(Icc b N)), t.card = n ∧
      LinearIndepOn ℂ
        (fun k ↦ coefficientEval (fun i (j : ↥(Icc b N)) ↦ a i j) k)
        (t : Set (↥(Icc b N))) ∧
      Submodule.span ℂ
        ((fun k ↦ coefficientEval (fun i (j : ↥(Icc b N)) ↦ a i j) k) ''
        (t : Set (↥(Icc b N)))) = ⊤ ∧
      ∀ k : ↥(Icc b N), coefficientEval (fun i (j : ↥(Icc b N)) ↦ a i j) k ∈
        Submodule.span ℂ
          ((fun j ↦ coefficientEval (fun i (k : ↥(Icc b N)) ↦ a i k) j) ''
          {j | j ∈ t ∧ j ≤ k}) := by
  classical
  let aw : Fin n → ↥(Icc b N) → ℂ := fun i k ↦ a i k
  have hsepw : ∀ x : Fin n → ℂ, (∀ k, coefficientEval aw k x = 0) → x = 0 := by
    intro x hx
    apply hwindow x
    intro k hbk hkN
    exact hx ⟨k, mem_Icc.mpr ⟨hbk, hkN⟩⟩
  obtain ⟨t, _htuniv, htli, htspan, htprefix⟩ :=
    exists_greedy_ordered_spanning (K := ℂ) (V := ((Fin n → ℂ) →ₗ[ℂ] ℂ))
      (fun k ↦ coefficientEval aw k) (univ : Finset (↥(Icc b N)))
  have hall : Submodule.span ℂ ((fun k ↦ coefficientEval aw k) ''
      ((univ : Finset (↥(Icc b N))) : Set (↥(Icc b N)))) = ⊤ := by
    simpa [Set.image_univ] using span_range_coefficientEval_eq_top aw hsepw
  have httop : Submodule.span ℂ ((fun k ↦ coefficientEval aw k) ''
      (t : Set (↥(Icc b N)))) = ⊤ := htspan.trans hall
  have hfr := finrank_span_set_eq_ncard htli.id_image
  rw [httop] at hfr
  have htcard : t.card = n := by
    calc
      t.card = (t : Set (↥(Icc b N))).ncard := by simp
      _ = ((fun k ↦ coefficientEval aw k) '' (t : Set (↥(Icc b N)))).ncard :=
        htli.injOn.ncard_image.symm
      _ = Module.finrank ℂ (⊤ : Submodule ℂ ((Fin n → ℂ) →ₗ[ℂ] ℂ)) := hfr.symm
      _ = Module.finrank ℂ (((Fin n → ℂ) →ₗ[ℂ] ℂ)) :=
        finrank_top ℂ (((Fin n → ℂ) →ₗ[ℂ] ℂ))
      _ = n := by simp
  refine ⟨t, htcard, htli, httop, ?_⟩
  intro k
  exact htprefix k (mem_univ k)

/-- Enumerating the greedy basis increasingly gives strictly increasing pivot positions.  At every
window position, its evaluation is spanned by the pivot evaluations no later than that position. -/
theorem exists_strictMono_coefficientEval_basis {n : ℕ} (a : Fin n → ℤ → ℂ) (b N : ℤ)
    (hwindow : ∀ x : Fin n → ℂ,
      (∀ k, b ≤ k → k ≤ N → coefficientEval a k x = 0) → x = 0) :
    ∃ p : Fin n → ↥(Icc b N), StrictMono p ∧
      LinearIndependent ℂ
        (fun i ↦ coefficientEval (fun r (k : ↥(Icc b N)) ↦ a r k) (p i)) ∧
      ∀ k : ↥(Icc b N), coefficientEval (fun r (j : ↥(Icc b N)) ↦ a r j) k ∈
        Submodule.span ℂ
          ((fun i ↦ coefficientEval (fun r (j : ↥(Icc b N)) ↦ a r j) (p i)) ''
            {i | p i ≤ k}) := by
  classical
  let aw : Fin n → ↥(Icc b N) → ℂ := fun i k ↦ a i k
  obtain ⟨t, htcard, htli, _httop, htprefix⟩ :=
    exists_ordered_coefficientEval_basis a b N hwindow
  let e : Fin n ≃o t := t.orderIsoOfFin htcard
  let p : Fin n → ↥(Icc b N) := t.orderEmbOfFin htcard
  have hmono : StrictMono p := (t.orderEmbOfFin htcard).strictMono
  have hpli : LinearIndependent ℂ (fun i ↦ coefficientEval aw (p i)) := by
    have hcomp := htli.linearIndependent.comp e e.injective
    simpa [e, p, Function.comp_def] using hcomp
  refine ⟨p, hmono, hpli, ?_⟩
  intro k
  have hset : (fun j ↦ coefficientEval aw j) '' {j | j ∈ t ∧ j ≤ k} =
      (fun i ↦ coefficientEval aw (p i)) '' {i | p i ≤ k} := by
    ext y
    constructor
    · rintro ⟨j, ⟨hjt, hjk⟩, rfl⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hjt⟩
      have hip : p i = j := congrArg Subtype.val hi
      refine ⟨i, ?_, ?_⟩
      · exact hip.le.trans hjk
      · exact congrArg (coefficientEval aw) hip
    · rintro ⟨i, hik, rfl⟩
      exact ⟨p i, ⟨Finset.orderEmbOfFin_mem t htcard i, hik⟩, rfl⟩
  rw [← hset]
  exact htprefix k

/-- The increasing pivots can be normalized by an invertible constant row change while retaining
the prefix-span property of all coefficient evaluations. -/
theorem exists_strictMono_normalized_integer_window {n : ℕ} (a : Fin n → ℤ → ℂ)
    (b N : ℤ) (hwindow : ∀ x : Fin n → ℂ,
      (∀ k, b ≤ k → k ≤ N → coefficientEval a k x = 0) → x = 0) :
    ∃ (p : Fin n → ↥(Icc b N)) (U : Matrix (Fin n) (Fin n) ℂ),
      StrictMono p ∧ U.det ≠ 0 ∧
      coefficientMinor (transformCoefficients U (fun i (k : ↥(Icc b N)) ↦ a i k)) p = 1 ∧
      ∀ k : ↥(Icc b N), coefficientEval (fun i (j : ↥(Icc b N)) ↦ a i j) k ∈
        Submodule.span ℂ
          ((fun i ↦ coefficientEval (fun r (j : ↥(Icc b N)) ↦ a r j) (p i)) ''
            {i | p i ≤ k}) := by
  classical
  let aw : Fin n → ↥(Icc b N) → ℂ := fun i k ↦ a i k
  obtain ⟨p, hpmono, hpli, hprefix⟩ :=
    exists_strictMono_coefficientEval_basis a b N hwindow
  let M := coefficientMinor aw p
  let U := (M⁻¹).transpose
  have hM : M.det ≠ 0 := coefficientMinor_det_ne_zero_of_linearIndependent aw p hpli
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  refine ⟨p, U, hpmono, ?_, ?_, hprefix⟩
  · change (M⁻¹).transpose.det ≠ 0
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mp (M.isUnit_nonsing_inv_det hunit)
  · change coefficientMinor (transformCoefficients (M⁻¹).transpose aw) p = 1
    have hmul := M.mul_nonsing_inv hunit
    ext i j
    have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i j) hmul
    simpa [M, coefficientMinor, transformCoefficients, Matrix.mul_apply, mul_comm] using hij

/-- Exact coefficient echelon form: an invertible constant row change produces strictly increasing
integer pivots, identity pivot coefficients, and zero coefficients before each row's pivot. -/
theorem exists_exact_coefficient_echelon {n : ℕ} (a : Fin n → ℤ → ℂ) (b N : ℤ)
    (hbelow : ∀ i k, k < b → a i k = 0)
    (hwindow : ∀ x : Fin n → ℂ,
      (∀ k, b ≤ k → k ≤ N → coefficientEval a k x = 0) → x = 0) :
    ∃ (p : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℂ), StrictMono p ∧
      (∀ i, b ≤ p i ∧ p i ≤ N) ∧ U.det ≠ 0 ∧
      coefficientMinor (transformCoefficients U a) p = 1 ∧
      ∀ i k, k < p i → transformCoefficients U a i k = 0 := by
  classical
  let aw : Fin n → ↥(Icc b N) → ℂ := fun i k ↦ a i k
  obtain ⟨p, U, hpmono, hU, hminor, hprefix⟩ :=
    exists_strictMono_normalized_integer_window a b N hwindow
  refine ⟨fun i ↦ p i, U, ?_, fun i ↦ mem_Icc.mp (p i).property, hU, ?_, ?_⟩
  · intro i j hij
    exact hpmono hij
  · change coefficientMinor (transformCoefficients U aw) p = 1
    exact hminor
  · intro i k hki
    by_cases hkb : k < b
    · apply Finset.sum_eq_zero
      intro j _hj
      rw [hbelow j k hkb]
      simp
    · have hbk : b ≤ k := le_of_not_gt hkb
      have hkN : k ≤ N := (le_of_lt hki).trans (mem_Icc.mp (p i).property).2
      let kw : ↥(Icc b N) := ⟨k, mem_Icc.mpr ⟨hbk, hkN⟩⟩
      let x : Fin n → ℂ := fun j ↦ U i j
      have hz : coefficientEval aw kw x = 0 :=
        LinearMap.apply_eq_zero_of_mem_span _ _ _ (hprefix kw) (by
          intro g hg
          rcases hg with ⟨j, hj, rfl⟩
          have hji : j ≠ i := by
            intro hji
            subst j
            exact (not_lt_of_ge hj) hki
          have hent := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A j i) hminor
          have hzero : transformCoefficients U aw i (p j) = 0 := by
            simpa [coefficientMinor, hji] using hent
          simpa [coefficientEval, transformCoefficients, x] using hzero)
      simpa [coefficientEval, transformCoefficients, aw, kw, x] using hz

/-- The exact echelon construction also supplies its leading scalars.  In the normalized basis
they are all `1`, hence in particular nonzero; no determinant-leading-coefficient hypothesis is
introduced. -/
theorem exists_exact_coefficient_echelon_with_leading {n : ℕ} (a : Fin n → ℤ → ℂ)
    (b N : ℤ) (hbelow : ∀ i k, k < b → a i k = 0)
    (hwindow : ∀ x : Fin n → ℂ,
      (∀ k, b ≤ k → k ≤ N → coefficientEval a k x = 0) → x = 0) :
    ∃ (p : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ),
      StrictMono p ∧ (∀ i, b ≤ p i ∧ p i ≤ N) ∧ U.det ≠ 0 ∧
      (∀ i, c i = transformCoefficients U a i (p i)) ∧
      (∀ i, c i ≠ 0) ∧
      (∀ i k, k < p i → transformCoefficients U a i k = 0) := by
  classical
  obtain ⟨p, U, hp, hpwin, hU, hminor, hzero⟩ :=
    exists_exact_coefficient_echelon a b N hbelow hwindow
  let c : Fin n → ℂ := fun i => transformCoefficients U a i (p i)
  have hc_one (i : Fin n) : c i = 1 := by
    have hii := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hminor
    simpa [c, coefficientMinor] using hii
  exact ⟨p, U, c, hp, hpwin, hU, fun _ => rfl,
    fun i => (hc_one i).symm ▸ one_ne_zero, hzero⟩

/-- The positions in a normalized separating window are pairwise distinct. -/
theorem exists_normalized_integer_window_injective {n : ℕ} (a : Fin n → ℤ → ℂ) (b N : ℤ)
    (hwindow : ∀ x : Fin n → ℂ,
      (∀ k, b ≤ k → k ≤ N → coefficientEval a k x = 0) → x = 0) :
    ∃ (p : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℂ),
      Function.Injective p ∧ (∀ i, b ≤ p i ∧ p i ≤ N) ∧ U.det ≠ 0 ∧
        coefficientMinor (transformCoefficients U a) p = 1 := by
  obtain ⟨p, U, hp, hU, hminor⟩ := exists_normalized_integer_window a b N hwindow
  exact ⟨p, U, coefficientMinor_eq_one_injective _ _ hminor, hp, hU, hminor⟩

/-- The finite window supplied above is equivalently an injective finite-dimensional evaluation
map.  This is the input needed by the subsequent echelon-basis construction. -/
theorem coefficientWindowEval_injective {n : ℕ} (a : Fin n → ℤ → ℂ) (b N : ℤ)
    (hwindow : ∀ x : Fin n → ℂ,
      (∀ k, b ≤ k → k ≤ N → coefficientEval a k x = 0) → x = 0) :
    Function.Injective (coefficientWindowEval a b N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply hwindow x
  intro k hbk hkN
  have hk := congrFun hx (⟨k, mem_Icc.mpr ⟨hbk, hkN⟩⟩ : ↥(Icc b N))
  exact hk

/-- Consequently, the coefficient matrix on the separating interval has full row rank. -/
theorem finrank_coefficientWindowEval_range {n : ℕ} (a : Fin n → ℤ → ℂ) (b N : ℤ)
    (hwindow : ∀ x : Fin n → ℂ,
      (∀ k, b ≤ k → k ≤ N → coefficientEval a k x = 0) → x = 0) :
    Module.finrank ℂ (coefficientWindowEval a b N).range = n := by
  rw [LinearMap.finrank_range_of_inj (coefficientWindowEval_injective a b N hwindow)]
  simp

end TauCeti.EchelonWronskian

end
