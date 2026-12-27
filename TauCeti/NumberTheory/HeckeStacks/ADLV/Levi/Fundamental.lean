/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import TauCeti.GroupTheory.FixedSubgroup.Torus
import TauCeti.NumberTheory.HeckeStacks.ADLV.Lang
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.GeneralLinear
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.SemilinearFixedPoints
import TauCeti.RingTheory.DiscreteValuationRing.DifferenceEquation
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.LocalRing.DifferenceEquation
import TauCeti.RingTheory.Valuation.ZPow

/-!
# Fundamental monomial matrices of `GL_n`

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, and let `σ` be a lift of a nontrivial power of the Frobenius
which fixes a uniformizer `π`. Let `I` be the Iwahori subgroup of `GL_n(L)`, the matrices over `O`
that are upper triangular modulo `π`. A monomial matrix `m` is *fundamental* for a parabolic
subgroup `M N` which contains the diagonal torus if `φ = m σ(·) m⁻¹` maps `I ∩ M` onto itself and
`I ∩ N` into itself, and `φ⁻¹` maps `I ∩ N⁻` into itself. This file proves that `I m I` is then a
single `σ`-conjugacy class under `I`: every `x ∈ I m I` is of the form `g m σ(g)⁻¹` with `g ∈ I`.

The parabolic subgroup is given by a labelling `ν` of the indices by a linear order. Its Levi
subgroup `M` consists of the matrices supported at the `(i, j)` with `ν i = ν j`, and the unipotent
radicals `N` and `N⁻` have their entries off the diagonal at `ν i < ν j` and `ν j < ν i`.

## The proof

An element `x m` with `x ∈ I` is `σ`-conjugate to `m` under `I` if the semilinear map
`Ψ z = x m σ(z) m⁻¹` on matrices has a fixed point in `I`.

* On `N` the map `Ψ` preserves the lattice of the Lie algebra of `I ∩ N`, and on `N⁻` the lattice is
  contained in its image. In both cases `z ↦ Ψ z - z` is onto the lattice, by Lang's theorem for
  semilinear maps on finite modules over `O`. No contraction is needed.
* On `M` the equation is solved modulo the radical of the Iwahori order by Lang's theorem for a
  torus, twisted by the permutation of `m`. The error is removed by the additive statement.
* The Iwahori factorization of the steps of the filtration of `I` reduces `x` to an element of the
  principal congruence subgroup (`TauCeti.ADLV.IsIwahoriFiltration`). There `z ↦ Ψ z - z` is a
  perturbation, divisible by `π`, of the same map for `x = 1`, and all three parts are treated at
  the same time.

## Main results

* `TauCeti.ADLV.exists_twistedConjugate_diagonal_mul_permutationGL_eq`: every element of `I m I` is
  `σ`-conjugate to `m` by an element of `I`, for a fundamental monomial matrix `m`.

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382, §13, for fundamental elements and
  the statement. Their proof uses successive approximation along the Iwahori filtration.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 4.8.
-/

public section

open Function IsLocalRing Matrix MonoidHom OrderDual WithZero

namespace TauCeti.ADLV

section Twist

variable {O : Type*} [CommRing O] {L : Type*} [Field L] [Algebra O L] {n : ℕ} {φ : O →+* O}
  {σ : L →+* L} (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x))

/-- The `φ`-semilinear map `z ↦ x * (m * σ z * m⁻¹)` on matrices. -/
private def twist (x : Matrix (Fin n) (Fin n) L) (m : GL (Fin n) L) :
    Matrix (Fin n) (Fin n) L →ₛₗ[φ] Matrix (Fin n) (Fin n) L where
  toFun z := x * (m.val * z.map σ * m⁻¹.val)
  map_add' y z := by rw [Matrix.map_add _ (map_add σ)]; noncomm_ring
  map_smul' c z := by
    have : (c • z).map σ = φ c • z.map σ := by
      ext i j
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
        Algebra.smul_def, Algebra.smul_def, map_mul, hσ]
    rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]

private theorem twist_apply (x z : Matrix (Fin n) (Fin n) L) (m : GL (Fin n) L) :
    twist hσ x m z = x * (m.val * z.map σ * m⁻¹.val) := rfl

private theorem twist_injective {x : Matrix (Fin n) (Fin n) L} (hx : IsUnit x) (m : GL (Fin n) L) :
    Injective (twist hσ x m) := fun y z h ↦ by
  rw [twist_apply, twist_apply, hx.mul_right_inj, Units.mul_left_inj, Units.mul_right_inj] at h
  exact Matrix.map_injective σ.injective h

/-- A fixed point of the semilinear map `twist hσ x m` conjugates `x * m` to `m`. -/
private theorem twistedConjugate_eq_of_twist_eq {x m g : GL (Fin n) L}
    (h : twist hσ x.val m g.val = g.val) :
    (GeneralLinearGroup.map σ).twistedConjugate (x * m) g = m := by
  have h : x * (m * GeneralLinearGroup.map σ g * m⁻¹) = g := Units.ext h
  rw [twistedConjugate_apply]
  nth_rw 1 [← h]
  group

end Twist

section Box

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {n : ℕ}

/-- The normalized valuation of `L`. -/
local notation "v" => IsDedekindDomain.HeightOneSpectrum.valuation L
  (IsDiscreteValuationRing.maximalIdeal O)

variable (O L) in
/-- The lattice of matrices over `L` with entries of valuation at least `e i j` at the positions
`(i, j)` with `s i j`, and with zero entries at the other positions. -/
private def box (e : Fin n → Fin n → ℤ) (s : Fin n → Fin n → Prop) :
    Submodule O (Matrix (Fin n) (Fin n) L) where
  carrier := {z | ∀ i j, (z i j ≠ 0 → s i j) ∧ v (z i j) ≤ exp (-e i j)}
  zero_mem' i j := by simp
  add_mem' {y z} hy hz i j := by
    refine ⟨fun h ↦ ?_, Valuation.map_add_le _ (hy i j).2 (hz i j).2⟩
    by_cases h' : y i j = 0
    · exact (hz i j).1 (by simpa [h'] using h)
    · exact (hy i j).1 h'
  smul_mem' c z hz i j := by
    refine ⟨fun h ↦ (hz i j).1 fun h' ↦ h (by simp [h']), ?_⟩
    rw [Matrix.smul_apply, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left'
      (IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ c)).trans (hz i j).2

private theorem mem_box {e : Fin n → Fin n → ℤ} {s : Fin n → Fin n → Prop}
    {z : Matrix (Fin n) (Fin n) L} :
    z ∈ box O L e s ↔ ∀ i j, (z i j ≠ 0 → s i j) ∧ v (z i j) ≤ exp (-e i j) := .rfl

private theorem box_mono {e e' : Fin n → Fin n → ℤ} {s s' : Fin n → Fin n → Prop}
    (h : ∀ i j, s i j → s' i j ∧ e' i j ≤ e i j) : box O L e s ≤ box O L e' s' := fun z hz i j ↦ by
  by_cases h0 : z i j = 0
  · simp [h0]
  · obtain ⟨h₁, h₂⟩ := h i j ((hz i j).1 h0)
    exact ⟨fun _ ↦ h₁, (hz i j).2.trans (exp_le_exp.2 (neg_le_neg h₂))⟩

private theorem mul_mem_box {e₁ e₂ e₃ : Fin n → Fin n → ℤ} {s₁ s₂ s₃ : Fin n → Fin n → Prop}
    (h : ∀ i j l, s₁ i j → s₂ j l → s₃ i l ∧ e₃ i l ≤ e₁ i j + e₂ j l)
    {y z : Matrix (Fin n) (Fin n) L} (hy : y ∈ box O L e₁ s₁) (hz : z ∈ box O L e₂ s₂) :
    y * z ∈ box O L e₃ s₃ := fun i l ↦ by
  rw [Matrix.mul_apply]
  refine ⟨fun h0 ↦ ?_, Valuation.map_sum_le _ fun j _ ↦ ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    exact (h i j l ((hy i j).1 (left_ne_zero_of_mul hj)) ((hz j l).1 (right_ne_zero_of_mul hj))).1
  · by_cases hj : y i j * z j l = 0
    · simp [hj]
    · have := (h i j l ((hy i j).1 (left_ne_zero_of_mul hj))
        ((hz j l).1 (right_ne_zero_of_mul hj))).2
      rw [map_mul]
      refine (mul_le_mul' (hy i j).2 (hz j l).2).trans ?_
      rw [← exp_add, exp_le_exp]
      omega

/-- A matrix with integral entries is the image of a matrix over `O`. -/
private theorem exists_map_eq_of_mem_box {e : Fin n → Fin n → ℤ} (he : ∀ i j, 0 ≤ e i j)
    {s : Fin n → Fin n → Prop} {z : Matrix (Fin n) (Fin n) L} (hz : z ∈ box O L e s) :
    ∃ y : Matrix (Fin n) (Fin n) O, y.map (algebraMap O L) = z := by
  have h (i j) : ∃ y : O, algebraMap O L y = z i j :=
    (IsDiscreteValuationRing.integers_valuation_maximalIdeal L).exists_of_le_one <|
      (hz i j).2.trans <| exp_zero (M := ℤ) ▸ exp_le_exp.2 (neg_nonpos.2 (he i j))
  choose y hy using h
  exact ⟨.of y, by ext; simp [hy]⟩

private theorem fg_box {e : Fin n → Fin n → ℤ} (he : ∀ i j, 0 ≤ e i j)
    (s : Fin n → Fin n → Prop) : (box O L e s).FG :=
  .of_le (T := LinearMap.range (Algebra.linearMap O L).mapMatrix)
    (Module.Finite.iff_fg.1 inferInstance) fun _ hz ↦ exists_map_eq_of_mem_box he hz

/-- The levels of the Iwahori order: the entries are integral, and those below the diagonal lie in
the maximal ideal. -/
private def lev (i j : Fin n) : ℤ := if j < i then 1 else 0

private theorem lev_nonneg (i j : Fin n) : 0 ≤ lev i j := by
  unfold lev
  split_ifs <;> simp

private theorem lev_self (i : Fin n) : lev i i = 0 := by simp [lev]

private theorem lev_add_lev {i j : Fin n} (h : i ≠ j) : lev i j + lev j i = 1 := by
  unfold lev
  split_ifs <;> omega

private theorem lev_le (i j l : Fin n) : lev i l ≤ lev i j + lev j l := by
  unfold lev
  split_ifs <;> omega

/-- The levels of the radical of the Iwahori order: moreover the diagonal entries lie in the maximal
ideal. -/
private def lev₁ (i j : Fin n) : ℤ := if j ≤ i then 1 else 0

private theorem lev₁_self (i : Fin n) : lev₁ i i = 1 := by simp [lev₁]

private theorem lev₁_of_ne {i j : Fin n} (h : i ≠ j) : lev₁ i j = lev i j := by
  unfold lev lev₁
  split_ifs <;> omega

private theorem lev_le_lev₁ (i j : Fin n) : lev i j ≤ lev₁ i j := by
  unfold lev lev₁
  split_ifs <;> omega

private theorem lev₁_le (i j l : Fin n) : lev₁ i l ≤ lev i j + lev₁ j l := by
  unfold lev lev₁
  split_ifs <;> omega

private theorem lev₁_le' (i j l : Fin n) : lev₁ i l ≤ lev₁ i j + lev j l := by
  unfold lev lev₁
  split_ifs <;> omega

private theorem valuation_algebraMap_le_iff {y : O} {k : ℕ} :
    v (algebraMap O L y) ≤ exp (-(k : ℤ)) ↔ y ∈ maximalIdeal O ^ k := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
  -- the ideal of `IsDiscreteValuationRing.maximalIdeal O` is `maximalIdeal O` by definition
  rfl

variable (O L n) in
/-- The Iwahori filtration, as a filtration of `GL_n(L)`. -/
private def iwahoriStep (r : ℕ) : Subgroup (GL (Fin n) L) :=
  (iwahoriFiltration n (maximalIdeal O) r).map (GeneralLinearGroup.map (algebraMap O L))

private theorem isIwahoriFiltration_iwahoriStep {α : Type*} [LinearOrder α] (ν : Fin n → α) :
    IsIwahoriFiltration (iwahoriStep O L n) (leviSubgroup ν L) (unitriangularSubgroup ν L)
      (unitriangularSubgroup (toDual ∘ ν) L) :=
  isIwahoriFiltration_map_iwahoriFiltration (IsFractionRing.injective O L)
    (ringJacobson_eq_maximalIdeal O).ge ν

/-- For `g` in the first step, or in the step `n`, `g - 1` lies in the corresponding lattice. -/
private theorem sub_one_mem_box {k : ℕ} {g : GL (Fin n) L} (hg : g ∈ iwahoriStep O L n (n * k)) :
    g.val - 1 ∈ box O L (fun i j ↦ k + lev i j) (fun _ _ ↦ True) := by
  obtain ⟨g, hg, rfl⟩ := hg
  intro i j
  have h : (GeneralLinearGroup.map (algebraMap O L) g).val - 1 =
      (g.val - 1).map (algebraMap O L) := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
    -- the matrix of `GeneralLinearGroup.map f g` is `g.val.map f` by definition
    rfl
  refine ⟨fun _ ↦ trivial, ?_⟩
  have := valuation_algebraMap_le_iff (L := L).2 (mem_iwahoriFiltration_mul_iff.1 hg i j)
  rw [h, Matrix.map_apply]
  convert this using 3
  unfold lev
  split_ifs <;> simp [*]

private theorem val_mem_box {g : GL (Fin n) L} (hg : g ∈ iwahoriStep O L n 0)
    {s : Fin n → Fin n → Prop} (hs : ∀ i j, g i j ≠ 0 → s i j) : g.val ∈ box O L lev s := by
  have h := sub_one_mem_box (k := 0) hg
  have h1 : (1 : Matrix (Fin n) (Fin n) L) ∈ box O L (fun i j ↦ (0 : ℕ) + lev i j)
      (fun _ _ ↦ True) := by
    intro i j
    obtain rfl | hij := eq_or_ne i j
    · simp [lev_self]
    · simp [hij]
  intro i j
  refine ⟨hs i j, ?_⟩
  simpa using (add_mem h h1 i j).2

/-- A matrix of the Iwahori order whose diagonal entries are units lies in the Iwahori subgroup. -/
private theorem exists_val_eq {s : Fin n → Fin n → Prop} {z : Matrix (Fin n) (Fin n) L}
    (hz : z ∈ box O L lev s) (hd : ∀ i, v (z i i) = 1) : ∃ g ∈ iwahoriStep O L n 0, g.val = z := by
  obtain ⟨y, rfl⟩ := exists_map_eq_of_mem_box lev_nonneg hz
  have hlow {i j : Fin n} (hij : j < i) : y i j ∈ maximalIdeal O := by
    have := (hz i j).2
    rw [Matrix.map_apply, lev, ite_eq_left hij] at this
    simpa using (valuation_algebraMap_le_iff (k := 1)).1 this
  have hdet : IsUnit y.det := by
    refine isUnit_det_of_isUpperTriangular_map (f := residue O) (fun i j hij ↦ ?_) fun i ↦ ?_
    · exact (residue_eq_zero_iff _).2 (hlow hij)
    · refine IsUnit.map _ ?_
      exact (IsDiscreteValuationRing.integers_valuation_maximalIdeal
        L).isUnit_iff_valuation_eq_one.2 (hd i)
  refine ⟨GeneralLinearGroup.map (algebraMap O L) (GeneralLinearGroup.mk'' y hdet),
    ⟨_, ?_, rfl⟩, ?_⟩
  · rw [SetLike.mem_coe, iwahoriFiltration_zero, mem_upperTriangularCongruenceSubgroup_iff]
    exact fun i j hij ↦ hlow hij
  · ext; simp

/-- Conjugation by a monomial matrix. -/
private theorem conj_apply (d : Fin n → Lˣ) (τ : Equiv.Perm (Fin n))
    (z : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
    ((GeneralLinearGroup.diagonal d * permutationGL τ).val * z *
      (GeneralLinearGroup.diagonal d * permutationGL τ)⁻¹.val) (τ i) (τ j) =
      d (τ i) * z i j * (d (τ j))⁻¹.val := by
  have h : (GeneralLinearGroup.diagonal d * permutationGL τ).val * z *
      (GeneralLinearGroup.diagonal d * permutationGL τ)⁻¹.val =
      (GeneralLinearGroup.diagonal d).val *
        ((permutationGL τ : GL (Fin n) L).val * z * (permutationGL τ : GL (Fin n) L)⁻¹.val) *
          (GeneralLinearGroup.diagonal d)⁻¹.val := by
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  rw [h, coe_diagGL_mul_mul_inv_apply]
  congr 2
  rw [← map_inv, permutationGL_coe, permutationGL_coe, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp [Equiv.Perm.inv_def]

variable {u : Lˣ} {c : Fin n → ℤ} {τ : Equiv.Perm (Fin n)}

variable (u c τ) in
/-- The monomial matrix with entry `u ^ c (τ i)` at `(τ i, i)`. -/
private def monomial : GL (Fin n) L :=
  GeneralLinearGroup.diagonal (fun i ↦ u ^ c i) * permutationGL τ

private theorem valuation_conj_apply (hu : v u.val = exp (-1)) (z : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) : v (((monomial u c τ).val * z * (monomial u c τ)⁻¹.val) (τ i) (τ j)) =
      exp (-(c (τ i) - c (τ j))) * v (z i j) := by
  have h (k : ℤ) : v ((u ^ k : Lˣ) : L) = exp (-k) := by
    rw [Units.val_zpow_eq_zpow_val]
    exact Valuation.map_zpow_of_eq_exp_neg_one _ hu k
  rw [monomial, conj_apply, ← _root_.zpow_neg, map_mul, map_mul, h, h, mul_right_comm, ← exp_add]
  congr 2
  ring

private theorem conj_mem_box (hu : v u.val = exp (-1)) {e e' : Fin n → Fin n → ℤ}
    {s s' : Fin n → Fin n → Prop}
    (h : ∀ i j, s i j → s' (τ i) (τ j) ∧ e' (τ i) (τ j) ≤ e i j + c (τ i) - c (τ j))
    {z : Matrix (Fin n) (Fin n) L} (hz : z ∈ box O L e s) :
    (monomial u c τ).val * z * (monomial u c τ)⁻¹.val ∈ box O L e' s' := by
  intro i j
  obtain ⟨i, rfl⟩ := τ.surjective i
  obtain ⟨j, rfl⟩ := τ.surjective j
  by_cases h0 : z i j = 0
  · rw [monomial, conj_apply]
    simp [h0]
  · obtain ⟨h₁, h₂⟩ := h i j ((hz i j).1 h0)
    refine ⟨fun _ ↦ h₁, ?_⟩
    rw [valuation_conj_apply hu]
    refine (mul_le_mul_right (hz i j).2 _).trans ?_
    rw [← exp_add, exp_le_exp]
    omega

private theorem exists_conj_eq (hu : v u.val = exp (-1)) {e e' : Fin n → Fin n → ℤ}
    {s s' : Fin n → Fin n → Prop}
    (h : ∀ i j, s' (τ i) (τ j) → s i j ∧ e i j + c (τ i) - c (τ j) ≤ e' (τ i) (τ j))
    {y : Matrix (Fin n) (Fin n) L} (hy : y ∈ box O L e' s') :
    ∃ z ∈ box O L e s, (monomial u c τ).val * z * (monomial u c τ)⁻¹.val = y := by
  have hz : (monomial u c τ).val * ((monomial u c τ)⁻¹.val * y * (monomial u c τ).val) *
      (monomial u c τ)⁻¹.val = y := by
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
  refine ⟨_, fun i j ↦ ?_, hz⟩
  have h₁ := hy (τ i) (τ j)
  set z := (monomial u c τ)⁻¹.val * y * (monomial u c τ).val
  rw [← hz, valuation_conj_apply hu, monomial, conj_apply] at h₁
  by_cases h0 : z i j = 0
  · simp [h0]
  · obtain ⟨h₂, h₃⟩ := h i j (h₁.1 (by simp [h0]))
    refine ⟨fun _ ↦ h₂, ?_⟩
    rw [← mul_le_mul_iff_right₀ (exp_pos (a := -(c (τ i) - c (τ j))))]
    refine h₁.2.trans ?_
    rw [← exp_add, exp_le_exp]
    omega

/-- The support condition and the lattice for the elements of the Levi subgroup. -/
private theorem val_mem_box_levi {α : Type*} {ν : Fin n → α} {g : GL (Fin n) L}
    (hg : g ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0) :
    g.val ∈ box O L lev fun i j ↦ ν i = ν j :=
  val_mem_box hg.2 fun i j h ↦ not_not.1 fun h' ↦ h ((mem_leviSubgroup ν).1 hg.1 i j h')

private theorem val_mem_box_unitriangular {α : Type*} [LinearOrder α] {ν : Fin n → α}
    {g : GL (Fin n) L} (hg : g ∈ unitriangularSubgroup ν L ⊓ iwahoriStep O L n 0) :
    g.val ∈ box O L lev fun i j ↦ ν i ≤ ν j :=
  val_mem_box hg.2 fun _ _ h ↦ not_lt.1 fun h' ↦
    h (((mem_unitriangularSubgroup ν).1 hg.1).blockTriangular h')

private theorem val_mem_box_levi_mono {α : Type*} [LinearOrder α] {ν : Fin n → α}
    {g : GL (Fin n) L} (hg : g ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0) :
    g.val ∈ box O L lev fun i j ↦ ν i ≤ ν j :=
  box_mono (fun _ _ h ↦ ⟨h.le, le_rfl⟩) (val_mem_box_levi hg)

private theorem one_mem_box {r : Fin n → Fin n → Prop} (hr : ∀ i, r i i) :
    (1 : GL (Fin n) L).val ∈ box O L lev r :=
  val_mem_box (one_mem _) fun i j h ↦ by
    obtain rfl | hij := eq_or_ne i j
    · exact hr i
    · simp [hij] at h

/-- Division by the uniformizer. -/
private theorem exists_smul_eq {e : Fin n → Fin n → ℤ} {s : Fin n → Fin n → Prop} {π : O}
    (hπ : Irreducible π) {z : Matrix (Fin n) (Fin n) L}
    (hz : z ∈ box O L (fun i j ↦ 1 + e i j) s) : ∃ y ∈ box O L e s, z = π • y := by
  have hπ₀ : algebraMap O L π ≠ 0 := by simpa using hπ.ne_zero
  refine ⟨(algebraMap O L π)⁻¹ • z,
    fun i j ↦ ⟨fun h ↦ (hz i j).1 fun h' ↦ h (by simp [h']), ?_⟩, ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ, ← exp_neg]
    refine (mul_le_mul_right (hz i j).2 _).trans ?_
    rw [← exp_add, exp_le_exp]
    beta_reduce
    omega
  · rw [← algebraMap_smul L π, smul_inv_smul₀ hπ₀]

/-- A matrix is the sum of its block upper triangular part and the part strictly below. -/
private theorem exists_add_eq {α : Type*} [LinearOrder α] (ν : Fin n → α)
    {e : Fin n → Fin n → ℤ} {y : Matrix (Fin n) (Fin n) L} (hy : y ∈ box O L e fun _ _ ↦ True) :
    ∃ y₁ ∈ box O L e fun i j ↦ ν i ≤ ν j, ∃ y₂ ∈ box O L e fun i j ↦ ν j < ν i, y₁ + y₂ = y := by
  refine ⟨.of fun i j ↦ if ν i ≤ ν j then y i j else 0, fun i j ↦ ?_,
    .of fun i j ↦ if ν i ≤ ν j then 0 else y i j, fun i j ↦ ?_, ?_⟩
  · by_cases h : ν i ≤ ν j
    · simpa [h] using (hy i j).2
    · simp [h]
  · by_cases h : ν i ≤ ν j
    · simp [h]
    · simpa [h, not_le.1 h] using (hy i j).2
  · ext i j
    simp only [Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp

/-! ### Lang's theorem -/

variable {p f : ℕ} {φ : O →+* O} {π : O} {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)

include hσ hφπ hπ in
private theorem map_mem_box_iff {e : Fin n → Fin n → ℤ} {s : Fin n → Fin n → Prop}
    {z : Matrix (Fin n) (Fin n) L} : z.map σ ∈ box O L e s ↔ z ∈ box O L e s := by
  simp only [mem_box, Matrix.map_apply, ne_eq, map_eq_zero,
    IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ : Irreducible (φ π))]

include hφπ hπ in
private theorem twist_mem_box (hu : v u.val = exp (-1)) {e : Fin n → Fin n → ℤ}
    {r s : Fin n → Fin n → Prop}
    (hτ : ∀ i j, s i j → s (τ i) (τ j) ∧ e (τ i) (τ j) ≤ e i j + c (τ i) - c (τ j))
    (hl : ∀ i j l, r i j → s j l → s i l ∧ e i l ≤ lev i j + e j l)
    (hr : ∀ i j l, s i j → r j l → s i l ∧ e i l ≤ e i j + lev j l)
    {x : Matrix (Fin n) (Fin n) L} (hx : x ∈ box O L lev r) {a : GL (Fin n) L}
    (ha : a.val ∈ box O L lev r) (ha' : a⁻¹.val ∈ box O L lev r)
    {z : Matrix (Fin n) (Fin n) L} (hz : z ∈ box O L e s) :
    twist hσ x (a * monomial u c τ) z ∈ box O L e s := by
  have h := mul_mem_box hl hx (mul_mem_box hr (mul_mem_box hl ha
    (conj_mem_box (e' := e) (s' := s) hu hτ ((map_mem_box_iff hσ hπ hφπ).2 hz))) ha')
  rw [twist_apply, _root_.mul_inv_rev]
  simpa only [Units.val_mul, mul_assoc] using h

include hφπ hπ in
private theorem exists_twist_eq (hu : v u.val = exp (-1)) (hσ' : Surjective σ)
    {e : Fin n → Fin n → ℤ} {r s : Fin n → Fin n → Prop}
    (hτ : ∀ i j, s (τ i) (τ j) → s i j ∧ e i j + c (τ i) - c (τ j) ≤ e (τ i) (τ j))
    (hl : ∀ i j l, r i j → s j l → s i l ∧ e i l ≤ lev i j + e j l)
    (hr : ∀ i j l, s i j → r j l → s i l ∧ e i l ≤ e i j + lev j l)
    {x a : GL (Fin n) L} (hx : x⁻¹.val ∈ box O L lev r)
    (ha : a.val ∈ box O L lev r) (ha' : a⁻¹.val ∈ box O L lev r)
    {y : Matrix (Fin n) (Fin n) L} (hy : y ∈ box O L e s) :
    ∃ z ∈ box O L e s, twist hσ x.val (a * monomial u c τ) z = y := by
  obtain ⟨z, hz, h⟩ := exists_conj_eq (e := e) (s := s) hu hτ
    (mul_mem_box hr (mul_mem_box hl ha' (mul_mem_box hl hx hy)) ha)
  obtain ⟨z, rfl⟩ : ∃ z' : Matrix (Fin n) (Fin n) L, z'.map σ = z :=
    ⟨z.map (surjInv hσ'), by ext; simp [surjInv_eq hσ']⟩
  refine ⟨z, (map_mem_box_iff hσ hπ hφπ).1 hz, ?_⟩
  rw [twist_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  calc _ = x.val * (a.val * ((monomial u c τ).val * z.map σ * (monomial u c τ)⁻¹.val) *
        a⁻¹.val) := by simp only [mul_assoc]
    _ = y := by
      rw [h]
      simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]

/-- **Lang's theorem on a unipotent radical**, from the additive statement for its Lie algebra. -/
private theorem langSurjOn_unitriangular {β : Type*} [LinearOrder β] (μ : Fin n → β)
    {K : Subgroup (GL (Fin n) L)} {m : GL (Fin n) L}
    (h : ∀ x ∈ unitriangularSubgroup μ L ⊓ iwahoriStep O L n 0, ∀ a ∈ K,
      Set.SurjOn (fun z ↦ twist hσ x.val (a * m) z - z)
        (box O L lev fun i j ↦ μ i < μ j) (box O L lev fun i j ↦ μ i < μ j)) :
    LangSurjOn (GeneralLinearGroup.map σ) {t | ∃ a ∈ K, t = a * m}
      (unitriangularSubgroup μ L ⊓ iwahoriStep O L n 0) := by
  refine langSurjOn_iff.2 ?_
  rintro _ ⟨a, ha, rfl⟩ x hx
  have hx1 (i j) (hij : ¬ μ i < μ j) : x.val i j = (1 : Matrix (Fin n) (Fin n) L) i j :=
    blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup μ).1 hx.1) i j (not_lt.1 hij)
  have hmem : 1 - x.val ∈ box O L lev fun i j ↦ μ i < μ j := by
    intro i j
    by_cases hij : μ i < μ j
    · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_apply_ne μ hij.ne), zero_sub,
        Valuation.map_neg]
      exact ⟨fun _ ↦ hij, (val_mem_box hx.2 (s := fun _ _ ↦ True) (by simp) i j).2⟩
    · simp [Matrix.sub_apply, hx1 i j hij]
  obtain ⟨z, hz, hxz⟩ := h x hx a ha hmem
  have hz0 (i j) (hij : ¬ μ i < μ j) : z i j = 0 := not_not.1 fun h ↦ hij ((hz i j).1 h)
  have h1z : 1 + z ∈ box O L lev fun _ _ ↦ True := by
    refine add_mem (fun i j ↦ ⟨fun _ ↦ trivial, ?_⟩) (box_mono (fun _ _ _ ↦ ⟨trivial, le_rfl⟩) hz)
    obtain rfl | hij := eq_or_ne i j
    · simp [lev_self]
    · simp [hij]
  obtain ⟨g, hg, hgz⟩ := exists_val_eq h1z fun i ↦ by simp [hz0 i i (lt_irrefl _)]
  refine ⟨g, ⟨(mem_unitriangularSubgroup μ).2 (blockUnitriangular_iff_forall_le.2 fun i j hij ↦ ?_),
    hg⟩, twistedConjugate_eq_of_twist_eq hσ ?_⟩
  · simp [hgz, hz0 i j hij.not_gt]
  · have h1 : twist hσ x.val (a * m) 1 = x.val := by
      rw [twist_apply, Matrix.map_one _ (map_zero σ) (map_one σ), mul_one, Units.mul_inv, mul_one]
    rw [hgz, map_add, h1, eq_add_of_sub_eq hxz]
    abel

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O L] in
private theorem twist_diagonal_apply_self (a : Matrix (Fin n) (Fin n) L) (t : Fin n → L)
    (i : Fin n) : twist hσ a (monomial u c τ) (.diagonal t) (τ i) (τ i) =
      a (τ i) (τ i) * σ (t i) := by
  rw [twist_apply, Matrix.mul_apply, Finset.sum_eq_single (τ i), monomial, conj_apply]
  · rw [Matrix.map_apply, Matrix.diagonal_apply_eq, mul_right_comm (Units.val _), Units.mul_inv,
      one_mul]
  · intro j _ hj
    obtain ⟨j, rfl⟩ := τ.surjective j
    rw [monomial, conj_apply]
    simp [τ.injective.ne_iff.1 hj]
  · simp

include hφπ hπ in
/-- The semilinear map of the Levi subgroup preserves the block diagonal matrices of the Iwahori
order and of its radical. -/
private theorem twist_mem_box_levi {α : Type*} {ν : Fin n → α} (hu : v u.val = exp (-1))
    (hν : ∀ i j, ν (τ i) = ν (τ j) ↔ ν i = ν j)
    (hc : ∀ i j, ν i = ν j → lev (τ i) (τ j) ≤ lev i j + c (τ i) - c (τ j))
    {a : GL (Fin n) L} (ha : a ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0)
    {e : Fin n → Fin n → ℤ} (he : ∀ i j, i ≠ j → e i j = lev i j) (he' : ∀ i j, e i i = e j j)
    (hl : ∀ i j l, e i l ≤ lev i j + e j l) (hr : ∀ i j l, e i l ≤ e i j + lev j l)
    {z : Matrix (Fin n) (Fin n) L} (hz : z ∈ box O L e fun i j ↦ ν i = ν j) :
    twist hσ a.val (monomial u c τ) z ∈ box O L e fun i j ↦ ν i = ν j := by
  have h1 := val_mem_box_levi (O := O) (L := L) (one_mem (leviSubgroup ν L ⊓ iwahoriStep O L n 0))
  have := twist_mem_box hσ hπ hφπ (τ := τ) (c := c) hu (fun i j hij ↦ ⟨(hν i j).2 hij, ?_⟩)
    (fun i j l h h' ↦ ⟨h.trans h', hl i j l⟩) (fun i j l h h' ↦ ⟨h.trans h', hr i j l⟩)
    (val_mem_box_levi ha) (a := 1) h1 (by rwa [inv_one]) hz
  · rwa [one_mul] at this
  · obtain rfl | h := eq_or_ne i j
    · rw [he' (τ i) i]
      omega
    · rw [he _ _ h, he _ _ (τ.injective.ne h)]
      exact hc i j hij

variable [Fact p.Prime] [IsAlgClosed (ResidueField O)]

include hσ hf hφ in
/-- An approximate solution on the torus: for `a` in the Iwahori subgroup there are units `t i` of
`O` with `t (τ i) ≡ a (τ i) (τ i) * σ (t i)` modulo the maximal ideal. -/
private theorem exists_diagonal_approx (τ : Equiv.Perm (Fin n)) {a : GL (Fin n) L}
    (ha : a ∈ iwahoriStep O L n 0) :
    ∃ t : Fin n → L, (∀ i, v (t i) = 1) ∧
      ∀ i, v (t (τ i) - a (τ i) (τ i) * σ (t i)) ≤ exp (-1) := by
  obtain ⟨a, ha, rfl⟩ := ha
  rw [SetLike.mem_coe, iwahoriFiltration_zero] at ha
  choose d hd using isUnit_diag_of_mem_upperTriangularCongruenceSubgroup
    (ringJacobson_eq_maximalIdeal O).ge ha
  -- Lang's theorem for the torus over the residue field, twisted by the permutation `τ`
  obtain ⟨t₀, ht₀⟩ := MonoidHom.surjective_commutatorMap_powMonoidHom_comp_arrowCongr τ
    (Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt)
    fun i ↦ Units.map (residue O : O →* ResidueField O) (d i)
  have ht₀ (i) : (t₀ (τ i) : ResidueField O) = residue O (d (τ i)) * t₀ i ^ p ^ f := by
    have h := congrFun ht₀ (τ i)
    rw [MonoidHom.commutatorMap_apply, Pi.div_apply, div_eq_iff_eq_mul] at h
    simpa using congrArg Units.val h
  choose t ht using fun i ↦ residue_surjective (t₀ i).val
  refine ⟨fun i ↦ algebraMap O L (t i), fun i ↦ ?_, fun i ↦ ?_⟩
  · refine (IsDiscreteValuationRing.integers_valuation_maximalIdeal L).isUnit_iff_valuation_eq_one.1
      ((residue_ne_zero_iff_isUnit _).1 ?_)
    rw [ht]
    exact (t₀ i).ne_zero
  · rw [GeneralLinearGroup.map_apply, ← hd, hσ, ← map_mul, ← map_sub]
    refine valuation_algebraMap_le_iff (k := 1).2 ?_
    rw [pow_one, ← residue_eq_zero_iff, map_sub, map_mul, hφ, ht, ht, sub_eq_zero, ht₀]

variable [CharP (ResidueField O) p] [IsAdicComplete (maximalIdeal O) O]

include hσ hφ hπ hφπ in
private theorem bijective_of_lift : Bijective φ := by
  refine ⟨fun x y h ↦ ?_, IsLocalRing.surjective_of_residue_eq_pow hφ hπ.maximalIdeal_eq hφπ⟩
  refine IsFractionRing.injective O L (σ.injective ?_)
  rw [hσ, hσ, h]

include hf hφ in
private theorem surjOn_of_mapsTo {e : Fin n → Fin n → ℤ} (he : ∀ i j, 0 ≤ e i j)
    {s : Fin n → Fin n → Prop} {Ψ : Matrix (Fin n) (Fin n) L →ₛₗ[φ] Matrix (Fin n) (Fin n) L}
    (h : ∀ z ∈ box O L e s, Ψ z ∈ box O L e s) :
    Set.SurjOn (fun z ↦ Ψ z - z) (box O L e s) (box O L e s) := by
  have : Module.Finite O (box O L e s) := .iff_fg.2 (fg_box he s)
  have : IsAdicComplete (maximalIdeal O) (box O L e s) := .of_finite _ _
  exact Ψ.surjOn_sub_id_of_mapsTo (IsNoetherian.noetherian _) hf hφ (fg_box he s) h

include hσ hf hφ hπ hφπ in
private theorem surjOn_of_subset_image {e : Fin n → Fin n → ℤ} (he : ∀ i j, 0 ≤ e i j)
    {s : Fin n → Fin n → Prop} {Ψ : Matrix (Fin n) (Fin n) L →ₛₗ[φ] Matrix (Fin n) (Fin n) L}
    (hΨ : Injective Ψ) (h : ∀ y ∈ box O L e s, ∃ z ∈ box O L e s, Ψ z = y) :
    Set.SurjOn (fun z ↦ Ψ z - z) (box O L e s) (box O L e s) := by
  have : Module.Finite O (box O L e s) := .iff_fg.2 (fg_box he s)
  have : IsAdicComplete (maximalIdeal O) (box O L e s) := .of_finite _ _
  exact LinearMap.surjOn_sub_id_of_subset_image (IsNoetherian.noetherian _) hf hφ
    (bijective_of_lift hσ hφ hπ hφπ) hΨ (fg_box he s) h

include hf hφ hφπ hπ in
/-- **Lang's theorem on the Levi subgroup**: an approximate solution on the torus is corrected by an
additive equation. -/
private theorem exists_twist_eq_self {α : Type*} {ν : Fin n → α} (hu : v u.val = exp (-1))
    (hν : ∀ i j, ν (τ i) = ν (τ j) ↔ ν i = ν j)
    (hc : ∀ i j, ν i = ν j → lev (τ i) (τ j) ≤ lev i j + c (τ i) - c (τ j))
    {a : GL (Fin n) L} (ha : a ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0) :
    ∃ g ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0,
      twist hσ a.val (monomial u c τ) g.val = g.val := by
  obtain ⟨t, ht, hta⟩ := exists_diagonal_approx hσ hf hφ τ ha.2
  have hw : .diagonal t ∈ box O L lev fun i j ↦ ν i = ν j := by
    intro i j
    obtain rfl | hij := eq_or_ne i j
    · simp [lev_self, ht]
    · simp [hij]
  -- the error of the approximate solution lies in the radical
  have herr : .diagonal t - twist hσ a.val (monomial u c τ) (.diagonal t) ∈
      box O L lev₁ fun i j ↦ ν i = ν j := by
    have h := sub_mem hw (twist_mem_box_levi hσ hπ hφπ hu hν hc ha (fun _ _ _ ↦ rfl)
      (by simp [lev_self]) lev_le lev_le hw)
    intro i j
    refine ⟨(h i j).1, ?_⟩
    obtain rfl | hij := eq_or_ne i j
    · obtain ⟨i, rfl⟩ := τ.surjective i
      rw [Matrix.sub_apply, twist_diagonal_apply_self, lev₁_self, Matrix.diagonal_apply_eq]
      exact hta i
    · exact (lev₁_of_ne hij).symm ▸ (h i j).2
  obtain ⟨z, hz, hwz⟩ := surjOn_of_mapsTo hf hφ
    (fun i j ↦ (lev_nonneg i j).trans (lev_le_lev₁ i j))
    (fun _ ↦ twist_mem_box_levi hσ hπ hφπ hu hν hc ha (fun _ _ ↦ lev₁_of_ne)
      (by simp [lev₁_self]) lev₁_le lev₁_le') herr
  have hwz' : .diagonal t + z ∈ box O L lev fun i j ↦ ν i = ν j :=
    add_mem hw (box_mono (fun i j h ↦ ⟨h, lev_le_lev₁ i j⟩) hz)
  obtain ⟨g, hg, hgz⟩ := exists_val_eq hwz' fun i ↦ by
    have := (hz i i).2
    rw [lev₁_self] at this
    rw [Matrix.add_apply, Matrix.diagonal_apply_eq, Valuation.map_add_eq_of_lt_left, ht]
    rw [ht]
    exact this.trans_lt (by rw [← exp_zero, exp_lt_exp]; simp)
  refine ⟨g, ⟨(mem_leviSubgroup ν).2 fun i j hij ↦ ?_, hg⟩, ?_⟩
  · rw [hgz]
    exact not_not.1 fun h ↦ hij ((hwz' i j).1 h)
  · rw [hgz, map_add, eq_add_of_sub_eq hwz]
    abel

/-- The conditions on the levels for the matrices with support above, on or below the blocks. -/
private theorem lev_ge {α : Type*} [LinearOrder α] {ν : Fin n → α}
    (hc : ∀ i j, ν i ≤ ν j → lev (τ i) (τ j) ≤ lev i j + c (τ i) - c (τ j)) {i j : Fin n}
    (hij : ν j ≤ ν i) : lev i j + c (τ i) - c (τ j) ≤ lev (τ i) (τ j) := by
  obtain rfl | h := eq_or_ne i j
  · simp [lev_self]
  · have h₁ := hc j i hij
    have h₂ := lev_add_lev h
    have h₃ := lev_add_lev (τ.injective.ne h)
    omega

include hφπ hπ in
private theorem surjOn_le (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
    {α : Type*} [LinearOrder α] {ν : Fin n → α} (hu : v u.val = exp (-1))
    (hc : ∀ i j, ν i ≤ ν j → lev (τ i) (τ j) ≤ lev i j + c (τ i) - c (τ j)) (k : ℕ)
    {r s : Fin n → Fin n → Prop} (hsν : ∀ i j, s i j → ν i ≤ ν j)
    (hs : ∀ i j, s i j → s (τ i) (τ j)) (hl : ∀ i j l, r i j → s j l → s i l)
    (hr : ∀ i j l, s i j → r j l → s i l)
    {x : Matrix (Fin n) (Fin n) L} (hx : x ∈ box O L lev r) {a : GL (Fin n) L}
    (ha : a.val ∈ box O L lev r) (ha' : a⁻¹.val ∈ box O L lev r) :
    Set.SurjOn (fun z ↦ twist hσ x (a * monomial u c τ) z - z)
      (box O L (fun i j ↦ k + lev i j) s) (box O L (fun i j ↦ k + lev i j) s) := by
  refine surjOn_of_mapsTo hf hφ (fun i j ↦ by have := lev_nonneg i j; omega) fun z hz ↦
    twist_mem_box hσ hπ hφπ hu (fun i j h ↦ ⟨hs i j h, ?_⟩) (fun i j l h h' ↦ ⟨hl i j l h h', ?_⟩)
      (fun i j l h h' ↦ ⟨hr i j l h h', ?_⟩) hx ha ha' hz
  · have := hc i j (hsν i j h)
    omega
  all_goals
    have := lev_le i j l
    omega

include hf hφ hφπ hπ in
private theorem surjOn_ge {α : Type*} [LinearOrder α] {ν : Fin n → α} (hu : v u.val = exp (-1))
    (hc : ∀ i j, ν i ≤ ν j → lev (τ i) (τ j) ≤ lev i j + c (τ i) - c (τ j)) (k : ℕ)
    {r s : Fin n → Fin n → Prop} (hsν : ∀ i j, s i j → ν j ≤ ν i)
    (hs : ∀ i j, s (τ i) (τ j) → s i j) (hl : ∀ i j l, r i j → s j l → s i l)
    (hr : ∀ i j l, s i j → r j l → s i l) {x a : GL (Fin n) L} (hx : x⁻¹.val ∈ box O L lev r)
    (ha : a.val ∈ box O L lev r) (ha' : a⁻¹.val ∈ box O L lev r) :
    Set.SurjOn (fun z ↦ twist hσ x.val (a * monomial u c τ) z - z)
      (box O L (fun i j ↦ k + lev i j) s) (box O L (fun i j ↦ k + lev i j) s) := by
  refine surjOn_of_subset_image hσ hf hφ hπ hφπ (fun i j ↦ by have := lev_nonneg i j; omega)
    (twist_injective hσ x.isUnit _) fun y hy ↦
      exists_twist_eq hσ hπ hφπ hu
        (IsDiscreteValuationRing.bijective_of_residue_eq_pow hσ hφ hπ hφπ).2
        (fun i j h ↦ ⟨hs i j h, ?_⟩) (fun i j l h h' ↦ ⟨hl i j l h h', ?_⟩)
          (fun i j l h h' ↦ ⟨hr i j l h h', ?_⟩) hx ha ha' hy
  · have := lev_ge hc (hsν i j (hs i j h))
    omega
  all_goals
    have := lev_le i j l
    omega

include hf hφ hφπ hπ in
/-- The additive equation for conjugation by the monomial matrix itself, on the whole congruence
lattice, splits into the block upper triangular part and the part strictly below. -/
private theorem surjOn_top {α : Type*} [LinearOrder α] {ν : Fin n → α}
    (hu : v u.val = exp (-1)) (hν : ∀ i j, ν (τ i) ≤ ν (τ j) ↔ ν i ≤ ν j)
    (hc : ∀ i j, ν i ≤ ν j → lev (τ i) (τ j) ≤ lev i j + c (τ i) - c (τ j)) (k : ℕ)
    {Λ : Submodule O (Matrix (Fin n) (Fin n) L)}
    (hΛ : Λ = box O L (fun i j ↦ k + lev i j) fun _ _ ↦ True) :
    Set.SurjOn (fun z ↦ twist hσ 1 (monomial u c τ) z - z) Λ Λ := by
  have h1 : (1 : GL (Fin n) L).val ∈ box O L lev (· = ·) := one_mem_box fun _ ↦ rfl
  have h1' : (1 : GL (Fin n) L)⁻¹.val ∈ box O L lev (· = ·) := by rwa [inv_one]
  have hle := surjOn_le (x := 1) (a := 1) hσ hπ hφπ hf hφ hu hc k (r := (· = ·))
    (s := fun i j ↦ ν i ≤ ν j) (fun _ _ ↦ id) (fun i j ↦ (hν i j).2) (by simp +contextual)
    (by simp +contextual) h1 h1 h1'
  have hgt := surjOn_ge (x := 1) (a := 1) hσ hf hφ hπ hφπ hu hc k (r := (· = ·))
    (s := fun i j ↦ ν j < ν i) (fun _ _ ↦ le_of_lt)
    (fun i j h ↦ not_le.1 fun h' ↦ h.not_ge ((hν i j).2 h')) (by simp +contextual)
    (by simp +contextual) h1' h1 h1'
  rw [one_mul] at hle hgt
  subst hΛ
  intro y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := exists_add_eq ν hy
  obtain ⟨z₁, hz₁, h₁⟩ := hle hy₁
  obtain ⟨z₂, hz₂, h₂⟩ := hgt hy₂
  refine ⟨z₁ + z₂, add_mem (box_mono (fun _ _ _ ↦ ⟨trivial, le_rfl⟩) hz₁)
    (box_mono (fun _ _ _ ↦ ⟨trivial, le_rfl⟩) hz₂), ?_⟩
  beta_reduce at h₁ h₂ ⊢
  rw [map_add, add_sub_add_comm, h₁]
  exact congrArg _ h₂

include hf hφ hφπ hπ in
/-- **Lang's theorem deep in the filtration**: for an element of the principal congruence subgroup
the equation is a small perturbation of the one for the identity, and all three parts are treated at
the same time. -/
private theorem exists_twist_eq_self_of_mem {α : Type*} [LinearOrder α] {ν : Fin n → α}
    (hu : v u.val = exp (-1)) (hν : ∀ i j, ν (τ i) ≤ ν (τ j) ↔ ν i ≤ ν j)
    (hc : ∀ i j, ν i ≤ ν j → lev (τ i) (τ j) ≤ lev i j + c (τ i) - c (τ j))
    {g₀ : GL (Fin n) L} (hg₀ : g₀ ∈ iwahoriStep O L n (n * 1)) :
    ∃ g ∈ iwahoriStep O L n 0, twist hσ g₀.val (monomial u c τ) g.val = g.val := by
  have hg₁ := sub_one_mem_box hg₀
  obtain ⟨z, hz, hgz⟩ := LinearMap.surjOn_add_sub_id_of_surjOn_sub_id hπ.maximalIdeal_eq hφπ _
    (fg_box (fun i j ↦ by have := lev_nonneg i j; omega) _)
    (surjOn_top hσ hf hφ hπ hφπ hu hν hc 1 rfl) (LinearMap.mulLeft O (g₀.val - 1))
    (fun z hz ↦ exists_smul_eq hπ
      (mul_mem_box (fun i j l _ _ ↦ ⟨trivial, by have := lev_le i j l; omega⟩) hg₁ hz))
    (neg_mem hg₁)
  have h1z : 1 + z ∈ box O L lev fun _ _ ↦ True := add_mem (one_mem_box fun _ ↦ trivial)
    (box_mono (fun i j _ ↦ ⟨trivial, by omega⟩) hz)
  obtain ⟨g, hg, h⟩ := exists_val_eq h1z fun i ↦ by
    have := (hz i i).2
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    refine Valuation.map_one_add_of_lt _ (this.trans_lt ?_)
    rw [← exp_zero, exp_lt_exp]
    simp [lev_self]
  refine ⟨g, hg, ?_⟩
  beta_reduce at hgz
  rw [LinearMap.mulLeft_apply] at hgz
  have hmul (y) : twist hσ g₀.val (monomial u c τ) y =
      g₀.val * twist hσ 1 (monomial u c τ) y := by rw [twist_apply, twist_apply, one_mul]
  have h1 : twist hσ 1 (monomial u c τ) 1 = 1 := by
    rw [twist_apply, Matrix.map_one _ (map_zero σ) (map_one σ), mul_one, Units.mul_inv, mul_one]
  rw [h, hmul, map_add, h1, mul_add, mul_one]
  have hgz : g₀.val * twist hσ 1 (monomial u c τ) z = z - (g₀.val - 1) := by
    rw [sub_mul, one_mul, add_sub_cancel, sub_eq_iff_eq_add] at hgz
    rw [hgz]
    abel
  rw [hgz]
  abel

include hσ hf hφ hφπ hπ in
/-- The main theorem, for the Iwahori subgroup as the first step of its filtration. -/
private theorem exists_twistedConjugate_monomial_eq {α : Type*} [LinearOrder α] {ν : Fin n → α}
    (hu : v u.val = exp (-1)) (hν : ∀ i j, ν (τ i) ≤ ν (τ j) ↔ ν i ≤ ν j)
    (hc : ∀ i j, ν i ≤ ν j → lev (τ i) (τ j) ≤ lev i j + c (τ i) - c (τ j))
    {x : GL (Fin n) L} (hx : x ∈ iwahoriStep O L n 0) :
    ∃ g ∈ iwahoriStep O L n 0,
      (GeneralLinearGroup.map σ).twistedConjugate (x * monomial u c τ) g = monomial u c τ := by
  have hF := isIwahoriFiltration_iwahoriStep (O := O) (L := L) ν
  -- Lang's theorem on the two unipotent radicals
  have hU := langSurjOn_unitriangular hσ ν (K := leviSubgroup ν L ⊓ iwahoriStep O L n 0)
    (m := monomial u c τ) fun y hy a ha ↦ by
      simpa using surjOn_le hσ hπ hφπ hf hφ hu hc 0 (r := fun i j ↦ ν i ≤ ν j) (fun _ _ ↦ le_of_lt)
        (fun i j h ↦ not_le.1 fun h' ↦ h.not_ge ((hν j i).1 h')) (fun _ _ _ ↦ lt_of_le_of_lt)
        (fun _ _ _ ↦ lt_of_lt_of_le) (val_mem_box_unitriangular hy) (val_mem_box_levi_mono ha)
        (val_mem_box_levi_mono (inv_mem ha))
  have hV := langSurjOn_unitriangular hσ (toDual ∘ ν) (K := leviSubgroup ν L ⊓ iwahoriStep O L n 0)
    (m := monomial u c τ) fun y hy a ha ↦ by
      simpa using surjOn_ge hσ hf hφ hπ hφπ hu hc 0 (r := fun i j ↦ ν j ≤ ν i)
        (s := fun i j ↦ ν j < ν i) (fun _ _ ↦ le_of_lt)
        (fun i j h ↦ not_le.1 fun h' ↦ h.not_ge ((hν i j).2 h')) (fun _ _ _ h h' ↦ h'.trans_le h)
        (fun _ _ _ h h' ↦ h'.trans_lt h) (val_mem_box_unitriangular (inv_mem hy))
        (box_mono (fun _ _ h ↦ ⟨h.ge, le_rfl⟩) (val_mem_box_levi ha))
        (box_mono (fun _ _ h ↦ ⟨h.ge, le_rfl⟩) (val_mem_box_levi (inv_mem ha)))
  have hT : ∀ b ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0,
      ∀ t ∈ {t | ∃ a ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0, t = a * monomial u c τ},
        b * t ∈ {t | ∃ a ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0, t = a * monomial u c τ} := by
    rintro b hb _ ⟨a, ha, rfl⟩
    exact ⟨b * a, mul_mem hb ha, (mul_assoc _ _ _).symm⟩
  -- the filtration reduces to an element of `M` up to a deep error
  obtain ⟨g₁, hg₁, y, hy, _, ⟨a, ha, rfl⟩, h₁⟩ := hF.exists_twistedConjugate_mem_mul hT hU hV
    (Set.mul_mem_mul hx ⟨1, one_mem _, (one_mul _).symm⟩) (n * 1)
  obtain ⟨g₂, hg₂, h₂⟩ := exists_twist_eq_self hσ hf hφ hπ hφπ hu
    (fun i j ↦ by simp only [le_antisymm_iff, hν]) (fun i j h ↦ hc i j h.le) ha
  have h₂ := twistedConjugate_eq_of_twist_eq hσ h₂
  have hy' : g₂⁻¹ * y * g₂ ∈ iwahoriStep O L n (n * 1) := by
    simpa using hF.conj_mem _ g₂⁻¹ (inv_mem hg₂.2) y hy
  obtain ⟨g₃, hg₃, h₃⟩ := exists_twist_eq_self_of_mem hσ hf hφ hπ hφπ hu hν hc hy'
  refine ⟨g₁ * g₂ * g₃, mul_mem (mul_mem hg₁ hg₂.2) hg₃, ?_⟩
  have h : (GeneralLinearGroup.map σ).twistedConjugate (y * (a * monomial u c τ)) g₂ =
      g₂⁻¹ * y * g₂ * monomial u c τ := by
    rw [twistedConjugate_apply] at h₂ ⊢
    nth_rw 2 [← h₂]
    group
  rw [← twistedConjugate_twistedConjugate, ← twistedConjugate_twistedConjugate, ← h₁]
  exact (congrArg (twistedConjugate _ · g₃) h).trans (twistedConjugate_eq_of_twist_eq hσ h₃)

include hσ hφ hπ hφπ in
/-- The Iwahori subgroup is contained in its image under the Frobenius lift. -/
private theorem iwahori_le_map :
    (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)) ≤
      ((iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L))).map
        (GeneralLinearGroup.map σ) := by
  rintro _ ⟨g, hg, rfl⟩
  let e := RingEquiv.ofBijective φ (bijective_of_lift hσ hφ hπ hφπ)
  refine ⟨_, ⟨GeneralLinearGroup.map (e.symm : O →+* O) g, ?_, rfl⟩, ?_⟩
  · rw [SetLike.mem_coe, mem_upperTriangularCongruenceSubgroup_iff] at hg ⊢
    intro i j hij
    simpa using hg hij
  · ext i j
    have h : φ (e.symm (g.val i j)) = g.val i j := e.apply_symm_apply _
    simp [hσ, h]

include hσ hf hφ hφπ hπ in
/-- **Fundamental elements of `GL_n`.** Let `I` be the upper triangular Iwahori subgroup of
`GL_n(L)` and let `m` be the monomial matrix with entry `u ^ c (τ i)` at `(τ i, i)`. Let `ν` be a
labelling of the indices whose order is invariant under `τ`. Suppose that `m` is fundamental for the
parabolic subgroup of `ν`: conjugation by `m` maps the part of `I` at the position `(i, j)` into
`I`, for all `i` and `j` with `ν i ≤ ν j`. Then every element of `I m I` is `σ`-conjugate to `m` by
an element of `I`. -/
theorem exists_twistedConjugate_diagonal_mul_permutationGL_eq {α : Type*} [LinearOrder α]
    {ν : Fin n → α} (hu : (u : L) = algebraMap O L π)
    (hν : ∀ i j, ν (τ i) ≤ ν (τ j) ↔ ν i ≤ ν j)
    (hc : ∀ i j, ν i ≤ ν j →
      (if τ j < τ i then 1 else 0) ≤ (if j < i then 1 else 0) + c (τ i) - c (τ j))
    {x : GL (Fin n) L}
    (hx : x ∈ DoubleCoset.doubleCoset (GeneralLinearGroup.diagonal (fun i ↦ u ^ c i) *
        permutationGL τ : GL (Fin n) L)
      ((iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)))
      ((iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)))) :
    ∃ g ∈ (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)),
      (GeneralLinearGroup.map σ).twistedConjugate x g =
        GeneralLinearGroup.diagonal (fun i ↦ u ^ c i) * permutationGL τ := by
  refine exists_twistedConjugate_eq_of_mem_doubleCoset (iwahori_le_map hσ hφ hπ hφπ)
    (fun y hy ↦ ?_) hx
  have hI : iwahoriStep O L n 0 =
      (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)) := by
    rw [iwahoriStep, iwahoriFiltration_zero]
  rw [← hI] at hy ⊢
  exact exists_twistedConjugate_monomial_eq hσ hf hφ hπ hφπ
    (hu ▸ IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ) hν hc hy

end Box

end TauCeti.ADLV
