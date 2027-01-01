/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.GroupTheory.FixedSubgroup.Torus
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Frobenius
import TauCeti.NumberTheory.HeckeStacks.ADLV.Lang
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.GeneralLinear
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Semilinear.FixedPoints
import TauCeti.RingTheory.DiscreteValuationRing.DifferenceEquation
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.LocalRing.DifferenceEquation
import TauCeti.RingTheory.Valuation.ZPow

/-!
# `P`-alcove elements and fundamental elements of the Iwahori–Weyl group of `GL_n`

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, and let `σ` be a lift of a nontrivial power of the Frobenius
which fixes a uniformizer `π`. Let `I` be the Iwahori subgroup of `GL_n(L)`, the matrices over `O`
that are upper triangular modulo `π`. Let `m` be the monomial lift of an element of the Iwahori–Weyl
group `ℤ ^ n ⋊ S_n` for the uniformizer `π` (`TauCeti.GeneralLinear.iwahoriWeylLift`), so that its
nonzero entries are powers of `π`, and put `φ = m σ(·) m⁻¹`.

Let `P = M N` be a parabolic subgroup which contains the diagonal torus, with opposite unipotent
radical `N⁻`, and suppose that `φ` maps `M` onto itself.

* The element is a *`P`-alcove element* if `φ` maps `I ∩ N` into itself. Then `φ⁻¹` maps `I ∩ N⁻`
  into itself, and this file proves that every `x ∈ I m I` is of the form `g a m σ(g)⁻¹` with
  `g ∈ I` and `a ∈ I ∩ M`.
* It is *fundamental* for `P` if moreover `φ` maps `I ∩ M` onto itself. Then `I m I` is a single
  `σ`-conjugacy class under `I`: one can take `a = 1`.

The parabolic subgroup is given by a labelling `ν` of the indices by a linear order. Its Levi
subgroup `M` consists of the matrices supported at the `(i, j)` with `ν i = ν j`, and the unipotent
radicals `N` and `N⁻` have their entries off the diagonal at `ν i < ν j` and `ν j < ν i`.

## The proof

An element `x m` with `x ∈ I` is `σ`-conjugate to `m` under `I` if the semilinear map
`Ψ z = x m σ(z) m⁻¹` on matrices has a fixed point in `I`.

* On `N` the map `Ψ` preserves the lattice of the Lie algebra of `I ∩ N`, and on `N⁻` the lattice is
  contained in its image. In both cases `z ↦ Ψ z - z` is onto the lattice, by Lang's theorem for
  semilinear maps on finite modules over `O`. No contraction is needed. The same holds for the
  multiples of the lattice by powers of `π`, which belong to the steps `n * k` of the filtration of
  `I`.
* By the Iwahori factorization of the steps of the filtration of `I`
  (`TauCeti.ADLV.IsIwahoriFiltration`), an element of `I m` can be moved arbitrarily close to
  `(I ∩ M) m`. The filtration is complete and `(I ∩ M) m` is closed, so the element can be moved
  into `(I ∩ M) m`.
* If `m` is fundamental, the equation on `M` is solved modulo the radical of the Iwahori order by
  Lang's theorem for a torus, twisted by the permutation of `m`. The error is removed by the
  additive statement.

## Main results

* `TauCeti.ADLV.exists_twistedConjugate_eq_mul_iwahoriWeylLift_of_forall_ite_le`: every element of
  `I m I` is `σ`-conjugate by an element of `I` to an element of `(I ∩ M) m`, if `m` is the lift of
  a `P`-alcove element.
* `TauCeti.ADLV.exists_twistedConjugate_eq_iwahoriWeylLift_of_forall_ite_le`: every element of
  `I m I` is `σ`-conjugate to `m` by an element of `I`, if the lift `m` is fundamental.
* `TauCeti.ADLV.exists_twistedConjugate_mul_iwahoriWeylLift_eq_of_sub_eq`: if `x` and `x'` in
  `M ∩ I` are congruent modulo an ideal of the Iwahori order of `M` which is contained in the
  radical and stable under conjugation by `m`, then `x m` and `x' m` are `σ`-conjugate by an element
  of `M ∩ I` which is congruent to `1`.

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. 146 (2010), 1339–1382, Theorem 2.1.2 for `P`-alcove
  elements and §13 for fundamental elements. The proof by successive approximation along the Iwahori
  filtration is theirs.
* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, Theorem 3.3.1, for the twisted form.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 4.8.
-/

public section

open Function IsLocalRing Matrix MonoidHom OrderDual TauCeti.GeneralLinear WithZero
open scoped Pointwise

namespace TauCeti.ADLV

section Twist

variable {O : Type*} [CommRing O] {L : Type*} [Field L] [Algebra O L] {n : ℕ} {φ : O →+* O}
  {σ : L →+* L} (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x))

/-- The `φ`-semilinear map `z ↦ x * (m * σ z * m⁻¹)` on matrices. -/
private def twist (x : Matrix (Fin n) (Fin n) L) (m : GL (Fin n) L) :
    Matrix (Fin n) (Fin n) L →ₛₗ[φ] Matrix (Fin n) (Fin n) L :=
  LinearMap.mulLeft O x ∘ₛₗ LinearMap.mulLeftRight O (m.val, m⁻¹.val) ∘ₛₗ
    (σ.toSemilinearMapOfAlgebra hσ).mapMatrix

private theorem twist_apply (x z : Matrix (Fin n) (Fin n) L) (m : GL (Fin n) L) :
    twist hσ x m z = x * (m.val * z.map σ * m⁻¹.val) := by
  have h : z.map (σ.toSemilinearMapOfAlgebra hσ) = z.map σ := by
    ext i j
    simp
  rw [twist, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mapMatrix_apply, h,
    LinearMap.mulLeft_apply, LinearMap.mulLeftRight_apply]

/-- The semilinear map for `x` sends the identity matrix to `x`. -/
private theorem twist_one (x : Matrix (Fin n) (Fin n) L) (m : GL (Fin n) L) :
    twist hσ x m 1 = x := by
  rw [twist_apply, Matrix.map_one _ (map_zero σ) (map_one σ), mul_one, Units.mul_inv, mul_one]

private theorem twist_injective {x : Matrix (Fin n) (Fin n) L} (hx : IsUnit x) (m : GL (Fin n) L) :
    Injective (twist hσ x m) := fun y z h ↦ by
  rw [twist_apply, twist_apply, hx.mul_right_inj, Units.mul_left_inj, Units.mul_right_inj] at h
  exact Matrix.map_injective σ.injective h

/-- A fixed point of the semilinear map `twist hσ x m` conjugates `x * m` to `m`. -/
private theorem twistedConjugate_eq_of_twist_eq {x m g : GL (Fin n) L}
    (h : twist hσ x.val m g.val = g.val) :
    (GeneralLinearGroup.map σ).twistedConjugate (x * m) g = m := by
  have h : x * (m * GeneralLinearGroup.map σ g * m⁻¹) = g :=
    Units.ext <| by
      simpa only [Units.val_mul, GeneralLinearGroup.val_map_apply, twist_apply] using h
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
    (Module.Finite.iff_fg.1 inferInstance) fun _ hz ↦ by
      obtain ⟨y, rfl⟩ := exists_map_eq_of_mem_box he hz
      exact ⟨y, by rw [LinearMap.mapMatrix_apply, Algebra.coe_linearMap]⟩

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

variable (O L n) in
/-- The Iwahori filtration, as a filtration of `GL_n(L)`. -/
private abbrev iwahoriStep (r : ℕ) : Subgroup (GL (Fin n) L) :=
  (iwahoriFiltration n (maximalIdeal O) r).map (GeneralLinearGroup.map (algebraMap O L))

omit [IsFractionRing O L] in
private theorem iwahoriStep_zero : iwahoriStep O L n 0 =
    (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)) := by
  rw [iwahoriStep, iwahoriFiltration_zero]

private theorem isIwahoriFiltration_iwahoriStep {α : Type*} [LinearOrder α] (ν : Fin n → α) :
    IsIwahoriFiltration (iwahoriStep O L n) (leviSubgroup ν L) (unitriangularSubgroup ν L)
      (unitriangularSubgroup (toDual ∘ ν) L) :=
  isIwahoriFiltration_map_iwahoriFiltration (IsFractionRing.injective O L)
    (ringJacobson_eq_maximalIdeal O).ge ν

/-- The step `n * k` of the filtration consists of the elements `g` of the Iwahori subgroup for
which the entries of `g - 1` have valuation at least `k`, and at least `k + 1` below the
diagonal. -/
private theorem mem_iwahoriStep_mul_iff {k : ℕ} {g : GL (Fin n) L} :
    g ∈ iwahoriStep O L n (n * k) ↔ g ∈ iwahoriStep O L n 0 ∧
      g.val - 1 ∈ box O L (fun i j ↦ k + lev i j) (fun _ _ ↦ True) := by
  have key (g : GL (Fin n) O) : g ∈ iwahoriFiltration n (maximalIdeal O) (n * k) ↔
      (GeneralLinearGroup.map (algebraMap O L) g).val - 1 ∈
        box O L (fun i j ↦ k + lev i j) (fun _ _ ↦ True) := by
    rw [mem_iwahoriFiltration_mul_iff, mem_box]
    refine forall₂_congr fun i j ↦ ?_
    have hentry : ((GeneralLinearGroup.map (algebraMap O L) g).val - 1) i j =
        algebraMap O L ((g.val - 1) i j) := by
      simp [Matrix.one_apply, apply_ite (algebraMap O L)]
    have hlev : (k + lev i j : ℤ) = ((if j < i then k + 1 else k : ℕ) : ℤ) := by
      unfold lev
      split_ifs <;> simp
    rw [hentry, hlev, IsDiscreteValuationRing.valuation_algebraMap_le_exp_neg_iff]
    simp
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, antitone_iwahoriFiltration (Nat.zero_le _) hg, rfl⟩, (key g).1 hg⟩
  · rintro ⟨⟨g, -, rfl⟩, h⟩
    exact ⟨g, (key g).2 h, rfl⟩

private theorem one_mem_box {s : Fin n → Fin n → Prop} (hs : ∀ i, s i i) :
    (1 : Matrix (Fin n) (Fin n) L) ∈ box O L lev s := fun i j ↦ by
  obtain rfl | hij := eq_or_ne i j
  · simp [lev_self, hs]
  · simp [hij]

private theorem val_mem_box {g : GL (Fin n) L} (hg : g ∈ iwahoriStep O L n 0)
    {s : Fin n → Fin n → Prop} (hs : ∀ i j, g i j ≠ 0 → s i j) : g.val ∈ box O L lev s := by
  have h : g.val - 1 ∈ box O L lev fun _ _ ↦ True := by
    simpa using (mem_iwahoriStep_mul_iff (k := 0)).1 hg |>.2
  intro i j
  refine ⟨hs i j, ?_⟩
  simpa using (add_mem h (one_mem_box fun _ ↦ trivial) i j).2

/-- A matrix of the Iwahori order whose diagonal entries are units lies in the Iwahori subgroup. -/
private theorem exists_val_eq {s : Fin n → Fin n → Prop} {z : Matrix (Fin n) (Fin n) L}
    (hz : z ∈ box O L lev s) (hd : ∀ i, v (z i i) = 1) : ∃ g ∈ iwahoriStep O L n 0, g.val = z := by
  obtain ⟨y, rfl⟩ := exists_map_eq_of_mem_box lev_nonneg hz
  have hlow {i j : Fin n} (hij : j < i) : y i j ∈ maximalIdeal O := by
    have := (hz i j).2
    rw [Matrix.map_apply, lev, ite_eq_left hij] at this
    simpa using (IsDiscreteValuationRing.valuation_algebraMap_le_exp_neg_iff L (n := 1)).1 this
  obtain ⟨g, hg, rfl⟩ := exists_mem_upperTriangularCongruenceSubgroup_coe_eq
    (ringJacobson_eq_maximalIdeal O).ge (fun _ _ ↦ hlow) fun i ↦
      (IsDiscreteValuationRing.integers_valuation_maximalIdeal
        L).isUnit_iff_valuation_eq_one.2 (hd i)
  exact ⟨GeneralLinearGroup.map (algebraMap O L) g,
    ⟨g, by rwa [iwahoriFiltration_zero], rfl⟩, GeneralLinearGroup.val_map_apply _ _⟩

variable {u : Lˣ} {w : PermutationWreathProduct (Multiplicative ℤ) (Equiv.Perm (Fin n)) (Fin n)}

private theorem valuation_conj_apply (hu : v u.val = exp (-1)) (z : Matrix (Fin n) (Fin n) L)
    (i j : Fin n) :
    v (((iwahoriWeylLift u w).val * z * (iwahoriWeylLift u w)⁻¹.val) (w.right i) (w.right j)) =
      exp (-((w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)) * v (z i j) := by
  rw [coe_iwahoriWeylLift_mul_mul_inv_apply, map_mul, Units.val_zpow_eq_zpow_val,
    Valuation.map_zpow_of_eq_exp_neg_one _ hu]
  simp

private theorem conj_mem_box (hu : v u.val = exp (-1)) {e e' : Fin n → Fin n → ℤ}
    {s s' : Fin n → Fin n → Prop}
    (h : ∀ i j, s i j → s' (w.right i) (w.right j) ∧ e' (w.right i) (w.right j) ≤
      e i j + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    {z : Matrix (Fin n) (Fin n) L} (hz : z ∈ box O L e s) :
    (iwahoriWeylLift u w).val * z * (iwahoriWeylLift u w)⁻¹.val ∈ box O L e' s' := by
  intro i j
  obtain ⟨i, rfl⟩ := w.right.surjective i
  obtain ⟨j, rfl⟩ := w.right.surjective j
  by_cases h0 : z i j = 0
  · rw [coe_iwahoriWeylLift_mul_mul_inv_apply]
    simp [h0]
  · obtain ⟨h₁, h₂⟩ := h i j ((hz i j).1 h0)
    refine ⟨fun _ ↦ h₁, ?_⟩
    rw [valuation_conj_apply hu]
    refine (mul_le_mul_right (hz i j).2 _).trans ?_
    rw [← exp_add, exp_le_exp]
    omega

private theorem exists_conj_eq (hu : v u.val = exp (-1)) {e e' : Fin n → Fin n → ℤ}
    {s s' : Fin n → Fin n → Prop}
    (h : ∀ i j, s' (w.right i) (w.right j) → s i j ∧
      e i j + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd ≤ e' (w.right i) (w.right j))
    {y : Matrix (Fin n) (Fin n) L} (hy : y ∈ box O L e' s') :
    ∃ z ∈ box O L e s, (iwahoriWeylLift u w).val * z * (iwahoriWeylLift u w)⁻¹.val = y := by
  have hz : (iwahoriWeylLift u w).val * ((iwahoriWeylLift u w)⁻¹.val * y *
      (iwahoriWeylLift u w).val) * (iwahoriWeylLift u w)⁻¹.val = y := by
    simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
  refine ⟨_, fun i j ↦ ?_, hz⟩
  have h₁ := hy (w.right i) (w.right j)
  set z := (iwahoriWeylLift u w)⁻¹.val * y * (iwahoriWeylLift u w).val
  rw [← hz, valuation_conj_apply hu, coe_iwahoriWeylLift_mul_mul_inv_apply] at h₁
  by_cases h0 : z i j = 0
  · simp [h0]
  · obtain ⟨h₂, h₃⟩ := h i j (h₁.1 (by simp [h0]))
    refine ⟨fun _ ↦ h₂, ?_⟩
    rw [← mul_le_mul_iff_right₀ (exp_pos
      (a := -((w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)))]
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
    (hw : ∀ i j, s i j → s (w.right i) (w.right j) ∧ e (w.right i) (w.right j) ≤
      e i j + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    (hl : ∀ i j l, r i j → s j l → s i l ∧ e i l ≤ lev i j + e j l)
    (hr : ∀ i j l, s i j → r j l → s i l ∧ e i l ≤ e i j + lev j l)
    {x : Matrix (Fin n) (Fin n) L} (hx : x ∈ box O L lev r) {a : GL (Fin n) L}
    (ha : a.val ∈ box O L lev r) (ha' : a⁻¹.val ∈ box O L lev r)
    {z : Matrix (Fin n) (Fin n) L} (hz : z ∈ box O L e s) :
    twist hσ x (a * iwahoriWeylLift u w) z ∈ box O L e s := by
  have h := mul_mem_box hl hx (mul_mem_box hr (mul_mem_box hl ha
    (conj_mem_box (e' := e) (s' := s) hu hw ((map_mem_box_iff hσ hπ hφπ).2 hz))) ha')
  rw [twist_apply, _root_.mul_inv_rev]
  simpa only [Units.val_mul, mul_assoc] using h

include hφπ hπ in
private theorem exists_twist_eq (hu : v u.val = exp (-1)) (hσ' : Surjective σ)
    {e : Fin n → Fin n → ℤ} {r s : Fin n → Fin n → Prop}
    (hw : ∀ i j, s (w.right i) (w.right j) → s i j ∧
      e i j + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd ≤ e (w.right i) (w.right j))
    (hl : ∀ i j l, r i j → s j l → s i l ∧ e i l ≤ lev i j + e j l)
    (hr : ∀ i j l, s i j → r j l → s i l ∧ e i l ≤ e i j + lev j l)
    {x a : GL (Fin n) L} (hx : x⁻¹.val ∈ box O L lev r)
    (ha : a.val ∈ box O L lev r) (ha' : a⁻¹.val ∈ box O L lev r)
    {y : Matrix (Fin n) (Fin n) L} (hy : y ∈ box O L e s) :
    ∃ z ∈ box O L e s, twist hσ x.val (a * iwahoriWeylLift u w) z = y := by
  obtain ⟨z, hz, h⟩ := exists_conj_eq (e := e) (s := s) hu hw
    (mul_mem_box hr (mul_mem_box hl ha' (mul_mem_box hl hx hy)) ha)
  obtain ⟨z, rfl⟩ := Matrix.map_surjective hσ' z
  refine ⟨z, (map_mem_box_iff hσ hπ hφπ).1 hz, ?_⟩
  rw [twist_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  calc _ = x.val * (a.val * ((iwahoriWeylLift u w).val * z.map σ * (iwahoriWeylLift u w)⁻¹.val) *
        a⁻¹.val) := by simp only [mul_assoc]
    _ = y := by
      rw [h]
      simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]

/-- **Lang's theorem on the steps of a unipotent radical**, from the additive statement for the Lie
algebra. -/
private theorem langSurjOn_unitriangular {β : Type*} [LinearOrder β] (μ : Fin n → β)
    {K : Subgroup (GL (Fin n) L)} {m : GL (Fin n) L} (k : ℕ)
    (h : ∀ x ∈ unitriangularSubgroup μ L ⊓ iwahoriStep O L n 0, ∀ a ∈ K,
      Set.SurjOn (fun z ↦ twist hσ x.val (a * m) z - z)
        (box O L (fun i j ↦ k + lev i j) fun i j ↦ μ i < μ j)
        (box O L (fun i j ↦ k + lev i j) fun i j ↦ μ i < μ j)) :
    LangSurjOn (GeneralLinearGroup.map σ) {t | ∃ a ∈ K, t = a * m}
      (unitriangularSubgroup μ L ⊓ iwahoriStep O L n (n * k)) := by
  refine langSurjOn_iff.2 ?_
  rintro _ ⟨a, ha, rfl⟩ x hx
  have hx1 (i j) (hij : ¬ μ i < μ j) : x.val i j = (1 : Matrix (Fin n) (Fin n) L) i j :=
    blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup μ).1 hx.1) i j (not_lt.1 hij)
  have hmem : 1 - x.val ∈ box O L (fun i j ↦ k + lev i j) fun i j ↦ μ i < μ j := by
    intro i j
    refine ⟨fun h0 ↦ not_not.1 fun hij ↦ h0 (by simp [hx1 i j hij]), ?_⟩
    simpa using (neg_mem (mem_iwahoriStep_mul_iff.1 hx.2).2 i j).2
  obtain ⟨z, hz, hxz⟩ := h x ⟨hx.1, (mem_iwahoriStep_mul_iff.1 hx.2).1⟩ a ha hmem
  have hz0 (i j) (hij : ¬ μ i < μ j) : z i j = 0 := not_not.1 fun h ↦ hij ((hz i j).1 h)
  have h1z : 1 + z ∈ box O L lev fun _ _ ↦ True :=
    add_mem (one_mem_box fun _ ↦ trivial) (box_mono (fun _ _ _ ↦ ⟨trivial, by omega⟩) hz)
  obtain ⟨g, hg, hgz⟩ := exists_val_eq h1z fun i ↦ by simp [hz0 i i (lt_irrefl _)]
  refine ⟨g, ⟨(mem_unitriangularSubgroup μ).2 (blockUnitriangular_iff_forall_le.2 fun i j hij ↦ ?_),
    mem_iwahoriStep_mul_iff.2 ⟨hg, box_mono (fun _ _ _ ↦ ⟨trivial, le_rfl⟩)
      (by rwa [hgz, add_sub_cancel_left])⟩⟩,
    twistedConjugate_eq_of_twist_eq hσ ?_⟩
  · simp [hgz, hz0 i j hij.not_gt]
  · rw [hgz, map_add, twist_one, eq_add_of_sub_eq hxz]
    abel

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O L] in
private theorem twist_diagonal_apply_self (a : Matrix (Fin n) (Fin n) L) (t : Fin n → L)
    (i : Fin n) : twist hσ a (iwahoriWeylLift u w) (.diagonal t) (w.right i) (w.right i) =
      a (w.right i) (w.right i) * σ (t i) := by
  rw [twist_apply, Matrix.mul_apply, Finset.sum_eq_single (w.right i),
    coe_iwahoriWeylLift_mul_mul_inv_apply]
  · simp
  · intro j _ hj
    obtain ⟨j, rfl⟩ := w.right.surjective j
    rw [coe_iwahoriWeylLift_mul_mul_inv_apply]
    simp [w.right.injective.ne_iff.1 hj]
  · simp

include hφπ hπ in
/-- The semilinear map of the Levi subgroup preserves the block diagonal matrices of the Iwahori
order and of its radical. -/
private theorem twist_mem_box_levi {α : Type*} {ν : Fin n → α} (hu : v u.val = exp (-1))
    (hν : ∀ i j, ν (w.right i) = ν (w.right j) ↔ ν i = ν j)
    (hc : ∀ i j, ν i = ν j → lev (w.right i) (w.right j) ≤
      lev i j + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    {a : GL (Fin n) L} (ha : a ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0)
    {e : Fin n → Fin n → ℤ} (he : ∀ i j, i ≠ j → e i j = lev i j) (he' : ∀ i j, e i i = e j j)
    (hl : ∀ i j l, e i l ≤ lev i j + e j l) (hr : ∀ i j l, e i l ≤ e i j + lev j l)
    {z : Matrix (Fin n) (Fin n) L} (hz : z ∈ box O L e fun i j ↦ ν i = ν j) :
    twist hσ a.val (iwahoriWeylLift u w) z ∈ box O L e fun i j ↦ ν i = ν j := by
  have h1 := val_mem_box_levi (O := O) (L := L) (one_mem (leviSubgroup ν L ⊓ iwahoriStep O L n 0))
  have := twist_mem_box hσ hπ hφπ (w := w) hu (fun i j hij ↦ ⟨(hν i j).2 hij, ?_⟩)
    (fun i j l h h' ↦ ⟨h.trans h', hl i j l⟩) (fun i j l h h' ↦ ⟨h.trans h', hr i j l⟩)
    (val_mem_box_levi ha) (a := 1) h1 (by rwa [inv_one]) hz
  · rwa [one_mul] at this
  · obtain rfl | h := eq_or_ne i j
    · rw [he' (w.right i) i]
      omega
    · rw [he _ _ h, he _ _ (w.right.injective.ne h)]
      exact hc i j hij

include hσ hφπ hπ in
/-- If `y` has, for every `k`, a `σ`-conjugate by an element of the step `n * k` in the product of
the step `n * k` and `K m`, then `y * m⁻¹` is congruent to elements of `K` modulo all powers of the
uniformizer. Here `K` is a subgroup of the Iwahori subgroup. -/
private theorem exists_mul_inv_sub_mem_box (hu : v u.val = exp (-1)) {K : Subgroup (GL (Fin n) L)}
    (hK : K ≤ iwahoriStep O L n 0) {y : GL (Fin n) L}
    (hy : ∀ k, ∃ g ∈ iwahoriStep O L n (n * k), (GeneralLinearGroup.map σ).twistedConjugate y g ∈
      (iwahoriStep O L n (n * k) : Set (GL (Fin n) L)) * {t | ∃ a ∈ K, t = a * iwahoriWeylLift u w})
    (N : ℕ) : ∃ a ∈ K, (y * (iwahoriWeylLift u w)⁻¹).val - a.val ∈
      box O L (fun _ _ ↦ (N : ℤ)) (fun _ _ ↦ True) := by
  -- `C` bounds the denominators of conjugation by `m`
  obtain ⟨C, hC⟩ := Finite.bddAbove_range
    fun q : Fin n × Fin n ↦ (w.left q.1).toAdd - (w.left q.2).toAdd
  have hC (i j : Fin n) : (w.left i).toAdd - (w.left j).toAdd ≤ C := hC ⟨(i, j), rfl⟩
  obtain ⟨g, hg, c, hc, _, ⟨a, ha, rfl⟩, h⟩ := hy (N + C.toNat)
  refine ⟨a, ha, ?_⟩
  set m := iwahoriWeylLift u w
  -- the factor `ψ = m * σ(g⁻¹) * m⁻¹` is congruent to `1`
  set ψ := m * GeneralLinearGroup.map σ g⁻¹ * m⁻¹ with hψ
  have hq : y * m⁻¹ = g * c * a * ψ := by
    rw [hψ, map_inv, ← mul_assoc, ← mul_assoc, mul_left_inj, eq_mul_inv_iff_mul_eq]
    beta_reduce at h
    rw [mul_assoc _ a, mul_assoc g, h, twistedConjugate_apply]
    group
  have hψ₁ : ψ.val - 1 ∈ box O L (fun _ _ ↦ (N : ℤ)) fun _ _ ↦ True := by
    have h₁ : ψ.val - 1 = m.val * (g⁻¹.val - 1).map σ * m⁻¹.val := by
      rw [Matrix.map_sub _ (map_sub σ), Matrix.map_one _ (map_zero σ) (map_one σ)]
      simp [hψ, mul_sub, sub_mul]
    rw [h₁]
    refine conj_mem_box hu (fun i j _ ↦ ⟨trivial, ?_⟩)
      ((map_mem_box_iff hσ hπ hφπ).2 (mem_iwahoriStep_mul_iff.1 (inv_mem hg)).2)
    have := hC (w.right i) (w.right j)
    have := lev_nonneg i j
    push_cast
    omega
  have hgc : (g * c).val - 1 ∈ box O L (fun _ _ ↦ (N : ℤ)) fun _ _ ↦ True :=
    box_mono (fun i j _ ↦ ⟨trivial, by have := lev_nonneg i j; push_cast; omega⟩)
      (mem_iwahoriStep_mul_iff.1 (mul_mem hg hc)).2
  have ha₀ : a.val ∈ box O L (fun _ _ ↦ 0) fun _ _ ↦ True :=
    box_mono (fun i j _ ↦ ⟨trivial, lev_nonneg i j⟩) (val_mem_box (hK ha) fun _ _ _ ↦ trivial)
  have hψ₀ : ψ.val ∈ box O L (fun _ _ ↦ 0) fun _ _ ↦ True := by
    simpa using add_mem (box_mono (fun _ _ _ ↦ ⟨trivial, by omega⟩) hψ₁)
      (box_mono (s' := fun _ _ ↦ True) (fun i j _ ↦ ⟨trivial, lev_nonneg i j⟩)
        (one_mem_box (s := fun _ _ ↦ True) fun _ ↦ trivial))
  have : (y * m⁻¹).val - a.val = ((g * c).val - 1) * (a.val * ψ.val) + a.val * (ψ.val - 1) := by
    rw [hq, Units.val_mul, Units.val_mul]
    noncomm_ring
  rw [this]
  exact add_mem
    (mul_mem_box (fun _ _ _ _ _ ↦ ⟨trivial, by omega⟩) hgc
      (mul_mem_box (e₃ := fun _ _ ↦ 0) (s₃ := fun _ _ ↦ True)
        (fun _ _ _ _ _ ↦ ⟨trivial, by omega⟩) ha₀ hψ₀))
    (mul_mem_box (fun _ _ _ _ _ ↦ ⟨trivial, by omega⟩) ha₀ hψ₁)

include hσ hφπ hπ in
/-- **The coset of the Levi part is closed.** Let `y` have, for every `k`, a `σ`-conjugate by an
element of the step `n * k` in the product of the step `n * k` and `(M ∩ I) m`. Then `y` lies in
`(M ∩ I) m`. -/
private theorem exists_eq_mul_iwahoriWeylLift {α : Type*} {ν : Fin n → α} (hu : v u.val = exp (-1))
    {y : GL (Fin n) L}
    (hy : ∀ k, ∃ g ∈ iwahoriStep O L n (n * k), (GeneralLinearGroup.map σ).twistedConjugate y g ∈
      (iwahoriStep O L n (n * k) : Set (GL (Fin n) L)) *
        {t | ∃ a ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0, t = a * iwahoriWeylLift u w}) :
    ∃ a ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0, y = a * iwahoriWeylLift u w := by
  have key := exists_mul_inv_sub_mem_box hσ hπ hφπ hu inf_le_right hy
  refine ⟨y * (iwahoriWeylLift u w)⁻¹, ⟨(mem_leviSubgroup ν).2 fun i j hij ↦ ?_, ?_⟩,
    (inv_mul_cancel_right _ _).symm⟩
  · -- the entries outside of the blocks are divisible by all powers of the uniformizer
    by_contra h0
    obtain ⟨a, ha, h⟩ := key (1 - log (v ((y * (iwahoriWeylLift u w)⁻¹).val i j))).toNat
    have h := (h i j).2
    rw [Matrix.sub_apply, (mem_leviSubgroup ν).1 ha.1 i j hij, sub_zero,
      ← log_le_iff_le_exp ((v).ne_zero_iff.2 h0)] at h
    beta_reduce at h
    omega
  · -- an element which is congruent to an element of `I` modulo the uniformizer lies in `I`
    obtain ⟨a, ha, h⟩ := key 1
    have h₁ := mul_mem_box (e₃ := fun _ _ ↦ 1) (s₃ := fun _ _ ↦ True)
      (fun i j _ _ _ ↦ ⟨trivial, by have := lev_nonneg i j; push_cast; omega⟩)
      (val_mem_box_levi (inv_mem ha)) h
    obtain ⟨g, hg, hga⟩ := exists_val_eq (s := fun _ _ ↦ True)
      (add_mem (one_mem_box fun _ ↦ trivial) (box_mono (fun i j _ ↦ ⟨trivial, by
        unfold lev
        split_ifs <;> simp⟩) h₁)) fun i ↦ by
          rw [Matrix.add_apply, Matrix.one_apply_eq]
          exact Valuation.map_one_add_of_lt _ ((h₁ i i).2.trans_lt (by
            rw [← exp_zero, exp_lt_exp]; simp))
    have : y * (iwahoriWeylLift u w)⁻¹ = a * g := Units.ext <| by
      rw [Units.val_mul a, hga, mul_add, mul_one, Units.mul_inv_cancel_left, add_sub_cancel]
    exact this ▸ mul_mem ha.2 hg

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
    refine (IsDiscreteValuationRing.valuation_algebraMap_le_exp_neg_iff L (n := 1)).2 ?_
    rw [pow_one, ← residue_eq_zero_iff, map_sub, map_mul, hφ, ht, ht, sub_eq_zero, ht₀]

variable [CharP (ResidueField O) p] [IsAdicComplete (maximalIdeal O) O]

include hf hφ in
private theorem surjOn_of_mapsTo {e : Fin n → Fin n → ℤ} (he : ∀ i j, 0 ≤ e i j)
    {s : Fin n → Fin n → Prop} {Ψ : Matrix (Fin n) (Fin n) L →ₛₗ[φ] Matrix (Fin n) (Fin n) L}
    (h : ∀ z ∈ box O L e s, Ψ z ∈ box O L e s) :
    Set.SurjOn (fun z ↦ Ψ z - z) (box O L e s) (box O L e s) := by
  have : Module.Finite O (box O L e s) := .iff_fg.2 (fg_box he s)
  have : IsAdicComplete (maximalIdeal O) (box O L e s) := .of_finite _ _
  exact Ψ.surjOn_sub_id_of_mapsTo (IsNoetherian.noetherian _) hf hφ (fg_box he s) h

include hf hφ hπ hφπ in
private theorem surjOn_of_subset_image {e : Fin n → Fin n → ℤ} (he : ∀ i j, 0 ≤ e i j)
    {s : Fin n → Fin n → Prop} {Ψ : Matrix (Fin n) (Fin n) L →ₛₗ[φ] Matrix (Fin n) (Fin n) L}
    (hΨ : Injective Ψ) (h : ∀ y ∈ box O L e s, ∃ z ∈ box O L e s, Ψ z = y) :
    Set.SurjOn (fun z ↦ Ψ z - z) (box O L e s) (box O L e s) := by
  have : Module.Finite O (box O L e s) := .iff_fg.2 (fg_box he s)
  have : IsAdicComplete (maximalIdeal O) (box O L e s) := .of_finite _ _
  exact LinearMap.surjOn_sub_id_of_subset_image (IsNoetherian.noetherian _) hf hφ
    (IsLocalRing.bijective_of_residue_eq_pow hφ hπ.maximalIdeal_eq hφπ) hΨ (fg_box he s) h

include hf hφ hφπ hπ in
/-- **Lang's theorem on the Levi subgroup**: an approximate solution on the torus is corrected by an
additive equation. -/
private theorem exists_twist_eq_self {α : Type*} {ν : Fin n → α} (hu : v u.val = exp (-1))
    (hν : ∀ i j, ν (w.right i) = ν (w.right j) ↔ ν i = ν j)
    (hc : ∀ i j, ν i = ν j → lev (w.right i) (w.right j) ≤
      lev i j + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    {a : GL (Fin n) L} (ha : a ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0) :
    ∃ g ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0,
      twist hσ a.val (iwahoriWeylLift u w) g.val = g.val := by
  obtain ⟨t, ht, hta⟩ := exists_diagonal_approx hσ hf hφ w.right ha.2
  have hd : .diagonal t ∈ box O L lev fun i j ↦ ν i = ν j := by
    intro i j
    obtain rfl | hij := eq_or_ne i j
    · simp [lev_self, ht]
    · simp [hij]
  -- the error of the approximate solution lies in the radical
  have herr : .diagonal t - twist hσ a.val (iwahoriWeylLift u w) (.diagonal t) ∈
      box O L lev₁ fun i j ↦ ν i = ν j := by
    have h := sub_mem hd (twist_mem_box_levi hσ hπ hφπ hu hν hc ha (fun _ _ _ ↦ rfl)
      (by simp [lev_self]) lev_le lev_le hd)
    intro i j
    refine ⟨(h i j).1, ?_⟩
    obtain rfl | hij := eq_or_ne i j
    · obtain ⟨i, rfl⟩ := w.right.surjective i
      rw [Matrix.sub_apply, twist_diagonal_apply_self, lev₁_self, Matrix.diagonal_apply_eq]
      exact hta i
    · exact (lev₁_of_ne hij).symm ▸ (h i j).2
  obtain ⟨z, hz, hwz⟩ := surjOn_of_mapsTo hf hφ
    (fun i j ↦ (lev_nonneg i j).trans (lev_le_lev₁ i j))
    (fun _ ↦ twist_mem_box_levi hσ hπ hφπ hu hν hc ha (fun _ _ ↦ lev₁_of_ne)
      (by simp [lev₁_self]) lev₁_le lev₁_le') herr
  have hwz' : .diagonal t + z ∈ box O L lev fun i j ↦ ν i = ν j :=
    add_mem hd (box_mono (fun i j h ↦ ⟨h, lev_le_lev₁ i j⟩) hz)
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

/-- If conjugation by the lift of `w` does not lower the level at the position `(j, i)`, then it
does not raise the level at `(i, j)`. -/
private theorem lev_ge {i j : Fin n} (hij : i ≠ j) (hc : lev (w.right j) (w.right i) ≤
      lev j i + (w.left (w.right i)).toAdd - (w.left (w.right j)).toAdd) :
    lev i j + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd ≤
      lev (w.right i) (w.right j) := by
  have h₂ := lev_add_lev hij
  have h₃ := lev_add_lev (w.right.injective.ne hij)
  omega

include hφπ hπ in
private theorem surjOn_le (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
    (hu : v u.val = exp (-1)) (k : ℕ) {r s : Fin n → Fin n → Prop}
    (hc : ∀ i j, s i j → lev (w.right i) (w.right j) ≤
      lev i j + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    (hs : ∀ i j, s i j → s (w.right i) (w.right j)) (hl : ∀ i j l, r i j → s j l → s i l)
    (hr : ∀ i j l, s i j → r j l → s i l)
    {x : Matrix (Fin n) (Fin n) L} (hx : x ∈ box O L lev r) {a : GL (Fin n) L}
    (ha : a.val ∈ box O L lev r) (ha' : a⁻¹.val ∈ box O L lev r) :
    Set.SurjOn (fun z ↦ twist hσ x (a * iwahoriWeylLift u w) z - z)
      (box O L (fun i j ↦ k + lev i j) s) (box O L (fun i j ↦ k + lev i j) s) := by
  refine surjOn_of_mapsTo hf hφ (fun i j ↦ by have := lev_nonneg i j; omega) fun z hz ↦
    twist_mem_box hσ hπ hφπ hu (fun i j h ↦ ⟨hs i j h, ?_⟩) (fun i j l h h' ↦ ⟨hl i j l h h', ?_⟩)
      (fun i j l h h' ↦ ⟨hr i j l h h', ?_⟩) hx ha ha' hz
  · have := hc i j h
    omega
  all_goals
    have := lev_le i j l
    omega

include hf hφ hφπ hπ in
private theorem surjOn_ge (hu : v u.val = exp (-1)) (k : ℕ) {r s : Fin n → Fin n → Prop}
    (hc : ∀ i j, s i j → lev i j + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd ≤
      lev (w.right i) (w.right j))
    (hs : ∀ i j, s (w.right i) (w.right j) → s i j) (hl : ∀ i j l, r i j → s j l → s i l)
    (hr : ∀ i j l, s i j → r j l → s i l) {x a : GL (Fin n) L} (hx : x⁻¹.val ∈ box O L lev r)
    (ha : a.val ∈ box O L lev r) (ha' : a⁻¹.val ∈ box O L lev r) :
    Set.SurjOn (fun z ↦ twist hσ x.val (a * iwahoriWeylLift u w) z - z)
      (box O L (fun i j ↦ k + lev i j) s) (box O L (fun i j ↦ k + lev i j) s) := by
  refine surjOn_of_subset_image hf hφ hπ hφπ (fun i j ↦ by have := lev_nonneg i j; omega)
    (twist_injective hσ x.isUnit _) fun y hy ↦
      exists_twist_eq hσ hπ hφπ hu
        (IsDiscreteValuationRing.bijective_of_residue_eq_pow hσ hφ hπ hφπ).2
        (fun i j h ↦ ⟨hs i j h, ?_⟩) (fun i j l h h' ↦ ⟨hl i j l h h', ?_⟩)
          (fun i j l h h' ↦ ⟨hr i j l h h', ?_⟩) hx ha ha' hy
  · have := hc i j (hs i j h)
    omega
  all_goals
    have := lev_le i j l
    omega

include hσ hf hφ hφπ hπ in
/-- The main theorem for `P`-alcove elements, for the Iwahori subgroup as the first step of its
filtration. -/
private theorem exists_twistedConjugate_eq_levi_mul {α : Type*} [LinearOrder α] {ν : Fin n → α}
    (hu : v u.val = exp (-1)) (hν : ∀ i j, ν (w.right i) ≤ ν (w.right j) ↔ ν i ≤ ν j)
    (hc : ∀ i j, ν i < ν j → lev (w.right i) (w.right j) ≤
      lev i j + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    {x : GL (Fin n) L} (hx : x ∈ iwahoriStep O L n 0) :
    ∃ g ∈ iwahoriStep O L n 0, ∃ a ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0,
      (GeneralLinearGroup.map σ).twistedConjugate (x * iwahoriWeylLift u w) g =
        a * iwahoriWeylLift u w := by
  have hF := isIwahoriFiltration_iwahoriStep (O := O) (L := L) ν
  -- Lang's theorem on the steps of the two unipotent radicals
  have hU (k : ℕ) := langSurjOn_unitriangular hσ ν
    (K := leviSubgroup ν L ⊓ iwahoriStep O L n 0) (m := iwahoriWeylLift u w) k fun y hy a ha ↦
      surjOn_le hσ hπ hφπ hf hφ hu k (r := fun i j ↦ ν i ≤ ν j) hc
        (fun i j h ↦ not_le.1 fun h' ↦ h.not_ge ((hν j i).1 h')) (fun _ _ _ ↦ lt_of_le_of_lt)
        (fun _ _ _ ↦ lt_of_lt_of_le) (val_mem_box_unitriangular hy) (val_mem_box_levi_mono ha)
        (val_mem_box_levi_mono (inv_mem ha))
  have hV (k : ℕ) := langSurjOn_unitriangular hσ (toDual ∘ ν)
    (K := leviSubgroup ν L ⊓ iwahoriStep O L n 0) (m := iwahoriWeylLift u w) k fun y hy a ha ↦
      surjOn_ge hσ hf hφ hπ hφπ hu k (r := fun i j ↦ ν j ≤ ν i) (s := fun i j ↦ ν j < ν i)
        (fun i j h ↦ lev_ge (ne_of_apply_ne ν h.ne') (hc j i h))
        (fun i j h ↦ not_le.1 fun h' ↦ h.not_ge ((hν i j).2 h')) (fun _ _ _ h h' ↦ h'.trans_le h)
        (fun _ _ _ h h' ↦ h'.trans_lt h)
        (box_mono (fun _ _ h ↦ ⟨toDual_le_toDual.1 h, le_rfl⟩)
          (val_mem_box_unitriangular (inv_mem hy)))
        (box_mono (fun _ _ h ↦ ⟨h.ge, le_rfl⟩) (val_mem_box_levi ha))
        (box_mono (fun _ _ h ↦ ⟨h.ge, le_rfl⟩) (val_mem_box_levi (inv_mem ha)))
  set T : Set (GL (Fin n) L) :=
    {t | ∃ a ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0, t = a * iwahoriWeylLift u w}
  have hT : ∀ b ∈ leviSubgroup ν L ⊓ iwahoriStep O L n 0, ∀ t ∈ T, b * t ∈ T := by
    rintro b hb _ ⟨a, ha, rfl⟩
    exact ⟨b * a, mul_mem hb ha, (mul_assoc _ _ _).symm⟩
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact ⟨1, one_mem _, 1, one_mem _, Subsingleton.elim _ _⟩
  obtain ⟨g, hg, a, ha, h⟩ := exists_twistedConjugate_mem_of_forall_exists_prod_inv_mul_mem
    (F := fun k ↦ iwahoriStep O L n (n * k)) (σ := GeneralLinearGroup.map σ) (T := T)
    (fun g hg ↦ by
      choose h hh hhg using hg
      obtain ⟨x, hx⟩ := exists_forall_prod_inv_mul_mem_iwahoriFiltration
        (fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h hn) hh
      refine ⟨GeneralLinearGroup.map (algebraMap O L) x, fun k ↦ ⟨_, hx k, ?_⟩⟩
      simp [map_list_prod, List.map_map, comp_def, hhg])
    (fun y hy ↦ exists_eq_mul_iwahoriWeylLift hσ hπ hφπ hu hy)
    (fun k y hy ↦ hF.exists_twistedConjugate_mem_mul hT (hU k) (hV k) hy _)
    (Set.mul_mem_mul (by simpa using hx) ⟨1, one_mem _, (one_mul _).symm⟩)
  exact ⟨g, by simpa using hg, a, ha, h⟩

include hσ hf hφ hφπ hπ in
/-- **`P`-alcove elements of `GL_n`.** Let `I` be the upper triangular Iwahori subgroup of
`GL_n(L)`, and let `m` be the monomial lift of an element `w` of the Iwahori–Weyl group for a
uniformizer. Let `ν` be a labelling of the indices whose order is invariant under the permutation of
`w`, and let `M` be the Levi subgroup of the matrices supported at the `(i, j)` with `ν i = ν j`.
Suppose that conjugation by `m` maps the part of `I` at the position `(i, j)` into `I`, for all `i`
and `j` with `ν i < ν j`. Then every element of `I m I` is `σ`-conjugate under `I` to an element of
`(M ∩ I) m`. -/
theorem exists_twistedConjugate_eq_mul_iwahoriWeylLift_of_forall_ite_le {α : Type*} [LinearOrder α]
    {ν : Fin n → α} (hu : (u : L) = algebraMap O L π)
    (hν : ∀ i j, ν (w.right i) ≤ ν (w.right j) ↔ ν i ≤ ν j)
    (hc : ∀ i j, ν i < ν j → (if w.right j < w.right i then 1 else 0) ≤
      (if j < i then 1 else 0) + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    {x : GL (Fin n) L}
    (hx : x ∈ DoubleCoset.doubleCoset (iwahoriWeylLift u w)
      ((iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)))
      ((iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)))) :
    ∃ g ∈ (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)),
      ∃ a ∈ leviSubgroup ν L ⊓ (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)),
        (GeneralLinearGroup.map σ).twistedConjugate x g = a * iwahoriWeylLift u w := by
  obtain ⟨g₁, hg₁, y, hy, h₁⟩ := exists_twistedConjugate_eq_mul_of_mem_doubleCoset
    (map_map_algebraMap_iwahori_of_residue_eq_pow (Fin n) hσ hφ hπ.maximalIdeal_eq hφπ).ge hx
  rw [← iwahoriStep_zero] at hg₁ hy ⊢
  obtain ⟨g₂, hg₂, a, ha, h₂⟩ := exists_twistedConjugate_eq_levi_mul hσ hf hφ hπ hφπ
    (hu ▸ IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ) hν
    (fun i j h ↦ by simpa only [lev] using hc i j h) hy
  exact ⟨g₁ * g₂, mul_mem hg₁ hg₂, a, ha, by rw [← twistedConjugate_twistedConjugate, h₁, h₂]⟩

include hσ hf hφ hφπ hπ in
/-- **Fundamental elements of `GL_n`.** Let `I` be the upper triangular Iwahori subgroup of
`GL_n(L)`, and let `m` be the monomial lift of an element `w` of the Iwahori–Weyl group for a
uniformizer. Let `ν` be a labelling of the indices whose order is invariant under the permutation of
`w`. Suppose that `m` is fundamental for the parabolic subgroup of `ν`: conjugation by `m` maps the
part of `I` at the position `(i, j)` into `I`, for all `i` and `j` with `ν i ≤ ν j`. Then every
element of `I m I` is `σ`-conjugate to `m` by an element of `I`. For `ν` the Newton point of `w` the
last condition says that `w` is straight
(`TauCeti.GeneralLinear.isStraight_diagonalExtendedAffineWeylGroupMulEquiv_iff`). -/
theorem exists_twistedConjugate_eq_iwahoriWeylLift_of_forall_ite_le {α : Type*} [LinearOrder α]
    {ν : Fin n → α} (hu : (u : L) = algebraMap O L π)
    (hν : ∀ i j, ν (w.right i) ≤ ν (w.right j) ↔ ν i ≤ ν j)
    (hc : ∀ i j, ν i ≤ ν j → (if w.right j < w.right i then 1 else 0) ≤
      (if j < i then 1 else 0) + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    {x : GL (Fin n) L}
    (hx : x ∈ DoubleCoset.doubleCoset (iwahoriWeylLift u w)
      ((iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)))
      ((iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)))) :
    ∃ g ∈ (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)),
      (GeneralLinearGroup.map σ).twistedConjugate x g = iwahoriWeylLift u w := by
  obtain ⟨g₁, hg₁, a, ha, h₁⟩ := exists_twistedConjugate_eq_mul_iwahoriWeylLift_of_forall_ite_le
    hσ hf hφ hπ hφπ hu hν (fun i j h ↦ hc i j h.le) hx
  rw [← iwahoriStep_zero] at hg₁ ha ⊢
  -- Lang's theorem on the Levi part
  obtain ⟨g₂, hg₂, h₂⟩ := exists_twist_eq_self (w := w) hσ hf hφ hπ hφπ
    (hu ▸ IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ)
    (fun i j ↦ by simp only [le_antisymm_iff, hν])
    (fun i j h ↦ by simpa only [lev] using hc i j h.le) ha
  refine ⟨g₁ * g₂, mul_mem hg₁ hg₂.2, ?_⟩
  rw [← twistedConjugate_twistedConjugate, h₁]
  exact twistedConjugate_eq_of_twist_eq hσ h₂

include hσ hf hφ hφπ hπ in
/-- **Congruent elements of the Levi part are `σ`-conjugate.** Let `I` be the upper triangular
Iwahori subgroup of `GL_n(L)`, and let `m` be the monomial lift of an element `w` of the
Iwahori–Weyl group for the uniformizer `π`. Let `ν` be a labelling of the indices such that the
permutation of `w` preserves the relation `ν i = ν j`, and let `M` be the Levi subgroup of the
matrices supported at the `(i, j)` with `ν i = ν j`. Let `J` be the set of the matrices supported at
these positions whose entry at `(i, j)` is divisible by `π ^ e i j`. Suppose that `J` is a two-sided
ideal of the Iwahori order of `M`, that `e i i ≠ 0` for all `i`, so that `J` is contained in the
radical of this order, and that conjugation with `m` maps `J` into itself. If `x` and `x'` are
elements of `M ∩ I` with `x - x' ∈ J`, then `x m` is `σ`-conjugate to `x' m` by an element `g` of
`M ∩ I` with `g - 1 ∈ J`. -/
theorem exists_twistedConjugate_mul_iwahoriWeylLift_eq_of_sub_eq {α : Type*} {ν : Fin n → α}
    (hu : (u : L) = algebraMap O L π) (hν : ∀ i j, ν (w.right i) = ν (w.right j) ↔ ν i = ν j)
    {e : Fin n → Fin n → ℕ} (he : ∀ i, e i i ≠ 0)
    (hl : ∀ i j l, ν i = ν j → ν j = ν l → e i l ≤ (if j < i then 1 else 0) + e j l)
    (hr : ∀ i j l, ν i = ν j → ν j = ν l → e i l ≤ e i j + if l < j then 1 else 0)
    (hc : ∀ i j, ν i = ν j → (e (w.right i) (w.right j) : ℤ) ≤
      e i j + (w.left (w.right j)).toAdd - (w.left (w.right i)).toAdd)
    {x x' : GL (Fin n) L}
    (hx : x ∈ leviSubgroup ν L ⊓ (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)))
    (hx' : x' ∈ leviSubgroup ν L ⊓
      (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)))
    (h : ∀ i j, ∃ c, x i j - x' i j = algebraMap O L (π ^ e i j * c)) :
    ∃ g ∈ leviSubgroup ν L ⊓ (iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L)),
      (∀ i j, ∃ c, (g.val - 1) i j = algebraMap O L (π ^ e i j * c)) ∧
      (GeneralLinearGroup.map σ).twistedConjugate (x * iwahoriWeylLift u w) g =
        x' * iwahoriWeylLift u w := by
  have hu' := hu ▸ IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ
  rw [← iwahoriStep_zero] at hx hx' ⊢
  have he₀ (i j : Fin n) (hij : ν i = ν j) : lev i j ≤ e i j := by
    have h := (Nat.pos_of_ne_zero (he j)).trans_le (hl j i j hij.symm hij)
    simp only [lev]
    split_ifs at h ⊢ <;> omega
  let e' (i j : Fin n) : ℤ := e i j
  let s (i j : Fin n) : Prop := ν i = ν j
  have hl' (i j l) (hij : s i j) (hjl : s j l) : s i l ∧ e' i l ≤ lev i j + e' j l := by
    refine ⟨hij.trans hjl, ?_⟩
    simp only [lev, e']
    exact_mod_cast hl i j l hij hjl
  have hr' (i j l) (hij : s i j) (hjl : s j l) : s i l ∧ e' i l ≤ e' i j + lev j l := by
    refine ⟨hij.trans hjl, ?_⟩
    simp only [lev, e']
    exact_mod_cast hr i j l hij hjl
  -- the element `x x'⁻¹` is congruent to `1`
  have hmem : 1 - (x * x'⁻¹).val ∈ box O L e' s := by
    have h₁ : x'.val - x.val ∈ box O L e' s := fun i j ↦ by
      refine ⟨(sub_mem (val_mem_box_levi hx') (val_mem_box_levi hx) i j).1, ?_⟩
      rw [Matrix.sub_apply, Valuation.map_sub_swap]
      exact (IsDiscreteValuationRing.valuation_le_exp_neg_iff_exists_eq_algebraMap L hπ).2 (h i j)
    have := mul_mem_box hr' h₁ (val_mem_box_levi (inv_mem hx'))
    rwa [sub_mul, Units.mul_inv, ← Units.val_mul] at this
  obtain ⟨z, hz, hxz⟩ := surjOn_of_mapsTo hf hφ (e := e') (s := s) (fun i j ↦ by simp [e'])
    (fun z hz ↦ twist_mem_box hσ hπ hφπ (w := w) hu'
      (fun i j hij ↦ ⟨(hν i j).2 hij, hc i j hij⟩) hl' hr'
      (val_mem_box_levi (mul_mem hx (inv_mem hx'))) (val_mem_box_levi hx')
      (val_mem_box_levi (inv_mem hx')) hz) hmem
  have h1z : 1 + z ∈ box O L lev s :=
    add_mem (one_mem_box fun _ ↦ rfl) (box_mono (fun i j hij ↦ ⟨hij, he₀ i j hij⟩) hz)
  obtain ⟨g, hg, hgz⟩ := exists_val_eq h1z fun i ↦ by
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    refine Valuation.map_one_add_of_lt _ ((hz i i).2.trans_lt ?_)
    rw [← exp_zero, exp_lt_exp, neg_lt_zero, Nat.cast_pos]
    exact Nat.pos_of_ne_zero (he i)
  refine ⟨g, ⟨(mem_leviSubgroup ν).2 fun i j hij ↦ ?_, hg⟩, fun i j ↦
    (IsDiscreteValuationRing.valuation_le_exp_neg_iff_exists_eq_algebraMap L hπ).1 ?_, ?_⟩
  · rw [hgz]
    exact not_not.1 fun h ↦ hij ((h1z i j).1 h)
  · rw [hgz, add_sub_cancel_left]
    exact (hz i j).2
  · have hfix : twist hσ (x * x'⁻¹).val (x' * iwahoriWeylLift u w) g.val = g.val := by
      rw [hgz, map_add, twist_one, eq_add_of_sub_eq hxz]
      abel
    have := twistedConjugate_eq_of_twist_eq hσ hfix
    rwa [← mul_assoc, inv_mul_cancel_right] at this

end Box

end TauCeti.ADLV
