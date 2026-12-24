/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.RankOne.OppositeRoot
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Lattice stabilizers in the rank-one unitary group

Let `σ` be an involution of a commutative ring `R`, let `O` be a subring of `R`, and let `G` be the
group of determinant-one isometries of the signed reversal form
`Q = !![0, 0, 1; 0, -1, 0; 1, 0, 0]` relative to `σ` (`TauCeti.UnitaryRankOne.Group`). For units
`s₀, s₁, s₂` of `R` this file considers the stabilizer `P` in `G` of the lattice `⊕ sᵢ O`, that is
`G ∩ diag(s) SL₃(O) diag(s)⁻¹`.

Let `ϖ ∈ O` be a unit of `R` with `σ(ϖ) = -ϖ`, and let `t = diag(ϖ, -1, -ϖ⁻¹)` be the torus element
with parameter `ϖ`. The example to keep in mind is `O = k⟦ϖ⟧` in `R = k((ϖ))`. For `a ∈ O` with
`σ(a) = a` there are two lower root elements of interest:

* for `s = (1, 1, 1)`, the element with parameters `(0, -ϖ⁻¹ a)`;
* for `s = (1, 1, ϖ)`, the element with parameters `(-a, a² / 2)`, if `2` is a unit of `O`.

In both cases, the element lies in the double coset `P t P` if `a` is a unit of `O`, by the explicit
factorization `TauCeti.UnitaryRankOne.lowerRootHom_eq_mul`. Conversely, if it lies in this double
coset, then `ϖ` and `a` are coprime in `O`. No assumption on `O` is needed, so
this applies to rings of Laurent series with arbitrary coefficients.

## Main definitions

* `TauCeti.UnitaryRankOne.latticeStabilizer`: the stabilizer of `⊕ sᵢ O`.

## Main results

* `TauCeti.UnitaryRankOne.mem_latticeStabilizer_iff`: membership in terms of matrix entries.
* `TauCeti.UnitaryRankOne.lowerRootHom_neg_inv_mul_mem_doubleCoset` and
  `TauCeti.UnitaryRankOne.lowerRootHom_sq_mem_doubleCoset`: the two root elements lie in `P t P`
  when `a` is a unit.
* `TauCeti.UnitaryRankOne.isCoprime_of_neg_inv_mul_mem_doubleCoset` and
  `TauCeti.UnitaryRankOne.isCoprime_of_sq_mem_doubleCoset`: the converses.

## References

* M. Kisin and R. Zhou, *Independence of `ℓ` for Frobenius conjugacy classes attached to abelian
  varieties*, proof of Proposition 5.2.3, Cases 2 and 3. The two root elements are the ones used
  there, written for the form `Q`: conjugation by `diag(1, 1, -1)` takes `Q` to the form with
  matrix `!![0, 0, 1; 0, 1, 0; 1, 0, 0]`.
-/

public section

open Matrix

namespace TauCeti.UnitaryRankOne

variable {R : Type*} [CommRing R] {σ : R →+* R} {O : Subring R} {s : Fin 3 → Rˣ}

/-! ### The stabilizer of a lattice -/

variable (σ O s) in
/-- The **stabilizer of the lattice `⊕ sᵢ O`** in the rank-one unitary group, for a subring `O` of
`R` and units `sᵢ` of `R`: the isometries `g` such that `diag(s)⁻¹ g diag(s)` lies in `SL₃(O)`. For
`s = 1` these are the isometries with entries in `O`. -/
def latticeStabilizer : Subgroup (UnitaryRankOne.Group R σ) :=
  ((SpecialLinearGroup.map O.subtype).range.map SpecialLinearGroup.toGL).comap <|
    (MulAut.conj (GeneralLinearGroup.diagonal s)⁻¹).toMonoidHom.comp <|
      SpecialLinearGroup.toGL.comp (Subgroup.subtype _)

/-- An isometry stabilizes the lattice `⊕ sᵢ O` exactly when the entries `sᵢ⁻¹ gᵢⱼ sⱼ` lie in `O`.
The inverse needs no condition, because the determinant is one. -/
theorem mem_latticeStabilizer_iff {g : UnitaryRankOne.Group R σ} :
    g ∈ latticeStabilizer σ O s ↔ ∀ i j, (↑(s i)⁻¹ : R) *
      ((g : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) i j * s j ∈ O := by
  set h : GL (Fin 3) R := (GeneralLinearGroup.diagonal s)⁻¹ * SpecialLinearGroup.toGL g.val *
    GeneralLinearGroup.diagonal s with hh
  have hent (i j : Fin 3) : (h : Matrix (Fin 3) (Fin 3) R) i j = (↑(s i)⁻¹ : R) *
      ((g : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) i j * s j := by
    rw [hh, diagGL_inv_mul_mul_apply, SpecialLinearGroup.coe_GL_coe_matrix]
  have hmem : g ∈ latticeStabilizer σ O s ↔
      h ∈ (SpecialLinearGroup.map (n := Fin 3) O.subtype).range.map SpecialLinearGroup.toGL := by
    simp [latticeStabilizer, hh]
  obtain ⟨h', hh'⟩ : ∃ h' : SpecialLinearGroup (Fin 3) R, SpecialLinearGroup.toGL h' = h :=
    ⟨⟨h, by rw [← GeneralLinearGroup.val_det_apply, hh]; simp⟩, Units.ext rfl⟩
  rw [hmem, ← hh', Subgroup.mem_map_iff_mem SpecialLinearGroup.toGL_injective,
    SpecialLinearGroup.mem_range_map_iff O.subtype_injective, Subring.range_subtype]
  simp only [← hent, ← hh', SpecialLinearGroup.coe_GL_coe_matrix]

/-- An upper root element stabilizes the lattice `⊕ sᵢ O` exactly when its three rescaled entries
lie in `O`. -/
theorem upperRootHom_mem_latticeStabilizer_iff {a : HeisenbergGroup.unitarySubgroup σ} :
    upperRootHom R σ a ∈ latticeStabilizer σ O s ↔
      (↑(s 0)⁻¹ : R) * (a : HeisenbergGroup R).x * s 1 ∈ O ∧
      (↑(s 0)⁻¹ : R) * (a : HeisenbergGroup R).z * s 2 ∈ O ∧
      (↑(s 1)⁻¹ : R) * σ (a : HeisenbergGroup R).x * s 2 ∈ O := by
  simp [mem_latticeStabilizer_iff, HeisenbergGroup.toMatrix_apply, Fin.forall_fin_succ, and_assoc,
    zero_mem, one_mem]

/-- A lower root element stabilizes the lattice `⊕ sᵢ O` exactly when its three rescaled entries
lie in `O`. -/
theorem lowerRootHom_mem_latticeStabilizer_iff {a : HeisenbergGroup.unitarySubgroup σ} :
    lowerRootHom R σ a ∈ latticeStabilizer σ O s ↔
      (↑(s 1)⁻¹ : R) * σ (a : HeisenbergGroup R).x * s 0 ∈ O ∧
      (↑(s 2)⁻¹ : R) * (a : HeisenbergGroup R).z * s 0 ∈ O ∧
      (↑(s 2)⁻¹ : R) * (a : HeisenbergGroup R).x * s 1 ∈ O := by
  simp [mem_latticeStabilizer_iff, coe_lowerRootHom, Fin.forall_fin_succ, zero_mem, one_mem]

/-- The torus element with parameter `t` stabilizes the lattice `⊕ sᵢ O` exactly when its diagonal
entries lie in `O`, whatever the `sᵢ` are. -/
theorem torusHom_mem_latticeStabilizer_iff (hσ : Function.Involutive σ) {t : Rˣ} :
    torusHom R σ hσ t ∈ latticeStabilizer σ O s ↔
      (t : R) ∈ O ∧ σ t * ↑t⁻¹ ∈ O ∧ σ ↑t⁻¹ ∈ O := by
  have h (i : Fin 3) (x : R) : (↑(s i)⁻¹ : R) * x * s i = x := by
    rw [mul_right_comm, Units.inv_mul, one_mul]
  simp [mem_latticeStabilizer_iff, Fin.forall_fin_succ, zero_mem, h]

/-- The product of the torus element with parameter `t` and the Weyl representative stabilizes the
lattice `⊕ sᵢ O` exactly when its three rescaled entries lie in `O`. -/
theorem torusHom_mul_weyl_mem_latticeStabilizer_iff (hσ : Function.Involutive σ) {t : Rˣ} :
    torusHom R σ hσ t * weyl R σ ∈ latticeStabilizer σ O s ↔
      (↑(s 0)⁻¹ : R) * t * s 2 ∈ O ∧ σ t * ↑t⁻¹ ∈ O ∧ (↑(s 2)⁻¹ : R) * σ ↑t⁻¹ * s 0 ∈ O := by
  have h (i : Fin 3) (x : R) : (↑(s i)⁻¹ : R) * x * s i = x := by
    rw [mul_right_comm, Units.inv_mul, one_mul]
  simp [mem_latticeStabilizer_iff, Matrix.mul_apply, Fin.sum_univ_three, Fin.forall_fin_succ,
    diagonal_apply, zero_mem, h]

/-! ### Lower root elements in the double coset of a torus element -/

private theorem map_inv_of_map_eq {u : Rˣ} (hu : σ u = u) : σ ↑u⁻¹ = ↑u⁻¹ := by
  have h : Units.map (σ : R →* R) u = u := Units.ext hu
  simpa using congrArg (fun v : Rˣ ↦ (↑v⁻¹ : R)) h

private theorem map_inv_of_map_eq_neg {u : Rˣ} (hu : σ u = -u) : σ ↑u⁻¹ = -↑u⁻¹ := by
  have h : Units.map (σ : R →* R) u = -u := Units.ext hu
  simpa using congrArg (fun v : Rˣ ↦ (↑v⁻¹ : R)) h

private theorem map_invOf_two [Invertible (2 : R)] : σ ⅟2 = ⅟2 :=
  map_inv_of_map_eq (u := unitOfInvertible 2) (map_ofNat σ 2)

/-- If the factors of `TauCeti.UnitaryRankOne.lowerRootHom_eq_mul` stabilize the lattice up to the
torus element with parameter `ϖ`, then the lower root element lies in the double coset of that
torus element. -/
private theorem lowerRootHom_mem_doubleCoset (hσ : Function.Involutive σ) (ϖ : Rˣ) {x z : R}
    (hz : z + σ z = x * σ x) (y : Rˣ) (hy : (y : R) = z)
    (h₁ : ↑(s 0)⁻¹ * (x * σ ↑y⁻¹) * s 1 ∈ O) (h₂ : (↑(s 0)⁻¹ : R) * ↑y⁻¹ * s 2 ∈ O)
    (h₃ : ↑(s 1)⁻¹ * (σ x * ↑y⁻¹) * s 2 ∈ O) (h₄ : ↑(s 0)⁻¹ * (x * ↑y⁻¹) * s 1 ∈ O)
    (h₅ : ↑(s 1)⁻¹ * (σ x * σ ↑y⁻¹) * s 2 ∈ O)
    (h₆ : torusHom R σ hσ (ϖ⁻¹ * (Units.map (σ : R →* R) y)⁻¹) * weyl R σ ∈
      latticeStabilizer σ O s) :
    lowerRootHom R σ (HeisenbergGroup.unitaryMk σ hσ x z hz) ∈
      DoubleCoset.doubleCoset (torusHom R σ hσ ϖ) (latticeStabilizer σ O s)
        (latticeStabilizer σ O s) := by
  subst hy
  rw [lowerRootHom_eq_mul hσ x y hz, ← mul_inv_cancel_left ϖ (Units.map (σ : R →* R) y)⁻¹, map_mul,
    ← mul_assoc, mul_assoc _ _ (weyl R σ), mul_assoc _ _ (upperRootHom R σ _)]
  refine DoubleCoset.mem_doubleCoset.mpr ⟨_, upperRootHom_mem_latticeStabilizer_iff.mpr ?_, _,
    mul_mem h₆ (upperRootHom_mem_latticeStabilizer_iff.mpr ?_), rfl⟩
  · simpa [hσ _] using ⟨h₁, h₂, h₃⟩
  · simpa using ⟨h₄, h₂, h₅⟩

/-- The parameters `(0, -ϖ⁻¹ a)` satisfy the equation of the unitary root group. -/
theorem neg_inv_mul_add_map {ϖ : Rˣ} (hσϖ : σ ϖ = -ϖ) {a : R} (hσa : σ a = a) :
    -(↑ϖ⁻¹ * a) + σ (-(↑ϖ⁻¹ * a)) = 0 * σ 0 := by
  simp [map_inv_of_map_eq_neg hσϖ, hσa]

/-- The parameters `(-a, a² / 2)` satisfy the equation of the unitary root group. -/
theorem invOf_two_mul_sq_add_map [Invertible (2 : R)] {a : R} (hσa : σ a = a) :
    ⅟2 * a ^ 2 + σ (⅟2 * a ^ 2) = -a * σ (-a) := by
  rw [map_mul, map_pow, map_neg, hσa, map_invOf_two]
  linear_combination a ^ 2 * mul_invOf_self (2 : R)

/-- Let `ϖ ∈ O` be a unit of `R` with `σ(ϖ) = -ϖ`, and let `a` be a unit of `O` fixed by `σ`. The
lower root element with parameters `(0, -ϖ⁻¹ a)` lies in the double coset of the torus element with
parameter `ϖ` for the isometries with entries in `O`. -/
theorem lowerRootHom_neg_inv_mul_mem_doubleCoset (hσ : Function.Involutive σ) {ϖ : Rˣ}
    (hϖ : (ϖ : R) ∈ O) (hσϖ : σ ϖ = -ϖ) {a : Rˣ} (ha : (a : R) ∈ O) (ha' : (↑a⁻¹ : R) ∈ O)
    (hσa : σ a = a) :
    lowerRootHom R σ (HeisenbergGroup.unitaryMk σ hσ 0 (-(↑ϖ⁻¹ * (a : R)))
        (neg_inv_mul_add_map hσϖ hσa)) ∈
      DoubleCoset.doubleCoset (torusHom R σ hσ ϖ) (latticeStabilizer σ O 1)
        (latticeStabilizer σ O 1) := by
  have hy : ϖ⁻¹ * (Units.map (σ : R →* R) (-(ϖ⁻¹ * a)))⁻¹ = a⁻¹ := by
    have : Units.map (σ : R →* R) (-(ϖ⁻¹ * a)) = ϖ⁻¹ * a := by
      ext; simp [map_inv_of_map_eq_neg hσϖ, hσa]
    rw [this, _root_.mul_inv_rev, mul_left_comm, inv_inv, inv_mul_cancel, mul_one]
  refine lowerRootHom_mem_doubleCoset hσ ϖ _ (-(ϖ⁻¹ * a)) (by simp) (by simp [zero_mem]) ?_
    (by simp [zero_mem]) (by simp [zero_mem]) (by simp [zero_mem]) ?_
  · simpa [Units.inv_neg] using mul_mem ha' hϖ
  · rw [hy, torusHom_mul_weyl_mem_latticeStabilizer_iff]
    simpa [hσa, map_inv_of_map_eq hσa, one_mem] using ⟨ha', ha⟩

/-- Let `ϖ ∈ O` be a unit of `R` with `σ(ϖ) = -ϖ`, and let `a` be a unit of `O` fixed by `σ`. If `2`
is a unit of `O`, then the lower root element with parameters `(-a, a² / 2)` lies in the double
coset of the torus element with parameter `ϖ` for the stabilizer of the lattice `O ⊕ O ⊕ ϖ O`. -/
theorem lowerRootHom_sq_mem_doubleCoset (hσ : Function.Involutive σ) [Invertible (2 : R)]
    (h2 : ⅟(2 : R) ∈ O) {ϖ : Rˣ} (hϖ : (ϖ : R) ∈ O) (hσϖ : σ ϖ = -ϖ) {a : Rˣ} (ha : (a : R) ∈ O)
    (ha' : (↑a⁻¹ : R) ∈ O) (hσa : σ a = a) :
    lowerRootHom R σ (HeisenbergGroup.unitaryMk σ hσ (-a) (⅟2 * (a : R) ^ 2)
        (invOf_two_mul_sq_add_map hσa)) ∈
      DoubleCoset.doubleCoset (torusHom R σ hσ ϖ) (latticeStabilizer σ O ![1, 1, ϖ])
        (latticeStabilizer σ O ![1, 1, ϖ]) := by
  have h2' : (2 : R) ∈ O := ofNat_mem O 2
  have hσi : σ ↑a⁻¹ = ↑a⁻¹ := map_inv_of_map_eq hσa
  obtain ⟨y, hy, hyi⟩ : ∃ y : Rˣ, (y : R) = ⅟2 * (a : R) ^ 2 ∧ (↑y⁻¹ : R) = 2 * ↑a⁻¹ ^ 2 :=
    ⟨(unitOfInvertible 2)⁻¹ * a ^ 2, by simp, by simp [mul_comm]⟩
  have hσy : σ ↑y⁻¹ = 2 * ↑a⁻¹ ^ 2 := by simp [hyi, hσi, map_ofNat]
  have hay : (a : R) * (2 * ↑a⁻¹ ^ 2) = 2 * ↑a⁻¹ := by
    linear_combination 2 * (↑a⁻¹ : R) * a.mul_inv
  refine lowerRootHom_mem_doubleCoset hσ ϖ _ y hy ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [hσy, hay] using mul_mem h2' ha'
  · simpa [hyi] using mul_mem (mul_mem h2' (pow_mem ha' 2)) hϖ
  · simpa [hyi, hσa, hay] using mul_mem (mul_mem h2' ha') hϖ
  · simpa [hyi, hay] using mul_mem h2' ha'
  · simpa [hσy, hσa, hay] using mul_mem (mul_mem h2' ha') hϖ
  · rw [torusHom_mul_weyl_mem_latticeStabilizer_iff]
    have h₁ : (↑ϖ⁻¹ : R) * (2 * ↑a⁻¹ ^ 2) * ϖ = 2 * ↑a⁻¹ ^ 2 := by
      rw [mul_right_comm, Units.inv_mul, one_mul]
    have h₂ : (↑ϖ⁻¹ : R) * (2 * ↑a⁻¹ ^ 2) * (⅟2 * (a : R) ^ 2 * ϖ) = 1 := by
      have := a.inv_mul
      have := invOf_mul_self (2 : R)
      grind
    have h₃ : (↑ϖ⁻¹ : R) * (⅟2 * (a : R) ^ 2 * ϖ) = ⅟2 * (a : R) ^ 2 := by
      rw [mul_left_comm, Units.inv_mul, mul_one]
    simpa [hy, hyi, hσi, hσa, hσϖ, map_ofNat, map_inv_of_map_eq_neg hσϖ, map_invOf_two, h₁, h₂, h₃,
      one_mem] using ⟨mul_mem h2' (pow_mem ha' 2), mul_mem h2 (pow_mem ha 2)⟩

/-- Let `ϖ` be a unit of `R` with `σ(ϖ) = -ϖ`, and let `J` be an ideal of `O` that contains the
rescaled entries `ϖ sᵢ⁻¹ gᵢⱼ sⱼ` of an element `g` of the double coset of the torus element with
parameter `ϖ`. Then `J` is the unit ideal, because the torus element has the entry `-ϖ⁻¹`. -/
theorem eq_top_of_mem_doubleCoset (hσ : Function.Involutive σ) {ϖ : Rˣ} (hσϖ : σ ϖ = -ϖ)
    {g : UnitaryRankOne.Group R σ}
    (hg : g ∈ DoubleCoset.doubleCoset (torusHom R σ hσ ϖ) (latticeStabilizer σ O s)
      (latticeStabilizer σ O s)) {J : Ideal O}
    (hJ : ∀ i j, ∃ c ∈ J, (c : R) = ϖ * (↑(s i)⁻¹ *
      ((g : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) i j * s j)) : J = ⊤ := by
  obtain ⟨p, hp, q, hq, hg⟩ := DoubleCoset.mem_doubleCoset.mp hg
  choose c hcJ hc using hJ
  have hp' := mem_latticeStabilizer_iff.mp (inv_mem hp)
  have hq' := mem_latticeStabilizer_iff.mp (inv_mem hq)
  have ht : torusHom R σ hσ ϖ = p⁻¹ * g * q⁻¹ := by rw [hg]; group
  generalize p⁻¹ = p' at hp' ht
  generalize q⁻¹ = q' at hq' ht
  have ht₂ := congrFun₂ (congrArg (fun g : UnitaryRankOne.Group R σ ↦
    ((g : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)) ht) 2 2
  have key : (-1 : O) = ∑ j, (∑ i, ⟨_, hp' 2 i⟩ * c i j) * ⟨_, hq' j 2⟩ := by
    apply Subtype.ext
    have h : (-1 : R) = ϖ * (↑(s 2)⁻¹ * ((torusHom R σ hσ ϖ : SpecialLinearGroup (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) 2 2 * s 2) := by
      rw [mul_right_comm _ _ (s 2 : R), Units.inv_mul, one_mul]
      simp [coe_torusHom, map_inv_of_map_eq_neg hσϖ]
    push_cast
    rw [h, ht₂]
    simp only [coe_mul, Matrix.mul_apply, hc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have h₁ := (s i).mul_inv
    have h₂ := (s j).mul_inv
    grind
  rw [Ideal.eq_top_iff_one, ← neg_mem_iff, key]
  exact J.sum_mem fun j _ ↦ J.mul_mem_right _ (J.sum_mem fun i _ ↦ J.mul_mem_left _ (hcJ i j))

/-- Let `ϖ` be a unit of `R` with `ϖ ∈ O` and `σ(ϖ) = -ϖ`, and let `a ∈ O` be fixed by `σ`. If the
lower root element with parameters `(0, -ϖ⁻¹ a)` lies in the double coset of the torus element with
parameter `ϖ` for the isometries with entries in `O`, then `ϖ` and `a` are coprime in `O`. -/
theorem isCoprime_of_neg_inv_mul_mem_doubleCoset (hσ : Function.Involutive σ) {ϖ : Rˣ}
    (hϖ : (ϖ : R) ∈ O) (hσϖ : σ ϖ = -ϖ) {a : R} (ha : a ∈ O) (hσa : σ a = a)
    (h : lowerRootHom R σ (HeisenbergGroup.unitaryMk σ hσ 0 (-(↑ϖ⁻¹ * a))
        (neg_inv_mul_add_map hσϖ hσa)) ∈
      DoubleCoset.doubleCoset (torusHom R σ hσ ϖ) (latticeStabilizer σ O 1)
        (latticeStabilizer σ O 1)) :
    IsCoprime (⟨ϖ, hϖ⟩ : O) ⟨a, ha⟩ := by
  rw [IsCoprime, ← Ideal.mem_span_pair, ← Ideal.eq_top_iff_one]
  refine eq_top_of_mem_doubleCoset hσ hσϖ h fun i j ↦ ?_
  have hϖJ : (⟨ϖ, hϖ⟩ : O) ∈ Ideal.span {⟨ϖ, hϖ⟩, ⟨a, ha⟩} := Ideal.subset_span (by simp)
  have haJ : (⟨a, ha⟩ : O) ∈ Ideal.span {⟨ϖ, hϖ⟩, ⟨a, ha⟩} := Ideal.subset_span (by simp)
  refine ⟨!![⟨ϖ, hϖ⟩, 0, 0; 0, ⟨ϖ, hϖ⟩, 0; -⟨a, ha⟩, 0, ⟨ϖ, hϖ⟩] i j, ?_, ?_⟩ <;>
    fin_cases i <;> fin_cases j <;>
    simp [coe_lowerRootHom, hϖJ, haJ]

/-- Let `ϖ` be a unit of `R` with `ϖ ∈ O` and `σ(ϖ) = -ϖ`, and let `a ∈ O` be fixed by `σ`. Let `2`
be a unit of `O`. If the lower root element with parameters `(-a, a² / 2)` lies in the double coset
of the torus element with parameter `ϖ` for the stabilizer of the lattice `O ⊕ O ⊕ ϖ O`, then `ϖ`
and `a` are coprime in `O`. -/
theorem isCoprime_of_sq_mem_doubleCoset (hσ : Function.Involutive σ) [Invertible (2 : R)]
    (h2 : ⅟(2 : R) ∈ O) {ϖ : Rˣ} (hϖ : (ϖ : R) ∈ O) (hσϖ : σ ϖ = -ϖ) {a : R} (ha : a ∈ O)
    (hσa : σ a = a)
    (h : lowerRootHom R σ (HeisenbergGroup.unitaryMk σ hσ (-a) (⅟2 * a ^ 2)
        (invOf_two_mul_sq_add_map hσa)) ∈
      DoubleCoset.doubleCoset (torusHom R σ hσ ϖ) (latticeStabilizer σ O ![1, 1, ϖ])
        (latticeStabilizer σ O ![1, 1, ϖ])) :
    IsCoprime (⟨ϖ, hϖ⟩ : O) ⟨a, ha⟩ := by
  rw [IsCoprime, ← Ideal.mem_span_pair, ← Ideal.eq_top_iff_one]
  refine eq_top_of_mem_doubleCoset hσ hσϖ h fun i j ↦ ?_
  have hϖJ : (⟨ϖ, hϖ⟩ : O) ∈ Ideal.span {⟨ϖ, hϖ⟩, ⟨a, ha⟩} := Ideal.subset_span (by simp)
  have haJ : (⟨a, ha⟩ : O) ∈ Ideal.span {⟨ϖ, hϖ⟩, ⟨a, ha⟩} := Ideal.subset_span (by simp)
  refine ⟨!![⟨ϖ, hϖ⟩, 0, 0; ⟨a, ha⟩ * ⟨ϖ, hϖ⟩, ⟨ϖ, hϖ⟩, 0;
    ⟨⅟2, h2⟩ * ⟨a, ha⟩ * ⟨a, ha⟩, ⟨a, ha⟩, ⟨ϖ, hϖ⟩] i j, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [hϖJ, haJ, Ideal.mul_mem_left, -MulMemClass.mk_mul_mk]
  · fin_cases i <;> fin_cases j <;>
      simp [coe_lowerRootHom, hσa, sq, mul_assoc, mul_comm a]

end TauCeti.UnitaryRankOne
