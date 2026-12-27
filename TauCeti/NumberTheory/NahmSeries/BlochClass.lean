/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.Equations
public import TauCeti.RingTheory.BlochGroup.NegUnitTensor

/-!
# The Bloch class of a solution of the Nahm equations

Let `A` be a symmetric integral matrix and `z` a solution of the signed Nahm equations
`1 - z i = ε i * ∏ j, z j ^ A i j` with unit coordinates in a commutative ring `R`
(`TauCeti.SignedNahmEq`). The sum `∑ i, [z i]` of the symbols of its coordinates in the
pre-Bloch group `P(R)` is the *Nahm class* of `z`. Its Bloch boundary is computed from the
equations alone: `1 - z i` is the unit `ε i * ∏ j, z j ^ A i j`, so
`∂ (∑ i, [z i]) = ∑ i, (z i ∧ ε i + ∑ j, A i j • (z i ∧ z j))`, and as `A` is symmetric the terms
for `(i, j)` and `(j, i)` cancel. This leaves
`∂ (∑ i, [z i]) = ∑ i, (z i ∧ ε i + A i i • (z i ∧ z i))`
(`TauCeti.SignedNahmEq.boundary_sum_preBlochSymbol`), a `2`-torsion element whatever the signs.
So the doubled class `2 • ∑ i, [z i]` always lies in the Bloch group `B(R)`
(`TauCeti.SignedNahmEq.two_nsmul_sum_preBlochSymbol_mem_blochGroup`), while the undoubled class
depends on the convention for the target of the boundary:

* in the exterior square the diagonal terms vanish, the boundary is `∑ i, z i ∧ ε i`, and for the
  unsigned equations (all `ε i = 1`) it is zero;
* in the antisymmetric tensor cokernel, the target of `TauCeti.preBloch.boundary`, the unsigned
  equations leave the diagonal class `y ∧ y` of `y = ∏ i, z i ^ A i i`, so `∑ i, [z i]` lies in
  `B(R)` exactly when `y` is a square, for instance when every diagonal entry of `A` is even;
* for the formal signs `ε i = (-1) ^ A i i` of the Nahm series the boundary is
  `∑ i, A i i • (z i ∧ -z i)`, which vanishes in the negative-unit tensor quotient
  `TauCeti.negUnitTensor` of Calegari–Garoufalidis–Zagier.

The same computation applies to the *coherent* equations `1 - y i ^ d = ε i * ∏ j, y j ^ M i j`
of a rational matrix `A` with `M = d A` integral, whose solutions give the coordinates
`x i = y i ^ d`: the boundary of `∑ i, [x i]` is `d` times the formula above
(`TauCeti.boundary_sum_preBlochSymbol_pow`). The signed equations are the case `d = 1`. Likewise,
for units `x i` with `(1 - x i) ^ d = ε i * ∏ j, x j ^ M i j`, as for the coordinates of a solution
of the equations of `A` themselves, the boundary of `d • ∑ i, [x i]` is given by the same formula
without the factor `d` (`TauCeti.boundary_nsmul_sum_preBlochSymbol`).

## Main results

* `TauCeti.boundary_sum_preBlochSymbol_pow`: the boundary of `∑ i, [y i ^ d]` for a solution of
  the coherent equations; `TauCeti.two_nsmul_sum_preBlochSymbol_pow_mem_blochGroup` and
  `TauCeti.toExterior_boundary_sum_preBlochSymbol_pow_eq_zero`: its double is a Bloch class, and
  for the unsigned equations it is an exterior-square cycle.
* `TauCeti.boundary_nsmul_sum_preBlochSymbol`: the boundary of `d • ∑ i, [x i]` when
  `(1 - x i) ^ d = ε i * ∏ j, x j ^ M i j`.
* `TauCeti.SignedNahmEq.boundary_sum_preBlochSymbol`,
  `TauCeti.SignedNahmEq.two_nsmul_sum_preBlochSymbol_mem_blochGroup`: the boundary of the Nahm
  class, and `2 • ∑ i, [z i] ∈ B(R)`.
* `TauCeti.SignedNahmEq.toExterior_boundary_sum_preBlochSymbol`,
  `TauCeti.SignedNahmEq.toExterior_boundary_sum_preBlochSymbol_eq_zero`: the boundary in the
  exterior square, which vanishes for the unsigned equations.
* `TauCeti.SignedNahmEq.boundary_sum_preBlochSymbol_of_one`,
  `TauCeti.SignedNahmEq.sum_preBlochSymbol_mem_blochGroup_iff`,
  `TauCeti.SignedNahmEq.sum_preBlochSymbol_mem_blochGroup_of_even`: for the unsigned equations
  the boundary is `y ∧ y`, and the class lies in `B(R)` exactly when `y` is a square, in
  particular when the diagonal of `A` is even.
* `TauCeti.SignedNahmEq.boundary_sum_preBlochSymbol_of_nahmSign`,
  `TauCeti.SignedNahmEq.fromAntisym_boundary_sum_preBlochSymbol_of_nahmSign`: for the formal signs
  the boundary is `∑ i, A i i • (z i ∧ -z i)`, zero in the negative-unit tensor quotient.

The file closes with the example over `𝔽₅` of the formally signed `A = 3`, whose doubled Nahm
class `2 • [3]` is a Bloch class although `[3]` is not: `TauCeti.RingTheory.BlochGroup.Basic`
computes `∂[3] = 3 ∧ 3 ≠ 0`.

## References

* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  Conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), Definition 2.1, Lemma 2.2 and §7.1.
* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §1.6, after equation (41).
-/

public section

open Additive

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [CommRing R] {ε : ι → ℤˣ}

/-! ### The coherent equations -/

section Coherent

variable {M : Matrix ι ι ℤ} {d : ℕ} {y : ι → Rˣ}

/-- If `1 - y i ^ d = ε i * ∏ j, y j ^ M i j`, then the units `y i ^ d` and
`ε i * ∏ j, y j ^ M i j` add up to `1`. -/
private theorem add_units_eq_one_of_one_sub_pow
    (hy : ∀ i, 1 - (y i : R) ^ d = ((ε i : ℤ) : R) * ↑(∏ j, y j ^ M i j)) (i : ι) :
    ((y i ^ d : Rˣ) : R) +
      ((Units.map (Int.castRingHom R : ℤ →* R) (ε i) * ∏ j, y j ^ M i j : Rˣ) : R) = 1 := by
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass,
    eq_intCast]
  rw [← hy i]
  ring

/-- **The boundary of the coherent Nahm class.** Let `M` be a symmetric integral matrix and `y` a
tuple of units with `1 - y i ^ d = ε i * ∏ j, y j ^ M i j`. Then the Bloch boundary of
`∑ i, [y i ^ d]` is `d • ∑ i, (y i ∧ ε i + M i i • (y i ∧ y i))`. -/
theorem boundary_sum_preBlochSymbol_pow (hM : M.IsSymm)
    (hy : ∀ i, 1 - (y i : R) ^ d = ((ε i : ℤ) : R) * ↑(∏ j, y j ^ M i j)) :
    preBloch.boundary R (∑ i, preBlochSymbol ((y i : R) ^ d)) =
      d • ∑ i, (antisymSquare.mk ℤ _ (ofMul (y i))
          (ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))) +
        M i i • antisymSquare.mk ℤ _ (ofMul (y i)) (ofMul (y i))) := by
  have hb (i : ι) : preBloch.boundary R (preBlochSymbol ((y i : R) ^ d)) =
      d • (antisymSquare.mk ℤ _ (ofMul (y i))
          (ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))) +
        ∑ j, M i j • antisymSquare.mk ℤ _ (ofMul (y i)) (ofMul (y j))) := by
    rw [← Units.val_pow_eq_pow_val,
      preBloch.boundary_preBlochSymbol_coe (add_units_eq_one_of_one_sub_pow hy i), ofMul_pow,
      map_nsmul, LinearMap.smul_apply, ofMul_mul, map_add, ofMul_prod, map_sum]
    simp only [ofMul_zpow, map_zsmul]
  rw [map_sum, Finset.sum_congr rfl fun i _ ↦ hb i, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, antisymSquare.sum_sum_smul_mk_of_symm (fun i j ↦ (hM.apply i j).symm)]

/-- **The doubled coherent Nahm class is a Bloch class.** If `1 - y i ^ d = ε i * ∏ j, y j ^ M i j`
for a symmetric integral matrix `M`, with any signs, then `2 • ∑ i, [y i ^ d]` lies in the Bloch
group. -/
theorem two_nsmul_sum_preBlochSymbol_pow_mem_blochGroup (hM : M.IsSymm)
    (hy : ∀ i, 1 - (y i : R) ^ d = ((ε i : ℤ) : R) * ↑(∏ j, y j ^ M i j)) :
    2 • ∑ i, preBlochSymbol ((y i : R) ^ d) ∈ blochGroup R := by
  rw [mem_blochGroup, map_nsmul, boundary_sum_preBlochSymbol_pow hM hy, smul_comm,
    Finset.smul_sum, Finset.sum_eq_zero, smul_zero]
  intro i _
  -- `2 • (y i ∧ ε i) = y i ∧ ε i ^ 2 = 0`, and `y i ∧ y i` is `2`-torsion.
  rw [smul_add, smul_comm 2 (M i i), antisymSquare.two_nsmul_mk_self, smul_zero, add_zero,
    ← map_nsmul, ← ofMul_pow, ← map_pow, Int.units_sq, map_one, ofMul_one, map_zero]

/-- **The unsigned coherent Nahm class is an exterior-square cycle.** If
`1 - y i ^ d = ∏ j, y j ^ M i j` for a symmetric integral matrix `M`, then the boundary of
`∑ i, [y i ^ d]` vanishes in the exterior square. -/
theorem toExterior_boundary_sum_preBlochSymbol_pow_eq_zero (hM : M.IsSymm)
    (hy : ∀ i, 1 - (y i : R) ^ d = ↑(∏ j, y j ^ M i j)) :
    antisymSquare.toExterior ℤ _ (preBloch.boundary R (∑ i, preBlochSymbol ((y i : R) ^ d))) =
      0 := by
  rw [boundary_sum_preBlochSymbol_pow (ε := 1) hM (by simpa using hy), map_nsmul, map_sum,
    Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [map_add, map_zsmul, antisymSquare.toExterior_mk_self, smul_zero, add_zero, Pi.one_apply,
    map_one, ofMul_one, map_zero, map_zero]

end Coherent

/-! ### Powers of the equations -/

section Power

variable {M : Matrix ι ι ℤ} {d : ℕ} {x : ι → Rˣ}

/-- **The boundary of a multiple of the Nahm class.** Let `M` be a symmetric integral matrix and
`x` a tuple of units with `(1 - x i) ^ d = ε i * ∏ j, x j ^ M i j`, as for the coordinates of a
solution of the Nahm equations of a rational matrix `A` with `M = d A`. Then the Bloch boundary
of `d • ∑ i, [x i]` is `∑ i, (x i ∧ ε i + M i i • (x i ∧ x i))`. -/
theorem boundary_nsmul_sum_preBlochSymbol (hM : M.IsSymm)
    (hx : ∀ i, (1 - (x i : R)) ^ d = ((ε i : ℤ) : R) * ↑(∏ j, x j ^ M i j)) :
    preBloch.boundary R (d • ∑ i, preBlochSymbol (x i : R)) =
      ∑ i, (antisymSquare.mk ℤ _ (ofMul (x i))
          (ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))) +
        M i i • antisymSquare.mk ℤ _ (ofMul (x i)) (ofMul (x i))) := by
  have hb (i : ι) : preBloch.boundary R (d • preBlochSymbol (x i : R)) =
      antisymSquare.mk ℤ _ (ofMul (x i))
          (ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))) +
        ∑ j, M i j • antisymSquare.mk ℤ _ (ofMul (x i)) (ofMul (x j)) := by
    rw [preBloch.boundary_nsmul_preBlochSymbol_of_one_sub_pow_eq
      (u := Units.map (Int.castRingHom R : ℤ →* R) (ε i) * ∏ j, x j ^ M i j)
      (by simpa using hx i), ofMul_mul, map_add, ofMul_prod, map_sum]
    simp only [ofMul_zpow, map_zsmul]
  rw [Finset.smul_sum, map_sum, Finset.sum_congr rfl fun i _ ↦ hb i, Finset.sum_add_distrib,
    Finset.sum_add_distrib, antisymSquare.sum_sum_smul_mk_of_symm (fun i j ↦ (hM.apply i j).symm)]

end Power

/-! ### The signed equations -/

variable {A : Matrix ι ι ℤ} {z : ι → Rˣ}

/-- The signed Nahm equations are the coherent equations with exponent `d = 1`. -/
private theorem SignedNahmEq.one_sub_pow_one (h : SignedNahmEq A ε z) (i : ι) :
    1 - (z i : R) ^ 1 = ((ε i : ℤ) : R) * ↑(∏ j, z j ^ A i j) := by
  rw [pow_one, signedNahmEq_iff.1 h i]

/-- **The boundary of the Nahm class.** For a solution `z` of the signed Nahm equations of a
symmetric integral matrix `A` with signs `ε`, the Bloch boundary of `∑ i, [z i]` is
`∑ i, (z i ∧ ε i + A i i • (z i ∧ z i))`. -/
theorem SignedNahmEq.boundary_sum_preBlochSymbol (hA : A.IsSymm) (h : SignedNahmEq A ε z) :
    preBloch.boundary R (∑ i, preBlochSymbol (z i : R)) =
      ∑ i, (antisymSquare.mk ℤ _ (ofMul (z i))
          (ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))) +
        A i i • antisymSquare.mk ℤ _ (ofMul (z i)) (ofMul (z i))) := by
  simpa using boundary_sum_preBlochSymbol_pow hA h.one_sub_pow_one

/-- **The doubled Nahm class is a Bloch class.** For a solution of the signed Nahm equations of a
symmetric integral matrix, with any signs, `2 • ∑ i, [z i]` lies in the Bloch group. -/
theorem SignedNahmEq.two_nsmul_sum_preBlochSymbol_mem_blochGroup (hA : A.IsSymm)
    (h : SignedNahmEq A ε z) : 2 • ∑ i, preBlochSymbol (z i : R) ∈ blochGroup R := by
  simpa using two_nsmul_sum_preBlochSymbol_pow_mem_blochGroup hA h.one_sub_pow_one

/-- The doubled signed Nahm class in the antisymmetric-tensor Bloch group.
Doubling kills both the sign and diagonal contributions to the boundary. -/
noncomputable def SignedNahmEq.classAfterTwo (h : SignedNahmEq A ε z) (hA : A.IsSymm) :
    blochGroup R :=
  ⟨_, h.two_nsmul_sum_preBlochSymbol_mem_blochGroup hA⟩

@[simp]
theorem SignedNahmEq.coe_classAfterTwo (h : SignedNahmEq A ε z) (hA : A.IsSymm) :
    (h.classAfterTwo hA : preBloch R) = 2 • ∑ i, preBlochSymbol (z i : R) :=
  (rfl)

/-- The doubled class commutes with change of coefficients, including reduction to a residue
ring, since each coordinate and its complement are units. -/
@[simp]
theorem SignedNahmEq.map_classAfterTwo (h : SignedNahmEq A ε z) (hA : A.IsSymm)
    {S : Type*} [CommRing S] (f : R →+* S) :
    blochGroup.map f (h.classAfterTwo hA) = (h.map f).classAfterTwo hA := by
  apply Subtype.ext
  rw [blochGroup.coe_map, coe_classAfterTwo, coe_classAfterTwo, map_nsmul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    preBloch.map_preBlochSymbol f (mem_exceptionalUnits.2 ⟨(z i).isUnit, h.isUnit_one_sub i⟩)

/-- In the exterior square the diagonal terms vanish: there the boundary of the Nahm class of a
solution of the signed Nahm equations of a symmetric integral matrix is `∑ i, z i ∧ ε i`. -/
theorem SignedNahmEq.toExterior_boundary_sum_preBlochSymbol (hA : A.IsSymm)
    (h : SignedNahmEq A ε z) :
    antisymSquare.toExterior ℤ _ (preBloch.boundary R (∑ i, preBlochSymbol (z i : R))) =
      ∑ i, exteriorPower.ιMulti ℤ 2
        ![ofMul (z i), ofMul (Units.map (Int.castRingHom R : ℤ →* R) (ε i))] := by
  rw [h.boundary_sum_preBlochSymbol hA, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, map_zsmul, antisymSquare.toExterior_mk_self, smul_zero, add_zero,
    antisymSquare.toExterior_mk]

/-- **The unsigned Nahm class is an exterior-square cycle.** For a solution of the unsigned
equations `1 - z i = ∏ j, z j ^ A i j` of a symmetric integral matrix, the boundary of
`∑ i, [z i]` vanishes in the exterior square. -/
theorem SignedNahmEq.toExterior_boundary_sum_preBlochSymbol_eq_zero (hA : A.IsSymm)
    (h : SignedNahmEq A 1 z) :
    antisymSquare.toExterior ℤ _ (preBloch.boundary R (∑ i, preBlochSymbol (z i : R))) = 0 := by
  simpa using toExterior_boundary_sum_preBlochSymbol_pow_eq_zero hA (d := 1) fun i ↦ by
    simpa using signedNahmEq_iff.1 h i

/-- For the unsigned equations `1 - z i = ∏ j, z j ^ A i j` of a symmetric integral matrix, the
boundary of the Nahm class is the diagonal class `y ∧ y` of `y = ∏ i, z i ^ A i i`. -/
theorem SignedNahmEq.boundary_sum_preBlochSymbol_of_one (hA : A.IsSymm)
    (h : SignedNahmEq A 1 z) :
    preBloch.boundary R (∑ i, preBlochSymbol (z i : R)) =
      antisymSquare.diag ℤ _ (ofMul (∏ i, z i ^ A i i)) := by
  rw [h.boundary_sum_preBlochSymbol hA, ofMul_prod, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.one_apply, map_one, ofMul_one, map_zero, zero_add, ofMul_zpow, map_zsmul,
    antisymSquare.diag_apply]

/-- **The unsigned Nahm class is a Bloch class exactly when `∏ i, z i ^ A i i` is a square.** For
the unsigned equations `1 - z i = ∏ j, z j ^ A i j` of a symmetric integral matrix, `∑ i, [z i]`
lies in the Bloch group if and only if `∏ i, z i ^ A i i` is the square of a unit. -/
theorem SignedNahmEq.sum_preBlochSymbol_mem_blochGroup_iff (hA : A.IsSymm)
    (h : SignedNahmEq A 1 z) :
    ∑ i, preBlochSymbol (z i : R) ∈ blochGroup R ↔ ∃ c : Rˣ, ∏ i, z i ^ A i i = c ^ 2 := by
  rw [mem_blochGroup, h.boundary_sum_preBlochSymbol_of_one hA, antisymSquare.diag_eq_zero_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.toMul, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨ofMul c, ?_⟩⟩
  · rw [← toMul_ofMul (∏ i, z i ^ A i i), hc, toMul_nsmul]
  · rw [hc, ofMul_pow]

/-- For the unsigned equations `1 - z i = ∏ j, z j ^ A i j` of a symmetric integral matrix with
even diagonal entries, the Nahm class `∑ i, [z i]` lies in the Bloch group. For even diagonal
entries these are also the equations with the formal signs (`TauCeti.signedNahmEq_nahmSign_iff`). -/
theorem SignedNahmEq.sum_preBlochSymbol_mem_blochGroup_of_even (hA : A.IsSymm)
    (h : SignedNahmEq A 1 z) (heven : ∀ i, Even (A i i)) :
    ∑ i, preBlochSymbol (z i : R) ∈ blochGroup R := by
  choose k hk using heven
  refine (h.sum_preBlochSymbol_mem_blochGroup_iff hA).2 ⟨∏ i, z i ^ k i, ?_⟩
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hk i, zpow_add, sq]

/-- For the formal signs `ε i = (-1) ^ A i i` of the Nahm series, the boundary of the Nahm class of
a solution of the signed equations of a symmetric integral matrix is
`∑ i, A i i • (z i ∧ -z i)`. -/
theorem SignedNahmEq.boundary_sum_preBlochSymbol_of_nahmSign (hA : A.IsSymm)
    (h : SignedNahmEq A (nahmSign A) z) :
    preBloch.boundary R (∑ i, preBlochSymbol (z i : R)) =
      ∑ i, A i i • antisymSquare.mk ℤ _ (ofMul (z i)) (ofMul (-z i)) := by
  rw [h.boundary_sum_preBlochSymbol hA]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : Units.map (Int.castRingHom R : ℤ →* R) (-1) = -1 := by
    ext
    simp
  rw [nahmSign_apply, map_zpow, hneg, ofMul_zpow, map_zsmul, ← smul_add, ← map_add, ← ofMul_mul,
    neg_one_mul]

/-- **The formally signed Nahm class is a cycle in the negative-unit convention.** For the formal
signs `ε i = (-1) ^ A i i`, the boundary of the Nahm class of a solution of the signed equations
of a symmetric integral matrix vanishes in the negative-unit tensor quotient
`TauCeti.negUnitTensor R`, the tensor square of `Rˣ` modulo `u ⊗ (-u)`. -/
theorem SignedNahmEq.fromAntisym_boundary_sum_preBlochSymbol_of_nahmSign (hA : A.IsSymm)
    (h : SignedNahmEq A (nahmSign A) z) :
    negUnitTensor.fromAntisym R (preBloch.boundary R (∑ i, preBlochSymbol (z i : R))) = 0 := by
  rw [h.boundary_sum_preBlochSymbol_of_nahmSign hA, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [map_zsmul, negUnitTensor.fromAntisym_mk, negUnitTensor.mk_tmul_neg, smul_zero]

/-! ### Examples -/

/-- Over `𝔽₅` the solution `z = 3` of the formally signed equation `1 - z = -z ^ 3` of `A = 3` has
doubled Nahm class `2 • [3]` in the Bloch group. -/
theorem two_nsmul_preBlochSymbol_three_mem_blochGroup_zmod_five :
    2 • preBlochSymbol (3 : ZMod 5) ∈ blochGroup (ZMod 5) := by
  simpa using signedNahmEq_three_nahmSign_zmod_five.two_nsmul_sum_preBlochSymbol_mem_blochGroup
    (Matrix.IsSymm.ext fun i j ↦ by fin_cases i; fin_cases j; rfl)

end TauCeti
