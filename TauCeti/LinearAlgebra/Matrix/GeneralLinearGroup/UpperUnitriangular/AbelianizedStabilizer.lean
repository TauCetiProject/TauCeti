/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.AdjacentQuotient
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Commutator
import Mathlib.Tactic.NoncommRing

/-!
# The abelianized stabilizer of an upper-unitriangular group

For a ring `R` and `n : ℕ`, write `U = Uₙ₊₁(R)` for the upper-unitriangular `(n+1) × (n+1)`
matrices, indexed by `0, …, n`, and `U^r` for the subgroup whose entries strictly between the
diagonal and the `r`-th superdiagonal vanish (`superdiagonalSubgroup r`, so `U^1 = U`;
Harpaz–Wittenberg write `U^{r-1}`). The derived subgroup of `U` is `U^2`, and the derived subgroup
of `U^2` is `U^4`, by the exact commutator formula `[U^r, U^s] = U^(r+s)`. This file describes the
abelianization `B = U^2 ⧸ U^4` of `U^2` and the action of `U` on it by conjugation.

The *stabilizer* is `U^2`, the kernel of the projection of `U` onto the adjacent quotient
`A = U ⧸ U^2`: the elements of `U` acting trivially on every two-step quotient
`V_j ⧸ V_{j-2}` of the standard flag `0 = V_{-1} ⊆ V_0 ⊆ ⋯ ⊆ V_n` (with `V_j` spanned by the
first `j + 1` basis vectors), because `g_{j-1,j}` is the only entry of `g` seen there. In
Harpaz–Wittenberg's proof of the Massey vanishing conjecture, lifting a homomorphism with values in
`A` to one with values in `U` is controlled by this kernel, and `B` with the conjugation action of
`A` is its first abelian layer, studied in their §4.

A product of two matrices of `U^2` differs from the sum of their entries only by products of two
entries of distance at least two from the diagonal, which lie at distance at least four. So
reading off the entries `g_ij` at the positions of distance `j - i ∈ {2, 3}`
(`TauCeti.UpperUnitriangularGroup.StabilizerPosition`) is a homomorphism

```text
U^2 → (R^{2n-3}, +),
```

surjective, with kernel exactly `U^4`. It identifies `B` with the additive group of functions on
these `2n - 3` positions (for `n ≥ 2`; there are none for `n ≤ 1`), the `(i, j)` coordinate of the
class of `g` being the entry `g_ij`. The raw entries of a representative further out are not
invariants of the class: for `n ≥ 4` over a nontrivial ring, `e₀₂(1) e₂₄(1)` and
`e₂₄(1) e₀₂(1)` have the same image in `B` but different `(0, 4)` entries.

Conjugation by `U` preserves `U^2` and `U^4`, so it acts on `B`, and `U^2` acts trivially because
`B` is abelian. The action factors through the adjacent quotient `A = U ⧸ U^2 ≅ Rⁿ`: for `g ∈ U`
with adjacent entries `a` and `Q ∈ U^2` with coordinates `b`, the coordinates of `g Q g⁻¹` are

```text
b + (S L - L S) at the positions of distance two and three,
```

where `S = 1 + ∑ᵢ aᵢ E_{i,i+1}` is the sparse lift of `a` and `L` is the matrix with entries `b` at
the positions of distance two and three, ones on the diagonal and zeros elsewhere. Only the entries
of distance two of `b` and the entries of `a` enter the correction, which lives at distance three.
Over a commutative ring this is an `R`-linear representation of `A` on the coordinates `R^{2n-3}`
(`TauCeti.UpperUnitriangularGroup.stabilizerRep`); `B` itself is only an abelian group, and the
`R`-module structure is that of the coordinates.

Explicitly, `a ∈ A` fixes the coordinates of distance two and acts at distance three by

```text
(a • b)_{i,i+3} = b_{i,i+3} + aᵢ b_{i+1,i+3} - b_{i,i+2} a_{i+2}.
```

On the basis vectors `e_kl` this is Harpaz–Wittenberg's action formula (4.2): the adjacent
generator `e_{i,i+1}(t)` sends `e_kl` to `e_kl + t e_il` if `k = i + 1`, to `e_kl - t e_{k,i+1}` if
`l = i`, and fixes it otherwise, where an added vector of distance four is read as zero. So the
basis vectors of distance three are fixed, and the action is nontrivial exactly when `n ≥ 3`
(for a nontrivial ring), although `B` is abelian.

## Main declarations

* `TauCeti.UpperUnitriangularGroup.StabilizerPosition`: the positions of distance two or three,
  of which there are `2n - 3` (`TauCeti.UpperUnitriangularGroup.card_stabilizerPosition`).
* `TauCeti.UpperUnitriangularGroup.stabilizerHom`: the homomorphism `U^2 →* (R^{2n-3}, +)` reading
  off these entries, with kernel `U^4` (`TauCeti.UpperUnitriangularGroup.ker_stabilizerHom`).
* `TauCeti.UpperUnitriangularGroup.toAdd_stabilizerHom_transvection`: a transvection `e_ij(c)`
  maps to `c` times the basis vector at `(i, j)`, and to zero when `j - i ≥ 4`.
* `TauCeti.UpperUnitriangularGroup.stabilizerLift`: the element of `U^2` with prescribed entries
  at these positions and zero entries further out.
* `TauCeti.UpperUnitriangularGroup.stabilizerQuotientEquiv`: `U^2 ⧸ U^4 ≃* (R^{2n-3}, +)`.
* `TauCeti.UpperUnitriangularGroup.commutator_superdiagonalSubgroup_two_eq_subgroupOf`: the derived
  subgroup of `U^2` is `U^4`, so that
  `TauCeti.UpperUnitriangularGroup.abelianizationStabilizerEquiv` identifies the abelianization of
  `U^2` with `(R^{2n-3}, +)`.
* `TauCeti.UpperUnitriangularGroup.stabilizerRep`: the representation of `A = Rⁿ` on the
  coordinates, and `TauCeti.UpperUnitriangularGroup.stabilizerHom_conjNormal`: it is induced by
  conjugation in `U`.
* `TauCeti.UpperUnitriangularGroup.stabilizerRep_apply_of_eq_add_two` and
  `TauCeti.UpperUnitriangularGroup.stabilizerRep_apply_of_eq_add_three`: the coordinates of
  `a • b` at distance two and three.
* `TauCeti.UpperUnitriangularGroup.stabilizerRep_ofAdd_single_single_of_eq_succ`,
  `TauCeti.UpperUnitriangularGroup.stabilizerRep_ofAdd_single_single_of_eq_castSucc` and
  `TauCeti.UpperUnitriangularGroup.stabilizerRep_ofAdd_single_single_of_ne`: the action of the
  adjacent generators on the basis vectors.
* `TauCeti.UpperUnitriangularGroup.stabilizerRep_eq_trivial_iff`: the action is trivial exactly
  when `n ≤ 2`.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §4, p. 12, including the action formula (4.2).
-/

public section

open Matrix

namespace TauCeti.UpperUnitriangularGroup

variable {R : Type*} {n : ℕ}

/-- The positions `(i, j)` of `(n + 1) × (n + 1)` matrices at superdiagonal distance
`j - i ∈ {2, 3}`. They index the coordinates of the abelianization `U^2 ⧸ U^4` of `U^2`. -/
abbrev StabilizerPosition (n : ℕ) :=
  {p : Fin (n + 1) × Fin (n + 1) // (p.1 : ℕ) + 2 ≤ p.2 ∧ (p.2 : ℕ) ≤ p.1 + 3}

/-- The positions of distance two, indexed by their row `i < n - 1`, and the positions of distance
three, indexed by their row `i < n - 2`. -/
private def stabilizerPositionEquiv : StabilizerPosition n ≃ Fin (n - 1) ⊕ Fin (n - 2) where
  toFun p :=
    if h : (p.val.2 : ℕ) = p.val.1 + 2 then .inl ⟨p.val.1, by have := p.val.2.isLt; omega⟩
    else .inr ⟨p.val.1, by have := p.val.2.isLt; have := p.property; omega⟩
  invFun
    | .inl i => ⟨(⟨i, by omega⟩, ⟨i + 2, by omega⟩), by simp⟩
    | .inr i => ⟨(⟨i, by omega⟩, ⟨i + 3, by omega⟩), by simp⟩
  left_inv p := by
    obtain ⟨⟨i, j⟩, h⟩ := p
    dsimp only at h
    by_cases hij : (j : ℕ) = i + 2
    · simp only [hij, dite_true]
      exact Subtype.ext (Prod.ext rfl (Fin.ext hij.symm))
    · simp only [hij, dite_false]
      exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp only; omega)))
  right_inv x := by
    rcases x with i | i <;> simp

/-- There are `2n - 3` positions of distance two or three (and none for `n ≤ 1`). -/
theorem card_stabilizerPosition : Fintype.card (StabilizerPosition n) = 2 * n - 3 := by
  rw [Fintype.card_congr stabilizerPositionEquiv, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  omega

/-- Every position has distance two or three. -/
theorem StabilizerPosition.eq_add_two_or_eq_add_three (p : StabilizerPosition n) :
    (p.val.2 : ℕ) = p.val.1 + 2 ∨ (p.val.2 : ℕ) = p.val.1 + 3 := by
  have := p.property
  omega

section Ring

variable [Ring R]

/-- The entries of distance two and three of a product of two elements of `U^2` are the sums of
the entries of the factors: `g h = g + h - 1 + (g - 1) (h - 1)`, and `(g - 1) (h - 1)` vanishes
below the fourth superdiagonal. -/
private theorem mul_apply_of_mem_two {g h : upperUnitriangularGroup (Fin (n + 1)) R}
    (hg : g ∈ superdiagonalSubgroup (R := R) (n := n + 1) 2)
    (hh : h ∈ superdiagonalSubgroup (R := R) (n := n + 1) 2) {i j : Fin (n + 1)}
    (hij : (i : ℕ) + 2 ≤ j) (hji : (j : ℕ) < i + 4) :
    ((g * h : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) i j =
      (g : GL (Fin (n + 1)) R) i j + (h : GL (Fin (n + 1)) R) i j := by
  have hprod := ((mem_superdiagonalSubgroup_iff_vanishesBelow 2 g).1 hg).mul
    ((mem_superdiagonalSubgroup_iff_vanishesBelow 2 h).1 hh)
  rw [coe_mul]
  generalize ((g : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = G at hprod ⊢
  generalize ((h : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = H at hprod ⊢
  rw [show G * H = G + H - 1 + (G - 1) * (H - 1) by noncomm_ring, Matrix.add_apply,
    hprod.apply_eq_zero (by omega), add_zero, Matrix.sub_apply,
    Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)), sub_zero, Matrix.add_apply]

variable (R n) in
/-- The homomorphism `U^2 → (R^{2n-3}, +)` sending a matrix whose first superdiagonal vanishes to
its entries `g_ij` at the positions of distance `j - i ∈ {2, 3}`. -/
def stabilizerHom :
    superdiagonalSubgroup (R := R) (n := n + 1) 2 →* Multiplicative (StabilizerPosition n → R) where
  toFun g := Multiplicative.ofAdd fun p ↦
    ((g : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) p.val.1 p.val.2
  map_one' := by
    rw [← ofAdd_zero]
    congr 1
    funext p
    simp [Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega) : p.val.1 ≠ p.val.2)]
  map_mul' g h := by
    rw [← ofAdd_add]
    congr 1
    funext p
    exact mul_apply_of_mem_two g.property h.property p.property.1 (by omega)

/-- The `(i, j)` coordinate of `stabilizerHom g` is the entry `g_ij`. -/
@[simp]
theorem toAdd_stabilizerHom_apply (g : superdiagonalSubgroup (R := R) (n := n + 1) 2)
    (p : StabilizerPosition n) :
    (stabilizerHom R n g).toAdd p =
      ((g : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) p.val.1 p.val.2 :=
  (rfl)

/-- An element of `U^2` lies in the kernel of `stabilizerHom` exactly when it lies in `U^4`. -/
theorem ker_stabilizerHom :
    (stabilizerHom R n).ker =
      (superdiagonalSubgroup (R := R) (n := n + 1) 4).subgroupOf
        (superdiagonalSubgroup (R := R) (n := n + 1) 2) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_superdiagonalSubgroup_iff, ← toAdd_eq_zero,
    funext_iff]
  simp only [toAdd_stabilizerHom_apply, Pi.zero_apply]
  constructor
  · intro hg i j hij
    by_cases h2 : (j : ℕ) < i + 2
    · exact (mem_superdiagonalSubgroup_iff 2 _).1 g.property i j h2
    · rw [hg ⟨(i, j), by dsimp only; omega, by dsimp only; omega⟩,
        Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
  · intro hg p
    rw [hg _ _ (by omega), Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]

/-- Every position of distance two or three lies strictly above the diagonal. -/
private theorem lt_of_stabilizerPosition (p : Fin (n + 1) × Fin (n + 1))
    (hp : (p.1 : ℕ) + 2 ≤ p.2 ∧ (p.2 : ℕ) ≤ p.1 + 3) : p.1 < p.2 :=
  Fin.lt_def.2 (by omega)

/-- The matrix with entries `b` at the positions of distance two and three, ones on the diagonal
and zeros elsewhere lies in `U^2`. -/
private theorem toGL_mem_superdiagonalSubgroup_two (b : StabilizerPosition n → R) :
    (⟨(isUpperUnitriangular_unitDiagonalMatrixOfEntries _ lt_of_stabilizerPosition b).toGL,
        toGL_mem_upperUnitriangularGroup _⟩ : upperUnitriangularGroup (Fin (n + 1)) R) ∈
      superdiagonalSubgroup (R := R) (n := n + 1) 2 := by
  rw [mem_superdiagonalSubgroup_iff]
  intro i j hij
  simp only [IsUpperUnitriangular.coe_toGL]
  by_cases hij' : i = j
  · rw [hij', unitDiagonalMatrixOfEntries_apply_self, Matrix.one_apply_eq]
  · rw [unitDiagonalMatrixOfEntries_apply_of_notMem _ _ hij' (by simp only; omega),
      Matrix.one_apply_ne hij']

variable (R) in
/-- The element of `U^2` with entries `b` at the positions of distance two and three and zero
entries further out. It is a set-theoretic section of `stabilizerHom`, not a homomorphism. -/
noncomputable def stabilizerLift (b : StabilizerPosition n → R) :
    superdiagonalSubgroup (R := R) (n := n + 1) 2 :=
  ⟨_, toGL_mem_superdiagonalSubgroup_two b⟩

/-- The entries of `stabilizerLift R b`: ones on the diagonal, the coordinates `b` at the positions
of distance two and three, and zeros elsewhere. -/
theorem coe_stabilizerLift_apply (b : StabilizerPosition n → R) (i j : Fin (n + 1)) :
    ((stabilizerLift R b : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) i j =
      unitDiagonalMatrixOfEntries
        (fun p : Fin (n + 1) × Fin (n + 1) ↦ (p.1 : ℕ) + 2 ≤ p.2 ∧ (p.2 : ℕ) ≤ p.1 + 3) b i j := by
  rw [stabilizerLift, IsUpperUnitriangular.coe_toGL]

/-- The lift is a section of `stabilizerHom`. -/
@[simp]
theorem stabilizerHom_stabilizerLift (b : StabilizerPosition n → R) :
    stabilizerHom R n (stabilizerLift R b) = Multiplicative.ofAdd b := by
  refine Multiplicative.toAdd.injective (funext fun p ↦ ?_)
  rw [toAdd_stabilizerHom_apply, coe_stabilizerLift_apply,
    unitDiagonalMatrixOfEntries_apply_of_mem _ _ (Fin.ne_of_val_ne (by omega)) p.property,
    toAdd_ofAdd]

/-- The coordinates of a transvection `e_ij(c)` with `j - i ≥ 2`: the entry `c` at the position
`(i, j)` when `j - i ∈ {2, 3}`, and zero otherwise. In particular `e_ij(c)` maps to `c` times the
basis vector `e_ij` of `U^2 ⧸ U^4`, and to zero when `j - i ≥ 4`. -/
theorem toAdd_stabilizerHom_transvection {i j : Fin (n + 1)} (hij : i < j)
    (h2 : (i : ℕ) + 2 ≤ j) (c : R) (p : StabilizerPosition n) :
    (stabilizerHom R n ⟨transvection hij c, transvection_mem_superdiagonalSubgroup hij h2 c⟩).toAdd
        p = if (i, j) = p.val then c else 0 := by
  rw [toAdd_stabilizerHom_apply, coe_transvection, coe_transvectionUnit_eq_one_add_single]
  simp only [Matrix.add_apply, Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega) :
    p.val.1 ≠ p.val.2), Matrix.single_apply, Prod.ext_iff, zero_add]

/-- Every family of entries at the positions of distance two and three is realised by an element
of `U^2`. -/
theorem stabilizerHom_surjective : Function.Surjective (stabilizerHom R n) :=
  fun x ↦ ⟨stabilizerLift R x.toAdd, by simp⟩

variable (R n) in
/-- The abelianized stabilizer `U^2 ⧸ U^4` is identified with `(R^{2n-3}, +)` by the entries at
the positions of distance two and three. -/
noncomputable def stabilizerQuotientEquiv :
    superdiagonalSubgroup (R := R) (n := n + 1) 2 ⧸
        (superdiagonalSubgroup (R := R) (n := n + 1) 4).subgroupOf
          (superdiagonalSubgroup (R := R) (n := n + 1) 2) ≃*
      Multiplicative (StabilizerPosition n → R) :=
  (QuotientGroup.quotientMulEquivOfEq ker_stabilizerHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ stabilizerHom_surjective)

/-- The class of `g` in `U^2 ⧸ U^4` corresponds to its entries at the positions of distance two
and three. -/
@[simp]
theorem stabilizerQuotientEquiv_mk (g : superdiagonalSubgroup (R := R) (n := n + 1) 2) :
    stabilizerQuotientEquiv R n (g : superdiagonalSubgroup (R := R) (n := n + 1) 2 ⧸
        (superdiagonalSubgroup (R := R) (n := n + 1) 4).subgroupOf
          (superdiagonalSubgroup (R := R) (n := n + 1) 2)) = stabilizerHom R n g := by
  rw [stabilizerQuotientEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  -- Mathlib has no `_mk` lemma for `quotientKerEquivOfSurjective`; its forward map is
  -- `QuotientGroup.kerLift`, which sends the class of `g` to `stabilizerHom g` by definition.
  exact QuotientGroup.kerLift_mk (stabilizerHom R n) g

/-- The inverse of `stabilizerQuotientEquiv` sends a family of coordinates to the class of its
lift. -/
@[simp]
theorem stabilizerQuotientEquiv_symm_apply (x : Multiplicative (StabilizerPosition n → R)) :
    (stabilizerQuotientEquiv R n).symm x =
      (stabilizerLift R x.toAdd : superdiagonalSubgroup (R := R) (n := n + 1) 2 ⧸
        (superdiagonalSubgroup (R := R) (n := n + 1) 4).subgroupOf
          (superdiagonalSubgroup (R := R) (n := n + 1) 2)) := by
  rw [MulEquiv.symm_apply_eq, stabilizerQuotientEquiv_mk, stabilizerHom_stabilizerLift,
    ofAdd_toAdd]

/-- The abelianized stabilizer `U^2 ⧸ U^4` has `|R|^(2n-3)` elements. -/
theorem natCard_stabilizerQuotient :
    Nat.card (superdiagonalSubgroup (R := R) (n := n + 1) 2 ⧸
        (superdiagonalSubgroup (R := R) (n := n + 1) 4).subgroupOf
          (superdiagonalSubgroup (R := R) (n := n + 1) 2)) = Nat.card R ^ (2 * n - 3) := by
  rw [Nat.card_congr (stabilizerQuotientEquiv R n).toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_fun, Nat.card_eq_fintype_card (α := StabilizerPosition n), card_stabilizerPosition]

/-- The derived subgroup of `U^2` is `U^4`. -/
theorem commutator_superdiagonalSubgroup_two_eq_subgroupOf :
    commutator (superdiagonalSubgroup (R := R) (n := n + 1) 2) =
      (superdiagonalSubgroup (R := R) (n := n + 1) 4).subgroupOf
        (superdiagonalSubgroup (R := R) (n := n + 1) 2) := by
  refine Subgroup.map_injective (superdiagonalSubgroup (R := R) (n := n + 1) 2).subtype_injective ?_
  rw [Subgroup.map_subtype_commutator, commutator_superdiagonalSubgroup two_pos two_pos,
    Subgroup.subgroupOf_map_subtype,
    inf_of_le_left (superdiagonalSubgroup_antitone (by norm_num : 2 ≤ 2 + 2))]

variable (R n) in
/-- The abelianization of `U^2` is identified with `(R^{2n-3}, +)` by the entries at the positions
of distance two and three. -/
noncomputable def abelianizationStabilizerEquiv :
    Group.Abelianization (superdiagonalSubgroup (R := R) (n := n + 1) 2) ≃*
      Multiplicative (StabilizerPosition n → R) :=
  MonoidHom.toMulEquiv (Group.Abelianization.lift (stabilizerHom R n))
    ((QuotientGroup.lift _ Group.Abelianization.of (by
        rw [Group.Abelianization.ker_of, commutator_superdiagonalSubgroup_two_eq_subgroupOf])).comp
      (stabilizerQuotientEquiv R n).symm.toMonoidHom)
    (Group.Abelianization.hom_ext _ _ (MonoidHom.ext fun g ↦ by
      have hg : (stabilizerQuotientEquiv R n).symm (stabilizerHom R n g) = g :=
        (MulEquiv.symm_apply_eq _).2 (stabilizerQuotientEquiv_mk g).symm
      simp [hg]))
    (MonoidHom.ext fun x ↦ by simp)

/-- The image of `g` in the abelianization of `U^2` corresponds to its entries at the positions of
distance two and three. -/
@[simp]
theorem abelianizationStabilizerEquiv_of (g : superdiagonalSubgroup (R := R) (n := n + 1) 2) :
    abelianizationStabilizerEquiv R n (Group.Abelianization.of g) = stabilizerHom R n g := by
  rw [abelianizationStabilizerEquiv, MonoidHom.toMulEquiv_apply,
    Group.Abelianization.lift_apply_of]

/-- The inverse of `abelianizationStabilizerEquiv` sends a family of coordinates to the image of its
lift in the abelianization. -/
@[simp]
theorem abelianizationStabilizerEquiv_symm_apply (x : Multiplicative (StabilizerPosition n → R)) :
    (abelianizationStabilizerEquiv R n).symm x =
      Group.Abelianization.of (stabilizerLift R x.toAdd) := by
  rw [MulEquiv.symm_apply_eq, abelianizationStabilizerEquiv_of, stabilizerHom_stabilizerLift,
    ofAdd_toAdd]

/-! ### Conjugation -/

/-- Let `X` vanish on and below the diagonal and `Y` below its second superdiagonal, and similarly
`X'` and `Y'`. If `X` and `X'` agree on the first superdiagonal and `Y` and `Y'` on the second, then
`X * Y` and `X' * Y'` agree at distance at most three: only the term through `k = i + 1` can be
nonzero. -/
private theorem mul_apply_eq_of_adjacent {X X' Y Y' : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hX : VanishesBelow 1 X) (hX' : VanishesBelow 1 X')
    (hXX' : ∀ i k : Fin (n + 1), (k : ℕ) = i + 1 → X i k = X' i k)
    (hY : VanishesBelow 2 Y) (hY' : VanishesBelow 2 Y')
    (hYY' : ∀ k j : Fin (n + 1), (j : ℕ) = k + 2 → Y k j = Y' k j) {i j : Fin (n + 1)}
    (hij : (j : ℕ) ≤ i + 3) : (X * Y) i j = (X' * Y') i j := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : (k : ℕ) < i + 1
  · rw [hX.apply_eq_zero hik, hX'.apply_eq_zero hik, zero_mul, zero_mul]
  by_cases hkj : (j : ℕ) < k + 2
  · rw [hY.apply_eq_zero hkj, hY'.apply_eq_zero hkj, mul_zero, mul_zero]
  rw [hXX' i k (by omega), hYY' k j (by omega)]

/-- The mirror image of `mul_apply_eq_of_adjacent`: `Y * X` and `Y' * X'` agree at distance at most
three, where only the term through `k = j - 1` can be nonzero. -/
private theorem mul_apply_eq_of_adjacent' {X X' Y Y' : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hX : VanishesBelow 1 X) (hX' : VanishesBelow 1 X')
    (hXX' : ∀ i k : Fin (n + 1), (k : ℕ) = i + 1 → X i k = X' i k)
    (hY : VanishesBelow 2 Y) (hY' : VanishesBelow 2 Y')
    (hYY' : ∀ k j : Fin (n + 1), (j : ℕ) = k + 2 → Y k j = Y' k j) {i j : Fin (n + 1)}
    (hij : (j : ℕ) ≤ i + 3) : (Y * X) i j = (Y' * X') i j := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : (k : ℕ) < i + 2
  · rw [hY.apply_eq_zero hik, hY'.apply_eq_zero hik, zero_mul, zero_mul]
  by_cases hkj : (j : ℕ) < k + 1
  · rw [hX.apply_eq_zero hkj, hX'.apply_eq_zero hkj, mul_zero, mul_zero]
  rw [hYY' i k (by omega), hXX' k j (by omega)]

/-- The matrices `g - 1` and `S - 1`, for `S` the sparse lift of the adjacent entries of `g`, agree
on the first superdiagonal. -/
private theorem sub_one_apply_eq_sparseLift (g : upperUnitriangularGroup (Fin (n + 1)) R)
    (i k : Fin (n + 1)) (hik : (k : ℕ) = i + 1) :
    ((g : GL (Fin (n + 1)) R) - 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k =
      ((sparseLift R (adjacentHom R n g).toAdd : GL (Fin (n + 1)) R) - 1 :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) i k := by
  obtain ⟨t, rfl⟩ : ∃ t : Fin n, i = t.castSucc := ⟨⟨i, by omega⟩, rfl⟩
  obtain rfl : k = t.succ := Fin.ext (by simpa using hik)
  rw [Matrix.sub_apply, Matrix.sub_apply, sparseLift_apply_castSucc_succ,
    toAdd_adjacentHom_apply]

/-- The entries of distance two and three of a conjugate `g Q g⁻¹` of `Q ∈ U^2`: writing
`X = g - 1` and `Y = Q - 1`, they are those of `Y + X Y - Y X`. The proof compares the entries of
`(g Q g⁻¹) g = g Q`, first at distance two and then at distance three. -/
private theorem conjNormal_sub_one_apply (g : upperUnitriangularGroup (Fin (n + 1)) R)
    (Q : superdiagonalSubgroup (R := R) (n := n + 1) 2) {i j : Fin (n + 1)}
    (hji : (j : ℕ) ≤ i + 3) :
    let X : Matrix (Fin (n + 1)) (Fin (n + 1)) R := (g : GL (Fin (n + 1)) R) - 1
    let Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      ((Q : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) - 1
    (((MulAut.conjNormal g Q : upperUnitriangularGroup (Fin (n + 1)) R) :
        GL (Fin (n + 1)) R) - 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i j =
      (Y + X * Y - Y * X) i j := by
  intro X Y
  set M := MulAut.conjNormal g Q with hM
  set Z : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    ((M : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) - 1 with hZ
  have hX : VanishesBelow 1 X := vanishesBelow_one_sub_one g
  have hY : VanishesBelow 2 Y := (mem_superdiagonalSubgroup_iff_vanishesBelow 2 _).1 Q.property
  have hZ2 : VanishesBelow 2 Z := (mem_superdiagonalSubgroup_iff_vanishesBelow 2 _).1 M.property
  -- From `M g = g Q` we get `Z = Y + X Y - Z X`.
  have hMg : (M : upperUnitriangularGroup (Fin (n + 1)) R) * g =
      g * (Q : upperUnitriangularGroup (Fin (n + 1)) R) := by
    rw [hM, MulAut.conjNormal_apply, inv_mul_cancel_right]
  have hMg' := congrArg (fun u : upperUnitriangularGroup (Fin (n + 1)) R ↦
    ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) hMg
  simp only [coe_mul] at hMg'
  have hZeq : Z = Y + X * Y - Z * X := by
    simp only [hZ, X, Y]
    rw [← sub_eq_zero, ← sub_eq_zero.2 hMg']
    noncomm_ring
  -- At distance at most two, `Z` and `Y` agree, as both correction terms vanish there.
  have hZY : ∀ k j : Fin (n + 1), (j : ℕ) = k + 2 → Z k j = Y k j := by
    intro k j hkj
    rw [hZeq, Matrix.sub_apply, Matrix.add_apply, (hX.mul hY).apply_eq_zero (by omega),
      (hZ2.mul hX).apply_eq_zero (by omega), add_zero, sub_zero]
  rw [hZeq, Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply,
    mul_apply_eq_of_adjacent' hX hX (fun _ _ _ ↦ rfl) hZ2 hY hZY hji]

/-- The matrix with entries `b` at the positions of distance two and three and zeros elsewhere. -/
private def bandMatrix (b : StabilizerPosition n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ if h : (i : ℕ) + 2 ≤ j ∧ (j : ℕ) ≤ i + 3 then b ⟨(i, j), h⟩ else 0

/-- `bandMatrix` is additive in the coordinates. -/
private theorem bandMatrix_add (b b' : StabilizerPosition n → R) :
    bandMatrix (b + b') = bandMatrix b + bandMatrix b' := by
  ext i j
  simp only [bandMatrix, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

/-- `bandMatrix` commutes with scaling the coordinates. -/
private theorem bandMatrix_smul (c : R) (b : StabilizerPosition n → R) :
    bandMatrix (c • b) = c • bandMatrix b := by
  ext i j
  simp only [bandMatrix, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- Subtracting the identity from the matrix of `stabilizerLift R b` leaves `bandMatrix b`. -/
private theorem coe_stabilizerLift_sub_one (b : StabilizerPosition n → R) :
    (((stabilizerLift R b : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) -
      1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = bandMatrix b := by
  ext i j
  rw [Matrix.sub_apply, coe_stabilizerLift_apply, bandMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [unitDiagonalMatrixOfEntries_apply_self, Matrix.one_apply_eq, sub_self,
      dite_eq_right (by omega)]
  by_cases h : (i : ℕ) + 2 ≤ j ∧ (j : ℕ) ≤ i + 3
  · rw [unitDiagonalMatrixOfEntries_apply_of_mem _ _ hij h, Matrix.one_apply_ne hij, sub_zero,
      dite_eq_left h]
  · rw [unitDiagonalMatrixOfEntries_apply_of_notMem _ _ hij h, Matrix.one_apply_ne hij, sub_zero,
      dite_eq_right h]

/-- The entries of `bandMatrix b` at the positions of distance two and three are the coordinates
`b`. -/
private theorem bandMatrix_apply (b : StabilizerPosition n → R) (p : StabilizerPosition n) :
    bandMatrix b p.val.1 p.val.2 = b p := by
  rw [bandMatrix, Matrix.of_apply, dite_eq_left p.property]

/-- `bandMatrix b` vanishes below its second superdiagonal. -/
private theorem vanishesBelow_two_bandMatrix (b : StabilizerPosition n → R) :
    VanishesBelow 2 (bandMatrix b) :=
  coe_stabilizerLift_sub_one b ▸
    (mem_superdiagonalSubgroup_iff_vanishesBelow 2 _).1 (stabilizerLift R b).property

/-- The entries of `S - 1` on the first superdiagonal, for `S` the sparse lift of `a`, are the
entries of `a`. -/
private theorem sparseLift_sub_one_apply (a : Fin n → R) {i k : Fin (n + 1)}
    (hk : (k : ℕ) = i + 1) :
    (((sparseLift R a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) - 1) i k =
      a ⟨i, by omega⟩ := by
  obtain ⟨t, rfl⟩ : ∃ t : Fin n, i = t.castSucc := ⟨⟨i, by omega⟩, rfl⟩
  obtain rfl : k = t.succ := Fin.ext (by simpa using hk)
  rw [Matrix.sub_apply, sparseLift_apply_castSucc_succ,
    Matrix.one_apply_ne (Fin.castSucc_lt_succ (i := t)).ne, sub_zero]
  exact congrArg a (Fin.ext (Fin.val_castSucc t).symm)

/-- The coordinates of the conjugate of the class with coordinates `b` by an element with adjacent
entries `a`, written with `X = S - 1` for the sparse lift `S` of `a` and `Y = bandMatrix b`. -/
private noncomputable def stabilizerAct (a : Fin n → R) (b : StabilizerPosition n → R) :
    StabilizerPosition n → R := fun p ↦
  b p + ((((sparseLift R a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) - 1) *
      bandMatrix b - bandMatrix b *
        (((sparseLift R a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) - 1))
    p.val.1 p.val.2

/-- `stabilizerAct` in terms of the matrices of the two lifts `S` and `L`: the correction is the
additive commutator `S L - L S`. -/
private theorem stabilizerAct_apply (a : Fin n → R) (b : StabilizerPosition n → R)
    (p : StabilizerPosition n) :
    stabilizerAct a b p = b p +
      (((sparseLift R a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
          ((stabilizerLift R b : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) -
        (((stabilizerLift R b : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
          ((sparseLift R a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R))
        p.val.1 p.val.2 := by
  rw [stabilizerAct, ← coe_stabilizerLift_sub_one]
  congr 1
  generalize ((sparseLift R a : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = S
  generalize (((stabilizerLift R b : upperUnitriangularGroup (Fin (n + 1)) R) :
    GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = L
  rw [show (S - 1) * (L - 1) - (L - 1) * (S - 1) = S * L - L * S by noncomm_ring]

/-- The coordinates of a conjugate `g Q g⁻¹` of `Q ∈ U^2` depend only on the adjacent entries of
`g` and the coordinates of `Q`. -/
private theorem toAdd_stabilizerHom_conjNormal (g : upperUnitriangularGroup (Fin (n + 1)) R)
    (Q : superdiagonalSubgroup (R := R) (n := n + 1) 2) :
    (stabilizerHom R n (MulAut.conjNormal g Q)).toAdd =
      stabilizerAct (adjacentHom R n g).toAdd (stabilizerHom R n Q).toAdd := by
  funext p
  have hp : p.val.1 ≠ p.val.2 := Fin.ne_of_val_ne (by omega)
  -- The matrices `Q - 1` and `bandMatrix` of the coordinates of `Q` agree at distance two.
  have hYY : ∀ k j : Fin (n + 1), (j : ℕ) = k + 2 →
      (((Q : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) - 1 :
        Matrix (Fin (n + 1)) (Fin (n + 1)) R) k j = bandMatrix (stabilizerHom R n Q).toAdd k j := by
    intro k j hkj
    rw [Matrix.sub_apply, Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)), sub_zero, bandMatrix,
      Matrix.of_apply, dite_eq_left (by omega), toAdd_stabilizerHom_apply]
  have hY := (mem_superdiagonalSubgroup_iff_vanishesBelow 2 _).1 Q.property
  have hY'2 := vanishesBelow_two_bandMatrix (stabilizerHom R n Q).toAdd
  have hconj := conjNormal_sub_one_apply g Q (i := p.val.1) (j := p.val.2) p.property.2
  rw [Matrix.sub_apply, Matrix.one_apply_ne hp, sub_zero] at hconj
  rw [toAdd_stabilizerHom_apply, hconj, stabilizerAct, Matrix.sub_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne hp, sub_zero,
    mul_apply_eq_of_adjacent (vanishesBelow_one_sub_one g) (vanishesBelow_one_sub_one _)
      (sub_one_apply_eq_sparseLift g) hY hY'2 hYY p.property.2,
    mul_apply_eq_of_adjacent' (vanishesBelow_one_sub_one g) (vanishesBelow_one_sub_one _)
      (sub_one_apply_eq_sparseLift g) hY hY'2 hYY p.property.2,
    toAdd_stabilizerHom_apply, add_sub_assoc]

/-- **Conjugation on the abelianized stabilizer.** The coordinates of a conjugate `g Q g⁻¹` of
`Q ∈ U^2` are those of `Q` corrected by the additive commutator `S L - L S` of the sparse lift `S`
of the adjacent entries of `g` and the lift `L` of the coordinates of `Q`. In particular they
depend only on the class of `g` in `U ⧸ U^2` and the class of `Q` in `U^2 ⧸ U^4`. -/
theorem toAdd_stabilizerHom_conjNormal_apply (g : upperUnitriangularGroup (Fin (n + 1)) R)
    (Q : superdiagonalSubgroup (R := R) (n := n + 1) 2) (p : StabilizerPosition n) :
    (stabilizerHom R n (MulAut.conjNormal g Q)).toAdd p =
      ((Q : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) p.val.1 p.val.2 +
        (((sparseLift R (adjacentHom R n g).toAdd : GL (Fin (n + 1)) R) :
              Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
            ((stabilizerLift R (stabilizerHom R n Q).toAdd :
              upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) -
          (((stabilizerLift R (stabilizerHom R n Q).toAdd :
              upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) :
              Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
            ((sparseLift R (adjacentHom R n g).toAdd : GL (Fin (n + 1)) R) :
              Matrix (Fin (n + 1)) (Fin (n + 1)) R)) p.val.1 p.val.2 := by
  rw [toAdd_stabilizerHom_conjNormal, stabilizerAct_apply, toAdd_stabilizerHom_apply]

/-- Inner conjugation by an element of `U^2` acts trivially on the abelianized stabilizer. -/
theorem stabilizerHom_conjNormal_of_mem {g : upperUnitriangularGroup (Fin (n + 1)) R}
    (hg : g ∈ superdiagonalSubgroup (R := R) (n := n + 1) 2)
    (Q : superdiagonalSubgroup (R := R) (n := n + 1) 2) :
    stabilizerHom R n (MulAut.conjNormal g Q) = stabilizerHom R n Q := by
  have h : MulAut.conjNormal g Q = ⟨g, hg⟩ * Q * (⟨g, hg⟩ : superdiagonalSubgroup (R := R) 2)⁻¹ :=
    Subtype.ext (by
      rw [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv])
  rw [h, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

end Ring

section CommRing

variable [CommRing R]

variable (R n) in
/-- The representation of the adjacent quotient `A = Rⁿ` on the coordinates `R^{2n-3}` of the
abelianized stabilizer `U^2 ⧸ U^4` induced by conjugation in `U`
(`TauCeti.UpperUnitriangularGroup.stabilizerHom_conjNormal`). The tuple `a` sends the coordinates
`b` to `b` corrected by the additive commutator `S L - L S` of the sparse lift `S` of `a` and the
lift `L` of `b` (`TauCeti.UpperUnitriangularGroup.stabilizerRep_apply`). -/
noncomputable def stabilizerRep :
    Representation R (Multiplicative (Fin n → R)) (StabilizerPosition n → R) where
  toFun a :=
    { toFun := stabilizerAct a.toAdd
      map_add' b b' := by
        funext p
        simp only [stabilizerAct, bandMatrix_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul,
          Matrix.sub_apply, Matrix.add_apply]
        ring
      map_smul' c b := by
        funext p
        simp only [stabilizerAct, bandMatrix_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.sub_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  map_one' := by
    refine LinearMap.ext fun b ↦ funext fun p ↦ ?_
    simp [stabilizerAct, coe_sparseLift]
  map_mul' a a' := by
    refine LinearMap.ext fun b ↦ ?_
    -- Conjugating the lift of `b` by the product of the sparse lifts of `a` and `a'`.
    have key := toAdd_stabilizerHom_conjNormal (sparseLift R a.toAdd * sparseLift R a'.toAdd)
      (stabilizerLift R b)
    simp only [map_mul, MulAut.mul_apply, toAdd_stabilizerHom_conjNormal, adjacentHom_sparseLift,
      stabilizerHom_stabilizerLift, toAdd_mul, toAdd_ofAdd] at key
    rw [mul_apply_eq_comp]
    -- The underlying function of each linear map above is `stabilizerAct _` by construction.
    change stabilizerAct (a * a').toAdd b = stabilizerAct a.toAdd (stabilizerAct a'.toAdd b)
    rw [toAdd_mul]
    exact key.symm

/-- The linear map `stabilizerRep R n a` is `stabilizerAct a.toAdd`. -/
private theorem stabilizerRep_apply_eq_stabilizerAct (a : Multiplicative (Fin n → R))
    (b : StabilizerPosition n → R) : stabilizerRep R n a b = stabilizerAct a.toAdd b :=
  -- The underlying function of `stabilizerRep R n a` is `stabilizerAct a.toAdd` by construction.
  (rfl)

/-- The coordinates of `stabilizerRep R n a b`: those of `b`, corrected by the additive commutator
`S L - L S` of the sparse lift `S` of `a` and the lift `L` of `b`. -/
theorem stabilizerRep_apply (a : Multiplicative (Fin n → R)) (b : StabilizerPosition n → R)
    (p : StabilizerPosition n) :
    stabilizerRep R n a b p = b p +
      (((sparseLift R a.toAdd : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
          ((stabilizerLift R b : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) -
        (((stabilizerLift R b : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) R) *
          ((sparseLift R a.toAdd : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R))
        p.val.1 p.val.2 := by
  rw [stabilizerRep_apply_eq_stabilizerAct, stabilizerAct_apply]

/-- **Conjugation in `U` induces `stabilizerRep`.** The coordinates of a conjugate `g Q g⁻¹` of
`Q ∈ U^2` are those of `Q` acted on by the adjacent entries of `g`. In particular `U^2` acts
trivially, and two elements of `U` with the same image in `U ⧸ U^2` act in the same way. -/
theorem stabilizerHom_conjNormal (g : upperUnitriangularGroup (Fin (n + 1)) R)
    (Q : superdiagonalSubgroup (R := R) (n := n + 1) 2) :
    stabilizerHom R n (MulAut.conjNormal g Q) =
      Multiplicative.ofAdd (stabilizerRep R n (adjacentHom R n g) (stabilizerHom R n Q).toAdd) := by
  rw [stabilizerRep_apply_eq_stabilizerAct, ← toAdd_stabilizerHom_conjNormal, ofAdd_toAdd]

/-! ### The action formula -/

/-- The coordinates of distance two are fixed by the action of `A`. -/
theorem stabilizerRep_apply_of_eq_add_two (a : Multiplicative (Fin n → R))
    (b : StabilizerPosition n → R) {p : StabilizerPosition n}
    (hp : (p.val.2 : ℕ) = p.val.1 + 2) : stabilizerRep R n a b p = b p := by
  have hX := vanishesBelow_one_sub_one (sparseLift R a.toAdd)
  have hY := vanishesBelow_two_bandMatrix b
  have := p.val.2.isLt
  rw [stabilizerRep_apply_eq_stabilizerAct, stabilizerAct, Matrix.sub_apply,
    hX.mul_apply_eq_mul hY (k := ⟨p.val.1 + 1, by omega⟩) rfl (by omega),
    hY.mul_apply_eq_mul hX (k := ⟨p.val.1 + 2, by omega⟩) rfl (by omega),
    hY.apply_eq_zero (i := ⟨p.val.1 + 1, by omega⟩) (by simp only; omega),
    hX.apply_eq_zero (i := ⟨p.val.1 + 2, by omega⟩) (by simp only; omega)]
  simp

/-- **The action formula at distance three.** For `a ∈ A` and coordinates `b`, the coordinate of
`a • b` at a position `(i, i + 3)` is `b_{i,i+3} + aᵢ b_{i+1,i+3} - b_{i,i+2} a_{i+2}`. -/
theorem stabilizerRep_apply_of_eq_add_three (a : Multiplicative (Fin n → R))
    (b : StabilizerPosition n → R) {p : StabilizerPosition n}
    (hp : (p.val.2 : ℕ) = p.val.1 + 3) :
    stabilizerRep R n a b p = b p +
      a.toAdd ⟨p.val.1, by have := p.val.2.isLt; omega⟩ *
        b ⟨(⟨p.val.1 + 1, by have := p.val.2.isLt; omega⟩, p.val.2), by simp only; omega⟩ -
      b ⟨(p.val.1, ⟨p.val.1 + 2, by have := p.val.2.isLt; omega⟩), by simp only; omega⟩ *
        a.toAdd ⟨p.val.1 + 2, by have := p.val.2.isLt; omega⟩ := by
  have hX := vanishesBelow_one_sub_one (sparseLift R a.toAdd)
  have hY := vanishesBelow_two_bandMatrix b
  have := p.val.2.isLt
  rw [stabilizerRep_apply_eq_stabilizerAct, stabilizerAct, Matrix.sub_apply,
    hX.mul_apply_eq_mul hY (k := ⟨p.val.1 + 1, by omega⟩) rfl (by omega),
    hY.mul_apply_eq_mul hX (k := ⟨p.val.1 + 2, by omega⟩) rfl (by omega),
    sparseLift_sub_one_apply _ rfl, sparseLift_sub_one_apply _ (by simp only; omega),
    bandMatrix_apply b ⟨(⟨p.val.1 + 1, by omega⟩, p.val.2), by simp only; omega⟩,
    bandMatrix_apply b ⟨(p.val.1, ⟨p.val.1 + 2, by omega⟩), by simp only; omega⟩, add_sub_assoc]

/-- The basis vectors of distance three are fixed by `A`. -/
theorem stabilizerRep_single_of_eq_add_three (a : Multiplicative (Fin n → R))
    {q : StabilizerPosition n} (hq : (q.val.2 : ℕ) = q.val.1 + 3) (c : R) :
    stabilizerRep R n a (Pi.single q c) = Pi.single q c := by
  funext p
  rcases p.eq_add_two_or_eq_add_three with hp | hp
  · exact stabilizerRep_apply_of_eq_add_two a _ hp
  rw [stabilizerRep_apply_of_eq_add_three a _ hp]
  simp only [Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]
  split_ifs <;> first | omega | ring

/-- **The action formula, first case.** The adjacent generator `e_{i,i+1}(t)` sends the basis
vector `e_{i+1,i+3}` to `e_{i+1,i+3} + t e_{i,i+3}`. -/
theorem stabilizerRep_ofAdd_single_single_of_eq_succ {i : Fin n} (t : R)
    {q : StabilizerPosition n} (hk : q.val.1 = i.succ) (hq : (q.val.2 : ℕ) = q.val.1 + 2)
    (c : R) :
    stabilizerRep R n (Multiplicative.ofAdd (Pi.single i t)) (Pi.single q c) =
      Pi.single q c +
        Pi.single ⟨(i.castSucc, q.val.2), by
          simp only [hq, hk, Fin.val_succ, Fin.val_castSucc]; omega⟩ (t * c) := by
  funext p
  rw [Fin.ext_iff, Fin.val_succ] at hk
  rcases p.eq_add_two_or_eq_add_three with hp | hp
  · rw [stabilizerRep_apply_of_eq_add_two _ _ hp]
    simp only [Pi.add_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff,
      Fin.val_castSucc]
    split_ifs <;> first | omega | ring
  rw [stabilizerRep_apply_of_eq_add_three _ _ hp]
  simp only [toAdd_ofAdd, Pi.add_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff,
    Fin.ext_iff, Fin.val_castSucc]
  split_ifs <;> first | omega | ring

/-- **The action formula, second case.** The adjacent generator `e_{i,i+1}(t)` sends the basis
vector `e_{i-2,i}` to `e_{i-2,i} - t e_{i-2,i+1}`. -/
theorem stabilizerRep_ofAdd_single_single_of_eq_castSucc {i : Fin n} (t : R)
    {q : StabilizerPosition n} (hl : q.val.2 = i.castSucc) (hq : (q.val.2 : ℕ) = q.val.1 + 2)
    (c : R) :
    stabilizerRep R n (Multiplicative.ofAdd (Pi.single i t)) (Pi.single q c) =
      Pi.single q c -
        Pi.single ⟨(q.val.1, i.succ), by
          rw [Fin.ext_iff, Fin.val_castSucc] at hl; simp only [Fin.val_succ]; omega⟩
          (t * c) := by
  funext p
  rw [Fin.ext_iff, Fin.val_castSucc] at hl
  rcases p.eq_add_two_or_eq_add_three with hp | hp
  · rw [stabilizerRep_apply_of_eq_add_two _ _ hp]
    simp only [Pi.sub_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff,
      Fin.val_succ]
    split_ifs <;> first | omega | ring
  rw [stabilizerRep_apply_of_eq_add_three _ _ hp]
  simp only [toAdd_ofAdd, Pi.sub_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff,
    Fin.ext_iff, Fin.val_succ]
  split_ifs <;> first | omega | ring

/-- **The action formula, remaining cases.** The adjacent generator `e_{i,i+1}(t)` fixes every
basis vector `e_kl` with `k ≠ i + 1` and `l ≠ i`. -/
theorem stabilizerRep_ofAdd_single_single_of_ne {i : Fin n} (t : R) {q : StabilizerPosition n}
    (hk : q.val.1 ≠ i.succ) (hl : q.val.2 ≠ i.castSucc) (c : R) :
    stabilizerRep R n (Multiplicative.ofAdd (Pi.single i t)) (Pi.single q c) = Pi.single q c := by
  funext p
  rw [Ne, Fin.ext_iff, Fin.val_succ] at hk
  rw [Ne, Fin.ext_iff, Fin.val_castSucc] at hl
  rcases p.eq_add_two_or_eq_add_three with hp | hp
  · exact stabilizerRep_apply_of_eq_add_two _ _ hp
  rw [stabilizerRep_apply_of_eq_add_three _ _ hp]
  simp only [toAdd_ofAdd, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]
  split_ifs <;> first | omega | ring

/-- The action of `A` on the abelianized stabilizer is trivial exactly when `n ≤ 2`, although the
abelianized stabilizer is abelian: for `n ≥ 3` the generator `e₀₁(1)` sends `e₁₃` to
`e₁₃ + e₀₃`. -/
theorem stabilizerRep_eq_trivial_iff [Nontrivial R] :
    stabilizerRep R n = Representation.trivial R _ _ ↔ n ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · by_contra! hn
    have key := stabilizerRep_ofAdd_single_single_of_eq_succ (n := n) (i := ⟨0, by omega⟩) (1 : R)
      (q := ⟨(⟨1, by omega⟩, ⟨3, by omega⟩), by simp⟩) rfl rfl 1
    rw [h, Representation.trivial_apply, left_eq_add, mul_one] at key
    exact one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun key _))
  · refine MonoidHom.ext fun a ↦ LinearMap.ext fun b ↦ funext fun p ↦ ?_
    rw [Representation.trivial_apply]
    refine stabilizerRep_apply_of_eq_add_two _ _ ?_
    have := p.property
    have := p.val.2.isLt
    omega

end CommRing

end TauCeti.UpperUnitriangularGroup
