/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import TauCeti.LinearAlgebra.Matrix.Charpoly.Semisimple
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Classes
import TauCeti.RingTheory.Polynomial.Monic.Count

/-!
# The semisimple conjugacy classes of `GL_n`

Over a perfect field `K`, a conjugacy class of semisimple invertible matrices is determined by its
characteristic polynomial, and every monic polynomial of degree `n` with nonzero constant term
occurs. So the semisimple conjugacy classes of `GL_n(K)` are in bijection with these polynomials
(`Matrix.GeneralLinearGroup.semisimpleConjClassesEquivCharpoly`). Injectivity is the conjugacy
of semisimple matrices with equal characteristic polynomials
(`Matrix.GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple`), which needs no perfectness.
For surjectivity, the companion matrix of such a polynomial is invertible, and its semisimple
Jordan–Chevalley factor has the same characteristic polynomial
(`Matrix.GeneralLinearGroup.exists_isSemisimple_charpoly_eq`).

Over a finite field with `q` elements, counting the monic polynomials of degree `n ≥ 1` with
nonzero constant term gives `q ^ n - q ^ (n - 1)` semisimple classes
(`Matrix.GeneralLinearGroup.card_semisimple_conjClasses`), and hence at least that many
conjugacy classes (`Matrix.GeneralLinearGroup.card_pow_sub_card_pow_le_card_conjClasses`).

A class is called semisimple when all of its elements are semisimple; one semisimple member
suffices (`Matrix.GeneralLinearGroup.forall_mem_carrier_isSemisimple_iff`).

The same classes, over a perfect field, are also the points of the conjugation quotient
`Conj_{GLₙ}` of the algebraic group `GLₙ` (`TauCeti.GeneralLinear.semisimpleConjClassesEquiv`).
The bijection here is the elementary one, with the characteristic polynomial as the explicit
invariant, as needed for counting.

## Main declarations

* `Matrix.GeneralLinearGroup.exists_isSemisimple_charpoly_eq`: over a perfect field, every monic
  polynomial of degree `n` with nonzero constant term is the characteristic polynomial of a
  semisimple element of `GL_n`.
* `Matrix.GeneralLinearGroup.semisimpleConjClassesEquivCharpoly`: the bijection between the
  semisimple conjugacy classes and these polynomials, with
  `Matrix.GeneralLinearGroup.coe_semisimpleConjClassesEquivCharpoly_apply` and
  `Matrix.GeneralLinearGroup.coe_semisimpleConjClassesEquivCharpoly_mk`.
* `Matrix.GeneralLinearGroup.card_semisimple_conjClasses`: there are `q ^ n - q ^ (n - 1)`
  semisimple conjugacy classes in `GL_n(𝔽_q)`, `n ≥ 1`.
* `Matrix.GeneralLinearGroup.card_pow_sub_card_pow_le_card_conjClasses`: `GL_n(𝔽_q)` has at
  least `q ^ n - q ^ (n - 1)` conjugacy classes.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc.
  **80** (1955), 402–447, §1.
* J. Fulman, R. Guralnick, *Bounds on the number and sizes of conjugacy classes in finite
  Chevalley groups with applications to derangements*, Trans. Amer. Math. Soc. **364** (2012),
  §3.2.
-/

public section

open Polynomial

namespace Matrix.GeneralLinearGroup

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- A conjugacy class of invertible matrices consists of semisimple matrices as soon as one of its
members is semisimple. -/
theorem forall_mem_carrier_isSemisimple_iff {R : Type*} [CommRing R] {c : ConjClasses (GL n R)}
    {g : GL n R} (hg : g ∈ c.carrier) :
    (∀ x ∈ c.carrier, Module.End.IsSemisimple (x : Matrix n n R).mulVecLin) ↔
      Module.End.IsSemisimple (g : Matrix n n R).mulVecLin := by
  rw [ConjClasses.mem_carrier_iff_mk_eq] at hg
  subst hg
  refine ⟨fun h ↦ h g ConjClasses.mem_carrier_mk, fun h x hx ↦ ?_⟩
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx
  obtain ⟨P, rfl⟩ := isConj_iff.1 hx.symm
  rwa [isSemisimple_conj_iff]

/-- **Every admissible polynomial is the characteristic polynomial of a semisimple matrix.** Over
a perfect field, a monic polynomial of degree `card n` with nonzero constant term is the
characteristic polynomial of a semisimple element of `GL n K`. -/
theorem exists_isSemisimple_charpoly_eq [PerfectField K] {p : K[X]} (hp : p.Monic)
    (hdeg : p.natDegree = Fintype.card n) (h0 : p.coeff 0 ≠ 0) :
    ∃ g : GL n K, Module.End.IsSemisimple (g : Matrix n n K).mulVecLin ∧
      (g : Matrix n n K).charpoly = p := by
  -- The companion matrix of `p`, indexed by `n`, is invertible with characteristic polynomial
  -- `p`; its semisimple factor keeps the characteristic polynomial.
  let e : n ≃ Fin p.natDegree := Fintype.equivFinOfCardEq hdeg.symm
  let M : Matrix n n K := Matrix.reindex e.symm e.symm p.companion
  have hM : M.charpoly = p := by rw [Matrix.charpoly_reindex, charpoly_companion hp]
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_reindex_self, det_companion hp]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h0
  refine ⟨semisimplePart (mkOfDetNeZero M hdet), isSemisimple_semisimplePart _, ?_⟩
  rw [charpoly_semisimplePart, val_mkOfDetNeZero, hM]

/-- The chosen representative of a conjugacy class has the characteristic polynomial of each
member of the class. -/
private theorem charpoly_choose_eq {c : ConjClasses (GL n K)} {g : GL n K} (hg : g ∈ c.carrier) :
    (c.exists_rep.choose : Matrix n n K).charpoly = (g : Matrix n n K).charpoly :=
  Matrix.charpoly_eq_of_isConj <| IsConj.units_val_iff.2 <| ConjClasses.mk_eq_mk_iff_isConj.1 <|
    (ConjClasses.mem_carrier_iff_mk_eq.1 hg).trans c.exists_rep.choose_spec.symm

variable (K n) in
/-- **The semisimple conjugacy classes of `GL n K` are their characteristic polynomials.** Over a
perfect field `K`, sending a conjugacy class of semisimple invertible matrices to its
characteristic polynomial is a bijection onto the monic polynomials of degree `card n` with
nonzero constant term. -/
noncomputable def semisimpleConjClassesEquivCharpoly [PerfectField K] :
    {c : ConjClasses (GL n K) //
        ∀ g ∈ c.carrier, Module.End.IsSemisimple (g : Matrix n n K).mulVecLin} ≃
      {p : K[X] // p.Monic ∧ p.natDegree = Fintype.card n ∧ p.coeff 0 ≠ 0} :=
  Equiv.ofBijective
    (fun c ↦ ⟨(c.val.exists_rep.choose : Matrix n n K).charpoly, charpoly_monic _,
      charpoly_natDegree_eq_dim _, by
        -- The constant term is `± det`, which is nonzero.
        have h := (Matrix.isUnits_det_units c.val.exists_rep.choose).ne_zero
        rw [det_eq_sign_charpoly_coeff] at h
        exact right_ne_zero_of_mul h⟩)
    (show Function.Bijective _ from ⟨fun ⟨c, hc⟩ ⟨d, hd⟩ h ↦ by
      -- Semisimple matrices with the same characteristic polynomial are conjugate.
      obtain ⟨g, rfl⟩ := c.exists_rep
      obtain ⟨g', rfl⟩ := d.exists_rep
      have hgg := congrArg Subtype.val h
      dsimp only at hgg
      rw [charpoly_choose_eq ConjClasses.mem_carrier_mk,
        charpoly_choose_eq ConjClasses.mem_carrier_mk] at hgg
      refine Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.2 ?_)
      exact (isConj_iff_charpoly_eq_of_isSemisimple g
        (by simpa using hc g ConjClasses.mem_carrier_mk)
        (by simpa using hd g' ConjClasses.mem_carrier_mk)).2 hgg,
    fun ⟨p, hp, hdeg, h0⟩ ↦ by
      -- A semisimple matrix with characteristic polynomial `p` gives a preimage.
      obtain ⟨g, hg, rfl⟩ := exists_isSemisimple_charpoly_eq hp hdeg h0
      exact ⟨⟨ConjClasses.mk g,
        (forall_mem_carrier_isSemisimple_iff ConjClasses.mem_carrier_mk).2 hg⟩,
        Subtype.ext (charpoly_choose_eq ConjClasses.mem_carrier_mk)⟩⟩)

/-- The polynomial attached to a semisimple class is the characteristic polynomial of each of its
members. -/
theorem coe_semisimpleConjClassesEquivCharpoly_apply [PerfectField K]
    (c : {c : ConjClasses (GL n K) //
      ∀ g ∈ c.carrier, Module.End.IsSemisimple (g : Matrix n n K).mulVecLin})
    {g : GL n K} (hg : g ∈ c.val.carrier) :
    (semisimpleConjClassesEquivCharpoly K n c : K[X]) = (g : Matrix n n K).charpoly := by
  rw [semisimpleConjClassesEquivCharpoly, Equiv.ofBijective_apply]
  exact charpoly_choose_eq hg

/-- The polynomial attached to the class of a semisimple matrix is its characteristic
polynomial. -/
@[simp]
theorem coe_semisimpleConjClassesEquivCharpoly_mk [PerfectField K] (g : GL n K)
    (hg : ∀ x ∈ (ConjClasses.mk g).carrier,
      Module.End.IsSemisimple (x : Matrix n n K).mulVecLin) :
    (semisimpleConjClassesEquivCharpoly K n ⟨ConjClasses.mk g, hg⟩ : K[X]) =
      (g : Matrix n n K).charpoly :=
  coe_semisimpleConjClassesEquivCharpoly_apply _ ConjClasses.mem_carrier_mk

/-- **The number of semisimple conjugacy classes of `GL_n(𝔽_q)`.** For a finite field with `q`
elements and `n ≥ 1`, there are `q ^ n - q ^ (n - 1)` conjugacy classes of semisimple elements in
`GL_n(𝔽_q)`, one for each monic polynomial of degree `n` with nonzero constant term. For an infinite
field both sides are `0`. -/
theorem card_semisimple_conjClasses [Nonempty n] :
    Nat.card {c : ConjClasses (GL n K) //
        ∀ g ∈ c.carrier, Module.End.IsSemisimple (g : Matrix n n K).mulVecLin} =
      Nat.card K ^ Fintype.card n - Nat.card K ^ (Fintype.card n - 1) := by
  cases finite_or_infinite K
  · have := Fintype.ofFinite K
    rw [Nat.card_congr (semisimpleConjClassesEquivCharpoly K n), Nat.card_eq_fintype_card (α := K),
      ← TauCeti.Polynomial.ncard_monic_eval_ne Fintype.card_pos (0 : K) 0, ← Nat.card_coe_set_eq]
    simp only [Set.coe_ofPred, ← coeff_zero_eq_eval_zero]
  · -- Over an infinite field, the classes of the nonzero scalars are infinitely many.
    have : Infinite {c : ConjClasses (GL n K) //
        ∀ g ∈ c.carrier, Module.End.IsSemisimple (g : Matrix n n K).mulVecLin} := by
      have : Infinite ↥({0}ᶜ : Set K) := (Set.finite_singleton (0 : K)).infinite_compl.to_subtype
      refine Infinite.of_injective (fun a : ↥({0}ᶜ : Set K) ↦
        ⟨ConjClasses.mk (scalar n (Units.mk0 a.val (Set.mem_compl_singleton_iff.1 a.property))),
          (forall_mem_carrier_isSemisimple_iff ConjClasses.mem_carrier_mk).2 ?_⟩) fun a b hab ↦ ?_
      · have : (Matrix.scalar n a.val).mulVecLin = a.val • LinearMap.id := by
          ext
          simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
        rw [coe_scalar, Units.val_mk0, this]
        exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id
      · have := TauCeti.isConj_scalar_iff (n := n) _ _ |>.1 <|
          ConjClasses.mk_eq_mk_iff_isConj.1 (congrArg Subtype.val hab)
        exact Subtype.ext (congrArg Units.val this)
    simp [Nat.card_eq_zero_of_infinite, Fintype.card_ne_zero]

/-- **`GL_n(𝔽_q)` has at least `q ^ n - q ^ (n - 1)` conjugacy classes**: the semisimple classes
alone number `q ^ n - q ^ (n - 1)`. -/
theorem card_pow_sub_card_pow_le_card_conjClasses :
    Nat.card K ^ Fintype.card n - Nat.card K ^ (Fintype.card n - 1) ≤
      Nat.card (ConjClasses (GL n K)) := by
  cases isEmpty_or_nonempty n
  · simp [Fintype.card_eq_zero]
  cases finite_or_infinite K
  · rw [← card_semisimple_conjClasses]
    exact Finite.card_subtype_le _
  · simp [Nat.card_eq_zero_of_infinite, Fintype.card_ne_zero]

end Matrix.GeneralLinearGroup
