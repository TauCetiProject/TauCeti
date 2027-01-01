/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.End.OrbitType.Basic
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.End.OrbitType.Charpoly
import TauCeti.LinearAlgebra.End.OrbitType.Realization

/-!
# The conjugacy classes of `GL_n` over a field

Let `K` be a field. The orbit type of a matrix `A` assigns to each monic irreducible polynomial `f`
over `K` the partition whose parts are the exponents `m` of the summands `K[X] ⧸ (f ^ m)` of the
`K[X]`-module on which `X` acts by `A`. It is a complete invariant of `A` up to conjugacy, and `A`
is invertible exactly when its partition at `f = X` is empty. So the conjugacy classes of `GL_n(K)`
correspond to the functions `μ` from the monic irreducible polynomials `f ≠ X` to partitions, almost
all of them empty, with `∑ f, |μ f| * deg f = n`.

For an element `g` with Jordan decomposition `g = s u`, the centralizer of `s` is the product over
`f` of the groups `GL_{|μ f|}(K[X] ⧸ (f))` if `K` is perfect, and `μ f` is the Jordan type of the
component of `u` at `f`. In terms of `g` alone, the partition `μ f` is determined by the
dimensions `deg f * ∑ i, min (μ f)ᵢ k` of the kernels of `f(g) ^ k`
(`Module.End.finrank_ker_aeval_pow_eq_natDegree_mul_sum_orbitType`,
`Module.End.orbitType_parts_eq_of_finrank_ker`).

## Main declarations

* `Matrix.GeneralLinearGroup.isConj_iff_orbitType_eq`: two invertible matrices are conjugate exactly
  when they have the same orbit type.
* `TauCeti.conjClassesGLEquivPartitionFamily`: the bijection between the conjugacy classes of `GL_n`
  and the functions `μ`.
* `TauCeti.coe_conjClassesGLEquivPartitionFamily_mk`: the function attached to the class of `g`
  is its orbit type.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc.
  **80** (1955), 402–447, §1.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter IV, §2.
-/

public section

open Matrix Module Module.End Polynomial TauCeti.Polynomial

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Two invertible matrices over a field are conjugate exactly when they have the same orbit
type. -/
theorem Matrix.GeneralLinearGroup.isConj_iff_orbitType_eq {g h : GL n K} :
    IsConj g h ↔
      orbitType (Matrix.toLin' (g : Matrix n n K)) = orbitType (Matrix.toLin' (h : Matrix n n K)) :=
  IsConj.units_val_iff.symm.trans Matrix.isConj_iff_orbitType_eq

namespace TauCeti

/-- A matrix is invertible exactly when its orbit type at `X` is empty. -/
private theorem isUnit_iff_orbitType_toLin'_X {A : Matrix n n K} :
    IsUnit A ↔ (orbitType (toLin' A) (monicIrreducibleX K)).1 = 0 := by
  rw [← isUnit_iff_orbitType_X]
  exact (MulEquiv.isUnit_map (toLinAlgEquiv' : Matrix n n K ≃ₐ[K] _)).symm

/-- A sum over all monic irreducible polynomials whose term at `X` vanishes is the sum over those
other than `X`. -/
private theorem finsum_ne_X_eq {F : MonicIrreducible K → ℕ} (hF : F (monicIrreducibleX K) = 0) :
    ∑ᶠ f : {f : MonicIrreducible K // f ≠ monicIrreducibleX K}, F f.val = ∑ᶠ f, F f := by
  rw [finsum_subtype_eq_finsum_cond]
  refine finsum_congr fun f ↦ ?_
  by_cases hf : f = monicIrreducibleX K
  · simp [hf, hF]
  · simp [hf]

/-- The orbit type of an invertible matrix has the size of the matrix, computed away from `X`. -/
private theorem finsum_orbitType_ne_X (g : GL n K) :
    ∑ᶠ f : {f : MonicIrreducible K // f ≠ monicIrreducibleX K},
      (orbitType (toLin' (g : Matrix n n K)) f.val).1 * f.val.val.natDegree = Fintype.card n := by
  rw [finsum_ne_X_eq (F := fun f ↦ (orbitType (toLin' (g : Matrix n n K)) f).1 * f.val.natDegree)
    (by rw [isUnit_iff_orbitType_toLin'_X.1 g.isUnit, zero_mul])]
  simp_rw [mul_comm _ (natDegree _)]
  rw [finsum_natDegree_mul_orbitType_fst, finrank_fintype_fun_eq_card]

/-- Two invertible matrices whose orbit types agree away from `X` are conjugate. -/
private theorem isConj_of_forall_ne_X {g h : GL n K} (hgh : ∀ f, f ≠ monicIrreducibleX K →
    orbitType (toLin' (g : Matrix n n K)) f = orbitType (toLin' (h : Matrix n n K)) f) :
    IsConj g h := by
  refine GeneralLinearGroup.isConj_iff_orbitType_eq.2 (funext fun f ↦ ?_)
  by_cases hf : f = monicIrreducibleX K
  · have hX (u : GL n K) :
        (orbitType (toLin' (u : Matrix n n K)) (monicIrreducibleX K)).2.parts = 0 :=
      (Nat.Partition.parts_eq_zero_iff _).2 (isUnit_iff_orbitType_toLin'_X.1 u.isUnit)
    exact sigmaPartition_ext (by rw [hf, hX, hX])
  · exact hgh f hf

/-- Every function `μ` of total size `n` is the orbit type, away from `X`, of an invertible
matrix. -/
private theorem exists_orbitType_eq_of_ne_X
    {μ : {f : MonicIrreducible K // f ≠ monicIrreducibleX K} → Σ m, Nat.Partition m}
    (hμ : {f | (μ f).1 ≠ 0}.Finite)
    (hsum : ∑ᶠ f, (μ f).1 * f.val.val.natDegree = Fintype.card n) :
    ∃ g : GL n K, ∀ f, orbitType (toLin' (g : Matrix n n K)) f.val = μ f := by
  classical
  -- Extend `μ` by the empty partition at `X`.
  let Φ (f : MonicIrreducible K) : Σ m, Nat.Partition m :=
    if h : f = monicIrreducibleX K then ⟨0, default⟩ else μ ⟨f, h⟩
  have hΦ (f : {f : MonicIrreducible K // f ≠ monicIrreducibleX K}) : Φ f.val = μ f :=
    dite_eq_right f.property
  have hX : (Φ (monicIrreducibleX K)).1 = 0 := by simp [Φ]
  obtain ⟨A, hA⟩ := (Matrix.exists_orbitType_toLin'_eq_iff (n := n) (Φ := Φ)).2 ⟨by
    refine (hμ.image Subtype.val).subset fun f hf ↦ ?_
    have h : f ≠ monicIrreducibleX K := fun h ↦ hf (h ▸ hX)
    exact ⟨⟨f, h⟩, by rwa [Set.mem_ofPred_eq, ← hΦ], rfl⟩, by
    rw [← hsum, ← finsum_ne_X_eq (by rw [hX, mul_zero])]
    exact finsum_congr fun f ↦ by rw [hΦ, mul_comm]⟩
  have hu : IsUnit A := isUnit_iff_orbitType_toLin'_X.2 (by rw [hA, hX])
  exact ⟨hu.unit, fun f ↦ by rw [hu.unit_spec, hA, hΦ]⟩

variable (K n) in
/-- **The conjugacy classes of `GL_n(K)`.** Over a field `K`, they correspond to the functions `μ`
from the monic irreducible polynomials `f ≠ X` to partitions, almost all of them empty, with
`∑ f, |μ f| * deg f = n`. The function attached to the class of `g` is the orbit type of `g`, whose
parts at `f` are the exponents `m` of the elementary divisors `f ^ m` of `g`
(`TauCeti.coe_conjClassesGLEquivPartitionFamily_mk`). -/
noncomputable def conjClassesGLEquivPartitionFamily :
    ConjClasses (GL n K) ≃
      {μ : {f : MonicIrreducible K // f ≠ monicIrreducibleX K} → Σ m, Nat.Partition m //
        {f | (μ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (μ f).1 * f.val.val.natDegree = Fintype.card n} :=
  Equiv.ofBijective
    (Quotient.lift (fun g : GL n K ↦ ⟨fun f ↦ orbitType (toLin' (g : Matrix n n K)) f.val,
        (finite_setOf_orbitType_fst_ne_zero _).preimage Subtype.val_injective.injOn,
        finsum_orbitType_ne_X g⟩) fun _ _ hgh ↦ Subtype.ext <| funext fun f ↦
      congrFun (GeneralLinearGroup.isConj_iff_orbitType_eq.1 hgh) f.val)
    ⟨by
      rintro ⟨g⟩ ⟨h⟩ hgh
      exact Quotient.sound <| isConj_of_forall_ne_X fun f hf ↦
        congrFun (congrArg Subtype.val hgh) ⟨f, hf⟩, fun ⟨_, hμ, hsum⟩ ↦
      have ⟨g, hg⟩ := exists_orbitType_eq_of_ne_X hμ hsum
      ⟨ConjClasses.mk g, Subtype.ext (funext hg)⟩⟩

/-- The function attached to the conjugacy class of `g` is the orbit type of `g`. -/
@[simp]
theorem coe_conjClassesGLEquivPartitionFamily_mk (g : GL n K)
    (f : {f : MonicIrreducible K // f ≠ monicIrreducibleX K}) :
    (conjClassesGLEquivPartitionFamily K n (ConjClasses.mk g)).val f =
      orbitType (toLin' (g : Matrix n n K)) f.val :=
  (rfl)

end TauCeti
