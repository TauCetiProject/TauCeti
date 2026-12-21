/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.InformationTheory.Coding.Quantum.Distance

/-!
# Operators acting on a set of qubits

For a register of qubits indexed by a finite type `ι` and a set `A : Finset ι` of qubits, an
operator `x` on the qubits of `A` defines the operator `TauCeti.localOp A x = x ⊗ 1` on the whole
register: it acts as `x` on the qubits of `A` and as the identity on the others. Its entry in row
`s` and column `t` is `x (s|_A) (t|_A)` when the configurations `s` and `t` agree outside `A`, and
`0` otherwise (`TauCeti.localOp_apply`). It is the inclusion `TauCeti.QuantumSpin.inclusion` of the
local algebra of the region `A` into that of the whole register, read on the configurations
`ι → ZMod 2`; so `TauCeti.localOp A` is a unital ⋆-algebra homomorphism, and it is compatible with
the inclusions between regions (`TauCeti.localOp_inclusion`).

The main result is the locality of the Pauli basis: the operators acting only on `A` are exactly
the linear combinations of the Pauli operators `X(a) Z(b)` with `a` and `b` vanishing outside `A`
(`TauCeti.range_localOp`). The Pauli operator of the labels `(a|_A, b|_A)` on the qubits of `A` is
sent to `X(a) Z(b)` (`TauCeti.localOp_pauliOp`), and the Pauli operators on the qubits of `A` span
all the operators on them.

Since such Pauli operators have weight at most `|A|`, a code that detects every Pauli error of
weight at most `t` detects every operator acting on at most `t` qubits
(`Submodule.DetectsUpTo.isDetectable_localOp`), and a code that corrects every Pauli error of
weight at most `t` corrects every family of operators each acting on at most `t` qubits
(`Submodule.isCorrectable_localOp_of_isCorrectable_pauliOp`). This is how statements about the
Pauli errors of bounded weight apply to arbitrary errors on few qubits.

## Main definitions

* `TauCeti.localOp A x`: the operator `x ⊗ 1` on the register, acting as `x` on the qubits of `A`.

## Main statements

* `TauCeti.localOp_pauliOp`: a Pauli operator whose labels vanish outside `A` is the operator
  `x ⊗ 1` for `x` the Pauli operator of the restricted labels.
* `TauCeti.range_localOp`: the operators acting only on `A` are the linear combinations of the
  Pauli operators supported in `A`.
* `Submodule.DetectsUpTo.isDetectable_localOp`: detecting the Pauli errors of weight at most `t`
  implies detecting every operator acting on at most `t` qubits.
* `Submodule.isCorrectable_localOp_of_isCorrectable_pauliOp`: correcting the Pauli errors of
  weight at most `t` implies correcting every family of operators each acting on at most `t`
  qubits.

## References

* A. R. Calderbank, E. M. Rains, P. W. Shor, N. J. A. Sloane, *Quantum error correction via codes
  over GF(4)*, IEEE Transactions on Information Theory 44 (1998), §2, p. 3; arXiv:quant-ph/9608006.
* D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), Theorem 2, p. 4;
  arXiv:0904.2557.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The configurations of the region `Finset.univ` are the configurations of the whole register. -/
private def univConfigEquiv : (↥(Finset.univ : Finset ι) → ZMod 2) ≃ (ι → ZMod 2) :=
  (Equiv.subtypeUnivEquiv Finset.mem_univ).arrowCongr (.refl _)

/-- A configuration of the whole register, read on the region `Finset.univ` and restricted to `A`,
is its restriction to `A`. -/
private theorem restrict₂_univConfigEquiv_symm (A : Finset ι) (s : ι → ZMod 2) :
    Finset.restrict₂ (π := fun _ ↦ ZMod 2) (Finset.subset_univ A) (univConfigEquiv.symm s) =
      A.restrict s :=
  (rfl)

/-- A configuration of the whole register, read on the region `Finset.univ`. -/
private theorem univConfigEquiv_symm_apply (s : ι → ZMod 2) (i : ↥(Finset.univ : Finset ι)) :
    univConfigEquiv.symm s i = s i :=
  (rfl)

variable [DecidableEq ι]

/-- The operator `x ⊗ 1` on the qubits indexed by `ι`, acting as the operator `x` on the qubits of
`A` and as the identity on the other qubits. It is the inclusion
`TauCeti.QuantumSpin.inclusion` of the local algebra of `A` into that of the whole register. -/
noncomputable def localOp (A : Finset ι) :
    Matrix (A → ZMod 2) (A → ZMod 2) ℂ →⋆ₐ[ℂ] Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  (reindexStarAlgEquiv ℂ ℂ univConfigEquiv).toStarAlgHom.comp
    (QuantumSpin.inclusion (Finset.subset_univ A))

/-- The entries of `x ⊗ 1`: the entry in row `s` and column `t` is `x (s|_A) (t|_A)` when `s` and
`t` agree outside `A`, and `0` otherwise. -/
theorem localOp_apply (A : Finset ι) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ)
    (s t : ι → ZMod 2) :
    localOp A x s t = if ∀ i ∉ A, s i = t i then x (A.restrict s) (A.restrict t) else 0 := by
  simp only [localOp, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
    coe_reindexStarAlgEquiv, reindex_apply, submatrix_apply, QuantumSpin.inclusion_apply,
    restrict₂_univConfigEquiv_symm, univConfigEquiv_symm_apply]
  exact if_congr ⟨fun h i hi ↦ h ⟨i, Finset.mem_univ i⟩ hi, fun h i hi ↦ h i hi⟩ rfl rfl

/-- For regions `A ⊆ B`, the operator `x ⊗ 1` on the register is also the operator
`(x ⊗ 1) ⊗ 1`, first extended from `A` to `B`. -/
@[simp]
theorem localOp_inclusion {A B : Finset ι} (h : A ⊆ B) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    localOp B (QuantumSpin.inclusion h x) = localOp A x := by
  simp only [localOp, StarAlgHom.comp_apply, QuantumSpin.inclusion_inclusion]

/-- The conjugate transpose of `x ⊗ 1` is `xᴴ ⊗ 1`. -/
@[simp]
theorem conjTranspose_localOp (A : Finset ι) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    (localOp A x)ᴴ = localOp A xᴴ := by
  simp only [← star_eq_conjTranspose, map_star]

/-- The operator `x ⊗ 1` determines `x`. -/
theorem localOp_injective (A : Finset ι) : Function.Injective (localOp A) :=
  (reindexStarAlgEquiv ℂ ℂ univConfigEquiv).injective.comp
    (QuantumSpin.inclusion_injective (Finset.subset_univ A))

/-- A Pauli operator `X(a) Z(b)` whose labels vanish outside `A` is the operator `x ⊗ 1` for `x`
the Pauli operator `X(a|_A) Z(b|_A)` on the qubits of `A`. -/
theorem localOp_pauliOp {A : Finset ι} {a b : ι → ZMod 2} (ha : ∀ i ∉ A, a i = 0)
    (hb : ∀ i ∉ A, b i = 0) :
    localOp A (pauliOp (A.restrict a) (A.restrict b)) = pauliOp a b := by
  ext s t
  have hdot : A.restrict b ⬝ᵥ A.restrict t = b ⬝ᵥ t := by
    simp only [dotProduct, Finset.restrict]
    rw [Finset.sum_coe_sort A fun i ↦ b i * t i]
    exact Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by simp [hb i hi]
  have hcond : ((∀ i ∉ A, s i = t i) ∧ A.restrict s = A.restrict t + A.restrict a) ↔
      s = t + a := by
    refine ⟨fun ⟨hoff, hA⟩ ↦ funext fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ A
      · simpa using congr_fun hA ⟨i, hi⟩
      · simp [hoff i hi, ha i hi]
    · rintro rfl
      exact ⟨fun i hi ↦ by simp [ha i hi], rfl⟩
  rw [localOp_apply, pauliOp_apply, pauliOp_apply, ← ite_and, hdot]
  exact if_congr hcond rfl rfl

/-- The operators `x ⊗ 1` acting only on the qubits of `A` are exactly the linear combinations of
the Pauli operators `X(a) Z(b)` whose labels `a` and `b` vanish outside `A`. -/
theorem range_localOp (A : Finset ι) :
    Set.range (localOp A) = Submodule.span ℂ
      ((fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp v.1 v.2) ''
        {v | ∀ i ∉ A, v.1 i = 0 ∧ v.2 i = 0}) := by
  /- The extension by zero of a label on the qubits of `A`: it vanishes outside `A` and restricts
  back to the label. -/
  let extend (c : A → ZMod 2) : ι → ZMod 2 := fun i ↦ if h : i ∈ A then c ⟨i, h⟩ else 0
  have extend_notMem (c : A → ZMod 2) : ∀ i ∉ A, extend c i = 0 := fun i hi ↦ by simp [extend, hi]
  have restrict_extend (c : A → ZMod 2) : A.restrict (extend c) = c := by
    funext i
    simp [extend]
  ext M
  constructor
  · rintro ⟨x, rfl⟩
    rw [← pauliBasis.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun v _ ↦ ?_
    rw [map_smul, pauliBasis_apply]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(extend v.1, extend v.2),
      fun i hi ↦ ⟨extend_notMem _ i hi, extend_notMem _ i hi⟩, ?_⟩)
    simp only [← localOp_pauliOp (extend_notMem v.1) (extend_notMem v.2), restrict_extend]
  · intro hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨v, hv, rfl⟩ := hM
      exact ⟨_, localOp_pauliOp (fun i hi ↦ (hv i hi).1) fun i hi ↦ (hv i hi).2⟩
    | zero => exact ⟨0, map_zero _⟩
    | add M N _ _ hM hN =>
      obtain ⟨x, rfl⟩ := hM
      obtain ⟨y, rfl⟩ := hN
      exact ⟨x + y, map_add _ x y⟩
    | smul c M _ hM =>
      obtain ⟨x, rfl⟩ := hM
      exact ⟨c • x, map_smul _ c x⟩

/-- An operator acting only on the qubits of `A` is a linear combination of the Pauli operators
`X(a) Z(b)` whose labels `a` and `b` vanish outside `A`. -/
theorem localOp_mem_span_pauliOp (A : Finset ι) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    localOp A x ∈ Submodule.span ℂ
      ((fun v : (ι → ZMod 2) × (ι → ZMod 2) ↦ pauliOp v.1 v.2) ''
        {v | ∀ i ∉ A, v.1 i = 0 ∧ v.2 i = 0}) := by
  rw [← SetLike.mem_coe, ← range_localOp]
  exact Set.mem_range_self x

end TauCeti

namespace Submodule

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {t : ℕ}

/-- A code that detects every Pauli error of weight at most `t` detects every operator acting only
on a set of at most `t` qubits. -/
theorem DetectsUpTo.isDetectable_localOp (hQ : Q.DetectsUpTo t) {A : Finset ι}
    (hA : A.card ≤ t) (x : Matrix (A → ZMod 2) (A → ZMod 2) ℂ) :
    Q.IsDetectable (TauCeti.localOp A x) := by
  refine mem_detectableOperators.1 <|
    (span_le (p := Q.detectableOperators)).2 ?_ (TauCeti.localOp_mem_span_pauliOp A x)
  rintro _ ⟨v, hv, rfl⟩
  exact mem_detectableOperators.2 <|
    detectsUpTo_iff.1 hQ v.1 v.2 ((TauCeti.pauliWeight_le_card_of_forall_notMem hv).trans hA)

/-- A code that corrects every Pauli error of weight at most `t` corrects every family of operators
each acting only on a set of at most `t` qubits. -/
theorem isCorrectable_localOp_of_isCorrectable_pauliOp
    (hQ : Q.IsCorrectable
      (fun v : {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.1 v.2 ≤ t} ↦
        TauCeti.pauliOp v.val.1 v.val.2))
    {A : κ → Finset ι} (hA : ∀ k, (A k).card ≤ t)
    (x : ∀ k, Matrix (A k → ZMod 2) (A k → ZMod 2) ℂ) :
    Q.IsCorrectable fun k ↦ TauCeti.localOp (A k) (x k) := by
  rw [isCorrectable_pauliOp_iff] at hQ
  refine isCorrectable_iff_isDetectable.2 fun k l ↦ ?_
  have hcard : (A k ∪ A l).card ≤ 2 * t :=
    (Finset.card_union_le _ _).trans (by have := hA k; have := hA l; omega)
  rw [TauCeti.conjTranspose_localOp,
    ← TauCeti.localOp_inclusion (Finset.subset_union_left : A k ⊆ A k ∪ A l),
    ← TauCeti.localOp_inclusion (Finset.subset_union_right : A l ⊆ A k ∪ A l), ← map_mul]
  exact hQ.isDetectable_localOp hcard _

end Submodule
