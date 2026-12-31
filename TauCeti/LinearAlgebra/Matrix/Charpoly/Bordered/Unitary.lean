/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Bordered.GGPBlock
public import TauCeti.LinearAlgebra.Matrix.InvariantlyEquivalent
public import TauCeti.RingTheory.MvPolynomial.AlgebraicSet
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.Ring.Idempotent.Units
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Bordered.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.Idempotent.Projection
import TauCeti.RingTheory.MvPolynomial.Matrix.Charpoly

/-!
# Stability and stable fibres for the unitary Gan–Gross–Prasad pair

The standard model of the unitary Gan–Gross–Prasad pair over a field `K` is
`GL(K^ι) ⊂ GL(K^ι ⊕ K)`, embedded by `h ↦ diag(h, 1)` (`Matrix.ggpBlock`). The smaller group acts by
conjugation on the Lie algebra of the larger one, the square matrices `x` indexed by `ι ⊕ Unit`, and
the projection `x ↦ x_H` to its own Lie algebra takes the leading block `x.toBlocks₁₁`. The image of
`x` in the invariant-theoretic quotient is its characteristic polynomial.

An element `x` is *stable* if its orbit is Zariski closed and its stabilizer is finite. Zariski
closed sets of matrices are the algebraic sets `TauCeti.IsAlgebraicSet` in the coordinates given by
the entries, that is the common zero sets of polynomials in the entries. This file proves the
following results of Nelson and Venkatesh. They work over an algebraically closed field of
characteristic zero; here `K` is any infinite field.

* `x` is stable if and only if the characteristic polynomials of `x` and `x_H` are coprime
  (`Matrix.isStable_iff_isCoprime_unitary`, [NV21, Theorem 14.2]). Over an algebraically closed
  field this says that `x` and `x_H` have no common eigenvalue.
* For matrices `y` and `z` with coprime characteristic polynomials, the fibre of the elements `x`
  with the invariants of `y` whose projection `x_H` has the invariants of `z` is nonempty, and the
  smaller group acts simply transitively on it (`Matrix.stableFiber_isTorsor_unitary`,
  [NV21, Theorem 14.5]).
* For all `y` and `z`, coprime or not, this fibre is nonempty
  (`Matrix.jointFiber_nonempty_unitary`, [NV21, Lemma 14.6]).

## Method

Coprimality of the two characteristic polynomials says that the last basis vector `e` is cyclic for
`x` and for `xᵀ`. Matrices for which `e` is cyclic are classified by the two characteristic
polynomials up to a unique conjugation, so such an `x` has trivial stabilizer. If the two
characteristic polynomials are coprime, then `e` is cyclic for every matrix with the same two
characteristic polynomials as `x`. So all these matrices form a single orbit, which is cut out by
polynomial equations and is therefore Zariski closed.

Conversely, suppose that `e` is not cyclic for `xᵀ`. Then `K^ι` contains a nonzero `x`-invariant
subspace. Let `P` be an idempotent matrix with this range. The conjugates of `x` by the
one-parameter group `t ↦ 1 + (t - 1) P` have the form `x₀ + t • v`. If the orbit is closed it
contains the limit `x₀`, which this one-parameter group fixes, so the stabilizer is infinite. This
elementary degeneration replaces the appeal to the Hilbert–Mumford criterion in [NV21, §14].
The case that `e` is not cyclic for `x` follows by transposition.

## References

* P. D. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math.
  **226** (2021), 1–209: §14, Theorems 14.2 and 14.5 and Lemma 14.6.
-/

public section

open Polynomial TauCeti

namespace Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- If the characteristic polynomials of a bordered matrix and of its leading block are coprime,
then the last standard basis vector is cyclic. -/
private theorem isControllable_of_isCoprime {x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K}
    (h : IsCoprime x.charpoly x.toBlocks₁₁.charpoly) :
    IsControllable x (replicateCol Unit (Pi.single (Sum.inr ()) 1)) :=
  ((isCoprime_charpoly_toBlocks₁₁_iff_isObservable_and_isControllable x).1 h).2

/-- **Conjugacy on the stable locus.** Let `x` be a bordered matrix over a field whose
characteristic polynomial is coprime to that of its leading block. A bordered matrix `x'` with the
same characteristic polynomial and the same characteristic polynomial of the leading block is
conjugate to `x` through `diag(h, 1)` for exactly one `h` in the general linear group. -/
theorem existsUnique_ggpBlock_mul_mul_ggpBlock_inv_eq_of_isCoprime
    {x x' : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K} (hx : IsCoprime x.charpoly x.toBlocks₁₁.charpoly)
    (h : x.charpoly = x'.charpoly) (h₁₁ : x.toBlocks₁₁.charpoly = x'.toBlocks₁₁.charpoly) :
    ∃! g : GL ι K, ggpBlock (g : Matrix ι ι K) * x * ggpBlock (g⁻¹ : GL ι K) = x' :=
  existsUnique_ggpBlock_mul_mul_ggpBlock_inv_eq (isControllable_of_isCoprime hx)
    (isControllable_of_isCoprime (h ▸ h₁₁ ▸ hx)) h h₁₁

/-- The orbit of a point of the stable locus consists of the matrices with the same two
characteristic polynomials. -/
theorem setOf_ggpBlock_mul_mul_ggpBlock_inv_eq {x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K}
    (hx : IsCoprime x.charpoly x.toBlocks₁₁.charpoly) :
    {w | ∃ h : GL ι K, w = ggpBlock (h : Matrix ι ι K) * x * ggpBlock (h⁻¹ : GL ι K)} =
      {w | w.charpoly = x.charpoly ∧ w.toBlocks₁₁.charpoly = x.toBlocks₁₁.charpoly} := by
  ext w
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.charpoly_ggpBlock_mul_mul_ggpBlock_inv x, by
      rw [toBlocks₁₁_ggpBlock_mul_mul_ggpBlock, coe_units_inv, charpoly_units_conj]⟩
  · rintro ⟨hw, hw₁₁⟩
    obtain ⟨h, hh, -⟩ :=
      existsUnique_ggpBlock_mul_mul_ggpBlock_inv_eq_of_isCoprime hx hw.symm hw₁₁.symm
    exact ⟨h, hh.symm⟩

/-! ### Unstable points -/

section Unstable

/-- Conjugation by the torus of an idempotent matrix `P` whose range is invariant under the leading
block of `x` and killed by the lower left row: the conjugates lie on a line. -/
private theorem ggpBlock_torus_mul_mul_ggpBlock_torus_inv {P : Matrix ι ι K}
    (hP : IsIdempotentElem P) {x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K}
    (h₁₁ : P * x.toBlocks₁₁ * P = x.toBlocks₁₁ * P) (h₂₁ : x.toBlocks₂₁ * P = 0) (t : Kˣ) :
    ggpBlock (hP.torus t : GL ι K).val * x * ggpBlock ((hP.torus t)⁻¹ : GL ι K).val =
      x + ((t : K) - 1) • fromBlocks (P * x.toBlocks₁₁ - x.toBlocks₁₁ * P)
        (P * x.toBlocks₁₂) 0 0 := by
  rw [ggpBlock_mul_mul_ggpBlock, ← map_inv, hP.val_torus, hP.val_torus]
  conv_rhs => enter [1]; rw [← x.fromBlocks_toBlocks]
  rw [fromBlocks_smul, fromBlocks_add, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, by simp⟩
  · simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h₁₁]
    match_scalars <;> simp [← sub_eq_add_neg]
  · simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    module
  · simp [Matrix.mul_add, Matrix.mul_sub, h₂₁]

/-- In the situation of `ggpBlock_torus_mul_mul_ggpBlock_torus_inv`, the missing point of the line
of conjugates, at the parameter `t = 0`, is fixed by the torus. -/
private theorem ggpBlock_torus_mul_sub_mul_ggpBlock_torus_inv {P : Matrix ι ι K}
    (hP : IsIdempotentElem P) {x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K}
    (h₁₁ : P * x.toBlocks₁₁ * P = x.toBlocks₁₁ * P) (h₂₁ : x.toBlocks₂₁ * P = 0) (t : Kˣ) :
    ggpBlock (hP.torus t : GL ι K).val *
        (x - fromBlocks (P * x.toBlocks₁₁ - x.toBlocks₁₁ * P) (P * x.toBlocks₁₂) 0 0) *
        ggpBlock ((hP.torus t)⁻¹ : GL ι K).val =
      x - fromBlocks (P * x.toBlocks₁₁ - x.toBlocks₁₁ * P) (P * x.toBlocks₁₂) 0 0 := by
  set y := x - fromBlocks (P * x.toBlocks₁₁ - x.toBlocks₁₁ * P) (P * x.toBlocks₁₂) 0 0
  have hA : y.toBlocks₁₁ = x.toBlocks₁₁ - (P * x.toBlocks₁₁ - x.toBlocks₁₁ * P) := by
    simp [y, toBlocks₁₁_sub]
  have hb : y.toBlocks₁₂ = x.toBlocks₁₂ - P * x.toBlocks₁₂ := by
    simp [y, toBlocks₁₂_sub]
  -- Products of the blocks of `x` with `P`, normalized by `P * P = P`.
  have hPA : P * (P * x.toBlocks₁₁) = P * x.toBlocks₁₁ := by rw [← Matrix.mul_assoc, hP.eq]
  have hPb : P * (P * x.toBlocks₁₂) = P * x.toBlocks₁₂ := by rw [← Matrix.mul_assoc, hP.eq]
  have hAP : x.toBlocks₁₁ * P * P = x.toBlocks₁₁ * P := by rw [Matrix.mul_assoc, hP.eq]
  have hPAP : P * (x.toBlocks₁₁ * P) = x.toBlocks₁₁ * P := by rw [← Matrix.mul_assoc, h₁₁]
  have hA₁ : P * y.toBlocks₁₁ = x.toBlocks₁₁ * P := by
    simp only [hA, Matrix.mul_sub, hPA, hPAP, sub_sub_cancel]
  have hA₂ : y.toBlocks₁₁ * P = x.toBlocks₁₁ * P := by
    simp only [hA, Matrix.sub_mul, h₁₁, hAP, sub_self, sub_zero]
  have hb₀ : P * y.toBlocks₁₂ = 0 := by
    simp only [hb, Matrix.mul_sub, hPb, sub_self]
  have hy₂₁ : y.toBlocks₂₁ * P = 0 := by simpa [y, toBlocks₂₁_sub] using h₂₁
  have hinv : P * y.toBlocks₁₁ * P = y.toBlocks₁₁ * P := by rw [hA₁, hA₂, hAP]
  rw [ggpBlock_torus_mul_mul_ggpBlock_torus_inv hP hinv hy₂₁, hA₁, hA₂, hb₀]
  simp

/-- If the orbit of a bordered matrix is Zariski closed and its stabilizer is finite, then no
nonzero idempotent matrix `P` has its range invariant under the leading block and killed by the
lower left row. -/
private theorem eq_zero_of_isStable [Infinite K] {x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K}
    (hclosed : IsAlgebraicSet
      (fun (w : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K) (ij : (ι ⊕ Unit) × (ι ⊕ Unit)) => w ij.1 ij.2)
      {w | ∃ h : GL ι K, w = ggpBlock (h : Matrix ι ι K) * x * ggpBlock (h⁻¹ : GL ι K)})
    (hfin : {h : GL ι K |
      ggpBlock (h : Matrix ι ι K) * x * ggpBlock (h⁻¹ : GL ι K) = x}.Finite)
    {P : Matrix ι ι K} (hP : IsIdempotentElem P)
    (h₁₁ : P * x.toBlocks₁₁ * P = x.toBlocks₁₁ * P) (h₂₁ : x.toBlocks₂₁ * P = 0) : P = 0 := by
  by_contra hP₀
  -- The conjugates of `x` by the torus of `P` are the points `x₀ + t • v` with `t ≠ 0`.
  set v : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K :=
    fromBlocks (P * x.toBlocks₁₁ - x.toBlocks₁₁ * P) (P * x.toBlocks₁₂) 0 0
  -- So the limit `x₀` lies in the orbit of `x`.
  obtain ⟨g, hg⟩ : ∃ g : GL ι K, x - v = ggpBlock g.val * x * ggpBlock (g⁻¹ : GL ι K).val := by
    have hline (t : K) (ht : t ≠ 0) : ∃ h : GL ι K,
        x - v + t • v = ggpBlock h.val * x * ggpBlock (h⁻¹ : GL ι K).val := by
      refine ⟨hP.torus (Units.mk0 t ht), ?_⟩
      rw [ggpBlock_torus_mul_mul_ggpBlock_torus_inv hP h₁₁ h₂₁, Units.val_mk0]
      module
    simpa using hclosed.mem_of_polynomial_path (f := fun t => x - v + t • v)
      (fun ij => ⟨C ((x - v) ij.1 ij.2) + X * C (v ij.1 ij.2), fun t => by simp [mul_comm t]⟩)
      ((Set.finite_singleton (0 : K)).infinite_compl.mono fun t ht => hline t ht) 0
  -- The torus of `P` fixes `x₀`, so a conjugate of it fixes `x`.
  have hfix (t : Kˣ) : ggpBlock (hP.torus t : GL ι K).val * (x - v) *
      ggpBlock ((hP.torus t)⁻¹ : GL ι K).val = x - v :=
    ggpBlock_torus_mul_sub_mul_ggpBlock_torus_inv hP h₁₁ h₂₁ t
  have hinj : Function.Injective fun t : Kˣ => g⁻¹ * hP.torus t * g := by
    intro s t hst
    have h := congrArg Units.val (mul_left_cancel (mul_right_cancel hst))
    rw [hP.val_torus, hP.val_torus, add_left_inj] at h
    exact Units.ext (smul_left_injective K hP₀ h)
  refine Set.infinite_range_of_injective hinj (hfin.subset ?_)
  rintro _ ⟨t, rfl⟩
  have h := hfix t
  rw [hg, ← GeneralLinearGroup.ggpBlock_mul_mul_ggpBlock_inv_mul] at h
  dsimp only
  rw [Set.mem_ofPred_eq, _root_.mul_assoc g⁻¹,
    GeneralLinearGroup.ggpBlock_mul_mul_ggpBlock_inv_mul, h,
    ← GeneralLinearGroup.ggpBlock_mul_mul_ggpBlock_inv_mul]
  simp

/-- If the orbit of a bordered matrix is Zariski closed and its stabilizer is finite, then the last
standard basis vector is a cyclic covector. -/
private theorem isObservable_of_isStable [Infinite K] {x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K}
    (hclosed : IsAlgebraicSet
      (fun (w : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K) (ij : (ι ⊕ Unit) × (ι ⊕ Unit)) => w ij.1 ij.2)
      {w | ∃ h : GL ι K, w = ggpBlock (h : Matrix ι ι K) * x * ggpBlock (h⁻¹ : GL ι K)})
    (hfin : {h : GL ι K |
      ggpBlock (h : Matrix ι ι K) * x * ggpBlock (h⁻¹ : GL ι K) = x}.Finite) :
    IsObservable x (replicateRow Unit (Pi.single (Sum.inr ()) 1)) := by
  rw [isObservable_iff]
  set W := unobservableSubspace x (replicateRow Unit (Pi.single (Sum.inr ()) 1))
  by_contra hW
  -- `W` lies in the hyperplane `K^ι`, so its restriction `U` to `ι` is nonzero.
  have hinr {v : ι ⊕ Unit → K} (hv : v ∈ W) : v ∘ Sum.inr = 0 := by
    have h := mulVec_eq_zero_of_mem_unobservableSubspace hv
    ext i
    simpa [replicateRow_mulVec_eq_const] using congrFun h i
  have hinl (v : ι ⊕ Unit → K) :
      LinearMap.funLeft K K (Sum.inl : ι → ι ⊕ Unit) v = v ∘ Sum.inl := by
    ext i
    simp
  let U := W.map (LinearMap.funLeft K K (Sum.inl : ι → ι ⊕ Unit))
  have hU : U ≠ ⊥ := by
    obtain ⟨v, hv, hv₀⟩ := W.ne_bot_iff.1 hW
    refine U.ne_bot_iff.2 ⟨v ∘ Sum.inl, ⟨v, hv, hinl v⟩, fun h => hv₀ ?_⟩
    rw [← Sum.elim_comp_inl_inr v, h, hinr hv, Sum.elim_zero_zero]
  obtain ⟨P, hP, hP₀, hPU, hPfix⟩ := U.exists_isIdempotentElem_mulVec_eq_self hU
  -- `U` is invariant under the leading block and killed by the lower left row.
  have hmul {u : ι → K} (hu : u ∈ U) : x.toBlocks₁₁ *ᵥ u ∈ U ∧ x.toBlocks₂₁ *ᵥ u = 0 := by
    obtain ⟨v, hv, rfl⟩ := hu
    rw [hinl]
    have hxv := mulVec_mem_unobservableSubspace_of_mem hv
    have h := hinr hxv
    rw [mulVec_comp_inr, hinr hv, mulVec_zero, add_zero] at h
    exact ⟨⟨_, hxv, (hinl _).trans (toBlocks₁₁_mulVec_comp_inl x (hinr hv)).symm⟩, h⟩
  refine hP₀ (eq_zero_of_isStable hclosed hfin hP ?_ ?_)
  · refine ext_iff_mulVec.2 fun u => ?_
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    exact hPfix _ (hmul (hPU u)).1
  · refine ext_iff_mulVec.2 fun u => ?_
    rw [← mulVec_mulVec, (hmul (hPU u)).2, zero_mulVec]

/-- If the orbit of a bordered matrix is Zariski closed and its stabilizer is finite, then the last
standard basis vector is a cyclic vector. -/
private theorem isControllable_of_isStable [Infinite K] {x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K}
    (hclosed : IsAlgebraicSet
      (fun (w : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K) (ij : (ι ⊕ Unit) × (ι ⊕ Unit)) => w ij.1 ij.2)
      {w | ∃ h : GL ι K, w = ggpBlock (h : Matrix ι ι K) * x * ggpBlock (h⁻¹ : GL ι K)})
    (hfin : {h : GL ι K |
      ggpBlock (h : Matrix ι ι K) * x * ggpBlock (h⁻¹ : GL ι K) = x}.Finite) :
    IsControllable x (replicateCol Unit (Pi.single (Sum.inr ()) 1)) := by
  -- Transposition exchanges conjugation by `h` with conjugation by the inverse transpose of `h`. So
  -- `xᵀ` satisfies the same hypotheses.
  let c : GL ι K ≃* GL ι K := GeneralLinearGroup.inverseTranspose
  have htr (h : GL ι K) : (ggpBlock h.val * xᵀ * ggpBlock (h⁻¹ : GL ι K).val)ᵀ =
      ggpBlock (c h).val * x * ggpBlock ((c h)⁻¹ : GL ι K).val := by
    simp only [c, GeneralLinearGroup.coe_inverseTranspose,
      GeneralLinearGroup.coe_inv_inverseTranspose, transpose_mul, transpose_ggpBlock,
      transpose_transpose, mul_assoc]
  have hobs : IsObservable xᵀ (replicateRow Unit (Pi.single (Sum.inr ()) 1)) := by
    refine isObservable_of_isStable ?_ ?_
    · have horbit : {w | ∃ h : GL ι K, w = ggpBlock h.val * xᵀ * ggpBlock (h⁻¹ : GL ι K).val} =
          transpose ⁻¹'
            {w | ∃ h : GL ι K, w = ggpBlock h.val * x * ggpBlock (h⁻¹ : GL ι K).val} := by
        ext w
        rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
        exact (exists_congr fun h => by rw [← htr, transpose_inj]).trans c.surjective.exists.symm
      rw [horbit]
      exact hclosed.preimage fun ij => ⟨.X (ij.2, ij.1), fun y => by simp⟩
    · refine (hfin.preimage c.injective.injOn).subset fun h hh => ?_
      rw [Set.mem_preimage, Set.mem_ofPred_eq, ← htr, hh, transpose_transpose]
  simpa using (isObservable_iff_isControllable_transpose _ _).1 hobs

end Unstable

/-! ### The main theorems -/

variable [Infinite K]

/-- **Disjoint-spectrum stability, unitary case** (Nelson–Venkatesh, Theorem 14.2). Over an infinite
field, a square matrix `x` indexed by `ι ⊕ Unit` has a Zariski closed orbit and a finite stabilizer
under conjugation by `diag(h, 1)`, `h` in the general linear group of `K^ι`, if and only if the
characteristic polynomials of `x` and of its leading block are coprime. The stabilizer is then
trivial (`Matrix.ggpBlock_mul_mul_ggpBlock_inv_eq_self_iff`). Over a finite field every orbit is
Zariski closed and every stabilizer is finite, so the hypothesis on `K` is needed. -/
theorem isStable_iff_isCoprime_unitary (x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K) :
    (IsAlgebraicSet
        (fun (w : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K) (ij : (ι ⊕ Unit) × (ι ⊕ Unit)) => w ij.1 ij.2)
        {w | ∃ h : GL ι K, w = ggpBlock (h : Matrix ι ι K) * x * ggpBlock (h⁻¹ : GL ι K)} ∧
      {h : GL ι K | ggpBlock (h : Matrix ι ι K) * x * ggpBlock (h⁻¹ : GL ι K) = x}.Finite) ↔
    IsCoprime x.charpoly x.toBlocks₁₁.charpoly := by
  constructor
  · rintro ⟨hclosed, hfin⟩
    rw [isCoprime_charpoly_toBlocks₁₁_iff_isObservable_and_isControllable]
    exact ⟨isObservable_of_isStable hclosed hfin, isControllable_of_isStable hclosed hfin⟩
  · intro hx
    constructor
    · rw [setOf_ggpBlock_mul_mul_ggpBlock_inv_eq hx]
      exact (Polynomial.isAlgebraicSet_setOf_charpoly_eq _).inter
        ((Polynomial.isAlgebraicSet_setOf_charpoly_eq _).preimage (f := toBlocks₁₁) fun ij =>
          ⟨.X (.inl ij.1, .inl ij.2), fun y => by simp [toBlocks₁₁]⟩)
    · simp [ggpBlock_mul_mul_ggpBlock_inv_eq_self_iff (isControllable_of_isCoprime hx),
        -coe_units_inv]

/-- **Joint fibres are nonempty, unitary case** (Nelson–Venkatesh, Lemma 14.6). Over an infinite
field, for every `y` indexed by `ι ⊕ Unit` and every `z` indexed by `ι` there is `x` with the same
polynomial conjugation invariants as `y` whose leading block has the same invariants as `z`. No
stability hypothesis is needed. -/
theorem jointFiber_nonempty_unitary (y : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K) (z : Matrix ι ι K) :
    ∃ x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K,
      InvariantlyEquivalent Set.univ {g | IsUnit g} x y ∧
      InvariantlyEquivalent Set.univ {g | IsUnit g} x.toBlocks₁₁ z := by
  simp only [invariantlyEquivalent_univ_iff_charpoly_eq]
  exact exists_charpoly_eq_and_charpoly_toBlocks₁₁_eq y.charpoly_monic z.charpoly_monic
    (charpoly_natDegree_eq_dim y) (charpoly_natDegree_eq_dim z)

/-- **Stable fibres are torsors, unitary case** (Nelson–Venkatesh, Theorem 14.5). Over an infinite
field, let `y` be indexed by `ι ⊕ Unit` and `z` by `ι`, with coprime characteristic polynomials.
The set of `x` with the same polynomial conjugation invariants as `y` whose leading block has the
same invariants as `z` is nonempty and stable under conjugation by `diag(h, 1)`, and the general
linear group of `K^ι` acts simply transitively on it. -/
theorem stableFiber_isTorsor_unitary (y : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K) (z : Matrix ι ι K)
    (hyz : IsCoprime y.charpoly z.charpoly) :
    let F : Set (Matrix (ι ⊕ Unit) (ι ⊕ Unit) K) :=
      {x | InvariantlyEquivalent Set.univ {g | IsUnit g} x y ∧
        InvariantlyEquivalent Set.univ {g | IsUnit g} x.toBlocks₁₁ z}
    F.Nonempty ∧
      (∀ x ∈ F, ∀ h : GL ι K,
        ggpBlock (h : Matrix ι ι K) * x * ggpBlock (h⁻¹ : GL ι K) ∈ F) ∧
      ∀ x ∈ F, ∀ x' ∈ F, ∃! h : GL ι K,
        x' = ggpBlock (h : Matrix ι ι K) * x * ggpBlock (h⁻¹ : GL ι K) := by
  refine ⟨jointFiber_nonempty_unitary y z, ?_, ?_⟩ <;>
    simp only [invariantlyEquivalent_univ_iff_charpoly_eq, Set.mem_ofPred_eq]
  · rintro x ⟨hx, hx₁₁⟩ h
    exact ⟨(h.charpoly_ggpBlock_mul_mul_ggpBlock_inv x).trans hx, by
      rw [toBlocks₁₁_ggpBlock_mul_mul_ggpBlock, coe_units_inv, charpoly_units_conj, hx₁₁]⟩
  · rintro x ⟨hx, hx₁₁⟩ x' ⟨hx', hx'₁₁⟩
    simp only [eq_comm (a := x')]
    exact existsUnique_ggpBlock_mul_mul_ggpBlock_inv_eq_of_isCoprime (by rwa [hx, hx₁₁])
      (hx.trans hx'.symm) (hx₁₁.trans hx'₁₁.symm)

end Matrix
