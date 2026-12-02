/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.RingTheory.Norm.Units
public import TauCeti.RingTheory.PowerSeries.FrobeniusBasis

import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.NormTrace
import Mathlib.RingTheory.Trace.Basic
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.Norm.Basic
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Coleman's norm and trace operators on power series

For a prime `p` and `(p)`-adically complete commutative ring `O`, Frobenius substitution
`Φ = PowerSeries.frobeniusSubst O p` equips `O⟦X⟧` with the `@[instance_reducible]`
`O⟦X⟧`-algebra `PowerSeries.frobeniusAlgebra O p` (with basis `PowerSeries.frobeniusBasis O p`,
and when `[Nontrivial O]` of rank `p` and isomorphic to `AdjoinRoot (X ^ p - C (1 + X))` via
`TauCeti.Coleman.adjoinRootEquiv p O`). Mathlib's `Algebra.norm`, `TauCeti.Algebra.normUnits`, and
`Algebra.trace` yield Coleman's norm `N`, unit norm, and trace `τ`, with matrix, first-order,
Kummer, and functoriality formulas.

## Main definitions and results

* `TauCeti.Coleman.adjoinRootEquiv`: for `[Nontrivial O]`,
  `AdjoinRoot (X ^ p - C (1 + X)) ≃ₐ[O⟦X⟧] O⟦X⟧` over `PowerSeries.frobeniusAlgebra O p`.
* `TauCeti.Coleman.norm`, `TauCeti.Coleman.normUnits`, `TauCeti.Coleman.trace`,
  `TauCeti.Coleman.leftMulMatrix`: Coleman's norm, unit norm, trace, and multiplication matrix.
* `TauCeti.Coleman.norm_eq_det_leftMulMatrix`, `TauCeti.Coleman.coe_normUnits`,
  `TauCeti.Coleman.trace_eq_trace_leftMulMatrix`,
  `TauCeti.Coleman.trace_eq_p_mul_frobeniusCoord_zero`,
  `TauCeti.Coleman.norm_one_add_frobeniusSubst_mul`,
  `TauCeti.Coleman.norm_frobeniusSubst_sub_one_add_X`, `TauCeti.Coleman.norm_one_add_X`,
  `TauCeti.Coleman.norm_X`, `TauCeti.Coleman.map_leftMulMatrix`, `TauCeti.Coleman.map_norm`,
  `TauCeti.Coleman.map_normUnits`, `TauCeti.Coleman.map_trace`: matrix, trace, first-order,
  Kummer, and functoriality formulas.

## References

* R. F. Coleman, *Division Values in Local Fields*, Invent. Math. 53 (1979), §§II, IV (Thm. 4,
  Lemma 6, Thm. 11).
* J. Coates and R. Sujatha, *Cyclotomic Fields and Zeta Values*, Springer (2006), §2.2
  (Prop. 2.2.3).
* R. Sharifi, *Iwasawa Theory*, §5.4 (Prop. 5.4.3, Def. 5.4.4, Lemma 5.4.14).
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions* (2025), Ch. 10.
* C. Birkbeck et al., `CBirkbeck/padic-L-functions` (`Coleman/NormOperator.lean`, commit
  `45307015169791f1316f23a459c8e92ed5961c54`), whose Frobenius scalar-algebra and
  multiplication-matrix determinant route is generalized here to arbitrary `(p)`-adically complete
  rings `O`.
-/

public noncomputable section

open PowerSeries

namespace TauCeti.Coleman

section Operators

variable (p : ℕ) [Fact p.Prime] (O : Type*) [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O]

omit [Fact (Nat.Prime p)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
private theorem isScalarTower_frobeniusAlgebra :
    @IsScalarTower O O⟦X⟧ O⟦X⟧ _ (frobeniusAlgebra O p).toSMul _ :=
  @IsScalarTower.of_algebraMap_eq O O⟦X⟧ O⟦X⟧ _ _ _ _ (frobeniusAlgebra O p) _ fun c ↦ by
    rw [algebraMap_frobeniusAlgebra_apply, algebraMap_eq, frobeniusSubst_C]

/-- The `O`-algebra map `O⟦X⟧ →ₐ[O] Matrix (Fin p) (Fin p) O⟦X⟧` of left multiplication in
`frobeniusBasis O p`: entry `(i, j)` is `c_{i - j}(f)` (`j ≤ i`) and `c_{p + i - j}(f) * (1 + X)`
(`i < j`). -/
def leftMulMatrix : O⟦X⟧ →ₐ[O] Matrix (Fin p) (Fin p) O⟦X⟧ :=
  @AlgHom.restrictScalars O O⟦X⟧ O⟦X⟧ (Matrix (Fin p) (Fin p) O⟦X⟧)
    _ _ _ _ _ (frobeniusAlgebra O p) _ _ _ (isScalarTower_frobeniusAlgebra p O) inferInstance
    (@Algebra.leftMulMatrix O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p) (Fin p) _ _
      (frobeniusBasis O p))

/-- Coleman's multiplicative norm `N : O⟦X⟧ →* O⟦X⟧` for prime `p` and `(p)`-adically complete `O`,
defined as `@Algebra.norm O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p)`. -/
def norm : O⟦X⟧ →* O⟦X⟧ :=
  @Algebra.norm O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p)

/-- Coleman's multiplicative norm restricted to units, `O⟦X⟧ˣ →* O⟦X⟧ˣ`, defined as
`@TauCeti.Algebra.normUnits O⟦X⟧ _ O⟦X⟧ _ (frobeniusAlgebra O p)`. -/
def normUnits : O⟦X⟧ˣ →* O⟦X⟧ˣ :=
  @TauCeti.Algebra.normUnits O⟦X⟧ _ O⟦X⟧ _ (frobeniusAlgebra O p)

/-- Coleman's trace `τ : O⟦X⟧ →ₗ[O] O⟦X⟧` for prime `p` and `(p)`-adically complete `O`, defined
as `@Algebra.trace O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p)` restricted to `O`. -/
def trace : O⟦X⟧ →ₗ[O] O⟦X⟧ :=
  @LinearMap.restrictScalars O O⟦X⟧ O⟦X⟧ O⟦X⟧
    _ _ _ _ _ _ (frobeniusAlgebra O p).toModule inferInstance
    (@LinearMap.IsScalarTower.compatibleSMul O⟦X⟧ O⟦X⟧ _ _ O O⟦X⟧ _ _
      (frobeniusAlgebra O p).toModule _ inferInstance _ (isScalarTower_frobeniusAlgebra p O)
      inferInstance)
    (@Algebra.trace O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p))

omit [Fact (Nat.Prime p)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
private theorem eval₂_ofId_X_pow_sub_C_one_add_X :
    Polynomial.eval₂
        (@AlgHom.toRingHom O⟦X⟧ O⟦X⟧ O⟦X⟧ _ _ _ _ (frobeniusAlgebra O p)
          (@Algebra.ofId O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p)))
        (1 + X) (Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧)) = 0 := by
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    @AlgHom.toRingHom_eq_coe O⟦X⟧ O⟦X⟧ O⟦X⟧ _ _ _ _ (frobeniusAlgebra O p),
    RingHom.coe_coe, @Algebra.ofId_apply O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p),
    algebraMap_frobeniusAlgebra_apply, frobeniusSubst_one_add_X, sub_self]

private def adjoinRootLiftHom :
    @AlgHom O⟦X⟧ (AdjoinRoot (Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧))) O⟦X⟧
      _ _ _ _ (frobeniusAlgebra O p) :=
  @AdjoinRoot.liftAlgHom O⟦X⟧ O⟦X⟧ O⟦X⟧ _ _ _ _ (frobeniusAlgebra O p)
    (Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧))
    (@Algebra.ofId O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p))
    (1 + X) (eval₂_ofId_X_pow_sub_C_one_add_X p O)

omit [Fact (Nat.Prime p)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
private theorem adjoinRootLiftHom_root :
    adjoinRootLiftHom p O (AdjoinRoot.root (Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧))) =
      1 + X :=
  @AdjoinRoot.liftAlgHom_root O⟦X⟧ O⟦X⟧ O⟦X⟧ _ _ _ _ (frobeniusAlgebra O p)
    (Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧))
    (@Algebra.ofId O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p))
    (1 + X) (eval₂_ofId_X_pow_sub_C_one_add_X p O)

omit [Fact (Nat.Prime p)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
private theorem adjoinRootLiftHom_of (g : O⟦X⟧) :
    adjoinRootLiftHom p O (AdjoinRoot.of (Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧)) g) =
      frobeniusSubst O p g := by
  rw [← AdjoinRoot.algebraMap_eq]
  exact (@AlgHom.commutes O⟦X⟧
    (AdjoinRoot (Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧))) O⟦X⟧
    _ _ _ _ (frobeniusAlgebra O p) (adjoinRootLiftHom p O) g).trans
    (algebraMap_frobeniusAlgebra_apply p g)

private theorem adjoinRootLiftHom_bijective [Nontrivial O] :
    Function.Bijective (adjoinRootLiftHom p O) := by
  let P : Polynomial O⟦X⟧ := Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧)
  let hp := Polynomial.monic_X_pow_sub_C (1 + X : O⟦X⟧) (Fact.out : p.Prime).ne_zero
  let pb := AdjoinRoot.powerBasis' hp
  have hdim : pb.dim = p :=
    (AdjoinRoot.powerBasis'_dim hp).trans (Polynomial.natDegree_X_pow_sub_C _)
  refine ⟨(injective_iff_map_eq_zero (adjoinRootLiftHom p O)).2 fun z hz ↦ ?_, fun f ↦ ?_⟩
  · have hrepr : frobeniusAssembly O p (fun i : Fin p ↦ pb.basis.repr z (finCongr hdim.symm i)) =
        0 := by
      rw [frobeniusAssembly_apply]
      have hsum : (∑ i : Fin p, (1 + X : O⟦X⟧) ^ (i : ℕ) *
          frobeniusSubst O p (pb.basis.repr z (finCongr hdim.symm i))) =
          adjoinRootLiftHom p O z := by
        conv_rhs => rw [← pb.basis.sum_repr z]
        rw [map_sum, ← Equiv.sum_comp (finCongr hdim.symm)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, pb.basis_eq_pow,
          AdjoinRoot.powerBasis'_gen, map_mul, map_pow, adjoinRootLiftHom_of,
          adjoinRootLiftHom_root, mul_comm]
        simp [finCongr_apply]
      exact hsum.trans hz
    have h0 := (frobeniusAssembly_bijective p).injective (hrepr.trans (map_zero _).symm)
    rw [← pb.basis.sum_repr z]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have hj := congrFun h0 (finCongr hdim j)
      simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Pi.zero_apply] at hj
      rw [hj, zero_smul]
  · refine ⟨∑ i : Fin p, AdjoinRoot.of P (frobeniusCoord O p i f) *
        AdjoinRoot.root P ^ (i : ℕ), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← sum_one_add_X_pow_mul_frobeniusSubst_frobeniusCoord p f]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, adjoinRootLiftHom_of, adjoinRootLiftHom_root, mul_comm]

/-- For nontrivial `O`, `AdjoinRoot (X ^ p - C (1 + X)) ≃ₐ[O⟦X⟧] O⟦X⟧` under
`frobeniusAlgebra O p`, sending `AdjoinRoot.root` to `1 + X`. -/
def adjoinRootEquiv [Nontrivial O] :
    @AlgEquiv O⟦X⟧ (AdjoinRoot (Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧))) O⟦X⟧ _ _ _ _
      (frobeniusAlgebra O p) :=
  @AlgEquiv.ofBijective O⟦X⟧ _ O⟦X⟧ _ _ _ _ (frobeniusAlgebra O p) (adjoinRootLiftHom p O)
    (adjoinRootLiftHom_bijective p O)

variable {p O}

omit [Fact (Nat.Prime p)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- Definitional characterization of `Coleman.norm` as `Algebra.norm` for `frobeniusAlgebra O p`. -/
theorem norm_def : norm p O = @Algebra.norm O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p) :=
  (rfl)

omit [Fact (Nat.Prime p)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- Definitional characterization of `Coleman.trace` as `Algebra.trace` for
`frobeniusAlgebra O p`. -/
theorem trace_def (f : O⟦X⟧) :
    trace p O f = @Algebra.trace O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p) f :=
  (rfl)

omit [Fact (Nat.Prime p)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- The underlying power series of `normUnits p O f` is `norm p O f`. -/
@[simp]
theorem coe_normUnits (f : O⟦X⟧ˣ) :
    (normUnits p O f : O⟦X⟧) = norm p O (f : O⟦X⟧) :=
  @TauCeti.Algebra.coe_normUnits O⟦X⟧ _ O⟦X⟧ _ (frobeniusAlgebra O p) f

omit [Fact (Nat.Prime p)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- Coleman's trace is `O⟦X⟧`-linear for `frobeniusSubst`: `τ(Φ(a) * f) = a * τ(f)`. -/
@[simp]
theorem trace_frobeniusSubst_mul (a f : O⟦X⟧) :
    trace p O (frobeniusSubst O p a * f) = a * trace p O f := by
  rw [trace_def, trace_def, ← frobeniusAlgebra_smul,
    @LinearMap.map_smul O⟦X⟧ O⟦X⟧ O⟦X⟧ _ _ _ (frobeniusAlgebra O p).toModule inferInstance
      (@Algebra.trace O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p)) a f,
    smul_eq_mul]

private theorem leftMulMatrix_eq_frobeniusCoord_mul (f : O⟦X⟧) (i j : Fin p) :
    leftMulMatrix p O f i j = frobeniusCoord O p i (f * (1 + X) ^ (j : ℕ)) := by
  rw [leftMulMatrix, AlgHom.restrictScalars_apply,
    @Algebra.leftMulMatrix_eq_repr_mul _ _ _ _ (frobeniusAlgebra O p) (Fin p) _ _
      (frobeniusBasis O p),
    frobeniusBasis_repr_apply, frobeniusBasis_apply]

/-- `adjoinRootEquiv p O` sends the adjoined root to `1 + X`. -/
@[simp]
theorem adjoinRootEquiv_root [Nontrivial O] :
    adjoinRootEquiv p O (AdjoinRoot.root (Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧))) =
      1 + X :=
  adjoinRootLiftHom_root p O

/-- `adjoinRootEquiv p O` sends `AdjoinRoot.of _ g` to `frobeniusSubst O p g`. -/
@[simp]
theorem adjoinRootEquiv_of [Nontrivial O] (g : O⟦X⟧) :
    adjoinRootEquiv p O (AdjoinRoot.of (Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧)) g) =
      frobeniusSubst O p g := by
  rw [← AdjoinRoot.algebraMap_eq,
    @AlgEquiv.commutes _ _ _ _ _ _ _ (frobeniusAlgebra O p) (adjoinRootEquiv p O) g,
    algebraMap_frobeniusAlgebra_apply]

/-- Left multiplication by `Φ(a)` is represented by the scalar diagonal matrix `a • 1`. -/
@[simp]
theorem leftMulMatrix_frobeniusSubst (a : O⟦X⟧) :
    leftMulMatrix p O (frobeniusSubst O p a) = Matrix.diagonal fun _ ↦ a := by
  rw [leftMulMatrix, AlgHom.restrictScalars_apply, ← algebraMap_frobeniusAlgebra_apply,
    @AlgHom.commutes O⟦X⟧ O⟦X⟧ _ _ _ _ (frobeniusAlgebra O p)]
  ext i j; simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]

/-- Explicit formula for the `(i, j)` entry of `leftMulMatrix p O f`. -/
theorem leftMulMatrix_apply (f : O⟦X⟧) (i j : Fin p) :
    leftMulMatrix p O f i j =
      if h : (j : ℕ) ≤ i then frobeniusCoord O p ⟨(i : ℕ) - j, by omega⟩ f
      else frobeniusCoord O p ⟨p + (i : ℕ) - j, by omega⟩ f * (1 + X) := by
  rw [leftMulMatrix_eq_frobeniusCoord_mul]
  conv_lhs => rw [← sum_one_add_X_pow_mul_frobeniusSubst_frobeniusCoord p f, Finset.sum_mul]
  simp only [map_sum, mul_comm ((1 + X : O⟦X⟧) ^ (_ : ℕ)) (frobeniusSubst O p _), mul_assoc,
    ← pow_add, frobeniusCoord_frobeniusSubst_mul, frobeniusCoord_one_add_X_pow]
  rw [Finset.sum_eq_single (i - j) (fun r _ hr ↦ by
    have hne : (i : ℕ) ≠ ((r : ℕ) + j) % p := by
      rw [← Fin.val_add]
      exact fun heq ↦ hr (eq_sub_of_add_eq (Fin.ext heq.symm))
    simp [hne]) (by simp)]
  have hite := Fin.val_add_eq_ite (i - j) j
  rw [sub_add_cancel] at hite
  have hmod : (((i - j : Fin p) : ℕ) + j) % p = i := by rw [← Fin.val_add, sub_add_cancel]
  rw [hmod, ite_eq_left rfl]
  split_ifs at hite with hwrap
  · have hlt : (i : ℕ) < j := by omega
    have hi : (i - j : Fin p) = ⟨p + (i : ℕ) - j, by omega⟩ := Fin.ext (by simp; omega)
    rw [dite_eq_right (not_le.mpr hlt),
      show ((i - j : Fin p) : ℕ) + j = p + i by omega,
      Nat.add_div_left _ (Fact.out : p.Prime).pos, Nat.div_eq_of_lt i.isLt, zero_add, pow_one, hi]
  · have hle : (j : ℕ) ≤ i := by omega
    have hi : (i - j : Fin p) = ⟨(i : ℕ) - j, by omega⟩ := Fin.ext (by simp; omega)
    rw [dite_eq_left hle, ← hite, Nat.div_eq_of_lt i.isLt, pow_zero, mul_one, hi]

/-- Expanding `f * (1 + X) ^ j` in `frobeniusBasis O p` recovers column `j` of
`leftMulMatrix p O f`. -/
theorem mul_one_add_X_pow_eq_sum_leftMulMatrix (f : O⟦X⟧) (j : Fin p) :
    f * (1 + X) ^ (j : ℕ) =
      ∑ i : Fin p, (1 + X) ^ (i : ℕ) * frobeniusSubst O p (leftMulMatrix p O f i j) := by
  simpa only [leftMulMatrix_eq_frobeniusCoord_mul] using
    (sum_one_add_X_pow_mul_frobeniusSubst_frobeniusCoord p (f * (1 + X) ^ (j : ℕ))).symm

/-- **Determinant formula for Coleman's norm.** `norm p O f = det (leftMulMatrix p O f)`. -/
theorem norm_eq_det_leftMulMatrix (f : O⟦X⟧) : norm p O f = Matrix.det (leftMulMatrix p O f) :=
  @Algebra.norm_eq_matrix_det O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p) _ _ _ (frobeniusBasis O p) f

/-- **Matrix-trace formula for Coleman's trace.** `trace p O f = trace (leftMulMatrix p O f)`. -/
theorem trace_eq_trace_leftMulMatrix (f : O⟦X⟧) :
    trace p O f = Matrix.trace (leftMulMatrix p O f) :=
  @Algebra.trace_eq_matrix_trace O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p) _ _ _
    (frobeniusBasis O p) f

/-- **Trace formula in the Frobenius basis.** `trace p O f` equals `p` times
`frobeniusCoord O p 0 f`. -/
theorem trace_eq_p_mul_frobeniusCoord_zero (f : O⟦X⟧) :
    trace p O f = (p : O⟦X⟧) * frobeniusCoord O p ⟨0, (Fact.out : p.Prime).pos⟩ f := by
  rw [trace_eq_trace_leftMulMatrix, Matrix.trace]
  have hdiag (i : Fin p) :
      leftMulMatrix p O f i i = frobeniusCoord O p ⟨0, (Fact.out : p.Prime).pos⟩ f := by
    simp only [leftMulMatrix_apply, dite_eq_left le_rfl]; congr 1; ext; simp
  simp [Matrix.diag, hdiag]

/-- Coleman's trace of `1` is `p`. -/
@[simp]
theorem trace_one : trace p O 1 = (p : O⟦X⟧) := by
  rw [trace_eq_p_mul_frobeniusCoord_zero, frobeniusCoord_one]; simp

/-- Coleman's trace on `Φ(a)` is `p * a`. -/
@[simp]
theorem trace_frobeniusSubst (a : O⟦X⟧) :
    trace p O (frobeniusSubst O p a) = (p : O⟦X⟧) * a := by
  simpa [mul_comm] using trace_frobeniusSubst_mul (p := p) a 1

/-- Coleman's trace on a constant series `C c` is `p * C c`. -/
@[simp]
theorem trace_C (c : O) : trace p O (C c) = (p : O⟦X⟧) * C c := by
  simpa only [frobeniusSubst_C] using trace_frobeniusSubst (p := p) (C c)

/-- Coleman's trace on `(1 + X) ^ n` is `p * (1 + X) ^ (n / p)` when `p ∣ n`, and `0` otherwise. -/
@[simp]
theorem trace_one_add_X_pow (n : ℕ) :
    trace p O ((1 + X : O⟦X⟧) ^ n) = if p ∣ n then (p : O⟦X⟧) * (1 + X) ^ (n / p) else 0 := by
  simp only [trace_eq_p_mul_frobeniusCoord_zero, frobeniusCoord_one_add_X_pow, eq_comm (a := 0),
    Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> simp

/-- Coleman's trace on `1 + X` is `0`. -/
@[simp]
theorem trace_one_add_X : trace p O (1 + X) = 0 := by
  simpa [Nat.Prime.not_dvd_one (Fact.out : p.Prime)] using trace_one_add_X_pow (p := p) (O := O) 1

/-- Coleman's trace on `X` is `-p`. -/
@[simp]
theorem trace_X : trace p O X = -(p : O⟦X⟧) := by
  have hX : (X : O⟦X⟧) = (1 + X) - 1 := by ring
  rw [hX, map_sub, trace_one_add_X, trace_one, zero_sub]

/-- Coleman's norm of `Φ(a)` is `a ^ p`. -/
@[simp]
theorem norm_frobeniusSubst (a : O⟦X⟧) : norm p O (frobeniusSubst O p a) = a ^ p := by
  rw [norm_def, ← algebraMap_frobeniusAlgebra_apply,
    @Algebra.norm_algebraMap_of_basis O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p) (Fin p) _
      (frobeniusBasis O p) a,
    Fintype.card_fin]

/-- Coleman's norm of `0` is `0`. -/
@[simp]
theorem norm_zero : norm p O 0 = 0 := by
  simpa [zero_pow (Fact.out : p.Prime).ne_zero] using norm_frobeniusSubst (p := p) (0 : O⟦X⟧)

/-- Coleman's norm of a constant series `C c` is `C (c ^ p)`. -/
@[simp]
theorem norm_C (c : O) : norm p O (C c) = C (c ^ p) := by
  simpa only [frobeniusSubst_C, map_pow] using norm_frobeniusSubst (p := p) (C c)

/-- **First-order expansion of Coleman's norm near `1`.** For any `a, f ∈ O⟦X⟧`, there exists
`r ∈ O⟦X⟧` such that `N(1 + Φ(a) * f) = 1 + τ(f) * a + r * a ^ 2`. -/
theorem norm_one_add_frobeniusSubst_mul (a f : O⟦X⟧) :
    ∃ r : O⟦X⟧, norm p O (1 + frobeniusSubst O p a * f) = 1 + trace p O f * a + r * a ^ 2 := by
  simpa only [norm_def, trace_def, ← frobeniusAlgebra_smul] using
    @Algebra.norm_one_add_smul O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p)
      (module_free_frobeniusAlgebra p) (module_finite_frobeniusAlgebra p) a f

/-- **Norm of linear elements `Φ(g) - (1 + X)`.** `N(Φ(g) - (1 + X)) = g ^ p - (1 + X)`. -/
theorem norm_frobeniusSubst_sub_one_add_X (g : O⟦X⟧) :
    norm p O (frobeniusSubst O p g - (1 + X)) = g ^ p - (1 + X) := by
  nontriviality O
  set P : Polynomial O⟦X⟧ := Polynomial.X ^ p - Polynomial.C (1 + X : O⟦X⟧)
  have harg : adjoinRootEquiv p O (AdjoinRoot.of P g - AdjoinRoot.root P) =
      frobeniusSubst O p g - (1 + X) := by
    rw [map_sub, adjoinRootEquiv_of, adjoinRootEquiv_root]
  rw [← harg, norm_def,
    @Algebra.norm_eq_of_algEquiv O⟦X⟧ (AdjoinRoot P) O⟦X⟧ _ _ _ _ (frobeniusAlgebra O p)
      (adjoinRootEquiv p O),
    AdjoinRoot.norm_algebraMap_sub_root
      (Polynomial.monic_X_pow_sub_C (1 + X) (Fact.out : p.Prime).ne_zero) g]
  simp

private theorem norm_eq_neg_one_pow_mul_of_norm_neg {f : O⟦X⟧} (hf : norm p O (-f) = -f) :
    norm p O f = (-1 : O⟦X⟧) ^ (p - 1) * f := by
  nontriviality O
  have hneg : (-1 : O⟦X⟧) ^ p * norm p O f = -f := by
    have h1 := @Algebra.norm_neg O⟦X⟧ O⟦X⟧ _ _ (frobeniusAlgebra O p)
      (module_free_frobeniusAlgebra p) f
    rw [finrank_frobeniusAlgebra p] at h1
    exact h1.symm.trans hf
  have hmul := congrArg (((-1 : O⟦X⟧) ^ p) * ·) hneg
  simp only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
  rw [hmul, neg_eq_neg_one_mul f, ← mul_assoc]
  congr 1; conv_lhs => rw [(Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm, pow_succ]
  ring

/-- **Norm of `1 + X`:** `N(1 + X) = (-1) ^ (p - 1) * (1 + X)`. -/
@[simp]
theorem norm_one_add_X : norm p O (1 + X) = (-1 : O⟦X⟧) ^ (p - 1) * (1 + X) :=
  norm_eq_neg_one_pow_mul_of_norm_neg <| by
    simpa [zero_pow (Fact.out : p.Prime).ne_zero] using
      norm_frobeniusSubst_sub_one_add_X (p := p) (0 : O⟦X⟧)

/-- **Norm of `X`:** `N(X) = (-1) ^ (p - 1) * X`. -/
@[simp]
theorem norm_X : norm p O X = (-1 : O⟦X⟧) ^ (p - 1) * X :=
  norm_eq_neg_one_pow_mul_of_norm_neg <| by
    simpa using norm_frobeniusSubst_sub_one_add_X (p := p) (1 : O⟦X⟧)

/-- Coefficientwise change of base ring commutes with `leftMulMatrix`. -/
@[simp]
theorem map_leftMulMatrix {O' : Type*} [CommRing O'] [IsAdicComplete (Ideal.span {(p : O')}) O']
    (φ : O →+* O') (f : O⟦X⟧) :
    (leftMulMatrix p O f).map (PowerSeries.map φ) =
      leftMulMatrix p O' (PowerSeries.map φ f) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, leftMulMatrix_apply]
  split_ifs <;> simp [map_frobeniusCoord]

/-- Functoriality of Coleman's norm along any homomorphism between `(p)`-adically complete rings. -/
@[simp]
theorem map_norm {O' : Type*} [CommRing O'] [IsAdicComplete (Ideal.span {(p : O')}) O']
    (φ : O →+* O') (f : O⟦X⟧) :
    PowerSeries.map φ (norm p O f) = norm p O' (PowerSeries.map φ f) := by
  rw [norm_eq_det_leftMulMatrix, norm_eq_det_leftMulMatrix, RingHom.map_det,
    RingHom.mapMatrix_apply, map_leftMulMatrix]

/-- Functoriality of Coleman's unit norm along any homomorphism between `(p)`-adically complete
rings. -/
@[simp]
theorem map_normUnits {O' : Type*} [CommRing O'] [IsAdicComplete (Ideal.span {(p : O')}) O']
    (φ : O →+* O') (f : O⟦X⟧ˣ) :
    Units.map (PowerSeries.map φ : O⟦X⟧ →* O'⟦X⟧) (normUnits p O f) =
      normUnits p O' (Units.map (PowerSeries.map φ : O⟦X⟧ →* O'⟦X⟧) f) :=
  Units.ext <| by simp

/-- Functoriality of Coleman's trace along any homomorphism of `(p)`-adically complete rings. -/
@[simp]
theorem map_trace {O' : Type*} [CommRing O'] [IsAdicComplete (Ideal.span {(p : O')}) O']
    (φ : O →+* O') (f : O⟦X⟧) :
    PowerSeries.map φ (trace p O f) = trace p O' (PowerSeries.map φ f) := by
  rw [trace_eq_p_mul_frobeniusCoord_zero, trace_eq_p_mul_frobeniusCoord_zero, map_mul, map_natCast,
    map_frobeniusCoord]

end Operators

section Examples

example : norm 2 (ZMod 2) (1 + X) = -(1 + X) := by simp

example : norm 3 (ZMod 3) (1 + X) = 1 + X ∧ norm 3 (ZMod 3) X = X ∧
    trace 3 (ZMod 3) (1 + X) = 0 := by simp

example {O : Type*} [CommRing O] [IsAdicComplete (Ideal.span {(2 : O)}) O] :
    norm 2 O (1 + X) = -(1 + X) ∧ norm 2 O X = -X := by simp

example {O : Type*} [CommRing O] [IsAdicComplete (Ideal.span {(3 : O)}) O] :
    norm 3 O (1 + X) = 1 + X ∧ trace 3 O 1 = 3 ∧ norm 3 O (C 2) = C 8 := by
  refine ⟨by simp, by simp, ?_⟩; rw [norm_C]; norm_num

end Examples

end TauCeti.Coleman
