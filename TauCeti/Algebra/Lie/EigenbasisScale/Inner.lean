/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Killing
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Lie.CompactRealForm.Commute
public import TauCeti.Algebra.Lie.EigenbasisScale

/-!
# The automorphism `P^{1/4}` is inner

Let `b` be a basis of eigenvectors of a bracket-preserving endomorphism `N` of a Lie algebra `L`
with nonzero eigenvalues `ν`. The bracket of eigenvectors of eigenvalues `s` and `t` is an
eigenvector of eigenvalue `s t`, so for a function `F` with `F (s t) = F s + F t` on nonzero
arguments, the scaling `Module.Basis.scale b ν F` is a derivation of `L`
(`Module.Basis.scaleLieDerivation`). For a complex Lie algebra and real eigenvalues,
`F = log √|·|` gives the derivation `Module.Basis.logSqrtAbsLieDerivation`, the logarithm of the
automorphism `Module.Basis.sqrtAbsLieEquiv` scaling each eigenvector of eigenvalue `ν` by `√|ν|`.

When the Killing form of `L` is nondegenerate every derivation is inner
(`LieDerivation.IsKilling.exists_eq_ad`), so `log √|·|` scaling is `ad X` for some `X ∈ L`, and
`sqrtAbsLieEquiv` is the inner automorphism `exp (ad X)`: in the basis `b`, its matrix is the
matrix exponential of the matrix of `ad X`
(`Module.Basis.exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad`). Both matrices are diagonal, with entries
`√|ν i|` and `log √|ν i|`.

Applied to the eigenbasis of `στ` for a conjugation `σ` and a compact conjugation `τ`, this is the
inner automorphism `P^{1/4}`, `P = (στ)²`, that conjugates `τ` to a compact conjugation commuting
with `σ` (`TauCeti.IsCompactConjugation.exists_exp_ad_commute`).

## Main definitions

* `Module.Basis.scaleLieDerivation`: the scaling of an eigenbasis by an additive function of the
  eigenvalues, as a derivation.
* `Module.Basis.logSqrtAbsLieDerivation`: the scaling by `log √|·|`.

## Main results

* `Module.Basis.scale_lie_eq_add`: the scaling by an additive function satisfies the Leibniz rule.
* `Module.Basis.exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad`: `sqrtAbsLieEquiv` is `exp (ad X)`.
* `TauCeti.IsCompactConjugation.exists_exp_ad_commute`: a compact conjugation can be conjugated
  by an inner automorphism `exp (ad X)` to commute with a given conjugation.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, Chapter VI, §2.
-/

public section

namespace Module.Basis

section ScaleDerivation

variable {ι k K L : Type*} [Field k] [CommRing K] [IsDomain K] [Algebra k K] [LieRing L]
  [LieAlgebra K L] (b : Basis ι K L) (ν : ι → k) {N : L →ₗ[K] L}
  (hb : ∀ i, N (b i) = algebraMap k K (ν i) • b i)
include hb

/-- **Scaling an eigenbasis by an additive function is a derivation.** If `b` is a basis of
eigenvectors of a bracket-preserving `N` with nonzero eigenvalues `ν` and
`F (s t) = F s + F t` for nonzero `s` and `t`, then `b.scale ν F` satisfies the Leibniz rule. -/
theorem scale_lie_eq_add (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0) (F : k → k)
    (hF : ∀ s t, s ≠ 0 → t ≠ 0 → F (s * t) = F s + F t) (x y : L) :
    b.scale ν F ⁅x, y⁆ = ⁅b.scale ν F x, y⁆ + ⁅x, b.scale ν F y⁆ := by
  have hx : x ∈ Submodule.span K (Set.range b) := b.mem_span x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hy : y ∈ Submodule.span K (Set.range b) := b.mem_span y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      have hv : N ⁅b i, b j⁆ = algebraMap k K (ν i * ν j) • ⁅b i, b j⁆ := by
        rw [hN, hb, hb, smul_lie, lie_smul, smul_smul, map_mul]
      rw [b.scale_apply_of_eigenvector ν hb F hv, scale_apply_basis, scale_apply_basis, smul_lie,
        lie_smul, hF _ _ (hν i) (hν j), map_add, add_smul]
    | zero => simp
    | add y y' _ _ hy hy' =>
      rw [lie_add, map_add, hy, hy', map_add, lie_add, lie_add]
      abel
    | smul a y _ hy => rw [lie_smul, map_smul, hy, map_smul, lie_smul, smul_add, lie_smul]
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_lie, map_add, hx, hx', map_add, add_lie, add_lie]
    abel
  | smul a x _ hx => rw [smul_lie, map_smul, hx, map_smul, smul_lie, smul_add, smul_lie]

/-- The scaling `b.scale ν F` of an eigenbasis of a bracket-preserving endomorphism with nonzero
eigenvalues, by a function `F` with `F (s t) = F s + F t` on nonzero arguments, as a derivation of
`L` (`Module.Basis.scale_lie_eq_add`). -/
noncomputable def scaleLieDerivation (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0)
    (F : k → k) (hF : ∀ s t, s ≠ 0 → t ≠ 0 → F (s * t) = F s + F t) : LieDerivation K L L where
  __ := b.scale ν F
  leibniz' x y := by
    rw [b.scale_lie_eq_add ν hb hN hν F hF, ← lie_skew y (b.scale ν F x), sub_neg_eq_add,
      add_comm]

/-- `scaleLieDerivation` is the scaling `b.scale ν F`. -/
@[simp]
theorem scaleLieDerivation_apply (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0)
    (F : k → k) (hF : ∀ s t, s ≠ 0 → t ≠ 0 → F (s * t) = F s + F t) (x : L) :
    b.scaleLieDerivation ν hb hN hν F hF x = b.scale ν F x :=
  (rfl)

end ScaleDerivation

section SqrtAbs

variable {ι L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Basis ι ℂ L) (ν : ι → ℝ)
  {N : L →ₗ[ℂ] L} (hb : ∀ i, N (b i) = (ν i : ℂ) • b i)
include hb

/-- The eigenbasis hypothesis with the real eigenvalues mapped by `algebraMap ℝ ℂ`. -/
private theorem apply_eq_algebraMap_smul' (i : ι) : N (b i) = algebraMap ℝ ℂ (ν i) • b i := by
  rw [Complex.coe_algebraMap, hb]

omit hb in
/-- `log √|·|` turns products of nonzero reals into sums. -/
private theorem log_sqrt_abs_mul {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Real.log √|s * t| = Real.log √|s| + Real.log √|t| := by
  rw [abs_mul, Real.sqrt_mul (abs_nonneg s), Real.log_mul
    (Real.sqrt_pos.2 (abs_pos.2 hs)).ne' (Real.sqrt_pos.2 (abs_pos.2 ht)).ne']

/-- The derivation scaling each eigenvector of eigenvalue `ν ≠ 0` of a bracket-preserving
endomorphism by `log √|ν|`, the logarithm of `Module.Basis.sqrtAbsLieEquiv`. -/
noncomputable def logSqrtAbsLieDerivation (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆)
    (hν : ∀ i, ν i ≠ 0) : LieDerivation ℂ L L :=
  b.scaleLieDerivation ν (b.apply_eq_algebraMap_smul' ν hb) hN hν (fun t ↦ Real.log √|t|)
    fun _ _ hs ht ↦ log_sqrt_abs_mul hs ht

variable (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0)

/-- `logSqrtAbsLieDerivation` scales `b i` by `log √|ν i|`. -/
@[simp]
theorem logSqrtAbsLieDerivation_apply_basis (i : ι) :
    b.logSqrtAbsLieDerivation ν hb hN hν (b i) = ((Real.log √|ν i| : ℝ) : ℂ) • b i := by
  rw [logSqrtAbsLieDerivation, scaleLieDerivation_apply, scale_apply_basis, Complex.coe_algebraMap]

/-- **`P^{1/4}` is inner.** For a Lie algebra with nondegenerate Killing form, the automorphism
`b.sqrtAbsLieEquiv ν`, scaling each eigenvector of eigenvalue `ν i` by `√|ν i|`, is `exp (ad X)`
for some `X ∈ L`, with `⁅X, b i⁆ = log √|ν i| • b i`: in the basis `b`, its matrix is the matrix
exponential of the matrix of `ad X`. -/
theorem exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad [Fintype ι] [DecidableEq ι]
    [LieAlgebra.IsKilling ℂ L] :
    ∃ X : L, (∀ i, ⁅X, b i⁆ = ((Real.log √|ν i| : ℝ) : ℂ) • b i) ∧
      LinearMap.toMatrix b b (b.sqrtAbsLieEquiv ν hb hN hν : L →ₗ[ℂ] L) =
        NormedSpace.exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L X)) := by
  have := Module.Finite.of_basis b
  obtain ⟨X, hX⟩ := LieDerivation.IsKilling.exists_eq_ad (b.logSqrtAbsLieDerivation ν hb hN hν)
  have hXb (i : ι) : ⁅X, b i⁆ = ((Real.log √|ν i| : ℝ) : ℂ) • b i := by
    rw [← logSqrtAbsLieDerivation_apply_basis b ν hb hN hν, ← hX]
    exact (LinearMap.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply X) (b i)).symm
  refine ⟨X, hXb, ?_⟩
  have had : LinearMap.toMatrix b b (LieAlgebra.ad ℂ L X) =
      Matrix.diagonal fun i ↦ ((Real.log √|ν i| : ℝ) : ℂ) := by
    ext i j
    simp [-Complex.coe_smul, LinearMap.toMatrix_apply, hXb, Matrix.diagonal_apply,
      Finsupp.single_apply, eq_comm]
    split_ifs with h <;> simp [h]
  have hφ : LinearMap.toMatrix b b (b.sqrtAbsLieEquiv ν hb hN hν : L →ₗ[ℂ] L) =
      Matrix.diagonal fun i ↦ ((√|ν i| : ℝ) : ℂ) := by
    ext i j
    simp [-Complex.coe_smul, LinearMap.toMatrix_apply,
      b.sqrtAbsLieEquiv_apply_of_eigenvector ν hb hN hν (hb j), Matrix.diagonal_apply,
      Finsupp.single_apply, eq_comm]
    split_ifs with h <;> simp [h]
  rw [had, hφ, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp,
    Real.exp_log (Real.sqrt_pos.2 (abs_pos.2 (hν i)))]

end SqrtAbs

end Module.Basis

namespace TauCeti

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {σ τ : L →ₛₗ[starRingEnd ℂ] L}

/-- **A compact conjugation can be conjugated by an inner automorphism to commute with a given
conjugation.** For a Lie algebra with nondegenerate Killing form, the automorphism `φ = P^{1/4}`
of `TauCeti.IsLieConjugation.conjSemilinear_sqrtAbsLieEquiv_commute`, with `φ τ φ⁻¹` commuting
with `σ`, is `exp (ad X)` for some `X ∈ L`: in an eigenbasis `b` of `στ`, its matrix is the matrix
exponential of the matrix of `ad X`. -/
theorem IsCompactConjugation.exists_exp_ad_commute [LieAlgebra.IsKilling ℂ L]
    (hτ : IsCompactConjugation τ) (hσ : IsLieConjugation σ) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ L) (X : L) (φ : L ≃ₗ⁅ℂ⁆ L),
      LinearMap.toMatrix b b (φ : L →ₗ[ℂ] L) =
          NormedSpace.exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L X)) ∧
        ∀ x, σ (φ.conjSemilinear τ x) = φ.conjSemilinear τ (σ x) := by
  obtain ⟨n, b, ν, hν, hb⟩ := hτ.exists_eigenbasis_comp hσ
  have hb' (i : Fin n) : (σ ∘ₛₗ τ : L →ₗ[ℂ] L) (b i) = (ν i : ℂ) • b i := hb i
  obtain ⟨X, -, hX⟩ :=
    b.exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad ν hb' (hσ.comp_map_lie hτ.toIsLieConjugation) hν
  exact ⟨n, b, X, _, hX,
    hτ.toIsLieConjugation.conjSemilinear_sqrtAbsLieEquiv_commute hσ b ν hb' hν⟩

end TauCeti
