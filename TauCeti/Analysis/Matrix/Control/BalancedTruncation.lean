/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.GramianTruncation
public import TauCeti.Analysis.Matrix.PositivelyStable
public import TauCeti.Analysis.Matrix.TransferError
public import TauCeti.LinearAlgebra.Matrix.Control.BalancedTruncation
import TauCeti.LinearAlgebra.Matrix.Control.ObservableLyapunov
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.SecularEquation
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Stability and error bound of square-root balanced truncation

Let `(A, B, C)` be a real system whose Lyapunov equations
`A P + P Aᵀ + B Bᵀ = 0` and `Aᵀ Q + Q A + Cᵀ C = 0` are solved by `P = U Uᵀ` and `Q = L Lᵀ`, and
let `Uᵀ L = Z diag(η) Yᵀ` with `Z` and `Y` orthogonal and every `η i` positive. The
square-root method keeps the columns selected by `e` and projects with the trial matrix
`V = balancingBasis U Z η e` and the test matrix `W = balancingBasis L Y η e`, giving the
truncated system `(Wᵀ A V, Wᵀ B, C V)`.

With all columns kept, the two bases are a change of coordinates and its inverse transpose, and
the transformed system is balanced: both Lyapunov equations are solved by `diag(η)`. The
truncated system is the subsystem of the balanced one on the retained coordinates. This file
transfers to it the two properties known for balanced coordinates:

* if `A` is Hurwitz and no retained value equals a discarded one, the truncated system is
  Hurwitz, controllable and observable (`Matrix.isHurwitz_balancedTruncation`), by
  `Matrix.stable_submatrix_of_diagonal_lyapunov`;
* when the first `r` columns are kept, at every imaginary frequency `i ω` the transfer
  functions differ by at most twice the sum of the discarded values in the spectral norm
  (`Matrix.norm_transferFunction_sub_balancedTruncation_le`), by
  `Matrix.norm_transferFunction_sub_transferFunction_submatrix_castLE_le`. Stability of both
  systems makes the two pencils invertible on the imaginary axis.

## References

* P. Benner, S. Gugercin and K. Willcox, *A survey of projection-based model reduction
  methods for parametric dynamical systems*, SIAM Review 57 (2015), p. 501, (3.15)–(3.16).
* L. Pernebo and L. M. Silverman, *Model reduction via balanced state space representations*,
  IEEE Transactions on Automatic Control 27 (1982), 382–387.
-/

public section

open scoped Matrix

namespace Matrix

variable {n m q r : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype q] [Fintype r]
  [DecidableEq r] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix q n ℝ}
  {U Z L Y : Matrix n n ℝ} {η : n → ℝ}

/-- The projected state matrix of the square-root method is the block of the balanced state
matrix on the selected coordinates. -/
private theorem transpose_balancingBasis_mul_mul_balancingBasis (e : r → n) :
    (balancingBasis L Y η e)ᵀ * A * balancingBasis U Z η e =
      ((balancingBasis L Y η id)ᵀ * A * balancingBasis U Z η id).submatrix e e := by
  rw [balancingBasis_eq_submatrix L, balancingBasis_eq_submatrix U, transpose_submatrix,
    submatrix_mul_mul_submatrix]

omit [Fintype m] in
/-- The projected input matrix consists of the selected rows of the balanced one. -/
private theorem transpose_balancingBasis_mul (e : r → n) :
    (balancingBasis L Y η e)ᵀ * B = ((balancingBasis L Y η id)ᵀ * B).submatrix e id := by
  rw [balancingBasis_eq_submatrix L, transpose_submatrix,
    submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]

omit [Fintype q] in
/-- The projected output matrix consists of the selected columns of the balanced one. -/
private theorem mul_balancingBasis (e : r → n) :
    C * balancingBasis U Z η e = (C * balancingBasis U Z η id).submatrix id e := by
  rw [balancingBasis_eq_submatrix U, submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_id_id]

/-- With all columns kept and positive values, the trial basis is invertible with inverse the
transposed test basis, so the balanced state matrix has the characteristic polynomial of `A`. -/
private theorem isHurwitz_balanced (hA : A.IsHurwitz) (hZ : Z ∈ orthogonalGroup n ℝ)
    (hY : Y ∈ orthogonalGroup n ℝ) (h : Uᵀ * L = Z * diagonal η * Yᵀ) (hη : ∀ i, 0 < η i) :
    ((balancingBasis L Y η id)ᵀ * A * balancingBasis U Z η id).IsHurwitz := by
  have hTS : balancingBasis U Z η id * (balancingBasis L Y η id)ᵀ = 1 :=
    mul_eq_one_comm.mp
      (transpose_balancingBasis_mul_balancingBasis hZ hY h Function.injective_id hη)
  refine (isHurwitz_iff_of_charpoly_eq ?_).mpr hA
  rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hTS, Matrix.mul_one]

/-- The balanced system, viewed over `ℂ`, satisfies the two Lyapunov equations with the
diagonal solution `diag(η)`, in the form used for complex systems. -/
private theorem balanced_lyapunov_map_ofReal
    (hP : A * (U * Uᵀ) + U * Uᵀ * Aᵀ + B * Bᵀ = 0)
    (hQ : Aᵀ * (L * Lᵀ) + L * Lᵀ * A + Cᵀ * C = 0) (hZ : Z ∈ orthogonalGroup n ℝ)
    (hY : Y ∈ orthogonalGroup n ℝ) (h : Uᵀ * L = Z * diagonal η * Yᵀ) :
    let M := ((balancingBasis L Y η id)ᵀ * A * balancingBasis U Z η id).map ((↑) : ℝ → ℂ)
    let Bc := ((balancingBasis L Y η id)ᵀ * B).map ((↑) : ℝ → ℂ)
    let Cc := (C * balancingBasis U Z η id).map ((↑) : ℝ → ℂ)
    M * diagonal (fun i => (η i : ℂ)) + diagonal (fun i => (η i : ℂ)) * Mᴴ + Bc * Bcᴴ = 0 ∧
      Mᴴ * diagonal (fun i => (η i : ℂ)) + diagonal (fun i => (η i : ℂ)) * M + Ccᴴ * Cc = 0 := by
  have hd : diagonal (fun i => (η i : ℂ)) = (diagonal η).map ((↑) : ℝ → ℂ) :=
    (diagonal_map Complex.ofReal_zero).symm
  have hc := congrArg (fun X => X.map ((↑) : ℝ → ℂ)) (balancingBasis_lyapunov hP hY h id)
  have ho := congrArg (fun X => X.map ((↑) : ℝ → ℂ))
    (balancingBasis_lyapunov_transpose hQ hZ h id)
  simp only [Function.comp_id, Matrix.map_add _ Complex.ofReal_add, map_ofReal_mul,
    Matrix.map_zero _ Complex.ofReal_zero, transpose_map] at hc ho
  simp only [hd, conjTranspose_map_ofReal]
  simp only [map_ofReal_mul, transpose_map]
  exact ⟨hc, ho⟩

/-- **Stability of square-root balanced truncation.** Let `A` be Hurwitz, let `U Uᵀ` and `L Lᵀ`
solve the controllability and observability Lyapunov equations, and let
`Uᵀ L = Z diag(η) Yᵀ` with `Z`, `Y` orthogonal and every `η i` positive. If no retained value
`η (e i)` equals a discarded value `η j`, `j ∉ range e`, then the truncated system
`(Wᵀ A V, Wᵀ B, C V)` with `V = balancingBasis U Z η e` and `W = balancingBasis L Y η e` is
Hurwitz, controllable and observable. -/
theorem isHurwitz_balancedTruncation (hA : A.IsHurwitz)
    (hP : A * (U * Uᵀ) + U * Uᵀ * Aᵀ + B * Bᵀ = 0)
    (hQ : Aᵀ * (L * Lᵀ) + L * Lᵀ * A + Cᵀ * C = 0) (hZ : Z ∈ orthogonalGroup n ℝ)
    (hY : Y ∈ orthogonalGroup n ℝ) (h : Uᵀ * L = Z * diagonal η * Yᵀ) (hη : ∀ i, 0 < η i)
    {e : r → n} (he : Function.Injective e) (hgap : ∀ i, ∀ j ∉ Set.range e, η j ≠ η (e i)) :
    ((balancingBasis L Y η e)ᵀ * A * balancingBasis U Z η e).IsHurwitz ∧
      IsControllable ((balancingBasis L Y η e)ᵀ * A * balancingBasis U Z η e)
        ((balancingBasis L Y η e)ᵀ * B) ∧
      IsObservable ((balancingBasis L Y η e)ᵀ * A * balancingBasis U Z η e)
        (C * balancingBasis U Z η e) := by
  have hAb := isHurwitz_balanced hA hZ hY h hη
  rw [isHurwitz_iff, Complex.coe_algebraMap] at hAb
  obtain ⟨hc, ho⟩ := balanced_lyapunov_map_ofReal hP hQ hZ hY h
  obtain ⟨hs, hctrl, hobs⟩ :=
    stable_submatrix_of_diagonal_lyapunov he (fun i => hη (e i)) hgap hAb hc ho
  rw [transpose_balancingBasis_mul_mul_balancingBasis, transpose_balancingBasis_mul e,
    mul_balancingBasis e]
  simp only [submatrix_map] at hs hctrl hobs
  refine ⟨?_, Complex.ofRealHom.isControllable_map_iff.mp hctrl,
    TauCeti.Matrix.isObservable_map_ofReal_iff.mp hobs⟩
  rwa [isHurwitz_iff, Complex.coe_algebraMap]

open scoped Matrix.Norms.L2Operator in
/-- **The error bound of square-root balanced truncation.** Under the hypotheses of
`Matrix.isHurwitz_balancedTruncation`, keeping the first `r` columns, the transfer functions of
the full and the truncated system, complexified, differ at every imaginary frequency `i ω` by at
most twice the sum of the discarded values `η j`, `j ≥ r`, in the spectral norm. The values
need not be ordered. -/
theorem norm_transferFunction_sub_balancedTruncation_le [DecidableEq m] {N r : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {B : Matrix (Fin N) m ℝ} {C : Matrix q (Fin N) ℝ}
    {U Z L Y : Matrix (Fin N) (Fin N) ℝ} {η : Fin N → ℝ} (hA : A.IsHurwitz)
    (hP : A * (U * Uᵀ) + U * Uᵀ * Aᵀ + B * Bᵀ = 0)
    (hQ : Aᵀ * (L * Lᵀ) + L * Lᵀ * A + Cᵀ * C = 0) (hZ : Z ∈ orthogonalGroup (Fin N) ℝ)
    (hY : Y ∈ orthogonalGroup (Fin N) ℝ) (h : Uᵀ * L = Z * diagonal η * Yᵀ)
    (hη : ∀ i, 0 < η i) (hr : r ≤ N)
    (hgap : ∀ i j : Fin N, (i : ℕ) < r → r ≤ (j : ℕ) → η j ≠ η i) (ω : ℝ) :
    ‖transferFunction 1 (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))
        (C.map (algebraMap ℝ ℂ)) (ω * Complex.I) -
      transferFunction 1
        (((balancingBasis L Y η (Fin.castLE hr))ᵀ * A *
          balancingBasis U Z η (Fin.castLE hr)).map (algebraMap ℝ ℂ))
        (((balancingBasis L Y η (Fin.castLE hr))ᵀ * B).map (algebraMap ℝ ℂ))
        ((C * balancingBasis U Z η (Fin.castLE hr)).map (algebraMap ℝ ℂ)) (ω * Complex.I)‖ ≤
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N => r ≤ (j : ℕ)), η j := by
  have hgap' : ∀ i, ∀ j ∉ Set.range (Fin.castLE hr), η j ≠ η (Fin.castLE hr i) := by
    intro i j hj
    exact hgap _ _ i.isLt (not_lt.mp fun hjr => hj ⟨⟨j, hjr⟩, Fin.ext rfl⟩)
  have hred := (isHurwitz_balancedTruncation hA hP hQ hZ hY h hη (Fin.castLE_injective hr)
    hgap').1
  have hAb := isHurwitz_balanced hA hZ hY h hη
  obtain ⟨hc, ho⟩ := balanced_lyapunov_map_ofReal hP hQ hZ hY h
  set T := balancingBasis U Z η id
  set S := balancingBasis L Y η id
  have hST : (Sᵀ).map ((↑) : ℝ → ℂ) * T.map (↑) = 1 := by
    rw [← map_ofReal_mul, transpose_balancingBasis_mul_balancingBasis hZ hY h
      Function.injective_id hη, map_ofReal_one]
  have hfull := transferFunction_mul_mul (isUnit_det_of_right_inverse hST)
    (isUnit_det_of_left_inverse hST) 1 (A.map (↑)) (B.map (↑)) (C.map (↑)) (ω * Complex.I)
  rw [Matrix.mul_one, hST, ← map_ofReal_mul, ← map_ofReal_mul, ← map_ofReal_mul,
    ← map_ofReal_mul] at hfull
  rw [isHurwitz_iff, Complex.coe_algebraMap] at hred hAb
  rw [transpose_balancingBasis_mul_mul_balancingBasis, ← submatrix_map] at hred
  rw [Complex.coe_algebraMap, transpose_balancingBasis_mul_mul_balancingBasis,
    transpose_balancingBasis_mul (Fin.castLE hr), mul_balancingBasis (Fin.castLE hr),
    ← submatrix_map, ← submatrix_map, ← submatrix_map, ← hfull]
  -- Both pencils are regular on the imaginary axis, since `i ω` has real part zero.
  exact norm_transferFunction_sub_transferFunction_submatrix_castLE_le hr
    (fun j _ => (hη j).le) hc ho ω
    (notMem_spectrum_iff_isUnit_det.mp fun hω => by simpa using hAb _ hω)
    (notMem_spectrum_iff_isUnit_det.mp fun hω => by simpa using hred _ hω)

end Matrix
