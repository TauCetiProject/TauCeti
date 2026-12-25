/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import TauCeti.LinearAlgebra.Matrix.Irreducible.Period

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Irreducible.CyclicClasses
import TauCeti.LinearAlgebra.Matrix.Irreducible.SpectralRotation
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The peripheral spectrum of an irreducible matrix

Let `A` be an irreducible real matrix with Perron root `r`: there is a vector `v` with strictly
positive entries and `A v = r v`. Every complex eigenvalue of `A` has modulus at most `r`
(`Matrix.norm_le_of_mulVec_le_smul`). The eigenvalues of modulus exactly `r` form the peripheral
spectrum, and they are governed by the period `d` of `A`: they are the `d` complex solutions
`r exp(2πij/d)` of `μ ^ d = r ^ d`, and each of them is a simple root of the characteristic
polynomial.

For the inclusion of the peripheral spectrum in the solutions of `μ ^ d = r ^ d`, restrict to a
cyclic class. The power `A ^ d` maps the vectors supported on a class to themselves, and acts on
them by a primitive matrix (`Matrix.pow_period_block`) for which the restriction of `v` is a
positive eigenvector with eigenvalue `r ^ d`. An eigenvector `z` of `A` for `μ` has a nonzero
restriction to some class, which is an eigenvector of that primitive matrix for `μ ^ d`; if
`‖μ‖ = r`, then `μ ^ d` has modulus `r ^ d`, and a primitive matrix has no other eigenvalue of
that modulus than its Perron root. For the converse and for the simplicity, the spectrum with its
multiplicities is invariant under the rotations by the `d`-th roots of unity
(`Matrix.rootMultiplicity_charpoly_map_mul_of_pow_period_eq_one`), and `r` is a simple root.

For `d = 1` the matrix is primitive and the statement is that `r` is the only peripheral
eigenvalue.

## Main statements

* `Matrix.IsIrreducible.pow_period_eq_of_norm_eq_of_mulVec_eq_smul`: a complex eigenvalue `μ` of
  modulus `r` satisfies `μ ^ d = r ^ d`.
* `Matrix.IsIrreducible.rootMultiplicity_charpoly_map_eq_one_of_pow_period_eq`: every solution of
  `μ ^ d = r ^ d` is a simple root of the characteristic polynomial, over any field to which the
  real numbers map.
* `Matrix.IsIrreducible.mem_spectrum_and_norm_eq_iff`: the peripheral eigenvalues are the solutions
  of `μ ^ d = r ^ d`.
* `Matrix.IsIrreducible.mem_spectrum_and_norm_eq_iff_exists_exp`: they are the numbers
  `r exp(2πi/d) ^ j` with `j < d`.
* `Matrix.peripheral_spectrum`: the peripheral spectrum is the set of solutions of
  `μ ^ d = r ^ d`, it has exactly `d` elements, and all of them are simple.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), Theorem 2.2.1 (iii),
  p. 30, for the `d` eigenvalues of maximal modulus.
* M. Boyle, *Notes on the Perron–Frobenius theory of nonnegative matrices*, Theorem 3.9 (2),
  p. 5, also for their simplicity.
-/

public section

open Complex Polynomial Real

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {v : n → ℝ} {r : ℝ}

/-- If `A v = r v` for an irreducible real matrix `A` of period `d` and a vector `v` with strictly
positive entries, then every complex eigenvalue `μ` of `A` of modulus `r` satisfies
`μ ^ d = r ^ d`. -/
theorem IsIrreducible.pow_period_eq_of_norm_eq_of_mulVec_eq_smul (hA : A.IsIrreducible) (i : n)
    (hv : ∀ j, 0 < v j) (hAv : A *ᵥ v = r • v) {μ : ℂ} {z : n → ℂ} (hz : z ≠ 0)
    (hAz : A.map (↑) *ᵥ z = μ • z) (hμ : ‖μ‖ = r) :
    μ ^ A.period i = (r : ℂ) ^ A.period i := by
  obtain ⟨c, -, hc, -⟩ := exists_cyclicClasses hA i
  obtain ⟨hoff, hprim⟩ := pow_period_block hA i c hc
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hz
  -- An eigenvector of `A ^ d` restricts to an eigenvector of its block on the class of `j₀`.
  have hblock {K : Type} [CommRing K] (f : ℝ →+* K) {w : n → K} {t : K}
      (hw : (A ^ A.period i).map f *ᵥ w = t • w) :
      ((A ^ A.period i).submatrix (Subtype.val : {j // c j = c j₀} → n) Subtype.val).map f *ᵥ
        (w ∘ (Subtype.val : {j // c j = c j₀} → n)) = t • (w ∘ Subtype.val) := by
    have hM (j k : n) (hj : c j = c j₀) (hk : ¬c k = c j₀) : (A ^ A.period i).map f j k = 0 := by
      rw [map_apply, hoff j k fun h ↦ hk (h.symm.trans hj), map_zero]
    -- View `w` as a one-column matrix, whose product with `A ^ d` is the column `A ^ d *ᵥ w`.
    have hcol (u : n → K) : (replicateCol Unit u).submatrix
        (Subtype.val : {j // c j = c j₀} → n) id = replicateCol Unit (u ∘ Subtype.val) := by
      ext
      simp
    have h := submatrix_val_mul_of_forall (r := (c · = c j₀)) (s := (c · = c j₀))
      ((A ^ A.period i).map f) (replicateCol Unit w) id hM
    rw [← replicateCol_mulVec, hw, hcol, hcol, submatrix_map, ← replicateCol_mulVec,
      Pi.smul_comp] at h
    exact (replicateCol_injective h).symm
  have hv' := hblock (RingHom.id ℝ) (w := v) (by simpa using pow_mulVec_eq_pow_smul hAv _)
  have hz' := hblock ofRealHom (w := z) (t := μ ^ A.period i) (by
    rw [Matrix.map_pow]
    exact pow_mulVec_eq_pow_smul hAz _)
  exact_mod_cast (hprim (c j₀)).eq_of_norm_eq_of_mulVec_eq_smul (v := v ∘ Subtype.val)
    (fun j ↦ hv j) (by simpa using hv') (fun h ↦ hj₀ (congrFun h ⟨j₀, rfl⟩)) hz'
    (by rw [norm_pow, hμ])

/-- **Simplicity of the peripheral eigenvalues.** Let `A v = r v` for an irreducible real matrix
`A` of period `d` and a vector `v` with strictly positive entries, and let `f` be a ring map from
the real numbers to a field. Every `μ` with `μ ^ d = f r ^ d` is a simple root of the
characteristic polynomial of `A.map f`. -/
theorem IsIrreducible.rootMultiplicity_charpoly_map_eq_one_of_pow_period_eq {K : Type*} [Field K]
    (hA : A.IsIrreducible) (i : n) (hv : ∀ j, 0 < v j) (hAv : A *ᵥ v = r • v) (f : ℝ →+* K)
    {μ : K} (hμ : μ ^ A.period i = f r ^ A.period i) :
    (A.map f).charpoly.rootMultiplicity μ = 1 := by
  have : Nonempty n := ⟨i⟩
  have hr : f r ≠ 0 := (map_ne_zero f).mpr (hA.eigenvalue_pos_of_mulVec_eq_smul hv hAv).ne'
  rw [← div_mul_cancel₀ μ hr, rootMultiplicity_charpoly_map_mul_of_pow_period_eq_one hA i f
    (by rw [div_pow, hμ, div_self (pow_ne_zero _ hr)]), charpoly_map,
    ← eq_rootMultiplicity_map f.injective, hA.rootMultiplicity_charpoly_eq_one hv hAv]

/-- **The peripheral eigenvalues.** If `A v = r v` for an irreducible real matrix `A` of period
`d` and a vector `v` with strictly positive entries, then the complex eigenvalues of `A` of
modulus `r` are the solutions of `μ ^ d = r ^ d`. -/
theorem IsIrreducible.mem_spectrum_and_norm_eq_iff (hA : A.IsIrreducible) (i : n)
    (hv : ∀ j, 0 < v j) (hAv : A *ᵥ v = r • v) {μ : ℂ} :
    μ ∈ spectrum ℂ (A.map (↑) : Matrix n n ℂ) ∧ ‖μ‖ = r ↔
      μ ^ A.period i = (r : ℂ) ^ A.period i := by
  have : Nonempty n := ⟨i⟩
  have hd := Nat.one_le_iff_ne_zero.mp (period_mem_Icc hA i).1
  constructor
  · rintro ⟨hμ, hμr⟩
    obtain ⟨z, hz, hAz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    exact hA.pow_period_eq_of_norm_eq_of_mulVec_eq_smul i hv hAv hz hAz hμr
  · refine fun h ↦ ⟨?_, ?_⟩
    · have h1 := hA.rootMultiplicity_charpoly_map_eq_one_of_pow_period_eq i hv hAv
        ofRealHom h
      exact mem_spectrum_iff_isRoot_charpoly.mpr
        ((rootMultiplicity_pos (charpoly_monic _).ne_zero).mp (h1 ▸ one_pos))
    · have hr := (hA.eigenvalue_pos_of_mulVec_eq_smul hv hAv).le
      refine (pow_left_inj₀ (norm_nonneg μ) hr hd).mp ?_
      rw [← norm_pow, h, norm_pow, Complex.norm_of_nonneg hr]

/-- If `A v = r v` for an irreducible real matrix `A` of period `d` and a vector `v` with strictly
positive entries, then the complex eigenvalues of `A` of modulus `r` are the numbers
`r exp(2πi/d) ^ j` with `j < d`. -/
theorem IsIrreducible.mem_spectrum_and_norm_eq_iff_exists_exp (hA : A.IsIrreducible) (i : n)
    (hv : ∀ j, 0 < v j) (hAv : A *ᵥ v = r • v) {μ : ℂ} :
    μ ∈ spectrum ℂ (A.map (↑) : Matrix n n ℂ) ∧ ‖μ‖ = r ↔
      ∃ j < A.period i, r * exp (2 * π * I / A.period i) ^ j = μ := by
  have : Nonempty n := ⟨i⟩
  have : NeZero (A.period i) := ⟨Nat.one_le_iff_ne_zero.mp (period_mem_Icc hA i).1⟩
  have hζ := isPrimitiveRoot_exp (A.period i) NeZero.out
  have hr : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hA.eigenvalue_pos_of_mulVec_eq_smul hv hAv).ne'
  rw [hA.mem_spectrum_and_norm_eq_iff i hv hAv]
  constructor
  · intro h
    obtain ⟨j, hj, hjμ⟩ := hζ.eq_pow_of_pow_eq_one (ξ := μ / r)
      (by rw [div_pow, h, div_self (pow_ne_zero _ hr)])
    exact ⟨j, hj, by rw [hjμ, mul_div_cancel₀ _ hr]⟩
  · rintro ⟨j, -, rfl⟩
    rw [mul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, mul_one]

/-- **The peripheral spectrum of an irreducible matrix.** Let `A v = r v` for an irreducible real
matrix `A` of period `d` and a vector `v` with strictly positive entries. The set of complex
eigenvalues of `A` of modulus `r` is the set of solutions of `μ ^ d = r ^ d`, it has exactly `d`
elements, and each of them is a simple root of the characteristic polynomial. -/
theorem peripheral_spectrum (hA : A.IsIrreducible) (i : n) (hv : ∀ j, 0 < v j)
    (hAv : A *ᵥ v = r • v) :
    {μ : ℂ | μ ∈ spectrum ℂ (A.map (↑) : Matrix n n ℂ) ∧ ‖μ‖ = r} =
        {μ : ℂ | μ ^ A.period i = (r : ℂ) ^ A.period i} ∧
      {μ : ℂ | μ ∈ spectrum ℂ (A.map (↑) : Matrix n n ℂ) ∧ ‖μ‖ = r}.ncard = A.period i ∧
      ∀ μ : ℂ, μ ^ A.period i = (r : ℂ) ^ A.period i →
        (A.map (↑) : Matrix n n ℂ).charpoly.rootMultiplicity μ = 1 := by
  have : Nonempty n := ⟨i⟩
  have hd := (period_mem_Icc hA i).1
  have hr : (r : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (hA.eigenvalue_pos_of_mulVec_eq_smul hv hAv).ne'
  have hset : {μ : ℂ | μ ∈ spectrum ℂ (A.map (↑) : Matrix n n ℂ) ∧ ‖μ‖ = r} =
      {μ : ℂ | μ ^ A.period i = (r : ℂ) ^ A.period i} :=
    Set.ext fun _ ↦ hA.mem_spectrum_and_norm_eq_iff i hv hAv
  refine ⟨hset, ?_, fun μ hμ ↦
    hA.rootMultiplicity_charpoly_map_eq_one_of_pow_period_eq i hv hAv ofRealHom hμ⟩
  have hroots : {μ : ℂ | μ ^ A.period i = (r : ℂ) ^ A.period i} =
      ↑(nthRootsFinset (A.period i) ((r : ℂ) ^ A.period i)) := by
    ext μ
    simp [mem_nthRootsFinset hd]
  rw [hset, hroots, Set.ncard_coe_finset,
    (isPrimitiveRoot_exp _ (Nat.one_le_iff_ne_zero.mp hd)).card_nthRootsFinset_of_pow_eq
      rfl (pow_ne_zero _ hr)]

end Matrix
