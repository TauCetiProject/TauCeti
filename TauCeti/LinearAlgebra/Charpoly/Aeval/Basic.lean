/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Polynomial.Tower
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Charpoly.Aeval.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RingTheory.Polynomial.Tschirnhaus

/-!
# Characteristic roots of a polynomial in an endomorphism

Let `f` be an endomorphism of a finite free module `M` over a commutative ring `R`, and let `p`
be a polynomial over `R`. If the characteristic polynomial of `f` splits over a domain `S`, so
that `f` has characteristic roots `α₁, …, α_d` in `S`, counted with algebraic multiplicity, then
the characteristic roots of `p(f)` in `S` are `p(α₁), …, p(α_d)`, again with multiplicity. In
particular the characteristic roots of `f ^ r` are the `α_i ^ r`. This is the basis-free form of
the spectral mapping theorem `Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits`, with the
roots read in an arbitrary domain over `R`, such as an algebraic closure of a field of
coefficients.

The splitting hypothesis in the multiplicity formulas cannot be dropped. A quarter turn on
`ℚ²` has no rational characteristic roots, while its square has the double root `-1`.

These are the statements used to read the eigenvalues of a power `F ^ r` of a Frobenius
endomorphism, the geometric Frobenius over an extension of degree `r` of a finite field, from
those of `F`.

## Main results

* `LinearMap.map_charpoly_aeval_eq_prod_aroots`: over `S`, the characteristic polynomial of `p(f)`
  is `∏ (X - p(α))` over the characteristic roots `α` of `f` in `S`.
* `LinearMap.splits_map_charpoly_aeval`: if the characteristic polynomial of `f` splits over `S`,
  so does that of `p(f)`. Here `S` can be any commutative `R`-algebra.
* `LinearMap.aroots_charpoly_aeval`: the characteristic roots of `p(f)` in `S` are the `p(α)`.
* `LinearMap.aroots_charpoly_pow`: the characteristic roots of `f ^ r` in `S` are the `α ^ r`;
  `Matrix.aroots_charpoly_pow` is the same statement for a square matrix.
* `LinearMap.aeval_pow_finrank_eq_zero_of_splits`: if the characteristic polynomial splits over
  the base domain and `p` vanishes on each eigenvalue, then `p(f)` raised to the rank is zero.
* `LinearMap.aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero`: a polynomial killing `f` vanishes at
  every characteristic root of `f` in `S`.
* `Matrix.mem_of_mem_roots_charpoly_of_aeval_eq_zero`: over an integral domain, the
  characteristic roots of a matrix killed by `∏_{y ∈ μ} (X - y)` lie in `μ`.

## References

* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS 43 (1974), (1.5.1).
-/

public section

open Module Polynomial

namespace LinearMap

variable {R M S : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [CommRing S] [IsDomain S] [Algebra R S]

/-- **Spectral mapping for characteristic polynomials.** If the characteristic polynomial of an
endomorphism `f` of a finite free module splits over a domain `S`, then over `S` the
characteristic polynomial of `p(f)` is `∏ (X - p(α))` over the characteristic roots `α` of `f` in
`S`, counted with algebraic multiplicity. -/
theorem map_charpoly_aeval_eq_prod_aroots (f : Module.End R M)
    (hf : (f.charpoly.map (algebraMap R S)).Splits) (p : R[X]) :
    (aeval f p).charpoly.map (algebraMap R S) =
      ((f.charpoly.aroots S).map fun α ↦ X - C (aeval α p)).prod := by
  let b := Module.Free.chooseBasis R M
  -- In the basis `b`, `p(f)` becomes `p(A)` for the matrix `A` of `f`, and its image over `S`
  -- is `p(A_S)` for the image `A_S` of `A`, to which the matrix spectral mapping theorem applies.
  have hfA :
      f.charpoly.map (algebraMap R S) = ((toMatrix b b f).map (algebraMap R S)).charpoly := by
    rw [Matrix.charpoly_map, charpoly_toMatrix]
  have hpA : (toMatrix b b (aeval f p)).map (algebraMap R S) =
      aeval ((toMatrix b b f).map (algebraMap R S)) (p.map (algebraMap R S)) := by
    -- Both sides are the image of `p(f)` under the algebra map from `End R M` to matrices over
    -- `S` sending a linear map to the image over `S` of its matrix in `b`.
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply ((Algebra.ofId R S).mapMatrix.comp (toMatrixAlgEquiv b).toAlgHom)
      f p).symm
  rw [← charpoly_toMatrix (aeval f p) b, ← Matrix.charpoly_map, hpA,
    Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits (hfA ▸ hf), ← hfA]
  simp [aroots, eval_map_algebraMap]

omit [IsDomain S] in
/-- If the characteristic polynomial of an endomorphism `f` of a finite free module splits over a
commutative ring `S`, then so does that of `p(f)` for every polynomial `p`. -/
theorem splits_map_charpoly_aeval (f : Module.End R M)
    (hf : (f.charpoly.map (algebraMap R S)).Splits) (p : R[X]) :
    ((aeval f p).charpoly.map (algebraMap R S)).Splits := by
  rw [charpoly_aeval_eq_resultant f p le_rfl,
    ← tschirnhausPolynomial_eq_resultant f.charpoly_monic p le_rfl]
  exact splits_map_tschirnhausPolynomial hf p

/-- **Spectral mapping for characteristic roots.** If the characteristic polynomial of an
endomorphism `f` of a finite free module splits over a domain `S`, then the characteristic roots
of `p(f)` in `S` are the values `p(α)` at the characteristic roots `α` of `f` in `S`, counted with
algebraic multiplicity. -/
theorem aroots_charpoly_aeval (f : Module.End R M) (hf : (f.charpoly.map (algebraMap R S)).Splits)
    (p : R[X]) :
    (aeval f p).charpoly.aroots S = (f.charpoly.aroots S).map fun α ↦ aeval α p := by
  rw [aroots, map_charpoly_aeval_eq_prod_aroots f hf]
  simpa [Multiset.map_map, Function.comp_def] using
    roots_multiset_prod_X_sub_C ((f.charpoly.aroots S).map fun α ↦ aeval α p)

/-- If the characteristic polynomial of an endomorphism `f` of a finite free module splits over a
domain `S`, then the characteristic roots of `f ^ r` in `S` are the `r`-th powers of those of `f`,
counted with algebraic multiplicity. -/
theorem aroots_charpoly_pow (f : Module.End R M) (hf : (f.charpoly.map (algebraMap R S)).Splits)
    (r : ℕ) : (f ^ r).charpoly.aroots S = (f.charpoly.aroots S).map (· ^ r) := by
  simpa using aroots_charpoly_aeval f hf (X ^ r)

/-- An annihilating polynomial vanishes at every characteristic root, even if the characteristic
polynomial has other factors that do not split over the root domain. -/
theorem aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero (g : End R M)
    {p : R[X]} (hp : aeval g p = 0) {z : S} (hz : z ∈ g.charpoly.aroots S) :
    aeval z p = 0 := by
  classical
  let b := Module.Free.chooseBasis R M
  let A := (toMatrix b b g).map (algebraMap R S)
  let gS := Matrix.toLinAlgEquiv' A
  have hzS : gS.charpoly.IsRoot z := by
    have hr := (mem_roots ((g.charpoly_monic).map _).ne_zero).1 hz
    have hgS : gS = A.mulVecLin := LinearMap.ext fun v ↦ by
      simp only [gS, Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply]
    simpa only [hgS, Matrix.charpoly_mulVecLin, A,
      Matrix.charpoly_map, charpoly_toMatrix] using hr
  have he := (End.hasEigenvalue_iff_isRoot_charpoly gS z).2 hzS
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  let φ := (Matrix.toLinAlgEquiv'.toAlgHom.restrictScalars R).comp
    ((Algebra.ofId R S).mapMatrix.comp (toMatrixAlgEquiv b).toAlgHom)
  have hφ : φ g = gS := rfl
  have hzero : aeval gS (p.map (algebraMap R S)) = 0 := by
    rw [aeval_map_algebraMap]
    calc
      _ = φ (aeval g p) := by rw [← hφ, aeval_algHom_apply]
      _ = _ := by rw [hp, map_zero]
  have hpv := End.aeval_apply_of_hasEigenvector (p := p.map (algebraMap R S)) hv
  rw [hzero, LinearMap.zero_apply, eval_map_algebraMap] at hpv
  exact (smul_eq_zero.1 hpv.symm).resolve_right hv.2

/-- If the characteristic polynomial of `f` splits and `p` vanishes on each eigenvalue of `f`,
then raising `aeval f p` to the rank gives zero. -/
theorem aeval_pow_finrank_eq_zero_of_splits [IsDomain R]
    (f : End R M) (p : R[X]) (hf : f.charpoly.Splits)
    (hp : ∀ μ, f.HasEigenvalue μ → p.IsRoot μ) :
    (aeval f p) ^ finrank R M = 0 := by
  have hdvd : f.charpoly ∣ p ^ f.charpoly.roots.card := calc
    f.charpoly = (f.charpoly.roots.map fun μ ↦ X - C μ).prod :=
      hf.eq_prod_roots_of_monic f.charpoly_monic
    _ ∣ (f.charpoly.roots.map fun _ ↦ p).prod := by
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun μ hμ ↦ dvd_iff_isRoot.mpr ?_
      exact hp μ ((End.hasEigenvalue_iff_isRoot_charpoly f μ).mpr
        ((mem_roots f.charpoly_monic.ne_zero).mp hμ))
    _ = p ^ f.charpoly.roots.card := by
      rw [Multiset.map_const', Multiset.prod_replicate]
  rw [← f.charpoly_natDegree, hf.natDegree_eq_card_roots]
  simpa only [map_pow] using
    Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (LinearMap.aeval_self_charpoly f)

end LinearMap

namespace Matrix

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] [IsDomain S]
  [Algebra R S]

/-- If the characteristic polynomial of a square matrix `A` splits over a domain `S`, then the
characteristic roots of `A ^ r` in `S` are the `r`-th powers of those of `A`, counted with
algebraic multiplicity. -/
theorem aroots_charpoly_pow (A : Matrix n n R) (hA : (A.charpoly.map (algebraMap R S)).Splits)
    (r : ℕ) : (A ^ r).charpoly.aroots S = (A.charpoly.aroots S).map (· ^ r) := by
  rw [← charpoly_mulVecLin, ← charpoly_mulVecLin, mulVecLin_pow]
  exact LinearMap.aroots_charpoly_pow _ (by rwa [charpoly_mulVecLin]) r

/-- Over an integral domain, the characteristic roots of a matrix `Z` killed by
`∏_{y ∈ μ} (X - y)` lie in `μ`. -/
theorem mem_of_mem_roots_charpoly_of_aeval_eq_zero [IsDomain R]
    {Z : Matrix n n R} {μ : Multiset R} (h_kill : aeval Z (μ.map fun y ↦ X - C y).prod = 0)
    {x : R} (hx : x ∈ Z.charpoly.roots) : x ∈ μ := by
  -- read `Z` as the endomorphism `Z.mulVecLin` of `n → R`
  have h := LinearMap.aeval_eq_zero_of_mem_aroots_of_aeval_eq_zero (S := R) Z.mulVecLin
    (p := (μ.map fun y ↦ X - C y).prod) ?_ (z := x) ?_
  · simpa [eval_multiset_prod, Multiset.prod_eq_zero_iff, sub_eq_zero, eq_comm] using h
  · have hZ : Z.mulVecLin = toLinAlgEquiv' Z :=
      LinearMap.ext fun v ↦ by rw [toLinAlgEquiv'_apply, mulVecLin_apply]
    rw [hZ, aeval_algEquiv, AlgHom.comp_apply, h_kill, map_zero]
  · simpa [aroots_def, charpoly_mulVecLin] using hx

end Matrix
