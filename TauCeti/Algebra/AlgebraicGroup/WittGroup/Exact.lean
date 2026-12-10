/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.WittGroup.Transition
import TauCeti.RingTheory.RingHom.Free

/-!
# The short exact sequences of finite Witt groups

Let `R` be a commutative ring of prime characteristic `p`, and let `W_n^m = ker(F^m : W_n → W_n)`
be the finite Witt groups (`TauCeti.WittGroup.frobeniusKernelHopfAlgebra`). They fit into two
families of short exact sequences of affine group schemes over `R`
(`TauCeti.CommHopfAlgCat.IsShortExact`):

* the *Verschiebung sequence* `1 → W_n^m → W_{n+k}^m → W_k^m → 1`, where `W_n^m → W_{n+k}^m` is
  the iterated Verschiebung `v^k` (`TauCeti.WittGroup.frobeniusKernelIterateVerschiebung`) and
  `W_{n+k}^m → W_k^m` is the truncation `r` (`TauCeti.WittGroup.frobeniusKernelTruncation`);
* the *Frobenius sequence* `1 → W_n^m → W_n^{m'+m} → W_n^{m'} → 1`, where `W_n^m → W_n^{m'+m}` is
  the inclusion `i` (`TauCeti.WittGroup.frobeniusKernelInclusion`) and `W_n^{m'+m} → W_n^{m'}` is
  the Frobenius `f = F^m` (`TauCeti.WittGroup.frobeniusKernelIterateFrobenius`).

In coordinates, the coordinate algebra of `W_n^m` is the truncated polynomial algebra
`R[X₀, …, X_{n-1}] / (X_i^{p^m})`, with the monomial basis `∏ i, X_i^{e_i}`, `e_i < p^m`
(`TauCeti.WittGroup.frobeniusKernelBasis`). Both quotient maps are faithfully flat because the
coordinate algebra of the middle group is free over that of the quotient on an explicit family of
monomials. For the truncation `r : W_{n+k}^m → W_k^m` these are the monomials in the last `n`
coordinates, reflecting the scheme-theoretic splitting `x ↦ (x, 0, …, 0)` of `r`. For the
Frobenius `F^m : W_n^{m'+m} → W_n^{m'}` they are the monomials with exponents below `p^m`, by
division with remainder of the exponents by `p^m`. The kernels are computed directly: the kernel
of `r` is cut out by the first `k` coordinates, which is the image of `v^k`, and the kernel of
`F^m` is cut out by the `X_i^{p^m}`, which is `W_n^m`.

These are the two exact sequences between finite Witt groups that Dieudonné theory over a
perfect field uses alongside the direct system of the `W_n^m` under `v` and `i`.

## Main declarations

* `TauCeti.WittGroup.faithfullyFlat_frobeniusKernelTruncation`: the truncation
  `W_{n'}^m → W_n^m` is faithfully flat.
* `TauCeti.WittGroup.isShortExact_frobeniusKernelTruncation_frobeniusKernelIterateVerschiebung`:
  `1 → W_n^m → W_{n+k}^m → W_k^m → 1` is exact.
* `TauCeti.WittGroup.faithfullyFlat_frobeniusKernelIterateFrobenius`: the Frobenius
  `W_n^{m'+m} → W_n^{m'}` is faithfully flat.
* `TauCeti.WittGroup.isShortExact_frobeniusKernelIterateFrobenius_frobeniusKernelInclusion`:
  `1 → W_n^m → W_n^{m'+m} → W_n^{m'} → 1` is exact.

## References

* R. Pink, *Finite group schemes*, lecture course WS 2004/05, ETH Zürich lecture notes, §22,
  <https://people.math.ethz.ch/~pink/ftp/FGS/CompleteNotes.pdf>.
* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Mathematics 302, Springer,
  1972, Chapter III, §1.
-/

public section

noncomputable section

open CategoryTheory MvPolynomial
open _root_.CommHopfAlgCat _root_.TauCeti.CommHopfAlgCat

namespace TauCeti

namespace WittGroup

universe u

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [CharP R p]

/-- The exponent functions on `Fin (p ^ m)` are nonempty. -/
private theorem nonempty_fun_fin_pow (n m : ℕ) : Nonempty (Fin n → Fin (p ^ m)) :=
  ⟨fun _ ↦ ⟨0, pow_pos (Fact.out (p := p.Prime)).pos m⟩⟩

section Truncation

/-- The coordinates of `W_{n+k}` are the first `k` coordinates followed by the last `n`. -/
private def finSumEquiv (n k : ℕ) : Fin k ⊕ Fin n ≃ Fin (n + k) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm k n))

private theorem finSumEquiv_inl (n k : ℕ) (j : Fin k) :
    finSumEquiv n k (.inl j) = Fin.castLE (Nat.le_add_left k n) j :=
  Fin.ext (by simp [finSumEquiv])

private theorem finSumEquiv_inr (n k : ℕ) (i : Fin n) :
    finSumEquiv n k (.inr i) = i.addNat k :=
  Fin.ext (by simp [finSumEquiv, Nat.add_comm])

/-- An exponent function on the coordinates of `W_{n+k}` is a pair of exponent functions on the
first `k` and on the last `n` coordinates. -/
private def truncationExponentEquiv (n k q : ℕ) :
    (Fin k → Fin q) × (Fin n → Fin q) ≃ (Fin (n + k) → Fin q) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans ((finSumEquiv n k).arrowCongr (.refl _))

omit [CharP R p] in
/-- A monomial in the coordinates of `W_{n+k}` is the product of a monomial in the first `k`
coordinates with one in the last `n`. -/
private theorem prod_truncationExponentEquiv (n k q : ℕ) (e : Fin k → Fin q)
    (d : Fin n → Fin q) :
    ∏ j, coordinateAlgEquiv p (n + k) R (X j) ^ (truncationExponentEquiv n k q (e, d) j : ℕ) =
      (∏ i, coordinateAlgEquiv p (n + k) R (X (i.addNat k)) ^ (d i : ℕ)) *
        ∏ j, coordinateAlgEquiv p (n + k) R (X (Fin.castLE (Nat.le_add_left k n) j)) ^
          (e j : ℕ) := by
  rw [← (finSumEquiv n k).prod_comp, Fintype.prod_sum_type, mul_comm]
  simp only [truncationExponentEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Equiv.symm_apply_apply, Equiv.refl_apply, Function.comp_apply]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr, finSumEquiv_inl, finSumEquiv_inr]

/-- **The truncation of finite Witt groups is faithfully flat.** For `n ≤ n'`, the coordinate
algebra of `W_{n'}^m` is free over that of `W_n^m` through the truncation `r : W_{n'}^m → W_n^m`,
on the monomials in the coordinates of index at least `n`. -/
theorem faithfullyFlat_frobeniusKernelTruncation {n n' : ℕ} (h : n ≤ n') (m : ℕ) :
    (frobeniusKernelTruncation p R h m).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' h
  have := nonempty_fun_fin_pow p n' m
  refine RingHom.faithfullyFlat_of_basis_mul _ (frobeniusKernelBasis p n R m)
    (fun d ↦ Ideal.Quotient.mk _
      (∏ i, coordinateAlgEquiv p (n' + n) R (X (i.addNat n)) ^ (d i : ℕ)))
    ((frobeniusKernelBasis p (n' + n) R m).reindex (truncationExponentEquiv n' n _).symm)
    fun e d ↦ ?_
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, frobeniusKernelBasis_apply,
    prod_truncationExponentEquiv, map_mul, BialgHom.coe_toAlgHom, frobeniusKernelBasis_apply,
    frobeniusKernelTruncation_hom_mk, map_prod]
  simp

/-- The map `X_i ↦ X_{i+k}` of coordinate algebras, corresponding to the morphism of schemes
`W_{n+k} → W_n`, `(a_0, …, a_{n+k-1}) ↦ (a_k, …, a_{n+k-1})`: a retraction of `v^k`, though not a
homomorphism of groups. -/
private def shiftAlgHom (n k : ℕ) :
    coordinateHopfAlgebra p n R →ₐ[R] coordinateHopfAlgebra p (n + k) R :=
  (coordinateAlgEquiv p (n + k) R).toAlgHom.comp
    ((rename (Fin.addNat · k)).comp (coordinateAlgEquiv p n R).symm.toAlgHom)

omit [CharP R p] in
private theorem shiftAlgHom_X (n k : ℕ) (i : Fin n) :
    shiftAlgHom p R n k (coordinateAlgEquiv p n R (X i)) =
      coordinateAlgEquiv p (n + k) R (X (i.addNat k)) := by
  simp [shiftAlgHom]

omit [CharP R p] in
/-- The first `k` coordinates of `W_{n+k}` lie in the ideal of the kernel of the truncation
`r : W_{n+k} → W_k`. -/
private theorem coordinate_mem_kernelHopfIdeal_truncation (n k : ℕ) (j : Fin (n + k))
    (hj : (j : ℕ) < k) :
    coordinateAlgEquiv p (n + k) R (X j) ∈
      (kernelHopfIdeal (truncation p R (Nat.le_add_left k n))).toIdeal := by
  have := truncation_hom_X p R (Nat.le_add_left k n) ⟨j, hj⟩
  rw [show Fin.castLE (Nat.le_add_left k n) ⟨j, hj⟩ = j from Fin.ext rfl] at this
  exact this ▸ HopfIdeal.mem_toIdeal.mpr
    (mem_kernelHopfIdeal_of_mem_augmentation _ (coordinateHopfAlgebra_counit_X p k R _))

omit [CharP R p] in
/-- Modulo the kernel of the truncation `r : W_{n+k} → W_k`, every function on `W_{n+k}` is
pulled back along `v^k` followed by the shift. -/
private theorem sub_shiftAlgHom_iterateVerschiebung_mem (n k : ℕ)
    (y : coordinateHopfAlgebra p (n + k) R) :
    y - shiftAlgHom p R n k ((iterateVerschiebung p R n k).hom y) ∈
      (kernelHopfIdeal (truncation p R (Nat.le_add_left k n))).toIdeal := by
  set K := (kernelHopfIdeal (truncation p R (Nat.le_add_left k n))).toIdeal
  have hcomp : (Ideal.Quotient.mkₐ R K).comp
      ((shiftAlgHom p R n k).comp (iterateVerschiebung p R n k).hom.toAlgHom) =
        Ideal.Quotient.mkₐ R K := by
    refine coordinateHopfAlgebra_algHom_ext p (n + k) R fun j ↦ ?_
    by_cases hj : (j : ℕ) < k
    · simpa [iterateVerschiebung_hom_X_of_lt p R n k j hj] using (Ideal.Quotient.eq_zero_iff_mem.mpr
        (coordinate_mem_kernelHopfIdeal_truncation p R n k j hj)).symm
    · obtain ⟨i, rfl⟩ : ∃ i : Fin n, i.addNat k = j := ⟨_, Fin.addNat_subNat (not_lt.mp hj)⟩
      simp [shiftAlgHom_X]
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk R]
  exact (AlgHom.congr_fun hcomp y).symm

/-- The shift maps the ideal of `W_n^m` into that of `W_{n+k}^m`. -/
private theorem shiftAlgHom_mem_kernelHopfIdeal_iterateFrobenius (n k m : ℕ)
    {y : coordinateHopfAlgebra p n R}
    (hy : y ∈ (kernelHopfIdeal (iterateFrobenius p n R m)).toIdeal) :
    shiftAlgHom p R n k y ∈ (kernelHopfIdeal (iterateFrobenius p (n + k) R m)).toIdeal := by
  rw [kernelHopfIdeal_iterateFrobenius_toIdeal] at hy ⊢
  refine Ideal.mem_comap.mp
    ((Ideal.span_le (I := Ideal.comap (shiftAlgHom p R n k) (Ideal.span _))).mpr ?_ hy)
  rintro _ ⟨i, rfl⟩
  exact Ideal.subset_span ⟨i.addNat k, by simp [shiftAlgHom_X]⟩

/-- On `W_{n+k}`, the iterated Verschiebung `v^k` lands in `W_n^m` exactly on the functions in
the kernel of the truncation `r : W_{n+k} → W_k` modulo `W_{n+k}^m`. -/
private theorem iterateVerschiebung_hom_mem_iff (n k m : ℕ)
    (y : coordinateHopfAlgebra p (n + k) R) :
    (iterateVerschiebung p R n k).hom y ∈
        (kernelHopfIdeal (iterateFrobenius p n R m)).toIdeal ↔
      y ∈ (kernelHopfIdeal (truncation p R (Nat.le_add_left k n))).toIdeal ⊔
        (kernelHopfIdeal (iterateFrobenius p (n + k) R m)).toIdeal := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · -- Split `y` as `(y - s(v^k y)) + s(v^k y)` along the shift `s`.
    rw [← sub_add_cancel y (shiftAlgHom p R n k ((iterateVerschiebung p R n k).hom y))]
    exact add_mem (Ideal.mem_sup_left (sub_shiftAlgHom_iterateVerschiebung_mem p R n k y))
      (Ideal.mem_sup_right (shiftAlgHom_mem_kernelHopfIdeal_iterateFrobenius p R n k m hy))
  · -- `v^k` kills the kernel of `r`, since `r ∘ v^k` is trivial, and maps `W_{n+k}^m` into
    -- `W_n^m`.
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    have ha' : (iterateVerschiebung p R n k).hom a = 0 := RingHom.mem_ker.mp <|
      (comp_eq_unit_comp_counit_iff _ _).mp (truncation_comp_iterateVerschiebung p R n k) ha
    rw [map_add, ha', zero_add, ← Ideal.Quotient.eq_zero_iff_mem,
      ← frobeniusKernelIterateVerschiebung_hom_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]

/-- **The Verschiebung sequence of finite Witt groups.** The iterated Verschiebung
`v^k : W_n^m → W_{n+k}^m` and the truncation `r : W_{n+k}^m → W_k^m` form a short exact sequence
`1 → W_n^m → W_{n+k}^m → W_k^m → 1` of affine group schemes. -/
theorem isShortExact_frobeniusKernelTruncation_frobeniusKernelIterateVerschiebung (n k m : ℕ) :
    IsShortExact (frobeniusKernelTruncation p R (Nat.le_add_left k n) m)
      (frobeniusKernelIterateVerschiebung p R n k m) where
  faithfullyFlat := faithfullyFlat_frobeniusKernelTruncation p R _ m
  surjective := frobeniusKernelIterateVerschiebung_surjective p R n k m
  ker_eq := by
    rw [kernelHopfIdeal_toIdeal_eq_map_of_mkQuotient_comp_eq
      (mkQuotient_comp_frobeniusKernelTruncation ..)]
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, BialgHom.coe_toAlgHom,
      frobeniusKernelIterateVerschiebung_hom_mk,
      Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_quotient_iff_mem_sup, iterateVerschiebung_hom_mem_iff]

end Truncation

section Frobenius

/-- Division with remainder by `p^m`: an exponent below `p^{m'+m}` is a pair of exponents below
`p^{m'}` and `p^m`, the quotient and the remainder. -/
private def frobeniusExponentEquiv (n m' m : ℕ) :
    (Fin n → Fin (p ^ m')) × (Fin n → Fin (p ^ m)) ≃ (Fin n → Fin (p ^ (m' + m))) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    ((Equiv.refl _).arrowCongr (finProdFinEquiv.trans (finCongr (pow_add p m' m).symm)))

omit [Fact p.Prime] in
private theorem coe_frobeniusExponentEquiv_apply (n m' m : ℕ) (e : Fin n → Fin (p ^ m'))
    (d : Fin n → Fin (p ^ m)) (i : Fin n) :
    (frobeniusExponentEquiv p n m' m (e, d) i : ℕ) = d i + p ^ m * e i := by
  simp [frobeniusExponentEquiv, Equiv.arrowProdEquivProdArrow]

/-- **The Frobenius of finite Witt groups is faithfully flat.** The coordinate algebra of
`W_n^{m'+m}` is free over that of `W_n^{m'}` through the Frobenius `F^m : W_n^{m'+m} → W_n^{m'}`,
on the monomials `∏ i, X_i^{d_i}` with all exponents `d_i < p^m`. -/
theorem faithfullyFlat_frobeniusKernelIterateFrobenius (n m' m : ℕ) :
    (frobeniusKernelIterateFrobenius p R n m' m).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  have := nonempty_fun_fin_pow p n m
  refine RingHom.faithfullyFlat_of_basis_mul _ (frobeniusKernelBasis p n R m')
    (fun d ↦ Ideal.Quotient.mk _ (∏ i, coordinateAlgEquiv p n R (X i) ^ (d i : ℕ)))
    ((frobeniusKernelBasis p n R (m' + m)).reindex (frobeniusExponentEquiv p n m' m).symm)
    fun e d ↦ ?_
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, frobeniusKernelBasis_apply,
    BialgHom.coe_toAlgHom, frobeniusKernelBasis_apply,
    frobeniusKernelIterateFrobenius_hom_mk, ← map_mul]
  congr 1
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, iterateFrobenius_hom_X, ← pow_mul, ← pow_add, coe_frobeniusExponentEquiv_apply]

/-- **The Frobenius sequence of finite Witt groups.** The inclusion `i : W_n^m ↪ W_n^{m'+m}` and
the Frobenius `f = F^m : W_n^{m'+m} → W_n^{m'}` form a short exact sequence
`1 → W_n^m → W_n^{m'+m} → W_n^{m'} → 1` of affine group schemes. -/
theorem isShortExact_frobeniusKernelIterateFrobenius_frobeniusKernelInclusion (n m' m : ℕ) :
    IsShortExact (frobeniusKernelIterateFrobenius p R n m' m)
      (frobeniusKernelInclusion p R n (Nat.le_add_left m m')) where
  faithfullyFlat := faithfullyFlat_frobeniusKernelIterateFrobenius p R n m' m
  surjective := frobeniusKernelInclusion_surjective p R n _
  ker_eq := by
    rw [kernelHopfIdeal_toIdeal_eq_map_of_mkQuotient_comp_eq
      (mkQuotient_comp_frobeniusKernelIterateFrobenius ..)]
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, BialgHom.coe_toAlgHom,
      frobeniusKernelInclusion_hom_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_quotient_iff_mem
      (kernelHopfIdeal_iterateFrobenius_antitone p n R (Nat.le_add_left m m'))).symm

end Frobenius

end WittGroup

end TauCeti
