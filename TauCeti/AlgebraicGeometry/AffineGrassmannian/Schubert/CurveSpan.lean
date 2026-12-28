/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Schubert.MinorBound
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Tangent
public import TauCeti.Algebra.Order.BigOperators.Majorization.RobinHood
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Schubert.RootCurve
import TauCeti.Algebra.Order.BigOperators.Majorization.SubsetSum
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.ZeroSum
import TauCeti.RingTheory.AffineGrassmannian.Lattice.Stabilizer
import TauCeti.RingTheory.HahnSeries.Addition

/-!
# Tangent vectors of curves in Schubert varieties of `GL_n`

Let `k` be a field, `μ : Fin n → ℤ`, and `Λ ⊆ k⸨X⸩ⁿ` a lattice in the bounded piece `Gr_{≤μ}` of
the lattice functor. The first-order deformations of `Λ` are the lattices `(1 + εN) Λ` over the dual
numbers, for matrices `N` over `k⸨X⸩`
(`TauCeti.AffineGrassmannian.exists_latticeDeformation_eq`). This file compares two sets of
matrices `N` attached to a subfunctor `F` of the lattice functor: the tangent matrices of `F`
(`TauCeti.AffineGrassmannian.tangentMatrices`), for which `(1 + εN) Λ` lies in `F`, and the tangent
matrices of curves in `F` (`TauCeti.AffineGrassmannian.curveTangentMatrices`), for which
`(1 + εN) Λ` is the value at `ε` of a morphism from the affine line over `k` to `F` with value `Λ`
at `0`.

The main theorem says that the tangent matrices of curves in `Gr_{≤μ}` through `Λ` span the space of
all tangent matrices at `Λ` of the subfunctor defined by the bound on minors
(`TauCeti.AffineGrassmannian.minorBoundedLatticeSubfunctor`). Consequently, for any subfunctor `F`
which lies in the bound on minors, and has the same points as `Gr_{≤μ}` on reduced test rings, the
tangent matrices of `F` at `Λ` have the same span as the tangent matrices of curves in `F`, and this
span is the space of tangent matrices of the bound on minors. The field `k` is arbitrary; it may be
finite, and its characteristic plays no role.

## The proof

The bound on minors gives linear conditions on `N`, one for each minor. By translation with the
positive loop group one may assume that `Λ = diag(X^λ) k⟦X⟧ⁿ` with `λ` majorized by `μ`. Up to a
matrix that preserves `Λ`, `N` is a finite sum of matrices with monomial entries `c X^(-s)`. For
`s ≤ 0` these are tangent vectors of curves in the orbit of the positive loop group. Let `s > 0`.

* A monomial `X^(-s)` can only occur in the entry `(i, j)` with `i ≠ j` if `λ` stays majorized by
  `μ` after the amount `s` is moved from `λⱼ` to `λᵢ`. In this case `X^(-s) Eᵢⱼ` is the tangent
  vector of a root curve.
* For the diagonal entries, suppose that `λⱼ ≤ λᵢ` and that both `X^(-s) Eᵢⱼ` and `X^(-s) Eⱼᵢ` are
  tangent vectors of root curves. Conjugating the first one by the constant matrix `1 + Eⱼᵢ` gives
  `X^(-s) (Eᵢⱼ + Eⱼⱼ - Eᵢᵢ - Eⱼᵢ)`, so `X^(-s) (Eⱼⱼ - Eᵢᵢ)` lies in the span. The minors impose that
  the sum of the coefficients over certain subsets of the indices vanishes, and an exchange argument
  for subset sums (`TauCeti.sum_eq_zero_of_forall_lt_sum`) then writes the diagonal part as a
  combination of these matrices for pairs of indices that are adjacent in the order of `λ`.

The statements for `diag(X^λ)` hold over every commutative ring.

## Main results

* `TauCeti.AffineGrassmannian.latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff`: the linear
  conditions on `N` given by the bound on minors.
* `TauCeti.AffineGrassmannian.apply_mul_single_mem_lattice_of_mem_tangentMatrices`,
  `TauCeti.AffineGrassmannian.sum_apply_mul_single_mem_lattice_of_mem_tangentMatrices`: the upper
  bounds for tangent matrices at `diag(X^λ)` in the root directions and in the diagonal directions.
* `TauCeti.AffineGrassmannian.single_mem_curveTangentMatrices_diagonal`,
  `TauCeti.AffineGrassmannian.diagonal_single_mem_span_curveTangentMatrices_diagonal`: the root
  directions and the diagonal directions given by curves through `diag(X^λ)`.
* `TauCeti.AffineGrassmannian.coe_span_curveTangentMatrices_schubert_eq_tangentMatrices_minorBounded`:
  the tangent matrices of curves in `Gr_{≤μ}` span the tangent matrices of the bound on minors.
* `TauCeti.AffineGrassmannian.span_curveTangentMatrices_eq_span_tangentMatrices`,
  `TauCeti.AffineGrassmannian.coe_span_tangentMatrices_eq_tangentMatrices_minorBoundedLatticeSubfunctor`:
  the consequence for subfunctors of the bound on minors with the same points as `Gr_{≤μ}` on
  reduced algebras.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §§4.1–4.3, in particular Theorems 4.1.6, 4.2.3 and
  4.3.2 and Proposition 4.2.10. They treat more general groups and use formal curves; the argument
  for the diagonal part given here is specific to `GL_n`.
-/

public section

open CategoryTheory CommAlgCat Matrix TauCeti.ProjectiveLattice Finset
open TauCeti.LaurentSeries (lattice unitX)
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

variable {R : Type u} [CommRing R] {n : ℕ} {μ lam : Fin n → ℤ}

/-! ### Tangent matrices of the bound on minors -/

section MinorBound

variable {A : CommAlgCat.{u} R} {Λ : (latticeFunctor R n).obj A} {N : Matrix (Fin n) (Fin n) A⸨X⸩}

/-- **First-order deformations inside the bound on minors.** Let `Λ` satisfy the bound on minors
given by `μ`. Then `(1 + εN) Λ` satisfies it exactly when `N` satisfies one linear condition for
each minor of vectors `v₁, …, vᵣ` of `Λ`: the sum of the minors in which one vector `vₐ` is replaced
by `N vₐ` has the same bound on its order as the minor itself. -/
theorem latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff
    (hΛ : Λ ∈ (minorBoundedLatticeSubfunctor R n μ).obj A) :
    latticeDeformation Λ N ∈ (minorBoundedLatticeSubfunctor R n μ).obj _ ↔
      ∀ (r : ℕ) (m : ℤ), (∀ s : Finset (Fin n), #s = r → m ≤ ∑ i ∈ s, μ i) →
        ∀ (f : Fin r → Fin n) (v : Fin r → Fin n → A⸨X⸩), (∀ a, v a ∈ Λ) →
          ∑ a, ((of fun a b ↦ v a (f b)).updateRow a fun b ↦ (N *ᵥ v a) (f b)).det ∈
            lattice A A m := by
  have hΛ' := mem_minorBoundedLatticeSubfunctor.mp hΛ
  refine ⟨fun h r m hm f v hv ↦ ?_, fun h ↦ mem_minorBoundedLatticeSubfunctor.mpr
    ⟨fun r m hm f v hv ↦ ?_, ?_⟩⟩
  · have := (mem_minorBoundedLatticeSubfunctor.mp h).1 r m hm f _ fun a ↦
      dualSeries_mem_latticeDeformation (N := N) (hv a)
    exact (dualSeries_mem_lattice_iff.mp
      ((det_dualSeries (of fun a b ↦ v a (f b)) fun a b ↦ (N *ᵥ v a) (f b)) ▸ this)).2
  · refine LaurentSeries.det_mem_lattice_of_mem_span (fun w hw ↦ ?_) fun a ↦
      toSubmodule_latticeDeformation (Λ := Λ) (N := N) ▸ mem_toSubmodule.mpr (hv a)
    choose v hv hvw using hw
    obtain rfl : _ = w := funext hvw
    exact (det_dualSeries (of fun a b ↦ v a (f b)) fun a b ↦ (N *ᵥ v a) (f b)) ▸
      dualSeries_mem_lattice_iff.mpr ⟨hΛ'.1 r m hm f v hv, h r m hm f v hv⟩
  · -- The case of all `n` coordinates shows that the trace of `N` is a power series.
    have h0 : -N.trace ∈ lattice A A 0 := by
      have h1 := mul_mem_lattice_of_mem_detSpan (c := N.trace) (fun v hv ↦
        sum_det_updateRow_mulVec (of v) N ▸ h n (∑ i, μ i)
          (fun s hs ↦ by rw [(card_eq_iff_eq_univ s).mp (by simpa)]) id v hv) hΛ'.2
      have h2 := LaurentSeries.mul_mem_lattice h1
        (LaurentSeries.single_mem_lattice (R := A) (le_refl (-∑ i, μ i)) (1 : A))
      simpa [mul_assoc] using h2
    have h1 : dualSeries (1 : A⸨X⸩) (-N.trace) ∈ lattice (dualNumber A) _ 0 :=
      dualSeries_mem_lattice_iff.mpr
        ⟨by simpa using LaurentSeries.single_mem_lattice (R := A) (le_refl 0) (1 : A), h0⟩
    obtain ⟨p, hp⟩ := LaurentSeries.mem_lattice_zero_iff.mp h1
    rw [latticeDeformation_def, mem_detSpan_GL_smul, ← oneAddLoop_neg,
      GeneralLinearGroup.val_det_apply, det_oneAddLoop, trace_neg]
    have h2 : HahnSeries.single (∑ i, μ i) 1 ∈ detSpan (latticeMap n (dualNumberInl A) Λ) :=
      (mem_minorBoundedLatticeSubfunctor.mp
        ((minorBoundedLatticeSubfunctor R n μ).map (dualNumberInl A) hΛ)).2
    have h3 := Submodule.smul_mem _ p h2
    rw [Algebra.smul_def, _root_.LaurentSeries.coe_algebraMap, hp] at h3
    simpa using h3

/-- **The tangent matrices of the minor bound form a submodule**: every linear combination of them
is again one. -/
theorem coe_span_tangentMatrices_minorBoundedLatticeSubfunctor
    (hΛ : Λ ∈ (minorBoundedLatticeSubfunctor R n μ).obj A) :
    (Submodule.span A (tangentMatrices (minorBoundedLatticeSubfunctor R n μ) Λ) : Set _) =
      tangentMatrices (minorBoundedLatticeSubfunctor R n μ) Λ := by
  refine Set.Subset.antisymm (fun N hN ↦ ?_) Submodule.subset_span
  induction hN using Submodule.span_induction with
  | mem _ hN => exact hN
  | zero =>
    rw [mem_tangentMatrices, latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff hΛ]
    intro r m _ f v _
    rw [sum_eq_zero fun a _ ↦ det_eq_zero_of_row_eq_zero a fun b ↦ by simp]
    exact zero_mem _
  | add N N' _ _ hN hN' =>
    rw [mem_tangentMatrices, latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff hΛ]
      at hN hN' ⊢
    intro r m hm f v hv
    convert add_mem (hN r m hm f v hv) (hN' r m hm f v hv) using 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← det_updateRow_add]
    simp [add_mulVec, Pi.add_def]
  | smul c N _ hN =>
    rw [mem_tangentMatrices, latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff hΛ] at hN ⊢
    intro r m hm f v hv
    convert Submodule.smul_mem _ c (hN r m hm f v hv) using 1
    rw [smul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← HahnSeries.C_mul_eq_smul, ← det_updateRow_smul]
    congr 2
    ext1 b
    simp [smul_mulVec]

end MinorBound

/-- Conjugation by `g ∈ GLₙ(R⟦X⟧)` carries the span of the tangent matrices of curves in `Gr_{≤μ}`
through `Λ` to the span for `g Λ`. -/
theorem conj_mem_span_curveTangentMatrices_schubertLatticeSubfunctor (g : GL (Fin n) R⟦X⟧)
    {Λ : (latticeFunctor R n).obj (.of R R)} {N : Matrix (Fin n) (Fin n) R⸨X⸩}
    (hN : N ∈ Submodule.span R (curveTangentMatrices (schubertLatticeSubfunctor R n μ) Λ)) :
    (GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g).val * N *
      ((GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g)⁻¹ : GL (Fin n) R⸨X⸩).val ∈
        Submodule.span R (curveTangentMatrices (schubertLatticeSubfunctor R n μ)
          (GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g • Λ)) := by
  refine conj_mem_span_curveTangentMatrices_smul (fun A Λ hΛ ↦ ?_) hN
  rwa [LaurentSeries.map_mapRingHom_map_algebraMap, map_smul_mem_schubertLatticeSubfunctor_iff]

/-! ### The lattices of diagonal cocharacters -/

section Diagonal

variable {A : CommAlgCat.{u} R} {N : Matrix (Fin n) (Fin n) A⸨X⸩}

/-- A necessary condition for the deformation `(1 + εN) diag(X^λ) A⟦X⟧ⁿ` to satisfy the bound on
minors: choose the vectors `X^(λ j) eⱼ` for `j` in the image of `e` and the coordinates `f`. -/
private theorem sum_prod_mul_mem_lattice
    (hN : N ∈ tangentMatrices (minorBoundedLatticeSubfunctor R n μ)
      (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : A⟦X⟧))))
    {r : ℕ} {m : ℤ}
    (hm : ∀ s : Finset (Fin n), #s = r → m ≤ ∑ i ∈ s, μ i) {e f : Fin r → Fin n} {d : Fin r → A⸨X⸩}
    (hd : ∀ a b, (if f b = e a then HahnSeries.single (lam (e a)) 1 else 0) =
      if a = b then d a else 0) :
    ∑ a, (∏ b ∈ univ.erase a, d b) *
      (HahnSeries.single (lam (e a)) 1 * N (f a) (e a)) ∈ lattice A A m := by
  have h := (latticeDeformation_mem_minorBoundedLatticeSubfunctor_iff
    (mem_of_mem_tangentMatrices hN)).mp (mem_tangentMatrices.mp hN) r m hm f _
      fun a ↦ single_mem_diagonal_X lam (e a)
  have hP : (of fun a b ↦ (Pi.single (e a) (HahnSeries.single (lam (e a)) (1 : A)) :
      Fin n → A⸨X⸩) (f b)) = Matrix.diagonal d := by
    ext1 a b
    simpa [Matrix.diagonal_apply, Pi.single_apply] using hd a b
  have hsum := Matrix.sum_det_updateRow_eq_trace_adjugate_mul (Matrix.diagonal d)
    (of fun a b ↦ (N *ᵥ Pi.single (e a) (HahnSeries.single (lam (e a)) (1 : A))) (f b))
  rw [hP] at h
  convert h using 1
  refine Eq.trans ?_ hsum.symm
  simp [adjugate_diagonal, trace, mulVec_single, mul_comm]

/-- **The bound on minors in the root directions.** Let `N` be a tangent matrix of the bound on
minors at `diag(X^λ) A⟦X⟧ⁿ`, and let `s` be a set of indices that contains `j` and not `i`. Then the
order of `N i j` is at least `m - ∑ l ∈ s, λ l`, for every lower bound `m` of the sums of `#s`
entries of `μ`. -/
theorem apply_mul_single_mem_lattice_of_mem_tangentMatrices
    (hN : N ∈ tangentMatrices (minorBoundedLatticeSubfunctor R n μ)
      (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : A⟦X⟧))))
    {i j : Fin n} {s : Finset (Fin n)} (hj : j ∈ s) (hi : i ∉ s) {m : ℤ}
    (hm : ∀ t : Finset (Fin n), #t = #s → m ≤ ∑ l ∈ t, μ l) :
    N i j * HahnSeries.single (∑ l ∈ s, lam l) 1 ∈ lattice A A m := by
  classical
  let e := s.equivFin.symm
  let a₀ := e.symm ⟨j, hj⟩
  have ha₀ : (e a₀ : Fin n) = j := by simp [a₀]
  have hne (b) : (e b : Fin n) ≠ i := fun h ↦ hi (h ▸ (e b).property)
  have key := sum_prod_mul_mem_lattice hN hm (e := fun a ↦ (e a : Fin n))
    (f := fun b ↦ if b = a₀ then i else e b)
    (d := fun a ↦ if a = a₀ then 0 else HahnSeries.single (lam (e a)) 1) fun a b ↦ by
      by_cases hb : b = a₀
      · rcases eq_or_ne a a₀ with ha | ha <;> simp [hb, ha, (hne _).symm]
      · by_cases hab : a = b <;> simp [hb, hab, eq_comm]
  rw [sum_eq_single a₀ (fun a _ ha ↦ by
    rw [prod_eq_zero (mem_erase.mpr ⟨ha.symm, mem_univ _⟩) (by simp), zero_mul]) (by simp)] at key
  have hprod : ∏ b ∈ univ.erase a₀, (if b = a₀ then (0 : A⸨X⸩) else
      HahnSeries.single (lam (e b)) 1) = HahnSeries.single (∑ b ∈ univ.erase a₀, lam (e b)) 1 := by
    rw [prod_congr rfl fun b hb ↦ ite_eq_right (ne_of_mem_erase hb), HahnSeries.prod_single,
      prod_const_one]
  have hsum : ∑ b ∈ univ.erase a₀, lam (e b) + lam j = ∑ l ∈ s, lam l := by
    rw [← ha₀, sum_erase_add _ _ (mem_univ a₀), Equiv.sum_comp e fun i ↦ lam i, sum_coe_sort s lam]
  rw [hprod, ← mul_assoc, HahnSeries.single_mul_single, ha₀, hsum, mul_one] at key
  simpa [mul_comm] using key

/-- **The bound on minors in the diagonal directions.** Let `N` be a tangent matrix of the bound on
minors at `diag(X^λ) A⟦X⟧ⁿ`, and let `s` be a set of indices. Then the order of `∑ l ∈ s, N l l` is
at least `m - ∑ l ∈ s, λ l`, for every lower bound `m` of the sums of `#s` entries of `μ`. -/
theorem sum_apply_mul_single_mem_lattice_of_mem_tangentMatrices
    (hN : N ∈ tangentMatrices (minorBoundedLatticeSubfunctor R n μ)
      (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : A⟦X⟧))))
    {s : Finset (Fin n)} {m : ℤ}
    (hm : ∀ t : Finset (Fin n), #t = #s → m ≤ ∑ l ∈ t, μ l) :
    (∑ l ∈ s, N l l) * HahnSeries.single (∑ l ∈ s, lam l) 1 ∈ lattice A A m := by
  classical
  let e := s.equivFin.symm
  have key := sum_prod_mul_mem_lattice hN hm (e := fun a ↦ (e a : Fin n))
    (f := fun a ↦ (e a : Fin n)) (d := fun a ↦ HahnSeries.single (lam (e a)) 1) fun a b ↦ by
      simp [eq_comm]
  simp only [← mul_assoc, HahnSeries.prod_single, prod_const_one,
    HahnSeries.single_mul_single, mul_one, sum_erase_add _ _ (mem_univ _)] at key
  rw [Equiv.sum_comp e fun i ↦ lam i, sum_coe_sort s lam, ← mul_sum,
    Equiv.sum_comp e fun i ↦ N i i, sum_coe_sort s fun i ↦ N i i, mul_comm] at key
  exact key

/-- If the bound of the two previous theorems holds for `x`, a nonzero coefficient of `x` at `-l`
gives a subset sum of `μ`. -/
private theorem exists_sum_le_of_coeff_ne_zero {x : A⸨X⸩} {s : Finset (Fin n)} {l : ℤ}
    (h : ∀ m : ℤ, (∀ t : Finset (Fin n), #t = #s → m ≤ ∑ l ∈ t, μ l) →
      x * HahnSeries.single (∑ l ∈ s, lam l) 1 ∈ lattice A A m) (hx : x.coeff (-l) ≠ 0) :
    ∃ t : Finset (Fin n), #t = #s ∧ ∑ i ∈ t, μ i ≤ ∑ i ∈ s, lam i - l := by
  obtain ⟨t, ht, hle⟩ := exists_min_image (powersetCard #s univ) (fun t ↦ ∑ i ∈ t, μ i) ⟨s, by simp⟩
  refine ⟨t, by simpa using ht, le_of_not_gt fun hlt ↦ hx ?_⟩
  have := LaurentSeries.mem_lattice_iff.mp (h _ fun t' ht' ↦ hle t' (by simpa using ht')) _ hlt
  rw [sub_eq_neg_add, HahnSeries.coeff_mul_single_add, mul_one] at this
  exact this

end Diagonal

/-! ### Curves through the lattices of diagonal cocharacters -/

section DiagonalCurve

variable {i j : Fin n}

/-- **The directions that preserve the lattice.** Let `λ` be majorized by `μ`. A matrix which
maps `diag(X^λ) R⟦X⟧ⁿ` to itself is a tangent matrix of a curve in `Gr_{≤μ}` through this lattice.
In terms of entries, the condition is that the order of `N i j` is at least `λᵢ - λⱼ`. -/
theorem mem_curveTangentMatrices_diagonal_of_forall_mem_lattice (hlam : Majorizes lam μ)
    {N : Matrix (Fin n) (Fin n) R⸨X⸩} (hN : ∀ i j, N i j ∈ lattice R R (lam i - lam j)) :
    N ∈ curveTangentMatrices (schubertLatticeSubfunctor R n μ)
      (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧))) := by
  refine mem_curveTangentMatrices_of_forall_mulVec_mem
    (diagonal_mem_schubertLatticeSubfunctor hlam) fun v hv ↦ ?_
  rw [mem_diagonal_X_iff] at hv ⊢
  intro i
  simp only [mulVec, dotProduct]
  exact sum_mem fun j _ ↦ by simpa using LaurentSeries.mul_mem_lattice (hN i j) (hv j)

/-- **The root directions.** Let `λ` be majorized by `μ`, and let `i ≠ j`. Then `X^(-s) Eᵢⱼ` is a
tangent matrix of a curve in `Gr_{≤μ}` through `diag(X^λ) R⟦X⟧ⁿ` if `s ≤ 0`, or if `λ` stays
majorized by `μ` when the amount `s` is moved from `λⱼ` to `λᵢ`. -/
theorem single_mem_curveTangentMatrices_diagonal (hlam : Majorizes lam μ) (hij : i ≠ j) {s : ℤ}
    (hs : s ≤ 0 ∨ Majorizes (robinHood lam j i s) μ) :
    Matrix.single i j (HahnSeries.single (-s) 1) ∈
      curveTangentMatrices (schubertLatticeSubfunctor R n μ)
        (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧))) := by
  rcases le_or_gt (s + lam i - lam j) 0 with hm | hm
  · refine mem_curveTangentMatrices_diagonal_of_forall_mem_lattice hlam fun i' j' ↦ ?_
    by_cases h : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := h
      simpa using LaurentSeries.single_mem_lattice (R := R) (by omega) (1 : R)
    · rw [Matrix.single_apply_of_ne _ _ _ _ _ h]
      exact zero_mem _
  · obtain ⟨m, hm'⟩ := Int.eq_ofNat_of_zero_le hm.le
    have hms : lam i - lam j - (m : ℤ) = -s := by omega
    refine mem_curveTangentMatrices.mpr ⟨latticeRootCurve
      (GeneralLinearGroup.diagonal fun l ↦ (unitX : R⸨X⸩ˣ) ^ lam l) hij m, fun A a ↦ ?_, ?_, ?_⟩
    · rcases le_or_gt s 0 with hs0 | hs0
      · -- The transvection lies in the positive loop group.
        obtain ⟨p, hp⟩ := LaurentSeries.mem_lattice_zero_iff.mp
          (LaurentSeries.single_mem_lattice (R := A) (neg_nonneg.mpr hs0) a)
        rw [latticeRootCurve_diagonal_app, hms, ← hp, ← _root_.LaurentSeries.coe_algebraMap,
          ← map_transvectionUnit, map_smul_mem_schubertLatticeSubfunctor_iff]
        exact diagonal_mem_schubertLatticeSubfunctor hlam
      · have hr : robinHood lam i j (m : ℤ) = robinHood lam j i s ∘ Equiv.swap i j := by
          rw [robinHood_eq_robinHood_sub_comp_swap, hms]
          congr 1
          simp only [robinHood_def, Pi.single_neg]
          abel
        have := latticeRootCurve_app_mem_schubertLatticeSubfunctor (R := R) (lam := lam) (μ := μ) 1
          hij (m := m) (by omega)
          (by rw [hr, majorizes_comp_perm_left_iff]; exact hs.resolve_left hs0.not_ge) a
        simpa using this
    · rw [latticeRootCurve_diagonal_app, map_zero, transvectionUnit_zero, one_smul]
    · rw [latticeRootCurve_diagonal_app, hms, latticeDeformation_def, latticeMap_diagonal]
      congr 1
      ext1
      ext i' j' : 1
      rw [coe_transvectionUnit_eq_one_add_single, oneAddLoop_apply, dualSeries_eq_add_single_mul]
      rcases eq_or_ne i' j' with rfl | h'
      · have h : ¬(i = i' ∧ j = i') := fun h ↦ hij (h.1.trans h.2.symm)
        simp [h]
      · by_cases h : i = i' ∧ j = j' <;> simp [h, h']

/-- **The diagonal directions for a pair of indices.** If `x Eᵢⱼ` and `x Eⱼᵢ` lie in the span of the
tangent matrices of curves in `Gr_{≤μ}` through `diag(X^λ) R⟦X⟧ⁿ`, then so does `x (Eⱼⱼ - Eᵢᵢ)`. -/
theorem single_sub_single_mem_span_curveTangentMatrices_diagonal {x : R⸨X⸩}
    (hx : Matrix.single i j x ∈
      Submodule.span R (curveTangentMatrices (schubertLatticeSubfunctor R n μ)
        (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)))))
    (hx' : Matrix.single j i x ∈
      Submodule.span R (curveTangentMatrices (schubertLatticeSubfunctor R n μ)
        (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧))))) :
    Matrix.single j j x - Matrix.single i i x ∈
      Submodule.span R (curveTangentMatrices (schubertLatticeSubfunctor R n μ)
        (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)))) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  wlog hle : lam j ≤ lam i generalizing i j
  · rw [← neg_sub]
    exact neg_mem (this hx' hx hij.symm (le_of_not_ge hle))
  -- Conjugate `x Eᵢⱼ` by the constant matrix `1 + Eⱼᵢ`, which preserves the lattice.
  let g : GL (Fin n) R⟦X⟧ := transvectionUnit hij.symm 1
  let g' := GeneralLinearGroup.map (algebraMap R⟦X⟧ R⸨X⸩) g
  have hg' : g' = transvectionUnit hij.symm 1 := by
    simp [g', g]
  have hg'' : g'⁻¹ = transvectionUnit hij.symm (-1) := by
    rw [hg', transvectionUnit_inv]
  have hX : IsUnit (algebraMap R⟦X⟧ R⸨X⸩ PowerSeries.X) := IsLocalization.Away.algebraMap_isUnit _
  have hfix : g' • diagonal lam hX = diagonal lam hX := by
    refine toSubmodule_injective ?_
    rw [toSubmodule_GL_smul, toSubmodule_diagonal]
    refine (mem_diagonalLatticeStabilizer_iff_map_eq
      (FaithfulSMul.algebraMap_injective R⟦X⟧ R⸨X⸩) _).mp <| mem_diagonalLatticeStabilizer.mpr <|
        mem_diagonalLatticeSubalgebra_iff_forall_lt.mpr fun a b hab ↦ ?_
    -- The only entry off the diagonal is at `(j, i)`, where `λⱼ ≤ λᵢ`.
    have hne : a ≠ b := fun h ↦ hab.ne (h ▸ rfl)
    have hji : ¬(j = a ∧ i = b) := fun h ↦ hab.not_ge (h.1 ▸ h.2 ▸ hle)
    simp [g, coe_transvectionUnit_eq_one_add_single, hne, hji]
  have key := conj_mem_span_curveTangentMatrices_schubertLatticeSubfunctor g hx
  rw [hfix] at key
  have hmat : Matrix.single j j x - Matrix.single i i x =
      g'.val * Matrix.single i j x * g'⁻¹.val - Matrix.single i j x + Matrix.single j i x := by
    rw [hg'', hg']
    simp only [coe_transvectionUnit_eq_one_add_single, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_same]
    simp only [mul_neg, mul_one, ← Matrix.single_neg]
    abel
  rw [hmat]
  exact add_mem (sub_mem key hx) hx'

/-- A decomposition of a permutation `c ∘ σ` of a vector into the simple roots `eᵣ - eᵣ₊₁` gives one
of the diagonal matrix with the entries `X^l c`. -/
private theorem diagonal_single_eq_sum {l : ℤ} {c : Fin (n + 1) → R} {d : Fin n → R}
    {σ : Equiv.Perm (Fin (n + 1))} (hc : ∑ r, d r • zeroSumSimpleRoot n r = c ∘ σ) :
    Matrix.diagonal (fun i ↦ HahnSeries.single l (c i)) = ∑ r, d r •
      (Matrix.single (σ r.castSucc) (σ r.castSucc) (HahnSeries.single l (1 : R)) -
        Matrix.single (σ r.succ) (σ r.succ) (HahnSeries.single l 1)) := by
  let L : (Fin (n + 1) → R) →ₗ[R] Matrix (Fin (n + 1)) (Fin (n + 1)) R⸨X⸩ :=
    Matrix.diagonalLinearMap (Fin (n + 1)) R R⸨X⸩ ∘ₗ
      (HahnSeries.single.linearMap (R := R) l).compLeft (Fin (n + 1)) ∘ₗ
        LinearMap.funLeft R R σ.symm
  -- Both sides are the same function; Mathlib states no lemma for the bundled map.
  have hsingle (x : R) : HahnSeries.single.addMonoidHom l x = HahnSeries.single l x := rfl
  have hL_apply (v : Fin (n + 1) → R) :
      L v = Matrix.diagonal fun j ↦ HahnSeries.single l (v (σ.symm j)) := by
    ext1 a b
    simp [L, hsingle, Matrix.diagonal_apply]
  have hL (i : Fin (n + 1)) :
      L (Pi.single i 1) = Matrix.single (σ i) (σ i) (HahnSeries.single l 1) := by
    have h : (fun j ↦ HahnSeries.single l ((Pi.single i 1 : Fin (n + 1) → R) (σ.symm j))) =
        Pi.single (σ i) (HahnSeries.single l 1) := by
      ext1 j
      rcases eq_or_ne j (σ i) with rfl | hj
      · simp
      · simp [hj, Equiv.symm_apply_eq]
    rw [hL_apply, h, Matrix.diagonal_single]
  have hLc : L (c ∘ σ) = Matrix.diagonal fun i ↦ HahnSeries.single l (c i) := by
    simp [hL_apply]
  rw [← hLc, ← hc]
  simp only [map_sum, map_smul, zeroSumSimpleRoot_eq, map_sub, hL]

/-- **The diagonal directions.** Let `λ` be majorized by `μ`. A diagonal matrix with entries
`X^(-s) c` lies in the span of the tangent matrices of curves in `Gr_{≤μ}` through
`diag(X^λ) R⟦X⟧ⁿ` if the sum of `c` vanishes on every subset for which the bound on minors requires
it, that is, on which the sum of `λ` minus `s` is smaller than all sums of as many entries of `μ`.
-/
theorem diagonal_single_mem_span_curveTangentMatrices_diagonal (hlam : Majorizes lam μ)
    {s : ℤ} {c : Fin n → R}
    (hc : ∀ t : Finset (Fin n), (∀ t' : Finset (Fin n), #t' = #t →
      ∑ l ∈ t, lam l - s < ∑ l ∈ t', μ l) → ∑ l ∈ t, c l = 0) :
    Matrix.diagonal (fun l ↦ HahnSeries.single (-s) (c l)) ∈
      Submodule.span R (curveTangentMatrices (schubertLatticeSubfunctor R n μ)
        (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)))) := by
  rcases le_or_gt s 0 with hs | hs
  · refine Submodule.subset_span <|
      mem_curveTangentMatrices_diagonal_of_forall_mem_lattice hlam fun i j ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simpa using LaurentSeries.single_mem_lattice (R := R) (by omega) _
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact zero_mem _
  obtain _ | n := n
  · rw [Subsingleton.elim (Matrix.diagonal _) 0]
    exact zero_mem _
  -- Order the indices so that `λ` is monotone.
  let σ := Tuple.sort lam
  have hmono : Monotone (lam ∘ σ) := Tuple.monotone_sort lam
  -- Adjacent transpositions with a nonzero partial sum of `c` give admissible directions.
  have key (r : Fin n) : (∑ l ∈ Iic r.castSucc, (c ∘ σ) l) •
      (Matrix.single (σ r.castSucc) (σ r.castSucc) (HahnSeries.single (-s) (1 : R)) -
        Matrix.single (σ r.succ) (σ r.succ) (HahnSeries.single (-s) 1)) ∈
        Submodule.span R (curveTangentMatrices (schubertLatticeSubfunctor R (n + 1) μ)
          (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)))) := by
    have hne : σ r.succ ≠ σ r.castSucc := σ.injective.ne Fin.castSucc_lt_succ.ne'
    have hle : lam (σ r.castSucc) ≤ lam (σ r.succ) := hmono Fin.castSucc_lt_succ.le
    by_cases h0 : ∑ l ∈ Iic r.castSucc, (c ∘ σ) l = 0
    · rw [h0, zero_smul]
      exact zero_mem _
    have hrh : Majorizes (robinHood lam (σ r.castSucc) (σ r.succ) s) μ := by
      refine hlam.robinHood_of_forall_exists_sum_le hs.le fun t hj hi ↦ ?_
      by_contra! ht
      refine h0 ((sum_map _ σ.toEmbedding c).symm.trans <| sum_eq_zero_of_forall_lt_sum hc
        (i := σ r.succ) (j := σ r.castSucc) (fun l hl ↦ ?_) (fun l hl ↦ ?_) hj hi ht)
      · simpa using hmono (a := r.succ) (b := σ.symm l)
          (Fin.castSucc_lt_iff_succ_le.mp (by simpa using hl))
      · simpa using hmono (a := σ.symm l) (b := r.castSucc) (by simpa using hl)
    refine Submodule.smul_mem _ _ (single_sub_single_mem_span_curveTangentMatrices_diagonal
      (Submodule.subset_span ?_) (Submodule.subset_span ?_))
    · exact single_mem_curveTangentMatrices_diagonal hlam hne (.inr hrh)
    · refine single_mem_curveTangentMatrices_diagonal hlam hne.symm (.inr (Majorizes.trans ?_ hrh))
      have := majorizes_robinHood_right (x := robinHood lam (σ r.succ) (σ r.castSucc) s)
        (i := σ r.castSucc) (j := σ r.succ) (δ := s + s) (by omega) (by
          rw [robinHood_apply_left _ hne, robinHood_apply_right _ hne]; omega)
      convert this using 1
      simp only [robinHood_def, Pi.single_add]
      abel
  -- Summation by parts.
  have hsum : ∑ l, (c ∘ σ) l = 0 := by
    refine (Equiv.sum_comp σ c).trans (hc univ fun t ht ↦ ?_)
    rw [(card_eq_iff_eq_univ t).mp (by simpa using ht), hlam.sum]
    omega
  rw [diagonal_single_eq_sum
    (sum_smul_zeroSumSimpleRoot n ((mem_singleParityCheckCode ..).mpr hsum))]
  exact sum_mem fun r _ ↦ key r

/-- **The curve-spanning theorem at a diagonal lattice**, over every commutative ring `R`. The
tangent matrices at `diag(X^λ) R⟦X⟧ⁿ` of the bound on minors lie in the span of the tangent matrices
of curves in `Gr_{≤μ}`. -/
theorem mem_span_curveTangentMatrices_diagonal_of_mem_tangentMatrices
    {N : Matrix (Fin n) (Fin n) R⸨X⸩}
    (hN : N ∈ tangentMatrices (minorBoundedLatticeSubfunctor R n μ)
      (A := .of R R)
      (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)))) :
    N ∈ Submodule.span R (curveTangentMatrices (schubertLatticeSubfunctor R n μ)
      (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)))) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim 0 N ▸ zero_mem _
  have hlam : Majorizes lam μ := diagonal_mem_schubertLatticeSubfunctor_iff.mp <|
    minorBoundedLatticeSubfunctor_le _ (mem_of_mem_tangentMatrices hN)
  -- Remove a part of large order, and split the rest into monomials.
  obtain ⟨a, ha⟩ := LaurentSeries.exists_forall_mem_lattice R fun p : Fin n × Fin n ↦ N p.1 p.2
  obtain ⟨b, hb⟩ := Finite.bddAbove_range fun p : Fin n × Fin n ↦ lam p.1 - lam p.2
  have hhigh : N - ∑ l ∈ Ico a b, N.map (fun x ↦ HahnSeries.single l (x.coeff l)) ∈
      Submodule.span R (curveTangentMatrices (schubertLatticeSubfunctor R n μ)
        (diagonal lam (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)))) :=
    Submodule.subset_span <|
      mem_curveTangentMatrices_diagonal_of_forall_mem_lattice hlam fun i j ↦ by
        have := LaurentSeries.sub_sum_single_mem_lattice (ha (i, j)) b
        rw [Matrix.sub_apply, Matrix.sum_apply]
        exact LaurentSeries.lattice_antitone (hb ⟨(i, j), rfl⟩) this
  rw [← sub_add_cancel N (∑ l ∈ Ico a b, N.map (fun x ↦ HahnSeries.single l (x.coeff l)))]
  refine add_mem hhigh (sum_mem fun l _ ↦ ?_)
  obtain ⟨s, rfl⟩ : ∃ s, l = -s := ⟨-l, by simp⟩
  -- Split the coefficient matrix into its diagonal and its entries off the diagonal.
  have hsplit : N.map (fun x ↦ HahnSeries.single (-s) (x.coeff (-s))) =
      Matrix.diagonal (fun i ↦ HahnSeries.single (-s) ((N i i).coeff (-s))) +
        ∑ i, ∑ j, if i = j then 0 else
          Matrix.single i j (HahnSeries.single (-s) ((N i j).coeff (-s))) := by
    ext i' j' : 2
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply]
    rw [sum_eq_single i' (fun i _ hi ↦ sum_eq_zero fun j _ ↦ by split_ifs <;> simp [hi]) (by simp),
      sum_eq_single j' (fun j _ hj ↦ by split_ifs <;> simp [hj]) (by simp)]
    split_ifs with h
    · simp [h]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [hsplit]
  refine add_mem ?_ (sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_)
  · refine diagonal_single_mem_span_curveTangentMatrices_diagonal hlam fun t ht ↦ ?_
    by_contra hne
    obtain ⟨t', ht', hle⟩ := exists_sum_le_of_coeff_ne_zero (A := .of R R) (l := s)
      (fun m hm ↦ sum_apply_mul_single_mem_lattice_of_mem_tangentMatrices hN hm)
      (by rwa [HahnSeries.coeff_sum])
    exact (ht t' ht').not_ge hle
  · split_ifs with hij
    · exact zero_mem _
    by_cases h0 : (N i j).coeff (-s) = 0
    · simp [h0]
    have hdir := single_mem_curveTangentMatrices_diagonal (R := R) hlam hij (s := s) <|
      (le_or_gt s 0).imp_right fun hs ↦
        hlam.robinHood_of_forall_exists_sum_le hs.le fun t hj hi ↦
          exists_sum_le_of_coeff_ne_zero (A := .of R R)
            (fun m hm ↦ apply_mul_single_mem_lattice_of_mem_tangentMatrices hN hj hi hm) h0
    simpa only [Matrix.smul_single, ← hahnSeries_single_smul, smul_eq_mul, mul_one] using
      Submodule.smul_mem _ ((N i j).coeff (-s)) (Submodule.subset_span hdir)

end DiagonalCurve

/-! ### The curve-spanning theorem over a field -/

section Field

variable {k : Type u} [Field k]

/-- **Curves in `Gr_{≤μ}` span the tangent space given by the bound on minors.** Let `Λ` be a point
of `Gr_{≤μ}` over a field `k`. The matrices `N` for which `(1 + εN) Λ` satisfies the bound on minors
are exactly the linear combinations of tangent matrices of curves in `Gr_{≤μ}` through `Λ`. -/
theorem coe_span_curveTangentMatrices_schubert_eq_tangentMatrices_minorBounded
    {Λ : (latticeFunctor k n).obj (.of k k)}
    (hΛ : Λ ∈ (schubertLatticeSubfunctor k n μ).obj (.of k k)) :
    (Submodule.span k (curveTangentMatrices (schubertLatticeSubfunctor k n μ) Λ) : Set _) =
      tangentMatrices (minorBoundedLatticeSubfunctor k n μ) Λ := by
  have hΛ' :=
    mem_minorBoundedLatticeSubfunctor_iff_mem_schubertLatticeSubfunctor_of_isReduced.mpr hΛ
  apply Set.Subset.antisymm
  · rw [← coe_span_tangentMatrices_minorBoundedLatticeSubfunctor hΛ', SetLike.coe_subset_coe,
      curveTangentMatrices_congr (G := minorBoundedLatticeSubfunctor k n μ) fun A _ ↦
        Set.ext fun _ ↦
          mem_minorBoundedLatticeSubfunctor_iff_mem_schubertLatticeSubfunctor_of_isReduced.symm]
    exact Submodule.span_mono (curveTangentMatrices_subset _ Λ)
  · -- Translate `Λ` to a diagonal lattice.
    obtain ⟨ν, hν⟩ := exists_mem_schubertCellLatticeSubfunctor Λ
    rw [mem_schubertCellLatticeSubfunctor_iff_exists_smul_diagonal] at hν
    obtain ⟨g, rfl⟩ := hν
    intro N hN
    let g' := GeneralLinearGroup.map (algebraMap k⟦X⟧ k⸨X⸩) g
    have hN' : N = g'.val * (g'⁻¹.val * N * g'.val) * g'⁻¹.val := by
      simp only [mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
    rw [hN', conj_mem_tangentMatrices_smul_iff fun Λ' ↦ by
      rw [LaurentSeries.map_mapRingHom_map_algebraMap,
        map_smul_mem_minorBoundedLatticeSubfunctor_iff]] at hN
    rw [hN']
    exact conj_mem_span_curveTangentMatrices_schubertLatticeSubfunctor g <|
      mem_span_curveTangentMatrices_diagonal_of_mem_tangentMatrices hN

/-- **The curve-spanning theorem for subfunctors.** Let `F` be a subfunctor of the lattice functor
over a field `k` which lies in the bound on minors given by `μ` and has the same points as `Gr_{≤μ}`
on reduced algebras. At every `k`-point `Λ` of `F`, the tangent matrices of curves in `F` through
`Λ` span the same space as all tangent matrices of `F`. -/
theorem span_curveTangentMatrices_eq_span_tangentMatrices {F : Subfunctor (latticeFunctor k n)}
    (hF : F ≤ minorBoundedLatticeSubfunctor k n μ)
    (hred : ∀ (A : CommAlgCat.{u} k) [IsReduced A],
      F.obj A = (schubertLatticeSubfunctor k n μ).obj A)
    {Λ : (latticeFunctor k n).obj (.of k k)} (hΛ : Λ ∈ F.obj (.of k k)) :
    Submodule.span k (curveTangentMatrices F Λ) = Submodule.span k (tangentMatrices F Λ) := by
  refine le_antisymm (Submodule.span_mono (curveTangentMatrices_subset F Λ))
    (Submodule.span_le.mpr fun N hN ↦ ?_)
  rw [curveTangentMatrices_congr hred,
    coe_span_curveTangentMatrices_schubert_eq_tangentMatrices_minorBounded
      (hred (.of k k) ▸ hΛ)]
  exact tangentMatrices_mono hF Λ hN

/-- Let `F` be a subfunctor of the lattice functor over a field `k` which lies in the bound on
minors given by `μ` and has the same points as `Gr_{≤μ}` on reduced algebras. At every `k`-point `Λ`
of `F`, the span of the tangent matrices of `F` consists of the tangent matrices of the bound on
minors. -/
theorem coe_span_tangentMatrices_eq_tangentMatrices_minorBoundedLatticeSubfunctor
    {F : Subfunctor (latticeFunctor k n)} (hF : F ≤ minorBoundedLatticeSubfunctor k n μ)
    (hred : ∀ (A : CommAlgCat.{u} k) [IsReduced A],
      F.obj A = (schubertLatticeSubfunctor k n μ).obj A)
    {Λ : (latticeFunctor k n).obj (.of k k)} (hΛ : Λ ∈ F.obj (.of k k)) :
    (Submodule.span k (tangentMatrices F Λ) : Set _) =
      tangentMatrices (minorBoundedLatticeSubfunctor k n μ) Λ := by
  rw [← span_curveTangentMatrices_eq_span_tangentMatrices hF hred hΛ,
    curveTangentMatrices_congr hred]
  exact coe_span_curveTangentMatrices_schubert_eq_tangentMatrices_minorBounded
    (hred (.of k k) ▸ hΛ)

end Field

end TauCeti.AffineGrassmannian
