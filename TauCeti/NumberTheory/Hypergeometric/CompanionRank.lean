/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.Polynomial.Roots
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Rank of `C(f)^k - 1` for a companion matrix

This file proves the rank formula
`rank (C(f)^k - 1) = d - #{distinct roots ζ of f with ζ^k = 1}` for the companion matrix
`C(f)` of a monic polynomial `f` of degree `d` over a field of characteristic `0` in which
`f` splits.

The companion matrix is `Polynomial.companion f`, identified in
`TauCeti.LinearAlgebra.Matrix.Charpoly.Companion` with multiplication by the root of
`AdjoinRoot f`; `C(f)^k - 1` is multiplication by `X^k - 1` on `K[X]/(f)`, whose kernel
has dimension `deg (gcd f (X^k - 1))`.
-/

public section

open Polynomial

namespace TauCeti.Hypergeometric

section Companion

variable {R : Type*} [CommRing R]

/-- The companion matrix `C(f)` of a monic `f` of degree `d`, as Mathlib's
`Algebra.leftMulMatrix` of the root of `AdjoinRoot f` in `AdjoinRoot.powerBasis'`,
reindexed to `Fin d`. -/
noncomputable abbrev companionMatrix {d : ℕ} {f : R[X]} (hf : f.Monic) (hd : f.natDegree = d) :
    Matrix (Fin d) (Fin d) R :=
  (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.root f)).reindex
    (finCongr hd) (finCongr hd)

end Companion

section Field

variable {K : Type*} [Field K] {d : ℕ} {f : K[X]} (hf : f.Monic) (hd : f.natDegree = d)
  (k : ℕ) (hk : 0 < k)

private noncomputable instance gcdMonoidPolynomial (K : Type*) [Field K] [DecidableEq K] :
    GCDMonoid K[X] :=
  EuclideanDomain.gcdMonoid K[X]

private theorem rank_companionMatrix_pow_sub_one_eq_lmul :
    ((companionMatrix hf hd) ^ k - 1).rank =
      Module.finrank K (LinearMap.range (Algebra.lmul K (AdjoinRoot f)
        (AdjoinRoot.root f ^ k - 1))) := by
  let b : Module.Basis (Fin f.natDegree) K (AdjoinRoot f) :=
    (AdjoinRoot.powerBasis' hf).basis
  have hL : Algebra.leftMulMatrix b (AdjoinRoot.root f ^ k - 1) =
      (Algebra.leftMulMatrix b (AdjoinRoot.root f)) ^ k - 1 := by
    rw [map_sub, map_pow, map_one]
  have hpow : (companionMatrix hf hd) ^ k - 1 =
      Matrix.reindex (finCongr hd) (finCongr hd)
        (Algebra.leftMulMatrix b (AdjoinRoot.root f ^ k - 1)) := by
    let e := Matrix.reindexRingEquiv K (finCongr hd)
    change (e (Algebra.leftMulMatrix b (AdjoinRoot.root f))) ^ k - 1 =
      e (Algebra.leftMulMatrix b (AdjoinRoot.root f ^ k - 1))
    rw [hL, map_sub, map_pow, map_one]
  rw [hpow, Matrix.rank_reindex (finCongr hd) (finCongr hd)]
  rw [Algebra.leftMulMatrix_apply, LinearMap.rank_toMatrix]

private theorem range_eq_ker [DecidableEq K] (g f1 : K[X]) (hf0 : f ≠ 0)
    (hf1m : gcd f g * f1 = f)
    (hroot : AdjoinRoot.root f ^ k - 1 = AdjoinRoot.mk f g) :
    LinearMap.range ((AdjoinRoot.mkₐ f).toLinearMap.comp (Algebra.lmul K K[X] f1)) =
      LinearMap.ker (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.root f ^ k - 1)) := by
  have hψ_apply (b : K[X]) :
      ((AdjoinRoot.mkₐ f).toLinearMap.comp (Algebra.lmul K K[X] f1)) b =
        AdjoinRoot.mk f (f1 * b) := rfl
  rw [hroot]
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    rw [LinearMap.mem_ker, hψ_apply]
    change (AdjoinRoot.mk f g) * (AdjoinRoot.mk f (f1 * b)) = 0
    rw [← map_mul, AdjoinRoot.mk_eq_zero]
    have hgf : f ∣ g * f1 := by
      rw [← hf1m]
      exact mul_dvd_mul_right (gcd_dvd_right f g) f1
    exact hgf.trans (mul_dvd_mul_left g (dvd_mul_right f1 b))
  · intro hx
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [LinearMap.mem_ker] at hx
    change (AdjoinRoot.mk f g) * (AdjoinRoot.mk f a) = 0 at hx
    rw [← map_mul, AdjoinRoot.mk_eq_zero] at hx
    have hfa : f ∣ g * a := by simpa [mul_comm] using hx
    have hh0 : gcd f g ≠ 0 := gcd_ne_zero_of_left hf0
    have h1 : f ∣ gcd f g * a := dvd_gcd_mul_iff_dvd_mul.mpr hfa
    have h2 : gcd f g * f1 ∣ gcd f g * a := by
      rwa [hf1m]
    have hf1a : f1 ∣ a := (mul_dvd_mul_iff_left hh0).mp h2
    obtain ⟨b, rfl⟩ := hf1a
    refine ⟨b, ?_⟩
    simp only [hψ_apply]

private theorem ker_eq_ideal (h f1 : K[X]) (hf1m : h * f1 = f) (hf1_0 : f1 ≠ 0) :
    LinearMap.ker ((AdjoinRoot.mkₐ f).toLinearMap.comp (Algebra.lmul K K[X] f1)) =
      (Ideal.span ({h} : Set K[X])).restrictScalars K := by
  have hψ_apply (b : K[X]) :
      ((AdjoinRoot.mkₐ f).toLinearMap.comp (Algebra.lmul K K[X] f1)) b =
        AdjoinRoot.mk f (f1 * b) := rfl
  ext b
  rw [LinearMap.mem_ker, hψ_apply, AdjoinRoot.mk_eq_zero]
  change (f ∣ f1 * b) ↔ b ∈ Ideal.span ({h} : Set K[X])
  rw [Ideal.mem_span_singleton, ← hf1m, mul_comm h f1, mul_dvd_mul_iff_left hf1_0]

private theorem finrank_ker_lmul_sub_one_eq_natDegree_gcd [DecidableEq K] (hf : f.Monic) :
    Module.finrank K (LinearMap.ker (Algebra.lmul K (AdjoinRoot f)
      (AdjoinRoot.root f ^ k - 1))) = (EuclideanDomain.gcd f (X ^ k - 1)).natDegree := by
  classical
  let g : K[X] := X ^ k - 1
  let f1 : K[X] := f / gcd f g
  have hf0 : f ≠ 0 := hf.ne_zero
  have hh0 : gcd f g ≠ 0 := gcd_ne_zero_of_left hf0
  have hf1m : gcd f g * f1 = f := by
    simpa [f1] using EuclideanDomain.mul_div_cancel' (a := f) (b := gcd f g) hh0
      (gcd_dvd_left f g)
  have hf1_0 : f1 ≠ 0 := by
    simpa [f1] using left_div_gcd_ne_zero (p := f) (q := g) hf0
  have hroot : AdjoinRoot.root f ^ k - 1 = AdjoinRoot.mk f g := by
    rw [show AdjoinRoot.root f = AdjoinRoot.mk f X from AdjoinRoot.mk_X.symm,
      show g = X ^ k - 1 from rfl, map_sub, map_pow, map_one]
  let ψ : K[X] →ₗ[K] AdjoinRoot f :=
    (AdjoinRoot.mkₐ f).toLinearMap.comp (Algebra.lmul K K[X] f1)
  have hrange : LinearMap.range ψ = LinearMap.ker (Algebra.lmul K (AdjoinRoot f)
      (AdjoinRoot.root f ^ k - 1)) := by
    simpa [ψ, f1] using range_eq_ker (f := f) (k := k) g f1 hf0 hf1m hroot
  have hker : LinearMap.ker ψ =
      (Ideal.span ({gcd f g} : Set K[X])).restrictScalars K := by
    simpa [ψ, f1] using ker_eq_ideal (f := f) (gcd f g) f1 hf1m hf1_0
  have hfin : Module.finrank K (K[X] ⧸ LinearMap.ker ψ) =
      Module.finrank K (K[X] ⧸ Ideal.span ({gcd f g} : Set K[X])) := by
    rw [hker]
    exact (Submodule.Quotient.restrictScalarsEquiv K
      (Ideal.span ({gcd f g} : Set K[X]))).finrank_eq
  have hrange_fin : Module.finrank K (LinearMap.range ψ) =
      Module.finrank K (K[X] ⧸ LinearMap.ker ψ) := by
    exact (ψ.quotKerEquivRange).finrank_eq.symm
  rw [← hrange, hrange_fin, hfin, finrank_quotient_span_eq_natDegree]
  rfl

private theorem natDegree_gcd_X_pow_sub_one_eq_card [DecidableEq K] [CharZero K]
    (hf : f.Monic) (hsplit : f.Splits) (hk : 0 < k) :
    (EuclideanDomain.gcd f (X ^ k - 1)).natDegree =
      (f.roots.toFinset.filter fun ζ : K => ζ ^ k = 1).card := by
  classical
  let g : K[X] := X ^ k - 1
  have hf0 : f ≠ 0 := hf.ne_zero
  have hg0 : g ≠ 0 := (Polynomial.monic_X_pow_sub_one hk.ne').ne_zero
  have hsep_g : g.Separable := by
    dsimp [g]
    rw [Polynomial.X_pow_sub_one_separable_iff]
    exact_mod_cast hk.ne'
  have hnodup : (f.roots ∩ g.roots).Nodup :=
    Multiset.nodup_of_le Multiset.inter_le_right (Polynomial.nodup_roots hsep_g)
  have hcard : (EuclideanDomain.gcd f g).natDegree = Multiset.card (f.roots ∩ g.roots) :=
    Polynomial.natDegree_gcd_eq_card_roots_inter_of_splits hf0 hg0 hsplit
  have hfilter : (f.roots ∩ g.roots).toFinset =
      f.roots.toFinset.filter fun ζ : K => ζ ^ k = 1 := by
    ext x
    rw [Multiset.mem_toFinset, Multiset.mem_inter, Finset.mem_filter, Multiset.mem_toFinset]
    refine and_congr_right fun _ => ?_
    rw [show g = (X : K[X]) ^ k - C (1 : K) by simp [g], ← nthRoots,
      Polynomial.mem_nthRoots hk]
  change (EuclideanDomain.gcd f g).natDegree =
    (f.roots.toFinset.filter fun ζ : K => ζ ^ k = 1).card
  rw [hcard, ← Multiset.toFinset_card_of_nodup hnodup, hfilter]

open Classical in
theorem rank_companion_pow_sub_one {K : Type*} [Field K] [CharZero K] {d : ℕ} {f : K[X]}
    (hf : f.Monic) (hd : f.natDegree = d) (hs : f.Splits) (k : ℕ) (hk : 0 < k) :
    ((companionMatrix hf hd) ^ k - 1).rank =
      d - (f.roots.toFinset.filter fun ζ : K => ζ ^ k = 1).card := by
  classical
  let L : AdjoinRoot f →ₗ[K] AdjoinRoot f :=
    Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.root f ^ k - 1)
  have hlin : ((companionMatrix hf hd) ^ k - 1).rank =
      Module.finrank K (LinearMap.range L) := by
    simpa [L] using rank_companionMatrix_pow_sub_one_eq_lmul (hf := hf) (hd := hd) (k := k)
  have hker : Module.finrank K (LinearMap.ker L) =
      (EuclideanDomain.gcd f (X ^ k - 1)).natDegree := by
    simpa [L] using finrank_ker_lmul_sub_one_eq_natDegree_gcd (hf := hf) (k := k)
  have hgcd : (EuclideanDomain.gcd f (X ^ k - 1)).natDegree =
      (f.roots.toFinset.filter fun ζ : K => ζ ^ k = 1).card :=
    natDegree_gcd_X_pow_sub_one_eq_card (hf := hf) (hsplit := hs) (hk := hk)
  have hfin : Module.finrank K (AdjoinRoot f) = d := by
    have := (AdjoinRoot.powerBasis' hf).finrank
    simpa [hd] using this
  let : Module.Finite K (AdjoinRoot f) := hf.finite_adjoinRoot
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  rw [hfin, hker, hgcd] at hsum
  rw [hlin]
  omega

end Field

end TauCeti.Hypergeometric
