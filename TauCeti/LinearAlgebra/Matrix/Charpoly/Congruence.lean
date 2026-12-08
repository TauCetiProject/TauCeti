/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Characteristic polynomials and congruences of matrices

When a matrix `g` over a commutative ring `R` is congruent to the identity at a level `m` — so that
a rescaled difference `v • (g - 1)` descends along `ι : O →+* R` to a matrix `Y` over a subring
`O` — properties of `g` transfer to `Y` and to polynomial evaluations at `v • (B - 1)` for any
matrix root `B` of `g.charpoly`.

In the same vein, if a matrix is congruent to the identity modulo a prime ideal `Q`, its
characteristic polynomial is congruent to `(X - 1) ^ n`, so all its characteristic roots are
congruent to `1` modulo `Q`.

## Main results

* `Matrix.charpoly_map_eq_self_of_map_eq_smul_sub_one`: if `Y.map ι = v • (g - 1)` with `ι`
  injective intertwining `τ` and `σ`, and `σ` fixes both `v` and `g.charpoly`, then `τ` fixes
  `Y.charpoly`.
* `Matrix.aeval_charpoly_dvd_of_map_eq_smul_sub_one`: if `Y.map ι = v • (g - 1)`, then
  `aeval B g.charpoly` divides `aeval (aeval (v • (B - 1)) (r.map ι)) ((aeval Y r).charpoly.map ι)`.
* `Matrix.aeval_smul_sub_one_charpoly_eq_zero_of_map_eq_smul_sub_one`: if
  `Y.map (algebraMap O R) = v • (g - 1)`, then `v • (B - 1)` is a root of `Y.charpoly` for every
  root `B` of `g.charpoly`.
* `Matrix.aeval_map_comp_C_mul_X_sub_one`: the value at `B` of `r` read in the coordinate
  `v • (X - 1)` is the value of `r` at `v • (B - 1)`.
* `Matrix.exists_det_one_sub_smul_eq_one_add_mul`: if `O` is integrally closed in `R` and a matrix
  `C` over `R` is killed by a monic polynomial over `O`, then `(1 - m • C).det` equals
  `1 + algebraMap O R (m * w)` for some `w : O`.
* `Matrix.exists_det_one_add_smul_aeval_eq_of_map_eq_smul_sub_one`: combining the previous two
  results, if `B` is killed by `g.charpoly` and `(1 + m • z') * (1 + m • z)` evaluates to `1` at
  `v • (B - 1)`, then `(1 + m • aeval (v • (B - 1)) z).det` equals `1 + algebraMap O R (m * w)`
  for some `w : O`, and this determinant has an inverse of the form `1 + algebraMap O R (m * w')`
  for some `w' : O`.
* `Matrix.sub_one_mem_of_aeval_charpoly_eq_zero`: if `M` reduces to the identity modulo a prime
  ideal `Q`, then every root of `M.charpoly` is congruent to `1` modulo `Q`.

## Attribution

Adapted from `New.charpoly_map_eq_self_of_smul_sub_one`, `New.exists_det_one_add_smul_eq`,
`New.aeval_charpoly_dvd_of_smul_sub_one`, and
`New.exists_det_one_add_smul_aeval_eq_of_smul_sub_one` in
`src/Lib/GaloisRep/BaseChange/CongruenceLevelMatching.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
`Matrix.aeval_smul_sub_one_charpoly_eq_zero_of_map_eq_smul_sub_one` and
`Matrix.aeval_map_comp_C_mul_X_sub_one` are ported from steps of
`New.exists_twisted_root_of_smul_sub_one` and `New.exists_isNormRoot_and_mem_of_mem` in the same
file of the Riemann Hypothesis repository
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0).
-/

public section

open Polynomial

namespace Matrix

/-- If `Y.map ι = v • (g - 1)` with `ι` injective intertwining `τ` and `σ`, and `σ` fixes both `v`
and `g.charpoly`, then `τ` fixes `Y.charpoly`. -/
theorem charpoly_map_eq_self_of_map_eq_smul_sub_one {O R n : Type*} [CommRing O] [CommRing R]
    [Fintype n] [DecidableEq n] {ι : O →+* R} (h_inj : Function.Injective ι) {τ : O →+* O}
    {σ : R →+* R} (hιτ : ∀ x : O, ι (τ x) = σ (ι x)) {v : R} (hσv : σ v = v) {Y : Matrix n n O}
    {g : Matrix n n R} (hY : Y.map ι = v • (g - 1)) (hg : g.charpoly.map σ = g.charpoly) :
    Y.charpoly.map τ = Y.charpoly := by
  have hsub : (g - 1).charpoly = g.charpoly.comp (X + 1) := by
    simpa using g.charpoly_sub_scalar 1
  have hshift : ((g - 1).map σ).charpoly = (g - 1).charpoly := by
    simp [charpoly_map, hsub, Polynomial.map_comp, hg]
  have hrev_sub : ((g - 1).map σ).charpolyRev = (g - 1).charpolyRev :=
    (charpolyRev_eq_charpolyRev_iff rfl).mpr hshift
  have hmap_smul : (v • (g - 1)).map σ = v • (g - 1).map σ := by
    ext i j
    simp [hσv]
  have hrev : ((v • (g - 1)).map σ).charpolyRev = (v • (g - 1)).charpolyRev := by
    rw [hmap_smul, charpolyRev_smul, charpolyRev_smul, hrev_sub]
  have hchar : ((v • (g - 1)).map σ).charpoly = (v • (g - 1)).charpoly :=
    (charpolyRev_eq_charpolyRev_iff rfl).mp hrev
  refine Polynomial.map_injective ι h_inj ?_
  rw [← charpoly_map, ← charpoly_map, ← charpoly_map, Matrix.map_map]
  have hcomp : (⇑ι ∘ ⇑τ) = (⇑σ ∘ ⇑ι) := funext hιτ
  rw [hcomp, ← Matrix.map_map, hY, hchar]

/-- If `Y.map ι = v • (g - 1)`, then for any polynomial `r : O[X]` and square matrix `B` over `R`,
`aeval B g.charpoly` divides the evaluation of `(aeval Y r).charpoly.map ι` at
`aeval (v • (B - 1)) (r.map ι)`. -/
theorem aeval_charpoly_dvd_of_map_eq_smul_sub_one {O R n k : Type*} [CommRing O] [CommRing R]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] {ι : O →+* R} {v : R}
    {Y : Matrix n n O} {g : Matrix n n R} (hY : Y.map ι = v • (g - 1)) (B : Matrix k k R)
    (r : O[X]) :
    aeval B g.charpoly ∣ aeval (aeval (v • (B - 1)) (r.map ι)) ((aeval Y r).charpoly.map ι) := by
  let s : R[X] := (r.map ι).comp (v • (X - 1))
  have h_dvd : g.charpoly ∣ (aeval g s).charpoly.comp s := g.charpoly_dvd_charpoly_aeval_comp s
  simpa [s, ← hY, charpoly_map, aeval_comp] using aeval_dvd B h_dvd

/-- If `Y.map (algebraMap O R) = v • (g - 1)`, then `v • (B - 1)` is a root of the characteristic
polynomial of `Y` for every root `B` of the characteristic polynomial of `g`. -/
theorem aeval_smul_sub_one_charpoly_eq_zero_of_map_eq_smul_sub_one {O R n k : Type*} [CommRing O]
    [CommRing R] [Algebra O R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] {v : R}
    {Y : Matrix n n O} {g : Matrix n n R} (hY : Y.map (algebraMap O R) = v • (g - 1))
    {B : Matrix k k R} (hB : aeval B g.charpoly = 0) : aeval (v • (B - 1)) Y.charpoly = 0 := by
  simpa [hB, aeval_map_algebraMap] using aeval_charpoly_dvd_of_map_eq_smul_sub_one hY B X

/-- Reading a polynomial `r` over `O` in the coordinate `v • (X - 1)`: the value at a square matrix
`B` over `R` of `r` with coefficients in `R`, composed with `v • (X - 1)`, is the value of `r` at
`v • (B - 1)`. -/
theorem aeval_map_comp_C_mul_X_sub_one {O R k : Type*} [CommSemiring O] [CommRing R]
    [Algebra O R] [Fintype k] [DecidableEq k] (r : O[X]) (v : R) (B : Matrix k k R) :
    aeval B ((r.map (algebraMap O R)).comp (C v * (X - 1))) = aeval (v • (B - 1)) r := by
  simp [aeval_comp, aeval_map_algebraMap, Algebra.smul_def]

/-- If `O` is integrally closed in `R` and a matrix `C` over `R` is killed by a monic polynomial
`F : O[X]`, then for every `m : O` there exists `w : O` such that
`(1 - m • C).det = 1 + algebraMap O R (m * w)`. -/
theorem exists_det_one_sub_smul_eq_one_add_mul {O R k : Type*} [CommRing O] [CommRing R]
    [Algebra O R] [IsIntegrallyClosedIn O R] [Fintype k] [DecidableEq k]
    {C : Matrix k k R} {F : O[X]} (hF : F.Monic) (hC : aeval C (F.map (algebraMap O R)) = 0)
    (m : O) : ∃ w : O, (1 - m • C).det = 1 + algebraMap O R (m * w) := by
  have h_dvd : C.charpoly ∣ (F ^ Fintype.card k).map (algebraMap O R) := by
    simpa [hC] using C.charpoly_dvd_charpoly_aeval_comp (F.map (algebraMap O R))
  have h_int : C.charpoly.reverse ∈ lifts (algebraMap O R) := by
    refine C.charpoly.reverse.lifts_iff_coeff_lifts.mpr fun i ↦
      (IsIntegralClosure.isIntegral_iff (A := O) (R := O)).mp ?_
    simpa [coeff_reverse] using
      isIntegral_coeff_of_dvd _ _ (hF.pow _) C.charpoly_monic h_dvd _
  obtain ⟨Q, hQ⟩ := (mem_lifts _).mp h_int
  obtain ⟨w, hw⟩ : m ∣ Q.eval m - Q.eval 0 := by
    simpa only [sub_zero] using Q.sub_dvd_eval_sub m 0
  refine ⟨w, ?_⟩
  have h_eval (r : O) : algebraMap O R (Q.eval r) = (1 - r • C).det := by
    rw [← eval_map_apply, hQ, reverse_charpoly, eval_charpolyRev_eq_det_one_sub_smul,
      algebraMap_smul]
  rw [← hw, map_sub, h_eval m, h_eval 0, zero_smul, sub_zero, det_one, add_sub_cancel]

/-- If `O` is integrally closed in `R`, `Y.map (algebraMap O R) = v • (g - 1)`, `B` is killed by
`g.charpoly`, and `(1 + m • z') * (1 + m • z)` evaluates to `1` at `v • (B - 1)`, then
`(1 + m • aeval (v • (B - 1)) z).det` equals `1 + algebraMap O R (m * w)` for some `w : O`, and
this determinant has an inverse of the form `1 + algebraMap O R (m * w')` for some `w' : O`. -/
theorem exists_det_one_add_smul_aeval_eq_of_map_eq_smul_sub_one {O R n k : Type*} [CommRing O]
    [CommRing R] [Algebra O R] [IsIntegrallyClosedIn O R] [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {m : O} {v : R} {Y : Matrix n n O} {g : Matrix n n R}
    (hY : Y.map (algebraMap O R) = v • (g - 1)) {B : Matrix k k R} (hB : aeval B g.charpoly = 0)
    {z z' : O[X]} (h_prod : aeval (v • (B - 1)) ((1 + m • z') * (1 + m • z)) = 1) :
    ∃ w w' : O, (1 + algebraMap O R (m * w)) * (1 + algebraMap O R (m * w')) = 1 ∧
      (1 + m • aeval (v • (B - 1)) z).det = 1 + algebraMap O R (m * w) := by
  have h_det (r : O[X]) : ∃ w : O, (1 + m • aeval (v • (B - 1)) r).det =
      1 + algebraMap O R (m * w) := by
    have h_killed : aeval (-aeval (v • (B - 1)) r)
        ((aeval Y (-r)).charpoly.map (algebraMap O R)) = 0 := by
      simpa [hB] using aeval_charpoly_dvd_of_map_eq_smul_sub_one hY B (-r)
    simpa only [smul_neg, sub_neg_eq_add] using
      exists_det_one_sub_smul_eq_one_add_mul (aeval Y (-r)).charpoly_monic h_killed m
  obtain ⟨w, hw⟩ := h_det z
  obtain ⟨w', hw'⟩ := h_det z'
  have h_prod_eval : (1 + m • aeval (v • (B - 1)) z') * (1 + m • aeval (v • (B - 1)) z) = 1 := by
    simpa only [map_mul, map_add, map_one, map_smul] using h_prod
  have h_inv : (1 + algebraMap O R (m * w')) * (1 + algebraMap O R (m * w)) = 1 := by
    rw [← hw, ← hw', ← det_mul, h_prod_eval, det_one]
  exact ⟨w, w', by rw [mul_comm]; exact h_inv, hw⟩

/-- **Congruence of characteristic roots.** Let `M` be a square matrix over `A` whose image under
a ring homomorphism `f` is the identity, and `Q` a prime ideal of an `A`-algebra `S` whose
contraction to `A` contains the kernel of `f`. Then every root in `S` of the characteristic
polynomial of `M` is congruent to `1` modulo `Q`. -/
theorem sub_one_mem_of_aeval_charpoly_eq_zero {n A B S : Type*} [Fintype n] [DecidableEq n]
    [CommRing A] [CommRing B] [CommRing S] [Algebra A S] {f : A →+* B} {M : Matrix n n A}
    (hM : M.map f = 1) {Q : Ideal S} [Q.IsPrime] (hf : RingHom.ker f ≤ Q.under A) {μ : S}
    (hμ : aeval μ M.charpoly = 0) : μ - 1 ∈ Q := by
  -- `M` reduces to the identity in `S ⧸ Q`, whose characteristic polynomial is `(X - 1) ^ n`.
  have hMQ : M.map (algebraMap A (S ⧸ Q)) = 1 := by
    -- `M` and `1` agree under `f`, so entrywise modulo `ker f ≤ Q.under A`, hence modulo `Q`.
    have hM1 : M.map f = (1 : Matrix n n A).map f := by simpa using hM
    rw [← Matrix.map_one (algebraMap A (S ⧸ Q)) (map_zero _) (map_one _)]
    ext i j
    simpa [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq] using
      hf ((RingHom.sub_mem_ker_iff f).mpr congr($hM1 i j))
  have hchar : (M.map (algebraMap A (S ⧸ Q))).charpoly = (X - 1) ^ Fintype.card n := by
    rw [hMQ, charpoly_one]
  -- So `μ` is a root of `(X - 1) ^ n` modulo `Q`.
  have h : aeval (Ideal.Quotient.mk Q μ) ((X - 1 : (S ⧸ Q)[X]) ^ Fintype.card n) = 0 := by
    simpa [← hchar, Matrix.charpoly_map, hμ] using
      aeval_algHom_apply (Ideal.Quotient.mkₐ A Q) μ M.charpoly
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
  exact IsNilpotent.eq_zero ⟨Fintype.card n, by simpa using h⟩

end Matrix
