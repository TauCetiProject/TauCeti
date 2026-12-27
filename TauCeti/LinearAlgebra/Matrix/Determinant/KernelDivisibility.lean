/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.LinearAlgebra.Matrix.Determinant.IdealDivisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit

/-!
# Determinant divisibility from the kernel of a matrix reduction

If a surjective ring homomorphism `f : R →+* K` into a field has kernel contained in the principal
ideal `(d)`, then `d ^ dim ker (A.map f)` divides `det A` for every square matrix `A` over `R`
(`Matrix.pow_finrank_ker_map_dvd_det`).

## Main results

* `Matrix.pow_finrank_ker_map_dvd_det`: for a surjective ring homomorphism `f : R →+* K` into a
  field with `ker f ≤ Ideal.span {d}`, `d ^ finrank K (LinearMap.ker (A.map f).mulVecLin)`
  divides `A.det`.
-/

public section

open Module

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- If a surjective ring homomorphism `f : R →+* K` into a field has kernel contained in `(d)`,
then `d ^ dim ker (A.map f)` divides `det A`. -/
theorem pow_finrank_ker_map_dvd_det {K : Type*} [Field K] {f : R →+* K} {d : R}
    (hker : RingHom.ker f ≤ Ideal.span {d}) (hf : Function.Surjective f) (A : Matrix ι ι R) :
    d ^ finrank K (LinearMap.ker (A.map f).mulVecLin) ∣ A.det := by
  set V := LinearMap.ker (A.map f).mulVecLin
  have hle : finrank K V ≤ (Finset.univ : Finset ι).card := by
    have := Submodule.finrank_le V
    rwa [finrank_fintype_fun_eq_card, ← Finset.card_univ] at this
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq hle
  have hW : finrank K (Pi.spanSubset K (s : Set ι)) = finrank K V := by
    rw [Pi.dim_spanSubset, Set.ncard_coe_finset, hs]
  obtain ⟨P, hP⟩ := GeneralLinearGroup.exists_smul_eq_of_finrank_eq hW
  -- Lift `P` entrywise along `f` to a matrix `U` over `R`.
  choose u hu using fun i j => hf (P.val i j)
  let U : Matrix ι ι R := Matrix.of u
  have hU : U.map f = P.val := Matrix.ext fun i j => hu i j
  have hcol (j : ι) (hj : j ∈ s) (i : ι) : d ∣ (A * U) i j := by
    have hmem : Pi.single j (1 : K) ∈ Pi.spanSubset K (s : Set ι) :=
      Pi.mem_spanSubset_iff.mpr fun k hk => Pi.single_eq_of_ne (by rintro rfl; exact hk hj) 1
    have hker_mem : P • Pi.single j (1 : K) ∈ V := by
      rw [← hP]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨Pi.single j 1, hmem, rfl⟩
    have hmul : (A * U).map f *ᵥ Pi.single j (1 : K) = 0 := by
      rw [Matrix.map_mul, hU, ← mulVec_mulVec, ← GeneralLinearGroup.smul_eq_mulVec,
        ← Matrix.mulVecLin_apply]
      exact LinearMap.mem_ker.mp hker_mem
    have hi : f ((A * U) i j) = 0 := by
      simpa [-Matrix.map_mul, mulVec_single] using congrFun hmul i
    exact Ideal.mem_span_singleton.mp (hker (RingHom.mem_ker.mpr hi))
  have hdvd := prod_dvd_det_of_dvd_row (A * U)ᵀ
    (fun j ↦ if j ∈ s then d else 1) fun j i ↦ by
      split_ifs with hj
      · exact hcol j hj i
      · exact one_dvd _
  simp only [det_transpose, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hs,
    det_mul] at hdvd
  -- Since `f (det U) = det P ≠ 0`, `det U` is coprime to `d`.
  have hfU : f U.det ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hU, ← GeneralLinearGroup.val_det_apply]
    exact P.det.ne_zero
  obtain ⟨b, hb⟩ := hf (f U.det)⁻¹
  have hmem : b * U.det - 1 ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_one, hb, inv_mul_cancel₀ hfU, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hker hmem)
  have hcop : IsCoprime d U.det := ⟨-c, b, by
    rw [neg_mul, mul_comm c d, ← hc]
    ring⟩
  exact hcop.pow_left.dvd_of_dvd_mul_right hdvd

end Matrix
