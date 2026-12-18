/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The adjugate line of a singular two-by-two matrix

A nonzero two-by-two matrix `A` over a field with `det A = 0` has rank one, and so does its
adjugate: `adj A` is nonzero and `det (adj A) = det A = 0`. The image of `adj A` is therefore a
line, the kernel of `A` (since `A * adj A = det A • 1 = 0`), and defines a point
`Matrix.adjugateLine A` of the projective line `ℙ¹(K)`.

The motivating case is the reduction modulo a prime `p` of an integral matrix `M` of determinant
`p`. Its transpose is nonzero and singular modulo `p`, and the point of `ℙ¹(𝔽_p)` given by the
image of `adj(M)ᵀ` modulo `p` records which index-`p` sublattice `M` describes. Multiplying
`M` on the right by a matrix invertible modulo `p` does not move this point
(`Matrix.adjugateLine_mul_left`, applied to the transpose).

## Main definitions

* `Matrix.adjugateLine A`: for a nonzero singular two-by-two matrix `A`, the image of `adj A`
  as a point of `ℙ¹(K)`.

## Main results

* `Matrix.submodule_adjugateLine`: the line of `Matrix.adjugateLine A` is the image of `adj A`.
* `Matrix.mem_submodule_adjugateLine_iff`: it is also the kernel of `A`.
* `Matrix.adjugateLine_eq_mk`: it is the class of any nonzero vector in the image of `adj A`.
* `Matrix.adjugateLine_mul_left`: left multiplication that keeps the matrix nonzero does not
  change it.
* `Matrix.map_ne_zero_of_det_eq`, `Matrix.det_map_eq_zero_of_det_eq`: an integral matrix of
  determinant `p > 1` is nonzero and singular modulo `p`, so its reduction (and that of its
  transpose, `Matrix.transpose_map_ne_zero_of_det_eq`) has an adjugate line in `ℙ¹(𝔽_p)`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Matrix

/-- The adjugate of a nonzero two-by-two matrix is nonzero, since `adj (adj A) = A`. -/
theorem adjugate_ne_zero_of_fin_two {R : Type*} [CommRing R] {A : Matrix (Fin 2) (Fin 2) R}
    (h0 : A ≠ 0) : adjugate A ≠ 0 :=
  fun h ↦ h0 (by simpa [h] using (adjugate_adjugate' A).symm)

variable {K : Type*} [Field K] {A : Matrix (Fin 2) (Fin 2) K}

/-- The image of the adjugate of a nonzero singular two-by-two matrix is a line. -/
theorem finrank_range_adjugate_mulVecLin (h0 : A ≠ 0) (hdet : A.det = 0) :
    Module.finrank K (LinearMap.range (adjugate A).mulVecLin) = 1 := by
  set H := LinearMap.range (adjugate A).mulVecLin
  have hne : H ≠ ⊥ := by
    obtain ⟨i, j, hij⟩ : ∃ i j, adjugate A i j ≠ 0 := by
      by_contra! h
      exact adjugate_ne_zero_of_fin_two h0 (Matrix.ext h)
    intro hH
    have hmem : (adjugate A).mulVecLin (Pi.single j 1) ∈ H := LinearMap.mem_range_self _ _
    rw [hH, Submodule.mem_bot, mulVecLin_apply, mulVec_single_one] at hmem
    exact hij (congrFun hmem i)
  have htop : H ≠ ⊤ := by
    intro hH
    have hsurj : Function.Surjective (adjugate A).mulVec := by
      intro v
      obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp hH v
      exact ⟨w, hw⟩
    have hunit := (isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp hsurj)
    rw [det_adjugate, hdet] at hunit
    simp at hunit
  have hlt : Module.finrank K H < 2 := by
    simpa using Submodule.finrank_lt htop
  have h0' : Module.finrank K H ≠ 0 := fun h ↦ hne (Submodule.finrank_eq_zero.mp h)
  omega

/-- The **adjugate line** of a nonzero singular two-by-two matrix `A`: the image of `adj A`, as a
point of the projective line. It is also the kernel of `A`
(`Matrix.mem_submodule_adjugateLine_iff`). -/
noncomputable def adjugateLine (A : Matrix (Fin 2) (Fin 2) K) (h0 : A ≠ 0) (hdet : A.det = 0) :
    ℙ K (Fin 2 → K) :=
  Projectivization.mk'' _ (finrank_range_adjugate_mulVecLin h0 hdet)

variable (h0 : A ≠ 0) (hdet : A.det = 0)

/-- The line of `Matrix.adjugateLine A` is the image of `adj A`. -/
theorem submodule_adjugateLine :
    (A.adjugateLine h0 hdet).submodule = LinearMap.range (adjugate A).mulVecLin :=
  Projectivization.submodule_mk'' _ _

/-- The adjugate line is the class of any nonzero vector in the image of the adjugate. -/
theorem adjugateLine_eq_mk {v : Fin 2 → K} (hv : v ≠ 0)
    (hmem : v ∈ LinearMap.range (adjugate A).mulVecLin) :
    A.adjugateLine h0 hdet = Projectivization.mk K v hv := by
  apply Projectivization.submodule_injective
  rw [submodule_adjugateLine, Projectivization.submodule_mk]
  symm
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem) ?_
  rw [finrank_span_singleton hv, finrank_range_adjugate_mulVecLin h0 hdet]

/-- The adjugate line of `A` is the kernel of `A`. -/
theorem mem_submodule_adjugateLine_iff (v : Fin 2 → K) :
    v ∈ (A.adjugateLine h0 hdet).submodule ↔ A *ᵥ v = 0 := by
  rw [submodule_adjugateLine]
  constructor
  · rintro ⟨w, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, mul_adjugate, hdet, zero_smul, zero_mulVec]
  · intro hv
    -- `ker A` contains the image of `adj A`, a line, and is not all of `K²` because `A ≠ 0`
    have hle : LinearMap.range (adjugate A).mulVecLin ≤ LinearMap.ker A.mulVecLin := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mul_adjugate,
        hdet, zero_smul, zero_mulVec]
    have hker : LinearMap.ker A.mulVecLin ≠ ⊤ := by
      intro h
      apply h0
      ext i j
      have := LinearMap.mem_ker.mp (h ▸ Submodule.mem_top : Pi.single j 1 ∈ _)
      rw [mulVecLin_apply, mulVec_single_one] at this
      exact congrFun this i
    have hfin : Module.finrank K (LinearMap.ker A.mulVecLin) ≤ 1 := by
      have h2 : Module.finrank K (LinearMap.ker A.mulVecLin) < 2 := by
        simpa using Submodule.finrank_lt hker
      omega
    have heq := Submodule.eq_of_le_of_finrank_le hle
      (hfin.trans (finrank_range_adjugate_mulVecLin h0 hdet).ge)
    rw [heq]
    exact hv

/-- Multiplying a nonzero singular matrix `A` on the left by a matrix `B` does not change its
adjugate line, as long as `B * A` is still nonzero: the image of `adj (B * A) = adj A * adj B`
is contained in that of `adj A`, and both are lines. -/
theorem adjugateLine_mul_left {B : Matrix (Fin 2) (Fin 2) K} (h0' : B * A ≠ 0)
    (hdet' : (B * A).det = 0) :
    (B * A).adjugateLine h0' hdet' = A.adjugateLine h0 hdet := by
  have hBA : LinearMap.range (adjugate (B * A)).mulVecLin ≤
      LinearMap.range (adjugate A).mulVecLin := by
    rintro _ ⟨w, rfl⟩
    exact ⟨adjugate B *ᵥ w, by
      simp only [mulVecLin_apply, mulVec_mulVec, adjugate_mul_distrib]⟩
  apply Projectivization.submodule_injective
  rw [submodule_adjugateLine, submodule_adjugateLine]
  exact Submodule.eq_of_le_of_finrank_eq hBA (by
    rw [finrank_range_adjugate_mulVecLin h0' hdet', finrank_range_adjugate_mulVecLin h0 hdet])

/-- An integral two-by-two matrix of determinant `p > 1` is nonzero modulo `p`: otherwise its
determinant would be divisible by `p²`. -/
theorem map_ne_zero_of_det_eq {p : ℕ} (hp : 1 < p) {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.det = p) : A.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  have hdvd (i j : Fin 2) : (p : ℤ) ∣ A i j := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using congrFun (congrFun h i) j
  obtain ⟨a, ha⟩ := hdvd 0 0
  obtain ⟨b, hb⟩ := hdvd 0 1
  obtain ⟨c, hc⟩ := hdvd 1 0
  obtain ⟨d, hd⟩ := hdvd 1 1
  rw [det_fin_two, ha, hb, hc, hd] at hA
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hp).ne'
  have h1 : (p : ℤ) * (p * (a * d - b * c)) = p * 1 := by linear_combination hA
  have h1' : (p : ℤ) ∣ 1 := ⟨a * d - b * c, (mul_left_cancel₀ hp0 h1).symm⟩
  exact hp.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1')

/-- The transpose of an integral two-by-two matrix of determinant `p > 1` is nonzero modulo `p`. -/
theorem transpose_map_ne_zero_of_det_eq {p : ℕ} (hp : 1 < p) {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : A.det = p) : (A.map (Int.castRingHom (ZMod p)))ᵀ ≠ 0 :=
  fun h ↦ map_ne_zero_of_det_eq hp hA (transpose_eq_zero.mp h)

/-- An integral square matrix of determinant `p` is singular modulo `p`. -/
theorem det_map_eq_zero_of_det_eq {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ}
    {A : Matrix n n ℤ} (hA : A.det = p) : (A.map (Int.castRingHom (ZMod p))).det = 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hA, map_natCast, ZMod.natCast_self]

end Matrix
