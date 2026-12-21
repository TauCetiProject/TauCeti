/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Algebra.Module.LinearMap.Iterate

/-!
# The block `D(g s, g r)` as `g` copies of `D(s, r)`

Let `L` be a field with an automorphism `σ : L ≃ₐ[E] L` fixing a nonzero `π ∈ L`. The standard
block `D(s, r)` is `L ^ r` with the Frobenius `Φ e_i = e_(i+1)` for `i < r - 1` and
`Φ e_(r-1) = π ^ s • e_0`. The blocks `D(g s, g r)` and `D(s, r)` have the same slope `s / r`, and
over the coefficient field `k((π))` with `k` algebraically closed the first is the direct sum of
`g` copies of the second. This file proves the part of that decomposition which is linear
algebra, and isolates the one input which is not: an invertible `g × g` matrix `B` over `L` with

  `B (m + 1) j = σ ^ r (B m j)`, indices `m` taken modulo `g`.

Equivalently, the columns of `B` form a basis of fixed vectors of the Frobenius of the slope-zero
block `D(0, g)` over `σ ^ r`. Over `k((π))` such a matrix is given by Lang's theorem over `k⟦π⟧`
(see `TauCeti.Algebra.Category.FiniteIsocrystal.EqualCharacteristic`).

Given `B`, put `w_m = π ^ (-(s m)) • e_(r m)` in `D(g s, g r)` for `m < g`. Then
`Φ ^ r w_m = π ^ s • w_(m + 1)`, the last vector wrapping around through
`Φ ^ (g r) e_0 = π ^ (g s) • e_0`. So each column `v_j = ∑_m B m j • w_m` of `B` gives a vector
with `Φ ^ r v_j = π ^ s • v_j`, that is, a morphism `D(s, r) → D(g s, g r)`. The sum of these `g`
morphisms is surjective: as `B` is invertible, `e_0 = w_0` is a combination of the `v_j`, and the
image is Frobenius-stable, so it contains every `e_k = Φ ^ k e_0`. Both sides have dimension
`g r`, so it is an isomorphism.

## Main definitions

* `TauCeti.FiniteIsocrystal.standardBlockPiIsoOfMatrix`: given `B`, the isomorphism from the
  direct sum of `g` copies of `D(s, r)` to `D(g s, g r)`.

## Main results

* `TauCeti.FiniteIsocrystal.standardBlockPiIsoOfMatrix_hom_hom_single_single_zero`: the
  isomorphism sends `e_0` in the `j`-th summand to `∑_m (π ^ (-(s m)) * B m j) • e_(r m)`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, before Proposition 8.2.6.
* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004), §4.5.
-/

public section

open CategoryTheory Function

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {L : Type u} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  {π : L} {hπ : π ≠ 0} {s : ℤ} {g r : ℕ} [NeZero r]

variable (hπ s g r) in
/-- The vector `w_m = π ^ (-(s m)) • e_(r m)` of `D(g s, g r)`. -/
private noncomputable def blockVector (m : Fin g) : standardBlock σ hπ (g * s) (g * r) :=
  π ^ (-(s * m)) • (Pi.single (finProdFinEquiv (m, 0)) 1 : Fin (g * r) → L)

/-- `w_m = π ^ (-(s m)) • Φ ^ (r m) e_0`. -/
private theorem blockVector_eq [NeZero g] (m : Fin g) :
    blockVector hπ s g r m = π ^ (-(s * m)) •
      (standardBlock σ hπ (g * s) (g * r)).frobenius^[r * m] (Pi.single 0 1) := by
  have hrm : r * m < g * r := by
    rw [mul_comm g]
    exact Nat.mul_lt_mul_of_pos_left m.isLt (Nat.pos_of_ne_zero (NeZero.ne r))
  rw [blockVector, standardBlock_frobenius_iterate_single_zero ⟨r * m, hrm⟩]
  congr 3
  ext
  simp [finProdFinEquiv]

/-- `w_0 = e_0`. -/
private theorem blockVector_zero [NeZero g] : blockVector hπ s g r (σ := σ) 0 = Pi.single 0 1 := by
  rw [blockVector_eq]
  simp

/-- `Φ ^ r w_m = π ^ s • w_(m + 1)`, the index taken modulo `g`. -/
private theorem frobenius_iterate_blockVector (hσπ : σ π = π) (m : Fin g) :
    (standardBlock σ hπ (g * s) (g * r)).frobenius^[r] (blockVector hπ s g r m) =
      π ^ s • blockVector hπ s g r (finRotate g m) := by
  have : NeZero g := ⟨m.pos.ne'⟩
  set D := standardBlock σ hπ (g * s) (g * r)
  have hσ (n : ℕ) (t : ℤ) : σ^[n] (π ^ t) = π ^ t := iterate_fixed (by rw [map_zpow₀, hσπ]) n
  rw [blockVector_eq, blockVector_eq, frobenius_iterate_smul, hσ, smul_smul, ← iterate_add_apply,
    ← zpow_add₀ hπ]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne g)
  induction m using Fin.lastCases with
  | last =>
    rw [finRotate_last, Fin.val_last, Fin.val_zero, Nat.mul_zero, iterate_zero_apply,
      show r + r * n = (n + 1) * r by ring, standardBlock_frobenius_iterate_rank_single_zero,
      smul_smul, ← zpow_add₀ hπ]
    congr 2
    push_cast
    ring
  | cast i =>
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i), Fin.val_castSucc,
      show r + r * i = r * (i + 1) by ring]
    congr 2
    push_cast
    ring

/-- If `y (m + 1) = σ ^ r (y m)` for all `m` (indices modulo `g`), then `v = ∑_m y m • w_m`
satisfies `Φ ^ r v = π ^ s • v`. -/
private theorem frobenius_iterate_sum_smul_blockVector (hσπ : σ π = π) {y : Fin g → L}
    (hy : ∀ m, y (finRotate g m) = (σ ^ r) (y m)) :
    (standardBlock σ hπ (g * s) (g * r)).frobenius^[r] (∑ m, y m • blockVector hπ s g r m) =
      π ^ s • ∑ m, y m • blockVector hπ s g r m := by
  rw [TauCeti.iterate_map_sum, Finset.smul_sum,
    ← Equiv.sum_comp (finRotate g) fun m => π ^ s • (y m • blockVector hπ s g r m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [frobenius_iterate_smul, frobenius_iterate_blockVector hσπ, hy, AlgEquiv.coe_pow,
    smul_comm]

/-- The column vector `v_j = ∑_m B m j • w_m` of `D(g s, g r)`. -/
private noncomputable def columnVector (B : Matrix (Fin g) (Fin g) L) (j : Fin g) :
    standardBlock σ hπ (g * s) (g * r) :=
  ∑ m, B m j • blockVector hπ s g r m

/-- The sum of the morphisms `D(s, r) → D(g s, g r)` sending `e_0` to the column vectors. -/
private noncomputable def piHom (hσπ : σ π = π) (B : Matrix (Fin g) (Fin g) L)
    (hBσ : ∀ m j, B (finRotate g m) j = (σ ^ r) (B m j)) :
    pi (fun _ : Fin g => standardBlock σ hπ s r) ⟶ standardBlock σ hπ (g * s) (g * r) :=
  ∑ j, piπ _ j ≫ standardBlockLift (columnVector B j)
    (frobenius_iterate_sum_smul_blockVector hσπ fun m => hBσ m j)

private theorem piHom_hom_apply (hσπ : σ π = π) (B : Matrix (Fin g) (Fin g) L)
    (hBσ : ∀ m j, B (finRotate g m) j = (σ ^ r) (B m j)) (x : Fin g → Fin r → L) :
    (piHom (hπ := hπ) (s := s) hσπ B hBσ).hom x =
      ∑ j, (standardBlockLift (hπ := hπ) (columnVector B j)
        (frobenius_iterate_sum_smul_blockVector hσπ fun m => hBσ m j)).hom (x j) := by
  simp [piHom]

private theorem piHom_hom_single_single_zero (hσπ : σ π = π) (B : Matrix (Fin g) (Fin g) L)
    (hBσ : ∀ m j, B (finRotate g m) j = (σ ^ r) (B m j)) (j : Fin g) (c : L) :
    (piHom (hπ := hπ) (s := s) hσπ B hBσ).hom (Pi.single j (Pi.single 0 c)) =
      c • columnVector (hπ := hπ) (s := s) B j := by
  rw [piHom_hom_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, ← Pi.smul_single_one, map_smul]
    exact congrArg (c • ·) (standardBlockLift_hom_single_zero _ _)
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, map_zero]
  · simp

private theorem piHom_hom_surjective (hσπ : σ π = π) (B : Matrix (Fin g) (Fin g) L)
    (hB : IsUnit B) (hBσ : ∀ m j, B (finRotate g m) j = (σ ^ r) (B m j)) :
    Surjective (piHom (hπ := hπ) (s := s) hσπ B hBσ).hom := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun L (Fin (g * r))).span_eq,
    Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  have : NeZero (g * r) := k.neZero
  have : NeZero g := ⟨fun h => by simp [h] at this⟩
  -- `e_0 = w_0` is the image of `∑_j c_j e_0^(j)` with `c = B⁻¹ e_0`.
  set c := B⁻¹.mulVec (Pi.single 0 1)
  have hBc : B.mulVec c = Pi.single 0 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).1 hB),
      Matrix.one_mulVec]
  have hm (m : Fin g) : ∑ j, c j * B m j = (Pi.single 0 1 : Fin g → L) m := by
    rw [← hBc, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have he : (piHom (hπ := hπ) (s := s) hσπ B hBσ).hom
      (∑ j, Pi.single j (Pi.single 0 (c j))) = Pi.single 0 1 := by
    rw [map_sum]
    calc ∑ j, (piHom (hπ := hπ) (s := s) hσπ B hBσ).hom (Pi.single j (Pi.single 0 (c j)))
        = ∑ j, c j • columnVector (hπ := hπ) (s := s) B j :=
          Finset.sum_congr rfl fun j _ => piHom_hom_single_single_zero hσπ B hBσ j (c j)
      _ = ∑ m, (∑ j, c j * B m j) • blockVector hπ s g r m := by
          simp only [columnVector, Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
      _ = Pi.single 0 1 := by
          simp_rw [hm, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
          exact blockVector_zero (σ := σ)
  -- The range is Frobenius-stable, so it contains `e_k = Φ ^ k e_0`.
  rw [Pi.basisFun_apply, SetLike.mem_coe,
    ← standardBlock_frobenius_iterate_single_zero (σ := σ) (hπ := hπ) (s := g * s) k, ← he,
    ← Hom.hom_frobenius_iterate]
  exact LinearMap.mem_range_self _ _

private theorem isIso_piHom (hσπ : σ π = π) (B : Matrix (Fin g) (Fin g) L) (hB : IsUnit B)
    (hBσ : ∀ m j, B (finRotate g m) j = (σ ^ r) (B m j)) :
    IsIso (piHom (hπ := hπ) (s := s) hσπ B hBσ) := by
  have hsurj := piHom_hom_surjective (hπ := hπ) (s := s) hσπ B hB hBσ
  refine (isIso_iff_bijective _).2 ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ?_).2 hsurj, hsurj⟩
  rw [finrank_standardBlock, Module.finrank_pi_fintype]
  simp

/-- **`D(g s, g r)` is `g` copies of `D(s, r)`**, given an invertible `g × g` matrix `B` with
`B (m + 1) j = σ ^ r (B m j)` for all `m`, indices taken modulo `g`: that is, a basis of fixed
vectors of the Frobenius of `D(0, g)` over `σ ^ r`. If `σ` fixes `π`, the isomorphism sends `e_0`
in the `j`-th summand to `∑_m (π ^ (-(s m)) * B m j) • e_(r m)`
(`standardBlockPiIsoOfMatrix_hom_hom_single_single_zero`). -/
noncomputable def standardBlockPiIsoOfMatrix (hσπ : σ π = π) (B : Matrix (Fin g) (Fin g) L)
    (hB : IsUnit B) (hBσ : ∀ m j, B (finRotate g m) j = (σ ^ r) (B m j)) :
    pi (fun _ : Fin g => standardBlock σ hπ s r) ≅ standardBlock σ hπ (g * s) (g * r) :=
  haveI := isIso_piHom (hπ := hπ) (s := s) hσπ B hB hBσ
  asIso (piHom hσπ B hBσ)

/-- The isomorphism `standardBlockPiIsoOfMatrix` sends `e_0` in the `j`-th summand to
`∑_m (π ^ (-(s m)) * B m j) • e_(r m)`. -/
theorem standardBlockPiIsoOfMatrix_hom_hom_single_single_zero (hσπ : σ π = π)
    (B : Matrix (Fin g) (Fin g) L) (hB : IsUnit B)
    (hBσ : ∀ m j, B (finRotate g m) j = (σ ^ r) (B m j)) (j : Fin g) :
    (standardBlockPiIsoOfMatrix (hπ := hπ) (s := s) hσπ B hB hBσ).hom.hom
        (Pi.single j (Pi.single 0 1)) =
      ∑ m : Fin g, (π ^ (-(s * (m : ℕ))) * B m j) •
        (Pi.single (finProdFinEquiv (m, 0)) 1 : Fin (g * r) → L) := by
  rw [standardBlockPiIsoOfMatrix, asIso_hom, piHom_hom_single_single_zero, one_smul,
    columnVector]
  simp only [blockVector, smul_smul, mul_comm (B _ j)]

end TauCeti.FiniteIsocrystal
