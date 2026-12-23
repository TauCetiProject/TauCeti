/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Iteration
public import TauCeti.Analysis.Meromorphic.LaurentSeries.Matrix
import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BirkhoffGuenther
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.Block.Horizontal

/-!
# Analytic and formal horizontal maps between integral-slope blocks

Laurent expansion is a linear equivalence on the kernels of the analytic and formal block
difference operators. The inverse evaluates a finite Laurent polynomial. This applies to
nonsemisimple constant blocks over any nontrivially normed field. At unequal slopes the
larger-slope block must be invertible. Equal slopes require an invertible block and a
dilation of infinite order, using the iterated dilation in the common-iterate case.

The same comparison holds for systems whose twisted norms at a common iterate have
this block form. This allows different original presentations and fractional slopes.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §§2.2.2–2.3.
-/

public section

open Matrix
open scoped LaurentSeries

namespace TauCeti.meromorphicGerms

variable {K α β : Type*} [NontriviallyNormedField K] [Fintype α] [Fintype β]

/-- Laurent expansion identifies the analytic and formal spaces of horizontal matrices
between two integral-slope blocks. Only the block of larger slope needs to be invertible.
For equal slopes assume an infinite-order dilation and invertibility of either block. -/
noncomputable def kerBlockDiffOpEquiv [DecidableEq α] [DecidableEq β] {q : Kˣ}
    {m n : ℤ} {A : Matrix α α K} {B : Matrix β β K}
    (hA : n < m → IsUnit A) (hB : m < n → IsUnit B)
    (he : m = n → ¬ IsOfFinOrder q ∧ (IsUnit A ∨ IsUnit B)) :
    LinearMap.ker (blockDiffOp q m n A B) ≃ₗ[K]
      LinearMap.ker (LaurentSeries.blockDiffOp q m n A B) := by
  -- AlgHom.toLinearMap uses Algebra.toModule, whereas blockDiffOp uses the coefficientwise
  -- HahnSeries.instModule. These agree by coeff_laurentSeries_smul but not definitionally.
  let L : meromorphicGerms K 0 →ₗ[K] K⸨X⸩ :=
    { (laurentSeries (0 : K)).toLinearMap.toAddMonoidHom with
      map_smul' := by
        intro a y
        ext k
        rw [HahnSeries.coeff_smul, smul_eq_mul]
        exact coeff_laurentSeries_smul a y k }
  let f : Matrix α β (meromorphicGerms K 0) →ₗ[K] Matrix α β K⸨X⸩ :=
    L.mapMatrix
  have hf (Y : Matrix α β (meromorphicGerms K 0)) : f Y = Y.map (laurentSeries 0) := by
    rw [LinearMap.mapMatrix_apply]
    exact congrArg Y.map (funext fun x ↦ (laurentSeries 0).toLinearMap_apply x)
  have hh (Y : Matrix α β (meromorphicGerms K 0)) :
      Y ∈ LinearMap.ker (blockDiffOp q m n A B) ↔
      f Y ∈ LinearMap.ker (LaurentSeries.blockDiffOp q m n A B) := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← (Matrix.map_injective
      (laurentSeries_injective (a := (0 : K)))).eq_iff, map_laurentSeries_blockDiffOp,
      Matrix.map_zero _ (map_zero _), hf]
  refine LinearEquiv.ofBijective (f.restrict (p := LinearMap.ker (blockDiffOp q m n A B))
    (q := LinearMap.ker (LaurentSeries.blockDiffOp q m n A B))
    (fun Y h ↦ (hh Y).mp h)) ⟨?_, ?_⟩
  · intro X Y h
    have he : f X.val = f Y.val := congrArg Subtype.val h
    rw [hf, hf] at he
    exact Subtype.ext (Matrix.map_injective laurentSeries_injective he)
  · rintro ⟨X, hX⟩
    obtain ⟨Y, hy⟩ := exists_map_laurentSeries_of_finite_support
      (LaurentSeries.finite_support_of_blockDiffOp_eq_zero hA hB he hX)
    have h : f Y = X := (hf Y).trans hy
    exact ⟨⟨Y, (hh Y).mpr (h.symm ▸ hX)⟩, Subtype.ext h⟩

/-- The comparison sends a horizontal germ matrix to its entrywise Laurent expansion. -/
@[simp] theorem kerBlockDiffOpEquiv_apply [DecidableEq α] [DecidableEq β] {q : Kˣ}
    {m n : ℤ} {A : Matrix α α K} {B : Matrix β β K}
    (hA : n < m → IsUnit A) (hB : m < n → IsUnit B)
    (he : m = n → ¬ IsOfFinOrder q ∧ (IsUnit A ∨ IsUnit B))
    (X : LinearMap.ker (blockDiffOp q m n A B)) :
    (kerBlockDiffOpEquiv hA hB he X).val = X.val.map (laurentSeries 0) := (rfl)

end TauCeti.meromorphicGerms

namespace TauCeti.meromorphicGerms

open MonoidHom

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

variable {K : Type*} [NontriviallyNormedField K]
local notation "F" => meromorphicGerms K 0
local notation "ℓ" => laurentSeries (0 : K)

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
/-- Laurent expansion of a constant matrix times an integral power of the coordinate. -/
theorem map_laurentSeries_coordinate_zpow_smul (k : ℤ) (C : Matrix α β K) :
    (coordinate (0 : K) ^ k • C.map (algebraMap K F)).map (ℓ) =
      HahnSeries.single k (1 : K) • C.map HahnSeries.C := by
  ext i j : 1
  simp [LaurentSeries.algebraMap_apply]

/-- Laurent expansion is bijective on intertwiners of systems for which a common iterate
has constant blocks times powers of the coordinate. At unequal slopes assume the block
of larger slope is invertible. At equal slopes assume either block is invertible and the
iterated dilation has infinite order. In the semilinear convention the equation
is `A σ(X) = X B`. -/
theorem bijOn_horizontal_of_twistedNorm {q : Kˣ} {A : Matrix α α F} {B : Matrix β β F}
    (d : ℕ) {m n : ℤ} {C : Matrix α α K} {D : Matrix β β K}
    (ha : twistedNorm (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom d A =
      coordinate (0 : K) ^ (-m) • C.map (algebraMap K F))
    (hb : twistedNorm (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom d B =
      coordinate (0 : K) ^ (-n) • D.map (algebraMap K F))
    (hc : n < m → IsUnit C) (hd : m < n → IsUnit D)
    (he : m = n → ¬ IsOfFinOrder (q ^ d) ∧ (IsUnit C ∨ IsUnit D)) :
    Set.BijOn (fun Y : Matrix α β F ↦ Y.map (ℓ))
      {Y | A * Y.map (rescale q) = Y * B}
      {X | A.map (ℓ) * X.map (LaurentSeries.rescale q) = X * B.map (ℓ)} := by
  have hh (Y : Matrix α β F) : A * Y.map (rescale q) = Y * B ↔
      A.map (ℓ) * (Y.map (ℓ)).map (LaurentSeries.rescale q) = Y.map (ℓ) * B.map (ℓ) := by
    rw [← (Matrix.map_injective (laurentSeries_injective (a := (0 : K)))).eq_iff,
      Matrix.map_mul, Matrix.map_mul, map_laurentSeries_map_rescale]
  refine ⟨fun Y ↦ (hh Y).mp, (Matrix.map_injective laurentSeries_injective).injOn, ?_⟩
  intro X hx
  have h := map_laurentSeries_twistedNorm_mul_map_rescale_pow
    (q := q) (A := A) (B := B) (X := X) hx d
  rw [ha, hb, map_laurentSeries_coordinate_zpow_smul,
    map_laurentSeries_coordinate_zpow_smul] at h
  have hk : Xᵀ ∈ LinearMap.ker (LaurentSeries.blockDiffOp (q ^ d) n m Dᵀ Cᵀ) := by
    rw [LinearMap.mem_ker, LaurentSeries.blockDiffOp_apply, sub_eq_zero, transpose_map,
      transpose_map, transpose_map]
    have ht := congrArg Matrix.transpose h
    rw [transpose_mul, transpose_mul] at ht
    simpa only [transpose_smul, transpose_map] using ht
  let e := kerBlockDiffOpEquiv (q := q ^ d) (m := n) (n := m) (A := Dᵀ) (B := Cᵀ)
    (fun h ↦ (isUnit_transpose _).mpr (hd h)) (fun h ↦ (isUnit_transpose _).mpr (hc h))
    (fun h ↦ by simpa only [isUnit_transpose, or_comm] using he h.symm)
  obtain ⟨Y, hy⟩ := e.surjective ⟨Xᵀ, hk⟩
  have hy' : Y.valᵀ.map (ℓ) = X := by
    have hyX : Y.val.map (ℓ) = Xᵀ := by
      simpa only [e, kerBlockDiffOpEquiv_apply] using congrArg Subtype.val hy
    rw [transpose_map, hyX, transpose_transpose]
  exact ⟨_, (hh _).mpr (by rw [hy']; exact hx), hy'⟩

end TauCeti.meromorphicGerms
