/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SemilinearMap
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BirkhoffGuenther
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.BlockHorizontal

/-!
# Analytic and formal horizontal maps between integral-slope blocks

Laurent expansion is a linear equivalence on the kernels of the analytic and formal block
difference operators. The inverse evaluates a finite Laurent polynomial. This applies to
arbitrary constant blocks, including nonsemisimple ones, over any nontrivially normed field.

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

omit [Fintype α] [Fintype β] in
/-- A formal matrix supported in finitely many degrees is the Laurent expansion of a germ
matrix. -/
theorem exists_map_laurentSeries_of_finite_support {X : Matrix α β K⸨X⸩}
    (h : (Function.support (fun k : ℤ ↦ X.map fun f ↦ f.coeff k)).Finite) :
    ∃ Y : Matrix α β (meromorphicGerms K 0), Y.map (laurentSeries 0) = X := by
  let F := Finsupp.ofSupportFinite _ h
  refine ⟨matrixOfLaurentCoeffs F, ?_⟩
  ext i j k
  rw [Matrix.map_apply, ← meromorphicLaurentCoeff_apply,
    meromorphicLaurentCoeff_matrixOfLaurentCoeffs]
  rfl

/-- Laurent expansion identifies the analytic and formal spaces of horizontal matrices
between two integral-slope blocks. Only the block of larger slope needs to be invertible.
For equal slopes assume an infinite-order dilation and invertibility of either block. -/
noncomputable def kerBlockDiffOpEquiv [DecidableEq α] [DecidableEq β] {q : Kˣ}
    {m n : ℤ} {A : Matrix α α K} {B : Matrix β β K}
    (hA : n < m → IsUnit A) (hB : m < n → IsUnit B)
    (he : m = n → ¬ IsOfFinOrder q ∧ (IsUnit A ∨ IsUnit B)) :
    LinearMap.ker (blockDiffOp q m n A B) ≃ₗ[K]
      LinearMap.ker (LaurentSeries.blockDiffOp q m n A B) := by
  let f : Matrix α β (meromorphicGerms K 0) →ₗ[K] Matrix α β K⸨X⸩ := {
    toFun Y := Y.map (laurentSeries 0)
    map_add' Y Z := Matrix.map_add _ (map_add _) Y Z
    map_smul' a Y := by
      ext i j : 1
      simp only [Matrix.map_apply, Matrix.smul_apply, RingHom.id_apply]
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply,
        HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul] }
  have hh (Y : Matrix α β (meromorphicGerms K 0)) :
      Y ∈ LinearMap.ker (blockDiffOp q m n A B) ↔
      f Y ∈ LinearMap.ker (LaurentSeries.blockDiffOp q m n A B) := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← (Matrix.map_injective
      (laurentSeries_injective (a := (0 : K)))).eq_iff, map_laurentSeries_blockDiffOp,
      Matrix.map_zero _ (map_zero _)]
    rfl
  refine LinearEquiv.ofBijective (f.restrict (p := LinearMap.ker (blockDiffOp q m n A B))
    (q := LinearMap.ker (LaurentSeries.blockDiffOp q m n A B))
    (fun Y h ↦ (hh Y).mp h)) ⟨?_, ?_⟩
  · intro X Y h
    exact Subtype.ext (Matrix.map_injective laurentSeries_injective (congrArg Subtype.val h))
  · rintro ⟨X, hX⟩
    obtain ⟨Y, hy⟩ := exists_map_laurentSeries_of_finite_support
      (LaurentSeries.finite_support_of_blockDiffOp_eq_zero hA hB he hX)
    have h : f Y = X := hy
    exact ⟨⟨Y, (hh Y).mpr (h.symm ▸ hX)⟩, Subtype.ext hy⟩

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

/-- Entrywise Laurent expansion commutes with the twisted norm of a germ matrix. -/
theorem map_laurentSeries_twistedNorm (q : Kˣ) (A : Matrix α α F) (d : ℕ) :
    (twistedNorm (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom d A).map (ℓ) =
    twistedNorm (LaurentSeries.rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom d
      (A.map (ℓ)) :=
  MonoidHom.map_twistedNorm (ℓ).toRingHom.mapMatrix.toMonoidHom
    (τ := (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom)
    (τ' := (LaurentSeries.rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom)
    (map_laurentSeries_map_rescale q) d A

/-- A formal horizontal matrix intertwines every pair of corresponding iterates. -/
theorem formal_horizontal_iterate {q : Kˣ} {A : Matrix α α F} {B : Matrix β β F}
    {X : Matrix α β K⸨X⸩}
    (h : A.map (ℓ) * X.map (LaurentSeries.rescale q) = X * B.map (ℓ)) (d : ℕ) :
    (twistedNorm (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom d A).map (ℓ) *
      X.map (LaurentSeries.rescale (q ^ d)) =
      X * (twistedNorm (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom d B).map (ℓ) := by
  rw [map_laurentSeries_twistedNorm, map_laurentSeries_twistedNorm, map_pow, AlgEquiv.coe_pow]
  exact Matrix.twistedNorm_mul_map_iterate (LaurentSeries.rescale q).toRingEquiv.toRingHom
    (A := A.map (ℓ)) (B := B.map (ℓ)) (X := X) h d

/-- Laurent expansion is bijective on intertwiners of systems for which a common iterate
has constant blocks times powers of the coordinate. In the semilinear convention the equation
is `A σ(X) = X B`, so transposition puts the iterated equation in block difference form.
The resulting germ solves the original equation by injectivity of Laurent expansion. -/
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
  have h := formal_horizontal_iterate (q := q) (A := A) (B := B) (X := X) hx d
  rw [ha, hb] at h
  have hk : Xᵀ ∈ LinearMap.ker (LaurentSeries.blockDiffOp (q ^ d) n m Dᵀ Cᵀ) := by
    rw [LinearMap.mem_ker, LaurentSeries.blockDiffOp_apply, sub_eq_zero, transpose_map,
      transpose_map, transpose_map]
    have ht := congrArg Matrix.transpose h
    rw [transpose_mul, transpose_mul] at ht
    convert ht using 2 <;> ext i j <;> simp [LaurentSeries.algebraMap_apply]
  let e := kerBlockDiffOpEquiv (q := q ^ d) (m := n) (n := m) (A := Dᵀ) (B := Cᵀ)
    (fun h ↦ (isUnit_transpose _).mpr (hd h)) (fun h ↦ (isUnit_transpose _).mpr (hc h))
    (fun h ↦ by simpa only [isUnit_transpose, or_comm] using he h.symm)
  obtain ⟨Y, hy⟩ := e.surjective ⟨Xᵀ, hk⟩
  have hy' : Y.valᵀ.map (ℓ) = X := by
    rw [transpose_map, show Y.val.map (ℓ) = Xᵀ from congrArg Subtype.val hy, transpose_transpose]
  exact ⟨_, (hh _).mpr (by rw [hy']; exact hx), hy'⟩

end TauCeti.meromorphicGerms
