/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FiniteJet.Model
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.FieldTheory.IntermediateField.Adjoin.AlgebraicIndependent
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.RingTheory.WittVector.Determinant

/-!
# Dimension of the truncated determinant locus

Let `k` be a field of characteristic `p`, let `N < h`, and let `n` be the cardinality of `ι`. The
coordinate algebra `TauCeti.AffineGrassmannian.DetLocusModel p k ι hNh` of the truncated determinant
locus is cut out in the `n² h`-dimensional space of `n × n` matrices over `W_h` by the `N` equations
`det₀ = ⋯ = det_{N-1} = 0`, with `det_N` inverted. This file shows that its Krull dimension is at
most `n² h - N`, and that the residue field of a prime at which the reduction of the universal
matrix modulo the Verschiebung has corank `c` has transcendence degree at most
`n² h - N - c (c - 1)`.

Both bounds come from the count of parameters for a single matrix over `W(K)`, for a field `K` of
characteristic `p`, whose determinant has vanishing Witt coordinates below `N`
(`Matrix.exists_finset_coeff_mem_and_card_add_le`). It applies to a lift of the universal matrix at
the residue field `K = κ(q)`, which is generated over `k` by the first `h` coordinates of the
entries.

## Main definitions

* `TauCeti.AffineGrassmannian.detLocusResidueMatrix`: the reduction of the universal matrix at a
  prime `q`, a matrix over the residue field `κ(q)`.

## Main results

* `TauCeti.AffineGrassmannian.toNat_trdeg_residueField_add_le_detLocusModel`: a prime `q`
  of the coordinate algebra at which the reduction of the universal matrix has corank `c` satisfies
  `trdeg_k κ(q) + N + c (c - 1) ≤ n² h`.
* `TauCeti.AffineGrassmannian.ringKrullDim_detLocusModel_le`: the coordinate algebra has dimension
  at most `n² h - N`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), Appendix B.4, pp. 484–485, where a codimension estimate of this kind is used for the
  normality of the locus. The count of parameters used here is not taken from there.
-/

public section

open Matrix WittVector

namespace TauCeti.AffineGrassmannian

variable (p : ℕ) [Fact p.Prime] (k : Type*) {N h : ℕ} (ι : Type*) [Fintype ι] [DecidableEq ι]
  (hNh : N < h)

/-- The reduction at a prime `q` of the universal matrix over the truncated determinant locus: the
matrix over the residue field `κ(q)` of the zeroth Witt coordinates of its entries. -/
noncomputable def detLocusResidueMatrix [CommRing k] (q : Ideal (DetLocusModel p k ι hNh))
    [q.IsPrime] : Matrix ι ι q.ResidueField :=
  (detLocusMatrix p k ι hNh).map fun x ↦
    algebraMap _ q.ResidueField (x.coeff ⟨0, N.zero_le.trans_lt hNh⟩)

/-- The reduction of the universal matrix at `q` is its image under the ring homomorphism
`W_h(DetLocusModel p k ι hNh) → κ(q)` that takes the residue class of the zeroth Witt coordinate. -/
theorem detLocusResidueMatrix_eq_mapMatrix [CommRing k] [NeZero h]
    (q : Ideal (DetLocusModel p k ι hNh)) [q.IsPrime] : detLocusResidueMatrix p k ι hNh q =
      ((algebraMap _ q.ResidueField).comp TruncatedWittVector.constantCoeff).mapMatrix
        (detLocusMatrix p k ι hNh) := by
  ext i j
  simp [detLocusResidueMatrix, TruncatedWittVector.constantCoeff_apply]

/-- The entries of the reduction of the universal matrix at `q` are the residue classes of the
zeroth Witt coordinates. -/
@[simp]
theorem detLocusResidueMatrix_apply [CommRing k] (q : Ideal (DetLocusModel p k ι hNh))
    [q.IsPrime] (i j : ι) : detLocusResidueMatrix p k ι hNh q i j =
      algebraMap _ q.ResidueField
        ((detLocusMatrix p k ι hNh i j).coeff ⟨0, N.zero_le.trans_lt hNh⟩) :=
  (rfl)

variable [Field k]

/-- If the Witt coordinates of the matrix of `g : DetLocusModel p k ι hNh →ₐ[k] K` lie in an
intermediate field `F`, then `g` takes values in `F`. -/
private theorem apply_mem_of_coeff_mem {K : Type*} [Field K] [Algebra k K]
    (F : IntermediateField k K) (g : DetLocusModel p k ι hNh →ₐ[k] K)
    (hg : ∀ i j m, ((detLocusModelAlgHomEquiv p k ι hNh K g).val i j).coeff m ∈ F)
    (x : DetLocusModel p k ι hNh) : g x ∈ F := by
  let E := detLocusModelAlgHomEquiv p k ι hNh
  let A : Matrix ι ι (TruncatedWittVector p h F) :=
    .of fun i j ↦ TruncatedWittVector.mk p fun m ↦ ⟨_, hg i j m⟩
  have hA : A.map (TruncatedWittVector.map h (F.val : F →+* K)) = (E K g).val := by
    ext i j m
    simp [A, E]
  have hdet (m : Fin h) : F.val (A.det.coeff m) = (E K g).val.det.coeff m := by
    rw [← hA, TruncatedWittVector.coeff_det_map, RingHom.coe_coe]
  -- So `g` comes from the `F`-valued point `A`.
  let g' := (E F).symm ⟨A,
    fun m hm ↦ (map_eq_zero F.val).1 ((hdet m).trans ((E K g).property.1 m hm)),
    isUnit_of_map_unit F.val _ (hdet _ ▸ (E K g).property.2)⟩
  have hg' : F.val.comp g' = g := (E K).injective <| Subtype.ext <| by
    rw [coe_detLocusModelAlgHomEquiv_comp, Equiv.apply_symm_apply, hA]
  rw [← hg']
  exact (g' x).property

variable [CharP k p]

/-- **Codimension of the corank strata.** Let `q` be a prime of the coordinate algebra of the
truncated determinant locus over a field `k` of characteristic `p`, and let `c` be the corank of the
reduction of the universal matrix at `q`. Then `trdeg_k κ(q) + N + c (c - 1) ≤ n² h`, where `n` is
the size of the matrices. -/
theorem toNat_trdeg_residueField_add_le_detLocusModel (q : Ideal (DetLocusModel p k ι hNh))
    [q.IsPrime] :
    (Algebra.trdeg k q.ResidueField).toNat + N +
      (Fintype.card ι - (detLocusResidueMatrix p k ι hNh q).rank) *
        (Fintype.card ι - (detLocusResidueMatrix p k ι hNh q).rank - 1) ≤
      Fintype.card ι ^ 2 * h := by
  have : CharP q.ResidueField p := charP_of_injective_algebraMap (algebraMap k _).injective p
  let g := IsScalarTower.toAlgHom k (DetLocusModel p k ι hNh) q.ResidueField
  let A := detLocusModelAlgHomEquiv p k ι hNh _ g
  -- Lift the matrix `A` over `W_h(κ(q))` to a matrix `B` over `W(κ(q))`.
  let B : Matrix ι ι (WittVector p q.ResidueField) := A.val.map (·.out)
  have hBA : B.map (truncate h) = A.val := by
    ext1 i j
    simp only [B, map_apply, TruncatedWittVector.wittVector_truncate_out]
  have hdet (m) (hm : m < h) : B.det.coeff m = A.val.det.coeff ⟨m, hm⟩ := by
    rw [← hBA, ← RingHom.mapMatrix_apply, ← RingHom.map_det, coeff_truncate]
  have hres : B.map constantCoeff = detLocusResidueMatrix p k ι hNh q := by
    ext i j
    have h0 := TruncatedWittVector.coeff_out (A.val i j) ⟨0, N.zero_le.trans_lt hNh⟩
    simp only [B, map_apply, constantCoeff_apply, h0, detLocusResidueMatrix_apply]
    rw [← detLocusMatrix_map, map_apply, TruncatedWittVector.map_coeff, RingHom.coe_coe,
      IsScalarTower.toAlgHom_apply]
  obtain ⟨s, hs, hcard⟩ := B.exists_finset_coeff_mem_and_card_add_le hNh.le
    (N.zero_le.trans_lt hNh).ne' fun m hm ↦ (hdet m (hm.trans hNh)).trans (A.property.1 _ hm)
  rw [hres] at hcard
  -- The elements of `s` generate `κ(q)`, which is generated by the coordinates of `A`.
  have htop : IntermediateField.adjoin k (s : Set q.ResidueField) = ⊤ := by
    refine top_le_iff.1 fun z _ ↦ ?_
    have hmem := apply_mem_of_coeff_mem p k ι hNh (IntermediateField.adjoin k s) g fun i j m ↦ by
      have := hs (IntermediateField.adjoin k (s : Set q.ResidueField)).toSubfield
        (IntermediateField.subset_adjoin k _) i j m m.isLt
      rwa [← TruncatedWittVector.coeff_out (A.val i j) m]
    obtain ⟨x, y, hy, hxy⟩ := Ideal.ResidueField.exists_mul_algebraMap_eq q z
    rw [← eq_div_iff (Ideal.algebraMap_residueField_eq_zero.not.2 hy),
      ← IsScalarTower.toAlgHom_apply k, ← IsScalarTower.toAlgHom_apply k] at hxy
    exact hxy ▸ div_mem (hmem x) (hmem y)
  have htr : (Algebra.trdeg k q.ResidueField).toNat ≤ s.card := by
    have := trdeg_adjoin_le (F := k) (s : Set q.ResidueField)
    rw [htop, (IntermediateField.topEquiv (F := k) (E := q.ResidueField)).trdeg_eq] at this
    simpa using Cardinal.toNat_le_toNat this (Cardinal.mk_lt_aleph0 _)
  linarith

/-- The coordinate algebra of the truncated determinant locus over a field of characteristic `p` has
Krull dimension at most `n² h - N`. -/
theorem ringKrullDim_detLocusModel_le :
    ringKrullDim (DetLocusModel p k ι hNh) ≤ (Fintype.card ι ^ 2 * h - N : ℕ) := by
  refine ringKrullDim_le_of_forall_ringKrullDim_quotient_le fun q _ ↦ ?_
  have := toNat_trdeg_residueField_add_le_detLocusModel p k ι hNh q
  rw [Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField k]
  exact_mod_cast (by omega : (Algebra.trdeg k q.ResidueField).toNat ≤ Fintype.card ι ^ 2 * h - N)

end TauCeti.AffineGrassmannian
