/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
public import TauCeti.RingTheory.Valuation.AddValuation
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semilinear

/-!
# Hodge types of lattices for a semilinear map

Let `K` be a field with an additive valuation `v` and valuation ring `O`, let `σ` be a ring
endomorphism of `K` and `Φ` a `σ`-semilinear endomorphism of a `K`-vector space `E`; the definition
and its first properties do not need that `K` is a field. A lattice
`M ⊆ E` has *Hodge type* `μ` for `Φ` and `ϖ ∈ K`, where `μ` is a tuple of natural numbers, when it
has bases `u` and `e` over `O` with `Φ (u i) = ϖ ^ μ i • e i` (`TauCeti.ADLV.HasHodgeType`).

For `E = K^n` and `Φ x = b σ(x)` with `b ∈ GL_n(K)`, this is the condition of the affine
Deligne–Lusztig locus `TauCeti.ADLV.affineDeligneLusztigPoints` of `b` and `ϖ^μ`: if `σ` is
surjective and preserves `v`, the lattice `g O^n` has Hodge type `μ` exactly when the coset
`g GL_n(O)` lies in the locus (`TauCeti.ADLV.hasHodgeType_coefficientLattice_iff`).

## Main definitions

* `TauCeti.ADLV.HasHodgeType v Φ ϖ μ M`: the lattice `M` has Hodge type `μ` for `Φ`.

## Main results

* `TauCeti.ADLV.HasHodgeType.comp_perm`: the entries of a Hodge type may be permuted.
* `TauCeti.ADLV.HasHodgeType.apply_mem`: a lattice with a Hodge type is stable under `Φ`.
* `TauCeti.ADLV.HasHodgeType.mk_mem_affineDeligneLusztigPoints` and
  `TauCeti.ADLV.hasHodgeType_coefficientLattice_iff`: the lattices `g O^n` of Hodge type `μ` are
  those in the locus of `ϖ^μ`.
* `TauCeti.ADLV.valuation_det_eq_of_mem_affineDeligneLusztigPoints`: if `σ` preserves `v` and the
  locus of `b` and `w` is nonempty, then `v(det b) = v(det w)`; for `w = ϖ^μ` this is
  `v(det b) = (∑ μ_i) v(ϖ)`
  (`TauCeti.ADLV.valuation_det_eq_sum_smul_of_mem_affineDeligneLusztigPoints`).

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §2 and §4.
-/

public section

namespace TauCeti.ADLV

open Matrix Module Submodule
open scoped MatrixGroups

/-! ### Hodge types -/

section Semilinear

variable {K Γ ι E : Type*} [Ring K] [LinearOrderedAddCommGroupWithTop Γ] {v : AddValuation K Γ}
  {σ : K →+* K} [AddCommGroup E] [Module K E] {Φ : E →ₛₗ[σ] E} {ϖ : K} {μ : ι → ℕ}
  {M : Submodule (AddValuation.toValuation v).integer E}

variable (v) in
/-- The lattice `M ⊆ E` has *Hodge type* `μ` for the `σ`-semilinear map `Φ`: it has two bases `u`
and `e` over the valuation ring with `Φ (u i) = ϖ ^ μ i • e i`. When `σ` is surjective and preserves
`v` and `Φ` is bijective, this says that `M` and the lattice `Φ(M)` are in relative position `μ`, up
to the order of the entries. -/
def HasHodgeType (Φ : E →ₛₗ[σ] E) (ϖ : K) (μ : ι → ℕ)
    (M : Submodule (AddValuation.toValuation v).integer E) : Prop :=
  ∃ u e : Basis ι K E,
    span (AddValuation.toValuation v).integer (Set.range u) = M ∧
    span (AddValuation.toValuation v).integer (Set.range e) = M ∧
    ∀ i, Φ (u i) = ϖ ^ μ i • e i

/-- Unfolding of the Hodge type into a pair of bases. -/
theorem hasHodgeType_iff : HasHodgeType v Φ ϖ μ M ↔
    ∃ u e : Basis ι K E,
      span (AddValuation.toValuation v).integer (Set.range u) = M ∧
      span (AddValuation.toValuation v).integer (Set.range e) = M ∧
      ∀ i, Φ (u i) = ϖ ^ μ i • e i :=
  Iff.rfl

/-- The order of the entries of a Hodge type is immaterial. -/
theorem HasHodgeType.comp_perm (hM : HasHodgeType v Φ ϖ μ M) (s : Equiv.Perm ι) :
    HasHodgeType v Φ ϖ (μ ∘ s) M := by
  obtain ⟨u, e, hu, he, hue⟩ := hM
  refine ⟨u.reindex s.symm, e.reindex s.symm, ?_, ?_, fun i => ?_⟩
  · rwa [Basis.range_reindex]
  · rwa [Basis.range_reindex]
  · simpa only [Basis.reindex_apply, Equiv.symm_symm, Function.comp_apply] using hue (s i)

/-- If `σ` preserves `v` and `0 ≤ v ϖ`, a lattice with a Hodge type is stable under `Φ`. -/
theorem HasHodgeType.apply_mem (hM : HasHodgeType v Φ ϖ μ M) (hσ : ∀ c, v (σ c) = v c)
    (hϖ : 0 ≤ v ϖ) {x : E} (hx : x ∈ M) : Φ x ∈ M := by
  obtain ⟨u, e, hu, he, hue⟩ := hM
  rw [← hu, Basis.mem_span_integer_iff] at hx
  rw [← he, Basis.mem_span_integer_iff]
  intro i
  rw [LinearMap.repr_apply_of_forall_apply_eq_smul hue, v.map_mul, hσ, v.map_pow]
  exact add_nonneg (hx i) (nsmul_nonneg hϖ _)

end Semilinear

/-! ### Hodge types and the affine Deligne–Lusztig locus -/

section Locus

variable {K Γ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ] {v : AddValuation K Γ}
  {σ : K →+* K} {n : Type*} [Fintype n] [DecidableEq n] {b g : GL n K} {ϖ : Kˣ} {μ : n → ℕ}

/-- If the lattice `g O^n` has Hodge type `μ`, then the coset of `g` lies in the affine
Deligne–Lusztig locus of `b` and `ϖ^μ`. Nothing is assumed on `σ` or `ϖ`. -/
theorem HasHodgeType.mk_mem_affineDeligneLusztigPoints
    (hM : HasHodgeType v (b.val.mulVecSemilinear σ) (ϖ : K) μ
      (GeneralLinearGroup.coefficientLattice g)) :
    (g : GL n K ⧸ (GeneralLinearGroup.map (n := n)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ b
        (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i) := by
  obtain ⟨u, e, hu, he, hue⟩ := hasHodgeType_iff.mp hM
  obtain ⟨P, rfl⟩ := GeneralLinearGroup.smul_basisFun_surjective u
  obtain ⟨Q, rfl⟩ := GeneralLinearGroup.smul_basisFun_surjective e
  rw [GeneralLinearGroup.span_range_smul_basisFun_eq_coefficientLattice] at hu he
  have hPQ : b * GeneralLinearGroup.map σ P =
      Q * GeneralLinearGroup.diagonal fun i => ϖ ^ μ i :=
    GeneralLinearGroup.mul_map_eq_mul_diagonal_iff.mpr fun i => by
      simpa only [Units.val_pow_eq_pow_val] using hue i
  -- `P` represents the coset of `g`, and `P⁻¹ b σ(P) = (P⁻¹ Q) ϖ^μ`.
  refine mem_affineDeligneLusztigPoints_iff.mpr ⟨P, DoubleCoset.mem_doubleCoset.mpr
    ⟨P⁻¹ * Q, GeneralLinearGroup.coefficientLattice_eq_coefficientLattice_iff.mp
      (hu.trans he.symm), 1, one_mem _, ?_⟩,
    QuotientGroup.eq.mpr (GeneralLinearGroup.coefficientLattice_eq_coefficientLattice_iff.mp hu)⟩
  rw [MonoidHom.twistedConjugate_apply, mul_assoc, hPQ, mul_one, mul_assoc]

/-- **Hodge types and relative positions.** Let `σ` be surjective and preserve `v`. The lattice
`g O^n` has Hodge type `μ` exactly when the coset of `g` lies in the affine Deligne–Lusztig locus of
`b` and `ϖ^μ`, that is, when `g⁻¹ b σ(g)` lies in `GL_n(O) ϖ^μ GL_n(O)`. -/
theorem hasHodgeType_coefficientLattice_iff (hσ : ∀ c, v (σ c) = v c)
    (hσs : Function.Surjective σ) :
    HasHodgeType v (b.val.mulVecSemilinear σ) (ϖ : K) μ (GeneralLinearGroup.coefficientLattice g) ↔
      (g : GL n K ⧸ (GeneralLinearGroup.map (n := n)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ b
        (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i) := by
  refine ⟨HasHodgeType.mk_mem_affineDeligneLusztigPoints, fun hg => ?_⟩
  -- `σ` restricts to an automorphism of the valuation ring.
  have hbij : Function.Bijective σ := ⟨σ.injective, hσs⟩
  let τ : (AddValuation.toValuation v).integer ≃+* (AddValuation.toValuation v).integer :=
    (RingEquiv.ofBijective σ hbij).restrict _ _ fun x => by
      rw [AddValuation.mem_integer_toValuation_iff, AddValuation.mem_integer_toValuation_iff,
        RingEquiv.ofBijective_apply, hσ]
  have hτ (k : GL n (AddValuation.toValuation v).integer) :
      GeneralLinearGroup.map σ (GeneralLinearGroup.map (algebraMap _ K) k) =
        GeneralLinearGroup.map (algebraMap _ K) (GeneralLinearGroup.mapEquiv n τ k) := by
    ext i j
    -- By construction `τ` is the restriction of `σ`, so both entries are `σ (k i j)`.
    rfl
  rw [mk_mem_affineDeligneLusztigPoints_iff _ (by rintro _ ⟨k, rfl⟩; exact ⟨_, (hτ k).symm⟩)] at hg
  obtain ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, hk⟩ := DoubleCoset.mem_doubleCoset.mp hg
  -- With `σ(k₃) = k₂⁻¹`, one has `b σ(g k₃) = g k₁ ϖ^μ`.
  set k₃ := (GeneralLinearGroup.mapEquiv n τ).symm k₂⁻¹
  have hk₃ : GeneralLinearGroup.map σ (GeneralLinearGroup.map (algebraMap _ K) k₃) =
      (GeneralLinearGroup.map (algebraMap _ K) k₂)⁻¹ := by
    rw [hτ, MulEquiv.apply_symm_apply, map_inv]
  have hmul : b * GeneralLinearGroup.map σ
      (g * GeneralLinearGroup.map (algebraMap _ K) k₃) =
      g * GeneralLinearGroup.map (algebraMap _ K) k₁ *
        GeneralLinearGroup.diagonal fun i => ϖ ^ μ i := by
    rw [MonoidHom.twistedConjugate_apply] at hk
    rw [map_mul, hk₃, ← mul_assoc, mul_inv_eq_iff_eq_mul, mul_assoc g, mul_assoc g, ← hk]
    group
  refine hasHodgeType_iff.mpr
    ⟨(g * GeneralLinearGroup.map (algebraMap _ K) k₃) • Pi.basisFun K n,
      (g * GeneralLinearGroup.map (algebraMap _ K) k₁) • Pi.basisFun K n, ?_, ?_, fun i => by
      simpa only [Units.val_pow_eq_pow_val] using
        GeneralLinearGroup.mul_map_eq_mul_diagonal_iff.mp hmul i⟩
  · rw [GeneralLinearGroup.span_range_smul_basisFun_eq_coefficientLattice]
    exact GeneralLinearGroup.coefficientLattice_mul g k₃
  · rw [GeneralLinearGroup.span_range_smul_basisFun_eq_coefficientLattice]
    exact GeneralLinearGroup.coefficientLattice_mul g k₁

/-- **The determinant on the affine Deligne–Lusztig locus.** Let `σ` preserve `v`. If the locus of
`b` and `w` has a point, then `v(det b) = v(det w)`. -/
theorem valuation_det_eq_of_mem_affineDeligneLusztigPoints {w : GL n K}
    (hσ : ∀ c, v (σ c) = v c)
    (hg : (g : GL n K ⧸ (GeneralLinearGroup.map (n := n)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ b w) :
    v (b : Matrix n n K).det = v (w : Matrix n n K).det := by
  obtain ⟨P, hP, -⟩ := mem_affineDeligneLusztigPoints_iff.mp hg
  obtain ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, hk⟩ := DoubleCoset.mem_doubleCoset.mp hP
  rw [MonoidHom.twistedConjugate_apply] at hk
  -- Take `v ∘ det` in `P⁻¹ b σ(P) = k₁ w k₂`: the contributions of `P` and `σ(P)` cancel.
  have hdet := congrArg (fun A : GL n K => v (A : Matrix n n K).det) hk
  -- Matrices over `O` have determinants of valuation zero.
  have hunit (k : GL n (AddValuation.toValuation v).integer) :
      v (GeneralLinearGroup.map (algebraMap _ K) k : Matrix n n K).det = 0 := by
    rw [GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact AddValuation.isUnit_integer_toValuation_iff.mp (Matrix.isUnits_det_units k)
  simp only [Units.val_mul, det_mul, v.map_mul, hunit, zero_add, add_zero] at hdet
  have hinv : v (P⁻¹ : GL n K).val.det + v (P : Matrix n n K).det = 0 := by
    rw [← v.map_mul, ← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, v.map_one]
  have hσP : v (GeneralLinearGroup.map σ P : Matrix n n K).det = v (P : Matrix n n K).det := by
    rw [GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hσ]
  rwa [hσP, add_right_comm, hinv, zero_add] at hdet

/-- Let `σ` preserve `v`. If the locus of `b` and `ϖ^μ` has a point, then
`v(det b) = (∑ μ_i) v(ϖ)`. -/
theorem valuation_det_eq_sum_smul_of_mem_affineDeligneLusztigPoints (hσ : ∀ c, v (σ c) = v c)
    (hg : (g : GL n K ⧸ (GeneralLinearGroup.map (n := n)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ b
        (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i)) :
    v (b : Matrix n n K).det = (∑ i, μ i) • v (ϖ : K) := by
  rw [valuation_det_eq_of_mem_affineDeligneLusztigPoints hσ hg,
    GeneralLinearGroup.coe_diagonal_apply, det_diagonal, AddValuation.map_prod, Finset.sum_smul]
  simp only [Units.val_pow_eq_pow_val, v.map_pow]

end Locus

end TauCeti.ADLV
