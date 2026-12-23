/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.HodgeType
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semilinear
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Points of the superbasic affine Deligne–Lusztig locus and extended semi-modules

Let `K` be a field with an additive valuation `v : K → ℤ ∪ {∞}`, valuation ring `O` and an element
`ϖ` of valuation `1`, and let `σ` be an automorphism of `K` preserving `v`. The superbasic element
`b = TauCeti.ADLV.superbasicElement m ϖ` of `GL_h(K)` sends `e_i` to `e_{i+m}`, where
`e_{i+h} = ϖ e_i`, so that `x ↦ b σ(x)` is `TauCeti.ADLV.superbasicFrobenius m σ ϖ`.

A coset `g GL_h(O)` is the lattice `M = g O^h`. The lattice `M` has Hodge type `μ` exactly when
`g⁻¹ b σ(g)` lies in the double coset `GL_h(O) ϖ^μ GL_h(O)`, that is, when the coset lies in the
affine Deligne–Lusztig locus `TauCeti.ADLV.affineDeligneLusztigPoints` of `b` and `ϖ^μ`
(`TauCeti.ADLV.hasHodgeType_coefficientLattice_iff`). So a point of the locus with `v(det g) = 0`
has an extended semi-module `(A(M), φ_M)` for `μ`
(`TauCeti.ADLV.existsUnique_extendedSemiModule_of_mem`), and by
`TauCeti.finite_extendedSemiModule` only finitely many occur for `m` coprime to `h`.

## Main definitions

* `TauCeti.ADLV.superbasicElement m ϖ`: the superbasic element of `GL_h(K)`.

## Main results

* `TauCeti.ADLV.superbasicElement_mulVec`: `b σ(x)` is the superbasic Frobenius of `x`.
* `TauCeti.ADLV.HasHodgeType.mk_mem_affineDeligneLusztigPoints` and
  `TauCeti.ADLV.hasHodgeType_coefficientLattice_iff`: the lattices of Hodge type `μ` are
  those in the locus of `ϖ^μ`.
* `TauCeti.ADLV.existsUnique_extendedSemiModule_of_mem`: the extended semi-module of a point of
  the determinant-zero component.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §2 and §4.
-/

public section

namespace TauCeti.ADLV

open Matrix
open scoped MatrixGroups

variable {K : Type*} [Field K] {h : ℕ}

/-! ### The superbasic element -/

/-- For `σ = id`, the superbasic Frobenius is a linear automorphism. -/
private theorem superbasicFrobenius_id_bijective [NeZero h] (m : ℕ) (ϖ : Kˣ) :
    Function.Bijective (superbasicFrobenius (h := h) m (RingHom.id K) (ϖ : K)) :=
  have hsurj := superbasicFrobenius_surjective Function.surjective_id ϖ.ne_zero
  ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- The *superbasic element* `b` of `GL_h(K)` of slope `m / h` ([Vie06, §2]): `b e_i = e_{i+m}`,
where `e_{i+h} = ϖ e_i`. -/
noncomputable def superbasicElement [NeZero h] (m : ℕ) (ϖ : Kˣ) : GL (Fin h) K :=
  (LinearEquiv.ofBijective (superbasicFrobenius m (RingHom.id K) (ϖ : K))
    (superbasicFrobenius_id_bijective m ϖ)).toMatrixGLₛₗ (Pi.basisFun K (Fin h))

/-- `b σ(x)` is the superbasic Frobenius of `x`. -/
theorem superbasicElement_mulVec [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : Kˣ) (x : Fin h → K) :
    (superbasicElement m ϖ : GL (Fin h) K).val *ᵥ (σ ∘ x) = superbasicFrobenius m σ (ϖ : K) x := by
  refine (LinearEquiv.toMatrixGLₛₗ_mulVec_repr (LinearEquiv.ofBijective _
    (superbasicFrobenius_id_bijective m ϖ)) (Pi.basisFun K (Fin h)) (σ ∘ x)).trans ?_
  ext k
  simp

/-! ### Lattices of cosets -/

variable [NeZero h] {v : AddValuation K (WithTop ℤ)} {m : ℕ} {σ : K →+* K} {ϖ : Kˣ}
  {μ : Fin h → ℕ}

/-- The columns of `b σ(P) = Q ϖ^μ`: the superbasic Frobenius takes the `i`-th column of `P` to
`ϖ ^ μ i` times the `i`-th column of `Q`. -/
private theorem superbasicElement_mul_map_eq_iff {P Q : GL (Fin h) K} :
    superbasicElement m ϖ * GeneralLinearGroup.map σ P =
        Q * GeneralLinearGroup.diagonal (fun i => ϖ ^ μ i) ↔
      ∀ i, superbasicFrobenius m σ (ϖ : K) ((P • Pi.basisFun K (Fin h)) i) =
        (ϖ : K) ^ μ i • (Q • Pi.basisFun K (Fin h)) i := by
  rw [← Units.val_inj, ← col_inj, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Units.val_mul, col_mul_eq_mulVec_col, GeneralLinearGroup.val_map_apply, col_map,
    superbasicElement_mulVec, Units.val_mul _ (GeneralLinearGroup.diagonal _),
    col_mul_eq_mulVec_col, GeneralLinearGroup.coe_diagonal_apply, col_diagonal, mulVec_single,
    op_smul_eq_smul, GeneralLinearGroup.coe_smul_basisFun, GeneralLinearGroup.coe_smul_basisFun,
    Units.val_pow_eq_pow_val]

/-- If the lattice `g O^h` has Hodge type `μ`, then the coset of `g` lies in the affine
Deligne–Lusztig locus of the superbasic element `b` and `ϖ^μ`. Nothing is assumed on `σ` or `ϖ`. -/
theorem HasHodgeType.mk_mem_affineDeligneLusztigPoints {g : GL (Fin h) K}
    (hM : HasHodgeType v m σ (ϖ : K) μ (GeneralLinearGroup.coefficientLattice g)) :
    (g : GL (Fin h) K ⧸ (GeneralLinearGroup.map (n := Fin h)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ (superbasicElement m ϖ)
        (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i) := by
  obtain ⟨u, e, hu, he, hue⟩ := hasHodgeType_iff.mp hM
  obtain ⟨P, rfl⟩ := GeneralLinearGroup.smul_basisFun_surjective u
  obtain ⟨Q, rfl⟩ := GeneralLinearGroup.smul_basisFun_surjective e
  rw [GeneralLinearGroup.span_range_smul_basisFun_eq_coefficientLattice] at hu he
  -- `P` represents the coset of `g`, and `P⁻¹ b σ(P) = (P⁻¹ Q) ϖ^μ`.
  refine mem_affineDeligneLusztigPoints_iff.mpr ⟨P, DoubleCoset.mem_doubleCoset.mpr
    ⟨P⁻¹ * Q, GeneralLinearGroup.coefficientLattice_eq_coefficientLattice_iff.mp
      (hu.trans he.symm), 1, one_mem _, ?_⟩,
    QuotientGroup.eq.mpr (GeneralLinearGroup.coefficientLattice_eq_coefficientLattice_iff.mp hu)⟩
  rw [MonoidHom.twistedConjugate_apply, mul_assoc, superbasicElement_mul_map_eq_iff.mpr hue,
    mul_one, mul_assoc]

/-- **Hodge types and relative positions.** Let `σ` be surjective and preserve `v`. The lattice
`g O^h` has Hodge type `μ` exactly when the coset of `g` lies in the affine Deligne–Lusztig locus of
the superbasic element `b` and `ϖ^μ`, that is, when `g⁻¹ b σ(g)` lies in `GL_h(O) ϖ^μ GL_h(O)`. -/
theorem hasHodgeType_coefficientLattice_iff (hσ : ∀ c, v (σ c) = v c) (hσs : Function.Surjective σ)
    {g : GL (Fin h) K} :
    HasHodgeType v m σ (ϖ : K) μ (GeneralLinearGroup.coefficientLattice g) ↔
      (g : GL (Fin h) K ⧸ (GeneralLinearGroup.map (n := Fin h)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ (superbasicElement m ϖ)
        (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i) := by
  refine ⟨HasHodgeType.mk_mem_affineDeligneLusztigPoints, fun hg => ?_⟩
  -- `σ` restricts to an automorphism of the valuation ring.
  have hbij : Function.Bijective σ := ⟨σ.injective, hσs⟩
  let τ : (AddValuation.toValuation v).integer ≃+* (AddValuation.toValuation v).integer :=
    (RingEquiv.ofBijective σ hbij).restrict _ _ fun x => by
      rw [AddValuation.mem_integer_toValuation_iff, AddValuation.mem_integer_toValuation_iff,
        RingEquiv.ofBijective_apply, hσ]
  have hτ (k : GL (Fin h) (AddValuation.toValuation v).integer) :
      GeneralLinearGroup.map σ (GeneralLinearGroup.map (algebraMap _ K) k) =
        GeneralLinearGroup.map (algebraMap _ K) (GeneralLinearGroup.mapEquiv (Fin h) τ k) := by
    ext i j
    -- By construction `τ` is the restriction of `σ`, so both entries are `σ (k i j)`.
    rfl
  rw [mk_mem_affineDeligneLusztigPoints_iff _ (by rintro _ ⟨k, rfl⟩; exact ⟨_, (hτ k).symm⟩)] at hg
  obtain ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, hk⟩ := DoubleCoset.mem_doubleCoset.mp hg
  -- With `σ(k₃) = k₂⁻¹`, one has `b σ(g k₃) = g k₁ ϖ^μ`.
  set k₃ := (GeneralLinearGroup.mapEquiv (Fin h) τ).symm k₂⁻¹
  have hk₃ : GeneralLinearGroup.map σ (GeneralLinearGroup.map (algebraMap _ K) k₃) =
      (GeneralLinearGroup.map (algebraMap _ K) k₂)⁻¹ := by
    rw [hτ, MulEquiv.apply_symm_apply, map_inv]
  have hmul : superbasicElement m ϖ * GeneralLinearGroup.map σ
      (g * GeneralLinearGroup.map (algebraMap _ K) k₃) =
      g * GeneralLinearGroup.map (algebraMap _ K) k₁ *
        GeneralLinearGroup.diagonal fun i => ϖ ^ μ i := by
    rw [MonoidHom.twistedConjugate_apply] at hk
    rw [map_mul, hk₃, ← mul_assoc, mul_inv_eq_iff_eq_mul, mul_assoc g, mul_assoc g, ← hk]
    group
  refine hasHodgeType_iff.mpr
    ⟨(g * GeneralLinearGroup.map (algebraMap _ K) k₃) • Pi.basisFun K (Fin h),
      (g * GeneralLinearGroup.map (algebraMap _ K) k₁) • Pi.basisFun K (Fin h), ?_, ?_,
      superbasicElement_mul_map_eq_iff.mp hmul⟩
  · rw [GeneralLinearGroup.span_range_smul_basisFun_eq_coefficientLattice]
    exact GeneralLinearGroup.coefficientLattice_mul g k₃
  · rw [GeneralLinearGroup.span_range_smul_basisFun_eq_coefficientLattice]
    exact GeneralLinearGroup.coefficientLattice_mul g k₁

/-- **The extended semi-module of a point of the superbasic locus** ([Vie06, §4]). Let `σ` be
surjective and preserve `v`, and let `v(ϖ) = 1`. Let the coset of `g` lie in the affine
Deligne–Lusztig locus of the superbasic element `b` and `ϖ^μ`, and in the determinant-zero component
`v(det g) = 0`. Then there is a unique extended semi-module for `μ` whose semi-module is the set of
leading indices of `M = g O^h` and whose function is `φ_M`. -/
theorem existsUnique_extendedSemiModule_of_mem (hσ : ∀ c, v (σ c) = v c)
    (hσs : Function.Surjective σ) (hϖ : v ϖ = 1) {g : GL (Fin h) K}
    (hdet : v (g : Matrix (Fin h) (Fin h) K).det = 0)
    (hg : (g : GL (Fin h) K ⧸ (GeneralLinearGroup.map (n := Fin h)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ (superbasicElement m ϖ)
        (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i)) :
    letI M : Submodule (AddValuation.toValuation v).integer (Fin h → K) :=
      GeneralLinearGroup.coefficientLattice g
    ∃! E : ExtendedSemiModule m h μ, E.A = leadingIndices v (M : Set (Fin h → K)) ∧
      E.φ = frobeniusDivisibility v m σ (ϖ : K) M := by
  have hM := (hasHodgeType_coefficientLattice_iff hσ hσs).mpr hg
  have hA : IsNormalizedSemiModule m h (leadingIndices v ((GeneralLinearGroup.coefficientLattice g :
      Submodule (AddValuation.toValuation v).integer (Fin h → K)) : Set (Fin h → K))) := by
    have hof := GeneralLinearGroup.det_of_smul_basisFun g
    rw [← GeneralLinearGroup.span_range_smul_basisFun_eq_coefficientLattice] at hM ⊢
    refine (isNormalizedSemiModule_leadingIndices_span_iff hσ hϖ ?_
      fun _ hx => hM.superbasicFrobenius_mem hσ hϖ hx).mpr (hof ▸ hdet)
    rw [hof]
    exact v.ne_top_iff.mp (hdet.trans_ne WithTop.zero_ne_top)
  exact ⟨hM.extendedSemiModule hσ hσs hϖ hA, ⟨hM.extendedSemiModule_A hσ hσs hϖ hA,
    hM.extendedSemiModule_φ hσ hσs hϖ hA⟩, fun E hE => ExtendedSemiModule.ext
      (hE.2.trans (hM.extendedSemiModule_φ hσ hσs hϖ hA).symm)⟩

end TauCeti.ADLV
