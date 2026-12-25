/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.ExtendedSemiModule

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

* `TauCeti.ADLV.superbasicElement_mulVec`: `b σ(x)` is the superbasic Frobenius of `x`; as an
  equality of maps, `TauCeti.ADLV.mulVecSemilinear_superbasicElement`.
* `TauCeti.ADLV.superbasicElement_add`: the superbasic elements form a commuting family,
  `b_{m+n} = b_m b_n`; and `TauCeti.ADLV.superbasicElement_mul_eq_scalar`: `b_{n h}` is the
  scalar `ϖ ^ n`.
* `TauCeti.ADLV.map_superbasicElement`: `σ(b_n) = b_n` when `σ` fixes `ϖ`.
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

/-- The *superbasic element* `b` of `GL_h(K)` of slope `m / h` ([Vie06, §2]): `b e_i = e_{i+m}`,
where `e_{i+h} = ϖ e_i`. -/
noncomputable def superbasicElement [NeZero h] (m : ℕ) (ϖ : Kˣ) : GL (Fin h) K :=
  (Pi.basisFun K (Fin h)).toGL
    (LinearEquiv.ofBijective (superbasicFrobenius m (RingHom.id K) (ϖ : K))
      (superbasicFrobenius_bijective Function.surjective_id ϖ.ne_zero))

/-- `b σ(x)` is the superbasic Frobenius of `x`. -/
theorem superbasicElement_mulVec [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : Kˣ) (x : Fin h → K) :
    (superbasicElement m ϖ : GL (Fin h) K).val *ᵥ (σ ∘ x) = superbasicFrobenius m σ (ϖ : K) x := by
  rw [superbasicElement, Module.Basis.val_toGL_basisFun_mulVec, LinearEquiv.ofBijective_apply]
  ext k
  simp

/-- The semilinear map `x ↦ b σ(x)` is the superbasic Frobenius. -/
@[simp]
theorem mulVecSemilinear_superbasicElement [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : Kˣ) :
    (superbasicElement m ϖ : GL (Fin h) K).val.mulVecSemilinear σ =
      superbasicFrobenius m σ (ϖ : K) :=
  LinearMap.ext fun x => (mulVecSemilinear_apply σ _ x).trans (superbasicElement_mulVec m σ ϖ x)

/-- The superbasic element `b_n` acts on column vectors as the linear superbasic map of slope
`n / h`. -/
@[simp]
theorem mulVecLin_superbasicElement [NeZero h] (n : ℕ) (ϖ : Kˣ) :
    (superbasicElement (h := h) n ϖ : GL (Fin h) K).val.mulVecLin =
      superbasicFrobenius n (RingHom.id K) (ϖ : K) :=
  LinearMap.ext fun x => by simpa using superbasicElement_mulVec n (RingHom.id K) ϖ x

/-- The superbasic elements form a commuting family: `b_{m+n} = b_m b_n`. -/
theorem superbasicElement_add [NeZero h] (m n : ℕ) (ϖ : Kˣ) :
    superbasicElement (h := h) (m + n) ϖ = superbasicElement m ϖ * superbasicElement n ϖ := by
  refine Units.ext (Matrix.ext_iff_mulVec.mpr fun x => ?_)
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply,
    ← Matrix.mulVecLin_apply, mulVecLin_superbasicElement, mulVecLin_superbasicElement,
    mulVecLin_superbasicElement, superbasicFrobenius_id_superbasicFrobenius]

/-- The superbasic elements commute. -/
theorem superbasicElement_mul_comm [NeZero h] (m n : ℕ) (ϖ : Kˣ) :
    superbasicElement (h := h) m ϖ * superbasicElement n ϖ =
      superbasicElement n ϖ * superbasicElement m ϖ := by
  rw [← superbasicElement_add, ← superbasicElement_add, add_comm]

/-- A ring endomorphism `σ` fixing `ϖ` fixes the superbasic element `b_n`. -/
@[simp]
theorem map_superbasicElement [NeZero h] {σ : K →+* K} {ϖ : Kˣ} (hfix : σ ϖ = ϖ) (n : ℕ) :
    GeneralLinearGroup.map σ (superbasicElement (h := h) n ϖ) = superbasicElement n ϖ := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  -- The entry `(i, j)` of `b_n` is the coordinate `i` of `b_n e_j`.
  have he (k : Fin h) : (superbasicElement n ϖ : GL (Fin h) K).val k j =
      superbasicFrobenius n (RingHom.id K) (ϖ : K) (Pi.single j 1) k := by
    rw [← mulVecLin_superbasicElement, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Matrix.col_apply]
  have hσ : σ ((superbasicElement n ϖ : GL (Fin h) K).val i j) =
      (superbasicElement n ϖ : GL (Fin h) K).val i j := by
    rw [he]
    simp [hfix, Pi.single_apply, apply_ite σ]
  exact (GeneralLinearGroup.map_apply σ i j _).trans hσ

/-- The superbasic element of slope `0` is the identity. -/
@[simp]
theorem superbasicElement_zero [NeZero h] (ϖ : Kˣ) : superbasicElement (h := h) 0 ϖ = 1 := by
  refine Units.ext (Matrix.ext_iff_mulVec.mpr fun x => ?_)
  rw [Units.val_one, Matrix.one_mulVec, ← Matrix.mulVecLin_apply, mulVecLin_superbasicElement,
    superbasicFrobenius_zero, RingHom.coe_id, Function.id_comp]

/-- The powers of a superbasic element are superbasic: `b_n ^ k = b_{n k}`. -/
@[simp]
theorem superbasicElement_pow [NeZero h] (n k : ℕ) (ϖ : Kˣ) :
    superbasicElement (h := h) n ϖ ^ k = superbasicElement (n * k) ϖ := by
  induction k with
  | zero => rw [pow_zero, mul_zero, superbasicElement_zero]
  | succ k ih => rw [pow_succ, ih, ← superbasicElement_add, mul_add_one]

/-- The superbasic element of slope `n h / h` is the scalar `ϖ ^ n`. In particular
`b_n ^ h = ϖ ^ n`. -/
theorem superbasicElement_mul_eq_scalar [NeZero h] (n : ℕ) (ϖ : Kˣ) :
    superbasicElement (h := h) (n * h) ϖ = GeneralLinearGroup.scalar (Fin h) (ϖ ^ n) := by
  refine Units.ext (Matrix.ext_iff_mulVec.mpr fun x => ?_)
  rw [← Matrix.mulVecLin_apply, mulVecLin_superbasicElement, ← zero_add (n * h),
    superbasicFrobenius_add_mul, superbasicFrobenius_zero, RingHom.coe_id, Function.id_comp]
  ext k
  simp [Matrix.scalar_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal]

/-! ### Points of the locus -/

variable [NeZero h] {v : AddValuation K (WithTop ℤ)} {m : ℕ} {σ : K →+* K} {ϖ : Kˣ}
  {μ : Fin h → ℕ}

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
  rw [mulVecSemilinear_superbasicElement] at hM
  have hA : IsNormalizedSemiModule m h (leadingIndices v ((GeneralLinearGroup.coefficientLattice g :
      Submodule (AddValuation.toValuation v).integer (Fin h → K)) : Set (Fin h → K))) := by
    have hof := GeneralLinearGroup.det_of_smul_basisFun g
    rw [← GeneralLinearGroup.span_range_smul_basisFun_eq_coefficientLattice] at hM ⊢
    refine (isNormalizedSemiModule_leadingIndices_span_iff hσ hϖ ?_
      fun _ hx => hM.apply_mem hσ (zero_le_one.trans_eq hϖ.symm) hx).mpr (hof ▸ hdet)
    rw [hof]
    exact v.ne_top_iff.mp (hdet.trans_ne WithTop.zero_ne_top)
  exact ⟨hM.extendedSemiModule hσ hσs hϖ hA, ⟨hM.extendedSemiModule_A hσ hσs hϖ hA,
    hM.extendedSemiModule_φ hσ hσs hϖ hA⟩, fun E hE => ExtendedSemiModule.ext
      (hE.2.trans (hM.extendedSemiModule_φ hσ hσs hϖ hA).symm)⟩

end TauCeti.ADLV
