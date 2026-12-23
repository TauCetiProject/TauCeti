/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.ExtendedSemiModule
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

* `TauCeti.ADLV.superbasicElement_mulVec`: `b σ(x)` is the superbasic Frobenius of `x`; as an
  equality of maps, `TauCeti.ADLV.mulVecSemilinear_superbasicElement`.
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
  (LinearEquiv.ofBijective (superbasicFrobenius m (RingHom.id K) (ϖ : K))
    (superbasicFrobenius_bijective Function.surjective_id ϖ.ne_zero)).toMatrixGLₛₗ
      (Pi.basisFun K (Fin h))

/-- `b σ(x)` is the superbasic Frobenius of `x`. -/
theorem superbasicElement_mulVec [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : Kˣ) (x : Fin h → K) :
    (superbasicElement m ϖ : GL (Fin h) K).val *ᵥ (σ ∘ x) = superbasicFrobenius m σ (ϖ : K) x := by
  -- By definition `b` is the matrix of the superbasic Frobenius for the identity of `K`.
  have hb := LinearEquiv.congr_fun (GeneralLinearGroup.mulVecSemilinearEquiv_toMatrixGLₛₗ _
    (LinearEquiv.ofBijective (superbasicFrobenius m (RingHom.id K) (ϖ : K))
      (superbasicFrobenius_bijective Function.surjective_id ϖ.ne_zero))) (σ ∘ x)
  rw [← superbasicElement, GeneralLinearGroup.mulVecSemilinearEquiv_apply, RingHom.coe_id,
    Function.id_comp, LinearEquiv.ofBijective_apply] at hb
  rw [hb]
  ext k
  simp

/-- The semilinear map `x ↦ b σ(x)` is the superbasic Frobenius. -/
@[simp]
theorem mulVecSemilinear_superbasicElement [NeZero h] (m : ℕ) (σ : K →+* K) (ϖ : Kˣ) :
    (superbasicElement m ϖ : GL (Fin h) K).val.mulVecSemilinear σ =
      superbasicFrobenius m σ (ϖ : K) :=
  LinearMap.ext fun x => (mulVecSemilinear_apply σ _ x).trans (superbasicElement_mulVec m σ ϖ x)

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
