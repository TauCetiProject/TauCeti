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

A coset `g GL_h(O)` is the lattice `M = g O^h`. When `g⁻¹ b σ(g)` lies in the double coset
`GL_h(O) ϖ^μ GL_h(O)`, that is, when the coset lies in the affine Deligne–Lusztig locus
`TauCeti.ADLV.affineDeligneLusztigPoints` of `b` and `ϖ^μ`, the lattice `M` has Hodge type `μ`
(`TauCeti.ADLV.hasHodgeType_coefficientLattice`). So a point of the locus with `v(det g) = 0` has an
extended semi-module `(A(M), φ_M)` for `μ`
(`TauCeti.ADLV.existsUnique_extendedSemiModule_of_mem`), and by
`TauCeti.finite_extendedSemiModule` only finitely many occur for `m` coprime to `h`.

## Main definitions

* `TauCeti.ADLV.superbasicElement m ϖ`: the superbasic element of `GL_h(K)`.

## Main results

* `TauCeti.ADLV.superbasicElement_mulVec`: `b σ(x)` is the superbasic Frobenius of `x`.
* `TauCeti.ADLV.hasHodgeType_coefficientLattice`: lattices in the locus of `ϖ^μ` have Hodge type
  `μ`.
* `TauCeti.ADLV.existsUnique_extendedSemiModule_of_mem`: the extended semi-module of a point of
  the determinant-zero component.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, §2 and §4.
-/

public section

namespace TauCeti.ADLV

open Matrix Module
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

variable {v : AddValuation K (WithTop ℤ)}

/-- The columns of an invertible matrix, as a basis. -/
private noncomputable def colBasis (g : GL (Fin h) K) : Basis (Fin h) K (Fin h → K) :=
  (Pi.basisFun K (Fin h)).map (GeneralLinearGroup.mulVecSemilinearEquiv (RingHom.id K) g)

private theorem colBasis_apply (g : GL (Fin h) K) (i : Fin h) :
    colBasis g i = (g : Matrix (Fin h) (Fin h) K).col i := by
  simp [colBasis]

/-- The lattice `g O^h` is spanned by the columns of `g`. -/
private theorem span_range_colBasis (g : GL (Fin h) K) :
    Submodule.span (AddValuation.toValuation v).integer (Set.range (colBasis g)) =
      GeneralLinearGroup.coefficientLattice g := by
  rw [show ⇑(colBasis g) = g.val.col from funext (colBasis_apply g),
    GeneralLinearGroup.span_range_col_eq_coefficientLattice]

variable [NeZero h] {m : ℕ} {σ : K →+* K} {ϖ : Kˣ} {μ : Fin h → ℕ}

/-- **Hodge types and relative positions.** If the coset of `g` lies in the affine Deligne–Lusztig
locus of the superbasic element `b` and `ϖ^μ`, that is, if `g⁻¹ b σ(g)` lies in
`GL_h(O) ϖ^μ GL_h(O)`, then the lattice `g O^h` has Hodge type `μ`. -/
theorem hasHodgeType_coefficientLattice (hσ : ∀ c, v (σ c) = v c) (hσs : Function.Surjective σ)
    {g : GL (Fin h) K}
    (hg : (g : GL (Fin h) K ⧸ (GeneralLinearGroup.map (n := Fin h)
        (algebraMap (AddValuation.toValuation v).integer K)).range) ∈
      affineDeligneLusztigPoints (GeneralLinearGroup.map σ) _ (superbasicElement m ϖ)
        (GeneralLinearGroup.diagonal fun i => ϖ ^ μ i)) :
    HasHodgeType v m σ (ϖ : K) μ (GeneralLinearGroup.coefficientLattice g) := by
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
  refine hasHodgeType_iff.mpr ⟨colBasis (g * GeneralLinearGroup.map (algebraMap _ K) k₃),
    colBasis (g * GeneralLinearGroup.map (algebraMap _ K) k₁), ?_, ?_, fun i => ?_⟩
  · rw [span_range_colBasis]
    exact GeneralLinearGroup.coefficientLattice_mul g k₃
  · rw [span_range_colBasis]
    exact GeneralLinearGroup.coefficientLattice_mul g k₁
  · -- Compare the `i`-th columns of the two sides of `hmul`.
    ext j
    have := congrArg (fun A : GL (Fin h) K => A.val j i) hmul
    simp only [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, Matrix.mul_diagonal] at this
    rw [← superbasicElement_mulVec, colBasis_apply, colBasis_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

/-- **The extended semi-module of a point of the superbasic locus** ([Vie06, §4]). Let the coset of
`g` lie in the affine Deligne–Lusztig locus of the superbasic element `b` and `ϖ^μ`, and in the
determinant-zero component `v(det g) = 0`. Then there is a unique extended semi-module for `μ` whose
semi-module is the set of leading indices of `M = g O^h` and whose function is `φ_M`. -/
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
  have hM := hasHodgeType_coefficientLattice hσ hσs hg
  have hA : IsNormalizedSemiModule m h (leadingIndices v ((GeneralLinearGroup.coefficientLattice g :
      Submodule (AddValuation.toValuation v).integer (Fin h → K)) : Set (Fin h → K))) := by
    have hof : (Matrix.of (colBasis g)).det = (g : Matrix (Fin h) (Fin h) K).det := by
      rw [← Matrix.det_transpose]
      congr 1
      ext i j
      simp [colBasis_apply]
    rw [← span_range_colBasis] at hM ⊢
    refine (isNormalizedSemiModule_leadingIndices_span_iff hσ hϖ ?_
      fun _ hx => hM.superbasicFrobenius_mem hσ hϖ hx).mpr (hof ▸ hdet)
    rw [hof]
    exact v.ne_top_iff.mp (hdet.trans_ne WithTop.zero_ne_top)
  exact ⟨hM.extendedSemiModule hσ hσs hϖ hA, ⟨hM.extendedSemiModule_A hσ hσs hϖ hA,
    hM.extendedSemiModule_φ hσ hσs hϖ hA⟩, fun E hE => ExtendedSemiModule.ext
      (hE.2.trans (hM.extendedSemiModule_φ hσ hσs hϖ hA).symm)⟩

end TauCeti.ADLV
