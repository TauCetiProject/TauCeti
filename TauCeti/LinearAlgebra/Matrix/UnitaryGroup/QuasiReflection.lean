/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Quasi-reflections generate the unitary group of an invertible hermitian matrix

Let `R` be a commutative ring with an involution `star` and `A` a left-separating hermitian matrix
over `R`, with form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. The unitary group `U(A)` is the isometry group of
the hermitian space `TauCeti.SignedHermitianSpace.ofMatrix A`, an element `g` acting on `n → R` by
`x ↦ g *ᵥ x` (`Matrix.unitaryGroupOf.equivIsometryGroup`).

Now let `K` be a field whose involution is not the identity and `A` invertible. For a vector `v`
and a unit `s` with `s + star s = ⟨v, v⟩`, the quasi-reflection `x ↦ x - s⁻¹ ⟨v, x⟩ v` is
`Matrix.unitaryGroupOf.quasiReflection`. Witt's theorem by quasi-reflections, proved for signed
hermitian spaces in `TauCeti.SignedHermitianSpace.exists_mem_quasiReflectionSubgroup_apply_eq` and
transported along this isomorphism, says that these elements generate `U(A)`: a subgroup of `U(A)`
containing every quasi-reflection is all of `U(A)`.

## Main definitions

* `Matrix.unitaryGroupOf.equivIsometryGroup`: the isomorphism of `U(A)` with the isometry group
  of `TauCeti.SignedHermitianSpace.ofMatrix A`.

## Main results

* `Matrix.unitaryGroupOf.equivIsometryGroup_apply`: the isometry of `g ∈ U(A)` is `x ↦ g *ᵥ x`.
* `Matrix.unitaryGroupOf.eq_top_of_quasiReflection_mem`: a subgroup of `U(A)` containing every
  quasi-reflection is `⊤`.

## Attribution

Adapted from `New.witt_of_quasiReflection_mem` in `src/Lib/Adelic/Witt/WittTheorem.lean` of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis,
commit `bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean), whose proof
lets matrices act on `n → K` and applies Witt's theorem for signed hermitian spaces. Here that
action is the isomorphism `equivIsometryGroup`, stated over a commutative ring.
-/

public section

open Matrix

namespace Matrix

namespace unitaryGroupOf

section CommRing

variable {R : Type*} [CommRing R] [StarRing R] {n : Type*} [Fintype n] [DecidableEq n]
  {A : Matrix n n R}

omit [StarRing R] in
/-- The matrix of a linear automorphism `e` of `n → R` in the standard basis sends `x` to `e x`. -/
private theorem val_toGL_basisFun_mulVec (e : (n → R) ≃ₗ[R] (n → R)) (x : n → R) :
    (((Pi.basisFun R n).toGL e : GL n R) : Matrix n n R) *ᵥ x = e x := by
  rw [Module.Basis.coe_toGL, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_mulVec,
    LinearEquiv.coe_toLinearMap]

/-- **The unitary group of a hermitian matrix is the isometry group of its form.** For a
left-separating hermitian matrix `A`, `unitaryGroupOf A` is isomorphic to the isometry group of
`TauCeti.SignedHermitianSpace.ofMatrix A`, an element `g` acting on `n → R` by `x ↦ g *ᵥ x`
(`equivIsometryGroup_apply`). It is the restriction of the inverse of `Module.Basis.toGL` for the
standard basis. -/
noncomputable def equivIsometryGroup (hA : A.IsHermitian) (hSep : A.SeparatingLeft) :
    unitaryGroupOf A ≃* (TauCeti.SignedHermitianSpace.ofMatrix A hA hSep).form.isometryGroup :=
  ((Pi.basisFun R n).toGL.symm.subgroupMap (unitaryGroupOf A)).trans <|
    MulEquiv.subgroupCongr <| Subgroup.ext fun e ↦ by
      -- `e` is the image of its matrix, which lies in `U(A)` when `e` preserves the form.
      refine (Subgroup.mem_map_equiv (f := (Pi.basisFun R n).toGL.symm)).trans ?_
      rw [MulEquiv.symm_symm, mem_unitaryGroupOf_iff_forall_dotProduct,
        LinearMap.mem_isometryGroup_iff]
      simp only [val_toGL_basisFun_mulVec, TauCeti.SignedHermitianSpace.ofMatrix_form_apply]

/-- The isometry of `ofMatrix A` given by `g ∈ unitaryGroupOf A` is `x ↦ g *ᵥ x`. -/
@[simp]
theorem equivIsometryGroup_apply (hA : A.IsHermitian) (hSep : A.SeparatingLeft)
    (g : unitaryGroupOf A) (x : n → R) :
    ((equivIsometryGroup hA hSep g : (n → R) ≃ₗ[R] (n → R))) x =
      ((g : GL n R) : Matrix n n R) *ᵥ x := by
  rw [equivIsometryGroup, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.coe_subgroupMap_apply, ← val_toGL_basisFun_mulVec, MulEquiv.apply_symm_apply]

end CommRing

section Field

variable {K : Type*} [Field K] [StarRing K] {n : Type*} [Fintype n] [DecidableEq n]
  {A : Matrix n n K}

/-- **Quasi-reflections generate the unitary group** (Witt). Over a field whose involution is not
the identity, a subgroup of the unitary group of an invertible hermitian matrix `A` that contains
every quasi-reflection is the whole unitary group. -/
theorem eq_top_of_quasiReflection_mem (hσ : ∃ z : K, star z ≠ z) (hA : A.IsHermitian)
    (hAu : IsUnit A) {G : Subgroup (unitaryGroupOf A)}
    (hG : ∀ v s hs, quasiReflection hA v s hs ∈ G) : G = ⊤ := by
  have hSep : A.SeparatingLeft :=
    (Nondegenerate.of_det_ne_zero ((isUnit_iff_isUnit_det A).mp hAu).ne_zero).separatingLeft
  let H := TauCeti.SignedHermitianSpace.ofMatrix A hA hSep
  -- `U(A)` acts on `n → K` through the isometry group of `H`.
  let φ : unitaryGroupOf A →* ((n → K) ≃ₗ[K] (n → K)) :=
    H.form.isometryGroup.subtype.comp (equivIsometryGroup hA hSep).toMonoidHom
  have hφ (g : unitaryGroupOf A) (x : n → K) : φ g x = ((g : GL n K) : Matrix n n K) *ᵥ x := by
    simp only [φ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
      equivIsometryGroup_apply]
  have hφinj : Function.Injective φ := fun g g' h ↦
    unitaryGroupOf.ext (Matrix.mulVec_injective (funext fun x ↦ by rw [← hφ, ← hφ, h]))
  -- Every product of quasi-reflections of `H` is the image of an element of `G`.
  have hle : H.quasiReflectionSubgroup ≤ G.map φ :=
    H.quasiReflectionSubgroup_le_iff.2 fun v s hs ↦ by
      have hs' : (s : K) + star (s : K) = star v ⬝ᵥ A *ᵥ v := by
        simpa [H, starRingEnd_apply] using hs
      refine Subgroup.mem_map.2 ⟨quasiReflection hA v s hs', hG v s hs',
        LinearEquiv.ext fun x ↦ ?_⟩
      rw [hφ, quasiReflection_mulVec, TauCeti.SignedHermitianSpace.quasiReflection_apply,
        Units.val_inv_eq_inv_val]
      simp only [H, TauCeti.SignedHermitianSpace.ofMatrix_form_apply]
  refine eq_top_iff.2 fun γ _ ↦ ?_
  -- Witt's theorem for the standard basis and the columns of `γ`.
  obtain ⟨q, hq, hqγ⟩ := H.exists_mem_quasiReflectionSubgroup_apply_eq
    (by simpa [starRingEnd_apply] using hσ) (x := Pi.basisFun K n)
    (y := fun i ↦ φ γ (Pi.basisFun K n i)) (Pi.basisFun K n).linearIndependent
    ((Pi.basisFun K n).linearIndependent.map' (φ γ).toLinearMap (φ γ).ker) fun i j ↦ by
      simp only [H, TauCeti.SignedHermitianSpace.ofMatrix_form_apply, hφ]
      exact (mem_unitaryGroupOf_iff_forall_dotProduct.mp γ.property _ _).symm
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 (hle hq)
  -- `φ g` and `φ γ` agree on the standard basis, so `g = γ`.
  rwa [hφinj ((Pi.basisFun K n).ext' hqγ)] at hg

end Field

end unitaryGroupOf

end Matrix
