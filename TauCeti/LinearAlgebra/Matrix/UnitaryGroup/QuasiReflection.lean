/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Basic
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup

/-!
# Quasi-reflections generate the unitary group of an invertible hermitian matrix

Let `K` be a field with an involution `star` that is not the identity and `A` an invertible
hermitian matrix over `K`, with form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. For a vector `v` and a unit `s`
with `s + star s = ⟨v, v⟩`, the quasi-reflection `x ↦ x - s⁻¹ ⟨v, x⟩ v` is
`Matrix.unitaryGroupOf.quasiReflection`.

Witt's theorem by quasi-reflections, proved for signed hermitian spaces in
`TauCeti.SignedHermitianSpace.exists_mem_quasiReflectionSubgroup_apply_eq` and applied here to the
hermitian space `TauCeti.SignedHermitianSpace.ofMatrix A`, says that these elements generate
`U(A)`: a subgroup of `U(A)` containing every quasi-reflection is all of `U(A)`.

## Main results

* `Matrix.unitaryGroupOf.eq_top_of_quasiReflection_mem`: a subgroup of `U(A)` containing every
  quasi-reflection is `⊤`.

## Attribution

Adapted from `New.witt_of_quasiReflection_mem` in `src/Lib/Adelic/Witt/WittTheorem.lean` of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis,
commit `bc0e48a9c6`, Apache 2.0; it descends from https://github.com/lsernau/grh-lean). Here it
is deduced from Witt's theorem for signed hermitian spaces.
-/

public section

open Matrix

namespace Matrix

namespace unitaryGroupOf

variable {K : Type*} [Field K] [StarRing K] {n : Type*} [Fintype n] [DecidableEq n]
  {A : Matrix n n K}

/-- **Quasi-reflections generate the unitary group** (Witt). Over a field whose involution is not
the identity, a subgroup of the unitary group of an invertible hermitian matrix `A` that contains
every quasi-reflection is the whole unitary group. -/
theorem eq_top_of_quasiReflection_mem (hσ : ∃ z : K, star z ≠ z) (hA : A.IsHermitian)
    (hAu : IsUnit A) {G : Subgroup (unitaryGroupOf A)}
    (hG : ∀ v s hs, quasiReflection hA v s hs ∈ G) : G = ⊤ := by
  let H := TauCeti.SignedHermitianSpace.ofMatrix A hA hAu
  -- Matrices act on `n → K` as linear equivalences.
  let φ : unitaryGroupOf A →* ((n → K) ≃ₗ[K] (n → K)) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (n → K)).toMonoidHom.comp
      (GeneralLinearGroup.toLin.toMonoidHom.comp (unitaryGroupOf A).subtype)
  have hφ (g : unitaryGroupOf A) (x : n → K) :
      φ g x = ((g : GL n K) : Matrix n n K) *ᵥ x := by
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv, GeneralLinearGroup.toLin_apply,
      Matrix.mulVecLin_apply, Subgroup.coe_subtype]
  have hφinj : Function.Injective φ :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (n → K)).injective.comp
      (GeneralLinearGroup.toLin.injective.comp Subtype.val_injective)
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

end unitaryGroupOf

end Matrix
