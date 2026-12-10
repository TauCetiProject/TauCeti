/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.UnitaryTransvection
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Basic
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.Algebra.Star.Pi

/-!
# Quasi-reflections generate the unitary group of an invertible hermitian matrix

Let `K` be a field with an involution `star` that is not the identity and `A` an invertible
hermitian matrix over `K`, with form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. For a vector `v` and a unit `s`
with `s + star s = ⟨v, v⟩`, the **quasi-reflection** `x ↦ x - s⁻¹ ⟨v, x⟩ v` is the admissible
transvection `Matrix.unitaryGroupOf.unitaryTransvection` along `v` with parameter `-s⁻¹`.

Witt's theorem by quasi-reflections, proved for signed hermitian spaces in
`TauCeti.SignedHermitianSpace.exists_mem_quasiReflectionSubgroup_apply_eq`, says that these
elements generate `U(A)`: a subgroup of `U(A)` containing every quasi-reflection is all of `U(A)`.

## Main definitions

* `TauCeti.SignedHermitianSpace.ofMatrix`: the hermitian space `(K^n, ⟨ , ⟩)` of an invertible
  hermitian matrix.
* `Matrix.unitaryGroupOf.quasiReflection`: the quasi-reflection along `v` with parameter `s`.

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

namespace TauCeti

namespace SignedHermitianSpace

variable {K : Type*} [Field K] [StarRing K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The **hermitian space of an invertible hermitian matrix** `A`: the module `n → K` with the
form `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. -/
noncomputable def ofMatrix (A : Matrix n n K) (hA : A.IsHermitian) (hAu : IsUnit A) :
    SignedHermitianSpace K (n → K) (starRingEnd K) 1 where
  form := Matrix.toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) A
  form_swap v w := by
    simp only [Matrix.toLinearMapₛₗ₂'_apply', TauCeti.starRingEnd_comp_eq_star, one_smul,
      starRingEnd_apply]
    rw [hA.star_dotProduct_mulVec_comm]
  separatingLeft x hx := by
    -- `star x ᵥ* A = 0`, and `A` is invertible.
    have h : star x ᵥ* A = 0 := funext fun i ↦ by
      simpa [Matrix.toLinearMapₛₗ₂'_apply', TauCeti.starRingEnd_comp_eq_star, dotProduct_mulVec,
        vecMul, dotProduct, Pi.single_apply, starRingEnd_apply] using hx (Pi.single i 1)
    have hx' : star x = 0 := by
      have h' := congrArg (· ᵥ* A⁻¹) h
      simp only [vecMul_vecMul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hAu), vecMul_one,
        zero_vecMul] at h'
      exact h'
    simpa using congrArg star hx'

/-- The form of `ofMatrix A` is `⟨x, y⟩ = star x ⬝ᵥ A *ᵥ y`. -/
@[simp]
theorem ofMatrix_form_apply (A : Matrix n n K) (hA : A.IsHermitian) (hAu : IsUnit A)
    (x y : n → K) : (ofMatrix A hA hAu).form x y = star x ⬝ᵥ A *ᵥ y := by
  simp [ofMatrix, Matrix.toLinearMapₛₗ₂'_apply', TauCeti.starRingEnd_comp_eq_star]

end SignedHermitianSpace

end TauCeti

namespace Matrix

namespace unitaryGroupOf

variable {K : Type*} [Field K] [StarRing K] {n : Type*} [Fintype n] [DecidableEq n]
  {A : Matrix n n K}

/-- The **quasi-reflection** `x ↦ x - s⁻¹ ⟨v, x⟩ v` in the unitary group of a hermitian matrix
`A`, for a unit `s` with `s + star s = ⟨v, v⟩`: the admissible transvection along `v` with
parameter `-s⁻¹`. -/
noncomputable def quasiReflection (hA : A.IsHermitian) (v : n → K) (s : Kˣ)
    (hs : (s : K) + star (s : K) = star v ⬝ᵥ A *ᵥ v) : unitaryGroupOf A :=
  unitaryTransvection hA v (-(s : K)⁻¹) <| by
    simpa [← inv_neg] using TauCeti.inv_add_star_inv_add_mul_eq_zero_of_add_star_add_eq_zero
      (b := -(s : K)) (c := star v ⬝ᵥ A *ᵥ v) (by rw [star_neg, ← hs]; ring)

/-- The matrix of the quasi-reflection along `v` with parameter `s` is
`1 - s⁻¹ v (star v ᵥ* A)`. -/
theorem val_quasiReflection (hA : A.IsHermitian) (v : n → K) (s : Kˣ)
    (hs : (s : K) + star (s : K) = star v ⬝ᵥ A *ᵥ v) :
    ((quasiReflection hA v s hs : GL n K) : Matrix n n K) =
      1 - (s : K)⁻¹ • vecMulVec v (star v ᵥ* A) := by
  rw [quasiReflection, val_unitaryTransvection, unitaryTransvection_def,
    TauCeti.starRingEnd_comp_eq_star, neg_smul, sub_eq_add_neg]

/-- The quasi-reflection along `v` with parameter `s` sends `x` to `x - s⁻¹ ⟨v, x⟩ v`. -/
theorem quasiReflection_mulVec (hA : A.IsHermitian) (v : n → K) (s : Kˣ)
    (hs : (s : K) + star (s : K) = star v ⬝ᵥ A *ᵥ v) (x : n → K) :
    ((quasiReflection hA v s hs : GL n K) : Matrix n n K) *ᵥ x =
      x - ((s : K)⁻¹ * (star v ⬝ᵥ A *ᵥ x)) • v := by
  rw [quasiReflection, unitaryTransvection_mulVec, neg_mul, neg_smul, sub_eq_add_neg]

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
  -- `φ g` is multiplication by the matrix of `g`, by the definitions of `toLin` and
  -- `generalLinearEquiv`.
  have hφ (g : unitaryGroupOf A) (x : n → K) :
      φ g x = ((g : GL n K) : Matrix n n K) *ᵥ x := rfl
  -- Every product of quasi-reflections of `H` is the image of an element of `G`.
  have hle : H.quasiReflectionSubgroup ≤ G.map φ :=
    H.quasiReflectionSubgroup_le_iff.2 fun v s hs ↦ by
      have hs' : (s : K) + star (s : K) = star v ⬝ᵥ A *ᵥ v := by
        simpa [H, starRingEnd_apply] using hs
      refine ⟨quasiReflection hA v s hs', hG v s hs', LinearEquiv.ext fun x ↦ ?_⟩
      rw [hφ, quasiReflection_mulVec]
      simp [H]
  refine eq_top_iff.2 fun γ _ ↦ ?_
  -- Witt's theorem for the standard basis and the columns of `γ`.
  obtain ⟨q, hq, hqγ⟩ := H.exists_mem_quasiReflectionSubgroup_apply_eq
    (by simpa [starRingEnd_apply] using hσ) (x := Pi.basisFun K n)
    (y := fun i ↦ φ γ (Pi.basisFun K n i)) (Pi.basisFun K n).linearIndependent
    ((Pi.basisFun K n).linearIndependent.map' (φ γ).toLinearMap (φ γ).ker) fun i j ↦ by
      simp only [TauCeti.SignedHermitianSpace.ofMatrix_form_apply, H, hφ, star_mulVec,
        ← dotProduct_mulVec]
      rw [mulVec_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
        mem_unitaryGroupOf_iff.1 γ.property]
  obtain ⟨g, hg, rfl⟩ := hle hq
  -- `φ g` and `φ γ` agree on the standard basis, so `g = γ`.
  have hgγ : g = γ := unitaryGroupOf.ext <| Matrix.ext fun i j ↦ by
    simpa [hφ, mulVec_single_one, Pi.basisFun_apply] using congrFun (hqγ j) i
  exact hgγ ▸ hg

end unitaryGroupOf

end Matrix
