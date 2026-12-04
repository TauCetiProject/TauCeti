/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.Analysis.Matrix.Hermitian.Signature.Matrix
public import TauCeti.Geometry.Symplectic.ConleyZehnder

import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder.Crossing
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.QuadraticForm.Isometry

/-!
# The crossing form formula for the Conley–Zehnder index of linear symplectic maps

Let `(V, ω)` be a finite-dimensional symplectic vector space and `Ψ : [0, 1] → Sp(V, ω)` a path of
linear maps preserving `ω`. Its *crossings* are the times `t` at which `Ψ t` has the eigenvalue
`1`. At a crossing where `Ψ` has derivative `Ψ' t`, the *crossing form* of Robbin and Salamon is
the quadratic form

`Γ(Ψ, t) (v) = ω (Ψ' t v) v`, `v ∈ ker (Ψ t - 1)`

(`TauCeti.SymplecticForm.crossingForm ω (Ψ t) (Ψ' t)`), and the crossing is *regular* when this
form is nondegenerate. If `Ψ' = L ∘ Ψ`, as for the linearized flow of a Hamiltonian with
`ω (L w, u) = Q (w, u)`, then `Γ(Ψ, t)` is the form `v ↦ ω (L v) v`, that is `Q`, on the fixed
vectors of `Ψ t` (`TauCeti.SymplecticForm.crossingForm_comp`).

This file proves the crossing form formula for the coordinate-free Conley–Zehnder index
`TauCeti.SymplecticForm.conleyZehnderIndex` of a path whose crossings are regular
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_crossingForm_add_finsum`):

`CZ(Ψ) = -((sign Γ(Ψ, 0) + sign Γ(Ψ, 1)) / 2 + ∑ᶠ t ∈ (0, 1), sign Γ(Ψ, t))`,

with the sign convention `CZ = -μ_RS` of the index. The crossings at the endpoints count one half
and times that are not crossings contribute zero. In particular a path whose only crossing is a
regular crossing at an interior time `t₀` has index `-sign Γ(Ψ, t₀)`
(`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_crossingForm_of_unique_crossing`); for
instance a path of return maps `δ ↦ Ψ_δ(1)` whose only crossing is at an interior time `δ₀`, with a
positive definite crossing form there, has index minus the dimension of the space of fixed vectors
of `Ψ_{δ₀}(1)` (the geometric multiplicity of the eigenvalue `1`).

The proof reads the path in a symplectic basis `b`, in which the index is that of the path of
matrices `[Ψ t]_b` (`TauCeti.SymplecticForm.conleyZehnderIndex_eq`), and applies the crossing
form formula for paths of symplectic matrices
(`TauCeti.GLSymplectic.conleyZehnderIndex_eq_neg_crossingForm_add_finsum`). The coordinates of `b`
carry the fixed vectors of `Ψ t` onto those of `[Ψ t]_b`, and since `ω` has the matrix `J` in `b`,
`ω (Ψ' t v) v = -[v]_b ⬝ᵥ J [Ψ' t]_b [v]_b`: they are an isometry from `Γ(Ψ, t)` to the crossing
form of the matrices (`TauCeti.SymplecticForm.crossingFormIsometryEquivMatrix`).

## Main definitions

* `TauCeti.SymplecticForm.crossingForm`: the quadratic form `v ↦ ω (A' v) v` on the fixed vectors
  of a linear map `A`.
* `TauCeti.SymplecticForm.crossingFormIsometryEquivMatrix`: in a symplectic basis, the crossing
  form of `A` and `A'` is isometric to the crossing form of their matrices.

## Main results

* `TauCeti.SymplecticForm.sigPos_sub_sigNeg_crossingForm_eq_zero`: away from the crossings the
  crossing form has signature `0`; scaling the velocity by `c` scales the crossing form
  (`TauCeti.SymplecticForm.crossingForm_smul`).

* `TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_crossingForm_add_finsum`: the crossing form
  formula for the Conley–Zehnder index of a path of linear symplectic maps with regular crossings.
* `TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_crossingForm_of_unique_crossing`: a path
  with a single crossing, at an interior time, has index minus the signature of its crossing form
  there.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Sections 2 and 4 (crossing forms and the Conley–Zehnder index).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the crossing form of a Hamiltonian path).
-/

public section

noncomputable section

open Matrix Module Set
open scoped unitInterval

namespace TauCeti.SymplecticForm

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : SymplecticForm V)

/-- The **crossing form** of a linear map `A` with velocity `A'`: the quadratic form
`v ↦ ω (A' v) v` on the fixed vectors of `A`. For a path `Ψ` of linear symplectic maps with
derivative `Ψ' t` at a time `t` where `Ψ t` has the eigenvalue `1`, `ω.crossingForm (Ψ t) (Ψ' t)`
is the crossing form of Robbin and Salamon governing the Conley–Zehnder index. -/
def crossingForm (A A' : V →ₗ[ℝ] V) : QuadraticForm ℝ (End.eigenspace A 1) :=
  LinearMap.BilinMap.toQuadraticMap (ω.toBilinForm.compl₁₂ A' LinearMap.id) |>.restrict
    (End.eigenspace A 1)

/-- The crossing form evaluates `ω (A' v) v` at a fixed vector `v` of `A`. -/
@[simp]
theorem crossingForm_apply (A A' : V →ₗ[ℝ] V) (v : End.eigenspace A 1) :
    ω.crossingForm A A' v = ω (A' v) v :=
  (rfl)

/-- **The crossing form of a Hamiltonian path.** If the velocity of `A` is `L ∘ A`, as for the
linearized flow `Ψ' = L Ψ` of a Hamiltonian, the crossing form is the form `v ↦ ω (L v) v` on the
fixed vectors of `A`. -/
@[simp]
theorem crossingForm_comp (A L : V →ₗ[ℝ] V) : ω.crossingForm A (L ∘ₗ A) = ω.crossingForm A L := by
  ext v
  have hv : A v = v := by simpa using (End.mem_eigenspace_iff.1 v.property)
  simp [hv]

/-- Scaling the velocity scales the crossing form. -/
@[simp]
theorem crossingForm_smul (A A' : V →ₗ[ℝ] V) (c : ℝ) :
    ω.crossingForm A (c • A') = c • ω.crossingForm A A' := by
  ext v
  simp

/-- Scaling the velocity by a positive number does not change the positive index of the crossing
form. -/
theorem sigPos_crossingForm_smul_of_pos (A A' : V →ₗ[ℝ] V) {c : ℝ} (hc : 0 < c) :
    sigPos (ω.crossingForm A (c • A')) = sigPos (ω.crossingForm A A') := by
  rw [crossingForm_smul, QuadraticForm.sigPos_smul_of_pos _ hc]

/-- Scaling the velocity by a positive number does not change the negative index of the crossing
form. -/
theorem sigNeg_crossingForm_smul_of_pos (A A' : V →ₗ[ℝ] V) {c : ℝ} (hc : 0 < c) :
    sigNeg (ω.crossingForm A (c • A')) = sigNeg (ω.crossingForm A A') := by
  rw [crossingForm_smul, QuadraticForm.sigNeg_smul_of_pos _ hc]

/-- **No crossing, no signature.** If `A` does not have the eigenvalue `1`, the crossing form of
`A` with any velocity lives on the zero space and has signature `0`. -/
theorem sigPos_sub_sigNeg_crossingForm_eq_zero {A : V →ₗ[ℝ] V} (hA : ¬ End.HasEigenvalue A 1)
    (A' : V →ₗ[ℝ] V) :
    (sigPos (ω.crossingForm A A') : ℤ) - sigNeg (ω.crossingForm A A') = 0 := by
  have h0 : finrank ℝ (End.eigenspace A 1) = 0 := by
    rw [End.hasEigenvalue_iff, not_not] at hA
    rw [hA, finrank_bot]
  rw [QuadraticForm.sigPos_eq_zero_of_finrank_eq_zero _ h0,
    QuadraticForm.sigNeg_eq_zero_of_finrank_eq_zero _ h0, sub_self]

end Algebra

section Basis

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : SymplecticForm V)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The crossing form in a symplectic basis.** In a basis `b` in which `ω` has the matrix `J`,
the coordinates of `b` are an isometry from the crossing form `v ↦ ω (A' v) v` of `A` and `A'` to
the crossing form `x ↦ -x ⬝ᵥ J [A']_b x` of the matrices of `A` and `A'`, on the fixed vectors of
`[A]_b`. -/
def crossingFormIsometryEquivMatrix {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) (A A' : V →ₗ[ℝ] V) :
    (ω.crossingForm A A').IsometryEquiv
      (Matrix.crossingForm (LinearMap.toMatrix b b A - 1)
        (-(J ι ℝ * LinearMap.toMatrix b b A'))) :=
  ⟨(b.eigenspaceEquivKer A 1).trans (LinearEquiv.ofEq _ _ (by rw [one_smul])), fun v ↦ by
    -- In the basis `b` the symplectic form `ω` reads `x ⬝ᵥ J y`.
    have hω (u w : V) : ω u w = b.repr u ⬝ᵥ J ι ℝ *ᵥ b.repr w :=
      hb ▸ LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b ω.toBilinForm u w
    simp [neg_mulVec, ← mulVec_mulVec, LinearMap.toMatrix_mulVec_repr, ← hω,
      ω.isAlt.neg_eq v (A' v)]⟩

/-- The coordinates of `b` on the fixed vectors of `A`, as an isometry of crossing forms. -/
@[simp]
theorem crossingFormIsometryEquivMatrix_apply {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) (A A' : V →ₗ[ℝ] V)
    (v : End.eigenspace A 1) :
    ((ω.crossingFormIsometryEquivMatrix hb A A' v : LinearMap.ker _) : ι ⊕ ι → ℝ) =
      b.repr v :=
  b.coe_eigenspaceEquivKer_apply A 1 v

/-- The crossing forms of a linear map and of its matrix in a symplectic basis have the same
signature. -/
theorem sigPos_sub_sigNeg_crossingForm_toMatrix {b : Basis (ι ⊕ ι) ℝ V}
    (hb : LinearMap.BilinForm.toMatrix b ω.toBilinForm = J ι ℝ) (A A' : V →ₗ[ℝ] V) :
    (sigPos (Matrix.crossingForm (LinearMap.toMatrix b b A - 1)
        (-(J ι ℝ * LinearMap.toMatrix b b A'))) : ℤ) -
        sigNeg (Matrix.crossingForm (LinearMap.toMatrix b b A - 1)
          (-(J ι ℝ * LinearMap.toMatrix b b A'))) =
      (sigPos (ω.crossingForm A A') : ℤ) - sigNeg (ω.crossingForm A A') := by
  have h : QuadraticMap.Equivalent _ _ := ⟨ω.crossingFormIsometryEquivMatrix hb A A'⟩
  rw [h.sigPos_eq, h.sigNeg_eq]

end Basis

section Path

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- **The crossing form formula for the Conley–Zehnder index.** Let `Ψ` be a path of linear maps
of `(V, ω)` preserving `ω`, read on `[0, 1]` as a function `f`. Suppose that at every crossing
`t ∈ [0, 1]`, where `f t` has the eigenvalue `1`, `f` has derivative `f' t` within `[0, 1]` and the
crossing form `v ↦ ω (f' t v) v` on the fixed vectors of `f t` is nondegenerate. Then the
Conley–Zehnder index of `Ψ` is minus the sum of the signatures of the crossing forms, the
crossings at the endpoints counting one half. Times that are not crossings contribute zero, and
`f` may have the eigenvalue `-1` anywhere, including at its crossings. -/
theorem conleyZehnderIndex_eq_neg_crossingForm_add_finsum {A B : V →L[ℝ] V} (Ψ : Path A B)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) {f f' : ℝ → V →L[ℝ] V} (hf : ∀ t : I, Ψ t = f t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, End.HasEigenvalue (f t : V →ₗ[ℝ] V) 1 →
      HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, End.HasEigenvalue (f t : V →ₗ[ℝ] V) 1 →
      (ω.crossingForm (f t : V →ₗ[ℝ] V) (f' t)).Nondegenerate) :
    ω.conleyZehnderIndex Ψ hΨ =
      -((((sigPos (ω.crossingForm (f 0 : V →ₗ[ℝ] V) (f' 0)) : ℤ) -
            sigNeg (ω.crossingForm (f 0 : V →ₗ[ℝ] V) (f' 0)) +
          ((sigPos (ω.crossingForm (f 1 : V →ₗ[ℝ] V) (f' 1)) : ℤ) -
            sigNeg (ω.crossingForm (f 1 : V →ₗ[ℝ] V) (f' 1))) : ℤ) : ℝ) / 2 +
        ((∑ᶠ t ∈ Ioo (0 : ℝ) 1,
          ((sigPos (ω.crossingForm (f t : V →ₗ[ℝ] V) (f' t)) : ℤ) -
            sigNeg (ω.crossingForm (f t : V →ₗ[ℝ] V) (f' t))) : ℤ) : ℝ)) := by
  obtain ⟨m, b, hb⟩ := ω.isAlt.exists_basis_toMatrix_eq_J ω.nondegenerate
  have hpres (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ u v, ω (f t u) (f t v) = ω u v := by
    simpa [hf ⟨t, ht⟩] using hΨ ⟨t, ht⟩
  -- A singular matrix `[f t]_b - 1` is a crossing of `f`.
  have hcross (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hdet : (LinearMap.toMatrix b b (f t : V →ₗ[ℝ] V) - 1).det = 0) :
      End.HasEigenvalue (f t : V →ₗ[ℝ] V) 1 := by
    refine End.hasEigenvalue_iff.2 fun h ↦ ?_
    have h' := (ω.det_one_sub_toGLSymplectic_ne_zero_iff hb _ (hpres t ht)).2 h
    rw [coe_toGLSymplectic, ← neg_sub, det_neg, hdet, mul_zero] at h'
    exact h' rfl
  -- The entries of `[f r]_b` are differentiable where `f` is.
  have hentry (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hdet : (LinearMap.toMatrix b b (f t : V →ₗ[ℝ] V) - 1).det = 0) (i j : Fin m ⊕ Fin m) :
      HasDerivWithinAt (fun r ↦ LinearMap.toMatrix b b (f r : V →ₗ[ℝ] V) i j)
        (LinearMap.toMatrix b b (f' t : V →ₗ[ℝ] V) i j) (Icc 0 1) t := by
    let L : (V →L[ℝ] V) →L[ℝ] ℝ :=
      (LinearMap.toContinuousLinearMap (b.coord i)).comp (ContinuousLinearMap.apply ℝ V (b j))
    simpa [L, LinearMap.toMatrix_apply, Function.comp_def] using
      L.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht (hcross t ht hdet))
  rw [ω.conleyZehnderIndex_eq hb,
    GLSymplectic.conleyZehnderIndex_eq_neg_crossingForm_add_finsum (ω.matrixPath hb Ψ hΨ)
      (Ψ := fun r ↦ LinearMap.toMatrix b b (f r : V →ₗ[ℝ] V))
      (Ψ' := fun r ↦ LinearMap.toMatrix b b (f' r : V →ₗ[ℝ] V))
      (fun t ↦ by simp [hf t]) hentry fun t ht hdet ↦
        (ω.crossingFormIsometryEquivMatrix hb _ _).nondegenerate_iff.1
          (hreg t ht (hcross t ht hdet))]
  simp only [sigPos_sub_sigNeg_crossingForm_toMatrix ω hb]

/-- **A single regular crossing.** Let `Ψ` be a path of linear maps of `(V, ω)` preserving `ω`,
read on `[0, 1]` as a function `f`, whose only crossing is at an interior time `t₀`: no other `f t`
with `t ∈ [0, 1]` has the eigenvalue `1`. If `f` has derivative `f' t₀` within `[0, 1]` at `t₀` and
the crossing form `v ↦ ω (f' t₀ v) v` on the fixed vectors of `f t₀` is nondegenerate, then the
Conley–Zehnder index of `Ψ` is minus the signature of this crossing form. -/
theorem conleyZehnderIndex_eq_neg_crossingForm_of_unique_crossing {A B : V →L[ℝ] V}
    (Ψ : Path A B)
    (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) {f : ℝ → V →L[ℝ] V} (hf : ∀ t : I, Ψ t = f t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hcross : ∀ t ∈ Icc (0 : ℝ) 1, End.HasEigenvalue (f t : V →ₗ[ℝ] V) 1 → t = t₀)
    {f₀' : V →L[ℝ] V} (hd : HasDerivWithinAt f f₀' (Icc 0 1) t₀)
    (hreg : (ω.crossingForm (f t₀ : V →ₗ[ℝ] V) f₀').Nondegenerate) :
    ω.conleyZehnderIndex Ψ hΨ =
      -(((sigPos (ω.crossingForm (f t₀ : V →ₗ[ℝ] V) f₀') : ℤ) -
          sigNeg (ω.crossingForm (f t₀ : V →ₗ[ℝ] V) f₀') : ℤ) : ℝ) := by
  -- Away from the crossing the crossing form lives on the zero space.
  have hzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hne : t ≠ t₀) (A' : V →L[ℝ] V) :
      (sigPos (ω.crossingForm (f t : V →ₗ[ℝ] V) A') : ℤ) -
        sigNeg (ω.crossingForm (f t : V →ₗ[ℝ] V) A') = 0 :=
    ω.sigPos_sub_sigNeg_crossingForm_eq_zero (fun h ↦ hne (hcross t ht h)) _
  rw [ω.conleyZehnderIndex_eq_neg_crossingForm_add_finsum Ψ hΨ hf (f' := fun _ ↦ f₀')
      (fun t ht h ↦ hcross t ht h ▸ hd) fun t ht h ↦ hcross t ht h ▸ hreg,
    hzero 0 (left_mem_Icc.2 zero_le_one) ht₀.1.ne _,
    hzero 1 (right_mem_Icc.2 zero_le_one) ht₀.2.ne' _,
    finsum_mem_def, finsum_eq_single _ t₀ fun t hne ↦ indicator_apply_eq_zero.2 fun ht ↦
      hzero t (Ioo_subset_Icc_self ht) hne _, indicator_of_mem ht₀]
  simp

end Path

end TauCeti.SymplecticForm
