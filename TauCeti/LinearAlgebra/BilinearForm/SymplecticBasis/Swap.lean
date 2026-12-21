/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Exchanging selected pairs in a symplectic basis

Replacing `(e i, f i)` by `(-f i, e i)` on a subset of the indices preserves the symplectic
pairing. This turns any choice of one vector per pair into the second half of a symplectic
basis, without changing signs in that half.
-/

public section

namespace Module.Basis

variable {R M ι : Type*}

section Ring

variable [Ring R] [AddCommMonoid M] [Module R M] (b : Basis (ι ⊕ ι) R M)
  (I : Set ι) [DecidablePred (· ∈ I)]

/-- Exchange the two vectors in each selected pair, negating the new first vector. -/
noncomputable def symplecticSwap : Basis (ι ⊕ ι) R M :=
  let σ : ι ⊕ ι → ι ⊕ ι := Sum.elim (I.piecewise Sum.inr Sum.inl) (I.piecewise Sum.inl Sum.inr)
  have hσ : Function.Involutive σ := by
    rintro (i | i) <;> by_cases hi : i ∈ I <;> simp [σ, hi]
  (b.reindex hσ.toPerm).unitsSMul (Sum.elim (fun i ↦ if i ∈ I then -1 else 1) (fun _ ↦ 1))

/-- The second half of the exchanged basis is the chosen family. -/
@[simp]
theorem symplecticSwap_inr (i : ι) :
    b.symplecticSwap I (.inr i) = I.piecewise (b ∘ Sum.inl) (b ∘ Sum.inr) i := by
  by_cases hi : i ∈ I <;>
    simp [symplecticSwap, Function.Involutive.toPerm, unitsSMul_apply, hi]

end Ring

section AddCommGroup

variable [Ring R] [AddCommGroup M] [Module R M] (b : Basis (ι ⊕ ι) R M)
  (I : Set ι) [DecidablePred (· ∈ I)]

/-- The selected first vector is the negative of the old second vector. -/
@[simp]
theorem symplecticSwap_inl (i : ι) :
    b.symplecticSwap I (.inl i) = if i ∈ I then -b (.inr i) else b (.inl i) := by
  by_cases hi : i ∈ I <;>
    simp [symplecticSwap, Function.Involutive.toPerm, unitsSMul_apply, hi, Units.smul_def]

end AddCommGroup

end Module.Basis

namespace LinearMap.BilinForm

open Module

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {b : Basis (ι ⊕ ι) R M}
  (I : Set ι) [DecidablePred (· ∈ I)]

/-- The signed exchanges preserve the standard symplectic Gram matrix. -/
theorem toMatrix_symplecticSwap_eq_J [Fintype ι] [DecidableEq ι] {ω : LinearMap.BilinForm R M}
    (hb : ω.toMatrix b = Matrix.J ι R) :
    ω.toMatrix (b.symplecticSwap I) = Matrix.J ι R := by
  have hB (x y) : ω (b x) (b y) = Matrix.J ι R x y := by
    rw [← hb, LinearMap.BilinForm.toMatrix_apply]
  ext (i | i) (j | j) <;> by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
    simp [LinearMap.BilinForm.toMatrix_apply, hi, hj, hB, Matrix.J, Matrix.one_apply] <;> grind

end LinearMap.BilinForm
