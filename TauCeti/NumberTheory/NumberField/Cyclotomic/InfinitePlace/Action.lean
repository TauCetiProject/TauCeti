/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Cyclotomic.InfinitePlace.Basic

/-!
# Galois action in cyclotomic infinite-place coordinates

Cyclotomic labels are defined by precomposition at a reference embedding, whereas the
left Galois action on infinite places uses precomposition by the inverse. The inverse
cyclotomic character therefore acts by multiplication on the labels.
-/

public section

open IsCyclotomicExtension Polynomial

namespace NumberField.InfinitePlace

/-- Acting on any infinite place by a relative automorphism multiplies its cyclotomic label
by the inverse of the automorphism's label. -/
@[simp] theorem equivUnitsZMod_smul {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Subsingleton (InfinitePlace K)] {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} K L]
    (w : InfinitePlace L) (hw : w.IsUnramified K) (h : Irreducible (cyclotomic n K))
    (σ : Gal(L/K)) (v : InfinitePlace L) :
    w.equivUnitsZMod hw h (σ • v) = (w.equivUnitsZMod hw h v) * (autEquivPow L h σ)⁻¹ := by
  obtain ⟨a, rfl⟩ := (w.equivUnitsZMod hw h).symm.surjective v
  rw [Equiv.apply_symm_apply, equivUnitsZMod_symm_apply, smul_smul]
  simpa only [mul_inv_rev, inv_inv, map_mul, MulEquiv.apply_symm_apply, map_inv] using
    w.equivUnitsZMod_inv_smul hw h ((autEquivPow L h).symm a * σ⁻¹)

end NumberField.InfinitePlace
