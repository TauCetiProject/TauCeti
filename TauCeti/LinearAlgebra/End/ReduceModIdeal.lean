/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Algebra.Ring.GeomSum

/-!
# Reduction of endomorphisms modulo an ideal

Reduction on linear maps, `LinearMap.reduceModIdeal`, preserves the endomorphism ring operations.
Its kernel consists of the endomorphisms with image in `IM`. An endomorphism congruent to the
identity modulo `IM` has geometric sum congruent to scalar multiplication, and taking a power
whose exponent lies in `I` improves the congruence to `I²M`.
-/

public section

namespace Module.End

open LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The endomorphism ring homomorphism induced by reduction `M → M / IM`. -/
noncomputable def reduceModIdeal (I : Ideal R) :
    End R M →+* End (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)) where
  toFun := LinearMap.reduceModIdeal I
  map_zero' := map_zero (LinearMap.reduceModIdeal I)
  map_add' := map_add (LinearMap.reduceModIdeal I)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (I • (⊤ : Submodule R M)) x
    simp only [LinearMap.reduceModIdeal_apply, one_apply_eq_self]
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (I • (⊤ : Submodule R M)) x
    simp only [LinearMap.reduceModIdeal_apply, mul_apply_eq_comp]

/-- The reduced endomorphism acts on a class by applying the original endomorphism to a
representative. -/
@[simp] theorem reduceModIdeal_apply (I : Ideal R) (f : End R M) (x : M) :
    reduceModIdeal I f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  (LinearMap.reduceModIdeal_apply _ _ _)

/-- Reduction is zero exactly when the image is contained in `IM`. -/
@[simp] theorem reduceModIdeal_eq_zero_iff (I : Ideal R) (f : End R M) :
    reduceModIdeal I f = 0 ↔ LinearMap.range f ≤ I • ⊤ := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (p := I • ⊤)).mp (by
      rw [← reduceModIdeal_apply, h, LinearMap.zero_apply])
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (I • (⊤ : Submodule R M)) x
    exact (reduceModIdeal_apply I f x).trans <|
      (Submodule.Quotient.mk_eq_zero (p := I • ⊤)).mpr (h (LinearMap.mem_range_self f x))

/-- If `f` is the identity modulo `IM`, its geometric sum of length `n` acts as `n`
modulo `IM`. -/
theorem range_geom_sum_sub_natCast_le (f : End R M) (I : Ideal R) (n : ℕ)
    (hf : LinearMap.range (f - 1) ≤ I • ⊤) :
    LinearMap.range ((∑ i ∈ Finset.range n, f ^ i) - (n : End R M)) ≤ I • ⊤ := by
  have h : reduceModIdeal I f = 1 := by
    exact sub_eq_zero.mp (by simpa using (reduceModIdeal_eq_zero_iff I (f - 1)).2 hf)
  exact (reduceModIdeal_eq_zero_iff I _).1 (by simp [h])

/-- Raising to a power that lies in `I` improves congruence to the identity from `I` to `I²`. -/
theorem range_pow_sub_one_le_sq_smul (f : End R M) (I : Ideal R) {n : ℕ}
    (hn : (n : R) ∈ I) (hf : LinearMap.range (f - 1) ≤ I • ⊤) :
    LinearMap.range (f ^ n - 1) ≤ I ^ 2 • ⊤ := by
  let N : End R M := ∑ i ∈ Finset.range n, f ^ i
  have hN : LinearMap.range N ≤ I • ⊤ := by
    rintro _ ⟨x, rfl⟩
    have h := f.range_geom_sum_sub_natCast_le I n hf
      (LinearMap.mem_range_self (N - (n : End R M)) x)
    rw [LinearMap.sub_apply, natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul R] at h
    simpa only [sub_add_cancel] using (I • (⊤ : Submodule R M)).add_mem h
      (Submodule.smul_mem_smul hn (Submodule.mem_top (x := x)))
  rw [← mul_geom_sum, mul_eq_comp, LinearMap.range_comp]
  refine (Submodule.map_mono hN).trans ?_
  rw [Submodule.map_smul'', ← LinearMap.range_eq_map, pow_two, Submodule.mul_smul]
  gcongr

end Module.End
