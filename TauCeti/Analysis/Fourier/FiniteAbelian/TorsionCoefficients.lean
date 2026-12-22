/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FiniteAbelian.ModuleDual
public import TauCeti.RingTheory.RootsOfUnity.SumOfRootsOfUnity

/-!
# Root-of-unity coefficients of finite Fourier transforms

A finite Fourier transform of a function expressed pointwise as sums of roots of unity
has the same kind of expression when the phases have finite multiplicative order. This
holds automatically for finite additive groups. The number of terms need not increase
except by summing over the input points.
-/

public section

namespace AddChar

open TauCeti

/-- If each input value is a sum of at most `N` roots of unity and the phases at `z` have
finite order, then the Fourier transform at `z` is a sum of at most `N * Fintype.card W`
roots of unity. No primitivity or uniform order of the input roots is required. -/
theorem isSumOfRootsOfUnity_fourierTransform_of_isOfFinOrder {R S W : Type*}
    [CommSemiring R] [CommSemiring S] [AddCommMonoid W] [Module R W] [Fintype W]
    (ψ : AddChar R S) {f : W → S} (z : Module.Dual R W) {N : ℕ}
    (hphase : ∀ w, IsOfFinOrder (ψ (z w))) (h : ∀ w, IsSumOfRootsOfUnity N (f w)) :
    IsSumOfRootsOfUnity (N * Fintype.card W) (ψ.fourierTransform f z) := by
  rw [fourierTransform_apply]
  exact (IsSumOfRootsOfUnity.sum fun w _ ↦
    (h w).mul (.of_isOfFinOrder (hphase w))).mono (by simp [Nat.mul_comm])

/-- On a finite module with additive inverses, a pointwise sum of at most `N` roots of unity
has Fourier coefficients that are sums of at most `N * Fintype.card W` roots of unity. -/
theorem isSumOfRootsOfUnity_fourierTransform {R S W : Type*}
    [CommSemiring R] [CommSemiring S] [AddCommGroup W] [Module R W] [Fintype W]
    (ψ : AddChar R S) {f : W → S} (z : Module.Dual R W) {N : ℕ}
    (h : ∀ w, IsSumOfRootsOfUnity N (f w)) :
    IsSumOfRootsOfUnity (N * Fintype.card W) (ψ.fourierTransform f z) := by
  refine ψ.isSumOfRootsOfUnity_fourierTransform_of_isOfFinOrder z (fun w ↦ ?_) h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card W, Fintype.card_pos, ?_⟩
  rw [← ψ.map_nsmul_eq_pow, ← map_nsmul, card_nsmul_eq_zero, map_zero, map_zero_eq_one]

end AddChar
