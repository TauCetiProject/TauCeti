/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Grassmannian.Basic

import Mathlib.RingTheory.LocalProperties.Invertible
import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange
import TauCeti.AlgebraicGeometry.Grassmannian.Chart
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.Logic.Equiv.Set

/-!
# Smoothness of the Grassmannian

Let `M` be a module over a commutative ring `R`. If `M` is finite projective, the Grassmannian
`G(k, M)` of rank-`k` quotients of `M` is smooth over `Spec R`. If `M` has constant rank `n`, its
relative dimension is `k * (n - k)`. When `M` is free this holds because the charts at `k` distinct
basis vectors are affine spaces of that dimension and cover `G(k, M)`. The general case follows by
localizing on `Spec R`.

## Main results

* `Module.Grassmannian.smooth_toSpec`: the Grassmannian of a finite projective module is smooth.
* `Module.Grassmannian.smoothOfRelativeDimension_toSpec`: it is smooth of relative dimension
  `k * (n - k)` when the module has constant rank `n`.

For vector bundles on a scheme, see `TauCeti.AlgebraicGeometry.Grassmannian.Relative.Smooth`.

## References

* N. Nitsure, *Construction of Hilbert and Quot schemes* (2005),
  [arXiv:math/0504590](https://arxiv.org/abs/math/0504590), §1, "Construction by gluing together
  affine patches", p. 8, over `ℤ`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {k : ℕ}

/-- The chart at `k` vectors of a finite basis is smooth over the base, of relative dimension
`k * (#I - k)`. If a vector is repeated, the chart is empty. -/
private theorem smoothOfRelativeDimension_chartι_toSpec {I : Type u} [Finite I]
    (b : Basis I R M) (y : Fin k → I) :
    SmoothOfRelativeDimension (k * (Nat.card I - k)) (chartι R (b ∘ y) ≫ toSpec R M k) := by
  by_cases hy : Function.Injective y
  · let e : (Set.range y)ᶜ.Elem ⊕ Fin k ≃ I :=
      (Equiv.sumComm _ _).trans (Equiv.ofInjectiveSumCompl y hy)
    have hb : b ∘ y = fun j ↦ b.reindex e.symm (Sum.inr j) := by
      ext j
      simp [e]
    have hcard : Nat.card ((Set.range y)ᶜ.Elem × Fin k) = k * (Nat.card I - k) := by
      have h := Nat.card_congr e
      rw [Nat.card_sum, Nat.card_fin] at h
      rw [Nat.card_prod, Nat.card_fin, ← h, Nat.add_sub_cancel, mul_comm]
    have hA := AffineSpace.smoothOfRelativeDimension_of_card_eq (Spec (.of R)) hcard
    rw [hb, chartι_toSpec, ← chartIsoAffineSpace_hom_over]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension (k * (Nat.card I - k))) _ _).mpr hA
  · have : Subsingleton (ChartAlgebra R (b ∘ y)) :=
      ChartAlgebra.subsingleton_of_not_injective R fun h ↦ hy h.of_comp
    -- the points of `Spec` are by definition those of the prime spectrum
    have : IsEmpty (Spec (.of (ChartAlgebra R (b ∘ y)))) :=
      inferInstanceAs (IsEmpty (PrimeSpectrum (ChartAlgebra R (b ∘ y))))
    exact ⟨fun x ↦ isEmptyElim x⟩

/-- For a module with a finite basis indexed by `I`, the Grassmannian is smooth over the base, of
relative dimension `k * (#I - k)`. -/
private theorem smoothOfRelativeDimension_toSpec_of_basis {I : Type u} [Finite I]
    (b : Basis I R M) :
    SmoothOfRelativeDimension (k * (Nat.card I - k)) (toSpec R M k) :=
  -- the members of this cover are by definition the `chartι R (b ∘ y)` for `y : Fin k → I`
  IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension _)
    (Scheme.Cover.mkOfCovers (Fin k → I) _ (fun y ↦ chartι R (b ∘ y)) fun z ↦ by
      simpa only [Set.mem_range] using exists_mem_range_chartι_comp b b.span_eq z :
        (scheme R M k).OpenCover)
    (smoothOfRelativeDimension_chartι_toSpec b)

variable (R M k) in
/-- **The Grassmannian of a finite projective module is smooth** over `Spec R`. -/
instance smooth_toSpec [Module.Finite R M] [Module.Projective R M] : Smooth (toSpec R M k) :=
  -- instance search does not find that `Smooth` is local on the target
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth)
  have := Module.finitePresentation_of_projective R M
  (toSpec_iff_forall_free @Smooth).mpr fun r _ ↦
    (smoothOfRelativeDimension_toSpec_of_basis
      (Module.Free.chooseBasis (Localization.Away r) (Localization.Away r ⊗[R] M))).smooth

variable (k) in
/-- **Relative dimension of the Grassmannian.** If `M` is finite and flat of constant rank `n`, then
`G(k, M)` is smooth over `Spec R` of relative dimension `k * (n - k)`. For `k > n` the Grassmannian
is empty. -/
theorem smoothOfRelativeDimension_toSpec [Module.Finite R M] [Module.Flat R M] {n : ℕ}
    (h : ∀ p, Module.rankAtStalk (R := R) M p = n) :
    SmoothOfRelativeDimension (k * (n - k)) (toSpec R M k) := by
  have := Module.FinitePresentation.of_finite_of_flat_of_rankAtStalk_constant n fun _ _ ↦ h _
  refine (toSpec_iff_forall_free (@SmoothOfRelativeDimension _)).mpr fun r _ ↦ ?_
  cases subsingleton_or_nontrivial (Localization.Away r)
  · -- the points of `Spec` are by definition those of the prime spectrum
    have : IsEmpty (Spec (.of (Localization.Away r))) :=
      inferInstanceAs (IsEmpty (PrimeSpectrum (Localization.Away r)))
    have := Function.isEmpty (toSpec (Localization.Away r) (Localization.Away r ⊗[R] M) k)
    exact ⟨fun x ↦ isEmptyElim x⟩
  · have hn : Module.rankAtStalk (R := R) M = n := by
      ext p
      rw [h, Pi.natCast_apply, Nat.cast_id]
    rw [← TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq (T := Localization.Away r) hn,
      Module.finrank_eq_nat_card_basis (Module.Free.chooseBasis _ _)]
    exact smoothOfRelativeDimension_toSpec_of_basis (Module.Free.chooseBasis _ _)

end Module.Grassmannian
