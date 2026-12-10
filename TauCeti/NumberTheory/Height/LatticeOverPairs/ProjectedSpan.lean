/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.AuxiliaryVectors
public import Mathlib.RepresentationTheory.Basic
import TauCeti.NumberTheory.Height.LatticeOverPairs.Seminorm
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Short generators of a projected twisted lattice

A spanning family can be projected onto a central summand without changing the common
scalars used to clear its twisted lifts, provided those scalars clear every translate of the
family by an element of the support of the idempotent. The projection is multiplied by the
group order: this makes its coefficients integral at every finite place, at a controlled cost
in the conjugated squared norms. The resulting generators can complete independent families in
that summand for a covolume comparison.

This is the projection step of `New.Data.exists_span_isAuxiliaryForm_eq_top` in
`New/Determinant/Twist/LongForms.lean` of [lsernau/grh-lean][short-proof]. The integrality and
squared-norm arguments generalize `New.Data.goodProjTranslate_mem_integralForms` and
`New.Data.normSqAt_goodProjTranslate_le` in `New/UpperBound/Size/ArchimedeanSize.lean`
([source][size-proof]).

Adapted from TauCetiProject/TauCeti#49823 by sqrt-of-2.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
[size-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

namespace TauCeti

/-- The group order times a coefficient of a central idempotent of `ℂ[G]` is integral at every
finite place. -/
theorem PrimePadicIso.card_mul_coeff_mem_integers {G : Type*} [Group G]
    (ι : PrimePadicIso) {e : MonoidAlgebra ℂ G} (he : IsIdempotentElem e)
    (hc : e ∈ Subring.center (MonoidAlgebra ℂ G)) (g : G) :
    (Nat.card G : ℂ) * e.coeff g ∈ ι.integers := by
  rw [PrimePadicIso.mem_integers]
  apply IsUltrametricDist.norm_le_one_of_isIntegral (fun z n _ ↦ norm_pow z n)
  exact (he.isIntegral_card_mul_coeff hc g).map ι.iso.toRingHom.toIntAlgHom

namespace TwistedLattice

open scoped Pointwise Real

variable {T C V G : Type*} [One T] [Fintype C] [AddCommMonoid V] [Module ℂ V]
  [Group G] [Finite G] {S : T → Type*}
  [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]

/-- Applying the supplied central idempotent `e` and scaling by `|G|` multiplies the
conjugated squared length by at most `|G|⁴`: if the translates of `x` by the support of `e`
have squared length at most `exp h`, the result has squared length at most
`exp (h + 4 * log |G|)`. -/
theorem normSqAt_card_smul_asAlgebraHom_apply_le (L : TwistedLattice S C V)
    (ρ : Representation ℂ G V) {e : MonoidAlgebra ℂ G} (he : IsIdempotentElem e)
    (hc : e ∈ Subring.center (MonoidAlgebra ℂ G)) (σ : ℂ ≃+* ℂ) (x : V) {h : ℝ}
    (hshort : ∀ g ∈ e.coeff.support, L.normSqAt σ (ρ g x) ≤ Real.exp h) :
    L.normSqAt σ ((Nat.card G : ℂ) • ρ.asAlgebraHom e x) ≤
      Real.exp (h + 4 * Real.log (Nat.card G)) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  -- `seminormAt` is a seminorm over `ℚ` on an additive group, so its triangle inequality for
  -- the sum below needs the group structure and the `ℚ`-module structure of the `ℂ`-module.
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let : Module ℚ V := Module.restrictScalars ℚ ℂ V
  have hsum : (Nat.card G : ℂ) • ρ.asAlgebraHom e x =
      ∑ g ∈ e.coeff.support, ((Nat.card G : ℂ) * e.coeff g) • ρ g x := by
    simp only [ρ.asAlgebraHom_apply, Finsupp.sum, Finset.smul_sum, smul_smul]
  have hp : L.seminormAt σ ((Nat.card G : ℂ) • ρ.asAlgebraHom e x) ≤
      (Nat.card G : ℝ) ^ 2 * √(Real.exp h) := by
    rw [hsum]
    calc
      _ ≤ ∑ g ∈ e.coeff.support, L.seminormAt σ (((Nat.card G : ℂ) * e.coeff g) • ρ g x) :=
        Finset.map_sum_le_sum _ _ _
      _ ≤ ∑ _g ∈ e.coeff.support, (Nat.card G : ℝ) * √(Real.exp h) := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        rw [L.seminormAt_smul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
        grw [he.norm_map_coeff_le_one hc σ g, mul_one, L.seminormAt_apply,
          Real.sqrt_le_sqrt (hshort g hg)]
      _ ≤ ∑ _g : G, (Nat.card G : ℝ) * √(Real.exp h) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
      _ = (Nat.card G : ℝ) ^ 2 * √(Real.exp h) := by
        simp [pow_two, mul_assoc, Nat.card_eq_fintype_card]
  have hG : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have h4 : Real.exp (4 * Real.log (Nat.card G)) = (Nat.card G : ℝ) ^ 4 := by
    simpa only [Nat.cast_ofNat, Real.exp_log hG] using
      Real.exp_natCast_mul 4 (Real.log (Nat.card G))
  calc
    _ = L.seminormAt σ ((Nat.card G : ℂ) • ρ.asAlgebraHom e x) ^ 2 := (L.seminormAt_sq σ _).symm
    _ ≤ ((Nat.card G : ℝ) ^ 2 * √(Real.exp h)) ^ 2 := by gcongr
    _ = (Nat.card G : ℝ) ^ 4 * Real.exp h := by
      rw [mul_pow, ← pow_mul, Real.sq_sqrt (Real.exp_pos h).le]
    _ = _ := by rw [Real.exp_add, h4, mul_comm]

/-- Suppose a set projects onto a spanning set of the image of the supplied central
idempotent `e` acting through `ρ`. If the translates of the original set by the support of `e`
have conjugated squared lengths at most `exp h` and are cleared at the allowed twists by one
scalar per twist, the image is spanned by its auxiliary vectors for the same clearing scalars
and the logarithmic bound `h + 4 * log |G|`. -/
theorem span_auxiliaryVectors_inter_range_eq_range (L : TwistedLattice S C V)
    (ρ : Representation ℂ G V) {e : MonoidAlgebra ℂ G} (he : IsIdempotentElem e)
    (hc : e ∈ Subring.center (MonoidAlgebra ℂ G)) (γ : T → ℂ) (X : Set V)
    (hX : Submodule.span ℂ ((ρ.asAlgebraHom e) '' X) = LinearMap.range (ρ.asAlgebraHom e)) {h : ℝ}
    (hshort : ∀ x ∈ X, ∀ g ∈ e.coeff.support, ∀ σ, L.normSqAt σ (ρ g x) ≤ Real.exp h)
    (hclear : ∀ x ∈ X, ∀ g ∈ e.coeff.support, ∀ t ι (ht : L.allowed t ι.primeIndex),
      γ t • L.lift t (ρ g x) ∈ L.integral t ι ht) :
    Submodule.span ℂ (L.auxiliaryVectors γ (h + 4 * Real.log (Nat.card G)) ∩
      (LinearMap.range (ρ.asAlgebraHom e) : Set V)) = LinearMap.range (ρ.asAlgebraHom e) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let P : V →ₗ[ℂ] V := (Nat.card G : ℂ) • ρ.asAlgebraHom e
  have hcard : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have himage : P '' X = (Nat.card G : ℂ) • ((ρ.asAlgebraHom e) '' X) := by
    rw [← Set.image_smul, Set.image_image]
    simp only [P, LinearMap.smul_apply]
  have hspan : Submodule.span ℂ (P '' X) = LinearMap.range (ρ.asAlgebraHom e) := by
    rw [himage, Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr hcard), hX]
  refine le_antisymm (Submodule.span_le.mpr fun _ hy ↦ hy.2) ?_
  refine hspan.symm.le.trans (Submodule.span_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hsum : P x = ∑ g ∈ e.coeff.support, ((Nat.card G : ℂ) * e.coeff g) • ρ g x := by
    simp only [P, ρ.asAlgebraHom_apply, LinearMap.smul_apply, Finsupp.sum, Finset.smul_sum,
      smul_smul]
  refine ⟨L.mem_auxiliaryVectors_iff.2 ⟨?_, ?_⟩, ⟨(Nat.card G : ℂ) • x, by simp [P]⟩⟩
  · intro t ι ht
    rw [hsum, map_sum, Finset.smul_sum]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    rw [map_smul, smul_comm (γ t)]
    exact (L.integral t ι ht).smul_mem
      (⟨_, ι.card_mul_coeff_mem_integers he hc g⟩ : ι.integers) (hclear x hx g hg t ι ht)
  · exact fun σ ↦ by
      simpa only [P, LinearMap.smul_apply] using
        L.normSqAt_card_smul_asAlgebraHom_apply_le ρ he hc σ x fun g hg ↦ hshort x hx g hg σ

end TwistedLattice

end TauCeti
