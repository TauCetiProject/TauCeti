/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.Seminorm
public import Mathlib.RepresentationTheory.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentCoefficients
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Short generators of a projected twisted lattice

A spanning family can be projected onto a central summand without changing the common
scalar used to clear its twisted lifts. The projection is multiplied by the group order:
this makes its coefficients integral at every finite place, at a controlled cost in the
conjugated squared norms. The resulting generators can complete independent families in
that summand for a covolume comparison.

This is the projection step of `New.Data.exists_span_isAuxiliaryForm_eq_top` in
`New/Determinant/Twist/LongForms.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

namespace TauCeti.TwistedLattice

open scoped Real

variable {T C V G : Type*} [One T] [Fintype C] [AddCommGroup V] [Module ℂ V]
  [Group G] [Fintype G] {S : T → Type*}
  [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]

/-- If a generating set has uniformly short translates, and one scalar per twist clears
all their translates at the allowed embeddings, the good summand is spanned by vectors
with the same clearing scalars. Their conjugated squared-length bound costs at most
`|G|⁴` times that for the unprojected translates. -/
theorem span_short_cleared_projected_forms (L : TwistedLattice S C V)
    (ρ : Representation ℂ G V) {e : MonoidAlgebra ℂ G} (he : IsIdempotentElem e)
    (hc : e ∈ Subring.center (MonoidAlgebra ℂ G)) (γ : T → ℂ) (X : Set V)
    (hX : Submodule.span ℂ X = ⊤) {B : ℝ}
    (hshort : ∀ x ∈ X, ∀ g σ, L.normSqAt σ (ρ g x) ≤ B)
    (hclear : ∀ x ∈ X, ∀ g t ι (ht : L.allowed t ι.primeIndex),
      γ t • L.lift t (ρ g x) ∈ L.integral t ι ht) :
    Submodule.span ℂ {y | y ∈ LinearMap.range (ρ.asAlgebraHom e) ∧
      (∀ σ, L.normSqAt σ y ≤ (Fintype.card G : ℝ) ^ 4 * B) ∧
      (∀ t ι (ht : L.allowed t ι.primeIndex), γ t • L.lift t y ∈ L.integral t ι ht)} =
        LinearMap.range (ρ.asAlgebraHom e) := by
  classical
  let P : V →ₗ[ℂ] V := (Fintype.card G : ℂ) • ρ.asAlgebraHom e
  have hrange : LinearMap.range P = LinearMap.range (ρ.asAlgebraHom e) :=
    LinearMap.range_smul _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine le_antisymm (Submodule.span_le.mpr fun _ hy ↦ hy.1) ?_
  have hspan : Submodule.span ℂ (P '' X) = LinearMap.range P := by
    rw [← Submodule.map_span, hX, Submodule.map_top]
  refine (hrange.symm.trans hspan.symm).le.trans (Submodule.span_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hsum : P x = ∑ g, ((Fintype.card G : ℂ) * e.coeff g) • ρ g x := by
    simp only [P, ρ.asAlgebraHom_eq_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.smul_sum, smul_smul]
  refine ⟨hrange ▸ LinearMap.mem_range_self P x, ?_, ?_⟩
  · intro σ
    let : Module ℚ V := Module.restrictScalars ℚ ℂ V
    have hp : L.seminormAt σ (P x) ≤ (Fintype.card G : ℝ) ^ 2 * √B := by
      rw [hsum]
      calc
        _ ≤ ∑ g, L.seminormAt σ (((Fintype.card G : ℂ) * e.coeff g) • ρ g x) :=
          Finset.map_sum_le_sum _ _ _
        _ ≤ ∑ _g : G, (Fintype.card G : ℝ) * √B := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          rw [L.seminormAt_smul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
          grw [he.norm_map_coeff_le_one hc σ g, mul_one, L.seminormAt_apply,
            Real.sqrt_le_sqrt (hshort x hx g σ)]
        _ = _ := by simp [pow_two, mul_assoc]
    have hB := (L.normSqAt_nonneg σ (ρ 1 x)).trans (hshort x hx 1 σ)
    calc
      _ = L.seminormAt σ (P x) ^ 2 := (L.seminormAt_sq σ _).symm
      _ ≤ ((Fintype.card G : ℝ) ^ 2 * √B) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, Real.sq_sqrt hB]
  · intro t ι ht
    rw [hsum, map_sum, Finset.smul_sum]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    let a : ℂ := (Fintype.card G : ℂ) * e.coeff g
    have ha : a ∈ ι.integers := by
      rw [PrimePadicIso.mem_integers]
      apply IsUltrametricDist.norm_le_one_of_isIntegral (fun z n _ ↦ norm_pow z n)
      have h := he.isIntegral_card_mul_coeff hc g
      exact (by simpa only [Nat.card_eq_fintype_card] using h : IsIntegral ℤ a).map
        ι.iso.toRingHom.toIntAlgHom
    rw [map_smul, smul_comm (γ t)]
    exact (L.integral t ι ht).smul_mem (⟨a, ha⟩ : ι.integers) (hclear x hx g t ι ht)

end TauCeti.TwistedLattice
