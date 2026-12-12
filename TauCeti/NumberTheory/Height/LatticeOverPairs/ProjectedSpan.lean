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

open scoped Pointwise Real

variable {T C V G : Type*} [One T] [Fintype C] [AddCommMonoid V] [Module ℂ V]
  [Group G] [Finite G] {S : T → Type*}
  [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]

/-- Suppose a set projects onto a spanning set of the image of the supplied central
idempotent acting through `ρ`. If the translates of the original set are uniformly short
and cleared at the allowed embeddings by one scalar per twist, the image is spanned by
vectors with the same clearing scalars and at most `|G|⁴` times the original conjugated
squared-length bound. -/
theorem span_short_cleared_vectors_eq_range (L : TwistedLattice S C V)
    (ρ : Representation ℂ G V) {e : MonoidAlgebra ℂ G} (he : IsIdempotentElem e)
    (hc : e ∈ Subring.center (MonoidAlgebra ℂ G)) (γ : T → ℂ) (X : Set V)
    (hX : Submodule.span ℂ ((ρ.asAlgebraHom e) '' X) = LinearMap.range (ρ.asAlgebraHom e)) {B : ℝ}
    (hshort : ∀ x ∈ X, ∀ g σ, L.normSqAt σ (ρ g x) ≤ B)
    (hclear : ∀ x ∈ X, ∀ g t ι (ht : L.allowed t ι.primeIndex),
      γ t • L.lift t (ρ g x) ∈ L.integral t ι ht) :
    Submodule.span ℂ ({y | (∀ t ι (ht : L.allowed t ι.primeIndex),
      γ t • L.lift t y ∈ L.integral t ι ht) ∧
      (∀ σ, L.normSqAt σ y ≤ (Nat.card G : ℝ) ^ 4 * B)} ∩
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
  have hsum : P x = ∑ g, ((Nat.card G : ℂ) * e.coeff g) • ρ g x := by
    simp only [P, ρ.asAlgebraHom_eq_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.smul_sum, smul_smul]
  refine ⟨⟨?_, ?_⟩, ⟨(Nat.card G : ℂ) • x, by simp [P]⟩⟩
  · intro t ι ht
    let f := ((γ t) • L.lift t).restrictScalars ι.integers.toSubsemiring
    have hp := ρ.asAlgebraHom_mem_of_coeff_mem ((L.integral t ι ht).comap f)
      (a := (Nat.card G : ℂ) • e) (v := x) (fun g _ ↦ ?_) (fun g _ ↦ hclear x hx g t ι ht)
    · simpa only [Submodule.mem_comap, f, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
        map_smul, P, smul_comm (Nat.card G : ℂ) (γ t)] using hp
    · simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      exact PrimePadicIso.mem_integers.mpr <|
        IsUltrametricDist.norm_le_one_of_isIntegral (fun z n _ ↦ norm_pow z n)
          ((he.isIntegral_card_mul_coeff hc g).map ι.iso.toRingHom.toIntAlgHom)
  · intro σ
    let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
    let : Module ℚ V := Module.restrictScalars ℚ ℂ V
    have hp : L.seminormAt σ (P x) ≤ (Nat.card G : ℝ) ^ 2 * √B := by
      rw [hsum, Nat.card_eq_fintype_card]
      calc
        _ ≤ ∑ g, L.seminormAt σ (((Fintype.card G : ℂ) * e.coeff g) • ρ g x) :=
          Finset.map_sum_le_sum _ _ _
        _ ≤ ∑ _g : G, (Fintype.card G : ℝ) * √B := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          rw [L.seminormAt_smul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
          grw [he.norm_map_coeff_le_one hc σ g, mul_one, L.seminormAt_apply,
            Real.sqrt_le_sqrt (hshort x hx g σ)]
        _ = (Fintype.card G : ℝ) ^ 2 * √B := by simp [pow_two, mul_assoc]
    have hB := (L.normSqAt_nonneg σ (ρ 1 x)).trans (hshort x hx 1 σ)
    calc
      _ = L.seminormAt σ (P x) ^ 2 := (L.seminormAt_sq σ _).symm
      _ ≤ ((Nat.card G : ℝ) ^ 2 * √B) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, Real.sq_sqrt hB]

end TauCeti.TwistedLattice
