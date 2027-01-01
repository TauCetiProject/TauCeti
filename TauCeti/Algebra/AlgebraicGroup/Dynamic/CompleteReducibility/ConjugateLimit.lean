/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.ClosedOrbit

/-!
# Complete reducibility and conjugacy with limits

Let `G` be an affine group of finite type over an algebraically closed field `k`, and let `Γ` be a
subgroup of `G(k)`. By definition, `Γ` is completely reducible if it is contained in a Levi subgroup
of each dynamic parabolic subgroup `P(λ)` that contains it. Equivalently, on `Γ` the limit map of
`P(λ)` is the conjugation by a point of the unipotent subgroup `U(λ)`. This file proves that the
conjugation by any point of `G(k)` is enough. So `Γ` is completely reducible if and only if, for
each `P(λ)` that contains `Γ`, the limit map on `Γ` is the conjugation by a point of `G(k)`.

The group `G` does not need to be connected, reductive or reduced, and `Γ` does not need to be
finitely generated.

## Main results

* `Subgroup.isGCompletelyReducible_iff_exists_limit_eq_conj_of_isAlgClosed`: the criterion.

## References

* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), 177–218.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.CrossedCocycle

namespace Subgroup

universe u

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **Complete reducibility and conjugacy with limits.** A subgroup `Γ` of `G(k)` is completely
reducible exactly when, for each `P(λ)` that contains `Γ`, the limit map agrees on `Γ` with the
conjugation by a point of `G(k)`. In `Subgroup.isGCompletelyReducible_iff_exists_limit_eq_conj`,
which holds over every commutative semiring, the point must be in `P(λ)`. -/
theorem isGCompletelyReducible_iff_exists_limit_eq_conj_of_isAlgClosed
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    Γ.IsGCompletelyReducible ↔ ∀ (l : H →ₐc[k] LaurentPolynomial k) (hΓ : Γ ≤ parabolic k l),
      ∃ g : WithConv (H →ₐ[k] k), ∀ x (hx : x ∈ Γ), limit k l ⟨x, hΓ hx⟩ = g * x * g⁻¹ := by
  refine ⟨fun h l hΓ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨q, -, hq⟩ := isGCompletelyReducible_iff_exists_limit_eq_conj.mp h l hΓ
    exact ⟨q, hq⟩
  -- The inclusion of `Γ` is a crossed cocycle for the trivial action of `Γ` on `G`.
  let G := _root_.CommHopfAlgCat.of k H
  let ρ : PUnit.{u + 1} →* CategoryTheory.Aut G := 1
  have hact (γ : Γ) (x : WithConv (H →ₐ[k] k)) :
      (CommHopfAlgCat.pointsAction ρ k).comp (1 : Γ →* PUnit.{u + 1}) γ x = x := by
    rw [MonoidHom.comp_one, _root_.one_apply, MulAut.one_apply]
  let c : CrossedCocycle ((CommHopfAlgCat.pointsAction ρ k).comp (1 : Γ →* PUnit.{u + 1})) :=
    .ofMonoidHom Γ.subtype fun γ _ ↦ hact γ _
  have hcΓ (x : Γ) : c x = x := CrossedCocycle.ofMonoidHom_apply _ _ x
  have hc : c.IsSemisimple ↔ Γ.IsGCompletelyReducible := by
    rw [isSemisimple_iff_isGCompletelyReducible_range (φ := Γ.subtype) (MonoidHom.comp_one ρ) hcΓ,
      Subgroup.range_subtype]
  refine hc.mp (isSemisimple_iff_exists_smul_eq_of_isAlgClosed.mpr fun l d hd ↦ ?_)
  rw [isCocharacterLimit_iff_of_comp_eq fun _ ↦ by ext; simp [ρ]] at hd
  simp only [hcΓ] at hd
  obtain ⟨g, hg⟩ := h l fun x hx ↦ (hd ⟨x, hx⟩).1
  refine ⟨g, CrossedCocycle.ext fun x ↦ ?_⟩
  rw [CrossedCocycle.smul_apply, hact, hcΓ, ← (hd x).2, hg x x.property]

end Subgroup
