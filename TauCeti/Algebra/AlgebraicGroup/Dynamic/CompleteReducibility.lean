/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Closure
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Completely reducible subgroups of an affine group

Let `G` be an affine group over `k` and let `Γ` be a subgroup of `G(k)`. Each cocharacter `λ` of `G`
has the dynamic parabolic `P(λ)`, on which `lim_{t → 0} λ(t) g λ(t)⁻¹` exists, and the Levi
subgroup `Z(λ)`, the centralizer of `λ`. Conjugation by a point `p` of `P(λ)`
preserves `P(λ)` and gives the subgroup `Z(pλp⁻¹)` of `P(λ)`.

The subgroup `Γ` is **`G`-completely reducible** if, for each `P(λ)` that contains `Γ`, one of these
conjugates `Z(pλp⁻¹)` of `Z(λ)` contains `Γ`. This file proves that the condition is invariant under
conjugation, and that it holds exactly when, for each `P(λ)` that contains `Γ`, the limit map of
`P(λ)` agrees on `Γ` with conjugation by a point of `P(λ)`. For a subgroup with given generators it
is enough to test the generators.

The group `G` need not be connected or reductive. In general the condition concerns only the
conjugates of the Levi subgroup `Z(λ)` of the given cocharacter. It has its usual meaning when `k`
is an algebraically closed field and the identity component of `G` is reductive: then the
`Z(pλp⁻¹)` are all Levi subgroups of `P(λ)`. Over any field, `Γ` satisfies the condition exactly
when the group of rational points of its Zariski closure does, because `P(λ)` and `Z(λ)` are closed.

## Main definitions

* `Subgroup.IsGCompletelyReducible`: complete reducibility of a subgroup of `G(k)`.

## Main results

* `Subgroup.isGCompletelyReducible_map_conj_iff`: invariance under conjugation.
* `Subgroup.isGCompletelyReducible_iff_exists_limit_eq_conj`: the criterion by limits.
* `Subgroup.isGCompletelyReducible_iff_exists_unipotent_limit_eq_conj`: in the criterion by limits,
  a point of the unipotent subgroup `U(λ)` is enough.
* `Subgroup.isGCompletelyReducible_closure_range_iff`: the criterion for a family of generators.
* `Subgroup.isGCompletelyReducible_quotientPointsSubgroup_vanishingIdeal_iff`: over a field, a
  subgroup of `G(k)` is completely reducible exactly when its Zariski closure is.

## References

* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), §§2 and 6.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv BialgHom TauCeti TauCeti.Cocharacter

namespace Subgroup

variable {k H : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]

/-- A subgroup `Γ` of `G(k)` is **`G`-completely reducible** if, for each cocharacter `λ` with
`Γ ≤ P(λ)`, some conjugate `Z(pλp⁻¹)` of the Levi subgroup `Z(λ)` contains `Γ`, with `p` in
`P(λ)`. -/
def IsGCompletelyReducible (Γ : Subgroup (WithConv (H →ₐ[k] k))) : Prop :=
  ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
    ∃ p ∈ parabolic k l, Γ ≤ levi k (l.conjCocharacter p)

theorem isGCompletelyReducible_iff {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsGCompletelyReducible Γ ↔ ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      ∃ p ∈ parabolic k l, Γ ≤ levi k (l.conjCocharacter p) :=
  Iff.rfl

/-- The trivial subgroup is completely reducible. -/
@[simp]
theorem isGCompletelyReducible_bot :
    IsGCompletelyReducible (⊥ : Subgroup (WithConv (H →ₐ[k] k))) :=
  fun _ _ ↦ ⟨1, one_mem _, bot_le⟩

/-- Each subgroup of a commutative affine group is completely reducible. -/
theorem isGCompletelyReducible_of_isCocomm [Coalgebra.IsCocomm k H]
    (Γ : Subgroup (WithConv (H →ₐ[k] k))) : IsGCompletelyReducible Γ :=
  fun l _ ↦ ⟨1, one_mem _, by rw [levi_eq_top (A := k) (l := l.conjCocharacter 1)]; exact le_top⟩

/-- A conjugate of a completely reducible subgroup is completely reducible. -/
theorem IsGCompletelyReducible.map_conj {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (h : IsGCompletelyReducible Γ) (g : WithConv (H →ₐ[k] k)) :
    IsGCompletelyReducible (Γ.map (MulAut.conj g).toMonoidHom) := by
  intro l hl
  obtain ⟨p, hp, hΓ⟩ := h (l.conjCocharacter g⁻¹) fun x hx ↦ by
    rw [mem_parabolic_conjCocharacter_iff_inv_mul_mul_mem, inv_inv]
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
      hl (Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom hx)
  rw [mem_parabolic_conjCocharacter_iff_inv_mul_mul_mem, inv_inv] at hp
  refine ⟨g * p * g⁻¹, hp, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hΓ hx
  rw [conjCocharacter_conjCocharacter, mem_levi_conjCocharacter_iff_inv_mul_mul_mem] at hx'
  rw [mem_levi_conjCocharacter_iff_inv_mul_mul_mem]
  convert hx' using 1
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

/-- **Complete reducibility is invariant under conjugation.** -/
@[simp]
theorem isGCompletelyReducible_map_conj_iff (Γ : Subgroup (WithConv (H →ₐ[k] k)))
    (g : WithConv (H →ₐ[k] k)) :
    IsGCompletelyReducible (Γ.map (MulAut.conj g : WithConv (H →ₐ[k] k) →* WithConv (H →ₐ[k] k))) ↔
      IsGCompletelyReducible Γ := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_conj g⟩
  have h' := h.map_conj g⁻¹
  rw [Subgroup.map_conj_map_conj, inv_mul_cancel, map_one] at h'
  -- The automorphism `1` is the identity map by definition.
  have h1 : Γ.map (1 : MulAut (WithConv (H →ₐ[k] k))).toMonoidHom = Γ := Subgroup.map_id Γ
  rwa [h1] at h'

/-- **The criterion by limits.** A subgroup `Γ` is completely reducible exactly when, for each
`P(λ)` that contains `Γ`, the limit map agrees on `Γ` with conjugation by a point of `P(λ)`. -/
theorem isGCompletelyReducible_iff_exists_limit_eq_conj {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsGCompletelyReducible Γ ↔ ∀ (l : H →ₐc[k] LaurentPolynomial k) (hΓ : Γ ≤ parabolic k l),
      ∃ q ∈ parabolic k l, ∀ x (hx : x ∈ Γ), limit k l ⟨x, hΓ hx⟩ = q * x * q⁻¹ :=
  forall₂_congr fun l hΓ ↦ by
    simpa only [SetLike.coe_subset_coe, SetLike.mem_coe] using
      exists_subset_levi_conjCocharacter_iff (l := l) (S := Γ) (SetLike.coe_subset_coe.mpr hΓ)

/-- **The criterion by limits, with a unipotent conjugator.** A subgroup `Γ` is completely reducible
exactly when, for each `P(λ)` that contains `Γ`, the limit map agrees on `Γ` with conjugation by a
point of the unipotent subgroup `U(λ)`. -/
theorem isGCompletelyReducible_iff_exists_unipotent_limit_eq_conj
    {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsGCompletelyReducible Γ ↔ ∀ (l : H →ₐc[k] LaurentPolynomial k) (hΓ : Γ ≤ parabolic k l),
      ∃ u ∈ unipotent k l, ∀ x (hx : x ∈ Γ), limit k l ⟨x, hΓ hx⟩ = u * x * u⁻¹ :=
  forall₂_congr fun _ hΓ ↦
    (exists_subset_levi_conjCocharacter_tfae (SetLike.coe_subset_coe.mpr hΓ)).out 1 2

/-- The subgroup generated by a family `x` is completely reducible exactly when, for each `P(λ)`
that contains the family, the family of the limits is a conjugate of `x` by a point of `P(λ)`. -/
theorem isGCompletelyReducible_closure_range_iff {ι : Type*} (x : ι → WithConv (H →ₐ[k] k)) :
    IsGCompletelyReducible (Subgroup.closure (Set.range x)) ↔
      ∀ (l : H →ₐc[k] LaurentPolynomial k) (hx : ∀ i, x i ∈ parabolic k l),
        ∃ q ∈ parabolic k l, ∀ i, limit k l ⟨x i, hx i⟩ = q * x i * q⁻¹ := by
  simp only [isGCompletelyReducible_iff, Subgroup.closure_le]
  refine forall_congr' fun l ↦ ⟨fun h hx ↦ ?_, fun h hS ↦ ?_⟩
  · have hS : Set.range x ⊆ parabolic k l := Set.range_subset_iff.mpr hx
    obtain ⟨q, hq, hlim⟩ := (exists_subset_levi_conjCocharacter_iff hS).mp (h hS)
    exact ⟨q, hq, fun i ↦ hlim _ ⟨i, rfl⟩⟩
  · obtain ⟨q, hq, hlim⟩ := h fun i ↦ hS ⟨i, rfl⟩
    exact (exists_subset_levi_conjCocharacter_iff hS).mpr
      ⟨q, hq, by rintro _ ⟨i, rfl⟩; exact hlim i⟩

section Closure

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A subgroup of `G(k)` is completely reducible exactly when the group of rational points of its
Zariski closure is: the subgroups `P(λ)` and `Z(λ)` are closed. -/
@[simp]
theorem isGCompletelyReducible_quotientPointsSubgroup_vanishingIdeal_iff
    (Γ : Subgroup (WithConv (H →ₐ[k] k))) :
    IsGCompletelyReducible (CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal Γ) (CommAlgCat.of k k)) ↔ IsGCompletelyReducible Γ := by
  have hle {J : HopfIdeal k H} {P : Subgroup (WithConv (H →ₐ[k] k))}
      (hJ : CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of k H) J (CommAlgCat.of k k) =
        P) : CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of k H)
          (HopfIdeal.vanishingIdeal Γ) (CommAlgCat.of k k) ≤ P ↔ Γ ≤ P := by
    subst hJ
    exact ⟨(HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal Γ).trans, fun h ↦
      CommHopfAlgCat.quotientPointsSubgroup_le_of_le _
        ((HopfIdeal.le_vanishingIdeal_iff Γ J).mpr h) _⟩
  rw [isGCompletelyReducible_iff, isGCompletelyReducible_iff]
  exact forall_congr' fun l ↦ imp_congr (hle (quotientPointsSubgroup_parabolicDefiningHopfIdeal l))
    (exists_congr fun p ↦ and_congr_right fun _ ↦
      hle (quotientPointsSubgroup_leviDefiningHopfIdeal (l.conjCocharacter p) (.of k k)))

end Closure

end Subgroup
