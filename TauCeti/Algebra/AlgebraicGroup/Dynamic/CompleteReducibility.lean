/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation

/-!
# Completely reducible subgroups of an affine group

Let `G` be an affine group over `k` and let `Γ` be a subgroup of `G(k)`. Each cocharacter `λ` of `G`
has the dynamic parabolic `P(λ)`, on which `lim_{t → 0} λ(t) g λ(t)⁻¹` exists, and the Levi
subgroup `Z(λ)`, the centralizer of `λ`. The other Levi subgroups of `P(λ)` are `Z(pλp⁻¹)` for `p`
in `P(λ)`.

The subgroup `Γ` is **`G`-completely reducible** if each `P(λ)` that contains `Γ` has a Levi
subgroup `Z(pλp⁻¹)` that contains `Γ`. This file proves that the condition is invariant under
conjugation, and that it holds exactly when, for each `P(λ)` that contains `Γ`, the limit map of
`P(λ)` agrees on `Γ` with conjugation by a point of `P(λ)`. For a subgroup with given generators it
is enough to test the generators.

The group `G` need not be connected or reductive. The definition uses points over `k`, so it has its
usual meaning when `k` is an algebraically closed field. In that case `Γ` satisfies the condition
exactly when its Zariski closure does, because `P(λ)` and `Z(λ)` are closed.

## Main definitions

* `TauCeti.IsGCompletelyReducible`: complete reducibility of a subgroup of `G(k)`.

## Main results

* `TauCeti.isGCompletelyReducible_map_conj_iff`: invariance under conjugation.
* `TauCeti.isGCompletelyReducible_iff_exists_limit_eq_conj`: the criterion by limits.
* `TauCeti.isGCompletelyReducible_closure_range_iff`: the criterion for a family of generators.

## References

* M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
  (2005), §§2 and 6.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv BialgHom TauCeti.Cocharacter

namespace TauCeti

variable {k H : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H]

/-- A subgroup `Γ` of `G(k)` is **`G`-completely reducible** if, for each cocharacter `λ` with
`Γ ≤ P(λ)`, some Levi subgroup `Z(pλp⁻¹)` of `P(λ)` contains `Γ`, with `p` in `P(λ)`. -/
def IsGCompletelyReducible (Γ : Subgroup (WithConv (H →ₐ[k] k))) : Prop :=
  ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
    ∃ p ∈ parabolic k l, Γ ≤ levi k (l.conjCocharacter p)

theorem isGCompletelyReducible_iff {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsGCompletelyReducible Γ ↔ ∀ l : H →ₐc[k] LaurentPolynomial k, Γ ≤ parabolic k l →
      ∃ p ∈ parabolic k l, Γ ≤ levi k (l.conjCocharacter p) :=
  Iff.rfl

private theorem mapValue_ofId_self (g : WithConv (H →ₐ[k] k)) :
    AlgHom.mapValue (H := H) (Algebra.ofId k k) g = g := by
  ext h
  simp

private theorem mem_parabolic_conj {l : H →ₐc[k] LaurentPolynomial k} {g x : WithConv (H →ₐ[k] k)} :
    x ∈ parabolic k (l.conjCocharacter g) ↔ g⁻¹ * x * g ∈ parabolic k l := by
  rw [mem_parabolic_conjCocharacter_iff, mapValue_ofId_self]

private theorem mem_levi_conj {l : H →ₐc[k] LaurentPolynomial k} {g x : WithConv (H →ₐ[k] k)} :
    x ∈ levi k (l.conjCocharacter g) ↔ g⁻¹ * x * g ∈ levi k l := by
  rw [mem_levi_conjCocharacter_iff, mapValue_ofId_self]

/-- The trivial subgroup is completely reducible. -/
@[simp]
theorem isGCompletelyReducible_bot :
    IsGCompletelyReducible (⊥ : Subgroup (WithConv (H →ₐ[k] k))) :=
  fun _ _ ↦ ⟨1, one_mem _, bot_le⟩

/-- Each subgroup of a commutative affine group is completely reducible. -/
theorem IsGCompletelyReducible.of_isCocomm [Coalgebra.IsCocomm k H]
    (Γ : Subgroup (WithConv (H →ₐ[k] k))) : IsGCompletelyReducible Γ :=
  fun l _ ↦ ⟨1, one_mem _, by rw [levi_eq_top (A := k) (l := l.conjCocharacter 1)]; exact le_top⟩

/-- A conjugate of a completely reducible subgroup is completely reducible. -/
theorem IsGCompletelyReducible.map_conj {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (h : IsGCompletelyReducible Γ) (g : WithConv (H →ₐ[k] k)) :
    IsGCompletelyReducible (Γ.map (MulAut.conj g).toMonoidHom) := by
  intro l hl
  obtain ⟨p, hp, hΓ⟩ := h (l.conjCocharacter g⁻¹) fun x hx ↦ by
    rw [mem_parabolic_conj, inv_inv]
    exact hl (Subgroup.mem_map_of_mem _ hx)
  rw [mem_parabolic_conj, inv_inv] at hp
  refine ⟨g * p * g⁻¹, hp, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hΓ hx
  rw [conjCocharacter_conjCocharacter, mem_levi_conj] at hx'
  rw [mem_levi_conj]
  convert hx' using 1
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

/-- **Complete reducibility is invariant under conjugation.** -/
theorem isGCompletelyReducible_map_conj_iff {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (g : WithConv (H →ₐ[k] k)) :
    IsGCompletelyReducible (Γ.map (MulAut.conj g).toMonoidHom) ↔ IsGCompletelyReducible Γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_conj g⟩
  convert h.map_conj g⁻¹ using 1
  ext x
  simp [Subgroup.mem_map, mul_assoc]

/-- A subgroup of `P(λ)` lies in a Levi subgroup `Z(pλp⁻¹)` of `P(λ)` exactly when the limit map
of `P(λ)` agrees on it with conjugation by a point of `P(λ)`. -/
theorem exists_le_levi_conjCocharacter_iff {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    {l : H →ₐc[k] LaurentPolynomial k} (hΓ : Γ ≤ parabolic k l) :
    (∃ p ∈ parabolic k l, Γ ≤ levi k (l.conjCocharacter p)) ↔
      ∃ q ∈ parabolic k l, ∀ x (hx : x ∈ Γ), limit k l ⟨x, hΓ hx⟩ = q * x * q⁻¹ := by
  constructor
  · rintro ⟨p, hp, hle⟩
    refine ⟨limit k l ⟨p, hp⟩ * p⁻¹,
      mul_mem (levi_le_parabolic (limit_mem_levi _)) (inv_mem hp), fun x hx ↦ ?_⟩
    have hy := mem_levi_conj.mp (hle hx)
    have hxy : (⟨x, hΓ hx⟩ : parabolic k l) =
        ⟨p, hp⟩ * ⟨p⁻¹ * x * p, levi_le_parabolic hy⟩ * ⟨p, hp⟩⁻¹ :=
      Subtype.ext (by simp [mul_assoc])
    rw [hxy, map_mul, map_mul, map_inv, limit_of_mem_levi hy]
    group
  · rintro ⟨q, hq, h⟩
    refine ⟨q⁻¹, inv_mem hq, fun x hx ↦ ?_⟩
    rw [mem_levi_conj, inv_inv, ← h x hx]
    exact limit_mem_levi _

/-- **The criterion by limits.** A subgroup `Γ` is completely reducible exactly when, for each
`P(λ)` that contains `Γ`, the limit map agrees on `Γ` with conjugation by a point of `P(λ)`. -/
theorem isGCompletelyReducible_iff_exists_limit_eq_conj {Γ : Subgroup (WithConv (H →ₐ[k] k))} :
    IsGCompletelyReducible Γ ↔ ∀ (l : H →ₐc[k] LaurentPolynomial k) (hΓ : Γ ≤ parabolic k l),
      ∃ q ∈ parabolic k l, ∀ x (hx : x ∈ Γ), limit k l ⟨x, hΓ hx⟩ = q * x * q⁻¹ :=
  forall₂_congr fun _ hΓ ↦ exists_le_levi_conjCocharacter_iff hΓ

/-- The subgroup generated by a family `x` is completely reducible exactly when, for each `P(λ)`
that contains the family, the family of the limits is a conjugate of `x` by a point of `P(λ)`. -/
theorem isGCompletelyReducible_closure_range_iff {ι : Type*} (x : ι → WithConv (H →ₐ[k] k)) :
    IsGCompletelyReducible (Subgroup.closure (Set.range x)) ↔
      ∀ (l : H →ₐc[k] LaurentPolynomial k) (hx : ∀ i, x i ∈ parabolic k l),
        ∃ q ∈ parabolic k l, ∀ i, limit k l ⟨x i, hx i⟩ = q * x i * q⁻¹ := by
  rw [isGCompletelyReducible_iff]
  have hle (K : Subgroup (WithConv (H →ₐ[k] k))) :
      Subgroup.closure (Set.range x) ≤ K ↔ ∀ i, x i ∈ K := by
    rw [Subgroup.closure_le, Set.range_subset_iff]
    rfl
  constructor
  · intro h l hx
    have hΓ := (hle _).mpr hx
    obtain ⟨q, hq, hlim⟩ := (exists_le_levi_conjCocharacter_iff hΓ).mp (h l hΓ)
    exact ⟨q, hq, fun i ↦ hlim _ (Subgroup.subset_closure ⟨i, rfl⟩)⟩
  · intro h l hΓ
    obtain ⟨q, hq, hlim⟩ := h l ((hle _).mp hΓ)
    refine ⟨q⁻¹, inv_mem hq, (hle _).mpr fun i ↦ ?_⟩
    rw [mem_levi_conj, inv_inv, ← hlim i]
    exact limit_mem_levi _

end TauCeti
