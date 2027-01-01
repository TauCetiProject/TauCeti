/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Range
public import TauCeti.Algebra.Group.Hom.Lift

/-!
# Factoring the restriction of a homomorphism to a subgroup

Let `φ : G →* Q` map a subgroup `S` of `G` onto a subgroup `T` of `Q`. A homomorphism `χ` out of `G`
that kills the elements of `S` in the kernel of `φ` restricts to `S` as a map that factors uniquely
through the surjection `S → T`. This file proves the factorization and describes the factored map
`ψ : T →* M`, characterized by `ψ (φ σ) = χ σ` for `σ ∈ S`.

## Main results

* `MonoidHom.existsUnique_forall_mem_apply_eq`: the factorization exists and is unique.
* `MonoidHom.range_eq_image_of_map_eq`: `ψ` has image `χ (S)`.
* `MonoidHom.finite_image_of_map_eq`: if `T` is finite, then so is `χ (S)`.
* `MonoidHom.apply_mul_apply_eq_apply_conj_mul_apply`: if `S` is normal, then conjugation by `φ w`
  on `T` corresponds to conjugation by `χ w`.
* `MonoidHom.apply_eq_apply_of_map_eq`: if `φ` factors as `π ∘ φ'`, then the factorization through
  `φ'` is the factorization through `φ` composed with `π`.
-/

public section

namespace MonoidHom

variable {G Q M : Type*} [Group G] [Group Q]

section Factorization

variable [MulOne M] {χ : G →* M} {φ : G →* Q} {S : Subgroup G} {T : Subgroup Q}
  (hST : S.map φ = T) {ψ : T →* M}
  (hψ : ∀ σ (hσ : σ ∈ S), ψ ⟨φ σ, hST ▸ Subgroup.mem_map_of_mem φ hσ⟩ = χ σ)
include hψ

/-- Every element of `T` lifts to an element of `S`, at which `χ` computes the factored map. -/
@[to_additive /-- Every element of `T` lifts to an element of `S`, at which `χ` computes the
factored map. -/]
private theorem exists_mem_apply_eq (τ : T) : ∃ σ ∈ S, φ σ = τ ∧ ψ τ = χ σ := by
  obtain ⟨σ, hσ, hστ⟩ := hST.ge τ.property
  exact ⟨σ, hσ, hστ, by rw [← hψ σ hσ]; exact congrArg ψ (Subtype.ext hστ.symm)⟩

/-- Let `φ : G →* Q` map a subgroup `S` onto `T`. If `ψ : T →* M` satisfies `ψ (φ σ) = χ σ` for
every `σ ∈ S`, then the image of `ψ` is the image of `S` under `χ`. -/
@[to_additive /-- Let `φ : G →+ Q` map an additive subgroup `S` onto `T`. If `ψ : T →+ M` satisfies
`ψ (φ σ) = χ σ` for every `σ ∈ S`, then the image of `ψ` is the image of `S` under `χ`. -/]
theorem range_eq_image_of_map_eq : Set.range ψ = χ '' S := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨τ, rfl⟩
    obtain ⟨σ, hσ, -, h⟩ := exists_mem_apply_eq hST hψ τ
    exact ⟨σ, hσ, h.symm⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨_, hψ σ hσ⟩

/-- Let `φ : G →* Q` map a normal subgroup `S` onto `T`, and let `ψ : T →* M` satisfy
`ψ (φ σ) = χ σ` for every `σ ∈ S`. Then conjugation by `φ w` on `T` corresponds to conjugation by
`χ w`: for `τ ∈ T`, `χ w * ψ τ = ψ (φ w * τ * (φ w)⁻¹) * χ w`. -/
@[to_additive /-- Let `φ : G →+ Q` map a normal additive subgroup `S` onto `T`, and let
`ψ : T →+ M` satisfy `ψ (φ σ) = χ σ` for every `σ ∈ S`. Then conjugation by `φ w` on `T`
corresponds to conjugation by `χ w`: for `τ ∈ T`, `χ w + ψ τ = ψ (φ w + τ + -φ w) + χ w`. -/]
theorem apply_mul_apply_eq_apply_conj_mul_apply [hS : S.Normal] (w : G) (τ : T)
    (h : φ w * τ * (φ w)⁻¹ ∈ T) : χ w * ψ τ = ψ ⟨φ w * τ * (φ w)⁻¹, h⟩ * χ w := by
  obtain ⟨σ, hσ, hστ, hτ⟩ := exists_mem_apply_eq hST hψ τ
  have hconj : ψ ⟨φ w * τ * (φ w)⁻¹, h⟩ = χ (w * σ * w⁻¹) := by
    rw [← hψ _ (hS.conj_mem σ hσ w)]
    exact congrArg ψ (Subtype.ext (by simp [hστ]))
  rw [hτ, hconj, ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- **Change of quotient.** Let `φ' : G →* Q'` and `φ : G →* Q` map a subgroup `S` onto `T'` and
`T`, and let `π : Q' →* Q` satisfy `π (φ' σ) = φ σ` for `σ ∈ S`. If `ψ'` and `ψ` are the
factorizations of `χ` on `S` through `T'` and `T`, then `ψ' τ = ψ (π τ)` for every `τ ∈ T'`. -/
@[to_additive /-- **Change of quotient.** Let `φ' : G →+ Q'` and `φ : G →+ Q` map an additive
subgroup `S` onto `T'` and `T`, and let `π : Q' →+ Q` satisfy `π (φ' σ) = φ σ` for `σ ∈ S`. If `ψ'`
and `ψ` are the factorizations of `χ` on `S` through `T'` and `T`, then `ψ' τ = ψ (π τ)` for every
`τ ∈ T'`. -/]
theorem apply_eq_apply_of_map_eq {Q' : Type*} [Group Q'] {φ' : G →* Q'} {T' : Subgroup Q'}
    (hST' : S.map φ' = T') {ψ' : T' →* M}
    (hψ' : ∀ σ (hσ : σ ∈ S), ψ' ⟨φ' σ, hST' ▸ Subgroup.mem_map_of_mem φ' hσ⟩ = χ σ)
    {π : Q' →* Q} (hπ : ∀ σ ∈ S, π (φ' σ) = φ σ) (τ : T') (h : π τ ∈ T) :
    ψ' τ = ψ ⟨π τ, h⟩ := by
  obtain ⟨σ, hσ, hστ, hτ⟩ := exists_mem_apply_eq hST' hψ' τ
  rw [hτ, ← hψ σ hσ]
  exact congrArg ψ (Subtype.ext ((hπ σ hσ).symm.trans (congrArg π hστ)))

end Factorization

variable [Monoid M]

/-- Let `φ : G →* Q` map a subgroup `S` onto `T`. If `χ` kills the elements of `S` in the kernel of
`φ`, then the restriction of `χ` to `S` factors uniquely through `S → T`: there is a unique
`ψ : T →* M` with `ψ (φ σ) = χ σ` for every `σ ∈ S`. The target may be any monoid. -/
@[to_additive /-- Let `φ : G →+ Q` map an additive subgroup `S` onto `T`. If `χ` kills the
elements of `S` in the kernel of `φ`, then the restriction of `χ` to `S` factors uniquely through
`S → T`: there is a unique `ψ : T →+ M` with `ψ (φ σ) = χ σ` for every `σ ∈ S`. The target may be
any additive monoid. -/]
theorem existsUnique_forall_mem_apply_eq
    (χ : G →* M) (φ : G →* Q) {S : Subgroup G} {T : Subgroup Q} (hST : S.map φ = T)
    (hχ : φ.ker ⊓ S ≤ χ.ker) :
    ∃! ψ : T →* M, ∀ σ (hσ : σ ∈ S), ψ ⟨φ σ, hST ▸ Subgroup.mem_map_of_mem φ hσ⟩ = χ σ := by
  -- The surjection `S → T` given by `φ`.
  let r : S →* T := (MulEquiv.subgroupCongr hST).toMonoidHom.comp (φ.subgroupMap S)
  have hr (σ : S) : r σ = ⟨φ σ, hST ▸ Subgroup.mem_map_of_mem φ σ.property⟩ :=
    Subtype.ext (by simp [r])
  have hrs : Function.Surjective r :=
    (MulEquiv.subgroupCongr hST).surjective.comp (φ.subgroupMap_surjective S)
  have hker : r.ker ≤ (χ.comp S.subtype).ker := fun σ hσ ↦ by
    have h1 : φ σ = 1 := by simpa [hr, Subtype.ext_iff] using hσ
    simpa using hχ ⟨h1, σ.property⟩
  obtain ⟨ψ, hψ, huniq⟩ := (existsUnique_comp_eq_iff_ker_le _ r hrs).2 hker
  refine ⟨ψ, fun σ hσ ↦ ?_, fun ψ' hψ' ↦ huniq ψ' (MonoidHom.ext fun σ ↦ ?_)⟩
  · rw [← hr ⟨σ, hσ⟩, ← comp_apply, hψ, comp_apply, Subgroup.coe_subtype]
  · rw [comp_apply, hr, comp_apply, Subgroup.coe_subtype]
    exact hψ' σ σ.property

/-- Let `φ : G →* Q` map a subgroup `S` onto a finite subgroup `T`. If `χ` kills the elements of `S`
in the kernel of `φ`, then `χ` takes finitely many values on `S`. -/
@[to_additive /-- Let `φ : G →+ Q` map an additive subgroup `S` onto a finite additive subgroup `T`.
If `χ` kills the elements of `S` in the kernel of `φ`, then `χ` takes finitely many values on
`S`. -/]
theorem finite_image_of_map_eq {χ : G →* M} {φ : G →* Q} {S : Subgroup G} {T : Subgroup Q}
    [Finite T] (hST : S.map φ = T) (hχ : φ.ker ⊓ S ≤ χ.ker) : (χ '' S).Finite := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_forall_mem_apply_eq χ φ hST hχ
  rw [← range_eq_image_of_map_eq hST hψ]
  exact Set.finite_range ψ

end MonoidHom
