/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.IndexMap.Exact
public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Exact

/-!
# Split exactness of the operator `K₀`-group

For a split extension `0 → J → A → Q → 0` of C⋆-algebras, the homomorphism `K₀(J) → K₀(A)` is
injective (`TauCeti.UnitizationKZero.map_injective_of_exact_of_comp_eq_id`): `K₁(A) → K₁(Q)` is
surjective, so the index map `K₁(Q) → K₀(J)` vanishes.

It follows that a morphism of split extensions which is an isomorphism on `K₀` of the middle terms
and of the quotients is one on `K₀` of the ideals
(`TauCeti.UnitizationKZero.map_bijective_of_bijective_of_injective_of_split_exact`).

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  8.1.5.
-/

public section

noncomputable section

namespace TauCeti

namespace UnitizationKZero

section Split

variable {J A Q : Type*} [NonUnitalRing J] [StarRing J] [Module ℂ J] [IsScalarTower ℂ J J]
  [SMulCommClass ℂ J J] [StarModule ℂ J] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra Q]

/-- **Split exactness of `K₀`, injectivity.** If the quotient map `π : A → Q` of an extension
`0 → J → A → Q → 0` has a star homomorphism `s` as a section, `K₀(J) → K₀(A)` is injective. -/
theorem map_injective_of_exact_of_comp_eq_id {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] A}
    (hι : Function.Injective ι) (h : Function.Exact ι π)
    (hs : π.comp s = NonUnitalStarAlgHom.id ℂ Q) : Function.Injective (map ι) := by
  have hπ : Function.Surjective π := fun q ↦ ⟨s q, DFunLike.congr_fun hs q⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  rw [← AddMonoidHom.mem_ker, ← UnitizationKOne.range_indexMap_eq_ker_map hι hπ h] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [← AddMonoidHom.mem_ker, ← UnitizationKOne.range_map_eq_ker_indexMap hι hπ h]
  refine ⟨Additive.ofMul (UnitizationKOne.map s y.toMul), ?_⟩
  have := DFunLike.congr_fun (UnitizationKOne.map_comp π s) y.toMul
  rw [hs, UnitizationKOne.map_id] at this
  exact congrArg Additive.ofMul this.symm

/-- **Comparison of split extensions.** A morphism of extensions of C⋆-algebras with split
quotient maps that induces a bijection on `K₀` of the middle terms and an injection on `K₀` of the
quotients induces a bijection on `K₀` of the ideals. -/
theorem map_bijective_of_bijective_of_injective_of_split_exact {J' A' Q' : Type*}
    [NonUnitalRing J'] [StarRing J'] [Module ℂ J'] [IsScalarTower ℂ J' J'] [SMulCommClass ℂ J' J']
    [StarModule ℂ J'] [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra Q']
    {ι : J →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] Q} {s : Q →⋆ₙₐ[ℂ] A}
    {ι' : J' →⋆ₙₐ[ℂ] A'} {π' : A' →⋆ₙₐ[ℂ] Q'} {s' : Q' →⋆ₙₐ[ℂ] A'}
    (hι : Function.Injective ι) (h : Function.Exact ι π) (hs : π.comp s = .id ℂ Q)
    (hι' : Function.Injective ι') (h' : Function.Exact ι' π') (hs' : π'.comp s' = .id ℂ Q')
    {α : J →⋆ₙₐ[ℂ] J'} {β : A →⋆ₙₐ[ℂ] A'} {γ : Q →⋆ₙₐ[ℂ] Q'}
    (hαβ : ι'.comp α = β.comp ι) (hβγ : π'.comp β = γ.comp π)
    (hβ : Function.Bijective (map β)) (hγ : Function.Injective (map γ)) :
    Function.Bijective (map α) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    refine (injective_iff_map_eq_zero _).1 (map_injective_of_exact_of_comp_eq_id hι h hs) x ?_
    refine (injective_iff_map_eq_zero _).1 hβ.1 _ ?_
    rw [map_map, ← hαβ, ← map_map, hx, _root_.map_zero]
  · intro y
    obtain ⟨z, hz⟩ := hβ.2 (map ι' y)
    have hz' : z ∈ (map π).ker := by
      refine (injective_iff_map_eq_zero _).1 hγ _ ?_
      have h₀ : π'.comp ι' = 0 := NonUnitalStarAlgHom.ext h'.apply_apply_eq_zero
      rw [map_map, ← hβγ, ← map_map, hz, map_map, h₀, map_zero, zero_apply]
    rw [← range_map_eq_ker_map hι (fun q ↦ ⟨s q, DFunLike.congr_fun hs q⟩) h] at hz'
    obtain ⟨x, rfl⟩ := hz'
    refine ⟨x, map_injective_of_exact_of_comp_eq_id hι' h' hs' ?_⟩
    rw [map_map, hαβ, ← map_map, hz]

end Split

end UnitizationKZero

end TauCeti
