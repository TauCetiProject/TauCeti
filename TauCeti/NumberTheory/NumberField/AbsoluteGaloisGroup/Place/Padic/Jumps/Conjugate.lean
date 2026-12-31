/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps
public import TauCeti.RingTheory.Valuation.Ramification.Comap

import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Conjugate

/-!
# Local data and Hodge–Tate jumps at conjugate places

Let `c : Ω' ≃+* Ω` be an isomorphism of algebraically closed fields, normal over the subfields `E'`
and `E`, and let `φ : Gal(Ω'/E') →* Gal(Ω/E)` satisfy `φ g (c x) = c (g x)`. If `A` is a place of
`Ω` and `L` a local datum at `A`, then `L ∘ c` is a local datum at the place `c⁻¹(A)` of `Ω'`. This
file compares the homomorphisms to `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` and the complex embeddings that belong to `L`
and `L ∘ c`, and deduces how the Hodge–Tate jumps at `A` and at `c⁻¹(A)` are related.

Two cases are `c = 1`, where `φ` is the inclusion of the Galois group of an extension `E'` of `E`,
and `E' = E`, where `c` is an automorphism of `Ω` that maps `E` to itself.

## Main results

* `TauCeti.GaloisRep.PadicPlaceEmbedding.toGal_comap`: the homomorphism from the decomposition group
  of `c⁻¹(A)` to `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` given by `L ∘ c` is that of `L` after `φ`.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.range_toGal_comp_decompositionSubgroupComap_mem_nhds` and
  `TauCeti.GaloisRep.PadicPlaceEmbedding.nhds_one_eq_comap_toGal_comp_decompositionSubgroupComap`:
  the image of that homomorphism is a neighbourhood of `1` if `E'` is a number field, and the
  neighbourhoods of `1` in the decomposition group of `c⁻¹(A)` are pulled back along it.
* `TauCeti.GaloisRep.PadicPlaceEmbedding.range_decompositionSubgroupComap_mem_comap`: if `E'` is a
  number field, the image under `φ` of the decomposition group of `c⁻¹(A)` contains the elements of
  that of `A` whose image under `L` is near `1`.
* `TauCeti.GaloisRep.JumpsRelAt.of_comap_equiv`: if `E'` is a number field, `i : E → E'` is
  compatible with `c`, and a linear equivalence intertwines `ρ ∘ φ` and `ρ'` near `1`, then a
  comparison of the jumps of `ρ'` at `c⁻¹(A)` with the multisets `J (σ ∘ i)` gives the same
  comparison of the jumps of `ρ` at `A` with `J`.

## References

`JumpsRelAt.of_comap_equiv` is adapted from `New.GaloisRep.jumpsRelAt_of_retract` in
`src/Lib/GaloisRep/Main/LocalConditions.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). The source has
matrices in place of the linear equivalence, and one field `Ω`.
-/

public section

open Topology

namespace TauCeti.GaloisRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω Ω' : Type*} [Field Ω] [Field Ω'] {A : ValuationSubring Ω}
  {E E' : Type*} [Field E] [Field E'] [Algebra E Ω] [Algebra E' Ω']
  (L : PadicPlaceEmbedding ℓ A) (c : Ω' ≃+* Ω)

/-- If `i : E → E'` is compatible with `c : Ω' ≃+* Ω`, the complex embedding of `E'` given by the
local datum `L ∘ c` restricts along `i` to the complex embedding of `E` given by `L`. -/
theorem PadicPlaceEmbedding.complexEmbedding_comap_comp {i : E →+* E'}
    (hi : ∀ x, c (algebraMap E' Ω' (i x)) = algebraMap E Ω x) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) :
    ((L.comap (c : Ω' →+* Ω)).complexEmbedding E' ι g).comp i = L.complexEmbedding E ι g := by
  ext x
  simp [hi]

variable [Normal E Ω] [IsAlgClosed Ω] [Normal E' Ω'] [IsAlgClosed Ω']
  {φ : (Ω' ≃ₐ[E'] Ω') →* (Ω ≃ₐ[E] Ω)} (hφ : ∀ g x, φ g (c x) = c (g x))

/-- **The map to the local Galois group at a conjugate place.** For the local datum `L ∘ c` at
`c⁻¹(A)`, the map of the decomposition group of `c⁻¹(A)` to `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` is that of `L` after
the map `φ` of decomposition groups. -/
theorem PadicPlaceEmbedding.toGal_comap :
    (L.comap (c : Ω' →+* Ω)).toGal E' =
      (L.toGal E).comp (A.decompositionSubgroupComap c φ hφ) := by
  obtain ⟨e, rfl⟩ := L
  generalize hL' : PadicPlaceEmbedding.comap (ℓ := ℓ) _ (c : Ω' →+* Ω) = L'
  obtain ⟨e', he'⟩ := L'
  obtain rfl : e.comp (c : Ω' →+* Ω) = e' := by simpa using congrArg PadicPlaceEmbedding.e hL'
  ext1 g
  rw [toGal_apply, MonoidHom.comp_apply, toGal_apply,
    PadicAlgCl.decompositionSubgroupEquiv_comp_ringEquiv E E' e c hφ]
  -- both sides are `decompositionSubgroupEquiv E e` at an element with underlying map `φ g`
  refine congrArg (fun x ↦ (PadicAlgCl.decompositionSubgroupEquiv E e x).val) (Subtype.ext ?_)
  simp only [ValuationSubring.coe_decompositionSubgroupComap, MulEquiv.subgroupCongr_apply]

/-- For a number field `E'`, the image in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` of the decomposition group of `c⁻¹(A)`,
under `φ` followed by the map of a local datum at `A`, is a neighbourhood of `1`. -/
theorem PadicPlaceEmbedding.range_toGal_comp_decompositionSubgroupComap_mem_nhds [NumberField E'] :
    Set.range ((L.toGal E).comp (A.decompositionSubgroupComap c φ hφ)) ∈ 𝓝 1 := by
  rw [← L.toGal_comap c hφ]
  exact ((L.comap (c : Ω' →+* Ω)).isOpenEmbedding_toGal E').isOpen_range.mem_nhds ⟨1, map_one _⟩

/-- The neighbourhoods of `1` in the decomposition group of `c⁻¹(A)` are pulled back from
`Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` along `φ` followed by the map of a local datum at `A`. -/
theorem PadicPlaceEmbedding.nhds_one_eq_comap_toGal_comp_decompositionSubgroupComap :
    𝓝 (1 : (A.comap (c : Ω' →+* Ω)).decompositionSubgroup E') =
      (𝓝 1).comap ((L.toGal E).comp (A.decompositionSubgroupComap c φ hφ)) := by
  rw [← L.toGal_comap c hφ, (L.comap (c : Ω' →+* Ω)).nhds_one_eq_comap_toGal E']

/-- For a number field `E'`, the image under `φ` of the decomposition group of `c⁻¹(A)` contains all
elements of the decomposition group of `A` whose image under a local datum at `A` is near `1`. -/
theorem PadicPlaceEmbedding.range_decompositionSubgroupComap_mem_comap [NumberField E'] :
    Set.range (A.decompositionSubgroupComap c φ hφ) ∈ (𝓝 1).comap (L.toGal E) := by
  have h := L.range_toGal_comp_decompositionSubgroupComap_mem_nhds c hφ
  rw [MonoidHom.coe_comp, Set.range_comp] at h
  exact ⟨_, h, (Set.preimage_image_eq _ (L.toGal_injective E)).le⟩

variable {V V' : Type*} [AddCommMonoid V] [Module (PadicAlgCl ℓ) V] [AddCommMonoid V']
  [Module (PadicAlgCl ℓ) V'] {ρ : Representation (PadicAlgCl ℓ) (Ω ≃ₐ[E] Ω) V}
  {ρ' : Representation (PadicAlgCl ℓ) (Ω' ≃ₐ[E'] Ω') V'}

include hφ in
/-- **Jumps descend along a conjugation of places.** Let `E'` be a number field, let `i : E → E'` be
compatible with `c`, and let `e : V ≃ V'` be a linear equivalence such that, for every `v`,
`e (ρ (φ g) v) = ρ' g (e v)` for the `g` near `1` in the decomposition group of `c⁻¹(A)`. If the
jumps of `ρ'` at `c⁻¹(A)` are related by `R` to the multisets `J (σ ∘ i)`, for `σ : E' → ℂ`, then
the jumps of `ρ` at `A` are related by `R` to `J`. With `R` equality these are the exact jumps, and
with `R = OccursIn`, that is `R m n = (m ≠ 0 → n ≠ 0)`, the statement is that every member of `J`
occurs. -/
theorem JumpsRelAt.of_comap_equiv [NumberField E'] {ι : ℂ ≃+* PadicAlgCl ℓ} {R : ℕ → ℕ → Prop}
    {J : (E →+* ℂ) → Multiset ℤ} {i : E →+* E'}
    (hi : ∀ x, c (algebraMap E' Ω' (i x)) = algebraMap E Ω x)
    (h : JumpsRelAt E' ρ' (A.comap (c : Ω' →+* Ω)) ι R fun σ ↦ J (σ.comp i))
    (e : V ≃ₗ[PadicAlgCl ℓ] V')
    (he : ∀ v, ∀ᶠ g : (A.comap (c : Ω' →+* Ω)).decompositionSubgroup E' in 𝓝 1,
      e (ρ (φ g) v) = ρ' g (e v)) :
    JumpsRelAt E ρ A ι R J := by
  refine jumpsRelAt_iff.2 fun L g u ↦ ?_
  have hL := jumpsRelAt_iff.1 h (L.comap (c : Ω' →+* Ω)) g u
  simp only [L.nhds_one_eq_comap_toGal_comp_decompositionSubgroupComap c hφ] at he
  rw [L.complexEmbedding_comap_comp c hi, L.toGal_comap c hφ] at hL
  have hjump := PadicComplex.hodgeTateJump_of_linearEquiv
    (γ := (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp (g : PadicAlgCl ℓ →+* PadicAlgCl ℓ))
    (ρ' := (decompRep E ρ A).comp (A.decompositionSubgroupComap c φ hφ))
    (ρ := decompRep E' ρ' (A.comap (c : Ω' →+* Ω))) u e
    fun v ↦ (he v).mono fun g hg ↦ by simpa using hg
  rwa [← hjump, PadicComplex.hodgeTateJump_comp _ _ _ _
    (L.range_decompositionSubgroupComap_mem_comap c hφ)] at hL

end TauCeti.GaloisRep
