/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Jumps.Conjugate
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.LocalConditions

import TauCeti.FieldTheory.Galois.ConjugateEmbedding
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Functoriality
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Local conditions pass to retracts

Let `c : Ω' ≃+* Ω` be an isomorphism of algebraically closed fields, normal over a number field `E'`
and a field `E`, and let `φ : Gal(Ω'/E') →* Gal(Ω/E)` satisfy `φ g (c x) = c (g x)`. Let `ρ` and
`ρ'` be `ℓ`-adic representations of `Gal(Ω/E)` and `Gal(Ω'/E')`, and `A` a place of `Ω`. Suppose
that `ρ ∘ φ` is a retract of `ρ'` near `1`: there is an injective linear map `f : V → V'` with
`f (ρ (φ g) v) = ρ' g (f v)` for the `g` near `1` in the decomposition group of `c⁻¹(A)`. Over a
field, an injective map is the same as one with a linear left inverse, so in terms of matrices `f`
is a `P` with `P' P = 1` for some `P'`. Then the local conditions of `ρ'` at `c⁻¹(A)` give those of
`ρ` at `A`. Subrepresentations, restrictions to open subgroups and conjugate fields are special
cases.

The homomorphism `φ` is an open embedding, because `E'` is a number field
(`AlgEquiv.isOpenEmbedding_of_apply_apply_eq`), so near `1` every element of `Gal(Ω/E)` is some
`φ g`. Away from `ℓ`, the conditions on `ρ (φ g)` then follow from those on `ρ' g` by injectivity of
`f`. Above `ℓ`, a local datum `L` at `A` is carried to the local datum `L ∘ c` at `c⁻¹(A)`, and
potential `B_max`-admissibility and killing polynomials pass to subrepresentations.

## Main results

* `TauCeti.GaloisRep.IsFiniteTypeAt.of_comap_injective`: finite type passes to retracts.
* `TauCeti.GaloisRep.PolyKillsAt.of_comap_injective`: killing polynomials pass to retracts.

The corresponding statement about Hodge–Tate jumps needs an equivalence `f`, and is
`TauCeti.GaloisRep.JumpsRelAt.of_comap_equiv`.

## References

Adapted from `New.GaloisRep.isFiniteTypeAt_of_retract` and `New.GaloisRep.polyKillsAt_of_retract` in
`src/Lib/GaloisRep/Main/LocalConditions.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). The source has
matrices in place of the linear map and one field `Ω`, assumes for finite type that `φ` is an open
embedding, and asks for equivariance on a neighbourhood of `1` in `Gal(Ω'/E')`.
-/

public section

open Polynomial Topology

namespace TauCeti.GaloisRep

/-- If the natural number `n` is a unit at `A`, it is a unit at the place `f⁻¹(A)`. -/
private theorem valuation_comap_natCast_eq_one {F F' : Type*} [Field F] [Field F']
    {A : ValuationSubring F} (f : F' →+* F) {n : ℕ} (h : A.valuation (n : F) = 1) :
    (A.comap f).valuation (n : F') = 1 := by
  let _ := f.toAlgebra
  have key := ValuationSubring.valuation_algebraMap_le_iff (W := A) (V := A.comap f) rfl
  have h₁ := key n 1
  have h₂ := key 1 n
  simp only [map_natCast, map_one, h, le_refl, true_iff] at h₁ h₂
  exact le_antisymm h₁ h₂

variable {ℓ : ℕ} [Fact ℓ.Prime] {Ω Ω' : Type*} [Field Ω] [Field Ω'] {A : ValuationSubring Ω}
  {E E' : Type*} [Field E] [Field E'] [NumberField E'] [Algebra E Ω] [Algebra E' Ω']
  [Normal E Ω] [IsAlgClosed Ω] [Normal E' Ω'] [IsAlgClosed Ω']
  {V V' : Type*} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [Module ℤ_[ℓ] V]
  [IsScalarTower ℤ_[ℓ] (PadicAlgCl ℓ) V] [AddCommGroup V'] [Module (PadicAlgCl ℓ) V']
  [Module ℤ_[ℓ] V'] [IsScalarTower ℤ_[ℓ] (PadicAlgCl ℓ) V']
  {ρ : Representation (PadicAlgCl ℓ) (Ω ≃ₐ[E] Ω) V}
  {ρ' : Representation (PadicAlgCl ℓ) (Ω' ≃ₐ[E'] Ω') V'}
  (c : Ω' ≃+* Ω) {φ : (Ω' ≃ₐ[E'] Ω') →* (Ω ≃ₐ[E] Ω)} (hφ : ∀ g x, φ g (c x) = c (g x))
  (f : V →ₗ[PadicAlgCl ℓ] V') (hinj : Function.Injective f)
  (hf : ∀ᶠ g : (A.comap (c : Ω' →+* Ω)).decompositionSubgroup E' in 𝓝 1,
    ∀ v, f (ρ (φ g) v) = ρ' g (f v))
include hφ hinj hf

/-- **Finite type passes to retracts.** Let `E'` be a number field, and let `f : V → V'` be an
injective linear map that intertwines `ρ ∘ φ` and `ρ'` near `1` in the decomposition group of
`c⁻¹(A)`. If `ρ'` is of finite type at `c⁻¹(A)`, then `ρ` is of finite type at `A`. -/
theorem IsFiniteTypeAt.of_comap_injective
    (h : IsFiniteTypeAt E' ρ' (A.comap (c : Ω' →+* Ω))) : IsFiniteTypeAt E ρ A := by
  refine isFiniteTypeAt_iff.2 ⟨fun hℓ ↦ ?_, fun L ↦ ?_⟩
  · -- `φ` is open, so the elements of `Gal(Ω/E)` near `1` are the `φ g` with `g` near `1`
    have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap E' Ω').injective
    have : CharZero Ω := charZero_of_injective_ringHom (f := (c : Ω' →+* Ω)) c.injective
    have : CharZero E := (algebraMap E Ω).charZero
    have : Algebra.IsAlgebraic ℚ Ω' := .trans ℚ E' Ω'
    have : Algebra.IsAlgebraic ℚ Ω := c.toRatAlgEquiv.isAlgebraic
    have : Algebra.IsAlgebraic ℚ E := .tower_bot ℚ E Ω
    have hopen := AlgEquiv.isOpenEmbedding_of_apply_apply_eq c.toRatAlgEquiv φ hφ
    have h' := h.eventually_eq_one_of_mem_inertiaGroup
      (valuation_comap_natCast_eq_one (c : Ω' →+* Ω) hℓ)
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hf
    rw [← map_one φ, ← hopen.map_nhds_eq, Filter.eventually_map]
    filter_upwards [h', hf] with g hg hfg hI
    rw [A.inertiaGroup_algEquiv_eq_map_inertiaSubgroup, ← Subgroup.mem_comap,
      A.comap_map_inertiaSubgroup c φ hφ, Subgroup.mem_map] at hI
    obtain ⟨g, hgI, rfl⟩ := hI
    have hg1 : ρ' g = 1 := hg <| by
      rw [ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup]
      exact Subgroup.mem_map_of_mem _ hgI
    exact LinearMap.ext fun v ↦ hinj (by simpa [hg1] using hfg g rfl v)
  · rw [(L.comap (c : Ω' →+* Ω)).nhds_one_eq_comap_toGal E', L.toGal_comap c hφ] at hf
    have h' := h.isPotentiallyMaxAdmissible (L.comap (c : Ω' →+* Ω))
    have hj := ((L.comap (c : Ω' →+* Ω)).isOpenEmbedding_toGal E').isOpen_range.mem_nhds
      ⟨1, map_one _⟩
    rw [L.toGal_comap c hφ] at h' hj
    refine (isPotentiallyMaxAdmissible_comp_iff
      (L.range_decompositionSubgroupComap_mem_comap c hφ)).1
        (h'.of_injective (f := f.restrictScalars ℤ_[ℓ]) hj (hf.mono fun g hg v ↦ ?_) hinj)
    simpa [Representation.restrictScalars_apply] using hg v

/-- **Killing polynomials pass to retracts.** Let `E'` be a number field, and let `f : V → V'` be an
injective linear map that intertwines `ρ ∘ φ` and `ρ'` at `s`, and near `1` in the decomposition
group of `c⁻¹(A)`. A polynomial that kills `s` for `ρ'` at `c⁻¹(A)` kills `φ s` for `ρ` at `A`. -/
theorem PolyKillsAt.of_comap_injective {s : Ω' ≃ₐ[E'] Ω'} {P : (PadicAlgCl ℓ)[X]}
    (hs : ∀ v, f (ρ (φ s) v) = ρ' s (f v))
    (h : PolyKillsAt E' ρ' (A.comap (c : Ω' →+* Ω)) s P) : PolyKillsAt E ρ A (φ s) P := by
  refine polyKillsAt_iff.2 ⟨fun hℓ ↦ ?_, fun L hsA k hk ↦ ?_⟩
  · have h' := h.aeval_eq_zero (valuation_comap_natCast_eq_one (c : Ω' →+* Ω) hℓ)
    have key := Module.End.aeval_comp_of_comp_eq (f := f) (g := ρ (φ s)) (g₂ := ρ' s)
      (LinearMap.ext fun v ↦ (hs v).symm) P
    rw [h', LinearMap.zero_comp] at key
    exact LinearMap.ext fun v ↦ hinj (by simpa using (LinearMap.congr_fun key v).symm)
  · rw [(L.comap (c : Ω' →+* Ω)).nhds_one_eq_comap_toGal E', L.toGal_comap c hφ] at hf
    have hsA' := (A.mem_decompositionSubgroup_comap_iff c (hφ s)).1 hsA
    have hsφ : A.decompositionSubgroupComap c φ hφ ⟨s, hsA'⟩ = ⟨φ s, hsA⟩ := Subtype.ext (by simp)
    rw [← hsφ] at hk ⊢
    have hj := ((L.comap (c : Ω' →+* Ω)).isOpenEmbedding_toGal E').isOpen_range.mem_nhds
      ⟨1, map_one _⟩
    have h' := (polyKillsAt_iff.1 h).2 (L.comap (c : Ω' →+* Ω)) hsA' k
    rw [L.toGal_comap c hφ] at h' hj
    refine (isKilledBy_comp_iff (φ := A.decompositionSubgroupComap c φ hφ) (s := ⟨s, hsA'⟩)
      (L.range_decompositionSubgroupComap_mem_comap c hφ)).1
        ((h' hk).of_injective (f := f.restrictScalars ℤ_[ℓ]) (hf.mono fun g hg v ↦ ?_)
          (fun v ↦ ?_) (fun a v ↦ f.map_smul a v) hinj hj)
    · simpa [Representation.restrictScalars_apply] using hg v
    · simpa [Representation.restrictScalars_apply] using hs v

end TauCeti.GaloisRep
