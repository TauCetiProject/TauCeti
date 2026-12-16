/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.LocalMonodromyDatum.Purity

/-!
# Transport of weight–monodromy purity along isomorphisms of local monodromy data

Let `α : H ≃ₜ* H'` be an isomorphism of local monodromy data `D → D'` with constant `c`: it
carries inertia onto inertia and the Frobenius coset onto the Frobenius coset, the two data have
the same `q`, and `t' ∘ α = c t` for the tame characters. For a representation `ρ'` of `H'` on a
finite-dimensional vector space over a field `E` over `ℚ_ℓ`, the representation `ρ' ∘ α` of `H`
is weight–monodromy pure of weight `w` relative to `D` exactly when `ρ'` is relative to `D'`.

This is how purity moves between profinite groups that are not Galois groups of the same field:
in Scholze's proof of the weight–monodromy conjecture for complete intersections in toric
varieties, the Galois group of the completed `p`-power Kummer tower of a `p`-adic field and that of
its tilt, a local field of characteristic `p`, are identified as marked groups, and purity proved
on the tilted side is carried back along such an isomorphism.

If `N'` is a monodromy operator of `ρ'` for `D'`, acting through `σ' ↦ exp(t'(σ') N')` on an open
subgroup `U'` of the inertia of `D'`, then on the open subgroup `α⁻¹(U')` of the inertia of `D` the
representation `ρ' ∘ α` acts through `σ ↦ exp(t'(α σ) N') = exp(t(σ) (c N'))`. So `c N'` is a
monodromy operator of `ρ' ∘ α` for `D`. It has the same monodromy filtration as `N'`, and `α`
matches the Frobenius elements and the integers `q` of the two data, so the graded Frobenius
spectra, and hence the weights, agree. The converse applies the same argument to the inverse
isomorphism, which has constant `c⁻¹`.

## Main results

* `TauCeti.LocalMonodromyDatum.IsIso.isMonodromyOperator_comp_iff`: `c N'` is a monodromy operator
  of `ρ' ∘ α` for `D` exactly when `N'` is one of `ρ'` for `D'`.
* `TauCeti.LocalMonodromyDatum.IsIso.isWeightMonodromyPure_comp_iff`: `ρ' ∘ α` is pure of weight
  `w` relative to `D` exactly when `ρ'` is pure of weight `w` relative to `D'`.
* `TauCeti.LocalMonodromyDatum.isWeightMonodromyPure_smul_iff`: purity relative to `c • D` is
  purity relative to `D`, the special case of the identity `D → c • D`.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §9, Definition/Proposition 9.2
  and the proof of Theorem 9.6.
-/

public section

open Module

namespace TauCeti

namespace LocalMonodromyDatum

universe u v

section Helpers

variable {H H' E V : Type*} [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H']
  [CommSemiring E] [AddCommMonoid V] [Module E V]

/-- Precomposing a representation with `α` and then with `α⁻¹` gives back the representation; the
converse directions of the transport theorems rewrite with this. -/
private theorem comp_comp_symm (α : H ≃ₜ* H') (ρ' : Representation E H' V) :
    (ρ'.comp (α : H →* H')).comp (α.symm : H' →* H) = ρ' :=
  MonoidHom.ext fun _ ↦ by simp

/-- Precomposing a representation with the identity isomorphism gives back the representation;
the `*_smul_iff` corollaries rewrite with this. -/
private theorem comp_refl (ρ : Representation E H V) :
    ρ.comp ((ContinuousMulEquiv.refl H : H ≃ₜ* H) : H →* H) = ρ :=
  MonoidHom.ext fun _ ↦ by simp

end Helpers

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [TotallyDisconnectedSpace H]
  {H' : Type v} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [CompactSpace H']
  [T2Space H'] [TotallyDisconnectedSpace H']
  {D : LocalMonodromyDatum ℓ H} {D' : LocalMonodromyDatum ℓ H'} {α : H ≃ₜ* H'} {c : ℚ_[ℓ]ˣ}
  {E V : Type*} [Field E] [Algebra ℚ_[ℓ] E] [AddCommGroup V] [Module E V] [Module ℚ V]

namespace IsIso

/-- One direction of `IsIso.isMonodromyOperator_comp_iff`: a monodromy operator `N'` of `ρ'` for
`D'` gives the monodromy operator `c N'` of `ρ' ∘ α` for `D`. -/
private theorem isMonodromyOperator_comp (hα : IsIso D D' α c) {ρ' : Representation E H' V}
    {N' : End E V} (h : D'.IsMonodromyOperator ρ' N') :
    D.IsMonodromyOperator (ρ'.comp (α : H →* H')) (algebraMap ℚ_[ℓ] E c • N') := by
  obtain ⟨hN, U', hU', hρ⟩ := h
  -- `α` restricts to a continuous homomorphism from the inertia of `D` to that of `D'`; the open
  -- subgroup is the preimage of `U'`.
  let f : D.inertia →* D'.inertia := ((α : H →* H').comp D.inertia.subtype).codRestrict
    D'.inertia fun σ ↦ (hα.map_mem_inertia_iff σ).2 σ.property
  have hf : Continuous f := (α.continuous.comp continuous_subtypeVal).subtype_mk _
  refine ⟨hN.smul _, U'.comap f, hU'.preimage hf, fun σ hσ ↦ ?_⟩
  have hσ' : (D'.tame (f σ)).toAdd = c * (D.tame σ).toAdd :=
    hα.toAdd_tame_map σ σ.property (f σ).property
  rw [MonoidHom.comp_apply, smul_smul, ← map_mul, mul_comm, ← hσ']
  exact hρ (f σ) hσ

/-- **Monodromy operators are transported along isomorphisms of local monodromy data**: for an
isomorphism `α : D → D'` with constant `c`, `c N'` is a monodromy operator of `ρ' ∘ α` for `D`
exactly when `N'` is a monodromy operator of `ρ'` for `D'`. -/
theorem isMonodromyOperator_comp_iff (hα : IsIso D D' α c) {ρ' : Representation E H' V}
    {N' : End E V} :
    D.IsMonodromyOperator (ρ'.comp (α : H →* H')) (algebraMap ℚ_[ℓ] E c • N') ↔
      D'.IsMonodromyOperator ρ' N' := by
  refine ⟨fun h ↦ ?_, hα.isMonodromyOperator_comp⟩
  have hc : algebraMap ℚ_[ℓ] E c ≠ 0 := (map_ne_zero _).2 c.ne_zero
  -- Transport back along the inverse isomorphism, which has constant `c⁻¹`.
  have h' := hα.symm.isMonodromyOperator_comp h
  rwa [comp_comp_symm, Units.val_inv_eq_inv_val, map_inv₀, inv_smul_smul₀ hc] at h'

variable [CharZero E] [FiniteDimensional E V] {w : ℤ}

/-- One direction of `IsIso.isWeightMonodromyPure_comp_iff`. -/
private theorem isWeightMonodromyPure_comp (hα : IsIso D D' α c) {ρ' : Representation E H' V}
    (h : D'.IsWeightMonodromyPure ρ' w) :
    D.IsWeightMonodromyPure (ρ'.comp (α : H →* H')) w := by
  obtain ⟨N', hN', hp⟩ := isWeightMonodromyPure_iff.1 h
  have hc : algebraMap ℚ_[ℓ] E c ≠ 0 := (map_ne_zero _).2 c.ne_zero
  refine isWeightMonodromyPure_iff.2 ⟨_, hα.isMonodromyOperator_comp_iff.2 hN', fun Φ hΦ ↦ ?_⟩
  rw [Module.End.monodromyFiltration_smul N' hc, hα.q_eq, MonoidHom.comp_apply]
  exact hp (α Φ) ((hα.map_mem_frobenius_iff Φ).2 hΦ)

/-- **Purity is transported along isomorphisms of local monodromy data**: for an isomorphism
`α : D → D'` of local monodromy data and a representation `ρ'` of `H'`, the representation
`ρ' ∘ α` of `H` is weight–monodromy pure of weight `w` relative to `D` exactly when `ρ'` is pure of
weight `w` relative to `D'`. If `α` has constant `c`, the monodromy operator `N'` of `ρ'` becomes
`c N'`, which has the same monodromy filtration. -/
theorem isWeightMonodromyPure_comp_iff (hα : IsIso D D' α c) {ρ' : Representation E H' V} :
    D.IsWeightMonodromyPure (ρ'.comp (α : H →* H')) w ↔ D'.IsWeightMonodromyPure ρ' w := by
  refine ⟨fun h ↦ ?_, hα.isWeightMonodromyPure_comp⟩
  -- Transport back along the inverse isomorphism.
  have h' := hα.symm.isWeightMonodromyPure_comp h
  rwa [comp_comp_symm] at h'

end IsIso

/-- Rescaling the tame character by `c` turns a monodromy operator `c N` for `D` into the
monodromy operator `N` for `c • D`. This is `IsIso.isMonodromyOperator_comp_iff` for the identity
`D → c • D`, which has constant `c`. -/
theorem isMonodromyOperator_smul_iff {ρ : Representation E H V} {N : End E V} (c : ℚ_[ℓ]ˣ) :
    (c • D).IsMonodromyOperator ρ N ↔ D.IsMonodromyOperator ρ (algebraMap ℚ_[ℓ] E c • N) := by
  have h := (isIso_refl_smul c D).isMonodromyOperator_comp_iff (ρ' := ρ) (N' := N)
  rw [comp_refl] at h
  exact h.symm

/-- **Purity does not depend on the normalization of the tame character**: purity relative to
`c • D` is purity relative to `D`, the monodromy operator `N` being replaced by `c⁻¹ N`, which has
the same monodromy filtration. This is `IsIso.isWeightMonodromyPure_comp_iff` for the identity
`D → c • D`. -/
@[simp]
theorem isWeightMonodromyPure_smul_iff [CharZero E] [FiniteDimensional E V] {w : ℤ}
    {ρ : Representation E H V} (c : ℚ_[ℓ]ˣ) :
    (c • D).IsWeightMonodromyPure ρ w ↔ D.IsWeightMonodromyPure ρ w := by
  have h := (isIso_refl_smul c D).isWeightMonodromyPure_comp_iff (ρ' := ρ) (w := w)
  rw [comp_refl] at h
  exact h.symm

end LocalMonodromyDatum

end TauCeti
