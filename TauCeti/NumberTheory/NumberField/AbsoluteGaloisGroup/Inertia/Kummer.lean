/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
import TauCeti.RingTheory.Valuation.Center.Basic
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Inertia.Subgroup

/-!
# Galois action on Kummer roots of `S`-units

Let `E` be a number field, `T` a set of finite places of `E` and `Ω` a field over `E`. The inertia
groups in `Gal(Ω/E)` above places off `T` at which `q` is a unit fix every `q`-th root of a
`T`-unit, hence so does the normal closure of their union.

## Main results

* `TauCeti.GaloisRep.apply_eq_self_of_mem_normalClosure_inertiaAbove`: the normal closure of the
  inertia above places off `T` and prime to `q` fixes the `q`-th roots of the `T`-units.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `src/New/Congruences/Selmer/AuxiliaryPrimes.lean`:
`New.Selmer.mem_ker_inf_stabilizer_of_mem_normalClosure`. There the modulus is a power of a fixed
prime `ℓ` and the statement is about the kernel of the cyclotomic character meet the stabilisers of
chosen roots; here the modulus is any `q`, the subgroup is the one fixing all `q`-th roots of
`T`-units, and the roots may lie in any field over `E`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

/-- **Roots of `T`-units fixed by inertia.** Let `R'` be a set of places off `T` at which `q` is a
unit. Every element of the normal closure of the inertia above `R'` in `Gal(Ω/E)` fixes every
`q`-th root in `Ω` of every `T`-unit: the subgroup fixing these roots is normal, and it contains
the inertia groups above `R'` by `ValuationSubring.smul_eq_of_mem_inertiaGroup_of_smul_pow_eq`. -/
theorem apply_eq_self_of_mem_normalClosure_inertiaAbove {E Ω : Type*} [Field E] [NumberField E]
    [Field Ω] [Algebra E Ω] {q : ℕ} {T R' : Set (HeightOneSpectrum (𝓞 E))}
    (hR'T : ∀ w ∈ R', w ∉ T) (hR'q : ∀ w ∈ R', (q : 𝓞 E) ∉ w.asIdeal) {z : Ω ≃ₐ[E] Ω}
    (hz : z ∈ Subgroup.normalClosure (inertiaAbove E Ω R')) {x : Eˣ} (hx : x ∈ T.unit E) {t : Ω}
    (ht : t ^ q = algebraMap E Ω (x : E)) :
    z t = t := by
  -- the `q`-th roots of the `T`-units
  let s : Set Ω := {t | ∃ x ∈ T.unit E, t ^ q = algebraMap E Ω (x : E)}
  have hUn : (fixingSubgroup (Ω ≃ₐ[E] Ω) s).Normal := ⟨fun g hg b ↦ by
    rw [mem_fixingSubgroup_iff] at hg ⊢
    rintro t ⟨x, hx, ht⟩
    have ht' : (b⁻¹ • t) ^ q = algebraMap E Ω (x : E) := by
      rw [← smul_pow', ht, AlgEquiv.smul_def, AlgEquiv.commutes]
    rw [mul_smul, mul_smul, hg _ ⟨x, hx, ht'⟩, smul_inv_smul]⟩
  have hIU : inertiaAbove E Ω R' ⊆ fixingSubgroup (Ω ≃ₐ[E] Ω) s := by
    intro g hg
    rw [SetLike.mem_coe, mem_fixingSubgroup_iff]
    rintro t ⟨x, hx, ht⟩
    obtain ⟨w, hw, A, hA, hgA⟩ := mem_inertiaAbove_iff.mp hg
    have hqA : A.valuation (q : Ω) = 1 := (hA.valuation_natCast_eq_one_iff q).mpr (hR'q w hw)
    have hxA :=
      (ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff A hA _).mpr (hx w (hR'T w hw))
    -- `q` is a unit at `w ∈ R'`, so `q ≠ 0`
    have hq : q ≠ 0 := fun h ↦ hR'q w hw (by simp [h])
    have htA : A.valuation t = 1 := (pow_eq_one_iff_left hq).mp (by rw [← map_pow, ht, hxA])
    exact ValuationSubring.smul_eq_of_mem_inertiaGroup_of_smul_pow_eq _ A
      ((ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup A).ge hgA) hqA htA
      (by rw [AlgEquiv.smul_def, ht, AlgEquiv.commutes])
  exact (mem_fixingSubgroup_iff _).1 (Subgroup.normalClosure_le_normal hIU hz) t ⟨x, hx, ht⟩

end TauCeti.GaloisRep
