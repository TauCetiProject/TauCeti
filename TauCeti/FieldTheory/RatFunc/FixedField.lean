/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Lifts
public import TauCeti.FieldTheory.RatFunc.Map
public import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Descent of rational functions under coefficient endomorphisms

`RatFunc.mem_range_mapRingHom_of_forall_fixed` descends a fixed rational function by lifting its
normalized numerator and monic denominator, using `Polynomial.lifts_iff_coeff_lifts`. The same
criterion for an algebra map preserving the indeterminate is
`TauCeti.RatFunc.mem_range_of_forall_mapRingHom_eq`.
-/

public section

open Polynomial
open scoped nonZeroDivisors

namespace TauCeti.RatFunc

open _root_.RatFunc

variable {F K : Type*} [CommSemiring F] [Field K] [Algebra F K]

/-- If a rational function is fixed by a family of coefficient endomorphisms and every common
fixed constant comes from the coefficient semiring, its normalized numerator and monic
denominator both lift along the coefficient map. -/
theorem num_denom_mem_lifts_of_forall_mapRingHom_eq
    {S : Set (K →+* K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) → c ∈ Set.range (algebraMap F K))
    {z : RatFunc K} (hz : ∀ σ ∈ S, mapRingHom (Polynomial.mapRingHom σ)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ σ.injective)) z = z) :
    z.num ∈ Polynomial.lifts (algebraMap F K) ∧ z.denom ∈ Polynomial.lifts (algebraMap F K) := by
  have hlift (p : K[X]) (hp : ∀ σ ∈ S, p.map σ = p) :
      p ∈ Polynomial.lifts (algebraMap F K) :=
    (Polynomial.lifts_iff_coeff_lifts p).mpr fun n ↦ hS _ fun σ hσ ↦ by
      simpa only [Polynomial.coeff_map] using congr(($(hp σ hσ)).coeff n)
  exact ⟨hlift z.num (fun σ hσ ↦ by
    simpa only [num_mapRingHom] using congr(num $(hz σ hσ))),
    hlift z.denom (fun σ hσ ↦ by
      simpa only [denom_mapRingHom] using congr(denom $(hz σ hσ)))⟩

end TauCeti.RatFunc

namespace RatFunc

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- A rational function fixed by coefficient endomorphisms descends along the canonical
coefficient map if their common fixed constants descend. -/
theorem mem_range_mapRingHom_of_forall_fixed (z : RatFunc K)
    {S : Set (K →+* K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) → c ∈ Set.range (algebraMap F K))
    (hz : ∀ σ ∈ S, mapRingHom (Polynomial.mapRingHom σ)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ σ.injective)) z = z) :
    z ∈ Set.range (mapRingHom (Polynomial.mapRingHom (algebraMap F K))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap F K).injective))) := by
  obtain ⟨hn, hd⟩ := TauCeti.RatFunc.num_denom_mem_lifts_of_forall_mapRingHom_eq hS hz
  obtain ⟨p, hp⟩ := (Polynomial.mem_lifts _).mp hn
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp hd
  refine ⟨algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q, ?_⟩
  rw [map_div₀, mapRingHom_algebraMap, mapRingHom_algebraMap, Polynomial.coe_mapRingHom,
    hp, hq, num_div_denom]

end RatFunc

namespace TauCeti.RatFunc

open _root_.RatFunc

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  [Algebra (RatFunc F) (RatFunc K)] [IsScalarTower F (RatFunc F) (RatFunc K)]

/-- A rational function fixed by coefficient endomorphisms comes from the ground field
if their common fixed coefficients come from the ground field. The ground-field map must
send the rational variable to the rational variable. -/
theorem mem_range_of_forall_mapRingHom_eq
    (hX : algebraMap (RatFunc F) (RatFunc K) RatFunc.X = RatFunc.X)
    {S : Set (K →+* K)} (hS : ∀ c : K, (∀ σ ∈ S, σ c = c) → c ∈ Set.range (algebraMap F K))
    {z : RatFunc K} (hz : ∀ σ ∈ S, mapRingHom (Polynomial.mapRingHom σ)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ σ.injective)) z = z) :
    z ∈ Set.range (algebraMap (RatFunc F) (RatFunc K)) := by
  have heq : algebraMap (RatFunc F) (RatFunc K) =
      mapRingHom (Polynomial.mapRingHom (algebraMap F K))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap F K).injective)) := by
    apply IsFractionRing.ringHom_ext (A := F[X])
    intro p
    rw [algebraMap_ratFunc_algebraMap_polynomial hX, mapRingHom_algebraMap,
      Polynomial.coe_mapRingHom]
  rw [heq]
  exact z.mem_range_mapRingHom_of_forall_fixed hS hz

end TauCeti.RatFunc

end
