/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Families whose classes modulo `I L` are independent or spanning

Let `L` be a submodule of an `R`-module `M`, let `I` be a two-sided ideal of `R`, and let `v` be a
family of members of `L`. The classes of the `v i` in `L / I L` are linearly independent over
`R / I` if and only if a linear combination of the `v i` lies in `I L` only when its coefficients
lie in `I`. They span `L / I L` if and only if `L` is contained in the sum of `I L` and the span of
the `v i`. Both conditions on the right are about `M` and do not mention the quotient.

If `v` is linearly independent and `L` is its span, then a linear combination of the `v i` lies in
`I L` if and only if its coefficients lie in `I`. This holds for modules over a semiring.

If `R` is a commutative local ring with maximal ideal `𝔪` and `M` is flat, then a family in `M`
whose classes in `M / 𝔪 M` are linearly independent over `R / 𝔪` is linearly independent over `R`.

## Main results

* `Submodule.linearIndependent_mk_smul_top_iff`, `Submodule.top_le_span_mk_smul_top_iff`: the two
  equivalences.
* `Module.linearIndependent_mk_smul_top_iff`: the first equivalence for a family in `M` and the
  quotient `M / I M`.
* `Submodule.top_le_span_mk_smul_top_iff_top_le`: the second equivalence for a family in `M` and the
  quotient `M / I M`.
* `LinearIndependent.finsuppSum_smul_mem_smul_span_range_iff`: for a linearly independent family
  with span `L`, a linear combination is in `I L` if and only if its coefficients are in `I`.
* `LinearIndependent.of_mk_smul_top`: in a flat module over a local ring, independence
  modulo the maximal ideal implies independence.
-/

public section

namespace Submodule

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] {I : Ideal R} [I.IsTwoSided]
  {L : Submodule R M} {v : ι → M}

/-- The classes of a family in `M / I M` are linearly independent over `R / I` if and only if a
linear combination of the family is in `I M` only when its coefficients are in `I`. For a family in
a submodule `L` and the quotient `L / I L`, see `Submodule.linearIndependent_mk_smul_top_iff`. -/
theorem _root_.Module.linearIndependent_mk_smul_top_iff :
    LinearIndependent (R ⧸ I) (fun i => (Quotient.mk (v i) : M ⧸ (I • ⊤ : Submodule R M))) ↔
      ∀ c : ι →₀ R, (c.sum fun i a => a • v i) ∈ (I • ⊤ : Submodule R M) → ∀ i, c i ∈ I := by
  have key (c : ι →₀ R) :
      Finsupp.linearCombination (R ⧸ I)
          (fun i => (Quotient.mk (v i) : M ⧸ (I • ⊤ : Submodule R M)))
          (c.mapRange (Ideal.Quotient.mk I) (map_zero _)) = 0 ↔
        (c.sum fun i a => a • v i) ∈ (I • ⊤ : Submodule R M) := by
    rw [← Quotient.mk_linearCombination_eq_linearCombination_mapRange (J := I) (v := v)
      (fun _ => rfl), Quotient.mk_eq_zero, Finsupp.linearCombination_apply]
  rw [linearIndependent_iff]
  constructor
  · intro h c hc i
    simpa [Ideal.Quotient.eq_zero_iff_mem] using DFunLike.congr_fun (h _ ((key c).mpr hc)) i
  · intro h c hc
    obtain ⟨c, rfl⟩ := Finsupp.mapRange_surjective (Ideal.Quotient.mk I) (map_zero _)
      Ideal.Quotient.mk_surjective c
    ext i
    simpa [Ideal.Quotient.eq_zero_iff_mem] using h c ((key c).mp hc) i

/-- The classes of a family in `L / I L` are linearly independent over `R / I` if and only if a
linear combination of the family is in `I L` only when its coefficients are in `I`. -/
theorem linearIndependent_mk_smul_top_iff (hv : ∀ i, v i ∈ L) :
    LinearIndependent (R ⧸ I)
        (fun i => (Quotient.mk ⟨v i, hv i⟩ : L ⧸ (I • ⊤ : Submodule R L))) ↔
      ∀ c : ι →₀ R, (c.sum fun i a => a • v i) ∈ I • L → ∀ i, c i ∈ I := by
  refine Module.linearIndependent_mk_smul_top_iff.trans (forall_congr' fun c => ?_)
  rw [mem_smul_top_iff, ← L.subtype_apply, map_finsuppSum]
  simp only [map_smul, subtype_apply]

/-- The classes of a family in `M / I M` span it over `R / I` if and only if the family and `I M`
together span `M`. For a family in a submodule `L` and the quotient `L / I L`, see
`Submodule.top_le_span_mk_smul_top_iff`. -/
theorem top_le_span_mk_smul_top_iff_top_le {w : ι → M} :
    ⊤ ≤ span (R ⧸ I) (Set.range fun i => (Quotient.mk (w i) : M ⧸ (I • ⊤ : Submodule R M))) ↔
      ⊤ ≤ span R (Set.range w) ⊔ I • ⊤ := by
  have hrange : LinearMap.range ((I • (⊤ : Submodule R M)).mkQ ∘ₗ Finsupp.linearCombination R w) =
      (span R (Set.range w)).map (I • (⊤ : Submodule R M)).mkQ := by
    rw [LinearMap.range_comp, Finsupp.range_linearCombination]
  rw [top_le_iff, top_le_iff, ← surjective_mkQ_comp_linearCombination_iff,
    ← LinearMap.range_eq_top, hrange, map_mkQ_eq_top, sup_comm]

omit [I.IsTwoSided] in
/-- The image in `M` of the sum of `I L` and the span of a family in `L`. -/
private theorem map_subtype_span_sup_smul_top (hv : ∀ i, v i ∈ L) :
    (span R (Set.range fun i => (⟨v i, hv i⟩ : L)) ⊔ I • ⊤).map L.subtype =
      span R (Set.range v) ⊔ I • L := by
  have hspan : (span R (Set.range fun i => (⟨v i, hv i⟩ : L))).map L.subtype =
      span R (Set.range v) := by
    simp only [map_span, ← Set.range_comp, Function.comp_def, subtype_apply]
  rw [map_sup, hspan, map_smul'', map_subtype_top]

/-- The classes of a family span `L / I L` over `R / I` if and only if `L` is contained in the sum
of the span of the family and `I L`. -/
theorem top_le_span_mk_smul_top_iff (hv : ∀ i, v i ∈ L) :
    ⊤ ≤ span (R ⧸ I)
        (Set.range fun i => (Quotient.mk ⟨v i, hv i⟩ : L ⧸ (I • ⊤ : Submodule R L))) ↔
      L ≤ span R (Set.range v) ⊔ I • L := by
  rw [top_le_span_mk_smul_top_iff_top_le, ← map_le_map_iff_of_injective L.injective_subtype,
    map_subtype_span_sup_smul_top hv, map_subtype_top]

end Submodule

/-- Let `v` be a linearly independent family in a module over a semiring, and let `I` be a two-sided
ideal. A linear combination of the `v i` is in `I` times the span of `v` if and only if its
coefficients are in `I`. -/
theorem LinearIndependent.finsuppSum_smul_mem_smul_span_range_iff {R M ι : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {I : Ideal R} [I.IsTwoSided] {v : ι → M}
    (hv : LinearIndependent R v) (c : ι →₀ R) :
    (c.sum fun i a => a • v i) ∈ I • Submodule.span R (Set.range v) ↔ ∀ i, c i ∈ I := by
  rw [Submodule.mem_ideal_smul_span_iff_exists_sum]
  refine ⟨?_, fun h => ⟨c, h, rfl⟩⟩
  rintro ⟨a, ha, h⟩
  have hac : a = c := hv (by simpa only [Finsupp.linearCombination_apply] using h)
  exact hac ▸ ha

/-- Let `M` be a flat module over a commutative local ring `R` with maximal ideal `𝔪`. A family in
`M` whose classes in `M / 𝔪 M` are linearly independent over `R / 𝔪` is linearly independent over
`R`. This is Mathlib's `Module.IsLocalRing.linearIndependent_of_flat` with `M / 𝔪 M` in place of
`(R / 𝔪) ⊗ M`. -/
theorem LinearIndependent.of_mk_smul_top {R M ι : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Flat R M] {v : ι → M}
    (h : LinearIndependent (R ⧸ IsLocalRing.maximalIdeal R) (fun i =>
      (Submodule.Quotient.mk (v i) : M ⧸ (IsLocalRing.maximalIdeal R • ⊤ : Submodule R M)))) :
    LinearIndependent R v := by
  let e := (TensorProduct.quotTensorEquivQuotSMul M (IsLocalRing.maximalIdeal R)
    ).extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal R))
  have hv : LinearIndependent (R ⧸ IsLocalRing.maximalIdeal R)
      (TensorProduct.mk R (R ⧸ IsLocalRing.maximalIdeal R) M 1 ∘ v) := by
    refine .of_comp e.toLinearMap ?_
    convert h using 2 with i
    simp [e]
  -- The residue field is `R ⧸ 𝔪` by definition.
  exact Module.IsLocalRing.linearIndependent_of_flat v hv
