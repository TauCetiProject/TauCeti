/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Families whose classes modulo `I L` are independent or spanning

Let `L` be a submodule of an `R`-module `M`, let `I` be a two-sided ideal of `R`, and let `v` be a
family of members of `L`. The classes of the `v i` in `L / I L` are linearly independent over
`R / I` if and only if a linear combination of the `v i` lies in `I L` only when its coefficients
lie in `I`. They span `L / I L` if and only if `L` is contained in the sum of `I L` and the span of
the `v i`. Both conditions on the right are about `M` and do not mention the quotient.

## Main results

* `Submodule.linearIndependent_mk_smul_top_iff`, `Submodule.top_le_span_mk_smul_top_iff`: the two
  equivalences.
* `Submodule.top_le_span_mk_smul_top_iff_top_le`: the second equivalence for a family in `M` and the
  quotient `M / I M`.
* `Submodule.notMem_of_forall_coeff_mem`, `Submodule.eq_of_sub_mem_of_forall_coeff_mem`: members of
  a family that is independent in this sense are nonzero modulo the submodule, and different modulo
  the submodule.
-/

public section

namespace Submodule

section Quotient

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] {I : Ideal R} [I.IsTwoSided]
  {L : Submodule R M} {v : ι → M}

/-- The classes of a family in `L / I L` are linearly independent over `R / I` if and only if a
linear combination of the family is in `I L` only when its coefficients are in `I`. -/
theorem linearIndependent_mk_smul_top_iff (hv : ∀ i, v i ∈ L) :
    LinearIndependent (R ⧸ I)
        (fun i => (Quotient.mk ⟨v i, hv i⟩ : L ⧸ (I • ⊤ : Submodule R L))) ↔
      ∀ c : ι →₀ R, (c.sum fun i a => a • v i) ∈ I • L → ∀ i, c i ∈ I := by
  have hsum (c : ι →₀ R) :
      (Finsupp.linearCombination R (fun i => (⟨v i, hv i⟩ : L)) c : M) =
        c.sum fun i a => a • v i := by
    simpa only [subtype_apply, Function.comp_def, Finsupp.linearCombination_apply] using
      Finsupp.apply_linearCombination R L.subtype (fun i => (⟨v i, hv i⟩ : L)) c
  have key (c : ι →₀ R) :
      Finsupp.linearCombination (R ⧸ I)
          (fun i => (Quotient.mk ⟨v i, hv i⟩ : L ⧸ (I • ⊤ : Submodule R L)))
          (c.mapRange (Ideal.Quotient.mk I) (map_zero _)) = 0 ↔
        (c.sum fun i a => a • v i) ∈ I • L := by
    rw [← Quotient.mk_linearCombination_eq_linearCombination_mapRange
        (v := fun i => (⟨v i, hv i⟩ : L)) (fun _ => rfl), Quotient.mk_eq_zero, mem_smul_top_iff,
      hsum]
  rw [linearIndependent_iff]
  constructor
  · intro h c hc i
    simpa [Ideal.Quotient.eq_zero_iff_mem] using DFunLike.congr_fun (h _ ((key c).mpr hc)) i
  · intro h c hc
    obtain ⟨c, rfl⟩ := Finsupp.mapRange_surjective (Ideal.Quotient.mk I) (map_zero _)
      Ideal.Quotient.mk_surjective c
    ext i
    simpa [Ideal.Quotient.eq_zero_iff_mem] using h c ((key c).mp hc) i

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

end Quotient

section Coeff

variable {R M ι : Type*}

/-- If a linear combination of a family is in `N` only when its coefficients are in the proper ideal
`I`, then no member of the family is in `N`. -/
theorem notMem_of_forall_coeff_mem [Semiring R] [AddCommMonoid M] [Module R M] {I : Ideal R}
    {N : Submodule R M} {v : ι → M} (hI : I ≠ ⊤)
    (h : ∀ c : ι →₀ R, (c.sum fun i a => a • v i) ∈ N → ∀ i, c i ∈ I) (i : ι) : v i ∉ N :=
  fun hi => (Ideal.ne_top_iff_one I).mp hI <| by
    simpa using h (Finsupp.single i 1) (by simpa using hi) i

/-- If a linear combination of a family is in `N` only when its coefficients are in the proper ideal
`I`, then members of the family that agree modulo `N` have the same index. -/
theorem eq_of_sub_mem_of_forall_coeff_mem [Ring R] [AddCommGroup M] [Module R M] {I : Ideal R}
    {N : Submodule R M} {v : ι → M} (hI : I ≠ ⊤)
    (h : ∀ c : ι →₀ R, (c.sum fun i a => a • v i) ∈ N → ∀ i, c i ∈ I) {i j : ι}
    (hij : v i - v j ∈ N) : i = j := by
  by_contra hne
  have := h (Finsupp.single i 1 - Finsupp.single j 1)
    (by rw [Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _]; simpa using hij) i
  rw [sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, sub_zero] at this
  exact (Ideal.ne_top_iff_one I).mp hI this

end Coeff

end Submodule
