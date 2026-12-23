/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import TauCeti.Algebra.Module.Torsion.Snake

/-!
# The torsion–coinvariant sequence with a regular term

Let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of modules over a commutative ring `R` and
let `r ∈ R`. Multiplication by `r` gives the six-term exact sequence

`0 → M₁[r] → M₂[r] → M₃[r] → M₁ ⧸ rM₁ → M₂ ⧸ rM₂ → M₃ ⧸ rM₃ → 0`

of `TauCeti.Algebra.Module.Torsion.Snake`. This file records how it breaks up when `r` is regular
on one of the terms.

* If `r` is regular on `M₃`, then `M₃[r] = 0`, so `M₁[r] ≃ M₂[r]` and the sequence
  `0 → M₁ ⧸ rM₁ → M₂ ⧸ rM₂ → M₃ ⧸ rM₃ → 0` is short exact; in particular lengths add.
* If `r` is regular on `M₂` and `M₁` lands in `rM₂`, then `M₁ ⧸ rM₁ → M₂ ⧸ rM₂` vanishes, so the
  connecting map `M₃[r] → M₁ ⧸ rM₁` and the reduction `M₂ ⧸ rM₂ → M₃ ⧸ rM₃` are isomorphisms.

The second case is the reduction of a *minimal* presentation `0 → M₁ → M₂ → M₃ → 0` over a local
ring, with `M₂` free and `M₁ ⊆ 𝔪 M₂`, modulo an element `r` of the maximal ideal. Over a discrete
valuation ring with uniformizer `r`, this reads off the number of generators of `M₂` and of `M₁`
from `M₃ ⧸ rM₃` and `M₃[r]`; this is how the ranks of a minimal free resolution over `O⟦T⟧` are
computed from its invariants and coinvariants.

## Main results

* `TauCeti.bijective_torsionByMap_of_isSMulRegular`: `M₁[r] ≃ M₂[r]` when `r` is regular on `M₃`.
* `TauCeti.injective_quotSMulTop_map_of_isSMulRegular`: `M₁ ⧸ rM₁ → M₂ ⧸ rM₂` is injective when
  `r` is regular on `M₃`.
* `TauCeti.length_quotSMulTop_eq_add_of_isSMulRegular`: then
  `ℓ(M₂ ⧸ rM₂) = ℓ(M₁ ⧸ rM₁) + ℓ(M₃ ⧸ rM₃)`.
* `TauCeti.bijective_torsionByδ_of_range_le_smul_top`: the connecting map `M₃[r] → M₁ ⧸ rM₁` is
  bijective when `r` is regular on `M₂` and `M₁` lands in `rM₂`.
* `TauCeti.bijective_quotSMulTop_map_of_range_le_smul_top`: `M₂ ⧸ rM₂ → M₃ ⧸ rM₃` is bijective
  when `M₁` lands in `rM₂`.
* `TauCeti.bijective_torsionByMap_subtype_ker`: `(ker j)[r] ≃ N[r]` for `j : N → P` with `r`
  regular on `P`.
* `TauCeti.length_quotSMulTop_eq_add_of_range_le_smul_top`: for an exact sequence
  `N → P → H → 0` with `r` regular on `P` and `N` mapping into `rP`, the kernel `K` of `N → P`
  has `ℓ(N ⧸ rN) = ℓ(K ⧸ rK) + ℓ(H[r])`.
-/

public section

open Function Submodule

open scoped Pointwise

namespace TauCeti

variable {R : Type*} [CommRing R] {r : R} {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}

section RegularRight

/-- If `r` is regular on `M₃`, then the `r`-torsion of `M₁` and `M₂` agree: along a short exact
sequence `0 → M₁ → M₂ → M₃`, every `r`-torsion element of `M₂` maps to `M₃[r] = 0`. -/
theorem bijective_torsionByMap_of_isSMulRegular (hfg : Exact f g) (hf : Injective f)
    (h₃ : IsSMulRegular M₃ r) : Bijective (torsionByMap r f) := by
  refine ⟨injective_torsionByMap hf, fun y ↦ (exact_torsionByMap hfg hf y).1 ?_⟩
  refine Subtype.ext (h₃ ?_)
  simp only [coe_torsionByMap_apply, ZeroMemClass.coe_zero, smul_zero, ← map_smul,
    (mem_torsionBy_iff _ _).1 y.property, map_zero]

/-- If `r` is regular on `M₃`, then reducing a short exact sequence `0 → M₁ → M₂ → M₃ → 0`
modulo `r` keeps its first map injective. -/
theorem injective_quotSMulTop_map_of_isSMulRegular (hfg : Exact f g) (hf : Injective f)
    (h₃ : IsSMulRegular M₃ r) : Injective (QuotSMulTop.map r f) := by
  -- Mathlib's four-term lemma, applied to `0 → M₁ → M₂ → M₃`.
  have := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
    ((LinearMap.exact_zero_iff_injective PUnit.{1} f).mpr hf) hfg h₃
  rwa [map_zero, LinearMap.exact_zero_iff_injective] at this

/-- **Additivity of the coinvariant length.** If `r` is regular on `M₃`, then reducing a short
exact sequence `0 → M₁ → M₂ → M₃ → 0` modulo `r` gives a short exact sequence, so
`ℓ(M₂ ⧸ rM₂) = ℓ(M₁ ⧸ rM₁) + ℓ(M₃ ⧸ rM₃)`. -/
theorem length_quotSMulTop_eq_add_of_isSMulRegular (hfg : Exact f g) (hf : Injective f)
    (hg : Surjective g) (h₃ : IsSMulRegular M₃ r) :
    Module.length R (QuotSMulTop r M₂) =
      Module.length R (QuotSMulTop r M₁) + Module.length R (QuotSMulTop r M₃) :=
  Module.length_eq_add_of_exact _ _ (injective_quotSMulTop_map_of_isSMulRegular hfg hf h₃)
    (QuotSMulTop.map_surjective r hg) (QuotSMulTop.map_exact r hfg hg)

end RegularRight

section RangeLe

/-- If `M₁` lands in `rM₂`, then `M₁ ⧸ rM₁ → M₂ ⧸ rM₂` vanishes. -/
theorem quotSMulTop_map_eq_zero_of_range_le_smul_top (hr : LinearMap.range f ≤ r • ⊤) :
    QuotSMulTop.map r f = 0 := by
  ext x
  simpa [QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero] using
    hr (LinearMap.mem_range_self f x)

/-- **The connecting isomorphism of a minimal presentation.** If `r` is regular on `M₂` and `M₁`
lands in `rM₂`, then the connecting map `M₃[r] → M₁ ⧸ rM₁` of the short exact sequence
`0 → M₁ → M₂ → M₃ → 0` is bijective. -/
theorem bijective_torsionByδ_of_range_le_smul_top (hfg : Exact f g) (hf : Injective f)
    (hg : Surjective g) (h₂ : IsSMulRegular M₂ r) (hr : LinearMap.range f ≤ r • ⊤) :
    Bijective (torsionByδ r hfg hf hg) := by
  refine ⟨injective_torsionByδ hfg hf hg h₂, fun x ↦ ?_⟩
  refine (exact_torsionByδ_quotSMulTop_map hfg hf hg x).1 ?_
  rw [quotSMulTop_map_eq_zero_of_range_le_smul_top hr, LinearMap.zero_apply]

/-- If `M₁` lands in `rM₂`, then reducing a short exact sequence `0 → M₁ → M₂ → M₃ → 0` modulo
`r` makes its second map bijective. -/
theorem bijective_quotSMulTop_map_of_range_le_smul_top (hfg : Exact f g) (hg : Surjective g)
    (hr : LinearMap.range f ≤ r • ⊤) : Bijective (QuotSMulTop.map r g) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, QuotSMulTop.map_surjective r hg⟩
  obtain ⟨y, rfl⟩ := (QuotSMulTop.map_exact r hfg hg x).1 hx
  rw [quotSMulTop_map_eq_zero_of_range_le_smul_top hr, LinearMap.zero_apply]

variable {N P H : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [AddCommGroup H] [Module R H] {j : N →ₗ[R] P} {π : P →ₗ[R] H}

/-- If `r` is regular on `P`, then the `r`-torsion of `N` lies in the kernel of any `j : N → P`,
so `(ker j)[r] → N[r]` is bijective. -/
theorem bijective_torsionByMap_subtype_ker (hP : IsSMulRegular P r) :
    Bijective (torsionByMap r (LinearMap.ker j).subtype) :=
  bijective_torsionByMap_of_isSMulRegular (by
    rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])
    (LinearMap.ker j).injective_subtype (hP.submodule (LinearMap.range j) r)

/-- **Lengths along a minimal four-term sequence.** Let `N → P → H → 0` be exact, with `r`
regular on `P` and `N` mapping into `rP`. Then, with `K = ker (N → P)`,
`ℓ(N ⧸ rN) = ℓ(K ⧸ rK) + ℓ(H[r])`: the sequence `0 → K → N → I → 0`, with `I ⊆ P` the image,
gives `ℓ(N ⧸ rN) = ℓ(K ⧸ rK) + ℓ(I ⧸ rI)`, and the connecting map of `0 → I → P → H → 0` is an
isomorphism `H[r] ≃ I ⧸ rI`. -/
theorem length_quotSMulTop_eq_add_of_range_le_smul_top (hjπ : Exact j π) (hπ : Surjective π)
    (hP : IsSMulRegular P r) (hj : LinearMap.range j ≤ r • ⊤) :
    Module.length R (QuotSMulTop r N) =
      Module.length R (QuotSMulTop r (LinearMap.ker j)) + Module.length R (torsionBy R H r) := by
  have hIπ : Exact (LinearMap.range j).subtype π := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, hjπ.linearMap_ker_eq]
  rw [length_quotSMulTop_eq_add_of_isSMulRegular (g := j.rangeRestrict)
      (by rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])
      (LinearMap.ker j).injective_subtype j.surjective_rangeRestrict (hP.submodule _ r),
    (LinearEquiv.ofBijective _ (bijective_torsionByδ_of_range_le_smul_top hIπ
      (LinearMap.range j).injective_subtype hπ hP (by rwa [Submodule.range_subtype]))).length_eq]

end RangeLe

end TauCeti
