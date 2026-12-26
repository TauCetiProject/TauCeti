/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.QuotSMulTop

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

The reductions themselves, without the torsion, are treated in `TauCeti.RingTheory.QuotSMulTop`.

The second case arises from a *minimal* presentation `0 → M₁ → M₂ → M₃ → 0`, with `M₂` free and
`M₁ ⊆ 𝔪 M₂`, over a discrete valuation ring with uniformizer `r`, where `𝔪 M₂ = rM₂`. It reads off
the number of generators of `M₂` and of `M₁` from `M₃ ⧸ rM₃` and `M₃[r]`; this is how the ranks of a
minimal free resolution over `O⟦T⟧` are computed from its invariants and coinvariants.

If the `r`-power torsion of a module `M` is killed by `r ^ k`, then `r` is regular on the quotient of
`M` by `M[r ^ k]`.

## Main results

* `IsSMulRegular.quotient_torsionBy_pow`: `r` is regular on `M ⧸ M[r ^ k]` if `r ^ (k + 1) • x = 0`
  implies `r ^ k • x = 0`.
* `TauCeti.bijective_torsionByMap_of_isSMulRegular`: `M₁[r] ≃ M₂[r]` when `r` is regular on `M₃`.
* `TauCeti.length_quotSMulTop_eq_add_of_isSMulRegular`:
  `ℓ(M₂ ⧸ rM₂) = ℓ(M₁ ⧸ rM₁) + ℓ(M₃ ⧸ rM₃)` when `r` is regular on `M₃`.
* `TauCeti.bijective_torsionByδ_of_range_le_smul_top`: the connecting map `M₃[r] → M₁ ⧸ rM₁` is
  bijective when `r` is regular on `M₂` and `M₁` lands in `rM₂`.
* `IsSMulRegular.bijective_torsionByMap_subtype_ker`: `(ker j)[r] ≃ N[r]` for `j : N → P` with `r`
  regular on `P`.
* `TauCeti.length_quotSMulTop_eq_add_of_range_le_smul_top`: for an exact sequence
  `N → P → H → 0` with `r` regular on `P` and `N` mapping into `rP`, the kernel `K` of `N → P`
  has `ℓ(N ⧸ rN) = ℓ(K ⧸ rK) + ℓ(H[r])`.
* `TauCeti.length_quotSMulTop_eq_of_range_le_smul_top`: for exact sequences
  `0 → N₂ → N₁ → Q → 0` and `0 → H₁ → Q → N₀ → H₀ → 0` with `r` regular on `N₁` and `N₀` and the
  maps into them landing in `rN₁` and `rN₀`, the lengths of the `Nᵢ ⧸ rNᵢ` in terms of the
  `r`-torsion and the reductions of `H₀` and `H₁`.
-/

public section

open Function Submodule

open scoped Pointwise

/-- If every element of `M` killed by `r ^ (k + 1)` is killed by `r ^ k`, then `r` is regular on the
quotient of `M` by its `r ^ k`-torsion. -/
theorem IsSMulRegular.quotient_torsionBy_pow {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {r : R} {k : ℕ} (hk : ∀ x : M, r ^ (k + 1) • x = 0 → r ^ k • x = 0) :
    IsSMulRegular (M ⧸ torsionBy R M (r ^ k)) r :=
  isSMulRegular_iff_right_eq_zero_of_smul.2 fun x hx ↦ by
    obtain ⟨x, rfl⟩ := mkQ_surjective _ x
    rw [← map_smul, mkQ_apply, Quotient.mk_eq_zero, mem_torsionBy_iff, smul_smul, ← pow_succ] at hx
    exact (Quotient.mk_eq_zero _).2 ((mem_torsionBy_iff _ _).2 (hk x hx))

namespace TauCeti

variable {R : Type*} [CommRing R] {r : R} {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}

section RegularRight

/-- If `0 → M₁ → M₂ → M₃` is exact and `r` is regular on `M₃`, then the induced map
`M₁[r] → M₂[r]` on `r`-torsion is bijective. -/
theorem bijective_torsionByMap_of_isSMulRegular (hfg : Exact f g) (hf : Injective f)
    (h₃ : IsSMulRegular M₃ r) : Bijective (torsionByMap r f) := by
  refine ⟨injective_torsionByMap hf, fun y ↦ (exact_torsionByMap hfg hf y).1 ?_⟩
  refine Subtype.ext (h₃ ?_)
  simp only [coe_torsionByMap_apply, ZeroMemClass.coe_zero, smul_zero, ← map_smul,
    (mem_torsionBy_iff _ _).1 y.property, map_zero]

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

/-- **The connecting isomorphism of a minimal presentation.** If `r` is regular on `M₂` and `M₁`
lands in `rM₂`, then the connecting map `M₃[r] → M₁ ⧸ rM₁` of the short exact sequence
`0 → M₁ → M₂ → M₃ → 0` is bijective. -/
theorem bijective_torsionByδ_of_range_le_smul_top (hfg : Exact f g) (hf : Injective f)
    (hg : Surjective g) (h₂ : IsSMulRegular M₂ r) (hr : LinearMap.range f ≤ r • ⊤) :
    Bijective (torsionByδ r hfg hf hg) := by
  refine ⟨injective_torsionByδ hfg hf hg h₂, fun x ↦ ?_⟩
  refine (exact_torsionByδ_quotSMulTop_map hfg hf hg x).1 ?_
  rw [quotSMulTop_map_eq_zero_of_range_le_smul_top hr, LinearMap.zero_apply]

variable {N P H : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [AddCommGroup H] [Module R H] {j : N →ₗ[R] P} {π : P →ₗ[R] H}

/-- If `r` is regular on `P`, then the `r`-torsion of `N` lies in the kernel of any `j : N → P`,
so `(ker j)[r] → N[r]` is bijective. -/
theorem _root_.IsSMulRegular.bijective_torsionByMap_subtype_ker (hP : IsSMulRegular P r) :
    Bijective (torsionByMap r (LinearMap.ker j).subtype) :=
  bijective_torsionByMap_of_isSMulRegular j.exact_subtype_rangeRestrict
    (LinearMap.ker j).injective_subtype (hP.submodule (LinearMap.range j) r)

/-- **Lengths along a minimal four-term sequence.** Let `N → P → H → 0` be exact, with `r`
regular on `P` and `N` mapping into `rP`. Then, with `K = ker (N → P)`,
`ℓ(N ⧸ rN) = ℓ(K ⧸ rK) + ℓ(H[r])`. -/
theorem length_quotSMulTop_eq_add_of_range_le_smul_top (hjπ : Exact j π) (hπ : Surjective π)
    (hP : IsSMulRegular P r) (hj : LinearMap.range j ≤ r • ⊤) :
    Module.length R (QuotSMulTop r N) =
      Module.length R (QuotSMulTop r (LinearMap.ker j)) + Module.length R (torsionBy R H r) := by
  -- Let `I ⊆ P` be the image of `N`. The sequence `0 → K → N → I → 0` stays exact modulo `r`, and
  -- the connecting map of `0 → I → P → H → 0` is an isomorphism `H[r] ≃ I ⧸ rI`.
  rw [length_quotSMulTop_eq_add_of_isSMulRegular (g := j.rangeRestrict)
      j.exact_subtype_rangeRestrict (LinearMap.ker j).injective_subtype
      j.surjective_rangeRestrict (hP.submodule _ r),
    (LinearEquiv.ofBijective _ (bijective_torsionByδ_of_range_le_smul_top hjπ.range_subtype
      (LinearMap.range j).injective_subtype hπ hP (by rwa [Submodule.range_subtype]))).length_eq]

/-- **Lengths along a minimal resolution.** Let `0 → N₂ → N₁ → Q → 0` and
`0 → H₁ → Q → N₀ → H₀ → 0` be exact, with `r` regular on `N₁` and `N₀`, and suppose that `N₂` lands
in `rN₁` and `Q` lands in `rN₀`. Then `ℓ(N₀ ⧸ rN₀) = ℓ(H₀ ⧸ rH₀)`,
`ℓ(N₁ ⧸ rN₁) = ℓ(H₀[r]) + ℓ(H₁ ⧸ rH₁)` and `ℓ(N₂ ⧸ rN₂) = ℓ(H₁[r])`. -/
theorem length_quotSMulTop_eq_of_range_le_smul_top {N₂ N₁ N₀ Q H₁ H₀ : Type*}
    [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₀] [Module R N₀]
    [AddCommGroup Q] [Module R Q] [AddCommGroup H₁] [Module R H₁] [AddCommGroup H₀] [Module R H₀]
    {α : N₂ →ₗ[R] N₁} {β : N₁ →ₗ[R] Q} {δ : H₁ →ₗ[R] Q} {j : Q →ₗ[R] N₀} {π : N₀ →ₗ[R] H₀}
    (hα : Injective α) (hαβ : Exact α β) (hβ : Surjective β) (hN₁ : IsSMulRegular N₁ r)
    (hαr : LinearMap.range α ≤ r • ⊤) (hδ : Injective δ) (hδj : Exact δ j) (hjπ : Exact j π)
    (hπ : Surjective π) (hN₀ : IsSMulRegular N₀ r) (hjr : LinearMap.range j ≤ r • ⊤) :
    Module.length R (QuotSMulTop r N₀) = Module.length R (QuotSMulTop r H₀) ∧
      Module.length R (QuotSMulTop r N₁) =
        Module.length R (torsionBy R H₀ r) + Module.length R (QuotSMulTop r H₁) ∧
      Module.length R (QuotSMulTop r N₂) = Module.length R (torsionBy R H₁ r) := by
  let e : H₁ ≃ₗ[R] LinearMap.ker j :=
    (LinearEquiv.ofInjective δ hδ).trans (LinearEquiv.ofEq _ _ hδj.linearMap_ker_eq.symm)
  refine ⟨(LinearEquiv.ofBijective _
    (bijective_quotSMulTop_map_of_range_le_smul_top hjπ hπ hjr)).length_eq, ?_, ?_⟩
  · rw [(LinearEquiv.ofBijective _
        (bijective_quotSMulTop_map_of_range_le_smul_top hαβ hβ hαr)).length_eq,
      length_quotSMulTop_eq_add_of_range_le_smul_top hjπ hπ hN₀ hjr,
      (QuotSMulTop.congr r e).length_eq, add_comm]
  · rw [← (LinearEquiv.ofBijective _
        (bijective_torsionByδ_of_range_le_smul_top hαβ hα hβ hN₁ hαr)).length_eq,
      e.length_torsionBy_eq r]
    exact (LinearEquiv.ofBijective _
      (hN₀.bijective_torsionByMap_subtype_ker (j := j))).length_eq.symm

end RangeLe

end TauCeti
