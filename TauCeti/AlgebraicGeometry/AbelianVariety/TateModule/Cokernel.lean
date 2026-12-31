/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.PoincareReducibility
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.FiniteKernel
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Isogeny

/-!
# Isogenies and the cokernel of the Tate map

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K` and `ℓ` a prime nonzero in
`K`. If `f` is an isogeny, then `T_ℓ f : T_ℓ A → T_ℓ B` is injective and its cokernel is killed by
`deg f`. Conversely, `f` is an isogeny as soon as `T_ℓ f` is injective with torsion cokernel, for
instance if `T_ℓ f` is bijective: then `f` is finite, so it has a retraction up to isogeny by
Poincaré reducibility, and this retraction is a quasi-inverse, as can be checked on Tate modules. No
assumption is made on the dimensions of `A` and `B`; if `dim B ≤ dim A`, injectivity suffices
(`AbelianVariety.isIsogeny_iff_tateMap_injective`).

## Main results

* `AbelianVariety.isIsogeny_iff_tateMap_injective_and_nsmul_mem_range`: `f` is an isogeny exactly
  when `T_ℓ f` is injective with torsion cokernel.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §§8 and 10.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {ℓ : ℕ} [Fact ℓ.Prime]

/-- **A homomorphism is an isogeny exactly when its Tate map is injective with torsion cokernel**,
for a prime `ℓ` nonzero in the ground field. In particular it is an isogeny if its Tate map is
bijective. -/
theorem isIsogeny_iff_tateMap_injective_and_nsmul_mem_range (f : A ⟶ B) (hℓ : (ℓ : K) ≠ 0) :
    IsIsogeny f ↔ Function.Injective (tateMap ℓ f) ∧
      ∀ y, ∃ m : ℕ, m ≠ 0 ∧ m • y ∈ LinearMap.range (tateMap ℓ f) := by
  refine ⟨fun hf ↦ ⟨hf.tateMap_injective ℓ, fun y ↦
    ⟨deg f, (deg_pos hf).ne', hf.nsmul_mem_range_tateMap ℓ y⟩⟩, fun ⟨h, hc⟩ ↦ ?_⟩
  obtain ⟨r, n, hn, hr⟩ := exists_comp_eq_mulBy_of_isFinite f
    ((isFinite_toSchemeHom_iff_tateMap_injective f hℓ).mpr h)
  -- the one-sided quasi-inverse `r` is two-sided, as can be checked on Tate modules
  have hr' : r ≫ f = mulBy B n := by
    refine injective_tateMap _ _ hℓ <| LinearMap.ext fun y ↦ ?_
    obtain ⟨m, hm, x, hx⟩ := hc y
    have := HasUniqueDiv.of_isTorsionFree ℤ_[ℓ] (B.tateModule ℓ)
    refine nsmul_right_injective hm ?_
    have := congr(tateMap ℓ f (tateMap ℓ $hr x))
    beta_reduce
    rw [← map_nsmul (tateMap ℓ (r ≫ f)), ← map_nsmul (tateMap ℓ (mulBy B n)), ← hx]
    simpa using this
  exact (isIso_rat_coefficientFunctor_map_iff_isIsogeny f).mp <|
    (isIso_rat_coefficientFunctor_map_iff f).mpr ⟨n, r, hn, hr, hr'⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
