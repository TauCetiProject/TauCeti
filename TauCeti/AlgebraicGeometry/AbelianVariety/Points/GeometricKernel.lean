/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.FiniteKernel
import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Points
import TauCeti.AlgebraicGeometry.Morphisms.Integral.FieldPoints

/-!
# The kernel of a homomorphism on geometric points

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K` and `Ω` an algebraically
closed extension of `K`. The order of the kernel of `A(Ω) → B(Ω)` does not change when `Ω` is
replaced by a reduced `Ω`-algebra with connected spectrum, for instance a domain
(`AbelianVariety.Points.natCard_ker_mapHom_congr`). If `f` is finite, then the geometric points of
its kernel do not change under such an extension; otherwise both kernels are infinite.

If `Ω` is only separably closed, then the kernel can acquire new points, but none of order prime to
the characteristic: the `ℓ`-adic valuation of the order does not change, for `ℓ` nonzero in `K`
(`AbelianVariety.Points.factorization_natCard_ker_mapHom_congr`).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety.Points

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- Extension of scalars along `ψ : Ω → L` embeds the kernel of `A(Ω) → B(Ω)` into that of
`A(L) → B(L)`, so both are infinite when `f` is not finite. -/
private theorem natCard_ker_mapHom_eq_zero_of_not_isFinite {f : A ⟶ B}
    (hf : ¬ IsFinite (Hom.toSchemeHom f)) {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
    [CommRing L] [Nontrivial L] [Algebra K L] (ψ : Ω →ₐ[K] L) :
    Nat.card (mapHom Ω f).ker = 0 ∧ Nat.card (mapHom L f).ker = 0 := by
  have : Infinite (mapHom Ω f).ker :=
    not_finite_iff_infinite.mp (mt (isFinite_toSchemeHom_iff_finite_ker_mapHom f Ω).mpr hf)
  have : Infinite (mapHom L f).ker := .of_injective _ (kerMap_injective ψ ψ.toRingHom.injective f)
  exact ⟨Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite⟩

/-- **The order of the kernel on geometric points is invariant under extension of scalars.** For an
algebraically closed extension `Ω` of `K` and a homomorphism `ψ : Ω → L` of `K`-algebras to a
reduced ring with connected spectrum, for instance a domain, the kernels of `A(Ω) → B(Ω)` and
`A(L) → B(L)` have the same number of elements. If they are infinite, both sides are `0`. -/
theorem natCard_ker_mapHom_congr (f : A ⟶ B) {Ω L : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] [CommRing L] [IsReduced L] [ConnectedSpace (PrimeSpectrum L)] [Algebra K L]
    (ψ : Ω →ₐ[K] L) :
    Nat.card (mapHom Ω f).ker = Nat.card (mapHom L f).ker := by
  have := PrimeSpectrum.nonempty_iff_nontrivial.mp (inferInstance : Nonempty (PrimeSpectrum L))
  -- the underlying space of `Spec L` is the prime spectrum of `L`, by definition
  have : ConnectedSpace (Spec (.of L)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum L))
  by_cases hf : IsFinite (Hom.toSchemeHom f)
  · -- extension of scalars along `ψ` maps the lifts of `0` bijectively onto the lifts of `0`
    have h0 : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (mapHom Ω f 0).toMul.left =
        (mapHom L f 0).toMul.left := by
      rw [← map_zero (map ψ), ← map_mapHom, toMul_map_left]
    rw [natCard_ker_mapHom_eq_natCard_comp_eq f 0, natCard_ker_mapHom_eq_natCard_comp_eq f 0, ← h0]
    exact Nat.card_congr (.ofBijective _ ((Hom.toSchemeHom f).bijective_comp_of_isIntegralHom _ _))
  · obtain ⟨h, h'⟩ := natCard_ker_mapHom_eq_zero_of_not_isFinite hf ψ
    rw [h, h']

/-- **Over a separably closed field, the prime-to-characteristic part of the order of the kernel is
invariant under extension of scalars.** Let `Ω` be a separably closed extension of `K` and
`ψ : Ω → L` a homomorphism of `K`-algebras to a reduced ring with connected spectrum, for instance a
domain. For `ℓ` nonzero in `K`, the orders of the kernels of `A(Ω) → B(Ω)` and `A(L) → B(L)` have
the same `ℓ`-adic valuation. If `Ω` is algebraically closed, the orders are equal
(`natCard_ker_mapHom_congr`). -/
theorem factorization_natCard_ker_mapHom_congr (f : A ⟶ B) {Ω L : Type u} [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] [CommRing L] [IsReduced L] [ConnectedSpace (PrimeSpectrum L)] [Algebra K L]
    (ψ : Ω →ₐ[K] L) {ℓ : ℕ} (hℓ : (ℓ : K) ≠ 0) :
    (Nat.card (mapHom Ω f).ker).factorization ℓ = (Nat.card (mapHom L f).ker).factorization ℓ := by
  have := PrimeSpectrum.nonempty_iff_nontrivial.mp (inferInstance : Nonempty (PrimeSpectrum L))
  by_cases hp : ℓ.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  by_cases hf : IsFinite (Hom.toSchemeHom f)
  swap
  · obtain ⟨h, h'⟩ := natCard_ker_mapHom_eq_zero_of_not_isFinite hf ψ
    rw [h, h']
  have := finite_ker_mapHom f Ω
  have := finite_ker_mapHom f L
  apply Nat.pow_right_injective hp.two_le
  beta_reduce
  rw [← AddCommGroup.natCard_primaryComponent _ hp, ← AddCommGroup.natCard_primaryComponent _ hp]
  -- the points killed by a power of `ℓ` are the same over `Ω` and over `L`
  refine Nat.card_congr (.ofBijective (Subtype.map (kerMap ψ f) fun P ⟨k, hk⟩ ↦
    ⟨k, by rw [← map_nsmul, hk, map_zero]⟩)
    ⟨Subtype.map_injective _ (kerMap_injective ψ ψ.toRingHom.injective f), ?_⟩)
  rintro ⟨⟨P, hP⟩, k, hk⟩
  have hℓk : ((ℓ ^ k : ℕ) : K) ≠ 0 := by simpa using pow_ne_zero k hℓ
  have hkP : ℓ ^ k • P = 0 := congrArg Subtype.val hk
  obtain ⟨Q, rfl⟩ := mem_range_map_of_nsmul_eq_zero ψ hℓk hkP
  have hQ : mapHom Ω f Q = 0 := map_injective ψ ψ.injective (by rw [map_mapHom, hP, map_zero])
  exact ⟨⟨⟨Q, hQ⟩, k, Subtype.ext (map_injective ψ ψ.injective (by simpa using hkP))⟩,
    Subtype.ext (Subtype.ext (coe_kerMap_apply ψ f _))⟩

end TauCeti.AlgebraicGeometry.AbelianVariety.Points
