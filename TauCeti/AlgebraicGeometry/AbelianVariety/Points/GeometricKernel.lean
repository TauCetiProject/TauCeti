/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Primary.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.FiniteKernel
import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Points
import TauCeti.AlgebraicGeometry.Morphisms.Integral.FieldPoints

/-!
# The kernel of a homomorphism on geometric points

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K` and `Ω` a separably closed
extension of `K`. Then `f` is finite exactly when the kernel of `A(Ω) → B(Ω)` is finite
(`AbelianVariety.isFinite_toSchemeHom_iff_finite_ker_mapHom`). For surjective `f` this characterizes
isogenies (`AbelianVariety.isIsogeny_iff_finite_ker_mapHom`). In terms of `Nat.card`, the order of
the kernel is `0` exactly when `f` is not finite, respectively not an isogeny
(`AbelianVariety.Points.natCard_ker_mapHom_eq_zero_iff`,
`AbelianVariety.Points.natCard_ker_mapHom_eq_zero_iff_not_isIsogeny`).

Suppose that `Ω` is algebraically closed. The order of the kernel of `A(Ω) → B(Ω)` does not change
when `Ω` is replaced by a reduced `Ω`-algebra with connected spectrum, for instance a domain
(`AbelianVariety.Points.natCard_ker_mapHom_congr`). If `f` is finite, then the geometric points of
its kernel do not change under such an extension
(`AbelianVariety.Points.kerMap_bijective_of_isFinite`); otherwise both kernels are infinite.

If `Ω` is only separably closed, then the kernel can acquire new points, but none of order prime to
the characteristic: for `ℓ` nonzero in `K`, the points of the kernel killed by a power of `ℓ` do not
change (`AbelianVariety.Points.primaryComponent_kerMap_bijective`). So the `ℓ`-adic valuation of the
order does not change, for a prime `ℓ` nonzero in `K`
(`AbelianVariety.Points.factorization_natCard_ker_mapHom_congr`).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- **A homomorphism of abelian varieties is finite exactly when its kernel has finitely many points
with values in a separably closed extension** `Ω` of the ground field. -/
theorem isFinite_toSchemeHom_iff_finite_ker_mapHom (f : A ⟶ B) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] [Algebra K Ω] :
    IsFinite (Hom.toSchemeHom f) ↔ Finite (Points.mapHom Ω f).ker := by
  refine ⟨fun _ ↦ Points.finite_ker_mapHom f Ω, fun _ ↦ ?_⟩
  obtain ⟨ℓ, hℓp, hℓ⟩ := exists_prime_natCast_ne_zero K
  have : Fact ℓ.Prime := ⟨hℓp⟩
  exact (isFinite_toSchemeHom_iff_tateMap_injective f hℓ).mpr
    (tateMap_injective_of_finite_ker_mapHom ℓ f Ω)

/-- **A surjective homomorphism of abelian varieties is an isogeny exactly when its kernel has
finitely many points with values in a separably closed extension** `Ω` of the ground field. -/
theorem isIsogeny_iff_finite_ker_mapHom (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)] (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] [Algebra K Ω] : IsIsogeny f ↔ Finite (Points.mapHom Ω f).ker := by
  rw [isIsogeny_iff, isFinite_toSchemeHom_iff_finite_ker_mapHom f Ω]
  exact and_iff_left inferInstance

namespace Points

/-- **The order of the kernel on points with values in a separably closed field is `0`**, that is,
the kernel is infinite, exactly when the homomorphism is not finite. -/
theorem natCard_ker_mapHom_eq_zero_iff (f : A ⟶ B) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] : Nat.card (mapHom Ω f).ker = 0 ↔ ¬ IsFinite (Hom.toSchemeHom f) := by
  rw [isFinite_toSchemeHom_iff_finite_ker_mapHom f Ω, not_finite_iff_infinite, Nat.card_eq_zero,
    or_iff_right (not_isEmpty_of_nonempty _)]

/-- For a surjective homomorphism, the order of the kernel on points with values in a separably
closed field is `0`, that is, the kernel is infinite, exactly when the homomorphism is not an
isogeny. -/
theorem natCard_ker_mapHom_eq_zero_iff_not_isIsogeny (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra K Ω] :
    Nat.card (mapHom Ω f).ker = 0 ↔ ¬ IsIsogeny f := by
  rw [natCard_ker_mapHom_eq_zero_iff, isIsogeny_iff]
  exact not_congr (and_iff_left (inferInstanceAs (Surjective (Hom.toSchemeHom f)))).symm

/-- If `f` is not finite, then the kernel of `A(L) → B(L)` is infinite for every nonzero algebra `L`
over a separably closed extension `Ω` of `K`, since it contains the kernel of `A(Ω) → B(Ω)`. -/
private theorem natCard_ker_mapHom_eq_zero_of_not_isFinite {f : A ⟶ B}
    (hf : ¬ IsFinite (Hom.toSchemeHom f)) {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
    [CommRing L] [Nontrivial L] [Algebra K L] (ψ : Ω →ₐ[K] L) :
    Nat.card (mapHom L f).ker = 0 := by
  have : Infinite (mapHom Ω f).ker :=
    not_finite_iff_infinite.mp (mt (isFinite_toSchemeHom_iff_finite_ker_mapHom f Ω).mpr hf)
  have : Infinite (mapHom L f).ker := .of_injective _ (kerMap_injective ψ ψ.toRingHom.injective f)
  exact Nat.card_eq_zero_of_infinite

/-- **The kernel of a finite homomorphism on geometric points does not grow under extension of
scalars.** For an algebraically closed extension `Ω` of `K` and a homomorphism `ψ : Ω → L` of
`K`-algebras to a reduced ring with connected spectrum, for instance a domain, every point of the
kernel of `A(L) → B(L)` comes from exactly one point of the kernel of `A(Ω) → B(Ω)`. -/
theorem kerMap_bijective_of_isFinite (f : A ⟶ B) [IsFinite (Hom.toSchemeHom f)] {Ω L : Type u}
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [CommRing L] [IsReduced L]
    [ConnectedSpace (PrimeSpectrum L)] [Algebra K L] (ψ : Ω →ₐ[K] L) :
    Function.Bijective (kerMap ψ f) := by
  have := PrimeSpectrum.nonempty_iff_nontrivial.mp (inferInstance : Nonempty (PrimeSpectrum L))
  -- the underlying space of `Spec L` is the prime spectrum of `L`, by definition
  have : ConnectedSpace (Spec (.of L)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum L))
  have := finite_ker_mapHom f L
  refine (Nat.bijective_iff_injective_and_card _).mpr
    ⟨kerMap_injective ψ ψ.toRingHom.injective f, ?_⟩
  -- extension of scalars along `ψ` maps the lifts of `0` bijectively onto the lifts of `0`
  have h0 : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (mapHom Ω f 0).toMul.left =
      (mapHom L f 0).toMul.left := by
    rw [← map_zero (map ψ), ← map_mapHom, toMul_map_left]
  rw [natCard_ker_mapHom_eq_natCard_comp_eq f 0, natCard_ker_mapHom_eq_natCard_comp_eq f 0, ← h0]
  exact Nat.card_congr (.ofBijective _ ((Hom.toSchemeHom f).bijective_comp_of_isIntegralHom _ _))

/-- **The order of the kernel on geometric points is invariant under extension of scalars.** For an
algebraically closed extension `Ω` of `K` and a homomorphism `ψ : Ω → L` of `K`-algebras to a
reduced ring with connected spectrum, for instance a domain, the kernels of `A(Ω) → B(Ω)` and
`A(L) → B(L)` have the same number of elements. If they are infinite, both sides are `0`. -/
theorem natCard_ker_mapHom_congr (f : A ⟶ B) {Ω L : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] [CommRing L] [IsReduced L] [ConnectedSpace (PrimeSpectrum L)] [Algebra K L]
    (ψ : Ω →ₐ[K] L) :
    Nat.card (mapHom Ω f).ker = Nat.card (mapHom L f).ker := by
  by_cases hf : IsFinite (Hom.toSchemeHom f)
  · exact Nat.card_congr (.ofBijective _ (kerMap_bijective_of_isFinite f ψ))
  · have := PrimeSpectrum.nonempty_iff_nontrivial.mp (inferInstance : Nonempty (PrimeSpectrum L))
    rw [(natCard_ker_mapHom_eq_zero_iff f Ω).mpr hf,
      natCard_ker_mapHom_eq_zero_of_not_isFinite hf ψ]

/-- **Over a separably closed field, the prime-to-characteristic part of the kernel is invariant
under extension of scalars.** Let `Ω` be a separably closed extension of `K` and `ψ : Ω → L` a
homomorphism of `K`-algebras to a ring with connected spectrum, for instance a local ring or a
domain. For a natural number `ℓ` nonzero in `K`, every point of the kernel of `A(L) → B(L)` killed
by a power of `ℓ` comes from exactly one such point of the kernel of `A(Ω) → B(Ω)`. The kernels may
be infinite. -/
theorem primaryComponent_kerMap_bijective (f : A ⟶ B) {Ω L : Type u} [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] [CommRing L] [ConnectedSpace (PrimeSpectrum L)] [Algebra K L] (ψ : Ω →ₐ[K] L)
    {ℓ : ℕ} (hℓ : (ℓ : K) ≠ 0) : Function.Bijective ((kerMap ψ f).primaryComponent ℓ) := by
  have := PrimeSpectrum.nonempty_iff_nontrivial.mp (inferInstance : Nonempty (PrimeSpectrum L))
  have hψ : Function.Injective ψ := ψ.toRingHom.injective
  refine ⟨(kerMap ψ f).primaryComponent_injective (kerMap_injective ψ hψ f) ℓ, ?_⟩
  rintro ⟨⟨P, hP⟩, hPℓ⟩
  obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp hPℓ
  have hkP : ℓ ^ k • P = 0 := by simpa using congrArg Subtype.val hk
  obtain ⟨Q, rfl⟩ := mem_range_map_of_nsmul_eq_zero ψ (by simpa using pow_ne_zero k hℓ) hkP
  have hQ : Q ∈ (mapHom Ω f).ker := AddMonoidHom.mem_ker.mpr <| map_injective ψ hψ <| by
    rw [map_mapHom, AddMonoidHom.mem_ker.mp hP, map_zero]
  have hQℓ : (⟨Q, hQ⟩ : (mapHom Ω f).ker) ∈ AddCommGroup.primaryComponent (mapHom Ω f).ker ℓ :=
    AddCommGroup.mem_primaryComponent.mpr
      ⟨k, Subtype.ext (map_injective ψ hψ (by simpa using hkP))⟩
  exact ⟨⟨⟨Q, hQ⟩, hQℓ⟩, Subtype.ext (Subtype.ext (by simp))⟩

/-- **Over a separably closed field, the prime-to-characteristic part of the order of the kernel is
invariant under extension of scalars.** Let `Ω` be a separably closed extension of `K` and
`ψ : Ω → L` a homomorphism of `K`-algebras to a reduced ring with connected spectrum, for instance a
domain. For a prime `ℓ` nonzero in `K`, the orders of the kernels of `A(Ω) → B(Ω)` and
`A(L) → B(L)` have the same `ℓ`-adic valuation. If `ℓ` is not prime, both sides are `0`, by the
convention for `Nat.factorization`. If `Ω` is algebraically closed, the orders are equal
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
  · rw [(natCard_ker_mapHom_eq_zero_iff f Ω).mpr hf,
      natCard_ker_mapHom_eq_zero_of_not_isFinite hf ψ]
  have := finite_ker_mapHom f Ω
  have := finite_ker_mapHom f L
  apply Nat.pow_right_injective hp.two_le
  beta_reduce
  rw [← AddCommGroup.natCard_primaryComponent _ hp, ← AddCommGroup.natCard_primaryComponent _ hp]
  exact Nat.card_congr (.ofBijective _ (primaryComponent_kerMap_bijective f ψ hℓ))

end Points

end TauCeti.AlgebraicGeometry.AbelianVariety
