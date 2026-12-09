/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.CharZero
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.Frobenius.KaehlerSurjection
public import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.RegularLocalRing.Kunz
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.StalkDifferentials
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.Topology.Sober

/-!
# The differential smoothness criterion for normal schemes over perfect fields

Let `X` be a normal scheme, locally of finite type and pure of dimension `d` over a perfect
field `k` of prime characteristic. Then `X` is smooth over `k` if and only if `Ω_{X/k}` has a
locally free quotient of rank `d`.

At any point `x`, such a quotient gives a surjection `Ω[𝒪_{X,x}⁄k] → 𝒪_{X,x}ᵈ`. Its generic
rank is `d`: the generic point of the component through `x` belongs to the dense smooth locus,
where the differentials are free of rank `d`. The local Frobenius criterion then makes the
Frobenius of `𝒪_{X,x}` free, so Kunz's theorem makes that ring regular. Over a perfect field,
regularity at closed points implies smoothness. The converse uses the identity quotient of
the differentials of a smooth scheme.

Normality is essential. The cusp `y² = x³` in characteristic two has the free quotient
`dx ↦ 0`, `dy ↦ 1`, yet is singular. Perfectness is essential too: over `𝔽_p(t)`, for `p > 2`,
the regular curve `x^p + y² + t = 0` has the free quotient `dx ↦ 1`, `dy ↦ 0`, but is not smooth.

## References

* D. Duarte, L. Núñez-Betancourt, *Nash blowups in prime characteristic*, Rev. Mat. Iberoam.
  38 (2022), Theorem 3.10 and its proof.
* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 5.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] [PerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [IsNormalScheme X] {d : ℕ}

/-- **The Frobenius of a normal local ring is free from a quotient of the differentials.**
On a normal scheme locally of finite type and pure of dimension `d` over a perfect field of
prime characteristic `p`, a surjection `Ω[𝒪_{X,x}⁄k] → 𝒪_{X,x}ᵈ` makes Frobenius free. -/
theorem free_frobenius_stalk_of_kaehler_surjection (h : IsPureDimensional d X) {x : X}
    (q : Ω[X.presheaf.stalk x⁄k] →ₗ[X.presheaf.stalk x] (Fin d → X.presheaf.stalk x))
    (hq : Function.Surjective q) :
    letI : CharP (X.presheaf.stalk x) p :=
      charP_of_ringHom_of_prime (algebraMap k (X.presheaf.stalk x)) p
    (frobenius (X.presheaf.stalk x) p).Free := by
  have : CharP (X.presheaf.stalk x) p :=
    charP_of_ringHom_of_prime (algebraMap k (X.presheaf.stalk x)) p
  -- Localizing the domain `𝒪_{X,x}` at zero gives the stalk at its component's generic point.
  obtain ⟨η, hcoh, hηx, hzero⟩ :=
    Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq
      (⊥ : Ideal (X.presheaf.stalk x))
  have hmax : IsMax η := Order.coheight_eq_zero.mp (hcoh.trans (Ideal.height_bot))
  have hη : η ∈ genericPoints X :=
    TauCeti.mem_genericPoints_iff.mpr fun y (hy : y ⤳ η) ↦ (hy.antisymm (hmax hy)).eq
  have hηsm : η ∈ smoothLocusOfDim k X d := by
    have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    rw [smoothLocusOfDim_eq_smoothLocus h]
    exact Scheme.Opens.genericPoints_subset_of_dense _
      (X ↘ Spec (.of k)).dense_smoothLocus_of_perfectField hη
  let : Field (X.presheaf.stalk η) :=
    (isField_stalk_of_closure_mem_irreducibleComponents X η hη).toField
  let := (X.presheaf.stalkSpecializes hηx).hom.toAlgebra
  have : IsScalarTower k (X.presheaf.stalk x) (X.presheaf.stalk η) :=
    .of_algebraMap_eq fun c ↦ (Scheme.stalkSpecializes_algebraMap k hηx c).symm
  have hloc := Scheme.isLocalization_stalkSpecializes hηx
  have hcompl : (⊥ : Ideal (X.presheaf.stalk x)).primeCompl =
      nonZeroDivisors (X.presheaf.stalk x) := by
    ext a
    simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
  have : IsFractionRing (X.presheaf.stalk x) (X.presheaf.stalk η) := by
    simpa only [IsLocalization.AtPrime, hzero, hcompl] using hloc
  have := finite_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim k hηsm
  exact free_frobenius_of_kaehler_surjection (K := X.presheaf.stalk η) q hq
    (by simpa using (finrank_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim k hηsm).symm)

include p in
/-- **A free quotient of the differentials forces smoothness for normal schemes.** A normal
scheme locally of finite type and pure of dimension `d` over a perfect field of prime
characteristic is smooth if its differentials admit a locally free quotient of rank `d`. -/
theorem HasLocallyFreeQuotientOfDifferentials.smooth_of_isNormalScheme
    (h : IsPureDimensional d X) (hq : HasLocallyFreeQuotientOfDifferentials k X d) :
    Smooth (X ↘ Spec (.of k)) := by
  refine (X ↘ Spec (.of k)).smooth_iff_isRegularLocalRing_closedPoints.mpr fun x _ ↦ ?_
  obtain ⟨q, hsurj⟩ := hq.exists_surjective_stalk x
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    Algebra.EssFiniteType.isNoetherianRing k (X.presheaf.stalk x)
  have : CharP (X.presheaf.stalk x) p :=
    charP_of_ringHom_of_prime (algebraMap k (X.presheaf.stalk x)) p
  exact IsRegularLocalRing.of_flat_frobenius p
    (free_frobenius_stalk_of_kaehler_surjection h q hsurj).flat

include p in
/-- **The differential smoothness criterion over a perfect field of prime characteristic.**
A normal scheme locally of finite type and pure of dimension `d` over a perfect field is
smooth if and only if its differentials admit a locally free quotient of rank `d`. -/
theorem smooth_iff_hasLocallyFreeQuotientOfDifferentials_of_isNormalScheme
    (h : IsPureDimensional d X) :
    Smooth (X ↘ Spec (.of k)) ↔ HasLocallyFreeQuotientOfDifferentials k X d :=
  ⟨fun _ ↦ hasLocallyFreeQuotientOfDifferentials_of_smooth k X d h,
    fun hq ↦ hq.smooth_of_isNormalScheme (p := p) h⟩

end TauCeti.AlgebraicGeometry
