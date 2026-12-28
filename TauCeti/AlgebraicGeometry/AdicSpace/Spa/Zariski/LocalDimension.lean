/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.MaximalIdealPoint.Dense
public import TauCeti.RingTheory.Affinoid.Subdomain.KrullDimension

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Subdomain
import TauCeti.RingTheory.Affinoid.KrullDimension
import TauCeti.RingTheory.Huber.Restricted.Noetherian
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Complete
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.ResidueField
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Local dimension at points of a rigid affinoid

For `x ∈ Spa(A, A°)`, `affinoidLocalDim` is the largest dimension of a component of `Spec A`
through the support of `x`. It is upper semicontinuous in the adic topology and at a classical
point it is the height of the corresponding maximal ideal. In particular it need not be the
height of the support at a nonclassical point.

This component formula computes the minimum of the dimensions of affinoid neighbourhoods:
`ringKrullDim_eq_iSup_affinoidLocalDim` computes the dimension of a subdomain from its open
adic trace, and `exists_rational_affinoidLocalDim_eq_ringKrullDim` gives arbitrarily small
rational neighbourhoods attaining the minimum. The comparison uses the classical subdomain
algebra representing the trace on maximal ideals, not a choice of norm on the ambient algebra.

Along a ring surjection `φ : A → B` of affinoid algebras, the local dimension of `Spa(B, B°)` at
`y` is computed on the primes of `A` minimal over `ker φ` and contained in `φ⁻¹(supp y)`
(`affinoidLocalDim_eq_iSup_minimalPrimes_ker`), and it is at most the local dimension of
`Spa(A, A°)` at any point whose support contains `φ⁻¹(supp y)`
(`affinoidLocalDim_le_of_surjective`). These are comparisons of supports only: no continuity of
`φ` is assumed, so no map of adic spaces is involved.

See B. Conrad, *Irreducible components of rigid spaces*, §2.1, and B. Bhatt and D. Hansen,
*The six functors for Zariski-constructible sheaves in rigid geometry*, Proposition 2.9.
-/

public section

namespace TauCeti.ValuationSpectrum

open Filter Set Topology Huber

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] [Algebra K A]
  (hA : IsTopologicallyFiniteType (algebraMap K A))

include hA in
private theorem exists_nat_eq_iSup_ringKrullDim_quotient (x : spa (powerBoundedSubring A)) :
    ∃ n : ℕ, (n : WithBot ℕ∞) =
      ⨆ p ∈ {p ∈ minimalPrimes A | p ≤ x.val.supp}, ringKrullDim (A ⧸ p) := by
  have := hA.isNoetherianRing
  let S := {p ∈ minimalPrimes A | p ≤ x.val.supp}
  have hS : S.Finite := (minimalPrimes.finite_of_isNoetherianRing A).subset (sep_subset _ _)
  have hne : S.Nonempty := by
    obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le (J := x.val.supp) bot_le
    exact ⟨p, hp, hpx⟩
  obtain ⟨p, hp, heq⟩ := hne.ciSup_mem_image (f := fun p ↦ ringKrullDim (A ⧸ p)) hS
  have := hp.1.1.1
  have hAlg := (isAffinoidAlgebra_iff K A).mpr hA.exists_surjective_algHom
  obtain ⟨n, hn, -⟩ := (hAlg.quotient p).exists_ringKrullDim_eq_finite_injective
  exact ⟨n, hn.symm.trans heq⟩

/-- The local dimension of a rigid affinoid at `x`, computed on the components through `x`.
It is the minimum of the dimensions of affinoid neighbourhoods of `x`. -/
noncomputable def affinoidLocalDim (x : spa (powerBoundedSubring A)) : ℕ :=
  (exists_nat_eq_iSup_ringKrullDim_quotient hA x).choose

/-- The local dimension is the largest dimension of a component through the support. -/
theorem affinoidLocalDim_eq_iSup (x : spa (powerBoundedSubring A)) :
    (affinoidLocalDim hA x : WithBot ℕ∞) =
      ⨆ p ∈ {p ∈ minimalPrimes A | p ≤ x.val.supp}, ringKrullDim (A ⧸ p) :=
  (exists_nat_eq_iSup_ringKrullDim_quotient hA x).choose_spec

/-- If `Spec A` is irreducible, every point of `Spa(A, A°)` has local dimension `dim A`. -/
theorem affinoidLocalDim_eq_of_irreducibleSpace [IrreducibleSpace (PrimeSpectrum A)]
    (x : spa (powerBoundedSubring A)) :
    (affinoidLocalDim hA x : WithBot ℕ∞) = ringKrullDim A := by
  have : (nilradical A).IsPrime := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp ‹_›
  have hmin : minimalPrimes A = {nilradical A} := by
    rw [← Ideal.minimalPrimes_eq_subsingleton_self (I := nilradical A), nilradical,
      Ideal.radical_minimalPrimes, Ideal.zero_eq_bot]
  simp [affinoidLocalDim_eq_iSup, hmin, iSup_and, nilradical_le_prime x.val.supp]

/-- Near any point the local dimension is at most its value at that point. -/
theorem eventually_affinoidLocalDim_le (x : spa (powerBoundedSubring A)) :
    ∀ᶠ y in 𝓝 x, affinoidLocalDim hA y ≤ affinoidLocalDim hA x := by
  have := hA.isNoetherianRing
  have h : ∀ᶠ y : spa (powerBoundedSubring A) in 𝓝 x,
      ∀ p ∈ minimalPrimes A, p ≤ y.val.supp → p ≤ x.val.supp := by
    refine (eventually_all_finite (minimalPrimes.finite_of_isNoetherianRing A)).mpr fun p _ ↦ ?_
    by_cases hp : p ≤ x.val.supp
    · exact Eventually.of_forall fun _ _ ↦ hp
    · exact ((isClosed_support_locus (powerBoundedSubring A) p).isOpen_compl.eventually_mem hp).mono
        fun _ hy hpy ↦ (hy hpy).elim
  filter_upwards [h] with y hy
  suffices (affinoidLocalDim hA y : WithBot ℕ∞) ≤ affinoidLocalDim hA x by exact_mod_cast this
  rw [affinoidLocalDim_eq_iSup, affinoidLocalDim_eq_iSup]
  exact iSup_le_iSup_of_subset fun p hp ↦ ⟨hp.1, hy p hp.1 hp.2⟩

/-- Local dimension is upper semicontinuous for the adic topology. -/
theorem upperSemicontinuous_affinoidLocalDim : UpperSemicontinuous (affinoidLocalDim hA) :=
  fun x _ hx ↦ (eventually_affinoidLocalDim_le hA x).mono fun _ hy ↦ hy.trans_lt hx

section Surjective

/-! ### Local dimension along a ring surjection

For a ring surjection `φ : A → B` of affinoid algebras, the local dimension of `Spa(B, B°)` at a
point `y` depends only on the support `supp y`, and it is computed on the components of
`V(ker φ) ⊆ Spec A`, that is on the primes of `A` minimal over `ker φ`. It is compared with the
local dimension of `Spa(A, A°)` at every point whose support contains `φ⁻¹(supp y)`; this is a
condition on supports, not on valuations, and is weaker than being the pullback of `y`. -/

variable {B : Type*} [CommRing B] [TopologicalSpace B] [NonarchimedeanRing B] [Algebra K B]
  (hB : IsTopologicallyFiniteType (algebraMap K B)) {φ : A →+* B}

omit [TopologicalSpace A] [NonarchimedeanRing A] [Algebra K A] in
include hB in
/-- Along a ring surjection `φ : A → B` of affinoid algebras, the local dimension of
`Spa(B, B°)` at `y` is the largest dimension of a component of `V(ker φ) ⊆ Spec A` through
`φ⁻¹(supp y)`. -/
theorem affinoidLocalDim_eq_iSup_minimalPrimes_ker (hφ : Function.Surjective φ)
    (y : spa (powerBoundedSubring B)) :
    (affinoidLocalDim hB y : WithBot ℕ∞) =
      ⨆ P ∈ {P ∈ (RingHom.ker φ).minimalPrimes | P ≤ y.val.supp.comap φ},
        ringKrullDim (A ⧸ P) := by
  have hmin : (RingHom.ker φ).minimalPrimes = Ideal.comap φ '' minimalPrimes B := by
    rw [RingHom.ker_eq_comap_bot]
    exact Ideal.comap_minimalPrimes_eq_of_surjective hφ ⊥
  -- `B ⧸ P` is the quotient of `A` by the pullback of `P`.
  have hdim (P : Ideal B) : ringKrullDim (A ⧸ P.comap φ) = ringKrullDim (B ⧸ P) :=
    (RingEquiv.ofBijective (Ideal.quotientMap P φ le_rfl)
      ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective hφ⟩).ringKrullDim
  rw [affinoidLocalDim_eq_iSup, hmin]
  simp_rw [Set.mem_sep_iff, iSup_and, iSup_image, Ideal.comap_le_comap_iff_of_surjective φ hφ, hdim]

include hB in
/-- **Local dimension does not grow along a ring surjection.** If `φ : A → B` is a ring surjection
of affinoid algebras, `y ∈ Spa(B, B°)` and `x ∈ Spa(A, A°)` satisfy `φ⁻¹(supp y) ≤ supp x`, then
the local dimension of `Spa(B, B°)` at `y` is at most that of `Spa(A, A°)` at `x`. The hypothesis
is a condition on supports only; it holds, with equality, whenever `x` has support `φ⁻¹(supp y)`,
for instance when the valuation of `x` is that of `y` composed with `φ`. -/
theorem affinoidLocalDim_le_of_surjective (hφ : Function.Surjective φ)
    {x : spa (powerBoundedSubring A)} {y : spa (powerBoundedSubring B)}
    (hxy : y.val.supp.comap φ ≤ x.val.supp) :
    affinoidLocalDim hB y ≤ affinoidLocalDim hA x := by
  suffices (affinoidLocalDim hB y : WithBot ℕ∞) ≤ affinoidLocalDim hA x by exact_mod_cast this
  rw [affinoidLocalDim_eq_iSup_minimalPrimes_ker hB hφ, affinoidLocalDim_eq_iSup]
  refine iSup₂_le fun P hP ↦ ?_
  have := hP.1.1.1
  obtain ⟨p, hp, hpP⟩ := Ideal.exists_minimalPrimes_le (J := P) bot_le
  exact le_iSup₂_of_le p ⟨hp, hpP.trans (hP.2.trans hxy)⟩
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hpP))

end Surjective

variable [ContinuousSMul K A]

/-- At a classical point local dimension is the height of the corresponding maximal ideal,
i.e. the Krull dimension of the localization of the affinoid algebra at that ideal. -/
@[simp]
theorem affinoidLocalDim_maximalSpectrumToSpa (m : MaximalSpectrum A) :
    (affinoidLocalDim hA (maximalSpectrumToSpa K hA m) : WithBot ℕ∞) = m.asIdeal.height := by
  have hAlg := (isAffinoidAlgebra_iff K A).mpr hA.exists_surjective_algHom
  rw [affinoidLocalDim_eq_iSup, supp_maximalSpectrumToSpa]
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_) ?_
  · have := hp.1.1.1
    exact hAlg.ringKrullDim_quotient_le_height hp.2
  · obtain ⟨p, hp, hpm, heq⟩ :=
      hAlg.exists_mem_minimalPrimes_height_eq_ringKrullDim_quotient m.asIdeal
    exact le_iSup₂_of_le p ⟨hp, hpm⟩ heq.le

/-- Every neighbourhood of `x` contains a classical point of the same local dimension as `x`. -/
theorem exists_maximalSpectrumToSpa_mem_and_affinoidLocalDim_eq {x : spa (powerBoundedSubring A)}
    {U : Set (spa (powerBoundedSubring A))} (hU : U ∈ 𝓝 x) :
    ∃ m : MaximalSpectrum A, maximalSpectrumToSpa K hA m ∈ U ∧
      affinoidLocalDim hA x = affinoidLocalDim hA (maximalSpectrumToSpa K hA m) := by
  have := hA.isTateRing
  obtain ⟨V, hV, hx, hVU⟩ := (isTopologicalBasis_spaRationalFamily _).mem_nhds_iff.mp
    (inter_mem hU (eventually_affinoidLocalDim_le hA x))
  obtain ⟨T, s, -, rfl⟩ := mem_spaRationalFamily_iff.mp hV
  obtain ⟨m, hm, hmV⟩ := exists_maximalSpectrumToSpa_mem_rationalSubset hA hx
  have hmU := hVU (a := maximalSpectrumToSpa K hA m) hmV
  refine ⟨m, hmU.1, le_antisymm ?_ hmU.2⟩
  suffices (affinoidLocalDim hA x : WithBot ℕ∞) ≤
      affinoidLocalDim hA (maximalSpectrumToSpa K hA m) by exact_mod_cast this
  rw [affinoidLocalDim_eq_iSup, affinoidLocalDim_eq_iSup, supp_maximalSpectrumToSpa]
  exact iSup_le_iSup_of_subset fun _ hp ↦ ⟨hp.1, hp.2.trans hm⟩

/-- For an adic open `U` with classical trace represented by an affinoid subdomain `A → B`,
`dim B` is the supremum of the local dimensions on `U`, with value `⊥` for the empty open. -/
theorem ringKrullDim_eq_iSup_affinoidLocalDim {B : Type u} [CommRing B] [Algebra K B]
    {φ : A →ₐ[K] B} {U : Set (spa (powerBoundedSubring A))} (hU : IsOpen U)
    (hφ : IsAffinoidSubdomainMap φ (maximalSpectrumToSpa K hA ⁻¹' U)) :
    ringKrullDim B = ⨆ x ∈ U, (affinoidLocalDim hA x : WithBot ℕ∞) := by
  have hAlg := (isAffinoidAlgebra_iff K A).mpr hA.exists_surjective_algHom
  rw [hφ.ringKrullDim_eq_iSup_height hAlg]
  refine le_antisymm (iSup₂_le fun m hm ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
  · exact le_iSup₂_of_le (maximalSpectrumToSpa K hA m) hm
      (affinoidLocalDim_maximalSpectrumToSpa hA m).ge
  · obtain ⟨m, hm, hxm⟩ :=
      exists_maximalSpectrumToSpa_mem_and_affinoidLocalDim_eq hA (hU.mem_nhds hx)
    refine le_iSup₂_of_le m hm ?_
    rw [hxm, affinoidLocalDim_maximalSpectrumToSpa]

/-- The local dimension at `x` is bounded by the dimension of any affinoid subdomain
representing the classical trace of an open neighbourhood of `x`. -/
theorem affinoidLocalDim_le_ringKrullDim {B : Type u} [CommRing B] [Algebra K B]
    {φ : A →ₐ[K] B} {U : Set (spa (powerBoundedSubring A))} {x : spa (powerBoundedSubring A)}
    (hU : IsOpen U) (hx : x ∈ U)
    (hφ : IsAffinoidSubdomainMap φ (maximalSpectrumToSpa K hA ⁻¹' U)) :
    (affinoidLocalDim hA x : WithBot ℕ∞) ≤ ringKrullDim B := by
  rw [ringKrullDim_eq_iSup_affinoidLocalDim hA hU hφ]
  exact le_iSup₂_of_le x hx le_rfl

/-- Every neighbourhood contains a rational neighbourhood whose affinoid algebra has dimension
exactly the local dimension at `x`. The algebra represents the classical trace of this rational
neighbourhood. -/
theorem exists_rational_affinoidLocalDim_eq_ringKrullDim {x : spa (powerBoundedSubring A)}
    {U : Set (spa (powerBoundedSubring A))} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ spaRationalFamily (powerBoundedSubring A), x ∈ V ∧ V ⊆ U ∧
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B) (φ : A →ₐ[K] B),
        IsAffinoidSubdomainMap φ (maximalSpectrumToSpa K hA ⁻¹' V) ∧
          (affinoidLocalDim hA x : WithBot ℕ∞) = ringKrullDim B := by
  have := hA.isTateRing
  have hAlg := (isAffinoidAlgebra_iff K A).mpr hA.exists_surjective_algHom
  obtain ⟨V, hV, hx, hsub⟩ := (isTopologicalBasis_spaRationalFamily _).mem_nhds_iff.mp
    (inter_mem hU (eventually_affinoidLocalDim_le hA x))
  refine ⟨V, hV, hx, hsub.trans inter_subset_left, ?_⟩
  have htrace := isRationalDomain_preimage_maximalSpectrumToSpa hA hV
  obtain ⟨m, g, f, h, heq⟩ := isRationalDomain_iff.mp htrace
  let D := AffinoidSubdomain.rational hAlg h
  have hφ : IsAffinoidSubdomainMap D.toSections (maximalSpectrumToSpa K hA ⁻¹' V) := by
    rw [heq, ← AffinoidSubdomain.coe_rational hAlg h]
    exact D.isAffinoidSubdomainMap
  refine ⟨D.sections, inferInstance, inferInstance, D.toSections, hφ, ?_⟩
  have hopen := (isTopologicalBasis_spaRationalFamily _).isOpen hV
  refine le_antisymm (affinoidLocalDim_le_ringKrullDim hA hopen hx hφ) ?_
  rw [ringKrullDim_eq_iSup_affinoidLocalDim hA hopen hφ]
  refine iSup₂_le fun y hy ↦ ?_
  exact_mod_cast (hsub hy).2

end TauCeti.ValuationSpectrum
