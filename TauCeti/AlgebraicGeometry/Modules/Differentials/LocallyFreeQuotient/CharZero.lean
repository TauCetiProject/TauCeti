/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Support
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.Basic
public import TauCeti.Topology.PureDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.StalkDifferentials
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.PureDimensional
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.RingTheory.Kaehler.DifferentialCriterion
import TauCeti.RingTheory.Support.Basic
import TauCeti.Topology.Sober

/-!
# The differential smoothness criterion in characteristic zero

Let `k` be a field of characteristic zero and `X` a reduced scheme, locally of finite type and pure
of dimension `d` over `k`. Then `X` is smooth over `k` if and only if its sheaf of differentials
`Ω_{X/k}` admits a locally free quotient of rank `d`. With the triviality criterion for the Nash
blowup, this is Nobile's theorem that the Nash blowup of `X` is an isomorphism exactly when `X`
is smooth.

The forward implication holds over every field: a smooth `X` pure of dimension `d` is smooth of
relative dimension `d`, and the identity of `Ω_{X/k}` is a quotient as required.

For the backward implication it suffices, over the perfect field `k`, that the local ring
`R = 𝒪_{X,x}` at every closed point `x` is regular. The given quotient has a stalk at `x`, a
surjection `q : Ω[R⁄k] → Rᵈ`, and the local algebra of Nobile's proof
(`TauCeti.KaehlerDifferential.isRegularLocalRing_of_surjective_of_charZero`) makes `R` regular once
four inputs are known:

* the kernel of `q` vanishes at the minimal primes of `R`
  (`TauCeti.AlgebraicGeometry.notMem_support_ker_of_mem_minimalPrimes_stalk`). A minimal prime of
  `R` is the prime of a generization `η` of `x` with no proper generization, the generic point of an
  irreducible component. As `X` is reduced and `k` perfect, the smooth locus is dense, so it
  contains `η` (only this density is used), and `Ω[𝒪_{X,η}⁄k]` is free of rank `d`. Since
  `𝒪_{X,η}` is the localization of `R` at that prime, `q` localizes to a surjection between free
  modules of rank `d`, which is injective;
* a prime of `R` whose residue field has transcendence degree at least `d` is minimal, and
  `dim R = d`, both from the pure dimension of `X`;
* the residue field `κ(x)` is formally étale over `k`: it is algebraic over `k` because `x` is
  closed, hence separable as `k` is perfect.

Reducedness is needed: `Spec ℚ[ε]/(ε²)` is pure of dimension `0` with the zero quotient of rank
`0`, but is not smooth. Characteristic zero is needed: over `𝔽₂` the cusp `y² = x³` has a locally
free quotient of rank one of its differentials but is not smooth.

## Main results

* `TauCeti.AlgebraicGeometry.notMem_support_ker_of_mem_minimalPrimes_stalk`: on a scheme pure of
  dimension `d` over a field with dense smooth locus, a surjection `Ω[𝒪_{X,x}⁄k] → 𝒪_{X,x}ᵈ` has
  kernel vanishing at every minimal prime of `𝒪_{X,x}`.
* `TauCeti.AlgebraicGeometry.hasLocallyFreeQuotientOfDifferentials_of_smooth`: a smooth scheme
  pure of dimension `d` over a field has a locally free quotient of rank `d` of its differentials.
* `TauCeti.AlgebraicGeometry.HasLocallyFreeQuotientOfDifferentials.smooth_of_charZero`: in
  characteristic zero, a reduced scheme pure of dimension `d` whose differentials have a locally
  free quotient of rank `d` is smooth.
* `TauCeti.AlgebraicGeometry.smooth_iff_hasLocallyFreeQuotientOfDifferentials_of_charZero`: the
  differential smoothness criterion in characteristic zero.

## References

* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 2, Proposition 2.3.
* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), Theorem 2.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ}

/-- **Minimal primes of a stalk come from smooth generic points.** On a scheme pure of
dimension `d` over a field with dense smooth locus, each minimal prime of `𝒪_{X,x}` is the
prime lying under the maximal ideal at a generic point `η ⤳ x` in `X_sm^{(d)}`. -/
theorem exists_genericPoint_specializes_of_mem_minimalPrimes_stalk (h : IsPureDimensional d X)
    (hsm : Dense ((X ↘ Spec (.of k)).smoothLocus : Set X)) {x : X}
    (P : Ideal (X.presheaf.stalk x)) [P.IsPrime]
    (hP : P ∈ minimalPrimes (X.presheaf.stalk x)) :
    ∃ η : X, η ∈ genericPoints X ∧ η ∈ smoothLocusOfDim k X d ∧ ∃ hηx : η ⤳ x,
      (maximalIdeal (X.presheaf.stalk η)).comap (X.presheaf.stalkSpecializes hηx).hom = P := by
  obtain ⟨η, hcoh, hηx, hcomap⟩ :=
    Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq P
  have hmax : IsMax η := Order.coheight_eq_zero.mp (hcoh.trans (Ideal.height_eq_zero_iff.mpr hP))
  have hη : η ∈ genericPoints X :=
    TauCeti.mem_genericPoints_iff.mpr fun y (hy : y ⤳ η) ↦ (hy.antisymm (hmax hy)).eq
  refine ⟨η, hη, ?_, hηx, hcomap⟩
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  rw [smoothLocusOfDim_eq_smoothLocus h]
  exact _root_.AlgebraicGeometry.Scheme.Opens.genericPoints_subset_of_dense _ hsm hη

/-- **A free quotient of the differentials is an isomorphism at the minimal primes.** Let `X` be a
scheme, locally of finite type and pure of dimension `d` over a field `k`, whose smooth locus is
dense (for instance `X` reduced and `k` perfect), and let `q : Ω[𝒪_{X,x}⁄k] → 𝒪_{X,x}ᵈ` be
surjective. Then the kernel of `q` vanishes at every minimal prime of `𝒪_{X,x}`. -/
theorem notMem_support_ker_of_mem_minimalPrimes_stalk (h : IsPureDimensional d X)
    (hsm : Dense ((X ↘ Spec (.of k)).smoothLocus : Set X)) {x : X}
    {q : Ω[X.presheaf.stalk x⁄k] →ₗ[X.presheaf.stalk x] (Fin d → X.presheaf.stalk x)}
    (hq : Function.Surjective q) {p : PrimeSpectrum (X.presheaf.stalk x)}
    (hp : p.asIdeal ∈ minimalPrimes (X.presheaf.stalk x)) :
    p ∉ Module.support (X.presheaf.stalk x) (LinearMap.ker q) := by
  obtain ⟨P, hP⟩ := p
  obtain ⟨η, -, hηsm, hηx, rfl⟩ :=
    exists_genericPoint_specializes_of_mem_minimalPrimes_stalk h hsm P hp
  obtain ⟨e⟩ := nonempty_linearEquiv_kaehlerDifferential_stalk_of_mem_smoothLocusOfDim k hηsm
  -- The stalk at `η` is the localization of the stalk at `x` at the prime `P`.
  let := (X.presheaf.stalkSpecializes hηx).hom.toAlgebra
  have := Scheme.isLocalization_stalkSpecializes hηx
  have : IsScalarTower k (X.presheaf.stalk x) (X.presheaf.stalk η) :=
    .of_algebraMap_eq fun c ↦ (Scheme.stalkSpecializes_algebraMap k hηx c).symm
  exact Module.notMem_support_ker_of_isLocalizedModule (X.presheaf.stalk η)
    (KaehlerDifferential.map k k (X.presheaf.stalk x) (X.presheaf.stalk η))
    (.pi fun i ↦ Algebra.linearMap (X.presheaf.stalk x) (X.presheaf.stalk η) ∘ₗ .proj i) hq e

variable (k X d) in
/-- **A smooth scheme has a locally free quotient of its differentials.** If `X` is smooth over a
field `k` and pure of dimension `d`, then `Ω_{X/k}` admits a locally free quotient of rank `d`. -/
theorem hasLocallyFreeQuotientOfDifferentials_of_smooth [Smooth (X ↘ Spec (.of k))]
    (h : IsPureDimensional d X) : HasLocallyFreeQuotientOfDifferentials k X d := by
  have : SmoothOfRelativeDimension d (X ↘ Spec (.of k)) := smoothLocusOfDim_eq_top_iff.mp <| by
    rw [smoothLocusOfDim_eq_smoothLocus h, Scheme.Hom.smoothLocus_eq_top]
  exact hasLocallyFreeQuotientOfDifferentials_of_smoothOfRelativeDimension k X d

/-- **A free quotient of the differentials forces smoothness** in characteristic zero. Let `X` be
a reduced scheme, locally of finite type and pure of dimension `d` over a field `k` of
characteristic zero. If `Ω_{X/k}` admits a locally free quotient of rank `d`, then `X` is smooth
over `k`. -/
theorem HasLocallyFreeQuotientOfDifferentials.smooth_of_charZero [CharZero k] [IsReduced X]
    (h : IsPureDimensional d X) (hq : HasLocallyFreeQuotientOfDifferentials k X d) :
    Smooth (X ↘ Spec (.of k)) := by
  refine (X ↘ Spec (.of k)).smooth_iff_isRegularLocalRing_closedPoints.mpr fun x hx ↦ ?_
  obtain ⟨q, hsurj⟩ := hq.exists_surjective_stalk x
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    Algebra.EssFiniteType.isNoetherianRing k (X.presheaf.stalk x)
  -- `κ(x)` is algebraic over `k` as `x` is closed, hence formally étale as `k` is perfect. Here
  -- `X.residueField x` is by definition the bundled `ResidueField (X.presheaf.stalk x)`, and its
  -- `k`-algebra structure is the one through the stalk, so the two types agree by unfolding.
  have : Algebra.IsAlgebraic k (ResidueField (X.presheaf.stalk x)) :=
    isAlgebraic_residueField_of_isClosed k hx
  have : Algebra.FormallyEtale k (ResidueField (X.presheaf.stalk x)) := .of_isSeparable k _
  refine KaehlerDifferential.isRegularLocalRing_of_surjective_of_charZero q hsurj
    (fun p hp ↦ notMem_support_ker_of_mem_minimalPrimes_stalk h
      (X ↘ Spec (.of k)).dense_smoothLocus_of_perfectField hsurj hp)
    (fun P _ hP ↦ mem_minimalPrimes_stalk_of_le_trdeg k h x P (by simpa using hP)) ?_
  rw [ringKrullDim_stalk_eq_of_isPureDimensional_of_isClosed k h hx, Nat.card_eq_fintype_card,
    Fintype.card_fin]

variable (k X d) in
/-- **The differential smoothness criterion in characteristic zero.** A reduced scheme `X`,
locally of finite type and pure of dimension `d` over a field `k` of characteristic zero, is
smooth over `k` if and only if `Ω_{X/k}` admits a locally free quotient of rank `d`. With the
triviality criterion for the Nash blowup, this is Nobile's theorem that the Nash blowup of `X` is
an isomorphism exactly when `X` is smooth. -/
theorem smooth_iff_hasLocallyFreeQuotientOfDifferentials_of_charZero [CharZero k] [IsReduced X]
    (h : IsPureDimensional d X) :
    Smooth (X ↘ Spec (.of k)) ↔ HasLocallyFreeQuotientOfDifferentials k X d :=
  ⟨fun _ ↦ hasLocallyFreeQuotientOfDifferentials_of_smooth k X d h,
    fun hq ↦ hq.smooth_of_charZero h⟩

end TauCeti.AlgebraicGeometry
