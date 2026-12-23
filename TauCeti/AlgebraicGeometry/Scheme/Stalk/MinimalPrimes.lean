/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sober
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes

import TauCeti.Topology.Sober

/-!
# Minimal primes of a local ring of a scheme

For a point `x` of a scheme `X`, every generization `η ⤳ x` determines the prime `𝔭_η` of the
local ring `𝒪_{X,x}` lying under the maximal ideal of `𝒪_{X,η}`, and every prime of `𝒪_{X,x}`
arises in this way, from the image of the corresponding point of `Spec 𝒪_{X,x}` in `X`. Under
this correspondence the minimal primes of `𝒪_{X,x}` are the primes `𝔭_ξ` of the generic points
`ξ ⤳ x` of the irreducible components of `X` through `x`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Scheme.coheight_fromSpecStalk` and
  `TauCeti.AlgebraicGeometry.Scheme.bijOn_fromSpecStalk`: the primes of height `c` of `𝒪_{X,x}` are
  the points of codimension `c` specializing to `x`.
* `TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_mem_minimalPrimes_iff`: for
  a generization `η ⤳ x`, the prime `𝔭_η` is a minimal prime of `𝒪_{X,x}` exactly when `η` is the
  generic point of an irreducible component of `X`.
* `TauCeti.AlgebraicGeometry.Scheme.minimalPrimesStalkEquiv`: the minimal primes of `𝒪_{X,x}`
  correspond to the generic points of the irreducible components of `X` through `x`.
* `TauCeti.AlgebraicGeometry.Scheme.finite_setOf_mem_genericPoints_and_specializes`: on a locally
  Noetherian scheme only finitely many irreducible components pass through a given point.
-/

public section

open AlgebraicGeometry IsLocalRing CategoryTheory

namespace TauCeti.AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} {x : X}

/-- Two generizations of `x` with the same prime of `𝒪_{X,x}` are equal. -/
theorem eq_of_comap_stalkSpecializes_maximalIdeal_eq {η η' : X} (h : η ⤳ x) (h' : η' ⤳ x)
    (heq : (maximalIdeal (X.presheaf.stalk η)).comap (X.presheaf.stalkSpecializes h).hom =
      (maximalIdeal (X.presheaf.stalk η')).comap (X.presheaf.stalkSpecializes h').hom) :
    η = η' :=
  (specializes_of_comap_stalkSpecializes_maximalIdeal_le h h' heq.le).antisymm
    (specializes_of_comap_stalkSpecializes_maximalIdeal_le h' h heq.ge) |>.eq

/-- The codimension in `X` of the image of a point of `Spec 𝒪_{X,x}` is the height of the
corresponding prime. -/
theorem coheight_fromSpecStalk (q : Spec (X.presheaf.stalk x)) :
    Order.coheight (X.fromSpecStalk x q) = q.asIdeal.height := by
  have hq : X.fromSpecStalk x q ⤳ x := Scheme.range_fromSpecStalk.subset ⟨q, rfl⟩
  have : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨η, hη, h, hηq⟩ := exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq q.asIdeal
  rw [← hη, eq_of_comap_stalkSpecializes_maximalIdeal_eq hq h
    ((comap_stalkSpecializes_maximalIdeal_fromSpecStalk q hq).trans hηq.symm)]

/-- The primes of height `c` of `𝒪_{X,x}` are the points of codimension `c` of `X` specializing
to `x`. -/
theorem bijOn_fromSpecStalk (x : X) (c : ℕ∞) :
    Set.BijOn (X.fromSpecStalk x) {q | q.asIdeal.height = c}
      {y | Order.coheight y = c ∧ y ⤳ x} := by
  refine ⟨fun q hq ↦ ⟨(coheight_fromSpecStalk q).trans hq,
    Scheme.range_fromSpecStalk.subset ⟨q, rfl⟩⟩,
    (X.fromSpecStalk x).isEmbedding.injective.injOn, fun y ⟨hy, hyx⟩ ↦ ?_⟩
  obtain ⟨q, rfl⟩ := Scheme.range_fromSpecStalk.superset hyx
  exact ⟨q, (coheight_fromSpecStalk q).symm.trans hy, rfl⟩

/-- For a generization `η ⤳ x`, the prime of `𝒪_{X,x}` lying under the maximal ideal of `𝒪_{X,η}`
is a minimal prime exactly when `η` is the generic point of an irreducible component of `X`. -/
theorem comap_stalkSpecializes_maximalIdeal_mem_minimalPrimes_iff {η : X} (h : η ⤳ x) :
    (maximalIdeal (X.presheaf.stalk η)).comap (X.presheaf.stalkSpecializes h).hom ∈
      minimalPrimes (X.presheaf.stalk x) ↔ η ∈ genericPoints X := by
  constructor
  · intro hmin
    refine mem_genericPoints_iff.mpr fun η' hη' ↦ ?_
    -- The prime of the generization `η'` of `η` lies in that of `η`, so by minimality they are
    -- equal.
    have hle : (maximalIdeal (X.presheaf.stalk η')).comap
        (X.presheaf.stalkSpecializes (hη'.trans h)).hom ≤
        (maximalIdeal (X.presheaf.stalk η)).comap (X.presheaf.stalkSpecializes h).hom :=
      fun a ha ↦ by
        simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
        intro hu
        apply ha
        rw [← TopCat.Presheaf.stalkSpecializes_comp_apply (C := CommRingCat) X.presheaf hη' h]
        exact hu.map _
    exact eq_of_comap_stalkSpecializes_maximalIdeal_eq (hη'.trans h) h
      (le_antisymm hle (hmin.right ⟨Ideal.IsPrime.comap _, bot_le⟩ hle))
  · intro hη
    refine ⟨⟨Ideal.IsPrime.comap _, bot_le⟩, fun Q ⟨hQ, _⟩ hQP ↦ ?_⟩
    obtain ⟨η', -, hη'x, rfl⟩ := exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq Q
    obtain rfl := mem_genericPoints_iff.mp hη η'
      (specializes_of_comap_stalkSpecializes_maximalIdeal_le hη'x h hQP)
    exact le_rfl

variable (x) in
/-- The minimal primes of the local ring `𝒪_{X,x}` correspond to the generic points `ξ ⤳ x` of the
irreducible components of `X` through `x`: a prime `q` goes to the image of the corresponding
point of `Spec 𝒪_{X,x}` in `X` (`minimalPrimesStalkEquiv_apply_coe`), and `ξ` to the prime of
`𝒪_{X,x}` lying under the maximal ideal of `𝒪_{X,ξ}` (`minimalPrimesStalkEquiv_symm_apply_asIdeal`).
-/
noncomputable def minimalPrimesStalkEquiv :
    {q : PrimeSpectrum (X.presheaf.stalk x) // q.asIdeal ∈ minimalPrimes (X.presheaf.stalk x)} ≃
      {ξ : X // ξ ∈ genericPoints X ∧ ξ ⤳ x} where
  toFun q :=
    have h : X.fromSpecStalk x q.val ⤳ x := Scheme.range_fromSpecStalk.subset ⟨q.val, rfl⟩
    ⟨X.fromSpecStalk x q.val,
      (comap_stalkSpecializes_maximalIdeal_mem_minimalPrimes_iff h).mp
        ((comap_stalkSpecializes_maximalIdeal_fromSpecStalk q.val h).symm ▸ q.property), h⟩
  invFun ξ :=
    ⟨⟨(maximalIdeal (X.presheaf.stalk ξ.val)).comap
        (X.presheaf.stalkSpecializes ξ.property.right).hom,
      Ideal.IsPrime.comap _⟩,
      (comap_stalkSpecializes_maximalIdeal_mem_minimalPrimes_iff ξ.property.right).mpr
        ξ.property.left⟩
  left_inv q := Subtype.ext <| PrimeSpectrum.ext <|
    comap_stalkSpecializes_maximalIdeal_fromSpecStalk q.val
      (Scheme.range_fromSpecStalk.subset ⟨q.val, rfl⟩)
  right_inv ξ := Subtype.ext <|
    eq_of_comap_stalkSpecializes_maximalIdeal_eq (Scheme.range_fromSpecStalk.subset ⟨_, rfl⟩)
      ξ.property.right <| comap_stalkSpecializes_maximalIdeal_fromSpecStalk _
        (Scheme.range_fromSpecStalk.subset ⟨_, rfl⟩)

/-- The generic point attached to a minimal prime `q` of `𝒪_{X,x}` is the image in `X` of the
corresponding point of `Spec 𝒪_{X,x}`. -/
@[simp]
theorem minimalPrimesStalkEquiv_apply_coe
    (q : {q : PrimeSpectrum (X.presheaf.stalk x) // q.asIdeal ∈ minimalPrimes _}) :
    (minimalPrimesStalkEquiv x q : X) = X.fromSpecStalk x q.val :=
  (rfl)

/-- The minimal prime of `𝒪_{X,x}` attached to a generic point `ξ ⤳ x` is the prime lying under
the maximal ideal of `𝒪_{X,ξ}`. -/
@[simp]
theorem minimalPrimesStalkEquiv_symm_apply_asIdeal (ξ : {ξ : X // ξ ∈ genericPoints X ∧ ξ ⤳ x}) :
    ((minimalPrimesStalkEquiv x).symm ξ).val.asIdeal =
      (maximalIdeal (X.presheaf.stalk ξ.val)).comap
        (X.presheaf.stalkSpecializes ξ.property.right).hom :=
  (rfl)

/-- On a locally Noetherian scheme only finitely many irreducible components pass through a given
point `x`: their generic points correspond to the minimal primes of the Noetherian local ring
`𝒪_{X,x}`. -/
theorem finite_setOf_mem_genericPoints_and_specializes [IsLocallyNoetherian X] (x : X) :
    {ξ : X | ξ ∈ genericPoints X ∧ ξ ⤳ x}.Finite := by
  have : Finite (minimalPrimes (X.presheaf.stalk x)) :=
    (minimalPrimes.finite_of_isNoetherianRing _).to_subtype
  have : Finite {q : PrimeSpectrum (X.presheaf.stalk x) //
      q.asIdeal ∈ minimalPrimes (X.presheaf.stalk x)} :=
    Finite.of_injective (fun q ↦ (⟨q.val.asIdeal, q.property⟩ : minimalPrimes _))
      fun q q' h ↦ by
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext (PrimeSpectrum.ext h)
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (minimalPrimesStalkEquiv x))

end TauCeti.AlgebraicGeometry.Scheme
