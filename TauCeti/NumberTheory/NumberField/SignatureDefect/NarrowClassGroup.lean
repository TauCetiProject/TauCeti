/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.ElementaryTwoQuotient
public import TauCeti.NumberTheory.NumberField.SignatureDefect.Basic

import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic

/-!
# The signature defect of a ring of integers and the narrow class group

Let `K` be a number field. Forgetting positivity of generators is a surjection `Cl⁺(K) → Cl(K)` from
the narrow class group onto the class group, whose kernel consists of the narrow classes of
principal ideals. This file shows that the kernel of the induced map
`Cl⁺(K) / Cl⁺(K)² → Cl(K) / Cl(K)²` has dimension the signature defect `j` of the Selmer group
`K⟮∅, 2⟯`, so that `t + j = u` for the 2-ranks `t` of `Cl(K)` and `u` of `Cl⁺(K)`.

The narrow class of a principal ideal `(x)` is a square exactly when `(x) = 𝔞² (y)` for a totally
positive `y`, that is, when `x y` has even valuation at every prime for some totally positive `y`.
Since `x y` has the signs of `x`, the class is a square exactly when the signature of `x` is that of
an element of `K⟮∅, 2⟯` (`isSquare_mkPrincipal_iff_mem_selmerSignatureImage`). The kernel above,
spanned by the narrow principal classes, is therefore the quotient of `(ℤ/2)^{r₁}` by the signature
image of `K⟮∅, 2⟯`.

## Main results

* `TauCeti.isSquare_mkPrincipal_iff_mem_selmerSignatureImage`: the narrow class of `(x)` is a
  square exactly when the signature of `x` comes from `K⟮∅, 2⟯`.
* `TauCeti.finrank_ker_toClassGroupElementaryTwoQuotient`: the kernel of
  `Cl⁺(K) / Cl⁺(K)² → Cl(K) / Cl(K)²` has dimension `j`.
* `TauCeti.add_signatureDefect_ringOfIntegers` and `TauCeti.signatureDefect_ringOfIntegers`: the
  relation `t + j = u` between the 2-ranks of the class group and of the narrow class group.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Definition VI.9.6.1 and the exact sequence (9.6.2), pp. 520–521.
-/

public section

open IsDedekindDomain Module NumberField TauCeti.AlgebraicGeometry.WeilDivisor

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- **The narrow class of a principal ideal is a square exactly when its signs come from the
Selmer group.** The narrow class of `(x)` is a square in `Cl⁺(K)` if and only if the signature of
`x` is the signature of an element of `K⟮∅, 2⟯`, that is, of an element of `Kˣ` with even valuation
at every prime of `𝓞 K`. -/
theorem isSquare_mkPrincipal_iff_mem_selmerSignatureImage (x : Kˣ) :
    IsSquare (NarrowClassGroup.mkPrincipal x) ↔
      squareClassSignature K (squareClass x) ∈
        selmerSignatureImage K (∅ : Set (HeightOneSpectrum (𝓞 K))) := by
  have key (y : Kˣ) :
      y ∈ unitsNDivisible (𝓞 K) K 2 ↔ toPrincipalIdeal (𝓞 K) K y ∈ nDivisible (𝓞 K) K 2 := by
    rw [mem_unitsNDivisible, mem_nDivisible]
    simp only [coe_toPrincipalIdeal]
  simp only [mem_selmerSignatureImage_iff_exists_mk_mem,
    mk_mem_selmerGroup_empty_iff_mem_unitsNDivisible, key]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨I, rfl⟩ := NarrowClassGroup.mk_surjective C
    rw [NarrowClassGroup.mkPrincipal_apply, ← map_mul, NarrowClassGroup.mk_eq_mk_iff] at hC
    obtain ⟨_, hz, hxz⟩ := hC
    obtain ⟨y, hy, rfl⟩ := mem_narrowPrincipalSubgroup.mp hz
    refine ⟨x * y, ?_, ?_⟩
    · rw [map_mul, hxz, ← sq]
      exact pow_mem_nDivisible _ _ 2 I
    · rw [squareClass_mul, map_add, (squareClassSignature_squareClass_eq_zero_iff y).mpr hy,
        add_zero]
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨J, hJ⟩ := exists_pow_eq_of_nDivisible _ _ 2 hy
    have hpos : IsTotallyPositive ((x * y : Kˣ) : K) := by
      rw [← squareClassSignature_squareClass_eq_zero_iff, squareClass_mul, map_add, hxy,
        ZModModule.add_self]
    have h1 : NarrowClassGroup.mkPrincipal x * NarrowClassGroup.mkPrincipal y = 1 := by
      rw [← map_mul, NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive hpos]
    rw [eq_inv_of_mul_eq_one_left h1, NarrowClassGroup.mkPrincipal_apply, ← hJ, map_pow]
    exact (IsSquare.sq _).inv

/-- **The signature defect of `𝓞 K` is the dimension of the kernel of
`Cl⁺(K) / Cl⁺(K)² → Cl(K) / Cl(K)²`.** The kernel is spanned by the narrow principal classes
(`NarrowClassGroup.ker_toClassGroupElementaryTwoQuotient`), and the narrow principal class of `(x)`
is a square exactly when the signature of `x` lies in the signature image of `K⟮∅, 2⟯`
(`isSquare_mkPrincipal_iff_mem_selmerSignatureImage`). So the kernel is the quotient of
`(ℤ/2)^{r₁}` by that image. -/
theorem finrank_ker_toClassGroupElementaryTwoQuotient :
    finrank (ZMod 2) (LinearMap.ker (NarrowClassGroup.toClassGroupElementaryTwoQuotient K)) =
      signatureDefect K (∅ : Set (HeightOneSpectrum (𝓞 K))) := by
  -- the signature of a class of `Kˣ / (Kˣ)²`, modulo the signature image of `K⟮∅, 2⟯`
  let σ := (selmerSignatureImage K (∅ : Set (HeightOneSpectrum (𝓞 K)))).mkQ ∘ₗ
    squareClassSignature K ∘ₗ (elementaryTwoQuotientEquivSquareClassGroup (K := K)).toLinearMap
  have hσ : Function.Surjective σ :=
    (Submodule.mkQ_surjective _).comp
      (squareClassSignature_surjective.comp (LinearEquiv.surjective _))
  have hker : LinearMap.ker (elementaryTwoQuotientMap (NarrowClassGroup.mkPrincipal (K := K))) =
      LinearMap.ker σ := by
    ext g
    obtain ⟨x, rfl⟩ := elementaryTwoQuotientMk_surjective g
    rw [LinearMap.mem_ker, LinearMap.mem_ker, elementaryTwoQuotientMap_mk,
      elementaryTwoQuotientMk_eq_zero_iff, isSquare_mkPrincipal_iff_mem_selmerSignatureImage]
    simp [σ, Submodule.Quotient.mk_eq_zero]
  rw [NarrowClassGroup.ker_toClassGroupElementaryTwoQuotient, signatureDefect_def,
    ← (LinearMap.quotKerEquivRange
      (elementaryTwoQuotientMap (NarrowClassGroup.mkPrincipal (K := K)))).finrank_eq,
    (Submodule.quotEquivOfEq _ _ hker).finrank_eq]
  exact (σ.quotKerEquivOfSurjective hσ).finrank_eq

/-- **`t + j = u` for the ring of integers.** The 2-rank `t` of the class group of `𝓞 K` and the
signature defect `j` of the Selmer group `K⟮∅, 2⟯` add up to the 2-rank `u` of the narrow class
group. -/
theorem add_signatureDefect_ringOfIntegers :
    ClassGroup.twoRank (𝓞 K) + signatureDefect K (∅ : Set (HeightOneSpectrum (𝓞 K))) =
      NarrowClassGroup.twoRank K := by
  rw [← finrank_ker_toClassGroupElementaryTwoQuotient,
    NarrowClassGroup.classGroupTwoRank_add_finrank_ker_toClassGroupElementaryTwoQuotient]

/-- **`j = u - t` for the ring of integers.** The signature defect of the Selmer group `K⟮∅, 2⟯`
is the 2-rank of the narrow class group minus that of the class group of `𝓞 K`. -/
theorem signatureDefect_ringOfIntegers :
    signatureDefect K (∅ : Set (HeightOneSpectrum (𝓞 K))) =
      NarrowClassGroup.twoRank K - ClassGroup.twoRank (𝓞 K) := by
  rw [← add_signatureDefect_ringOfIntegers, Nat.add_sub_cancel_left]

end TauCeti
