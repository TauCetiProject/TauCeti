/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Trivial
public import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace

/-!
# Abelian varieties of dimension zero

An abelian variety of dimension zero is the zero abelian variety `Spec K`. The underlying scheme
of an abelian variety `A` over `K` is integral, so it has dimension zero exactly when it is a single
point (`TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton`). In that case the zero section
`Spec K ⟶ A` is a surjective closed immersion, being a section of the separated structure morphism,
into a reduced scheme; hence it is an isomorphism, and so is the structure morphism `A ⟶ Spec K`.
Consequently `A` is a zero object of the category of abelian varieties, and conversely a zero object
is isomorphic to `AbelianVariety.trivial K`, which has dimension zero.

This settles multiplication by integers in the degenerate dimension: on an abelian variety of
dimension zero every `[n]`, including `[0]`, is the identity. In positive dimension `[0]` is not an
isogeny: it is the constant morphism through the zero section, whose image is a single point, so it
is not surjective. Hence `[0]` is an isogeny exactly in dimension zero, which is why the theorem
that `[n]` is an isogeny must assume `n ≠ 0` for positive-dimensional abelian varieties.

## Main results

* `AbelianVariety.surjective_zeroSection_iff`: the zero section is surjective if and only if `A`
  has dimension zero.
* `AbelianVariety.isIso_zeroSection_iff`, `AbelianVariety.isIso_toOver_hom_iff`: the zero section,
  equivalently the structure morphism `A ⟶ Spec K`, is an isomorphism if and only if `A` has
  dimension zero.
* `AbelianVariety.isFinite_toOver_hom_iff`: the structure morphism `A ⟶ Spec K` is finite if and
  only if `A` has dimension zero.
* `AbelianVariety.isZero_iff_dim_eq_zero`: `A` is a zero object of the category of abelian
  varieties over `K` if and only if it has dimension zero.
* `AbelianVariety.mulBy_eq_id_of_dim_eq_zero`: in dimension zero every `[n]` is the identity.
* `AbelianVariety.mulBy_eq_one_iff_dim_eq_zero`: for `(n : K) ≠ 0`, multiplication by `n` is zero
  exactly on abelian varieties of dimension zero.
* `AbelianVariety.not_isIsogeny_one`: the zero homomorphism into an abelian variety of nonzero
  dimension is not an isogeny.
* `AbelianVariety.isIsogeny_mulBy_zero_iff`: `[0]` is an isogeny if and only if `A` has dimension
  zero.

## References

* J. S. Milne, *Abelian Varieties*, I §7, Theorem 7.2: `[n]` is an isogeny for `n ≠ 0`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

namespace AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- The zero section of an abelian variety is surjective if and only if the abelian variety has
dimension zero. -/
theorem surjective_zeroSection_iff : Surjective A.zeroSection ↔ A.dim = 0 := by
  rw [dim_def, topologicalKrullDim_eq_zero_iff_subsingleton, surjective_iff]
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := h x
    obtain ⟨b, rfl⟩ := h y
    rw [Subsingleton.elim a b]
  · intro _ x
    exact ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩

/-- The zero section `Spec K ⟶ A` of an abelian variety is an isomorphism if and only if the
abelian variety has dimension zero. -/
theorem isIso_zeroSection_iff : IsIso A.zeroSection ↔ A.dim = 0 := by
  refine ⟨fun _ ↦ (surjective_zeroSection_iff A).mp inferInstance, fun h ↦ ?_⟩
  have := (surjective_zeroSection_iff A).mpr h
  have := isClosedImmersion_of_comp_eq_id A.toOver.hom A.zeroSection
    A.zeroSection_comp_toOver_hom
  exact isIso_of_isClosedImmersion_of_surjective _

/-- The structure morphism `A ⟶ Spec K` of an abelian variety is an isomorphism if and only if
the abelian variety has dimension zero. -/
theorem isIso_toOver_hom_iff : IsIso A.toOver.hom ↔ A.dim = 0 := by
  rw [← isIso_zeroSection_iff]
  have h := A.zeroSection_comp_toOver_hom
  constructor
  · intro _
    rw [← IsIso.inv_eq_of_inv_hom_id h]
    infer_instance
  · intro _
    rw [← IsIso.inv_eq_of_hom_inv_id h]
    infer_instance

/-- The structure morphism `A ⟶ Spec K` of an abelian variety is finite if and only if the
abelian variety has dimension zero. -/
theorem isFinite_toOver_hom_iff : IsFinite A.toOver.hom ↔ A.dim = 0 := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · -- A scheme finite over a field is locally Artinian, hence discrete.
    have : IsLocallyArtinian A.toScheme := .of_locallyQuasiFinite A.toOver.hom
    exact le_antisymm (topologicalKrullDim_zero_of_discreteTopology _)
      (topologicalKrullDim_nonneg_iff.mpr inferInstance)
  · have := (isIso_toOver_hom_iff A).mpr h
    infer_instance

/-- An abelian variety is a zero object of the category of abelian varieties over `K`, that is,
isomorphic to `AbelianVariety.trivial K`, if and only if it has dimension zero. -/
theorem isZero_iff_dim_eq_zero : IsZero A ↔ A.dim = 0 := by
  refine ⟨fun h ↦ by rw [dim_eq_of_iso (h.iso (isZeroTrivial K)), dim_trivial], fun h ↦ ?_⟩
  have := (isIso_zeroSection_iff A).mpr h
  refine (isZeroTrivial K).of_iso ⟨toTrivial A, fromTrivial A, ?_, Subsingleton.elim _ _⟩
  ext1
  rw [toTrivial_comp_fromTrivial, Hom.toSchemeHom_one, Hom.toSchemeHom_id,
    ← cancel_epi A.zeroSection]
  simp [reassoc_of% A.zeroSection_comp_toOver_hom]

variable {A}

/-- On an abelian variety of dimension zero, multiplication by every integer `n`, including `0`,
is the identity. -/
theorem mulBy_eq_id_of_dim_eq_zero (h : A.dim = 0) (n : ℤ) : mulBy A n = 𝟙 A :=
  ((isZero_iff_dim_eq_zero A).mpr h).eq_of_src _ _

/-- For an integer `n` that is nonzero in `K`, multiplication by `n` on an abelian variety is the
zero homomorphism, written `1`, exactly when the abelian variety has dimension zero: it acts on
the tangent space at the identity as the invertible scalar `n`. -/
theorem mulBy_eq_one_iff_dim_eq_zero {n : ℤ} (hn : (n : K) ≠ 0) : mulBy A n = 1 ↔ A.dim = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ((isZero_iff_dim_eq_zero A).mpr h).eq_of_src _ _⟩
  have : Subsingleton A.TangentSpace := subsingleton_of_forall_eq 0 fun v ↦ by
    have hnv : (n : K) • v = 0 := by
      rw [Int.cast_smul_eq_zsmul, ← tangentSpaceMap_mulBy_apply, h, tangentSpaceMap_one,
        LinearMap.zero_apply]
    exact (smul_eq_zero.mp hnv).resolve_left hn
  rw [← finrank_tangentSpace_eq_dim, Module.finrank_zero_of_subsingleton, Nat.cast_zero]

/-- The zero homomorphism, written `1`, into an abelian variety of nonzero dimension is not an
isogeny. -/
theorem not_isIsogeny_one {B : AbelianVariety K} (hB : B.dim ≠ 0) : ¬ IsIsogeny (1 : A ⟶ B) := by
  intro hf
  have := hf.surjective
  rw [Hom.toSchemeHom_one] at this
  exact hB ((surjective_zeroSection_iff B).mp (Surjective.of_comp A.toOver.hom B.zeroSection))

variable (A)

/-- Multiplication by `0` is an isogeny if and only if the abelian variety has dimension zero. In
particular `[0]` is not an isogeny of a positive-dimensional abelian variety. -/
theorem isIsogeny_mulBy_zero_iff : IsIsogeny (mulBy A 0) ↔ A.dim = 0 :=
  ⟨fun hf ↦ not_not.mp fun h ↦ not_isIsogeny_one h (mulBy_zero A ▸ hf),
    fun h ↦ mulBy_eq_id_of_dim_eq_zero h 0 ▸ isIsogeny_id A⟩

end AbelianVariety

end AlgebraicGeometry

end TauCeti
