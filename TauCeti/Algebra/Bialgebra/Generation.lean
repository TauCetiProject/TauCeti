/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Bialgebra.ProductIdeal
public import TauCeti.RingTheory.FiniteType.GenericPointLifting
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.FiniteType.AlgHom
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Submonoids of rational points of an affine monoid containing basic open points

Let `G` be an affine monoid of finite type over an algebraically closed field `k`, with coordinate
bialgebra `H`, and let `S` be a set of rational points of `G` closed under multiplication. Recall
that `S` *contains basic open points* of an ideal `J` of `H` (`Set.ContainsBasicOpenPoints`) if it
contains every rational point of the zero locus of `J` outside the zero locus of some function not
in `J`.

If `S` contains basic open points of two prime ideals, then it contains basic open points of their
product ideal, which cuts out the closure of the product of the two irreducible closed subschemes:
by Chevalley's theorem a generic point of this closure is a product of generic points of the
factors. As the product ideal of two ideals in the augmentation ideal lies in both, a prime ideal
of least height among those in the augmentation ideal basic open points of which lie in a
submonoid `S` is the least such ideal.

This is the part of the generation theorem for affine groups
(`TauCeti.HopfAlgebra.exists_hopfIdeal_isPrime_forall_mem_of_toIdeal_le_ker`) that does not use
inversion.

## Main declarations

* `Set.ContainsBasicOpenPoints.productIdeal`: containing basic open points is stable under the
  product of prime ideals.
* `Submonoid.exists_isLeast_isPrime_containsBasicOpenPoints`: the least prime ideal in the
  augmentation ideal basic open points of which lie in a given submonoid.

## References

* A. Borel, *Linear Algebraic Groups*, Proposition I.2.2.
* J. E. Humphreys, *Linear Algebraic Groups*, Sections 7.4 and 7.5.
-/

public section

open TensorProduct WithConv TauCeti

universe u v

variable {k : Type u} {H : Type v} [Field k] [IsAlgClosed k] [CommRing H] [Bialgebra k H]
  [Algebra.FiniteType k H]

/-- If a set of rational points closed under multiplication contains basic open points of two
prime ideals, then it contains basic open points of their product ideal: a suitable dense open
subset of the closure of the product of two irreducible closed subschemes consists of products of
points of given dense open subsets of the factors. -/
theorem Set.ContainsBasicOpenPoints.productIdeal {S : Set (WithConv (H →ₐ[k] k))}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {I J : Ideal H} [I.IsPrime] [J.IsPrime]
    (hI : S.ContainsBasicOpenPoints I) (hJ : S.ContainsBasicOpenPoints J) :
    S.ContainsBasicOpenPoints (Bialgebra.productIdeal k I J) := by
  obtain ⟨g, hg, hgS⟩ := containsBasicOpenPoints_iff.mp hI
  obtain ⟨g', hg', hgS'⟩ := containsBasicOpenPoints_iff.mp hJ
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  let φ : H →ₐ[k] (H ⧸ I) ⊗[k] (H ⧸ J) :=
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ k J)).comp
      (Bialgebra.comulAlgHom k H)
  have hφ : RingHom.ker (φ : H →+* (H ⧸ I) ⊗[k] (H ⧸ J)) = Bialgebra.productIdeal k I J :=
    (I.productIdeal_eq_ker J).symm
  have : Algebra.FiniteType k ((H ⧸ I) ⊗[k] (H ⧸ J)) :=
    Algebra.FiniteType.trans (S := H ⧸ I) inferInstance inferInstance
  have ht : Ideal.Quotient.mkₐ k I g ⊗ₜ[k] Ideal.Quotient.mkₐ k J g' ≠ 0 :=
    tmul_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hg)
      (mt Ideal.Quotient.eq_zero_iff_mem.mp hg')
  obtain ⟨a, ha, h⟩ := φ.exists_notMem_ker_forall_exists_comp_eq_and_apply_ne_zero (K := k)
    φ.finitePresentation_of_isNoetherianRing ht
  rw [hφ] at ha h
  refine containsBasicOpenPoints_iff.mpr ⟨a, ha, fun z hz hza ↦ ?_⟩
  obtain ⟨y, hy, hyt⟩ := h z.ofConv hz hza
  -- The lifted point of the product splits into a point of each factor.
  let z₁ : WithConv (H →ₐ[k] k) :=
    toConv ((y.comp Algebra.TensorProduct.includeLeft).comp (Ideal.Quotient.mkₐ k I))
  let z₂ : WithConv (H →ₐ[k] k) :=
    toConv ((y.comp Algebra.TensorProduct.includeRight).comp (Ideal.Quotient.mkₐ k J))
  have hz : z = z₁ * z₂ := by
    have h := AlgHom.toConv_comp_comulAlgHom
      (y.comp (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ k J)))
    simpa [z₁, z₂, φ, AlgHom.comp_assoc, hy] using h
  have hne : z₁.ofConv g * z₂.ofConv g' ≠ 0 := by
    simpa [z₁, z₂, ← map_mul] using hyt
  have hz₁ : z₁ ∈ S := hgS z₁ (fun x hx ↦ by
    simp [z₁, Ideal.Quotient.eq_zero_iff_mem.mpr hx]) (left_ne_zero_of_mul hne)
  have hz₂ : z₂ ∈ S := hgS' z₂ (fun x hx ↦ by
    simp [z₂, Ideal.Quotient.eq_zero_iff_mem.mpr hx]) (right_ne_zero_of_mul hne)
  exact hz ▸ hS z₁ hz₁ z₂ hz₂

/-- For a submonoid `S` of rational points of an affine monoid of finite type over an
algebraically closed field, there is a least ideal among the prime ideals `J` inside the
augmentation ideal such that `S` contains basic open points of `J`. It cuts out the largest
integral closed subscheme through the identity in which `S` contains a dense open set of rational
points. -/
theorem Submonoid.exists_isLeast_isPrime_containsBasicOpenPoints
    (S : Submonoid (WithConv (H →ₐ[k] k))) :
    ∃ P : Ideal H, IsLeast {J : Ideal H | J.IsPrime ∧
      J ≤ RingHom.ker (Bialgebra.counitAlgHom k H : H →+* k) ∧
        (S : Set (WithConv (H →ₐ[k] k))).ContainsBasicOpenPoints J} P := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  -- The augmentation ideal itself is such an ideal; choose one of least height.
  obtain ⟨P, ⟨hPp, hPε, hPS⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun J : Ideal H ↦ J.IsPrime ∧ J ≤ RingHom.ker (Bialgebra.counitAlgHom k H : H →+* k) ∧
      (S : Set (WithConv (H →ₐ[k] k))).ContainsBasicOpenPoints J) Ideal.height
    ⟨_, RingHom.ker_isPrime _, le_rfl, (Bialgebra.counitAlgHom k H).containsBasicOpenPoints_ker
      (Bialgebra.counitAlgHom k H).finitePresentation_of_isNoetherianRing fun b ↦ by
        rw [Subsingleton.elim b (Algebra.ofId k k), ← AlgHom.convOne_def]
        exact S.one_mem⟩
  refine ⟨P, ⟨hPp, hPε, hPS⟩, fun J ⟨hJp, hJε, hJS⟩ ↦ ?_⟩
  -- The product ideal of `P` and `J` is again such an ideal, and it lies in `P` and in `J`.
  have hQp : (Bialgebra.productIdeal k P J).IsPrime := P.isPrime_productIdeal J
  have hQP : Bialgebra.productIdeal k P J ≤ P := P.productIdeal_le_left hJε
  have hheight : P.height ≤ (Bialgebra.productIdeal k P J).height :=
    hmin ⟨hQp, hQP.trans hPε, hPS.productIdeal (fun _ ha _ hb ↦ S.mul_mem ha hb) hJS⟩
      (Ideal.height_mono hQP)
  exact Ideal.eq_of_le_of_height_le _ hQP hheight ▸ J.productIdeal_le_right hPε
