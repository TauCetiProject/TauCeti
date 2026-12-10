/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Dimension

/-!
# Isogenies detected by the differential at the identity

A homomorphism `f : A ⟶ B` of abelian varieties over a field `K` whose differential
`T₀A → T₀B` at the identity is injective is a finite morphism. Indeed `f` factors through its
image `C` as a faithfully flat homomorphism `A ⟶ C` followed by a closed immersion. The
differential of `A ⟶ C` is still injective, so `dim A = dim T₀A ≤ dim T₀C = dim C`; a proper,
flat morphism whose source has dimension at most that of its integral target has finite fibres,
hence is finite. If moreover `dim B ≤ dim A`, then `f` is an isogeny.

Multiplication by an integer `n` acts on `T₀A` as `n`, so `[n]` is an isogeny as soon as `n` is
nonzero in `K`, with no polarization or theorem of the cube. In particular, over a field of
characteristic zero every `[n]` with `n ≠ 0` is an isogeny. Combined with
`AbelianVariety.isIsogeny_iff_dim_eq_and_isFinite_kernel`, the scheme-theoretic kernel `A[n]` is
then finite over `K`. On a positive-dimensional `A` such an `[n]` is not the zero homomorphism,
which is not an isogeny there. In characteristic zero no nonzero integer kills the identity, so the
rational endomorphism algebra `End0 A` of a positive-dimensional abelian variety is nontrivial.

The hypothesis that `n` is nonzero in `K` cannot be dropped from the argument: in characteristic
`p` the differential of `[p]` vanishes, and so does that of the relative Frobenius of an
elliptic curve, which is nevertheless an isogeny. The converse of the finiteness criterion fails
for the same reason.

## Main results

* `AbelianVariety.isFinite_of_injective_tangentSpaceMap`: a homomorphism with injective
  differential at the identity is finite.
* `AbelianVariety.isIsogeny_of_injective_tangentSpaceMap`: such a homomorphism is an isogeny if
  the target has dimension at most that of the source.
* `AbelianVariety.isIsogeny_mulBy_of_ne_zero`: `[n]` is an isogeny when `(n : K) ≠ 0`.
* `AbelianVariety.mulBy_ne_one`: in positive dimension, `[n]` is nonzero when `n` is nonzero in `K`.
* `AbelianVariety.nontrivial_end0`: in characteristic zero, `End0 A` is nontrivial in positive
  dimension.

## References

* J. S. Milne, *Abelian Varieties* (2008), I §7, Theorem 7.2, which proves that `[n]` is an
  isogeny for every `n ≠ 0` with an ample symmetric line bundle instead.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- A homomorphism of abelian varieties whose differential at the identity is injective is a
finite morphism. -/
theorem isFinite_of_injective_tangentSpaceMap (f : A ⟶ B)
    (hf : Function.Injective (tangentSpaceMap f)) : IsFinite (Hom.toSchemeHom f) := by
  have hq : Function.Injective (tangentSpaceMap (toImage f)) := by
    rw [← toImage_imageι f, tangentSpaceMap_comp, LinearMap.coe_comp] at hf
    exact hf.of_comp
  have hdim : A.dim ≤ (image f).dim := by
    rw [← finrank_tangentSpace_eq_dim, ← finrank_tangentSpace_eq_dim]
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective hq
  let C := image f
  let : C.toScheme.Over (Spec (.of K)) := OverClass.fromOver C.toOver
  have : LocallyOfFiniteType (C.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType C.toOver.hom)
  have : IsFinite (Hom.toSchemeHom (toImage f)) :=
    (Hom.toSchemeHom (toImage f)).isFinite_of_generalizingMap_of_topologicalKrullDim_le K
      (Flat.generalizingMap _) hdim
  rw [← toImage_imageι f, Hom.toSchemeHom_comp]
  infer_instance

/-- A homomorphism of abelian varieties with injective differential at the identity is an
isogeny as soon as the target has dimension at most that of the source. -/
theorem isIsogeny_of_injective_tangentSpaceMap (f : A ⟶ B)
    (hf : Function.Injective (tangentSpaceMap f)) (hdim : B.dim ≤ A.dim) : IsIsogeny f := by
  have := isFinite_of_injective_tangentSpaceMap f hf
  exact isIsogeny_of_isFinite f hdim

/-- Multiplication by an integer `n` on an abelian variety is an isogeny when `n` is nonzero in
the ground field. -/
theorem isIsogeny_mulBy_of_ne_zero (A : AbelianVariety K) {n : ℤ} (hn : (n : K) ≠ 0) :
    IsIsogeny (mulBy A n) := by
  refine isIsogeny_of_injective_tangentSpaceMap _ (fun v w h ↦ ?_) le_rfl
  rw [tangentSpaceMap_mulBy_apply, tangentSpaceMap_mulBy_apply, ← Int.cast_smul_eq_zsmul K,
    ← Int.cast_smul_eq_zsmul K] at h
  exact smul_right_injective _ hn h

open scoped Hom

/-- On an abelian variety of nonzero dimension, multiplication by an integer `n` that is nonzero in
`K` is not the zero homomorphism, written `1`: it is an isogeny, which the zero homomorphism is not
in positive dimension. -/
theorem mulBy_ne_one (hA : A.dim ≠ 0) {n : ℤ} (hn : (n : K) ≠ 0) : mulBy A n ≠ 1 :=
  fun h ↦ not_isIsogeny_one hA (h ▸ isIsogeny_mulBy_of_ne_zero A hn)

/-- In characteristic zero, the rational endomorphism algebra of an abelian variety of nonzero
dimension is nontrivial: no nonzero integer multiple of the identity is the zero homomorphism. -/
theorem nontrivial_end0 [CharZero K] (hA : A.dim ≠ 0) : Nontrivial (End0 A) := by
  refine ⟨1, 0, fun h ↦ ?_⟩
  have h' : CoefficientHom.ofHom ℚ (𝟙 A) = CoefficientHom.ofHom ℚ (1 : A ⟶ A) := by
    apply (CoefficientHom.endEquiv ℚ A).injective
    rw [CoefficientHom.ofHom_id, CoefficientHom.endEquiv_id, h, CoefficientHom.ofHom_one,
      map_zero]
  obtain ⟨n, hn, hpow⟩ := CoefficientHom.ofHom_eq_ofHom_iff.mp h'
  rw [one_zpow, ← mulBy_eq_zpow] at hpow
  exact mulBy_ne_one hA (Int.cast_ne_zero.mpr hn) hpow

end TauCeti.AlgebraicGeometry.AbelianVariety
