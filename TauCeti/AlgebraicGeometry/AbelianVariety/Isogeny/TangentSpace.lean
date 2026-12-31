/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Dimension

/-!
# Isogenies detected by the differential at the identity

A homomorphism `f : A ⟶ B` of abelian varieties over a field `K` whose differential
`T₀A → T₀B` at the identity is injective is a finite morphism. Indeed `f` factors through its
image `C` as a faithfully flat homomorphism `A ⟶ C` followed by a closed immersion. The
differential of `A ⟶ C` is still injective, so `dim A = dim T₀A ≤ dim T₀C = dim C`; a proper,
flat morphism whose source has dimension at most that of its integral target has finite fibres,
hence is finite. If moreover `dim B ≤ dim A`, then `f` is an isogeny.

The converse of the finiteness criterion fails in characteristic `p`: the differential of `[p]`
vanishes, and so does that of the relative Frobenius of an elliptic curve, both of which are
nevertheless isogenies. That `[n]` is an isogeny for every `n ≠ 0`, in every characteristic, rests
instead on an ample line bundle and the theorem of the cube (`AbelianVariety.isIsogeny_mulBy`).

## Main results

* `AbelianVariety.isFinite_of_injective_tangentSpaceMap`: a homomorphism with injective
  differential at the identity is finite.
* `AbelianVariety.isIsogeny_of_injective_tangentSpaceMap`: such a homomorphism is an isogeny if
  the target has dimension at most that of the source.
* `AbelianVariety.tangentSpaceMap_bijective_of_natCast_deg_ne_zero`: the differential of an isogeny
  whose degree is invertible in `K` is bijective.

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

/-- **The differential of an isogeny of invertible degree is bijective.** An isogeny `f` has a
quasi-inverse `g` for which `f ≫ g` and `g ≫ f` are multiplication by `deg f`, so the differentials
of `f` and `g` are inverse to each other up to the scalar `deg f`. A homomorphism that is not an
isogeny has degree zero, so the hypothesis on the degree makes `f` an isogeny. -/
theorem tangentSpaceMap_bijective_of_natCast_deg_ne_zero {f : A ⟶ B} (hd : (deg f : K) ≠ 0) :
    Function.Bijective (tangentSpaceMap f) := by
  have hf : IsIsogeny f := by
    by_contra h
    exact hd (by rw [(deg_eq_zero_iff f).2 h, Nat.cast_zero])
  obtain ⟨g, h₁, h₂⟩ := hf.exists_comp_eq_mulBy_deg
  have h₁' (v : A.TangentSpace) : tangentSpaceMap g (tangentSpaceMap f v) = (deg f : K) • v := by
    rw [← tangentSpaceMap_comp_apply, h₁, tangentSpaceMap_mulBy_apply, natCast_zsmul,
      Nat.cast_smul_eq_nsmul]
  have h₂' (v : B.TangentSpace) : tangentSpaceMap f (tangentSpaceMap g v) = (deg f : K) • v := by
    rw [← tangentSpaceMap_comp_apply, h₂, tangentSpaceMap_mulBy_apply, natCast_zsmul,
      Nat.cast_smul_eq_nsmul]
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun v ↦
    ⟨(deg f : K)⁻¹ • tangentSpaceMap g v, ?_⟩⟩
  · rw [← smul_eq_zero_iff_right hd, ← h₁', hv, map_zero]
  · rw [map_smul, h₂', inv_smul_smul₀ hd]

end TauCeti.AlgebraicGeometry.AbelianVariety
