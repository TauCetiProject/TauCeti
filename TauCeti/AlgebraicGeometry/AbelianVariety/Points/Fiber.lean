/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Fibres of homomorphisms of abelian varieties on points

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K` and `L` an extension of `K`.
This file gives two facts about the fibres of `A(L) → B(L)`. The nonempty ones are the cosets of the
kernel.

If `f` is an isogeny, then the kernel has at most `deg f` elements, for every `L`. Indeed a point of
`A` over `L` is a section of the base change `A_L`, which is determined by its image in the scheme
`A_L`, and the fibre of the finite flat morphism `f_L` above the origin has at most `deg f` points.
The bound also holds if `L` is a domain, since the points over `L` embed in those over its fraction
field. It is an equality if `f` is étale and `L` is a separably closed field
(`AbelianVariety.IsIsogeny.natCard_ker_eq_deg`).

If `f` is surjective and `L` is algebraically closed, then no fibre is empty. For étale `f` it is
enough that `L` be separably closed (`AbelianVariety.exists_comp_eq_of_isSepClosed`).

## Main results

* `AbelianVariety.IsIsogeny.enatCard_ker_mapHom_le_deg`: the kernel of an isogeny `f` on `A(L)` has
  at most `deg f` elements, for every `K`-algebra `L` which is a domain.
* `AbelianVariety.Points.mapHom_surjective_of_isAlgClosed`: a surjective homomorphism is surjective
  on points over an algebraically closed field.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- The kernel of an isogeny `f` on the rational points has at most `deg f` elements. -/
private theorem IsIsogeny.enatCard_ker_mapHom_self_le_deg {f : A ⟶ B} (hf : IsIsogeny f) :
    ENat.card (Points.mapHom K f).ker ≤ deg f := by
  have := hf.isFinite
  have := hf.flat
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  -- a rational point is determined by its image in `A`, and a point of the kernel lies in the fibre
  -- of `f` above the origin `b`
  let b := (0 : B.Points K).toMul.left s
  have : Finite ↑(Hom.toSchemeHom f ⁻¹' {b}) := (Hom.toSchemeHom f).finite_preimage_singleton b
  let φ (P : (Points.mapHom K f).ker) : ↑(Hom.toSchemeHom f ⁻¹' {b}) :=
    ⟨P.val.toMul.left s, by
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← Scheme.Hom.comp_apply, ← Over.comp_left,
        ← Points.toMul_mapHom, AddMonoidHom.mem_ker.mp P.property]⟩
  have hsec (P : A.Points K) : P.toMul.left ≫ A.toOver.hom = 𝟙 (Spec (.of K)) :=
    (Over.w P.toMul).trans (Spec.map_algebraMap_self K)
  have hφ : Function.Injective φ := fun P Q h ↦ Subtype.ext <| Points.ext <| by
    simpa only [Category.id_comp] using
      (comp_eq_comp_iff_of_section (hsec P.val) (hsec Q.val) (𝟙 _) s).mpr (congrArg Subtype.val h)
  have := Finite.of_injective φ hφ
  rw [ENat.card_eq_coe_natCard, Nat.cast_le, deg_eq_finrank hf b]
  exact (Nat.card_le_card_of_injective φ hφ).trans
    ((Hom.toSchemeHom f).ncard_preimage_singleton_le_finrank b)

/-- **The kernel of an isogeny on points has at most as many elements as the degree.** For an
isogeny `f : A ⟶ B` of abelian varieties over `K` and a `K`-algebra `L` which is a domain, for
instance any extension field of `K`, the kernel of `A(L) → B(L)` has at most `deg f` elements; in
particular it is finite. The isogeny need not be étale, and `L` need not be separably closed. -/
theorem IsIsogeny.enatCard_ker_mapHom_le_deg {f : A ⟶ B} (hf : IsIsogeny f) (L : Type u)
    [CommRing L] [IsDomain L] [Algebra K L] : ENat.card (Points.mapHom L f).ker ≤ deg f := by
  -- embed the points over `L` in the points of the base change of `A` to the fraction field
  let F := FractionRing L
  let j : L →ₐ[K] F := IsScalarTower.toAlgHom K L F
  let φ (P : (Points.mapHom L f).ker) : (Points.mapHom F (Hom.baseChange f F)).ker :=
    ⟨(Points.baseChangeEquiv A F F).symm (Points.map j P.val), by
      rw [AddMonoidHom.mem_ker, ← (Points.baseChangeEquiv B F F).map_eq_zero_iff,
        Points.baseChangeEquiv_mapHom, AddEquiv.apply_symm_apply, ← Points.map_mapHom,
        AddMonoidHom.mem_ker.mp P.property, map_zero]⟩
  have hφ : Function.Injective φ := fun P Q h ↦ Subtype.ext <|
    Points.map_injective j (IsFractionRing.injective L F) <|
      (Points.baseChangeEquiv A F F).symm.injective (congrArg Subtype.val h)
  rw [← deg_baseChange f F]
  exact (ENat.card_le_card_of_injective hφ).trans (hf.baseChange F).enatCard_ker_mapHom_self_le_deg

/-- **A surjective homomorphism of abelian varieties is surjective on geometric points**: for an
algebraically closed extension `Ω` of `K`, the map `A(Ω) → B(Ω)` is surjective. -/
theorem Points.mapHom_surjective_of_isAlgClosed (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] : Function.Surjective (mapHom Ω f) := by
  intro Q
  have := (isProper_toSchemeHom f).toLocallyOfFiniteType
  obtain ⟨P, hP⟩ := ((Hom.toOverHom f).exists_comp_eq_iff Q.toMul).mpr <|
    ((Hom.toSchemeHom f).exists_comp_eq_iff_mem_range Q.toMul.left).mpr
      ((Hom.toSchemeHom f).surjective _)
  exact ⟨.ofMul P, Additive.toMul.injective (by rwa [toMul_mapHom, toMul_ofMul])⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
