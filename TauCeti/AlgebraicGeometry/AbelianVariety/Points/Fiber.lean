/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Points
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Fibres of homomorphisms of abelian varieties on points

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K` and `L` an extension of `K`.
This file gives two facts about the fibres of `A(L) → B(L)`. The nonempty ones are the cosets of the
kernel.

If `f` is an isogeny, then the kernel has at most `deg f` elements, for every `L`. This is a case of
the bound for the points of the kernel of a homomorphism of group schemes
(`TauCeti.GroupScheme.natCard_ker_monoidHom_le_degree`). It also holds if `L` is a domain, since the
points over `L` embed in those over its fraction field. It is an equality if `f` is étale and `L` is
a separably closed field (`AbelianVariety.IsIsogeny.natCard_ker_eq_deg`).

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

/-- **The kernel of an isogeny on points has at most as many elements as the degree.** For an
isogeny `f : A ⟶ B` of abelian varieties over `K` and a `K`-algebra `L` which is a domain, for
instance any extension field of `K`, the kernel of `A(L) → B(L)` has at most `deg f` elements; in
particular it is finite. The isogeny need not be étale, and `L` need not be separably closed. -/
theorem IsIsogeny.enatCard_ker_mapHom_le_deg {f : A ⟶ B} (hf : IsIsogeny f) (L : Type u)
    [CommRing L] [IsDomain L] [Algebra K L] : ENat.card (Points.mapHom L f).ker ≤ deg f := by
  have hgrp := hf.isogenyOfDegree_deg.isIsogeny
  have := hgrp.isFinite
  have := hgrp.flat
  let g := (CommGrp.forget₂Grp _).map f.hom
  -- embed the kernel in the points of the kernel of `g` over the fraction field of `L`
  let j : L →ₐ[K] FractionRing L := IsScalarTower.toAlgHom K L _
  let t := Spec.map (CommRingCat.ofHom (algebraMap K (FractionRing L)))
  let φ (P : (Points.mapHom L f).ker) : (IsMonHom.monoidHom g.hom.hom (Over.mk t)).ker :=
    ⟨(Points.map j P.val).toMul, MonoidHom.mem_ker.mpr <| by
      have h := Points.map_mapHom j f P.val
      rw [AddMonoidHom.mem_ker.mp P.property, map_zero] at h
      -- both `g` and `Hom.toOverHom f` are the morphism over `Spec K` underlying `f`
      exact (Points.toMul_mapHom f _).symm.trans (congrArg Additive.toMul h.symm)⟩
  have hφ : Function.Injective φ := fun P Q h ↦ Subtype.ext <|
    Points.map_injective j (IsFractionRing.injective L _) <|
      Additive.toMul.injective (congrArg Subtype.val h)
  have := GroupScheme.finite_ker_monoidHom g t
  refine (ENat.card_le_card_of_injective hφ).trans ?_
  rw [ENat.card_eq_coe_natCard, Nat.cast_le, hf.deg_eq_groupScheme_degree (t default)]
  exact GroupScheme.natCard_ker_monoidHom_le_degree g t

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
