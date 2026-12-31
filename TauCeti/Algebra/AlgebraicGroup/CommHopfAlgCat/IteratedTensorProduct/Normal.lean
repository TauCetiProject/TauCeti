/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints

/-!
# Normal subgroups of the factors of a finite product

Let `∏ᵢ G i` be a finite product of affine groups over a commutative ring. A normal closed subgroup
of a factor `G i` is also a normal closed subgroup of the product, because a point of the product
acts on `G i` through its coordinate `i`. For the whole factor, the ideal is that of the kernel of
`CommHopfAlgCat.projectFactor`.

## Main results

* `CommHopfAlgCat.projectFactor_surjective`: the embedding of a factor is a closed immersion.
* `TauCeti.HopfIdeal.IsNormal.comapOfSurjective_projectFactor`: a normal subgroup of a factor is
  normal in the product.
-/

public section

open CategoryTheory TauCeti CommHopfAlgCat

universe u w

variable (R : Type u) [CommRing R] {ι : Type*} [Finite ι] (H : ι → CommHopfAlgCat.{max u w} R)

/-- The embedding of a factor in a finite product of affine groups is a closed immersion: its
coordinate map is surjective. -/
theorem CommHopfAlgCat.projectFactor_surjective (i : ι) :
    Function.Surjective (projectFactor R H i).hom :=
  fun x ↦ ⟨(includeFactor R H i).hom x, congr($(includeFactor_projectFactor_self R H i).hom x)⟩

variable {R H} in
/-- **A normal closed subgroup of a factor of a finite product of affine groups is normal in the
product.** -/
theorem TauCeti.HopfIdeal.IsNormal.comapOfSurjective_projectFactor {i : ι}
    {I : HopfIdeal R (H i)} (hI : I.IsNormal) :
    (I.comapOfSurjective (projectFactor R H i).hom (projectFactor_surjective R H i)).IsNormal := by
  classical
  refine (TauCeti.CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal _ _).2 fun A ↦ ?_
  have hN := (TauCeti.CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal _ I).1 hI A
  rw [HopfIdeal.comapOfSurjective_eq_kerOfSurjective,
    HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range]
  have hmap := HopfIdeal.map_quotientPointsSubgroup (projectFactor R H i) I A
  refine hmap ▸ ⟨?_⟩
  let e := iteratedTensorProductPointsMulEquiv R A H
  have he (g) : e (BialgHom.mapDomain (projectFactor R H i).hom g) = Pi.mulSingle i g :=
    iteratedTensorProductPointsMulEquiv_mapDomain_projectFactor R H A i g
  rintro _ ⟨g, hg, rfl⟩ p
  refine ⟨e p i * g * (e p i)⁻¹, hN.conj_mem g hg _, e.injective ?_⟩
  simp only [map_mul, map_inv, he]
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.mulSingle_eq_of_ne h]
