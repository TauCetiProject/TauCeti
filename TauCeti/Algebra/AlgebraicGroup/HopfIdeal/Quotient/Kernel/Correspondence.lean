/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FaithfullyFlatPoints
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Coinsertion
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Image
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.FaithfullyFlat

/-!
# The correspondence theorem for closed subgroups of affine groups

Let `φ : G → Q` be a homomorphism of affine groups over a field `k`, with coordinate morphism
`f : H ⟶ K` from `H = O(Q)` to `K = O(G)`. Closed subgroups are cut out by Hopf ideals, and a
larger Hopf ideal cuts out a smaller subgroup. In these terms

* the kernel of `φ` is cut out by `kernelHopfIdeal f`, so the closed subgroups of `G` containing
  the kernel are the Hopf ideals `I` of `K` with `I ≤ kernelHopfIdeal f`;
* the scheme-theoretic image of `φ` is cut out by `HopfIdeal.ker f.hom`, so the closed subgroups
  of the image are the Hopf ideals `J` of `H` with `HopfIdeal.ker f.hom ≤ J`;
* `J.map f.hom` cuts out the inverse image under `φ` of the subgroup cut out by `J`, and
  `I.comap f.hom` cuts out the scheme-theoretic image of the subgroup cut out by `I`.

The correspondence theorem says that inverse image and image are mutually inverse, inclusion
preserving bijections between the closed subgroups of the image of `φ` and the closed subgroups
of `G` containing the kernel of `φ`. When `φ` is a quotient map, that is, when `f` is injective,
this is a bijection between all closed subgroups of `Q` and the closed subgroups of `G` containing
the kernel; it matches normal subgroups with normal subgroups, and for a normal closed subgroup
`M` of `Q` the homomorphism `G ⧸ φ⁻¹(M) → Q ⧸ M` induced by `φ` is an isomorphism.

Nothing is assumed about the groups: they need not be reduced or of finite type, and the field
may be imperfect of any characteristic. For the Frobenius homomorphism `x ↦ x ^ p` of the
multiplicative group in characteristic `p`, with kernel `μ_p`, the correspondence matches the
subgroup `μ_n` of the target with the subgroup `μ_{pn}` of the source, which is not reduced.

## Main declarations

* `CommHopfAlgCat.Hom.map_comap_eq_of_le_kernelHopfIdeal`: a closed subgroup containing the
  kernel is the inverse image of its image.
* `CommHopfAlgCat.Hom.comap_map_eq_of_ker_le`: a closed subgroup of the image is the image of its
  inverse image.
* `CommHopfAlgCat.Hom.hopfIdealOrderIso`: the correspondence as an order isomorphism.
* `CommHopfAlgCat.Hom.hopfIdealOrderIsoOfInjective`: the correspondence for a quotient map.
* `CommHopfAlgCat.Hom.isNormal_map_iff_of_injective` and
  `CommHopfAlgCat.Hom.isNormal_comap_iff_of_injective`: the correspondence for a quotient map
  matches normal subgroups.
* `CommHopfAlgCat.Hom.coinvariants_map`: the functions invariant under the inverse image of a
  normal closed subgroup are the pullbacks of the functions invariant under that subgroup.
* `CommHopfAlgCat.Hom.coinvariantsMap` and `CommHopfAlgCat.Hom.isIso_coinvariantsMap`: the
  homomorphism `G ⧸ φ⁻¹(M) → Q ⧸ M`, an isomorphism when `φ` is a quotient map.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 5, Theorem 5.55 (the correspondence theorem).
-/

public section

open CategoryTheory WithConv

namespace CommHopfAlgCat.Hom

open TauCeti TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H K : CommHopfAlgCat.{u} k}

/-- **A closed subgroup containing the kernel is the inverse image of its image.** Let `f : H ⟶ K`
be the coordinate morphism of a homomorphism `φ` of affine groups over a field and let `I` be a
Hopf ideal of `K` contained in the kernel Hopf ideal of `f`, so that `I` cuts out a closed subgroup
containing the kernel of `φ`. Then `I` is the extension along `f` of its inverse image
`I.comap f.hom`. No hypothesis is put on `f`. -/
theorem map_comap_eq_of_le_kernelHopfIdeal (f : H ⟶ K) {I : HopfIdeal k K}
    (hI : I ≤ kernelHopfIdeal f) : (I.comap f.hom).map f.hom = I := by
  have hJI : (I.comap f.hom).map f.hom ≤ I :=
    HopfIdeal.map_le_iff.mpr fun x hx ↦ HopfIdeal.mem_comap.mp hx
  refine le_antisymm hJI ((HopfIdeal.le_iff_forall_quotientPointsSubgroup_le _ _).mpr ?_)
  intro A g hg
  rw [mem_quotientPointsSubgroup_map_iff, mem_quotientPointsSubgroup_iff] at hg
  -- The restriction of `f` to the closed subgroup cut out by `I` is faithfully flat onto its
  -- image, so the point `g ∘ f` of that image lifts after an injective extension `i` of `A`.
  have hflat : (quotientMap (I.comap f.hom) I f hJI).hom.toAlgHom.toRingHom.FaithfullyFlat :=
    faithfullyFlat_of_injective _ (quotientMap_injective_of_comap_le _ _ f hJI
      (HopfIdeal.comap_toIdeal I f.hom).ge)
  obtain ⟨C, _, _, i, l, hi, hl⟩ := exists_injective_mapDomain_eq_mapValue _ hflat
    (liftQuotientPoint H (I.comap f.hom) A _ hg)
  -- The lift gives a point of the subgroup cut out by `I` with the same image as `i ∘ g`.
  have hcomp : (mkQuotient K I).hom.comp f.hom =
      (quotientMap (I.comap f.hom) I f hJI).hom.comp (mkQuotient H (I.comap f.hom)).hom := by
    rw [← CommHopfAlgCat.hom_comp, ← CommHopfAlgCat.hom_comp, mkQuotient_comp_quotientMap]
  have hfg : BialgHom.mapDomain f.hom (AlgHom.mapValue i g) =
      BialgHom.mapDomain f.hom (quotientPointsHom K I (CommAlgCat.of k C) l) :=
    calc BialgHom.mapDomain f.hom (AlgHom.mapValue i g)
        = AlgHom.mapValue i (quotientPointsHom H (I.comap f.hom) A
            (liftQuotientPoint H (I.comap f.hom) A _ hg)) := by
          rw [quotientPointsHom_liftQuotientPoint, BialgHom.mapDomain_mapValue_apply,
            BialgHom.mapDomain_apply, mapPointsFunctor_app_apply]
      _ = BialgHom.mapDomain (mkQuotient H (I.comap f.hom)).hom
            (BialgHom.mapDomain (quotientMap (I.comap f.hom) I f hJI).hom l) := by
          rw [hl, BialgHom.mapDomain_mapValue_apply, coe_quotientPointsHom]
      _ = BialgHom.mapDomain f.hom (quotientPointsHom K I (CommAlgCat.of k C) l) := by
          rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← hcomp,
            BialgHom.mapDomain_comp, MonoidHom.comp_apply, coe_quotientPointsHom]
  have hmem := f.mem_quotientPointsSubgroup_of_mapDomain_eq hI (CommAlgCat.of k C) hfg
    (quotientPointsHom_mem_quotientPointsSubgroup K I (CommAlgCat.of k C) l)
  refine (mem_quotientPointsSubgroup_iff K I A g).mpr fun y hy ↦ hi ?_
  have hy' := (mem_quotientPointsSubgroup_iff K I _ _).mp hmem y hy
  rwa [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, ← map_zero i] at hy'

/-- **A closed subgroup of the image is the image of its inverse image.** Let `f : H ⟶ K` be the
coordinate morphism of a homomorphism `φ` of affine groups over a field and let `J` be a Hopf ideal
of `H` containing the kernel of `f`, so that `J` cuts out a closed subgroup of the scheme-theoretic
image of `φ`. Then `J` is the inverse image of its extension `J.map f.hom` along `f`. -/
theorem comap_map_eq_of_ker_le (f : H ⟶ K) {J : HopfIdeal k H}
    (hJ : HopfIdeal.ker f.hom ≤ J) : (J.map f.hom).comap f.hom = J := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦
    HopfIdeal.mem_comap.mpr (HopfIdeal.mem_map_of_mem f.hom hx)
  have hcomp : (imageι f).hom.comp (mkImage f).hom = f.hom := by
    rw [← CommHopfAlgCat.hom_comp, mkImage_comp_imageι]
  have hmap := HopfIdeal.map_map J (mkImage f).hom (imageι f).hom
  simp only [hcomp] at hmap
  have hx' : (imageι f).hom ((mkImage f).hom x) ∈
      (J.map (mkImage f).hom).map (imageι f).hom := by
    rw [hmap, imageι_mkImage_apply]
    exact HopfIdeal.mem_comap.mp hx
  rw [HopfIdeal.mem_map_iff_of_faithfullyFlat _ (faithfullyFlat_imageι f),
    HopfIdeal.mem_map_iff_of_surjective (mkImage_surjective f)] at hx'
  obtain ⟨y, hy, hxy⟩ := hx'
  have hker : x - y ∈ J := hJ <| (HopfIdeal.mem_ker f.hom).mpr <| by
    rw [map_sub, sub_eq_zero, ← imageι_mkImage_apply, ← imageι_mkImage_apply f y, hxy]
  simpa only [sub_add_cancel] using add_mem hker hy

/-- Closed subgroups of the image of a homomorphism of affine groups over a field are compared by
their inverse images: extension along `f` reflects containment in a Hopf ideal containing the
kernel of `f`. -/
theorem map_le_map_iff_of_ker_le (f : H ⟶ K) {J₁ J₂ : HopfIdeal k H}
    (hJ₂ : HopfIdeal.ker f.hom ≤ J₂) : J₁.map f.hom ≤ J₂.map f.hom ↔ J₁ ≤ J₂ := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ HopfIdeal.map_mono f.hom h⟩
  rw [← f.comap_map_eq_of_ker_le hJ₂]
  exact HopfIdeal.mem_comap.mpr (h (HopfIdeal.mem_map_of_mem f.hom hx))

/-- A closed subgroup of the target of a quotient map of affine groups over a field is the image
of its inverse image: along an injective coordinate morphism `f`, every Hopf ideal `J` is the
inverse image of its extension `J.map f.hom`. -/
theorem comap_map_eq_of_injective (f : H ⟶ K) (hf : Function.Injective f.hom)
    (J : HopfIdeal k H) : (J.map f.hom).comap f.hom = J :=
  f.comap_map_eq_of_ker_le (((HopfIdeal.ker_eq_bot_iff f.hom).mpr hf).trans_le bot_le)

/-- **The correspondence theorem** for a homomorphism `φ` of affine groups over a field, with
coordinate morphism `f : H ⟶ K`. Sending a closed subgroup of the scheme-theoretic image of `φ` to
its inverse image is an inclusion-preserving bijection onto the closed subgroups of the source
containing the kernel of `φ`, with inverse the scheme-theoretic image. In coordinates, `J ↦ J.map f`
is an order isomorphism from the Hopf ideals containing the kernel of `f` onto the Hopf ideals
contained in the kernel Hopf ideal of `f`, with inverse `I ↦ I.comap f`. -/
noncomputable def hopfIdealOrderIso (f : H ⟶ K) :
    Set.Ici (HopfIdeal.ker f.hom) ≃o Set.Iic (kernelHopfIdeal f) where
  toFun J := ⟨J.val.map f.hom, f.map_le_kernelHopfIdeal J.val⟩
  invFun I := ⟨I.val.comap f.hom,
    (HopfIdeal.comap_bot f.hom).ge.trans (HopfIdeal.comap_mono f.hom bot_le)⟩
  left_inv J := Subtype.ext (f.comap_map_eq_of_ker_le J.property)
  right_inv I := Subtype.ext (f.map_comap_eq_of_le_kernelHopfIdeal I.property)
  map_rel_iff' {_ J₂} := f.map_le_map_iff_of_ker_le J₂.property

/-- The correspondence sends a closed subgroup of the image to its inverse image. -/
@[simp]
theorem coe_hopfIdealOrderIso_apply (f : H ⟶ K) (J : Set.Ici (HopfIdeal.ker f.hom)) :
    (f.hopfIdealOrderIso J : HopfIdeal k K) = J.val.map f.hom :=
  (rfl)

/-- The inverse of the correspondence sends a closed subgroup containing the kernel to its
scheme-theoretic image. -/
@[simp]
theorem coe_hopfIdealOrderIso_symm_apply (f : H ⟶ K) (I : Set.Iic (kernelHopfIdeal f)) :
    (f.hopfIdealOrderIso.symm I : HopfIdeal k H) = I.val.comap f.hom :=
  (rfl)

/-- **The correspondence theorem for a quotient map** `φ : G → Q` of affine groups over a field,
with injective coordinate morphism `f : H ⟶ K`. Sending a closed subgroup of `Q` to its inverse
image is an inclusion-preserving bijection onto the closed subgroups of `G` containing the kernel
of `φ`. In coordinates, `J ↦ J.map f` is an order isomorphism from the Hopf ideals of `H` onto the
Hopf ideals of `K` contained in the kernel Hopf ideal of `f`, with inverse `I ↦ I.comap f`. -/
noncomputable def hopfIdealOrderIsoOfInjective (f : H ⟶ K) (hf : Function.Injective f.hom) :
    HopfIdeal k H ≃o Set.Iic (kernelHopfIdeal f) where
  toFun J := ⟨J.map f.hom, f.map_le_kernelHopfIdeal J⟩
  invFun I := I.val.comap f.hom
  left_inv J := f.comap_map_eq_of_injective hf J
  right_inv I := Subtype.ext (f.map_comap_eq_of_le_kernelHopfIdeal I.property)
  map_rel_iff' :=
    HopfIdeal.map_le_map_iff_of_faithfullyFlat f.hom (f.faithfullyFlat_of_injective hf)

/-- The correspondence for a quotient map sends a closed subgroup of the target to its inverse
image. -/
@[simp]
theorem coe_hopfIdealOrderIsoOfInjective_apply (f : H ⟶ K) (hf : Function.Injective f.hom)
    (J : HopfIdeal k H) :
    (f.hopfIdealOrderIsoOfInjective hf J : HopfIdeal k K) = J.map f.hom :=
  (rfl)

/-- The inverse of the correspondence for a quotient map sends a closed subgroup containing the
kernel to its image. -/
@[simp]
theorem hopfIdealOrderIsoOfInjective_symm_apply (f : H ⟶ K) (hf : Function.Injective f.hom)
    (I : Set.Iic (kernelHopfIdeal f)) :
    (f.hopfIdealOrderIsoOfInjective hf).symm I = I.val.comap f.hom :=
  (rfl)

/-- A closed subgroup of the target of a quotient map of affine groups over a field is normal
exactly when its inverse image is normal. -/
theorem isNormal_map_iff_of_injective (f : H ⟶ K) (hf : Function.Injective f.hom)
    {J : HopfIdeal k H} : (J.map f.hom).IsNormal ↔ J.IsNormal := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f.hom⟩
  have := h.comap_of_injective f.hom hf
  rwa [f.comap_map_eq_of_injective hf] at this

/-- A closed subgroup of the source of a quotient map of affine groups over a field that contains
the kernel is normal exactly when its image is normal. -/
theorem isNormal_comap_iff_of_injective (f : H ⟶ K) (hf : Function.Injective f.hom)
    {I : HopfIdeal k K} (hI : I ≤ kernelHopfIdeal f) : (I.comap f.hom).IsNormal ↔ I.IsNormal := by
  rw [← f.isNormal_map_iff_of_injective hf, f.map_comap_eq_of_le_kernelHopfIdeal hI]

/-- The functions invariant under the inverse image of a normal closed subgroup are the pullbacks
of the functions invariant under that subgroup. In coordinates, for a morphism `f : H ⟶ K` of
commutative Hopf algebras over a field and a normal Hopf ideal `J` of `H`, the coinvariants of
`J.map f.hom` are the image under `f` of the coinvariants of `J`. No hypothesis is put on `f`. -/
theorem coinvariants_map (f : H ⟶ K) {J : HopfIdeal k H} (hJ : J.IsNormal) :
    (J.map f.hom).coinvariants = J.coinvariants.map f.hom.toAlgHom := by
  conv_lhs => rw [← kernelHopfIdeal_coinvariantsι hJ, ← kernelHopfIdeal_comp,
    coinvariants_kernelHopfIdeal]
  rw [CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom, AlgHom.range_comp, range_hopfSubalgebraι]

/-- The coordinate morphism of the homomorphism `G ⧸ φ⁻¹(M) → Q ⧸ M` induced by a homomorphism
`φ : G → Q` of affine groups over a field and a normal closed subgroup `M` of `Q`: the restriction
of the coordinate morphism `f` of `φ` to the coinvariants of the Hopf ideal `J` cutting out `M`. -/
noncomputable def coinvariantsMap (f : H ⟶ K) {J : HopfIdeal k H} (hJ : J.IsNormal) :
    coinvariants hJ ⟶ coinvariants (hJ.map f.hom) :=
  liftCoinvariants (hJ.map f.hom) (coinvariantsι hJ ≫ f)
    (by rw [kernelHopfIdeal_comp, kernelHopfIdeal_coinvariantsι])

/-- The homomorphism `G ⧸ φ⁻¹(M) → Q ⧸ M` commutes with the projections from `G` and from `Q`. -/
@[reassoc (attr := simp)]
theorem coinvariantsMap_comp_coinvariantsι (f : H ⟶ K) {J : HopfIdeal k H} (hJ : J.IsNormal) :
    f.coinvariantsMap hJ ≫ coinvariantsι (hJ.map f.hom) = coinvariantsι hJ ≫ f :=
  liftCoinvariants_comp_coinvariantsι _ _ _

/-- The coordinate morphism of `G ⧸ φ⁻¹(M) → Q ⧸ M` acts on invariant functions as `f`. -/
@[simp]
theorem coe_coinvariantsMap_apply (f : H ⟶ K) {J : HopfIdeal k H} (hJ : J.IsNormal)
    (x : coinvariants hJ) : ((f.coinvariantsMap hJ).hom x : K) = f.hom x :=
  coe_liftCoinvariants_apply _ _ _ x

/-- The homomorphism `G ⧸ φ⁻¹(M) → Q ⧸ M` induced by a homomorphism `φ : G → Q` of affine groups
over a field is a closed immersion: its coordinate morphism is surjective. -/
theorem coinvariantsMap_surjective (f : H ⟶ K) {J : HopfIdeal k H} (hJ : J.IsNormal) :
    Function.Surjective (f.coinvariantsMap hJ).hom := fun y ↦ by
  obtain ⟨x, hx, hxy⟩ := (f.coinvariants_map hJ).le y.property
  exact ⟨⟨x, hx⟩, Subtype.ext ((f.coe_coinvariantsMap_apply hJ _).trans hxy)⟩

/-- For a quotient map `φ : G → Q` of affine groups over a field, the coordinate morphism of
`G ⧸ φ⁻¹(M) → Q ⧸ M` is injective. -/
theorem coinvariantsMap_injective (f : H ⟶ K) (hf : Function.Injective f.hom)
    {J : HopfIdeal k H} (hJ : J.IsNormal) : Function.Injective (f.coinvariantsMap hJ).hom :=
  fun x y hxy ↦ Subtype.ext <| hf <| by
    rw [← f.coe_coinvariantsMap_apply hJ, ← f.coe_coinvariantsMap_apply hJ, hxy]

/-- **The quotient by the inverse image of a normal subgroup.** For a quotient map `φ : G → Q`
of affine groups over a field and a normal closed subgroup `M` of `Q`, the homomorphism
`G ⧸ φ⁻¹(M) → Q ⧸ M` induced by `φ` is an isomorphism. For `Q = G ⧸ N` and `φ⁻¹(M) = P` this is
the isomorphism `G ⧸ P ≅ (G ⧸ N) ⧸ (P ⧸ N)`. -/
theorem isIso_coinvariantsMap (f : H ⟶ K) (hf : Function.Injective f.hom)
    {J : HopfIdeal k H} (hJ : J.IsNormal) : IsIso (f.coinvariantsMap hJ) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨f.coinvariantsMap_injective hf hJ, f.coinvariantsMap_surjective hJ⟩

end CommHopfAlgCat.Hom
