/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.LineBundle
public import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Sheaf
public import TauCeti.CategoryTheory.Monoidal.Cartesian.StronglyAlternating
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Rigidity.LocallyNoetherian
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.Yoneda

/-!
# The theta group as a central extension, and its commutator pairing

Let `G` be a group scheme, proper and flat with geometrically integral fibres over a locally
Noetherian scheme `S`, for instance an abelian scheme; it is commutative by
`isCommMonObj_of_isProper_of_flat_of_isLocallyNoetherian`. Let `L` be a line bundle on `G`, `G(L)`
the theta group of `L`, as the sheaf of groups `thetaPresheaf L.obj` on `S`-schemes, and `K(L)` the
kernel of the Mumford map of `L`, as the group scheme `InvertibleSheaf.mumfordKernel L`. This file
constructs the central extension

`1 → 𝔾_m → G(L) → K(L) → 1`

of sheaves of groups (`thetaExtension`) and its commutator pairing `e_L : K(L) ⊗ K(L) ⟶ 𝔾_m`
(`thetaPairing`). Here `⊗` is the product over `S`.

The map from `𝔾_m` sends a unit `u` on `T` to the multiplication by `u` on the pullback `L_T` of `L`
to `G ×_S T` (`unitsToThetaPresheaf`). It is injective with central image, and its image consists of
the elements `(x, ψ)` with `x = 1`, because every global function on `G ×_S T` comes from `T`, so
that the automorphisms of `L_T` are the units of `T`.

The map to `K(L)` sends `(x, ψ)` to `x` (`thetaPresheafToKernel`). A `T`-point `x` of `G` with
`t_x^* L_T ≅ L_T` lies in `K(L)`. Conversely a `T`-point `x` of `K(L)` lifts to the theta group as
soon as the line bundles `x^* L` and `1^* L` on `T` are isomorphic. This holds on the members of an
open cover of `T`, so the map is surjective locally for the Zariski topology
(`isLocallySurjective_thetaPresheafToKernel`).

Since `G(L)` is a sheaf for the fpqc topology, this is a central extension for every topology
between the Zariski and the fpqc topologies. The commutator pairing does not depend on the topology
(`commutatorPairing_thetaExtension`): it is the only morphism `e` such that the commutator of two
elements of the theta group over an `S`-scheme `T`, with images `x` and `y` in `K(L)(T)`, is the
scalar `e(x, y)` (`commutatorElement_eq_thetaPairing`, `eq_thetaPairing`). The extension witnesses
that `e_L` is strongly alternating (`isStronglyAlternating_thetaPairing`), and therefore bilinear,
alternating and skew-symmetric, by `IsStronglyAlternating.isBilinear`,
`IsStronglyAlternating.isAlternating` and `IsStronglyAlternating.isSkewSymmetric`.

## Main definitions

* `TauCeti.AlgebraicGeometry.unitsToThetaPresheaf M`: the inclusion of `𝔾_m` in the theta group.
* `TauCeti.AlgebraicGeometry.thetaPresheafToPoints M`: the projection of the theta group to `G`.
* `TauCeti.AlgebraicGeometry.thetaPresheafToKernel L`: the projection of the theta group to `K(L)`.
* `TauCeti.AlgebraicGeometry.thetaExtension L`: the theta group as a central extension of `K(L)` by
  `𝔾_m`.
* `TauCeti.AlgebraicGeometry.thetaPairing L`: the commutator pairing `e_L`.

## Main results

* `TauCeti.AlgebraicGeometry.commutatorElement_eq_thetaPairing` and
  `TauCeti.AlgebraicGeometry.eq_thetaPairing`: the pairing `e_L` computes the commutators of the
  theta group, and is determined by this property.
* `TauCeti.AlgebraicGeometry.isStronglyAlternating_thetaPairing`: the pairing `e_L` is strongly
  alternating.

## References

* D. Mumford, *Abelian Varieties*, §23, for the theta group over a field and its pairing `e^L`.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, the introduction to Chapter I,
  §5, for the theta group over a base and its commutator.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open TauCeti.GroupScheme TauCeti.CategoryTheory
open scoped CategoryTheory.Obj commutatorElement

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-! ### The inclusion of the multiplicative group and the projection to `G` -/

/-- **The inclusion of `𝔾_m` in the theta group** of `M`: over an `S`-scheme `T`, it sends a unit
`u` on `T` to the multiplication by `u` on the pullback of `M` to `G ×_S T`. -/
noncomputable def unitsToThetaPresheaf (M : G.left.Modules) :
    yonedaGrpObj (Gm S).X ⟶ thetaPresheaf M where
  app T := GrpCat.ofHom ((unitsToThetaGroup (thetaModule M T.unop)).comp
    (Gm.pointsMulEquiv T.unop).toMonoidHom)
  naturality T T' f := by
    ext x
    -- Both sides are scalars. The composites of group homomorphisms are evaluated by definition,
    -- because `rw` does not see the theta group of `thetaModule M T` in `(thetaPresheaf M).obj _`.
    exact (congrArg (unitsToThetaGroup (thetaModule M T'.unop))
      ((congrArg (Gm.pointsMulEquiv T'.unop) (yonedaGrpObj_map_hom_apply _ f x)).trans
        (Gm.pointsMulEquiv_naturality f.unop x))).trans
          (thetaRestrict_unitsToThetaGroup M f.unop _).symm

/-- The value of `unitsToThetaPresheaf` at a point of `𝔾_m`. -/
@[simp]
theorem unitsToThetaPresheaf_app_apply (M : G.left.Modules) (T : (Over S)ᵒᵖ)
    (m : T.unop ⟶ (Gm S).X) : ((unitsToThetaPresheaf M).app T).hom m =
      unitsToThetaGroup (thetaModule M T.unop) (Gm.pointsMulEquiv T.unop m) :=
  (rfl)

section Point

variable [IsCommMonObj G] (M : G.left.Modules)

/-- **The projection of the theta group to `G`**, `(x, ψ) ↦ x`. The point map reverses products, so
it is a homomorphism for commutative `G`. -/
noncomputable def thetaPresheafToPoints : thetaPresheaf M ⟶ yonedaGrpObj G where
  app T := GrpCat.ofHom (.mk' thetaPresheafPoint fun a b ↦ by
    rw [thetaPresheafPoint_mul, mul_comm])
  naturality T T' f := by
    ext a
    -- The composites are evaluated by definition, as in `unitsToThetaPresheaf`.
    exact (thetaPresheafPoint_thetaRestrict M f.unop a).trans
      (yonedaGrpObj_map_hom_apply G f _).symm

/-- The value of `thetaPresheafToPoints` is the point map. -/
@[simp]
theorem thetaPresheafToPoints_app_apply (T : (Over S)ᵒᵖ) (a : thetaGroup (thetaModule M T.unop)) :
    ((thetaPresheafToPoints M).app T).hom a = thetaPresheafPoint a :=
  (rfl)

end Point

/-! ### The image of the projection -/

section PairingKernel

open LineBundleClass

variable (L : InvertibleSheaf G.left) {T : Over S}

/-- The `T`-point underlying an element of the theta group of a line bundle `L` lies in
`K(L)(T)`. -/
theorem thetaPresheafPoint_mem_pairingKernel (a : thetaGroup (thetaModule L.obj T)) :
    thetaPresheafPoint a ∈ pairingKernel (.mk L) T := by
  let L' : InvertibleSheaf ((Over.pullback T.hom).obj G).left :=
    (InvertibleSheaf.pullback (pullback.fst G.hom T.hom)).obj L
  rw [thetaPresheafPoint_def, sectionsMulEquivPoints_mem_pairingKernel_iff, pullback_mk]
  -- `L'.obj` is `thetaModule L.obj T` by the definition of `InvertibleSheaf.pullback`.
  exact mem_pairingKernel_of_mem_range_thetaGroupPoint (L := L') ⟨a, rfl⟩

/-- A point `p` of `K(L)(T)` lifts to the theta group over `T` when `p^* L` and `1^* L` are
isomorphic line bundles on `T`. -/
theorem exists_thetaPresheafPoint_eq {p : T ⟶ G} (hp : p ∈ pairingKernel (.mk L) T)
    (h : LineBundleClass.pullback p.left (.mk L) =
      LineBundleClass.pullback (1 : T ⟶ G).left (.mk L)) :
    ∃ a : thetaGroup (thetaModule L.obj T), thetaPresheafPoint a = p := by
  let L' : InvertibleSheaf ((Over.pullback T.hom).obj G).left :=
    (InvertibleSheaf.pullback (pullback.fst G.hom T.hom)).obj L
  obtain ⟨x, rfl⟩ := (Over.sectionsMulEquivPoints G T).surjective p
  rw [sectionsMulEquivPoints_mem_pairingKernel_iff, pullback_mk] at hp
  have hx (y : 𝟙_ (Over T.left) ⟶ (Over.pullback T.hom).obj G) :
      LineBundleClass.pullback (Over.sectionsMulEquivPoints G T y).left (.mk L) =
        LineBundleClass.pullback y.left (.mk L') := by
    rw [Over.sectionsMulEquivPoints_apply_left, ← LineBundleClass.pullback_comp, pullback_mk]
  rw [← map_one (Over.sectionsMulEquivPoints G T), hx, hx] at h
  -- `L'.obj` is `thetaModule L.obj T` by the definition of `InvertibleSheaf.pullback`.
  obtain ⟨a, ha⟩ := (mem_range_thetaGroupPoint_iff_mem_pairingKernel (L := L') h).2 hp
  exact ⟨a, (thetaPresheafPoint_def a).trans (congrArg (Over.sectionsMulEquivPoints G T) ha)⟩

end PairingKernel

/-! ### Exactness at the multiplicative group and at the theta group -/

section Exact

/-- The image of `𝔾_m` in the theta group is central. -/
theorem commute_unitsToThetaPresheaf_app (M : G.left.Modules) (T : (Over S)ᵒᵖ)
    (m : T.unop ⟶ (Gm S).X) (a : (thetaPresheaf M).obj T) :
    Commute (((unitsToThetaPresheaf M).app T).hom m) a := by
  rw [unitsToThetaPresheaf_app_apply]
  -- `(thetaPresheaf M).obj T` is the theta group of `thetaModule M T.unop` by definition.
  exact (Subgroup.mem_center_iff.1
    (unitsToThetaGroup_mem_center (M := thetaModule M T.unop) _) a).symm

variable (M : G.left.Modules)
  [_root_.TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible G.left M]

/-- The inclusion of `𝔾_m` in the theta group of a line bundle is injective. -/
theorem unitsToThetaPresheaf_app_injective (T : (Over S)ᵒᵖ) :
    Function.Injective ((unitsToThetaPresheaf M).app T).hom :=
  -- The homomorphism is this composite by the definition of `unitsToThetaPresheaf`.
  (unitsToThetaGroup_injective (thetaModule M T.unop)).comp (Gm.pointsMulEquiv T.unop).injective

variable {M} in
/-- For a line bundle `M`, if every global function on `G ×_S T` comes from `T`, the scalars are the
elements of the theta group over the unit point of `G`. -/
theorem mem_range_unitsToThetaGroup_iff_thetaPresheafPoint_eq_one {T : Over S}
    (hG : Function.Surjective ((Over.pullback T.hom).obj G).hom.appTop)
    {a : thetaGroup (thetaModule M T)} :
    a ∈ (unitsToThetaGroup (thetaModule M T)).range ↔ thetaPresheafPoint a = 1 := by
  rw [mem_range_unitsToThetaGroup_iff hG, thetaPresheafPoint_def,
    map_eq_one_iff _ (Over.sectionsMulEquivPoints G T).injective]

/-- **Exactness of `1 → 𝔾_m → G(M) → G`** in the middle, for a line bundle `M` on a commutative `G`,
over an `S`-scheme `T` such that every global function on `G ×_S T` comes from `T`. -/
theorem range_unitsToThetaPresheaf_app_eq_ker_thetaPresheafToPoints [IsCommMonObj G]
    {T : (Over S)ᵒᵖ}
    (hG : Function.Surjective ((Over.pullback T.unop.hom).obj G).hom.appTop) :
    ((unitsToThetaPresheaf M).app T).hom.range = ((thetaPresheafToPoints M).app T).hom.ker := by
  ext (a : thetaGroup (thetaModule M T.unop))
  -- Membership in the kernel is `thetaPresheafPoint a = 1` by `thetaPresheafToPoints_app_apply`,
  -- and membership in the range is the existence of a point of `𝔾_m` whose scalar is `a` by
  -- `unitsToThetaPresheaf_app_apply`.
  refine Iff.trans ?_ (mem_range_unitsToThetaGroup_iff_thetaPresheafPoint_eq_one hG (a := a))
  exact ((Gm.pointsMulEquiv T.unop).surjective.exists
    (p := fun u ↦ unitsToThetaGroup (thetaModule M T.unop) u = a)).symm

end Exact

/-! ### The projection to the kernel of the Mumford map -/

variable [IsLocallyNoetherian S] [IsProper G.hom] [Flat G.hom] [GeometricallyIntegral G.hom]

/-- The `T`-point of `K(L)` underlying an element of the theta group of `L`. -/
private noncomputable def thetaKernelPoint {L : InvertibleSheaf G.left} {T : Over S}
    (a : thetaGroup (thetaModule L.obj T)) : T ⟶ L.mumfordKernel :=
  (LineBundleClass.exists_comp_pairingKernelScheme_arrow_iff.2
    (thetaPresheafPoint_mem_pairingKernel L a)).choose

private theorem thetaKernelPoint_comp {L : InvertibleSheaf G.left} {T : Over S}
    (a : thetaGroup (thetaModule L.obj T)) :
    thetaKernelPoint a ≫ L.mumfordKernelι = thetaPresheafPoint a :=
  (LineBundleClass.exists_comp_pairingKernelScheme_arrow_iff.2
    (thetaPresheafPoint_mem_pairingKernel L a)).choose_spec

private theorem thetaKernelPoint_thetaRestrict {L : InvertibleSheaf G.left} {T T' : Over S}
    (f : T' ⟶ T) (a : thetaGroup (thetaModule L.obj T)) :
    thetaKernelPoint (thetaRestrict L.obj f a) = f ≫ thetaKernelPoint a := by
  rw [← cancel_mono L.mumfordKernelι, Category.assoc, thetaKernelPoint_comp, thetaKernelPoint_comp,
    thetaPresheafPoint_thetaRestrict]

variable (L : InvertibleSheaf G.left)

/-- **The projection of the theta group to `K(L)`**, `(x, ψ) ↦ x`. -/
noncomputable def thetaPresheafToKernel : thetaPresheaf L.obj ⟶ yonedaGrpObj L.mumfordKernel where
  app T := GrpCat.ofHom (.mk' thetaKernelPoint fun a b ↦ by
    have := isCommMonObj_of_isProper_of_flat_of_isLocallyNoetherian G
    rw [← cancel_mono L.mumfordKernelι]
    simp only [MonObj.mul_comp, thetaKernelPoint_comp, thetaPresheafPoint_mul, mul_comm])
  naturality T T' f := by
    ext a
    -- The composites are evaluated by definition, as in `unitsToThetaPresheaf`.
    exact (thetaKernelPoint_thetaRestrict f.unop a).trans
      (yonedaGrpObj_map_hom_apply L.mumfordKernel f _).symm

/-- The projection to `K(L)` followed by the inclusion of `K(L)` in `G` is the projection to
`G`. -/
@[simp]
theorem thetaPresheafToKernel_app_comp_mumfordKernelι {T : (Over S)ᵒᵖ}
    (a : thetaGroup (thetaModule L.obj T.unop)) :
    ((thetaPresheafToKernel L).app T).hom a ≫ L.mumfordKernelι = thetaPresheafPoint a :=
  -- The components of `thetaPresheafToKernel L` are `thetaKernelPoint` by definition.
  thetaKernelPoint_comp a

/-- An element of the theta group is sent to the point `y` of `K(L)` exactly when its point in `G`
is that of `y`. -/
theorem thetaPresheafToKernel_app_eq_iff {T : (Over S)ᵒᵖ}
    {a : thetaGroup (thetaModule L.obj T.unop)} {y : T.unop ⟶ L.mumfordKernel} :
    ((thetaPresheafToKernel L).app T).hom a = y ↔
      thetaPresheafPoint a = y ≫ L.mumfordKernelι := by
  rw [← thetaPresheafToKernel_app_comp_mumfordKernelι]
  -- A section of `yonedaGrpObj L.mumfordKernel` over `T` is a morphism from `T.unop` by definition.
  exact (cancel_mono L.mumfordKernelι).symm

/-- The projection to `K(L)` sends the scalars to the unit point. -/
@[simp]
theorem thetaPresheafToKernel_app_unitsToThetaGroup {T : Over S} (u : Γ(T.left, ⊤)ˣ) :
    ((thetaPresheafToKernel L).app (op T)).hom (unitsToThetaGroup (thetaModule L.obj T) u) =
      (1 : T ⟶ L.mumfordKernel) := by
  rw [thetaPresheafToKernel_app_eq_iff, thetaPresheafPoint_unitsToThetaGroup, MonObj.one_comp]

/-- The projection to `K(L)` is compatible with restriction. -/
@[simp]
theorem thetaPresheafToKernel_app_thetaRestrict {T T' : Over S} (f : T' ⟶ T)
    (a : thetaGroup (thetaModule L.obj T)) :
    ((thetaPresheafToKernel L).app (op T')).hom (thetaRestrict L.obj f a) =
      f ≫ ((thetaPresheafToKernel L).app (op T)).hom a :=
  -- The components of `thetaPresheafToKernel L` are `thetaKernelPoint` by definition.
  thetaKernelPoint_thetaRestrict f a

/-- **Exactness of `1 → 𝔾_m → G(L) → K(L)`** in the middle, over every `S`-scheme. -/
theorem range_unitsToThetaPresheaf_app_eq_ker_thetaPresheafToKernel (T : (Over S)ᵒᵖ) :
    ((unitsToThetaPresheaf L.obj).app T).hom.range =
      ((thetaPresheafToKernel L).app T).hom.ker := by
  have := isCommMonObj_of_isProper_of_flat_of_isLocallyNoetherian G
  have hT : IsIso ((Over.pullback T.unop.hom).obj G).hom.appTop :=
    Scheme.Hom.isIso_app_of_isPullback_of_geometricallyReduced_of_geometricallyConnected
      (IsPullback.of_hasPullback G.hom T.unop.hom) ⊤
  rw [range_unitsToThetaPresheaf_app_eq_ker_thetaPresheafToPoints _
    (ConcreteCategory.bijective_of_isIso _).2]
  ext (a : thetaGroup (thetaModule L.obj T.unop))
  have h : ((thetaPresheafToKernel L).app T).hom a = (1 : T.unop ⟶ L.mumfordKernel) ↔
      thetaPresheafPoint a = 1 := by
    rw [thetaPresheafToKernel_app_eq_iff, MonObj.one_comp]
  -- Membership in the two kernels is the vanishing of the two points of `a`, by
  -- `thetaPresheafToPoints_app_apply`.
  exact h.symm

/-- **Points of `K(L)` lift to the theta group locally for the Zariski topology.** A point
`x : T ⟶ K(L)` lifts over the open subschemes of `T` on which the line bundles `x^* L` and `1^* L`
are isomorphic, and these cover `T`. -/
theorem isLocallySurjective_thetaPresheafToKernel :
    Presheaf.IsLocallySurjective (Scheme.zariskiTopology.over S) (thetaPresheafToKernel L) where
  imageSieve_mem {T} y := by
    let p : T ⟶ G := y ≫ L.mumfordKernelι
    have hp : p ∈ LineBundleClass.pairingKernel (.mk L) T :=
      LineBundleClass.exists_comp_pairingKernelScheme_arrow_iff.1 ⟨y, rfl⟩
    -- Cover `T` by opens over which `p^* L` and `1^* L` have the same class.
    obtain ⟨D, hD⟩ := LineBundleClass.mk_surjective (LineBundleClass.pullback p.left (.mk L) *
      (LineBundleClass.pullback (1 : T ⟶ G).left (.mk L))⁻¹)
    choose V e hV using Scheme.Modules.exists_mem_trivialization D.obj
    let 𝒰 := T.left.openCoverOfIsOpenCover V
      (top_unique fun t _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨t, hV t⟩)
    rw [GrothendieckTopology.mem_over_iff]
    refine GrothendieckTopology.superset_covering _ ?_ 𝒰.mem_grothendieckTopology
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨t⟩
    rw [Sieve.overEquiv_iff]
    let k : Over.mk ((V t).ι ≫ T.hom) ⟶ T := Over.homMk (V t).ι
    have hd := LineBundleClass.pullback_ι_mk_eq_one (e t)
    simp only [hD, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, mul_inv_eq_one,
      LineBundleClass.pullback_comp] at hd
    have hk : LineBundleClass.pullback (k ≫ p).left (.mk L) =
        LineBundleClass.pullback (1 : _ ⟶ G).left (.mk L) := by
      rw [← MonObj.comp_one k]
      simpa only [Over.comp_left, k, Over.homMk_left] using hd
    obtain ⟨a, ha⟩ :=
      exists_thetaPresheafPoint_eq L (LineBundleClass.comp_mem_pairingKernel hp k) hk
    -- A member of the image sieve is a lift of the restriction `k ≫ y` of `y`.
    exact ⟨a, (thetaPresheafToKernel_app_eq_iff L).2 (ha.trans (Category.assoc _ _ _).symm)⟩

/-! ### The central extension and its commutator pairing -/

variable {J : GrothendieckTopology Scheme.{u}}

/-- **The theta group as a central extension** `1 → 𝔾_m → G(L) → K(L) → 1` of sheaves of groups on
`S`-schemes, for any topology `J` between the Zariski and the fpqc topologies. -/
-- Exposed so that sections of its middle term can be used as elements of the theta groups.
@[expose] noncomputable def thetaExtension (h₁ : Scheme.zariskiTopology ≤ J)
    (h₂ : J ≤ Scheme.fpqcTopology) :
    CentralExtension (J.over S) L.mumfordKernel (Gm S).X (𝟙_ (Over S)) :=
  have := Presheaf.isLocallySurjective_of_le (GrothendieckTopology.over_mono h₁ S) _
    (isLocallySurjective_thetaPresheafToKernel L)
  .ofIsSheaf (thetaPresheaf L.obj)
    (fun E ↦ Presieve.isSheaf_of_le _ (GrothendieckTopology.over_mono h₂ S)
      (isSheaf_thetaPresheaf L.obj E))
    (unitsToThetaPresheaf L.obj) (thetaPresheafToKernel L)
    (unitsToThetaPresheaf_app_injective L.obj)
    (range_unitsToThetaPresheaf_app_eq_ker_thetaPresheafToKernel L)
    (commute_unitsToThetaPresheaf_app L.obj) (𝟙_ (Over S))

section ThetaExtension

variable (h₁ : Scheme.zariskiTopology ≤ J) (h₂ : J ≤ Scheme.fpqcTopology)

/-- The middle term of the extension is the theta group of `L`, on schemes over `S`. -/
@[simp]
theorem thetaExtension_middle :
    (thetaExtension L h₁ h₂).middle = (Over.forget (𝟙_ (Over S))).op ⋙ thetaPresheaf L.obj :=
  rfl

/-- The inclusion of `𝔾_m` in the extension is given by the scalars. -/
@[simp]
theorem thetaExtension_inl_app (V : (Over (𝟙_ (Over S)))ᵒᵖ) :
    (thetaExtension L h₁ h₂).inl.app V = (unitsToThetaPresheaf L.obj).app (op V.unop.left) :=
  rfl

/-- The projection of the extension to `K(L)` is the point map. -/
@[simp]
theorem thetaExtension_rightHom_app (V : (Over (𝟙_ (Over S)))ᵒᵖ) :
    (thetaExtension L h₁ h₂).rightHom.app V = (thetaPresheafToKernel L).app (op V.unop.left) :=
  rfl

end ThetaExtension

/-- **The commutator pairing `e_L : K(L) ⊗ K(L) ⟶ 𝔾_m`** of the theta group of a line bundle `L`.
It sends `(x, y)` to the commutator of local lifts of `x` and `y` to the theta group. -/
noncomputable def thetaPairing : L.mumfordKernel ⊗ L.mumfordKernel ⟶ (Gm S).X :=
  (thetaExtension L Scheme.zariskiTopology_le_fpqcTopology le_rfl).commutatorPairing

/-- **The commutator of two elements of the theta group** is the scalar given by the value of `e_L`
at their images in `K(L)`. -/
theorem commutatorElement_eq_thetaPairing {T : Over S} (a b : thetaGroup (thetaModule L.obj T)) :
    ⁅a, b⁆ = unitsToThetaGroup (thetaModule L.obj T) (Gm.pointsMulEquiv T
      (lift (((thetaPresheafToKernel L).app (op T)).hom a)
        (((thetaPresheafToKernel L).app (op T)).hom b) ≫ thetaPairing L)) :=
  -- `T` is a scheme over the terminal object `𝟙_ (Over S)`, and the components of `thetaExtension`
  -- at it are those of the theta group at `T` (`thetaExtension_inl_app`,
  -- `thetaExtension_rightHom_app`).
  (thetaExtension L Scheme.zariskiTopology_le_fpqcTopology le_rfl).commutatorElement_eq
    (op (Over.mk (toUnit T))) a b

/-- The pairing `e_L` is the only morphism that computes the commutators of the theta group. -/
theorem eq_thetaPairing {e : L.mumfordKernel ⊗ L.mumfordKernel ⟶ (Gm S).X}
    (h : ∀ (T : Over S) (a b : thetaGroup (thetaModule L.obj T)),
      ⁅a, b⁆ = unitsToThetaGroup (thetaModule L.obj T) (Gm.pointsMulEquiv T
        (lift (((thetaPresheafToKernel L).app (op T)).hom a)
          (((thetaPresheafToKernel L).app (op T)).hom b) ≫ e))) : e = thetaPairing L :=
  -- The components of `thetaExtension` unfold as in `commutatorElement_eq_thetaPairing`.
  CentralExtension.eq_commutatorPairing _ fun V a b ↦ h V.unop.left a b

/-- The commutator pairing of the theta group is `e_L` for every topology between the Zariski and
the fpqc topologies. -/
@[simp]
theorem commutatorPairing_thetaExtension [(J.over S).Subcanonical]
    (h₁ : Scheme.zariskiTopology ≤ J) (h₂ : J ≤ Scheme.fpqcTopology) :
    (thetaExtension L h₁ h₂).commutatorPairing = thetaPairing L :=
  -- The components of `thetaExtension` unfold as in `commutatorElement_eq_thetaPairing`.
  eq_thetaPairing L fun T a b ↦
    (thetaExtension L h₁ h₂).commutatorElement_eq (op (Over.mk (toUnit T))) a b

/-- **The commutator pairing `e_L` is strongly alternating**: the theta group is a central extension
with commutator pairing `e_L`. -/
theorem isStronglyAlternating_thetaPairing (h₁ : Scheme.zariskiTopology ≤ J)
    (h₂ : J ≤ Scheme.fpqcTopology) : IsStronglyAlternating (J.over S) (thetaPairing L) := by
  have : (J.over S).Subcanonical := .of_le (GrothendieckTopology.over_mono h₂ S)
  rw [← commutatorPairing_thetaExtension L h₁ h₂]
  exact CentralExtension.isStronglyAlternating_commutatorPairing _

end TauCeti.AlgebraicGeometry
