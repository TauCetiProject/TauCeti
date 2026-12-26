/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.GrassmannianOrbit.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Projective
public import TauCeti.AlgebraicGeometry.Grassmannian.StableLocus.Basic
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Image

/-!
# Orbit closures in Grassmannian schemes

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, let `M` be a representation
of `G`, and let `W` be an `R`-point of the Grassmannian `G(k, M)` of rank-`k` quotients of `M`. The
*orbit closure* of `W` is the scheme-theoretic image of the orbit morphism `G ⟶ G(k, M)`,
`g ↦ g W`. It is projective over `R` when `M` is finitely generated.

Over a base which is not a field the formation of the orbit closure does not commute with base
change in general. It does commute with flat base change
(`TauCeti.Comodule.isPullback_grassmannianOrbitClosureMap`). When `H` is flat over `R`, the orbit
closure over a ring `R'` containing `R` is schematically dense in the orbit closure over `R`
(`TauCeti.Comodule.isSchemeTheoreticallyDominant_grassmannianOrbitClosureMap`). For the fraction
field `R'` of a domain `R` the two statements together say that the orbit closure over `R` is the
schematic closure in `G(k, M)` of the orbit closure over the generic point. When `R` is a domain
whose local rings are valuation rings and `H` is flat over `R`, the orbit closure is flat over `R`.

The base change statements concern an arbitrary representation `M'` of a group `Spec H'` over `R'`
and an arbitrary cartesian square `Spec H' = Spec R' ×[Spec R] Spec H` compatible with the two orbit
morphisms, so that they apply to a group over `R'` which is only isomorphic to the scalar extension
of `G`.

## Main declarations

* `TauCeti.Comodule.grassmannianOrbitClosure`: the orbit closure, with its closed immersion
  `grassmannianOrbitClosureι` into the Grassmannian and its structure morphism
  `grassmannianOrbitClosureToSpec`.
* `TauCeti.Comodule.isProjectiveOver_grassmannianOrbitClosure`: the orbit closure is projective.
* `TauCeti.Comodule.flat_grassmannianOrbitClosureToSpec`: flatness over a domain whose local rings
  are valuation rings, for a flat group.
* `TauCeti.Comodule.grassmannianOrbitClosureMap`: the morphism from the orbit closure over `R'` to
  the orbit closure over `R`. When the group over `R'` is the base change of the group over `R`, it
  is cartesian for `R'` flat over `R`, and schematically dominant for `R → R'` injective and `H`
  flat over `R`.
* `TauCeti.Comodule.isIso_grassmannianOrbitClosureToSpec`: the orbit closure of a fixed point is the
  base.
* `TauCeti.Comodule.schemeStableLocus_le_ker_grassmannianOrbitMap`: if `W` is stable under an
  endomorphism of the representation, then the orbit morphism factors through the locus of stable
  submodules.

## References

* A. Grothendieck, *Éléments de géométrie algébrique* IV₂, §2.8.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Module.Grassmannian WithConv Limits
open TensorProduct

namespace TauCeti.Comodule

variable {R H M : Type u} {k : ℕ} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommGroup M]
  [Module R M] [Comodule R H M]

variable (H) in
/-- The closure of the orbit of `W` in the Grassmannian scheme of `M`: the scheme-theoretic image of
the orbit morphism `Spec H ⟶ G(k, M)`. -/
noncomputable abbrev grassmannianOrbitClosure (W : G(k, M; R)) : Scheme.{u} :=
  (grassmannianOrbitMap H W).image

variable (H) in
/-- The closed immersion of the orbit closure into the Grassmannian scheme. -/
noncomputable abbrev grassmannianOrbitClosureι (W : G(k, M; R)) :
    grassmannianOrbitClosure H W ⟶ scheme R M k :=
  (grassmannianOrbitMap H W).imageι

variable (H) in
/-- The structure morphism of the orbit closure. -/
noncomputable abbrev grassmannianOrbitClosureToSpec (W : G(k, M; R)) :
    grassmannianOrbitClosure H W ⟶ Spec (.of R) :=
  grassmannianOrbitClosureι H W ≫ toSpec R M k

/-- The ideal sheaf of the orbit closure is the kernel of the orbit morphism. -/
theorem ker_grassmannianOrbitClosureι (W : G(k, M; R)) :
    (grassmannianOrbitClosureι H W).ker = (grassmannianOrbitMap H W).ker :=
  Scheme.IdealSheafData.ker_subschemeι _

/-- The orbit closure in the Grassmannian of a finitely generated module is projective over `R`. -/
theorem isProjectiveOver_grassmannianOrbitClosure [Module.Finite R M] (W : G(k, M; R)) :
    (Over.mk (grassmannianOrbitClosureToSpec H W)).left.IsProjectiveOver R := by
  let i : (Over.mk (grassmannianOrbitClosureToSpec H W)).left ⟶ scheme R M k :=
    grassmannianOrbitClosureι H W
  have : i.IsOver (Spec (.of R)) := ⟨by
    -- both sides are the composite defining `grassmannianOrbitClosureToSpec`
    rw [over_scheme]; rfl⟩
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (grassmannianOrbitClosureι H W))
  exact .of_isClosedImmersion R i

section BaseChange

variable {R' H' M' : Type u} [CommRing R'] [Algebra R R'] [CommRing H'] [HopfAlgebra R' H']
  [AddCommGroup M'] [Module R' M'] [Comodule R' H' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f) {W : G(k, M; R)} {W' : G(k, M'; R')}
  {p : Spec (.of H') ⟶ Spec (.of H)}
  (h : grassmannianOrbitMap H' W' ≫ hf.grassmannianSchemeHom k = p ≫ grassmannianOrbitMap H W)

include h in
/-- The orbit closure of `W'` maps into the orbit closure of `W`, on the level of ideal sheaves. -/
private theorem ker_grassmannianOrbitClosureι_le_ker_comp :
    (grassmannianOrbitClosureι H W).ker ≤
      (grassmannianOrbitClosureι H' W' ≫ hf.grassmannianSchemeHom k).ker := by
  rw [Scheme.Hom.ker_imageι_comp, h, ker_grassmannianOrbitClosureι]
  exact Scheme.Hom.le_ker_comp _ _

/-- **Functoriality of orbit closures in the base.** Let `f : M → M'` exhibit `M'` as the base
change of `M` to `R'`, and let `p` be a morphism from a group over `R'` acting on `M'` to a group
over `R` acting on `M` that is compatible with the orbit morphisms of `W'` and `W`. The morphism
`G(k, M') ⟶ G(k, M)` restricts to a morphism from the orbit closure of `W'` to that of `W`. -/
noncomputable def grassmannianOrbitClosureMap :
    grassmannianOrbitClosure H' W' ⟶ grassmannianOrbitClosure H W :=
  IsClosedImmersion.lift (grassmannianOrbitClosureι H W)
    (grassmannianOrbitClosureι H' W' ≫ hf.grassmannianSchemeHom k)
    (ker_grassmannianOrbitClosureι_le_ker_comp hf h)

/-- `grassmannianOrbitClosureMap` is the restriction of the morphism of Grassmannian schemes. -/
@[reassoc (attr := simp)]
theorem grassmannianOrbitClosureMap_comp_ι :
    grassmannianOrbitClosureMap hf h ≫ grassmannianOrbitClosureι H W =
      grassmannianOrbitClosureι H' W' ≫ hf.grassmannianSchemeHom k :=
  IsClosedImmersion.lift_fac _ _ _

/-- `grassmannianOrbitClosureMap` is compatible with the morphisms from the groups to the orbit
closures. -/
@[reassoc (attr := simp)]
theorem toImage_comp_grassmannianOrbitClosureMap :
    (grassmannianOrbitMap H' W').toImage ≫ grassmannianOrbitClosureMap hf h =
      p ≫ (grassmannianOrbitMap H W).toImage := by
  rw [← cancel_mono (grassmannianOrbitClosureι H W), Category.assoc, Category.assoc,
    grassmannianOrbitClosureMap_comp_ι, Scheme.Hom.toImage_imageι,
    Scheme.Hom.toImage_imageι_assoc, h]

variable (hp : IsPullback p (Spec.map (CommRingCat.ofHom (algebraMap R' H')))
  (Spec.map (CommRingCat.ofHom (algebraMap R H))) (Spec.map (CommRingCat.ofHom (algebraMap R R'))))

include h hp in
/-- If the group over `R'` is the base change of the group over `R`, then the orbit morphism over
`R'` is the base change of the orbit morphism over `R`. -/
theorem isPullback_grassmannianOrbitMap :
    IsPullback p (grassmannianOrbitMap H' W') (grassmannianOrbitMap H W)
      (hf.grassmannianSchemeHom k) := by
  refine .of_bot ?_ h.symm (hf.isPullback_grassmannianSchemeHom k)
  rwa [grassmannianOrbitMap_toSpec, grassmannianOrbitMap_toSpec]

include hp in
/-- **Orbit closures commute with flat base change.** If `R'` is flat over `R` and the group over
`R'` is the base change of the group over `R`, then the orbit closure of `W'` is the preimage of the
orbit closure of `W` under the projection `G(k, M') ⟶ G(k, M)`. -/
theorem isPullback_grassmannianOrbitClosureMap [Module.Flat R R'] :
    IsPullback (grassmannianOrbitClosureMap hf h) (grassmannianOrbitClosureι H' W')
      (grassmannianOrbitClosureι H W) (hf.grassmannianSchemeHom k) := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 ‹_›)
  have : Flat (hf.grassmannianSchemeHom k) :=
    MorphismProperty.of_isPullback (hf.isPullback_grassmannianSchemeHom k).flip this
  -- The two closed immersions into `G(k, M')` have the same ideal sheaf.
  have hker : ((grassmannianOrbitMap H W).ker.comap (hf.grassmannianSchemeHom k)).subschemeι.ker =
      (grassmannianOrbitClosureι H' W').ker := by
    rw [ker_grassmannianOrbitClosureι, Scheme.IdealSheafData.ker_subschemeι]
    exact ((grassmannianOrbitMap H W).ker_eq_comap_of_isPullback_of_flat
      (isPullback_grassmannianOrbitMap hf h hp)).symm
  have := IsClosedImmersion.isIso_lift _ _ hker
  refine ((grassmannianOrbitMap H W).ker.isPullback_comap_subschemeι
    (hf.grassmannianSchemeHom k)).flip.of_iso (asIso (IsClosedImmersion.lift _ _ hker.le)).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp]
    rw [← cancel_mono (grassmannianOrbitClosureι H W), Category.assoc,
      grassmannianOrbitClosureMap_comp_ι]
    -- `grassmannianOrbitClosureι` is by definition the closed immersion of the kernel subscheme
    refine (congrArg _ (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _)).trans ?_
    rw [IsClosedImmersion.lift_fac_assoc]
  · simp

include hp in
/-- **Density of orbit closures.** Suppose that `R → R'` is injective, the group over `R` is flat,
and the group over `R'` is its base change. Then the morphism from the orbit closure of `W'` to that
of `W` is schematically dominant. For the fraction field `R'` of a domain `R`, this says that the
generic fibre of the orbit closure is schematically dense. -/
theorem isSchemeTheoreticallyDominant_grassmannianOrbitClosureMap [FaithfulSMul R R']
    [Module.Flat R H] : IsSchemeTheoreticallyDominant (grassmannianOrbitClosureMap hf h) := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R H))) :=
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 ‹_›)
  have : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    (AlgebraicGeometry.isSchemeTheoreticallyDominant_SpecMap_iff _).2
      (FaithfulSMul.algebraMap_injective R R')
  have : IsSchemeTheoreticallyDominant p := .of_isPullback hp.flip
  have : IsSchemeTheoreticallyDominant
      ((grassmannianOrbitMap H' W').toImage ≫ grassmannianOrbitClosureMap hf h) := by
    rw [toImage_comp_grassmannianOrbitClosureMap]
    infer_instance
  exact .of_comp (grassmannianOrbitMap H' W').toImage _

end BaseChange

/-- The orbit closure of `W` is flat over a domain `R` whose local rings are valuation rings, for
instance a Dedekind domain, when the group is flat over `R`. -/
theorem flat_grassmannianOrbitClosureToSpec [IsDomain R]
    (hR : ∀ s : Spec (.of R), ValuationRing ((Spec (.of R)).presheaf.stalk s))
    [Module.Flat R H] (W : G(k, M; R)) : Flat (grassmannianOrbitClosureToSpec H W) := by
  let K := (Spec (.of R)).functionField
  have : FaithfulSMul R K := inferInstanceAs (FaithfulSMul R (Spec (.of R)).functionField)
  let j : Spec (.of (K ⊗[R] H)) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : H →ₐ[R] K ⊗[R] H).toRingHom)
  have : IsSchemeTheoreticallyDominant j :=
    (AlgebraicGeometry.isSchemeTheoreticallyDominant_SpecMap_iff _).2
      (Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective R K))
  -- The generic point of `Spec R` is the spectrum of the function field.
  have hK : (Spec (.of R)).fromSpecStalk (genericPoint _) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [Spec.fromSpecStalk_eq]
    -- the algebra structure on the function field is the germ map from the global sections
    rfl
  have hcomp : (Algebra.TensorProduct.includeRight : H →ₐ[R] K ⊗[R] H).toRingHom.comp
      (algebraMap R H) = (algebraMap K (K ⊗[R] H)).comp (algebraMap R K) :=
    (Algebra.TensorProduct.includeRight : H →ₐ[R] K ⊗[R] H).comp_algebraMap.trans
      (IsScalarTower.algebraMap_eq R K (K ⊗[R] H))
  have h : Flat ((j ≫ grassmannianOrbitMap H W).ker.subschemeι ≫ toSpec R M k) :=
    Scheme.Hom.flat_imageι_comp_of_valuationRing (p := toSpec R M k) hR
    (j ≫ grassmannianOrbitMap H W)
    (Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[R] H)))) (by
      rw [Category.assoc, grassmannianOrbitMap_toSpec, hK]
      exact (Spec.map_comp _ _).symm.trans
        ((congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) hcomp).trans (Spec.map_comp _ _)))
  -- Since `H` embeds into `K ⊗[R] H`, the two orbit morphisms have the same ideal sheaf.
  rwa [j.ker_comp_of_isSchemeTheoreticallyDominant] at h

/-- If `W` is fixed by the group, that is, the universal point of `Spec H` maps `W` into
`H ⊗[R] W`, then the orbit closure of `W` is the base `Spec R`. -/
theorem isIso_grassmannianOrbitClosureToSpec (W : G(k, M; R))
    (hW : ∀ m ∈ W.toSubmodule,
      endOfPoint M (AlgHom.id R H) (1 ⊗ₜ m) ∈ W.toSubmodule.baseChange H) :
    IsIso (grassmannianOrbitClosureToSpec H W) := by
  let σ : Spec (.of R) ⟶ scheme R M k := toSchemeHom (W.baseChange R)
  have hσ : σ ≫ toSpec R M k = 𝟙 _ := by
    rw [toSchemeHom_toSpec, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have hσc : IsClosedImmersion σ := by
    have : IsClosedImmersion (σ ≫ toSpec R M k) := hσ ▸ inferInstance
    exact .of_comp σ (toSpec R M k)
  let j : Spec (.of H) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R H))
  have hj : j ≫ σ = grassmannianOrbitMap H W := by
    have h : grassmannianOrbitPoint W (toConv (AlgHom.id R H)) = W.baseChange H :=
      (grassmannianOrbitPoint_eq_iff W _ _).2 (by simpa using hW)
    rw [grassmannianOrbitMap_eq_toSchemeHom, h, ← map_baseChange (Algebra.ofId R H),
      toSchemeHom_map]
    -- the underlying ring homomorphism of `Algebra.ofId R H` is `algebraMap R H`
    rfl
  have : IsSchemeTheoreticallyDominant j :=
    (AlgebraicGeometry.isSchemeTheoreticallyDominant_SpecMap_iff _).2
      (Bialgebra.algebraMap_injective H)
  have hker : (grassmannianOrbitClosureι H W).ker = σ.ker := by
    rw [ker_grassmannianOrbitClosureι, ← hj, j.ker_comp_of_isSchemeTheoreticallyDominant]
  have := IsClosedImmersion.isIso_lift _ _ hker
  have h : IsClosedImmersion.lift _ _ hker.le ≫ grassmannianOrbitClosureToSpec H W = 𝟙 _ := by
    rw [IsClosedImmersion.lift_fac_assoc, hσ]
  have : IsIso (IsClosedImmersion.lift _ _ hker.le ≫ grassmannianOrbitClosureToSpec H W) :=
    h ▸ inferInstance
  exact IsIso.of_isIso_comp_left (IsClosedImmersion.lift _ _ hker.le) _

/-- If `W` is stable under an endomorphism `t` of the representation `M`, then the orbit morphism of
`W` factors through the closed subscheme of `t`-stable submodules: the ideal sheaf of that
subscheme is contained in the kernel of the orbit morphism. -/
theorem schemeStableLocus_le_ker_grassmannianOrbitMap (W : G(k, M; R)) (t : Hom R H M M)
    (hW : W.toSubmodule ∈ Module.End.invtSubmodule t.toLinearMap) :
    schemeStableLocus k t.toLinearMap ≤ (grassmannianOrbitMap H W).ker := by
  rw [grassmannianOrbitMap_eq_toSchemeHom, schemeStableLocus_le_ker_toSchemeHom_iff]
  exact grassmannianOrbitPoint_mem_invtSubmodule t hW _

end TauCeti.Comodule
