/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Singular.Cylinder
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# The relative cohomology of a cylinder modulo its ends

For a topological space `X`, the cylinder pair `(X × I, X × ∂I)`, where `∂I = {0, 1}`, has
relative singular cohomology `Hⁿ⁺¹(X × I, X × ∂I) ≅ Hⁿ(X)`, naturally in `X`, and
`H⁰(X × I, X × ∂I) = 0`. This is the cohomology version of
`TauCeti.singularHomologyCylinderBoundaryPairIso`, for any object `R` of chain coefficients and any
object `M` of value coefficients.

The isomorphism is characterized by the connecting morphism of the pair: followed by
`Hⁿ⁺¹(X × I, X × ∂I) ≅ Hⁿ(X)`, the connecting morphism `δ : Hⁿ(X × ∂I) ⟶ Hⁿ⁺¹(X × I, X × ∂I)` is the
difference `ι₁^* - ι₀^*` of the restrictions to the two ends
(`TauCeti.singularCohomologyδ_comp_singularCohomologyCylinderBoundaryPairIso_hom`). In particular
`δ z = 0` exactly when `z` restricts to the same class on both ends
(`TauCeti.singularCohomologyδ_cylinderBoundaryPair_eq_zero_iff`).

For the proof, consider the exact sequence of the pair. By additivity `Hⁿ(X × ∂I)` is the product of
two copies of `Hⁿ(X)`, and by homotopy invariance the projection identifies `Hⁿ(X)` with
`Hⁿ(X × I)`, so restriction from `X × I` to `X × ∂I` is the diagonal: a split monomorphism with
cokernel `ι₁^* - ι₀^*`. Hence `δ` is a cokernel of it as well.

## Main declarations

* `TauCeti.singularCohomologyCylinderBoundaryPairIso`: `Hⁿ⁺¹(X × I, X × ∂I) ≅ Hⁿ(X)`, natural in `X`
  (`TauCeti.singularCohomologyCylinderBoundaryPairIso_hom_naturality`).
* `TauCeti.singularCohomologyδ_comp_singularCohomologyCylinderBoundaryPairIso_hom`: the connecting
  morphism of the pair is the difference of the restrictions to the two ends.
* `TauCeti.singularCohomologyδ_cylinderBoundaryPair_eq_zero_iff`: a class on the two ends has zero
  image under the connecting morphism exactly when its restrictions to the ends agree.
* `TauCeti.isZero_singularCohomology_cylinderBoundaryPair_zero`: `H⁰(X × I, X × ∂I) = 0`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.1: the long exact
  sequence of a pair, homotopy invariance and additivity in singular cohomology.
-/

public section

noncomputable section

open CategoryTheory Limits Topology unitInterval

universe w v u

namespace TauCeti

variable (X : TopCat.{w})

/-- The inclusions of the two ends, as a map from the disjoint union of two copies of `X`. -/
private def cylinderEnds : TopCat.of (Σ _ : ULift.{w} Bool, X) ⟶ (cylinderBoundaryPair X).snd :=
  TopCat.ofHom ⟨fun p ↦ ⟨(p.2, bif p.1.down then 1 else 0),
      (mem_cylinderBoundary X).2 (by rcases p with ⟨⟨_ | _⟩, _⟩ <;> simp)⟩,
    continuous_sigma fun _ ↦ by fun_prop⟩

private lemma cylinderEnds_apply (b : ULift.{w} Bool) (x : X) :
    (cylinderEnds X ⟨b, x⟩).val = (x, bif b.down then 1 else 0) := rfl

private lemma sigmaι_cylinderEnds (b : ULift.{w} Bool) :
    TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ X) b ≫ cylinderEnds X =
      bif b.down then cylinderBoundaryι₁ X else cylinderBoundaryι₀ X := by
  ext x
  refine Subtype.ext ?_
  rw [TopCat.comp_app]
  -- By definition, the inclusion of the summand `b` sends `x` to `⟨b, x⟩`.
  refine (cylinderEnds_apply X b x).trans ?_
  rcases b with ⟨_ | _⟩
  · simp only [Bool.cond_false, cylinderBoundaryι₀_apply]
  · simp only [Bool.cond_true, cylinderBoundaryι₁_apply]

private instance : IsIso (cylinderEnds X) := by
  refine TopCat.isIso_of_bijective_of_isOpenMap _ ⟨?_, ?_⟩ (isOpenMap_sigma.2 fun b U hU ↦ ?_)
  · rintro ⟨⟨_ | _⟩, x⟩ ⟨⟨_ | _⟩, y⟩ h <;> simp_all [cylinderEnds]
  · rintro ⟨⟨x, t⟩, ht⟩
    obtain rfl | rfl := (mem_cylinderBoundary X).1 ht
    exacts [⟨⟨⟨false⟩, x⟩, rfl⟩, ⟨⟨⟨true⟩, x⟩, rfl⟩]
  · -- The end `b` is the part of `X × ∂I` off the other end.
    have h : IsOpen {p : (cylinderBoundaryPair X).snd |
        p.val.1 ∈ U ∧ p.val.2 ≠ bif b.down then 0 else 1} :=
      (hU.preimage (by fun_prop)).inter (isOpen_ne_fun (by fun_prop) (by fun_prop))
    convert h using 1
    ext ⟨⟨x, t⟩, ht⟩
    rcases b with ⟨_ | _⟩ <;> obtain rfl | rfl := (mem_cylinderBoundary X).1 ht <;>
      simp [cylinderEnds]

section Cohomology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **Additivity for the two ends**: maps into the cohomology of `X × ∂I` are determined by their
composites with the restrictions to the two ends. -/
private lemma hom_ext_singularCohomology_cylinderBoundary {n : ℕ} {Z : ModuleCat.{v} k}
    {f g : Z ⟶ (cylinderBoundaryPair X).snd.singularCohomology R k M n}
    (h₀ : f ≫ TopCat.singularCohomologyMap (cylinderBoundaryι₀ X) n =
      g ≫ TopCat.singularCohomologyMap (cylinderBoundaryι₀ X) n)
    (h₁ : f ≫ TopCat.singularCohomologyMap (cylinderBoundaryι₁ X) n =
      g ≫ TopCat.singularCohomologyMap (cylinderBoundaryι₁ X) n) : f = g := by
  rw [← cancel_mono (TopCat.singularCohomologyMap (cylinderEnds X) n)]
  refine Fan.IsLimit.hom_ext (isLimitFanSingularCohomology (fun _ : ULift.{w} Bool ↦ X) C R k M n)
    _ _ fun b ↦ ?_
  rw [fan_mk_proj, Category.assoc, Category.assoc, ← TopCat.singularCohomologyMap_comp,
    sigmaι_cylinderEnds]
  rcases b with ⟨_ | _⟩
  exacts [h₀, h₁]

/-- The extension of a class on `X` by zero from the top end to `X × ∂I`. -/
private def extendByZero (n : ℕ) :
    X.singularCohomology R k M n ⟶ (cylinderBoundaryPair X).snd.singularCohomology R k M n :=
  Fan.IsLimit.lift (isLimitFanSingularCohomology (fun _ : ULift.{w} Bool ↦ X) C R k M n)
      (fun b ↦ bif b.down then 𝟙 _ else 0) ≫
    inv (TopCat.singularCohomologyMap (cylinderEnds X) n)

private lemma extendByZero_comp (n : ℕ) (b : ULift.{w} Bool) :
    extendByZero X R k M n ≫ TopCat.singularCohomologyMap
        (bif b.down then cylinderBoundaryι₁ X else cylinderBoundaryι₀ X) n =
      bif b.down then 𝟙 _ else 0 := by
  rw [extendByZero, ← sigmaι_cylinderEnds, TopCat.singularCohomologyMap_comp, Category.assoc,
    IsIso.inv_hom_id_assoc]
  exact Fan.IsLimit.fac _ _ b

private lemma extendByZero_comp_ι₀ (n : ℕ) :
    extendByZero X R k M n ≫ TopCat.singularCohomologyMap (cylinderBoundaryι₀ X) n = 0 :=
  extendByZero_comp X R k M n ⟨false⟩

private lemma extendByZero_comp_ι₁ (n : ℕ) :
    extendByZero X R k M n ≫ TopCat.singularCohomologyMap (cylinderBoundaryι₁ X) n = 𝟙 _ :=
  extendByZero_comp X R k M n ⟨true⟩

/-- Pulling a class back along the projection and restricting it to the bottom end gives it back. -/
@[reassoc]
private lemma cylinderProj_comp_restriction_comp_ι₀ (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (cylinderProj X) n ≫
      TopCat.singularCohomologyMap (cylinderBoundaryPair X).map n ≫
        TopCat.singularCohomologyMap (cylinderBoundaryι₀ X) n = 𝟙 _ := by
  rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp, Category.assoc,
    cylinderBoundaryι₀_comp_map_comp_cylinderProj, TopCat.singularCohomologyMap_id]

/-- Pulling a class back along the projection and restricting it to the top end gives it back. -/
@[reassoc]
private lemma cylinderProj_comp_restriction_comp_ι₁ (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (cylinderProj X) n ≫
      TopCat.singularCohomologyMap (cylinderBoundaryPair X).map n ≫
        TopCat.singularCohomologyMap (cylinderBoundaryι₁ X) n = 𝟙 _ := by
  rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp, Category.assoc,
    cylinderBoundaryι₁_comp_map_comp_cylinderProj, TopCat.singularCohomologyMap_id]

/-- The projection of the cylinder is a homotopy equivalence, so it induces isomorphisms on
cohomology. -/
private instance isIso_singularCohomologyMap_cylinderProj (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (cylinderProj X) n) := by
  have h : cylinderProj X =
      TopCat.ofHom (ContinuousMap.HomotopyEquiv.prodIcc (X := X) (0 : I)).symm.toFun := by
    ext p
    exact (cylinderProj_apply X p).trans
      (ContinuousMap.HomotopyEquiv.prodIcc_symm_apply (0 : I) p).symm
  rw [h]
  exact (ContinuousMap.HomotopyEquiv.prodIcc (X := X) (0 : I)).symm.isIso_singularCohomologyMap
    R k M n

/-- The difference `ι₁^* - ι₀^*` of the restrictions to the two ends. -/
private abbrev cylinderEndDifference (n : ℕ) :
    (cylinderBoundaryPair X).snd.singularCohomology R k M n ⟶ X.singularCohomology R k M n :=
  TopCat.singularCohomologyMap (cylinderBoundaryι₁ X) n -
    TopCat.singularCohomologyMap (cylinderBoundaryι₀ X) n

private lemma singularCohomologyMap_comp_cylinderEndDifference (n : ℕ) :
    TopCat.singularCohomologyMap (cylinderBoundaryPair X).map n ≫ cylinderEndDifference X R k M n =
      0 := by
  rw [← cancel_epi (TopCat.singularCohomologyMap (cylinderProj X) n), Preadditive.comp_sub,
    Preadditive.comp_sub, cylinderProj_comp_restriction_comp_ι₀,
    cylinderProj_comp_restriction_comp_ι₁, sub_self, comp_zero]

/-- **The restriction of cohomology from a cylinder to its ends is a split monomorphism with
cokernel `ι₁^* - ι₀^*`.** A retraction is `ι₀^*`, read on the cylinder, and a section of
`ι₁^* - ι₀^*` is the extension by zero from the top end. -/
private def cylinderRestrictionSplitting (n : ℕ) :
    (ShortComplex.mk (TopCat.singularCohomologyMap (cylinderBoundaryPair X).map n)
      (cylinderEndDifference X R k M n)
      (singularCohomologyMap_comp_cylinderEndDifference X R k M n)).Splitting where
  r := TopCat.singularCohomologyMap (cylinderBoundaryι₀ X) n ≫
    TopCat.singularCohomologyMap (cylinderProj X) n
  s := extendByZero X R k M n
  f_r := by
    rw [← cancel_epi (TopCat.singularCohomologyMap (cylinderProj X) n),
      cylinderProj_comp_restriction_comp_ι₀_assoc, Category.comp_id]
  s_g := by
    rw [Preadditive.comp_sub, extendByZero_comp_ι₀, extendByZero_comp_ι₁, sub_zero]
  id := by
    refine hom_ext_singularCohomology_cylinderBoundary X R k M ?_ ?_
    · simp only [Preadditive.add_comp, Category.assoc, cylinderProj_comp_restriction_comp_ι₀,
        extendByZero_comp_ι₀, comp_zero, add_zero, Category.comp_id, Category.id_comp]
    · simp only [Preadditive.add_comp, Category.assoc, cylinderProj_comp_restriction_comp_ι₁,
        extendByZero_comp_ι₁, Category.comp_id, Category.id_comp, add_sub_cancel]

/-- Restriction from the cylinder to its two ends is injective on cohomology. -/
private instance mono_singularCohomologyMap_cylinderBoundaryPair_map (n : ℕ) :
    Mono (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (cylinderBoundaryPair X).map n) :=
  (cylinderRestrictionSplitting X R k M n).mono_f

/-- **The cohomology of a cylinder modulo its ends vanishes in degree zero**:
`H⁰(X × I, X × ∂I) = 0`. -/
theorem isZero_singularCohomology_cylinderBoundaryPair_zero :
    IsZero ((cylinderBoundaryPair X).singularCohomology R k M 0) := by
  rw [IsZero.iff_id_eq_zero, ← cancel_mono ((cylinderBoundaryPair X).singularCohomologyπ R k M 0),
    ← cancel_mono (TopCat.singularCohomologyMap (cylinderBoundaryPair X).map 0), Category.assoc,
    TopPair.singularCohomologyπ_comp_singularCohomologyMap, comp_zero, zero_comp, zero_comp]

/-- The connecting morphism `Hⁿ(X × ∂I) ⟶ Hⁿ⁺¹(X × I, X × ∂I)` of the cylinder pair is an
epimorphism. -/
instance epi_singularCohomologyδ_cylinderBoundaryPair (n : ℕ) :
    Epi ((cylinderBoundaryPair X).singularCohomologyδ R k M n (n + 1)) := by
  refine ((cylinderBoundaryPair X).singularCohomology_exact_relative R k M n (n + 1)).epi_f ?_
  rw [← cancel_mono (TopCat.singularCohomologyMap (cylinderBoundaryPair X).map (n + 1))]
  exact ((cylinderBoundaryPair X).singularCohomologyπ_comp_singularCohomologyMap R k M _).trans
    zero_comp.symm

/-- **The cohomology of a cylinder modulo its ends**: `Hⁿ⁺¹(X × I, X × ∂I) ≅ Hⁿ(X)`. Both sides are
the cokernel of restriction `Hⁿ(X × I) ⟶ Hⁿ(X × ∂I)`, through the connecting morphism of the pair
and through the difference of the restrictions to the two ends. -/
def singularCohomologyCylinderBoundaryPairIso (n : ℕ) :
    (cylinderBoundaryPair X).singularCohomology R k M (n + 1) ≅ X.singularCohomology R k M n :=
  (((cylinderBoundaryPair X).singularCohomology_exact_subspace R k M n
    (n + 1)).gIsCokernel).coconePointUniqueUpToIso
      (cylinderRestrictionSplitting X R k M n).gIsCokernel

/-- **The connecting morphism of the cylinder pair.** Followed by `Hⁿ⁺¹(X × I, X × ∂I) ≅ Hⁿ(X)`, the
connecting morphism from `Hⁿ(X × ∂I)` is the difference of the restrictions to the top and bottom
ends. -/
@[reassoc]
theorem singularCohomologyδ_comp_singularCohomologyCylinderBoundaryPairIso_hom (n : ℕ) :
    (cylinderBoundaryPair X).singularCohomologyδ R k M n (n + 1) ≫
        (singularCohomologyCylinderBoundaryPairIso X R k M n).hom =
      TopCat.singularCohomologyMap (cylinderBoundaryι₁ X) n -
        TopCat.singularCohomologyMap (cylinderBoundaryι₀ X) n :=
  ((cylinderBoundaryPair X).singularCohomology_exact_subspace R k M n
    (n + 1)).gIsCokernel.comp_coconePointUniqueUpToIso_hom
      (cylinderRestrictionSplitting X R k M n).gIsCokernel WalkingParallelPair.one

variable {X R k M} in
/-- A class on the two ends of a cylinder has zero image under the connecting morphism, that is, it
extends over the cylinder, exactly when its restrictions to the two ends agree. -/
theorem singularCohomologyδ_cylinderBoundaryPair_eq_zero_iff {n : ℕ}
    (z : (cylinderBoundaryPair X).snd.singularCohomology R k M n) :
    (cylinderBoundaryPair X).singularCohomologyδ R k M n (n + 1) rfl z = 0 ↔
      TopCat.singularCohomologyMap (cylinderBoundaryι₀ X) n z =
        TopCat.singularCohomologyMap (cylinderBoundaryι₁ X) n z := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (singularCohomologyδ_comp_singularCohomologyCylinderBoundaryPairIso_hom X R k M n)) z
  rw [ModuleCat.hom_comp, ModuleCat.hom_sub, LinearMap.comp_apply, LinearMap.sub_apply] at h
  rw [← map_eq_zero_iff _ ((ModuleCat.mono_iff_injective
    (singularCohomologyCylinderBoundaryPairIso X R k M n).hom).1 inferInstance), h, sub_eq_zero,
    eq_comm]

/-- **Naturality of `Hⁿ⁺¹(X × I, X × ∂I) ≅ Hⁿ(X)`** in maps `g : X ⟶ Y`. -/
@[reassoc]
theorem singularCohomologyCylinderBoundaryPairIso_hom_naturality {X Y : TopCat.{w}} (g : X ⟶ Y)
    (n : ℕ) :
    TopPair.singularCohomologyMap (cylinderBoundaryPairMap g) (n + 1) ≫
        (singularCohomologyCylinderBoundaryPairIso X R k M n).hom =
      (singularCohomologyCylinderBoundaryPairIso Y R k M n).hom ≫
        TopCat.singularCohomologyMap g n := by
  rw [← cancel_epi ((cylinderBoundaryPair Y).singularCohomologyδ R k M n (n + 1) rfl),
    TopPair.singularCohomologyδ_naturality_assoc (cylinderBoundaryPairMap g) n (n + 1) rfl,
    singularCohomologyδ_comp_singularCohomologyCylinderBoundaryPairIso_hom,
    singularCohomologyδ_comp_singularCohomologyCylinderBoundaryPairIso_hom_assoc]
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, ← TopCat.singularCohomologyMap_comp,
    cylinderBoundaryι₀_comp_cylinderBoundaryPairMap,
    cylinderBoundaryι₁_comp_cylinderBoundaryPairMap]

end Cohomology

end TauCeti
