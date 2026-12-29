/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification
public import TauCeti.AlgebraicGeometry.Scheme.Stratification.Dimension
import TauCeti.FieldTheory.IsAlgClosed.ULift
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.OpenImmersion

/-!
# Analytification and open immersions

Let `j : X ⟶ Y` be an open immersion of schemes locally of finite type over `ℂ`, with image `U`.
Its analytification `j^an : X^an ⟶ Y^an` is an open immersion of complex analytic spaces whose image
is the preimage of `U` under the comparison `φ_Y : Y^an ⟶ Y`. So `X^an` is the open subspace of
`Y^an` over `U`: the isomorphism `TauCeti.complexSchemeAnalytification.isoRestrict` commutes with
the inclusions into `Y^an` and with the comparisons, and it is natural in `j`. In particular the
analytification of an open subscheme `U` of `Y` is the open subspace `φ_Y⁻¹(U)` of `Y^an`, as a
ringed space and not only on points.

The proof uses only the universal property. The space `X^an` with the composite `X^an ⟶ X ⟶ Y` is
an analytification of the open subset `U` of `Y`
(`TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.comp_isOpenImmersion`), and so is the open
subspace of `Y^an` over `U` (`TauCeti.ComplexAnalyticSpace.IsAnalytificationOn.restrict`).

For a closed support, the smooth closed filtration pulls back to the analytic space.
The image of each smooth stratum is the difference of consecutive supports, closed
in the open complement of the next support.

## Main definitions

* `TauCeti.LocallyOfFiniteTypeComplexScheme.restrict X U`: the open subscheme `U` of a complex
  scheme `X` locally of finite type, with its inclusion
  `TauCeti.LocallyOfFiniteTypeComplexScheme.ofRestrict X U`.
* `TauCeti.complexSchemeAnalytification.preimageOpens U`: the open subset of `Y^an` over an open
  subset `U` of `Y`.
* `TauCeti.complexSchemeAnalytification.isoRestrict j hU`: for an open immersion `j : X ⟶ Y` with
  image `U`, the isomorphism of `X^an` with the open subspace of `Y^an` over `U`.

* `TauCeti.complexSchemeAnalytification.smoothClosedFiltration`: the analytic filtration.
* `TauCeti.LocallyOfFiniteTypeComplexScheme.smoothStratum` and `smoothStratumι`: the reduced
  smooth stratum over the complex base and its immersion.

## Main results

* `TauCeti.complexSchemeAnalytification.isOpenImmersion_map`: the analytification of an open
  immersion is an open immersion.
* `TauCeti.complexSchemeAnalytification.range_map_base`: its image is the preimage of the image
  of `j`.
* `TauCeti.complexSchemeAnalytification.isPullback_comparison`: `X^an` is the fibre product of
  `Y^an` and `X` over `Y`, in locally ringed spaces.
* `TauCeti.complexSchemeAnalytification.map_comp_isoRestrict_hom`: naturality of `isoRestrict`.
* `TauCeti.complexSchemeAnalytification.exists_mem_range_map_base`: the analytifications of the
  members of an open cover form an open cover.

* `TauCeti.complexSchemeAnalytification.range_map_smoothStratumι` and
  `range_map_smoothStratumι_smoothClosedFiltration`: the analytic image of a stratum.
* `isClosed_preimage_val_range_map_smoothStratumι`: relative closedness in the complement.
* `smoothClosedFiltration_eq_bot_of_topologicalKrullDim_lt` and
  `exists_smoothClosedFiltration_eq_bot`: termination by dimension or Noetherianity.

That the principal open subset of a section `s` pulls back to the principal open subset of the
pullback of `s` is Mathlib's `AlgebraicGeometry.LocallyRingedSpace.preimage_basicOpen`, applied to
the comparison.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII,
  Théorème et définition 1.1 and 1.2.

* [HodgeConjecture, SingularClosedFiltration.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Cycle/Component/SingularClosedFiltration.lean#L285-L323)
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace TauCeti

open ComplexAnalyticSpace

/-! ### Open subschemes -/

namespace LocallyOfFiniteTypeComplexScheme

variable (X : LocallyOfFiniteTypeComplexScheme.{u}) (U : X.obj.left.Opens)

/-- **Open subschemes.** The open subscheme `U` of a complex scheme `X` locally of finite type, as
a complex scheme locally of finite type through `X`.

The body is exposed so that the underlying scheme of `X.restrict U` is definitionally `U`
(`restrict_obj_left`), as the type of its inclusion `ofRestrict` requires. -/
@[expose] def restrict : LocallyOfFiniteTypeComplexScheme.{u} :=
  ⟨Over.mk (U.ι ≫ X.obj.hom), inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.obj.hom))⟩

/-- The underlying scheme of `X.restrict U` is `U`. -/
@[simp]
theorem restrict_obj_left : (X.restrict U).obj.left = U :=
  (rfl)

/-- The structure morphism of `X.restrict U` is the inclusion of `U` followed by the structure
morphism of `X`. -/
@[simp]
theorem restrict_obj_hom : (X.restrict U).obj.hom = U.ι ≫ X.obj.hom :=
  (rfl)

/-- The inclusion of an open subscheme, as a morphism of complex schemes locally of finite type. -/
def ofRestrict : X.restrict U ⟶ X :=
  ObjectProperty.homMk (Over.homMk U.ι rfl)

/-- The underlying morphism of schemes of the inclusion of `U` is `U.ι`. -/
@[simp]
theorem ofRestrict_hom_left : (X.ofRestrict U).hom.left = U.ι :=
  (rfl)

/-- The inclusion of an open subscheme is an open immersion. -/
instance isOpenImmersion_ofRestrict : IsOpenImmersion (X.ofRestrict U).hom.left :=
  inferInstanceAs (IsOpenImmersion U.ι)

/-- The image of the inclusion of `U` is `U`. -/
theorem opensRange_ofRestrict : (X.ofRestrict U).hom.left.opensRange = U :=
  U.opensRange_ι

/-- The forgetful functor to locally ringed spaces over `ℂ` preserves open immersions. -/
instance isOpenImmersion_forgetToLocallyRingedSpace_map
    {X Y : LocallyOfFiniteTypeComplexScheme.{u}} (j : X ⟶ Y) [h : IsOpenImmersion j.hom.left] :
    LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map j).left := by
  rw [forgetToLocallyRingedSpace_map_left]
  exact h

end LocallyOfFiniteTypeComplexScheme

namespace complexSchemeAnalytification

open LocallyOfFiniteTypeComplexScheme (forgetToLocallyRingedSpace)

variable {X Y X' Y' : LocallyOfFiniteTypeComplexScheme.{u}}

/-! ### The open subset of the analytification over an open subset of the scheme -/

/-- The open subset `φ_Y⁻¹(U)` of `Y^an` over an open subset `U` of `Y`. -/
abbrev preimageOpens (U : Y.obj.left.Opens) : Opens (complexSchemeAnalytification.obj Y).obj.left :=
  (Opens.map (comparison Y).left.base).obj U

/-- For `g : Y' ⟶ Y` and open subsets `U'` of `Y'` and `U` of `Y` with `U' ≤ g⁻¹(U)`, the open
subset `φ_{Y'}⁻¹(U')` lies in the preimage of `φ_Y⁻¹(U)` under `g^an`. -/
theorem preimageOpens_le_map_preimageOpens (g : Y' ⟶ Y) {U' : Y'.obj.left.Opens}
    {U : Y.obj.left.Opens} (h : U' ≤ g.hom.left ⁻¹ᵁ U) :
    preimageOpens U' ≤
      (Opens.map (complexSchemeAnalytification.map g).hom.left.base).obj (preimageOpens U) := by
  have hg : (complexSchemeAnalytification.map g).hom.left ≫ (comparison Y).left =
      (comparison Y').left ≫ (forgetToLocallyRingedSpace.map g).left :=
    congrArg (·.left) (map_comp_comparison g)
  intro x hx
  -- Both memberships are about points of `Y`: unfold the preimages, then use naturality of `φ`.
  refine Opens.mem_map.mpr (Opens.mem_map.mpr ?_)
  refine (LocallyRingedSpace.base_mem_iff_of_comp_eq hg (W := (U : Set Y.obj.left))).mpr ?_
  rw [LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply,
    LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace_map_left]
  exact (Scheme.Hom.mem_preimage _).mp (h (Opens.mem_map.mp hx))

/-! ### Analytification of an open immersion -/

variable (j : X ⟶ Y) [IsOpenImmersion j.hom.left]

/-- The composite `X^an ⟶ X ⟶ Y` exhibits `X^an` as the analytification of the image of the open
immersion `X ⟶ Y`. -/
theorem isAnalytificationOn_comparison_comp {U : Y.obj.left.Opens}
    (hU : j.hom.left.opensRange = U) :
    IsAnalytificationOn (comparison X ≫ forgetToLocallyRingedSpace.map j) U := by
  have hj : LocallyRingedSpace.IsOpenImmersion.opensRange (forgetToLocallyRingedSpace.map j).left =
      U := Opens.ext <| by
    rw [LocallyRingedSpace.IsOpenImmersion.coe_opensRange,
      LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace_map_left, ← hU]
    exact (Scheme.Hom.coe_opensRange _).symm
  exact hj ▸ isAnalytificationOn_comparison.comp_isOpenImmersion (forgetToLocallyRingedSpace.map j)

/-- **The analytification of an open immersion is an open immersion.** -/
instance isOpenImmersion_map :
    LocallyRingedSpace.IsOpenImmersion (complexSchemeAnalytification.map j).hom.left :=
  isAnalytificationOn_comparison.isOpenImmersion_of_comp_eq
    (isAnalytificationOn_comparison_comp j rfl) _ (map_comp_comparison j)

/-- The image of the analytification of an open immersion `j` is the preimage of the image of `j`
under the comparison. -/
theorem range_map_base :
    Set.range (complexSchemeAnalytification.map j).hom.left.base =
      (comparison Y).left.base ⁻¹' Set.range j.hom.left :=
  (isAnalytificationOn_comparison.range_eq_preimage_of_comp_eq
    (isAnalytificationOn_comparison_comp j rfl) _ (map_comp_comparison j)).trans
      (congrArg ((comparison Y).left.base ⁻¹' ·) (Scheme.Hom.coe_opensRange j.hom.left))

/-- The image of the analytification of the inclusion of an open subscheme `U` of `Y` is the open
subset of `Y^an` over `U`. -/
theorem range_map_ofRestrict_base (U : Y.obj.left.Opens) :
    Set.range (complexSchemeAnalytification.map (Y.ofRestrict U)).hom.left.base =
      (preimageOpens U : Set (complexSchemeAnalytification.obj Y).obj.left) := by
  have hU : Set.range (Y.ofRestrict U).hom.left = (U : Set Y.obj.left) := by
    rw [LocallyOfFiniteTypeComplexScheme.ofRestrict_hom_left]
    exact U.range_ι
  exact (range_map_base _).trans <| (congrArg ((comparison Y).left.base ⁻¹' ·) hU).trans
    (Opens.map_coe _ _).symm

/-- **Analytification is compatible with open base change.** For an open immersion `j : X ⟶ Y`, the
space `X^an` is the fibre product of `X` and `Y^an` over `Y`, in locally ringed spaces. -/
theorem isPullback_comparison :
    IsPullback (comparison X).left (complexSchemeAnalytification.map j).hom.left
      (forgetToLocallyRingedSpace.map j).left (comparison Y).left :=
  LocallyRingedSpace.IsOpenImmersion.isPullback _ _ _ _
    (congrArg (fun k ↦ k.left) (map_comp_comparison j)) <| by
      rw [LocallyOfFiniteTypeComplexScheme.forgetToLocallyRingedSpace_map_left]
      exact (range_map_base j).ge

/-- **The analytification of an open subscheme is an open subspace.** For an open immersion
`j : X ⟶ Y` with image `U`, the space `X^an` is isomorphic to the open subspace of `Y^an` over `U`.
For an open subscheme `U` of `Y`, take `j` to be `Y.ofRestrict U` and `hU` to be
`Y.opensRange_ofRestrict U`. -/
def isoRestrict {U : Y.obj.left.Opens} (hU : j.hom.left.opensRange = U) :
    complexSchemeAnalytification.obj X ≅
      (complexSchemeAnalytification.obj Y).restrict (preimageOpens U) :=
  (isAnalytificationOn_comparison_comp j hU).uniqueUpToIso
    (isAnalytificationOn_comparison.restrict le_top)

variable {U : Y.obj.left.Opens} (hU : j.hom.left.opensRange = U)

/-- The identification of `X^an` with an open subspace of `Y^an`, followed by the inclusion, is the
analytification of `X ⟶ Y`. -/
@[reassoc (attr := simp)]
theorem isoRestrict_hom_comp_ofRestrict :
    (isoRestrict j hU).hom ≫ (complexSchemeAnalytification.obj Y).ofRestrict (preimageOpens U) =
      complexSchemeAnalytification.map j :=
  isAnalytificationOn_comparison.uniqueUpToIso_restrict_hom_comp_ofRestrict
    (isAnalytificationOn_comparison_comp j hU) le_top _ (map_comp_comparison j)

/-- The inverse of the identification of `X^an` with an open subspace of `Y^an`, followed by the
analytification of `X ⟶ Y`, is the inclusion. -/
@[reassoc (attr := simp)]
theorem isoRestrict_inv_comp_map :
    (isoRestrict j hU).inv ≫ complexSchemeAnalytification.map j =
      (complexSchemeAnalytification.obj Y).ofRestrict (preimageOpens U) := by
  rw [Iso.inv_comp_eq, isoRestrict_hom_comp_ofRestrict]

/-- The identification of `X^an` with an open subspace of `Y^an` commutes with the comparisons. -/
@[reassoc]
theorem isoRestrict_inv_comp_comparison :
    (isoRestrict j hU).inv.hom ≫ comparison X ≫ forgetToLocallyRingedSpace.map j =
      ((complexSchemeAnalytification.obj Y).ofRestrict (preimageOpens U)).hom ≫ comparison Y :=
  IsAnalytificationOn.uniqueUpToIso_inv_comp _ _

/-- **Naturality of the identification with an open subspace.** For a commutative square with open
immersions `j' : X' ⟶ Y'` and `j : X ⟶ Y` with images `U'` and `U`, the identifications of `X'^an`
and `X^an` with open subspaces are compatible with the morphisms induced by `f : X' ⟶ X` and
`g : Y' ⟶ Y`. -/
@[reassoc]
theorem map_comp_isoRestrict_hom (j' : X' ⟶ Y') [IsOpenImmersion j'.hom.left]
    {U' : Y'.obj.left.Opens} (hU' : j'.hom.left.opensRange = U') (f : X' ⟶ X) (g : Y' ⟶ Y)
    (w : f ≫ j = j' ≫ g) (h : U' ≤ g.hom.left ⁻¹ᵁ U) :
    complexSchemeAnalytification.map f ≫ (isoRestrict j hU).hom =
      (isoRestrict j' hU').hom ≫ restrictMap (complexSchemeAnalytification.map g)
        (preimageOpens_le_map_preimageOpens g h) := by
  rw [← cancel_mono ((complexSchemeAnalytification.obj Y).ofRestrict (preimageOpens U))]
  simp [← Functor.map_comp, w]

/-- **Open covers analytify to open covers.** If the images of the open immersions
`j i : V i ⟶ Y` cover `Y`, then the images of their analytifications cover `Y^an`. -/
theorem exists_mem_range_map_base {ι : Type*} {V : ι → LocallyOfFiniteTypeComplexScheme.{u}}
    (j : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (j i).hom.left]
    (hj : ∀ y : Y.obj.left, ∃ i, y ∈ Set.range (j i).hom.left)
    (x : (complexSchemeAnalytification.obj Y).obj.left) :
    ∃ i, x ∈ Set.range (complexSchemeAnalytification.map (j i)).hom.left.base := by
  obtain ⟨i, hi⟩ := hj ((comparison Y).left.base x)
  exact ⟨i, (range_map_base (j i)).ge hi⟩

end complexSchemeAnalytification

/-! ### Smooth strata of a closed support -/

namespace complexSchemeAnalytification

open TopologicalSpace Topology

variable (X : LocallyOfFiniteTypeComplexScheme.{u})

/-- The analytic closed support at step `n` is the inverse image of the algebraic smooth
closed filtration under the comparison with the scheme. -/
def smoothClosedFiltration (S : Closeds X.obj.left) (n : ℕ) :
    Closeds (complexSchemeAnalytification.obj X).obj.left :=
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  (X.obj.hom.smoothClosedFiltration S n).preimage (comparison X).left.base.hom.continuous

/-- The underlying set at each step is the inverse image of the corresponding algebraic set. -/
theorem coe_smoothClosedFiltration (S : Closeds X.obj.left) (n : ℕ) :
    letI : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    (smoothClosedFiltration X S n : Set (complexSchemeAnalytification.obj X).obj.left) =
      (comparison X).left.base ⁻¹' (X.obj.hom.smoothClosedFiltration S n : Set X.obj.left) := by
  rfl

/-- Membership in the analytic filtration is detected by the comparison on points. -/
theorem mem_smoothClosedFiltration_iff (S : Closeds X.obj.left) (n : ℕ)
    (x : (complexSchemeAnalytification.obj X).obj.left) :
    letI : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    x ∈ smoothClosedFiltration X S n ↔
      (comparison X).left.base x ∈ X.obj.hom.smoothClosedFiltration S n := by
  rw [← SetLike.mem_coe, coe_smoothClosedFiltration]
  rfl

/-- The first support consists of the analytic points lying over the given closed set. -/
@[simp] theorem coe_smoothClosedFiltration_zero (S : Closeds X.obj.left) :
    (smoothClosedFiltration X S 0 : Set (complexSchemeAnalytification.obj X).obj.left) =
      (comparison X).left.base ⁻¹' (S : Set X.obj.left) := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  rw [coe_smoothClosedFiltration, Scheme.Hom.smoothClosedFiltration_zero]

/-- The analytic smooth closed filtration of a closed support is decreasing. -/
theorem smoothClosedFiltration_antitone (S : Closeds X.obj.left) :
    Antitone (smoothClosedFiltration X S) := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  intro i j h x hx
  rw [mem_smoothClosedFiltration_iff] at hx ⊢
  exact X.obj.hom.smoothClosedFiltration_antitone S h hx

/-- A dimension bound on the algebraic support gives a termination bound on its analytic
filtration, without a quasi-compactness hypothesis. -/
theorem smoothClosedFiltration_eq_bot_of_topologicalKrullDim_lt
    {S : Closeds X.obj.left} {n : ℕ} (h : topologicalKrullDim (S : Set X.obj.left) < n) :
    smoothClosedFiltration X S n = ⊥ := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  apply SetLike.coe_injective
  rw [coe_smoothClosedFiltration]
  rw [X.obj.hom.smoothClosedFiltration_eq_bot_of_topologicalKrullDim_lt h]
  exact Set.preimage_empty

/-- On a Noetherian scheme the analytic filtration terminates. -/
theorem exists_smoothClosedFiltration_eq_bot [NoetherianSpace X.obj.left]
    (S : Closeds X.obj.left) : ∃ n, smoothClosedFiltration X S n = ⊥ := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  obtain ⟨n, hn⟩ := X.obj.hom.exists_smoothClosedFiltration_eq_bot S
  refine ⟨n, SetLike.coe_injective ?_⟩
  rw [coe_smoothClosedFiltration]
  rw [hn]
  exact Set.preimage_empty

end complexSchemeAnalytification

namespace LocallyOfFiniteTypeComplexScheme

variable (X : LocallyOfFiniteTypeComplexScheme.{u})

/-- The smooth reduced stratum at a closed support, viewed as a complex scheme. -/
@[expose] def smoothStratum (S : Closeds X.obj.left) : LocallyOfFiniteTypeComplexScheme.{u} :=
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  ⟨Over.mk (X.obj.hom.smoothStratumι S ≫ X.obj.hom),
    inferInstanceAs (LocallyOfFiniteType (X.obj.hom.smoothStratumι S ≫ X.obj.hom))⟩

/-- The canonical stratum immersion over the complex base. -/
def smoothStratumι (S : Closeds X.obj.left) : smoothStratum X S ⟶ X :=
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  ObjectProperty.homMk (Over.homMk (X.obj.hom.smoothStratumι S) rfl)

/-- The stratum has smooth structure morphism. -/
instance (S : Closeds X.obj.left) : Smooth (smoothStratum X S).obj.hom := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  exact inferInstanceAs (Smooth (X.obj.hom.smoothStratumι S ≫ X.obj.hom))

/-- The stratum immersion is locally closed. -/
instance (S : Closeds X.obj.left) : IsImmersion (smoothStratumι X S).hom.left := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  exact inferInstanceAs (IsImmersion (X.obj.hom.smoothStratumι S))

/-- The stratum is the algebraic stratum with its composite structure map. -/
theorem smoothStratum_obj (S : Closeds X.obj.left) :
    letI : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    (X.smoothStratum S).obj = Over.mk (X.obj.hom.smoothStratumι S ≫ X.obj.hom) := by
  rfl

/-- The underlying scheme map is the algebraic stratum immersion. -/
@[simp] theorem smoothStratumι_hom_left (S : Closeds X.obj.left) :
    letI : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    (X.smoothStratumι S).hom.left = X.obj.hom.smoothStratumι S := by
  rfl

end LocallyOfFiniteTypeComplexScheme

namespace complexSchemeAnalytification

variable (X : LocallyOfFiniteTypeComplexScheme.{u})

/-- The analytic image of a smooth stratum is the inverse image of the support with
its nonsmooth remainder removed. -/
theorem range_map_smoothStratumι (S : Closeds X.obj.left) :
    letI : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    Set.range (complexSchemeAnalytification.map (X.smoothStratumι S)).hom.left.base =
      (comparison X).left.base ⁻¹' ((S : Set X.obj.left) \
        (X.obj.hom.reducedNonsmoothRemainder S : Set X.obj.left)) := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  let j := X.smoothStratumι S
  have : JacobsonSpace X.obj.left := LocallyOfFiniteType.jacobsonSpace X.obj.hom
  have : LocallyOfFiniteType (j.hom.left ≫ X.obj.hom) := by
    rw [Over.w]
    infer_instance
  have : LocallyOfFiniteType j.hom.left := locallyOfFiniteType_of_comp _ X.obj.hom
  have he (x : (complexSchemeAnalytification.obj (X.smoothStratum S)).obj.left) :
      (comparison X).left.base ((complexSchemeAnalytification.map j).hom.left.base x) =
        j.hom.left ((comparison (X.smoothStratum S)).left.base x) :=
    congrArg (fun f ↦ f.left.base x) (map_comp_comparison j)
  have hr : Set.range j.hom.left =
      (S : Set X.obj.left) \ (X.obj.hom.reducedNonsmoothRemainder S : Set X.obj.left) := by
    rw [LocallyOfFiniteTypeComplexScheme.smoothStratumι_hom_left]
    exact X.obj.hom.range_smoothStratumι S
  refine Eq.trans ?_ (congrArg ((comparison X).left.base ⁻¹' ·) hr)
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (he y).symm⟩
  · intro hx
    have hc := (range_comparison_base (X := X)).le ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (j.hom.left.image_closedPoints_eq_range_inter_closedPoints).ge
      ⟨hx, hc⟩
    obtain ⟨z, rfl⟩ := (range_comparison_base (X := X.smoothStratum S)).ge hy
    exact ⟨z, (comparison_base_injective (X := X)) ((he z).trans hyx)⟩

/-- The image of the analytification of a stratum in the filtration is the difference
of consecutive analytic supports. -/
theorem range_map_smoothStratumι_smoothClosedFiltration (S : Closeds X.obj.left) (n : ℕ) :
    letI : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    Set.range (complexSchemeAnalytification.map
      (X.smoothStratumι (X.obj.hom.smoothClosedFiltration S n))).hom.left.base =
      (smoothClosedFiltration X S n : Set (complexSchemeAnalytification.obj X).obj.left) \
        (smoothClosedFiltration X S (n + 1) : Set _) := by
  let : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  rw [range_map_smoothStratumι, coe_smoothClosedFiltration, coe_smoothClosedFiltration]
  rw [X.obj.hom.smoothClosedFiltration_succ' S n]
  exact Set.preimage_sdiff _ _ _

/-- The analytic stratum is relatively closed in the open complement of the next support. -/
theorem isClosed_preimage_val_range_map_smoothStratumι (S : Closeds X.obj.left) (n : ℕ) :
    letI : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    let U : Set (complexSchemeAnalytification.obj X).obj.left :=
      (smoothClosedFiltration X S (n + 1) : Set _)ᶜ
    IsClosed (Subtype.val ⁻¹' Set.range (complexSchemeAnalytification.map
      (X.smoothStratumι (X.obj.hom.smoothClosedFiltration S n))).hom.left.base : Set U) := by
  dsimp only
  rw [range_map_smoothStratumι_smoothClosedFiltration, Set.sdiff_eq,
    Subtype.preimage_coe_inter_self]
  exact (smoothClosedFiltration X S n).isClosed.preimage continuous_subtypeVal

end complexSchemeAnalytification

end TauCeti
