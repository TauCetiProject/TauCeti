/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.CodimensionOne
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Matrix
public import TauCeti.AlgebraicGeometry.SpecialFiber.Weight
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IntersectionNumber.Blowup
import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula
import TauCeti.AlgebraicGeometry.ResidueDegree

/-!
# The intersection matrix of a point blowup of a regular model

Let `X` be a regular Noetherian integral scheme, proper over a local ring `R` of dimension at most
one, all of whose points have codimension at most two, such as a proper regular model of a curve
over a discrete valuation ring, and let `p` be a closed point of the special fibre whose local ring
has dimension two. The components of the special fibre of the blowup `π : Bl_p X ⟶ X` are the
strict transforms `C′ᵢ` of the components `Cᵢ` of the special fibre of `X` and the exceptional
curve `E` (`AlgebraicGeometry.Scheme.Hom.pointBlowupSpecialFiberComponentEquiv`). This file
computes the intersection matrix `A′` of `Bl_p X`
(`AlgebraicGeometry.Scheme.Hom.specialFiberIntersectionMatrix`) from the matrix `A` of `X`, the
orders `μᵢ = ord_p(Cᵢ)` of the components at `p` (zero unless `p ∈ Cᵢ`) and the weight
`w = dim_k H⁰(E, 𝒪_E)` of the exceptional component over the residue field `k` of `R`:

* `(E · E) = -w`;
* `(C′ⱼ · E) = μⱼ w` and `(E · C′ᵢ) = μᵢ w`;
* `(C′ⱼ · C′ᵢ) = (Cⱼ · Cᵢ) - μᵢ μⱼ w`.

The first is the self-intersection of an exceptional curve of the first kind. The second follows
from the total transform `π^* 𝒪(Cⱼ) = 𝒪(E)^{μⱼ} ⊗ 𝒪(C′ⱼ)`, which has degree zero on `E`, and from
the symmetry of `A′`. For the last, the same identity restricted to `C′ᵢ` reduces it to
`(π^* 𝒪(Cⱼ) · C′ᵢ) = (Cⱼ · Cᵢ)`: the strict transform `C′ᵢ ⟶ Cᵢ` is finite, being proper with
finite fibres, and birational, so the projection formula applies with degree one
(`AlgebraicGeometry.Scheme.Hom.intersectionNumber_subschemeι_comp_blowupToBase_of_apply_eq`). No
regularity of the components is assumed.

The statements assume that the blowup is integral, Noetherian and regular, as the intersection
matrix of the blowup requires. These follow from the corresponding properties of `X`
(`AlgebraicGeometry.Scheme.IdealSheafData.isIntegral_blowup` and
`AlgebraicGeometry.Scheme.isRegular_blowup_ker_fromSpecResidueField`).

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.pointBlowupSpecialFiberComponentEquiv`: the components of the
  special fibre of `Bl_p X` are those of `X` and the exceptional curve.
* `AlgebraicGeometry.Scheme.Hom.specialFiberIntersectionMatrix_pointBlowup_none_none`,
  `AlgebraicGeometry.Scheme.Hom.specialFiberIntersectionMatrix_pointBlowup_none_some`,
  `AlgebraicGeometry.Scheme.Hom.specialFiberIntersectionMatrix_pointBlowup_some_none` and
  `AlgebraicGeometry.Scheme.Hom.specialFiberIntersectionMatrix_pointBlowup_some_some`: the four
  kinds of entries of the intersection matrix of `Bl_p X`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.2, for the intersection numbers
  of the exceptional divisor and of strict transforms.
* [The Stacks Project, Section 55.9](https://stacks.math.columbia.edu/tag/0C5Y), for the
  intersection matrix of the special fibre of a regular model.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing Order TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X] {p : X}
  [IsIntegral (X.fromSpecResidueField p).ker.blowup]
  [IsNoetherian (X.fromSpecResidueField p).ker.blowup]
  (hη : toBase (genericPoint X) ≠ closedPoint R) (hp : IsClosed ({p} : Set X))
  (hdim : ringKrullDim (X.presheaf.stalk p) = 2)

section Components

variable [IsRegularLocalRing (X.presheaf.stalk p)]

include hη in
omit [Ring.DimensionLEOne R] [IsNoetherian X] [IsNoetherian (X.fromSpecResidueField p).ker.blowup]
  [IsRegularLocalRing (X.presheaf.stalk p)] in
/-- The generic point of the blowup of `X` at a point `p` of the special fibre lies outside
the special fibre when the generic point of `X` does. -/
theorem blowupToBase_comp_apply_genericPoint_ne_closedPoint (hpc : toBase p = closedPoint R) :
    ((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase)
      (genericPoint (X.fromSpecResidueField p).ker.blowup) ≠ closedPoint R := by
  rw [comp_apply, IdealSheafData.blowupToBase_ker_fromSpecResidueField_genericPoint
    fun h ↦ hη (by rw [h]; exact hpc)]
  exact hη

/-- **The components of the special fibre of a point blowup.** Let `p` be a closed point of the
special fibre of `X` whose local ring is regular of dimension two. The components of the special
fibre of `Bl_p X`, which index its intersection matrix, are the strict transforms of the components
of the special fibre of `X`, indexed by `some`, and the exceptional curve, indexed by `none`. -/
def pointBlowupSpecialFiberComponentEquiv (hpc : toBase p = closedPoint R) :
    Option (toBase.finite_setOf_base_eq_closedPoint
        (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset ≃
      (((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).finite_setOf_base_eq_closedPoint
        (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη)
        (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hpc)).toFinset where
  toFun o := ⟨(X.pointBlowupCodimensionOnePointEquiv hp hdim).symm
      (o.map Subtype.val), (Set.Finite.mem_toFinset _).mpr <| by
    cases o with
    | none => simpa [Set.mem_ofPred_eq] using hpc
    | some i => simpa [Set.mem_ofPred_eq] using (Set.Finite.mem_toFinset _).mp i.property⟩
  invFun y := (X.pointBlowupCodimensionOnePointEquiv hp hdim y).pmap
    (fun x hx ↦ ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩) fun x hx ↦ by
      have h := ((X.pointBlowupCodimensionOnePointEquiv_apply_eq_some_iff hp hdim _ x).mp hx)
      have hy := (Set.Finite.mem_toFinset _).mp y.property
      simp only [Set.mem_ofPred_eq, comp_apply, h] at hy
      exact hy
  left_inv o := by
    cases o with
    | none => simp
    | some i => simp
  right_inv y := by
    ext1
    rw [Equiv.symm_apply_eq, Option.map_pmap]
    exact (Option.pmap_eq_map _ id _ _).trans Option.map_id'

/-- The component of the special fibre of the blowup indexed by `o` has the codimension-one point
corresponding to `o` under `AlgebraicGeometry.Scheme.pointBlowupCodimensionOnePointEquiv` as its
generic point. -/
@[simp]
theorem coe_pointBlowupSpecialFiberComponentEquiv (hpc : toBase p = closedPoint R) (o) :
    ((toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc o :
        _) : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup) =
      (X.pointBlowupCodimensionOnePointEquiv hp hdim).symm (o.map Subtype.val) :=
  (rfl)

/-- The exceptional component of the special fibre of the blowup, with its reduced structure, is
the exceptional divisor. -/
theorem vanishingIdeal_closure_pointBlowupSpecialFiberComponentEquiv_none
    (hpc : toBase p = closedPoint R) :
    vanishingIdeal ⟨closure {(((toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc
      none) : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup) :
        (X.fromSpecResidueField p).ker.blowup)}, isClosed_closure⟩ =
      (X.fromSpecResidueField p).ker.comap (X.fromSpecResidueField p).ker.blowupToBase := by
  rw [coe_pointBlowupSpecialFiberComponentEquiv, Option.map_none]
  exact Scheme.vanishingIdeal_closure_pointBlowupCodimensionOnePointEquiv_symm_none hp hdim

/-- The component of the special fibre of the blowup indexed by `some j`, with its reduced
structure, is the strict transform of the component `Cⱼ`. -/
theorem vanishingIdeal_closure_pointBlowupSpecialFiberComponentEquiv_some
    (hpc : toBase p = closedPoint R) (j) :
    vanishingIdeal ⟨closure {(((toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc
      (some j)) : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup) :
        (X.fromSpecResidueField p).ker.blowup)}, isClosed_closure⟩ =
      ((X.fromSpecResidueField p).ker.blowupMap (vanishingIdeal
        ⟨closure {((j : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subschemeι).ker := by
  rw [coe_pointBlowupSpecialFiberComponentEquiv, Option.map_some]
  exact Scheme.vanishingIdeal_closure_pointBlowupCodimensionOnePointEquiv_symm_some hp hdim j

open IdealSheafData in
include hp hdim in
omit [IsIntegral X] [IsIntegral (X.fromSpecResidueField p).ker.blowup]
  [IsNoetherian (X.fromSpecResidueField p).ker.blowup] in
/-- The morphism from the reduced closure `C′` of a codimension-one point `y` of the blowup, not
lying over `p`, to a closed subscheme of `X` containing its image is finite when `C′` is proper over
a field: it is proper, and its fibres are finite by
`AlgebraicGeometry.Scheme.finite_preimage_singleton_subschemeι_comp_blowupToBase`. -/
private theorem isFinite_subschemeMap_blowupToBase {k : Type u} [Field k]
    (y : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup)
    (hy : (X.fromSpecResidueField p).ker.blowupToBase y ≠ p) (J : X.IdealSheafData)
    (hle : J ≤ (vanishingIdeal ⟨closure {(y : (X.fromSpecResidueField p).ker.blowup)},
      isClosed_closure⟩).map (X.fromSpecResidueField p).ker.blowupToBase)
    [(vanishingIdeal ⟨closure {(y : (X.fromSpecResidueField p).ker.blowup)},
      isClosed_closure⟩).subscheme.Over (Spec (.of k))] [J.subscheme.Over (Spec (.of k))]
    [IsProper ((vanishingIdeal ⟨closure {(y : (X.fromSpecResidueField p).ker.blowup)},
      isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [IsSeparated (J.subscheme ↘ Spec (.of k))]
    [(subschemeMap _ J (X.fromSpecResidueField p).ker.blowupToBase hle).IsOver (Spec (.of k))] :
    IsFinite (subschemeMap _ J (X.fromSpecResidueField p).ker.blowupToBase hle) := by
  let g := subschemeMap _ J (X.fromSpecResidueField p).ker.blowupToBase hle
  have : IsProper (g ≫ J.subscheme ↘ Spec (.of k)) := by
    rw [comp_over]; infer_instance
  have : IsProper g := IsProper.of_comp g (J.subscheme ↘ Spec (.of k))
  have : LocallyQuasiFinite g := LocallyQuasiFinite.of_finite_preimage_singleton g fun z ↦
    (X.finite_preimage_singleton_subschemeι_comp_blowupToBase hp hdim y hy
      (J.subschemeι z)).subset fun w hw ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hw ⊢
        rw [← hw, ← Scheme.Hom.comp_apply, ← subschemeMap_subschemeι _ _ _ hle,
          Scheme.Hom.comp_apply]
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

open IdealSheafData in
include hp hdim in
omit [Ring.DimensionLEOne R] [IsIntegral X] [IsIntegral (X.fromSpecResidueField p).ker.blowup]
  [IsNoetherian (X.fromSpecResidueField p).ker.blowup] in
/-- **The projection formula along a strict transform.** Let `y` be a codimension-one point of the
blowup `π : Bl_p X ⟶ X` lying over a codimension-one point `i` of the special fibre of `X`. Then
every line-bundle class `a` on `X` has the same degree on the strict transform `C′`, the reduced
closure of `y`, mapping to `X` by `π`, as on the reduced closure `C` of `i`, both computed over the
residue field of `R`. The induced morphism `C′ ⟶ C` is finite, because it is proper and its fibres
are finite: away from `p` the blowup is an isomorphism, and over `p` the fibre lies in the finite
intersection of `C′` with the exceptional curve. It is birational, so it has degree one. -/
theorem intersectionNumber_subschemeι_comp_blowupToBase_of_apply_eq [IsProper toBase]
    (hX : ∀ x : X, coheight x ≤ 2)
    (y : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup) (i : CodimensionOnePoint X)
    (hy : (X.fromSpecResidueField p).ker.blowupToBase y = i) (hi : toBase i = closedPoint R)
    (a : LineBundleClass X) :
    letI := subschemeOverResidueField
      (((X.fromSpecResidueField p).ker.blowupToBase ≫
        toBase).ker_specialFiberι_le_vanishingIdeal_closure_singleton
          (x := (y : (X.fromSpecResidueField p).ker.blowup)) (by rw [comp_apply, hy]; exact hi))
    letI := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hi)
    LineBundleClass.intersectionNumber (ResidueField R)
        ((vanishingIdeal ⟨closure {(y : (X.fromSpecResidueField p).ker.blowup)},
          isClosed_closure⟩).subschemeι ≫ (X.fromSpecResidueField p).ker.blowupToBase) a =
      LineBundleClass.intersectionNumber (ResidueField R)
        (vanishingIdeal ⟨closure {(i : X)}, isClosed_closure⟩).subschemeι a := by
  let π := (X.fromSpecResidueField p).ker.blowupToBase
  let x' : (X.fromSpecResidueField p).ker.blowup := y
  have hx' : π x' = i := hy
  have hne : (i : X) ≠ p := i.coe_ne_of_ringKrullDim_stalk_ne_one (by rw [hdim]; decide)
  let I := vanishingIdeal (X := (X.fromSpecResidueField p).ker.blowup)
    ⟨closure {x'}, isClosed_closure⟩
  let J := vanishingIdeal (X := X) ⟨closure {(i : X)}, isClosed_closure⟩
  have hle : J ≤ I.map π :=
    vanishingIdeal_le_map_vanishingIdeal π ((Set.mapsTo_singleton.mpr hx').closure π.continuous)
  let g := subschemeMap I J π hle
  have hg : g ≫ J.subschemeι = I.subschemeι ≫ π := subschemeMap_subschemeι I J π hle
  have hx'c : (π ≫ toBase) x' = closedPoint R := by rw [comp_apply, hx']; exact hi
  have hI := (π ≫ toBase).ker_specialFiberι_le_vanishingIdeal_closure_singleton hx'c
  have hJ := toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hi
  let := subschemeOverResidueField hI
  let := subschemeOverResidueField hJ
  have : g.IsOver (Spec (.of (ResidueField R))) :=
    isOver_subschemeMap_subschemeOverResidueField π hI hJ hle
  have hgen : g (genericPoint I.subscheme) = genericPoint J.subscheme := by
    have h := congrArg (fun φ ↦ φ (genericPoint I.subscheme)) hg
    simp only [Scheme.Hom.comp_apply] at h
    rw [subschemeι_genericPoint_vanishingIdeal_closure_singleton, hx'] at h
    exact J.subschemeι.isClosedEmbedding.injective
      (h.trans (subschemeι_genericPoint_vanishingIdeal_closure_singleton _).symm)
  have : IsDominant g := isDominant_iff_genericPoint_eq.mpr hgen
  have hX' := IdealSheafData.coheight_blowup_ker_fromSpecResidueField_le_two hp hdim hX
  have hnotmax {Y : Scheme.{u}} (η : CodimensionOnePoint Y) : ¬ IsMax (η : Y) :=
    fun h ↦ one_ne_zero (η.property.symm.trans (coheight_eq_zero.mpr h))
  have : IsProper (I.subscheme ↘ Spec (.of (ResidueField R))) :=
    isProper_subschemeOverResidueField hI
  have : IsProper (J.subscheme ↘ Spec (.of (ResidueField R))) :=
    isProper_subschemeOverResidueField hJ
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of (ResidueField R))) :=
    (π ≫ toBase).relativeDimensionLE_subscheme_vanishingIdeal_closure_singleton hX'
      (hnotmax y) hx'c
  have : RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of (ResidueField R))) :=
    toBase.relativeDimensionLE_subscheme_vanishingIdeal_closure_singleton hX (hnotmax i) hi
  have := toBase.finiteDimensional_cohomology_zero_subscheme_closure_singleton hi
  have := toBase.finiteDimensional_cohomology_one_subscheme_closure_singleton hX i hi
  have := (π ≫ toBase).finiteDimensional_cohomology_zero_subscheme_closure_singleton hx'c
  have := (π ≫ toBase).finiteDimensional_cohomology_one_subscheme_closure_singleton hX' y hx'c
  have : IsFinite g :=
    isFinite_subschemeMap_blowupToBase hp hdim (k := ResidueField R) y (hx' ▸ hne) J hle
  -- The projection formula, with the degree `[K(C′) : K(C)]` the residue degree of `π` at `y`.
  rw [← LineBundleClass.intersectionNumber_pullback,
    LineBundleClass.intersectionNumber_pullback_of_isDominant _ g J.subschemeι π hg.symm,
    g.finrank_fieldRange_functionFieldMap_eq_residueDegree,
    Scheme.Hom.residueDegree_eq_of_comp_eq hg,
    subschemeι_genericPoint_vanishingIdeal_closure_singleton,
    residueDegree_blowupToBase_ker_fromSpecResidueField_eq_one hp (hx' ▸ hne), Nat.cast_one,
    one_mul]

end Components

section ExceptionalEntry

variable [IsRegularLocalRing (X.presheaf.stalk p)] [IsRegular (X.fromSpecResidueField p).ker.blowup]
  (hpc : toBase p = closedPoint R)

open IdealSheafData

/-- **The self-intersection of the exceptional component.** In the intersection matrix of the
blowup `Bl_p X` of a model at a closed point `p` of its special fibre whose local ring is regular of
dimension two, the exceptional curve `E` has `(E · E) = -w`, where `w = dim_k H⁰(E, 𝒪_E)` is its
weight over the residue field `k`. Only regularity at `p` is needed. -/
theorem specialFiberIntersectionMatrix_pointBlowup_none_none :
    ((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberIntersectionMatrix
        (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hpc)
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc none)
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc none) =
      -(((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberWeight
        (x := ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm none : _))
        (by simpa using hpc) : ℤ) := by
  rw [specialFiberIntersectionMatrix_apply, specialFiberWeight_def]
  -- Transport the self-intersection of the exceptional divisor along the equality of ideals.
  have key (J : (X.fromSpecResidueField p).ker.blowup.IdealSheafData)
      (hJ : J = (X.fromSpecResidueField p).ker.comap (X.fromSpecResidueField p).ker.blowupToBase)
      (hJE : J.IsEffectiveCartier) (_ : J.subscheme.Over (Spec (.of (ResidueField R)))) :
      LineBundleClass.intersectionNumber (ResidueField R) J.subschemeι
          (LineBundleClass.mk hJE.toInvertibleSheaf)⁻¹ =
        -(Module.finrank (ResidueField R)
          (Scheme.Modules.Cohomology (InvertibleSheaf.trivial J.subscheme).obj 0) : ℤ) := by
    subst hJ
    exact (isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp
      hdim).intersectionNumber_self _
  exact key _ (vanishingIdeal_closure_pointBlowupSpecialFiberComponentEquiv_none toBase hη hp hdim
    hpc) _ _

end ExceptionalEntry

section Entries

variable [IsRegular X] [IsRegular (X.fromSpecResidueField p).ker.blowup] [IsProper toBase]
  (hpc : toBase p = closedPoint R) (hX : ∀ x : X, coheight x ≤ 2)

open IdealSheafData

/-- **Strict transforms on the exceptional component.** In the intersection matrix of the blowup
`Bl_p X` of a regular model at a closed point `p` of its special fibre with two-dimensional local
ring, the strict transform `C′ⱼ` of a component `Cⱼ` has degree `(C′ⱼ · E) = μⱼ w` on the
exceptional curve `E`, where `μⱼ = ord_p(Cⱼ)` is the order of `Cⱼ` at `p` and `w` the weight of
`E`. -/
theorem specialFiberIntersectionMatrix_pointBlowup_none_some (j) :
    ((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberIntersectionMatrix
        (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hpc)
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc none)
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc (some j)) =
      ((vanishingIdeal ⟨closure {((j : CodimensionOnePoint X) : X)}, isClosed_closure⟩).stalkOrder
        p).toNat *
      (((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberWeight
        (x := ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm none : _))
        (by simpa using hpc) : ℤ) := by
  rw [specialFiberIntersectionMatrix_apply, specialFiberWeight_def]
  have hD := isEffectiveCartier_vanishingIdeal_closure_singleton
    (j : CodimensionOnePoint X).property
  have hD' := hD.isEffectiveCartier_ker_blowupMap_of_isClosed hp
  -- Transport the degree of the strict transform on the exceptional divisor along the equality.
  have key (J : (X.fromSpecResidueField p).ker.blowup.IdealSheafData)
      (hJ : J = (X.fromSpecResidueField p).ker.comap (X.fromSpecResidueField p).ker.blowupToBase)
      (_ : J.subscheme.Over (Spec (.of (ResidueField R))))
      (_ : IsProper (J.subscheme ↘ Spec (.of (ResidueField R)))) :
      LineBundleClass.intersectionNumber (ResidueField R) J.subschemeι
          (LineBundleClass.mk hD'.toInvertibleSheaf)⁻¹ =
        ((vanishingIdeal ⟨closure {((j : CodimensionOnePoint X) : X)},
          isClosed_closure⟩).stalkOrder p).toNat * (Module.finrank (ResidueField R)
          (Scheme.Modules.Cohomology (InvertibleSheaf.trivial J.subscheme).obj 0) : ℤ) := by
    subst hJ
    open LineBundleClass in
    exact intersectionNumber_comap_blowupToBase_subschemeι_inv_mk_ker_blowupMap_eq_mul_finrank _
      hp hdim hD
  rw [LineBundleClass.mk_toInvertibleSheaf_congr _ hD'
    (vanishingIdeal_closure_pointBlowupSpecialFiberComponentEquiv_some toBase hη hp hdim hpc j)]
  exact key _ (vanishingIdeal_closure_pointBlowupSpecialFiberComponentEquiv_none toBase hη hp hdim
    hpc) _ (isProper_subschemeOverResidueField _)

include hX in
/-- **The exceptional component on strict transforms.** In the intersection matrix of the blowup
`Bl_p X` of a regular model at a closed point `p` of its special fibre with two-dimensional local
ring, the exceptional curve `E` has degree `(E · C′ᵢ) = μᵢ w` on the strict transform `C′ᵢ` of a
component `Cᵢ`, where `μᵢ = ord_p(Cᵢ)` and `w` is the weight of `E`. This is the symmetric entry
of `AlgebraicGeometry.Scheme.Hom.specialFiberIntersectionMatrix_pointBlowup_none_some`. -/
theorem specialFiberIntersectionMatrix_pointBlowup_some_none (i) :
    ((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberIntersectionMatrix
        (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hpc)
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc (some i))
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc none) =
      ((vanishingIdeal ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).stalkOrder
        p).toNat *
      (((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberWeight
        (x := ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm none : _))
        (by simpa using hpc) : ℤ) := by
  have hX' := IdealSheafData.coheight_blowup_ker_fromSpecResidueField_le_two hp hdim hX
  rw [(specialFiberIntersectionMatrix_isSymm _ hX' _ fun η hc ↦
    ((X.fromSpecResidueField p).ker.blowupToBase ≫
      toBase).finiteDimensional_cohomology_one_subscheme_closure_singleton hX' η hc).apply]
  exact specialFiberIntersectionMatrix_pointBlowup_none_some toBase hη hp hdim hpc i

include hX in
/-- **Strict transforms of two components.** In the intersection matrix of the blowup `Bl_p X` of
a regular model at a closed point `p` of its special fibre with two-dimensional local ring, the
strict transforms of components `Cᵢ` and `Cⱼ` of the special fibre of `X` meet with
`(C′ⱼ · C′ᵢ) = (Cⱼ · Cᵢ) - μᵢ μⱼ w`, where `μ = ord_p` and `w` is the weight of the exceptional
curve. For `i = j` this is the drop `C′ᵢ² = Cᵢ² - μᵢ² w` of the self-intersection. -/
theorem specialFiberIntersectionMatrix_pointBlowup_some_some (i j) :
    ((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberIntersectionMatrix
        (toBase.blowupToBase_comp_apply_genericPoint_ne_closedPoint hη hpc)
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc (some i))
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc (some j)) =
      toBase.specialFiberIntersectionMatrix hη i j -
        ((vanishingIdeal ⟨closure {((i : CodimensionOnePoint X) : X)},
          isClosed_closure⟩).stalkOrder p).toNat *
        ((vanishingIdeal ⟨closure {((j : CodimensionOnePoint X) : X)},
          isClosed_closure⟩).stalkOrder p).toNat *
        (((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase).specialFiberWeight
          (x := ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm none : _))
          (by simpa using hpc) : ℤ) := by
  have h3 := specialFiberIntersectionMatrix_pointBlowup_some_none toBase hη hp hdim hpc hX i
  have hX' := IdealSheafData.coheight_blowup_ker_fromSpecResidueField_le_two hp hdim hX
  rw [specialFiberIntersectionMatrix_apply] at h3
  rw [specialFiberIntersectionMatrix_apply, specialFiberIntersectionMatrix_apply]
  have hD := isEffectiveCartier_vanishingIdeal_closure_singleton
    (j : CodimensionOnePoint X).property
  have hD' := hD.isEffectiveCartier_ker_blowupMap_of_isClosed hp
  -- The strict transform `C′ᵢ` is a proper curve over the residue field.
  have hi : ((X.fromSpecResidueField p).ker.blowupToBase ≫ toBase)
      ((toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc (some i) :
        CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup) :
          (X.fromSpecResidueField p).ker.blowup) = closedPoint R :=
    (Set.Finite.mem_toFinset _).mp
      (toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc (some i)).property
  have hI := ((X.fromSpecResidueField p).ker.blowupToBase ≫
    toBase).ker_specialFiberι_le_vanishingIdeal_closure_singleton hi
  let := subschemeOverResidueField hI
  have : IsProper _ := isProper_subschemeOverResidueField hI
  have : RelativeDimensionLE 1 _ := ((X.fromSpecResidueField p).ker.blowupToBase ≫
    toBase).relativeDimensionLE_subscheme_vanishingIdeal_closure_singleton hX'
      (fun h ↦ one_ne_zero (((toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc
        (some i) : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup)).property.symm.trans
          (coheight_eq_zero.mpr h))) hi
  -- Restrict `π^* 𝒪(Cⱼ) = 𝒪(E)^{μⱼ} ⊗ 𝒪(C′ⱼ)` to `C′ᵢ`.
  rw [LineBundleClass.mk_toInvertibleSheaf_congr _ hD'
      (vanishingIdeal_closure_pointBlowupSpecialFiberComponentEquiv_some toBase hη hp hdim hpc j),
    LineBundleClass.intersectionNumber_inv_mk_ker_blowupMap_eq_sub _ hD hp,
    LineBundleClass.mk_toInvertibleSheaf_congr _
      (isEffectiveCartier_vanishingIdeal_closure_singleton
        (toBase.pointBlowupSpecialFiberComponentEquiv hη hp hdim hpc none :
          CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup).property)
      (vanishingIdeal_closure_pointBlowupSpecialFiberComponentEquiv_none toBase hη hp hdim
        hpc).symm, h3,
    intersectionNumber_subschemeι_comp_blowupToBase_of_apply_eq toBase hp hdim hX _ _ (by
        rw [coe_pointBlowupSpecialFiberComponentEquiv, Option.map_some]
        exact blowupToBase_pointBlowupCodimensionOnePointEquiv_symm_some hp hdim _)
      ((Set.Finite.mem_toFinset _).mp i.property)]
  ring

end Entries

end AlgebraicGeometry.Scheme.Hom
