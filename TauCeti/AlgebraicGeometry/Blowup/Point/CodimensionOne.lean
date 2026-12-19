/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.GenericPoint
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Codimension-one points of a point blowup

Let `p` be a closed point of a locally Noetherian scheme `X` whose local ring is regular of
dimension two, and let `Bl_p X ⟶ X` be the blowup along the reduced point. Its prime divisors are
the strict transforms of the prime divisors of `X` together with the exceptional curve
`E ≅ ℙ¹_{κ(p)}`:

* away from `p` the blowup is an isomorphism, since its centre is `{p}`
  (`AlgebraicGeometry.Scheme.IdealSheafData.centre_blowupToBase_ker_fromSpecResidueField`), so
  every point `x ≠ p` has exactly one point above it, with the same local ring and hence the same
  coheight; a codimension-one point of `X` is never `p`, which has coheight two;
* the points above `p` form the exceptional curve, an integral effective Cartier divisor, whose
  only codimension-one point is its generic point.

So the codimension-one points of `Bl_p X` are in bijection with `Option` of those of `X`, with
`none` going to the generic point of `E`
(`AlgebraicGeometry.Scheme.pointBlowupCodimensionOnePointEquiv`). On an arithmetic surface this
lists the components of the special fibre after blowing up a closed point of it: the strict
transforms of the old components and one new exceptional component.

## Main results

* `IdealSheafData.existsUnique_blowupToBase_ker_fromSpecResidueField_apply_eq`: every point other
  than `p` has exactly one point above it; this holds for every closed point `p`.
* `IdealSheafData.existsUnique_codimensionOnePoint_blowupToBase_ker_fromSpecResidueField_eq`:
  exactly one codimension-one point of the blowup lies above `p`, the generic point of the
  exceptional curve.
* `AlgebraicGeometry.Scheme.pointBlowupCodimensionOnePointEquiv`: the codimension-one points of
  the blowup are those of `X` and one more.

Here `IdealSheafData` is `AlgebraicGeometry.Scheme.IdealSheafData`.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.2, for the components of the
  special fibre of a blowup of a regular fibred surface.
* [The Stacks Project, Lemma 54.3.1](https://stacks.math.columbia.edu/tag/0AGQ), for the
  exceptional curve of the blowup of a regular point of dimension two.
-/

public section

noncomputable section

open CategoryTheory Order TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {p : X}

/-- The blowup at `p` is an isomorphism over every point outside the closure of `p`. -/
private theorem mem_isoLocus_blowupToBase_ker_fromSpecResidueField
    (hp : IsClosed ({p} : Set X)) {x : X} (hx : x ≠ p) :
    x ∈ (X.fromSpecResidueField p).ker.blowupToBase.isoLocus :=
  (X.fromSpecResidueField p).ker.blowupToBase.mem_isoLocus_iff_notMem_centre.mpr fun h ↦ hx <| by
    simpa [Scheme.support_ker_fromSpecResidueField_of_isClosed hp] using
      (X.fromSpecResidueField p).ker.centre_blowupToBase_subset h

/-- Away from a closed point `p`, every point of `X` has exactly one point above it in the blowup
at `p`. -/
theorem existsUnique_blowupToBase_ker_fromSpecResidueField_apply_eq
    (hp : IsClosed ({p} : Set X)) {x : X} (hx : x ≠ p) :
    ∃! y, (X.fromSpecResidueField p).ker.blowupToBase y = x := by
  have := (X.fromSpecResidueField p).ker.blowupToBase.le_isoLocus_iff.mp le_rfl
  exact Scheme.Hom.existsUnique_apply_eq_of_isIso_morphismRestrict _ _
    (mem_isoLocus_blowupToBase_ker_fromSpecResidueField hp hx)

/-- A point of the blowup at a closed point `p` lying over a point other than `p` has the same
coheight as its image. -/
theorem coheight_blowupToBase_ker_fromSpecResidueField_apply
    (hp : IsClosed ({p} : Set X)) {y : (X.fromSpecResidueField p).ker.blowup}
    (hy : (X.fromSpecResidueField p).ker.blowupToBase y ≠ p) :
    coheight ((X.fromSpecResidueField p).ker.blowupToBase y) = coheight y :=
  (X.fromSpecResidueField p).ker.blowupToBase.coheight_apply_of_mem_isoLocus
    (mem_isoLocus_blowupToBase_ker_fromSpecResidueField hp hy)

variable [IsRegularLocalRing (X.presheaf.stalk p)]

variable [IsLocallyNoetherian X]

/-- A codimension-one point of the blowup at `p` lying over `p` is the generic point of the
exceptional curve. -/
theorem eq_subschemeι_genericPoint_of_blowupToBase_ker_fromSpecResidueField_eq
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (y : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup)
    (hy : (X.fromSpecResidueField p).ker.blowupToBase y = p) :
    let P := (X.fromSpecResidueField p).ker
    let E := P.comap P.blowupToBase
    haveI := (isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint
      p hp hdim).isIntegral_subscheme
    (y : P.blowup) = E.subschemeι (genericPoint E.subscheme) := by
  have : IsLocallyNoetherian (X.fromSpecResidueField p).ker.blowup :=
    LocallyOfFiniteType.isLocallyNoetherian (X.fromSpecResidueField p).ker.blowupToBase
  have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim
  have := hE.isIntegral_subscheme
  dsimp only
  rw [← hE.isEffectiveCartier.mem_support_iff_eq_subschemeι_genericPoint y.property,
    ← SetLike.mem_coe,
    (X.fromSpecResidueField p).ker.blowupToBase.coe_support_comap_ker_fromSpecResidueField hp]
  exact hy

/-- Exactly one codimension-one point of the blowup at `p` lies over `p`: the generic point of
the exceptional curve. -/
theorem existsUnique_codimensionOnePoint_blowupToBase_ker_fromSpecResidueField_eq
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    ∃! y : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup,
      (X.fromSpecResidueField p).ker.blowupToBase y = p := by
  let P := (X.fromSpecResidueField p).ker
  let E := P.comap P.blowupToBase
  have : IsLocallyNoetherian P.blowup := LocallyOfFiniteType.isLocallyNoetherian P.blowupToBase
  have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim
  have := hE.isIntegral_subscheme
  refine ⟨⟨_, hE.isEffectiveCartier.coheight_subschemeι_genericPoint⟩, ?_, fun y hy ↦
    Subtype.ext (eq_subschemeι_genericPoint_of_blowupToBase_ker_fromSpecResidueField_eq hp hdim
      y hy)⟩
  dsimp only
  rw [← Set.mem_singleton_iff, ← Set.mem_preimage,
    ← P.blowupToBase.coe_support_comap_ker_fromSpecResidueField hp]
  exact E.range_subschemeι.le (Set.mem_range_self _)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme

open IdealSheafData

/-- A codimension-one point is never a point with two-dimensional local ring. -/
private theorem coe_ne_of_ringKrullDim_stalk_eq_two (X : Scheme.{u}) {p : X}
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (x : CodimensionOnePoint X) : (x : X) ≠ p := by
  rintro h
  have hx := x.property
  rw [h, TauCeti.AlgebraicGeometry.Scheme.coheight_eq_of_ringKrullDim_stalk_eq hdim] at hx
  norm_num at hx

variable (X : Scheme.{u}) [IsLocallyNoetherian X] {p : X} [IsRegularLocalRing (X.presheaf.stalk p)]

/-- **The prime divisors of a point blowup.** Let `p` be a closed point of a locally Noetherian
scheme `X` whose local ring is regular of dimension two. The codimension-one points of the blowup
`Bl_p X` correspond to `Option` of those of `X`. The generic point of the exceptional curve, the
only codimension-one point over `p`, goes to `none`; every other codimension-one point goes to its
image, of which it is the only preimage. -/
def pointBlowupCodimensionOnePointEquiv (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup ≃
      Option (CodimensionOnePoint X) where
  toFun y :=
    haveI := Classical.dec ((X.fromSpecResidueField p).ker.blowupToBase y = p)
    if hy : (X.fromSpecResidueField p).ker.blowupToBase y = p then none else
      some ⟨_, (coheight_blowupToBase_ker_fromSpecResidueField_apply hp hy).trans y.property⟩
  invFun x := x.elim
    (existsUnique_codimensionOnePoint_blowupToBase_ker_fromSpecResidueField_eq hp
      hdim).exists.choose
    fun x ↦
      have h := (existsUnique_blowupToBase_ker_fromSpecResidueField_apply_eq hp
        (coe_ne_of_ringKrullDim_stalk_eq_two X hdim x)).exists.choose_spec
      ⟨_, (coheight_blowupToBase_ker_fromSpecResidueField_apply hp
        (by rw [h]; exact coe_ne_of_ringKrullDim_stalk_eq_two X hdim x)).symm.trans
          ((congrArg coheight h).trans x.property)⟩
  left_inv y := by
    by_cases hy : (X.fromSpecResidueField p).ker.blowupToBase y = p
    · simp only [hy, dite_true, Option.elim_none]
      exact (existsUnique_codimensionOnePoint_blowupToBase_ker_fromSpecResidueField_eq
        hp hdim).unique (existsUnique_codimensionOnePoint_blowupToBase_ker_fromSpecResidueField_eq
          hp hdim).exists.choose_spec hy
    · simp only [hy, dite_false, Option.elim_some]
      have hx := coe_ne_of_ringKrullDim_stalk_eq_two X hdim
        ⟨_, (coheight_blowupToBase_ker_fromSpecResidueField_apply hp hy).trans y.property⟩
      exact Subtype.ext ((existsUnique_blowupToBase_ker_fromSpecResidueField_apply_eq hp
        hx).unique (existsUnique_blowupToBase_ker_fromSpecResidueField_apply_eq hp
          hx).exists.choose_spec rfl)
  right_inv x := by
    cases x with
    | none =>
      simp only [Option.elim_none,
        (existsUnique_codimensionOnePoint_blowupToBase_ker_fromSpecResidueField_eq
          hp hdim).exists.choose_spec, dite_true]
    | some x =>
      have hx := coe_ne_of_ringKrullDim_stalk_eq_two X hdim x
      simp only [Option.elim_some,
        (existsUnique_blowupToBase_ker_fromSpecResidueField_apply_eq hp hx).exists.choose_spec,
        hx, dite_false]

variable {X}

/-- A codimension-one point of the blowup corresponds to `none` exactly when it lies over `p`. -/
@[simp]
theorem pointBlowupCodimensionOnePointEquiv_apply_eq_none_iff (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (y : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup) :
    X.pointBlowupCodimensionOnePointEquiv hp hdim y = none ↔
      (X.fromSpecResidueField p).ker.blowupToBase y = p := by
  simp only [pointBlowupCodimensionOnePointEquiv, Equiv.coe_fn_mk]
  split_ifs with hy <;> simp [hy]

/-- A codimension-one point of the blowup corresponds to `some x` exactly when it lies over `x`. -/
@[simp]
theorem pointBlowupCodimensionOnePointEquiv_apply_eq_some_iff (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (y : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup) (x : CodimensionOnePoint X) :
    X.pointBlowupCodimensionOnePointEquiv hp hdim y = some x ↔
      (X.fromSpecResidueField p).ker.blowupToBase y = x := by
  simp only [pointBlowupCodimensionOnePointEquiv, Equiv.coe_fn_mk]
  split_ifs with hy
  · simpa [hy] using (coe_ne_of_ringKrullDim_stalk_eq_two X hdim x).symm
  · simp [Subtype.ext_iff]

/-- The codimension-one point of the blowup corresponding to `none` is the generic point of the
exceptional curve, which lies over `p`. -/
@[simp]
theorem blowupToBase_pointBlowupCodimensionOnePointEquiv_symm_none (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    (X.fromSpecResidueField p).ker.blowupToBase
      ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm none) = p :=
  (pointBlowupCodimensionOnePointEquiv_apply_eq_none_iff hp hdim _).mp (Equiv.apply_symm_apply _ _)

/-- The codimension-one point of the blowup corresponding to `some x` is the generic point of the
strict transform of the prime divisor with generic point `x`, which lies over `x`. -/
@[simp]
theorem blowupToBase_pointBlowupCodimensionOnePointEquiv_symm_some (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (x : CodimensionOnePoint X) :
    (X.fromSpecResidueField p).ker.blowupToBase
      ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm (some x)) = x :=
  (pointBlowupCodimensionOnePointEquiv_apply_eq_some_iff hp hdim _ x).mp
    (Equiv.apply_symm_apply _ _)

end AlgebraicGeometry.Scheme
