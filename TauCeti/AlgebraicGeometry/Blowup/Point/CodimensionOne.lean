/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Small
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Reduced
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.GenericPoint
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Topology.KrullDimension.Basic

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
transforms of the old components and one new exceptional component. With their reduced
structures, these prime divisors are the exceptional divisor `E` itself and the strict transforms
of the reduced prime divisors of `X`, cut out by the kernels of the induced maps of blowups.

Since the exceptional curve has dimension one, the points of `Bl_p X` have codimension at most two
when those of `X` do. Separately, for every point `p` other than the generic point of an integral
scheme `X`, the blowup is an isomorphism over the generic point of `X`, so it maps generic point to
generic point.

## Main results

* `IdealSheafData.mem_isoLocus_blowupToBase_ker_fromSpecResidueField`: the blowup at a closed
  point `p` is an isomorphism over every point other than `p`.
* `IdealSheafData.existsUnique_blowupToBase_ker_fromSpecResidueField_apply_eq`: every point other
  than `p` has exactly one point above it; this holds for every closed point `p`. Its residue
  degree is one (`IdealSheafData.residueDegree_blowupToBase_ker_fromSpecResidueField_eq_one`).
* `IdealSheafData.existsUnique_codimensionOnePoint_blowupToBase_ker_fromSpecResidueField_eq`:
  exactly one codimension-one point of the blowup lies above `p`, the generic point of the
  exceptional curve.
* `AlgebraicGeometry.Scheme.pointBlowupCodimensionOnePointEquiv`: the codimension-one points of
  the blowup are those of `X` and one more.
* `AlgebraicGeometry.Scheme.vanishingIdeal_closure_pointBlowupCodimensionOnePointEquiv_symm_none`
  and
  `AlgebraicGeometry.Scheme.vanishingIdeal_closure_pointBlowupCodimensionOnePointEquiv_symm_some`:
  the reduced prime divisors of the blowup are the exceptional divisor and the strict transforms.
* `IdealSheafData.isDivisorial_blowupToBase_ker_fromSpecResidueField`: the blowup of a locally
  Noetherian scheme along the reduced closure of any point of codimension at least two, for example
  at a closed point of a surface, is divisorial, so it is not small.
* `IdealSheafData.coheight_blowup_ker_fromSpecResidueField_le_two`: point blowups of a scheme whose
  points have codimension at most two again have this property.
* `AlgebraicGeometry.Scheme.finite_preimage_singleton_subschemeι_comp_blowupToBase`: a prime
  divisor of the blowup other than the exceptional curve meets every fibre of the blowup in
  finitely many points.
* `AlgebraicGeometry.Scheme.isFinite_subschemeMap_blowupToBase`: such a prime divisor is finite
  over every closed subscheme of `X` containing its image.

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

/-- The blowup at a closed point `p` is an isomorphism over every point other than `p`. -/
theorem mem_isoLocus_blowupToBase_ker_fromSpecResidueField
    (hp : IsClosed ({p} : Set X)) {x : X} (hx : x ≠ p) :
    x ∈ (X.fromSpecResidueField p).ker.blowupToBase.isoLocus :=
  (X.fromSpecResidueField p).ker.blowupToBase.mem_isoLocus_iff_notMem_centre.mpr fun h ↦ hx <| by
    simpa [Scheme.support_ker_fromSpecResidueField_of_isClosed hp] using
      (X.fromSpecResidueField p).ker.centre_blowupToBase_subset h

/-- The blowup at a closed point `p` has residue degree one at every point not lying over `p`. -/
theorem residueDegree_blowupToBase_ker_fromSpecResidueField_eq_one (hp : IsClosed ({p} : Set X))
    {y : (X.fromSpecResidueField p).ker.blowup}
    (hy : (X.fromSpecResidueField p).ker.blowupToBase y ≠ p) :
    (X.fromSpecResidueField p).ker.blowupToBase.residueDegree y = 1 :=
  have := (X.fromSpecResidueField p).ker.blowupToBase.le_isoLocus_iff.mp le_rfl
  (X.fromSpecResidueField p).ker.blowupToBase.residueDegree_eq_one_of_isIso_morphismRestrict
    (mem_isoLocus_blowupToBase_ker_fromSpecResidueField hp hy)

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

/-- The blowup of an integral scheme at a point `p` other than its generic point, when integral,
maps its generic point to the generic point of `X`. -/
theorem blowupToBase_ker_fromSpecResidueField_genericPoint [IsIntegral X]
    [IsIntegral (X.fromSpecResidueField p).ker.blowup] (hne : genericPoint X ≠ p) :
    (X.fromSpecResidueField p).ker.blowupToBase
      (genericPoint (X.fromSpecResidueField p).ker.blowup) = genericPoint X := by
  -- The blowup is an isomorphism over the generic point, which lies outside the closure of `p`.
  have hc : genericPoint X ∉ (X.fromSpecResidueField p).ker.support := by
    rw [Scheme.ker_fromSpecResidueField_eq_vanishingIdeal, ← SetLike.mem_coe,
      coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk, ← specializes_iff_mem_closure]
    exact fun h ↦ hne (h.antisymm ((genericPoint_spec X).specializes (Set.mem_univ p))).eq.symm
  exact isDominant_iff_genericPoint_eq.mp
    ((X.fromSpecResidueField p).ker.blowupToBase.isDominant_of_mem_isoLocus
      ((X.fromSpecResidueField p).ker.blowupToBase.mem_isoLocus_iff_notMem_centre.mpr
        fun h ↦ hc ((X.fromSpecResidueField p).ker.centre_blowupToBase_subset h)))

/-- **Point blowups are divisorial.** The blowup of a locally Noetherian scheme along the reduced
closure of a point `p` of codimension at least two contracts a prime divisor, a component of the
exceptional divisor. In particular it is not small, although `p` has codimension at least two in
`X`. For a closed point `p` this is the blowup at `p`. -/
theorem isDivisorial_blowupToBase_ker_fromSpecResidueField [IsLocallyNoetherian X]
    (hp : 2 ≤ coheight p) : IsDivisorial (X.fromSpecResidueField p).ker.blowupToBase := by
  have hsupp : ((X.fromSpecResidueField p).ker.support : Set X) = closure {p} := by
    rw [Scheme.ker_fromSpecResidueField_eq_vanishingIdeal, coe_support_vanishingIdeal,
      TopologicalSpace.Closeds.coe_mk]
  let P := (X.fromSpecResidueField p).ker
  have hmem (x : X) : x ∈ P.support ↔ p ⤳ x := by
    rw [specializes_iff_mem_closure, ← hsupp, SetLike.mem_coe]
  have hcomap (y : P.blowup) : y ∈ (P.comap P.blowupToBase).support ↔ p ⤳ P.blowupToBase y := by
    rw [← hmem, ← SetLike.mem_coe, support_comap, TopologicalSpace.Closeds.coe_preimage,
      Set.mem_preimage, SetLike.mem_coe]
  -- A generization of `p` other than `p` lies outside the closure of `p`, so this closure has empty
  -- interior and the blowup is surjective.
  have hint : interior (P.support : Set X) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hpx := ((hmem x).mp (interior_subset hx)).mem_open isOpen_interior hx
    have hmax : IsMax p := fun q hq ↦ Scheme.le_iff_specializes.mpr <| (hmem q).mp <|
      interior_subset ((Scheme.le_iff_specializes.mp hq).mem_open isOpen_interior hpx)
    simp [hmax.coheight_eq_zero] at hp
  have := IsModification.of_witness _ (witness_blowupToBase hint)
  have : IsLocallyNoetherian P.blowup := LocallyOfFiniteType.isLocallyNoetherian P.blowupToBase
  -- Some component of the exceptional divisor passes through a point over `p`. It lies over `p`.
  obtain ⟨y, hy⟩ := P.blowupToBase.surjective p
  obtain ⟨w, hw, hwy⟩ :=
    P.isEffectiveCartier_comap_blowupToBase.mem_support_iff_exists_codimensionOnePoint.mp
      ((hcomap y).mpr (hy ▸ specializes_rfl))
  have hwp : P.blowupToBase w = p :=
    ((hy ▸ hwy.map P.blowupToBase.continuous).antisymm ((hcomap w).mp hw)).eq
  refine ⟨w, P.blowupToBase.mem_exceptionalLocus_iff.mpr fun h ↦ ?_, w.property⟩
  have h1 := P.blowupToBase.coheight_apply_of_mem_isoLocus h
  rw [hwp, w.property] at h1
  norm_num [h1] at hp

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

/-- **Point blowups keep codimensions at most two.** If every point of `X` has codimension at most
two, so has every point of the blowup of `X` at a closed point `p` whose local ring is regular of
dimension two. -/
theorem coheight_blowup_ker_fromSpecResidueField_le_two (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (hX : ∀ x : X, coheight x ≤ 2)
    (y : (X.fromSpecResidueField p).ker.blowup) : coheight y ≤ 2 := by
  -- Above `p` lies the exceptional curve, an effective Cartier divisor of dimension one; away from
  -- `p` the blowup is a local isomorphism.
  by_cases hy : (X.fromSpecResidueField p).ker.blowupToBase y = p
  · have : IsLocallyNoetherian (X.fromSpecResidueField p).ker.blowup :=
      LocallyOfFiniteType.isLocallyNoetherian (X.fromSpecResidueField p).ker.blowupToBase
    have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim
    obtain ⟨w, rfl⟩ : y ∈ Set.range ((X.fromSpecResidueField p).ker.comap
        (X.fromSpecResidueField p).ker.blowupToBase).subschemeι := by
      rw [range_subschemeι,
        (X.fromSpecResidueField p).ker.blowupToBase.coe_support_comap_ker_fromSpecResidueField hp]
      exact hy
    -- The local ring of `E` at `w` has dimension at most `dim E = 1`.
    have hw := TauCeti.coheight_le_topologicalKrullDim w
    rw [hE.topologicalKrullDim_subscheme, ← ringKrullDim_stalk_eq_coheight] at hw
    have hwy := ringKrullDim_stalk_eq_coheight (((X.fromSpecResidueField p).ker.comap
      (X.fromSpecResidueField p).ker.blowupToBase).subschemeι w)
    rw [← hE.isEffectiveCartier.ringKrullDim_stalk_subscheme_add_one w] at hwy
    -- `coheight y = dim 𝒪_{E,w} + 1 ≤ 1 + 1 = 2`, computed in `WithBot ℕ∞`.
    rw [← WithBot.coe_le_coe, ← hwy, WithBot.coe_ofNat]
    calc _ ≤ (1 : WithBot ℕ∞) + 1 := by gcongr
      _ = 2 := one_add_one_eq_two
  · rw [← coheight_blowupToBase_ker_fromSpecResidueField_apply hp hy]
    exact hX _

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme

open IdealSheafData

variable (X : Scheme.{u}) [IsLocallyNoetherian X] {p : X} [IsRegularLocalRing (X.presheaf.stalk p)]

/-- **The prime divisors of a point blowup.** Let `p` be a closed point of a locally Noetherian
scheme `X` whose local ring is regular of dimension two. The codimension-one points of the blowup
`Bl_p X` correspond to `Option` of those of `X`. The generic point of the exceptional curve, the
only codimension-one point over `p`, goes to `none`; every other codimension-one point goes to its
image, of which it is the only preimage. -/
def pointBlowupCodimensionOnePointEquiv (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup ≃
      Option (CodimensionOnePoint X) :=
  have hne : ringKrullDim (X.presheaf.stalk p) ≠ 1 := by rw [hdim]; decide
  { toFun y :=
      haveI := Classical.dec ((X.fromSpecResidueField p).ker.blowupToBase y = p)
      if hy : (X.fromSpecResidueField p).ker.blowupToBase y = p then none else
        some ⟨_, (coheight_blowupToBase_ker_fromSpecResidueField_apply hp hy).trans y.property⟩
    invFun x := x.elim
      (existsUnique_codimensionOnePoint_blowupToBase_ker_fromSpecResidueField_eq hp
        hdim).exists.choose
      fun x ↦
        have h := (existsUnique_blowupToBase_ker_fromSpecResidueField_apply_eq hp
          (x.coe_ne_of_ringKrullDim_stalk_ne_one hne)).exists.choose_spec
        ⟨_, (coheight_blowupToBase_ker_fromSpecResidueField_apply hp
          (by rw [h]; exact x.coe_ne_of_ringKrullDim_stalk_ne_one hne)).symm.trans
            ((congrArg coheight h).trans x.property)⟩
    left_inv y := by
      by_cases hy : (X.fromSpecResidueField p).ker.blowupToBase y = p
      · simp only [hy, dite_true, Option.elim_none]
        exact (existsUnique_codimensionOnePoint_blowupToBase_ker_fromSpecResidueField_eq
          hp hdim).unique (existsUnique_codimensionOnePoint_blowupToBase_ker_fromSpecResidueField_eq
            hp hdim).exists.choose_spec hy
      · simp only [hy, dite_false, Option.elim_some]
        have hx := CodimensionOnePoint.coe_ne_of_ringKrullDim_stalk_ne_one
          ⟨_, (coheight_blowupToBase_ker_fromSpecResidueField_apply hp hy).trans y.property⟩ hne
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
        have hx := x.coe_ne_of_ringKrullDim_stalk_ne_one hne
        simp only [Option.elim_some,
          (existsUnique_blowupToBase_ker_fromSpecResidueField_apply_eq hp hx).exists.choose_spec,
          hx, dite_false] }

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
  · simpa [hy] using (x.coe_ne_of_ringKrullDim_stalk_ne_one (by rw [hdim]; decide)).symm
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

/-- The prime divisor of the blowup corresponding to `none`, with its reduced structure, is the
exceptional divisor. -/
theorem vanishingIdeal_closure_pointBlowupCodimensionOnePointEquiv_symm_none
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    vanishingIdeal ⟨closure {((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm none :
        (X.fromSpecResidueField p).ker.blowup)}, isClosed_closure⟩ =
      (X.fromSpecResidueField p).ker.comap (X.fromSpecResidueField p).ker.blowupToBase := by
  have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim
  have := hE.isIntegral_subscheme
  rw [eq_subschemeι_genericPoint_of_blowupToBase_ker_fromSpecResidueField_eq hp hdim _
    (blowupToBase_pointBlowupCodimensionOnePointEquiv_symm_none hp hdim)]
  exact vanishingIdeal_closure_subschemeι_genericPoint _

/-- The prime divisor of the blowup corresponding to `some x`, with its reduced structure, is the
strict transform of the reduced closure of `x`: the kernel of the induced morphism from the
blowup of that closure. -/
theorem vanishingIdeal_closure_pointBlowupCodimensionOnePointEquiv_symm_some
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (x : CodimensionOnePoint X) :
    vanishingIdeal ⟨closure {((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm (some x) :
        (X.fromSpecResidueField p).ker.blowup)}, isClosed_closure⟩ =
      ((X.fromSpecResidueField p).ker.blowupMap
        (vanishingIdeal ⟨closure {(x : X)}, isClosed_closure⟩).subschemeι).ker := by
  have hx := blowupToBase_pointBlowupCodimensionOnePointEquiv_symm_some hp hdim x
  have hnot : ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm (some x) :
      (X.fromSpecResidueField p).ker.blowup) ∉ ((X.fromSpecResidueField p).ker.comap
        (X.fromSpecResidueField p).ker.blowupToBase).support := by
    rw [← SetLike.mem_coe,
      (X.fromSpecResidueField p).ker.blowupToBase.coe_support_comap_ker_fromSpecResidueField hp,
      Set.mem_preimage, Set.mem_singleton_iff, hx]
    exact x.coe_ne_of_ringKrullDim_stalk_ne_one (by rw [hdim]; decide)
  have h := (X.fromSpecResidueField p).ker.ker_blowupMap_vanishingIdeal_closure_singleton hnot
  rw [hx] at h
  exact h.symm

/-- **Strict transforms meet the fibres of a point blowup in finitely many points.** Let `C′` be
the reduced closure of a codimension-one point `y` of the blowup `π : Bl_p X ⟶ X` not lying over
`p`. Then `C′` meets every fibre of `π` in finitely many points. -/
theorem finite_preimage_singleton_subschemeι_comp_blowupToBase (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (y : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup)
    (hy : (X.fromSpecResidueField p).ker.blowupToBase y ≠ p) (x : X) :
    (⇑((vanishingIdeal ⟨closure {(y : (X.fromSpecResidueField p).ker.blowup)},
      isClosed_closure⟩).subschemeι ≫ (X.fromSpecResidueField p).ker.blowupToBase) ⁻¹'
        {x}).Finite := by
  let I := vanishingIdeal (X := (X.fromSpecResidueField p).ker.blowup)
    ⟨closure {(y : (X.fromSpecResidueField p).ker.blowup)}, isClosed_closure⟩
  -- Away from `p` the blowup is injective; over `p` these points lie in the intersection of `C′`
  -- with the exceptional curve `E ≅ ℙ¹`, a closed subset of `E` missing its generic point.
  by_cases hx : x = p
  · subst hx
    let E := (X.fromSpecResidueField x).ker.comap (X.fromSpecResidueField x).ker.blowupToBase
    have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint x hp hdim
    have := hE.isIntegral_subscheme
    -- `E ≅ ℙ¹` is a Noetherian curve.
    have := hE.isNoetherian_subscheme
    -- The points of `E` in `C′` form a closed subset missing the generic point of `E`.
    let T : Set E.subscheme :=
      E.subschemeι ⁻¹' closure {(y : (X.fromSpecResidueField x).ker.blowup)}
    have hgen : E.subschemeι (genericPoint E.subscheme) =
        ((X.pointBlowupCodimensionOnePointEquiv hp hdim).symm none :
          (X.fromSpecResidueField x).ker.blowup) :=
      (eq_subschemeι_genericPoint_of_blowupToBase_ker_fromSpecResidueField_eq hp hdim _
        (blowupToBase_pointBlowupCodimensionOnePointEquiv_symm_none hp hdim)).symm
    have hT : T.Finite :=
      TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem
        hE.topologicalKrullDim_subscheme.le (isClosed_closure.preimage E.subschemeι.continuous)
        fun hz ↦ hy <| by
          rw [CodimensionOnePoint.eq_of_specializes (y := y)
            (x := (X.pointBlowupCodimensionOnePointEquiv hp hdim).symm none)
            (by rw [← hgen]; exact specializes_iff_mem_closure.mpr hz),
            blowupToBase_pointBlowupCodimensionOnePointEquiv_symm_none]
    refine Set.Finite.of_finite_image ((hT.image E.subschemeι).subset ?_)
      I.subschemeι.isClosedEmbedding.injective.injOn
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz⟩ : I.subschemeι w ∈ Set.range E.subschemeι := by
      rw [range_subschemeι,
        (X.fromSpecResidueField x).ker.blowupToBase.coe_support_comap_ker_fromSpecResidueField hp]
      exact hw
    refine ⟨z, ?_, hz⟩
    simp only [T, Set.mem_preimage]
    rw [hz, ← TopologicalSpace.Closeds.coe_mk (closure _) isClosed_closure,
      ← coe_support_vanishingIdeal,
      ← range_subschemeι]
    exact Set.mem_range_self w
  · -- Away from `p`: the blowup is injective over `x`.
    refine Set.Subsingleton.finite fun w₁ h₁ w₂ h₂ ↦ I.subschemeι.isClosedEmbedding.injective <|
      Hom.subsingleton_preimage_singleton_of_mem_isoLocus _
        (mem_isoLocus_blowupToBase_ker_fromSpecResidueField hp hx) h₁ h₂

/-- **Strict transforms are finite over their images.** Let `C′` be the reduced closure of a
codimension-one point `y` of the blowup `π : Bl_p X ⟶ X` not lying over `p`, and let `C` be a
closed subscheme of `X` containing the image of `C′`. Then the morphism `C′ ⟶ C` induced by `π` is
finite. -/
theorem isFinite_subschemeMap_blowupToBase (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (y : CodimensionOnePoint (X.fromSpecResidueField p).ker.blowup)
    (hy : (X.fromSpecResidueField p).ker.blowupToBase y ≠ p) (J : X.IdealSheafData)
    (hle : J ≤ (vanishingIdeal ⟨closure {(y : (X.fromSpecResidueField p).ker.blowup)},
      isClosed_closure⟩).map (X.fromSpecResidueField p).ker.blowupToBase) :
    IsFinite (subschemeMap _ J (X.fromSpecResidueField p).ker.blowupToBase hle) := by
  -- The induced morphism is proper, and its fibres are finite.
  let g := subschemeMap _ J (X.fromSpecResidueField p).ker.blowupToBase hle
  have : IsProper (g ≫ J.subschemeι) := by
    rw [subschemeMap_subschemeι]; infer_instance
  have : IsProper g := IsProper.of_comp g J.subschemeι
  have : LocallyQuasiFinite g := LocallyQuasiFinite.of_finite_preimage_singleton g fun z ↦
    (finite_preimage_singleton_subschemeι_comp_blowupToBase hp hdim y hy
      (J.subschemeι z)).subset fun w hw ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hw ⊢
        rw [← hw, ← Scheme.Hom.comp_apply, ← subschemeMap_subschemeι _ _ _ hle,
          Scheme.Hom.comp_apply]
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

end AlgebraicGeometry.Scheme
