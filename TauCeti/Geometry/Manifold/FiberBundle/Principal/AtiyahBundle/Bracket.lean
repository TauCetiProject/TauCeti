/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TransferInstance
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Connection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Section
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Bracket
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.AdjointBundle
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# The bracket of sections of the Atiyah bundle and the bracket defect of a connection

Let `π : P → B` be a smooth principal bundle whose structure group `G` is a real Lie group with Lie
algebra `𝔤`, with Atiyah sequence `0 → ad(P) → TP ⧸ G → TB → 0`, injection
`j [x, ξ] = -[ξ♯(x)]` (`TauCeti.AtiyahBundle.adjointInclusion`) and anchor `[v] ↦ dπ v`
(`TauCeti.AtiyahBundle.anchor`). The smooth sections of `TP ⧸ G` are the invariant vector fields
on the total space of `P` (`TauCeti.AtiyahBundle.invariantVectorFieldsEquiv`).

**The bracket.** The Lie bracket of two invariant vector fields is invariant
(`TauCeti.AtiyahBundle.mfderiv_op_smul_mlieBracket`), by the naturality of the Lie bracket under
the right translations, so the invariant vector fields form a Lie subalgebra of the sections of the
tangent Lie algebroid (`TauCeti.AtiyahBundle.invariantLieSubalgebra`). Transported along the
identification above (`TauCeti.AtiyahBundle.invariantLieSubalgebraEquiv`), this gives a real Lie
algebra structure on the smooth sections of the Atiyah bundle (`TauCeti.AtiyahBundle.instLieRing`,
`TauCeti.AtiyahBundle.instLieAlgebra`), for which the identification is an equivalence of Lie
algebras (`TauCeti.AtiyahBundle.invariantLieSubalgebraLieEquiv`): the invariant field of `⁅s, t⁆` is
the Lie bracket of the invariant fields of `s` and `t`
(`ContMDiffSection.coe_invariantVectorFieldsEquiv_symm_lie`).
Since the invariant field of a section `s` is `π`-related to the vector field `b ↦ anchor (s b)`,
the anchor carries this bracket to the Lie bracket of vector fields on the base
(`ContMDiffSection.anchor_lie_apply`).

**The bracket defect.** A connection form `A` has a horizontal splitting `s : TB → TP ⧸ G` of the
anchor (`TauCeti.AtiyahBundle.horizontalSplitting`). Applied to a smooth vector field `X` on the
base it gives a smooth section `s(X)` of the Atiyah bundle
(`TauCeti.AtiyahBundle.horizontalSplittingSection`), whose invariant field is the horizontal lift
`X^h` (`TauCeti.AtiyahBundle.coe_invariantVectorFieldsEquiv_symm_horizontalSplittingSection`). The
horizontal-field identity `[X^h, Y^h] = [X, Y]^h - (F_A (X^h, Y^h))♯`
(`TauCeti.PrincipalBundle.IsConnectionForm.mlieBracket_horizontalLiftField`) then descends to the
Atiyah bundle as

`⁅s(X), s(Y)⁆ - s([X, Y]) = j (F(X, Y))`

(`TauCeti.AtiyahBundle.lie_horizontalSplittingSection_apply_sub`), where `F` is the curvature
`F_A = dA + ½ [A ∧ A]` read as a two-form on the base with values in `ad(P)`
(`TauCeti.PrincipalBundle.adjointBundleForm`). The curvature measures the failure of the horizontal
splitting to preserve brackets; with the injection `j [x, ξ] = -[ξ♯(x)]` the defect is `+ j (F)`.

## Main definitions

* `TauCeti.AtiyahBundle.invariantLieSubalgebra`: the Lie subalgebra of invariant vector fields.
* `TauCeti.AtiyahBundle.invariantLieSubalgebraEquiv`: its identification with the smooth sections
  of the Atiyah bundle.
* `TauCeti.AtiyahBundle.instLieRing`, `TauCeti.AtiyahBundle.instLieAlgebra`: the Lie algebra of
  smooth sections of the Atiyah bundle.
* `TauCeti.AtiyahBundle.invariantLieSubalgebraLieEquiv`: the identification
  `TauCeti.AtiyahBundle.invariantLieSubalgebraEquiv` as an equivalence of Lie algebras.

## Main results

* `TauCeti.AtiyahBundle.mfderiv_op_smul_mlieBracket`: the bracket of invariant vector fields is
  invariant.
* `ContMDiffSection.anchor_lie_apply`: the anchor preserves brackets.
* `TauCeti.AtiyahBundle.coe_invariantVectorFieldsEquiv_symm_horizontalSplittingSection`: the
  invariant field of `s(X)` is the horizontal lift `X^h`.
* `TauCeti.AtiyahBundle.lie_horizontalSplittingSection_apply_sub`: the bracket defect
  `⁅s(X), s(Y)⁆ - s([X, Y]) = j (F(X, Y))`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 10.18, pp. 98–99 (the Atiyah sequence), §11.1, pp. 99–100 (connections as its
  splittings), and the proof of Theorem 11.2, p. 101 (the curvature as the failure of the
  horizontal lift to preserve brackets).
* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Mathematical
  Society Lecture Note Series 213, Cambridge University Press, 2005, §3.2 (the bracket of the
  Atiyah sequence by invariant vector fields) and §5.2 (the curvature of a connection in a
  transitive Lie algebroid).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set VectorField
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)
open TauCeti.ManifoldTotalSpace (proj)
open TauCeti.PrincipalBundle

namespace TauCeti.AtiyahBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### The Lie algebra of invariant vector fields -/

section Invariant

variable [CompleteSpace EB] [CompleteSpace EG]

/-- **The Lie bracket of invariant vector fields is invariant**: if the smooth vector fields `X`
and `Y` on the total space of `P` are invariant, then `d(R_g) ([X, Y] x) = [X, Y] (x · g)`. -/
theorem mfderiv_op_smul_mlieBracket
    {X Y : Cₛ^∞⟮IB.prod IG; EB × EG,
      (TangentSpace (IB.prod IG) : ManifoldTotalSpace G P → Type _)⟯}
    (hX : X ∈ invariantVectorFields IB IG G P) (hY : Y ∈ invariantVectorFields IB IG G P) (g : G)
    (x : ManifoldTotalSpace G P) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (mlieBracket (IB.prod IG) X Y x) =
      mlieBracket (IB.prod IG) X Y (op g • x) := by
  have : IsManifold (IB.prod IG) (minSmoothness ℝ 2) (ManifoldTotalSpace G P) :=
    .of_le (n := ∞) (by simp)
  exact TauCeti.mfderiv_mlieBracket_of_eventually_related
    (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g) x) (by simp)
    (X.contMDiff.mdifferentiableAt (by simp)) (Y.contMDiff.mdifferentiableAt (by simp))
    (X.contMDiff.mdifferentiableAt (by simp)) (Y.contMDiff.mdifferentiableAt (by simp))
    (Eventually.of_forall (mem_invariantVectorFields.1 hX g))
    (Eventually.of_forall (mem_invariantVectorFields.1 hY g))

variable (IB IG G P) in
/-- The invariant vector fields on the total space of `P`, as a **Lie subalgebra** of the smooth
vector fields, the sections of the tangent Lie algebroid `TauCeti.LieAlgebroid.tangent`. -/
def invariantLieSubalgebra :
    LieSubalgebra ℝ (LieAlgebroid.tangent (IB.prod IG) (ManifoldTotalSpace G P)).Sections where
  toSubmodule := (invariantVectorFields IB IG G P).comap
    ((LieAlgebroid.tangent (IB.prod IG) (ManifoldTotalSpace G P)).sectionsEquiv.restrictScalars
      ℝ).toLinearMap
  lie_mem' {X Y} hX hY := mem_invariantVectorFields.2 fun g x ↦ by
    simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      LieAlgebroid.coe_tangent_sectionsEquiv_lie] using mfderiv_op_smul_mlieBracket hX hY g x

/-- A section of the tangent Lie algebroid lies in the Lie subalgebra of invariant vector fields
exactly when its vector field is invariant. -/
@[simp]
theorem mem_invariantLieSubalgebra_iff
    {X : (LieAlgebroid.tangent (IB.prod IG) (ManifoldTotalSpace G P)).Sections} :
    X ∈ invariantLieSubalgebra IB IG G P ↔
      (LieAlgebroid.tangent (IB.prod IG) (ManifoldTotalSpace G P)).sectionsEquiv X ∈
        invariantVectorFields IB IG G P :=
  Iff.rfl

end Invariant

/-! ### The Lie algebra of sections of the Atiyah bundle -/

variable [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]

variable (IB IG G P) in
/-- **The smooth sections of the Atiyah bundle are the Lie algebra of invariant vector fields**:
the identification `TauCeti.AtiyahBundle.invariantVectorFieldsEquiv`, with the invariant vector
fields read as the Lie subalgebra `TauCeti.AtiyahBundle.invariantLieSubalgebra`. -/
def invariantLieSubalgebraEquiv :
    invariantLieSubalgebra IB IG G P ≃ₗ[ℝ]
      Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯ :=
  (((LieAlgebroid.tangent (IB.prod IG) (ManifoldTotalSpace G P)).sectionsEquiv.restrictScalars
    ℝ).ofSubmodule' (invariantVectorFields IB IG G P)).trans (invariantVectorFieldsEquiv IB IG G P)

/-- The section of the Atiyah bundle of an invariant vector field `Z`, read in the Lie subalgebra
of invariant vector fields, is the section of the invariant vector field `Z`. -/
@[simp]
theorem invariantLieSubalgebraEquiv_apply (Z : invariantLieSubalgebra IB IG G P) :
    invariantLieSubalgebraEquiv IB IG G P Z = invariantVectorFieldsEquiv IB IG G P
      ⟨(LieAlgebroid.tangent (IB.prod IG) (ManifoldTotalSpace G P)).sectionsEquiv Z.val,
        mem_invariantLieSubalgebra_iff.1 Z.property⟩ := by
  -- `invariantLieSubalgebraEquiv` is `ofSubmodule'` followed by `invariantVectorFieldsEquiv`,
  -- and `ofSubmodule'` applies `sectionsEquiv` to the value (`LinearEquiv.ofSubmodule'_apply`,
  -- proved by `rfl`).
  rw [invariantLieSubalgebraEquiv]
  rfl

/-- The vector field of the element of the Lie subalgebra of invariant vector fields corresponding
to a section `s` of the Atiyah bundle is the invariant field of `s`. -/
@[simp]
theorem sectionsEquiv_invariantLieSubalgebraEquiv_symm_apply
    (s : Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯) :
    (LieAlgebroid.tangent (IB.prod IG) (ManifoldTotalSpace G P)).sectionsEquiv
        ((invariantLieSubalgebraEquiv IB IG G P).symm s).val =
      ((invariantVectorFieldsEquiv IB IG G P).symm s).val := by
  -- The inverse applies the inverse of `invariantVectorFieldsEquiv`, then the inverse of
  -- `sectionsEquiv` to the value (`LinearEquiv.ofSubmodule'_symm_apply`, proved by `rfl`).
  rw [invariantLieSubalgebraEquiv]
  exact ((LieAlgebroid.tangent (IB.prod IG) (ManifoldTotalSpace G P)).sectionsEquiv.restrictScalars
    ℝ).apply_symm_apply _

/-- The **Lie ring of smooth sections of the Atiyah bundle**, transported from the Lie subalgebra of
invariant vector fields: the invariant field of `⁅s, t⁆` is the Lie bracket of the invariant fields
of `s` and `t` (`ContMDiffSection.coe_invariantVectorFieldsEquiv_symm_lie`). -/
instance instLieRing : LieRing Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯ :=
  (invariantLieSubalgebraEquiv IB IG G P).symm.toAddEquiv.lieRing

/-- The smooth sections of the Atiyah bundle form a **real Lie algebra**. -/
instance instLieAlgebra :
    LieAlgebra ℝ Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯ :=
  (invariantLieSubalgebraEquiv IB IG G P).symm.lieAlgebra

variable (IB IG G P) in
/-- **The Lie algebra of smooth sections of the Atiyah bundle is the Lie algebra of invariant vector
fields**: the identification `TauCeti.AtiyahBundle.invariantLieSubalgebraEquiv` preserves
brackets. -/
def invariantLieSubalgebraLieEquiv :
    invariantLieSubalgebra IB IG G P ≃ₗ⁅ℝ⁆
      Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯ :=
  ((invariantLieSubalgebraEquiv IB IG G P).symm.lieEquiv ℝ).symm

/-- The Lie algebra equivalence `invariantLieSubalgebraLieEquiv` has the same values as the linear
equivalence `invariantLieSubalgebraEquiv`. -/
@[simp]
theorem invariantLieSubalgebraLieEquiv_apply (Z : invariantLieSubalgebra IB IG G P) :
    invariantLieSubalgebraLieEquiv IB IG G P Z = invariantLieSubalgebraEquiv IB IG G P Z := by
  rw [invariantLieSubalgebraLieEquiv, LinearEquiv.lieEquiv_symm_apply, LinearEquiv.symm_symm]

/-- The inverse of the Lie algebra equivalence `invariantLieSubalgebraLieEquiv` has the same values
as the inverse of the linear equivalence `invariantLieSubalgebraEquiv`. -/
@[simp]
theorem invariantLieSubalgebraLieEquiv_symm_apply
    (s : Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯) :
    (invariantLieSubalgebraLieEquiv IB IG G P).symm s =
      (invariantLieSubalgebraEquiv IB IG G P).symm s := by
  rw [invariantLieSubalgebraLieEquiv, LieEquiv.symm_symm, LinearEquiv.lieEquiv_apply]

/-- **The invariant field of a bracket** is the Lie bracket of the invariant fields. -/
@[simp]
theorem _root_.ContMDiffSection.coe_invariantVectorFieldsEquiv_symm_lie
    (s t : Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯) :
    ⇑((invariantVectorFieldsEquiv IB IG G P).symm ⁅s, t⁆).val =
      mlieBracket (IB.prod IG) ((invariantVectorFieldsEquiv IB IG G P).symm s).val
        ((invariantVectorFieldsEquiv IB IG G P).symm t).val := by
  simp only [← sectionsEquiv_invariantLieSubalgebraEquiv_symm_apply,
    ← invariantLieSubalgebraLieEquiv_symm_apply, LieEquiv.map_lie, LieSubalgebra.coe_bracket,
    LieAlgebroid.coe_tangent_sectionsEquiv_lie]

/-- The bracket of two sections takes at `π x` the class of the bracket of their invariant fields
at `x`. -/
theorem _root_.ContMDiffSection.lie_apply_proj
    (s t : Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯)
    (x : ManifoldTotalSpace G P) :
    ⁅s, t⁆ (proj G P x) = mk IB IG x (mlieBracket (IB.prod IG)
      ((invariantVectorFieldsEquiv IB IG G P).symm s).val
        ((invariantVectorFieldsEquiv IB IG G P).symm t).val x) := by
  rw [← s.coe_invariantVectorFieldsEquiv_symm_lie, ← invariantVectorFieldsEquiv_apply_proj,
    LinearEquiv.apply_symm_apply]

/-- **The anchor preserves brackets**: the anchor of `⁅s, t⁆` is the Lie bracket of the vector
fields `b ↦ anchor (s b)` and `b ↦ anchor (t b)` on the base. -/
theorem _root_.ContMDiffSection.anchor_lie_apply
    (s t : Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯) (b : B) :
    anchor b (⁅s, t⁆ b) =
      mlieBracket IB (fun b ↦ anchor b (s b)) (fun b ↦ anchor b (t b)) b := by
  have : IsManifold IB (minSmoothness ℝ 2) B := .of_le (n := ∞) (by simp)
  have : IsManifold (IB.prod IG) (minSmoothness ℝ 2) (ManifoldTotalSpace G P) :=
    .of_le (n := ∞) (by simp)
  -- The invariant field of a section `r` is `π`-related to its anchor field.
  have hrel (r : Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯)
      (y : ManifoldTotalSpace G P) :
      mfderiv (IB.prod IG) IB (proj G P) y
          (((invariantVectorFieldsEquiv IB IG G P).symm r).val y) =
        anchor (proj G P y) (r (proj G P y)) := by
    rw [invariantVectorFieldsEquiv_symm_apply, ← anchor_mk,
      ContinuousLinearEquiv.apply_symm_apply]
  have hanchor (r : Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯) :
      MDiffAt (T% (fun b ↦ anchor b (r b))) b :=
    ((contMDiff_anchor IB IG G P).comp r.contMDiff b).mdifferentiableAt (by simp)
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  rw [s.lie_apply_proj, anchor_mk]
  exact TauCeti.mfderiv_mlieBracket_of_eventually_related
    (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x) (by simp)
    ((ContMDiffSection.contMDiff _ x).mdifferentiableAt (by simp))
    ((ContMDiffSection.contMDiff _ x).mdifferentiableAt (by simp)) (hanchor s) (hanchor t)
    (Eventually.of_forall (hrel s)) (Eventually.of_forall (hrel t))

/-! ### The bracket defect of the horizontal splitting -/

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The invariant field of the horizontal splitting of a vector field is its horizontal lift**:
the invariant vector field of `s(X)` is `X^h`. -/
@[simp]
theorem coe_invariantVectorFieldsEquiv_symm_horizontalSplittingSection
    (hA : IsConnectionForm A) (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) :
    ⇑((invariantVectorFieldsEquiv IB IG G P).symm (horizontalSplittingSection hA X)).val =
      hA.isEhresmannConnection.horizontalLiftField X := by
  funext x
  have h := horizontalSplitting_mfderiv_proj hA
    (hA.isEhresmannConnection.horizontalLiftField_mem X x)
  rw [IsEhresmannConnection.mfderiv_horizontalLiftField] at h
  rw [invariantVectorFieldsEquiv_symm_apply, horizontalSplittingSection_apply, h,
    ContinuousLinearEquiv.symm_apply_apply]

variable [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- **The bracket defect of the horizontal splitting.** For a connection form `A` with curvature
`F_A = dA + ½ [A ∧ A]`, read as the `ad(P)`-valued two-form `F` on the base, and smooth vector
fields `X` and `Y` on the base, the horizontal splitting `s` satisfies
`⁅s(X), s(Y)⁆ - s([X, Y]) = j (F(X, Y))`, where `j` is the inclusion of the adjoint bundle. -/
theorem lie_horizontalSplittingSection_apply_sub
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (X Y : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) (b : B) :
    ⁅horizontalSplittingSection hA X, horizontalSplittingSection hA Y⁆ b -
        horizontalSplitting IB A b (mlieBracket IB X Y b) =
      adjointInclusion b (adjointBundleForm IB (gaugeCurvature β A) b ![X b, Y b]) := by
  set hD := hA.isEhresmannConnection
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  -- The horizontal lift of `[X, Y]` has class `s ([X, Y])`.
  have hXY :=
    horizontalSplitting_mfderiv_proj hA (hD.horizontalLiftField_mem (mlieBracket IB X Y) x)
  rw [IsEhresmannConnection.mfderiv_horizontalLiftField] at hXY
  -- The curvature of the base is read off the horizontal lifts of `X` and `Y`.
  have hv : (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x
      (![hD.horizontalLiftField X x, hD.horizontalLiftField Y x] i)) =
        ![X (proj G P x), Y (proj G P x)] := by
    ext i
    fin_cases i <;> simp
  have hF := adjointBundleForm_proj_apply_mfderiv (hA.isAdTensorialForm_gaugeCurvature hβ) x
    ![hD.horizontalLiftField X x, hD.horizontalLiftField Y x]
  rw [hv] at hF
  rw [ContMDiffSection.lie_apply_proj,
    coe_invariantVectorFieldsEquiv_symm_horizontalSplittingSection,
    coe_invariantVectorFieldsEquiv_symm_horizontalSplittingSection,
    hA.mlieBracket_horizontalLiftField β (X.contMDiff.mdifferentiableAt (by simp))
      (Y.contMDiff.mdifferentiableAt (by simp)), map_sub, ← hXY, sub_sub_cancel_left, hF]
  exact (adjointInclusion_mk x _).symm

end TauCeti.AtiyahBundle
