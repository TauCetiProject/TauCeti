/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Connection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Section
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Bracket
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.AdjointBundle
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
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
the right translations. Through the identification above this gives a real Lie algebra structure on
the smooth sections of the Atiyah bundle (`TauCeti.AtiyahBundle.instLieRing`,
`TauCeti.AtiyahBundle.instLieAlgebra`): the invariant field of `⁅s, t⁆` is the Lie bracket of
the invariant fields of `s` and `t`
(`TauCeti.AtiyahBundle.coe_invariantVectorFieldsEquiv_symm_lie`).
Since the invariant field of a section `s` is `π`-related to the vector field `b ↦ anchor (s b)`,
the anchor carries this bracket to the Lie bracket of vector fields on the base
(`TauCeti.AtiyahBundle.anchor_lie_apply`).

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

* `TauCeti.AtiyahBundle.instLieRing`, `TauCeti.AtiyahBundle.instLieAlgebra`: the Lie algebra of
  smooth sections of the Atiyah bundle.
* `TauCeti.AtiyahBundle.horizontalSplittingSection`: the section `s(X)` of the Atiyah bundle of a
  vector field `X` on the base, for the horizontal splitting `s` of a connection form.

## Main results

* `TauCeti.AtiyahBundle.mfderiv_op_smul_mlieBracket`: the bracket of invariant vector fields is
  invariant.
* `TauCeti.AtiyahBundle.anchor_lie_apply`: the anchor preserves brackets.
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
  [IsManifold IB ∞ B] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P IB IG] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]

/-! ### The bracket of invariant vector fields -/

/-- **The Lie bracket of invariant vector fields is invariant**: if the smooth vector fields `X`
and `Y` on the total space of `P` are invariant, then `d(R_g) ([X, Y] x) = [X, Y] (x · g)`. -/
theorem mfderiv_op_smul_mlieBracket
    {X Y : Cₛ^∞⟮IB.prod IG; EB × EG,
      (TangentSpace (IB.prod IG) : ManifoldTotalSpace G P → Type _)⟯}
    (hX : X ∈ invariantVectorFields IB IG G P) (hY : Y ∈ invariantVectorFields IB IG G P) (g : G)
    (x : ManifoldTotalSpace G P) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (mlieBracket (IB.prod IG) X Y x) =
      mlieBracket (IB.prod IG) X Y (op g • x) := by
  have : CompleteSpace EB := FiniteDimensional.completeSpace ℝ EB
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : IsManifold (IB.prod IG) (minSmoothness ℝ 2) (ManifoldTotalSpace G P) :=
    .of_le (n := ∞) (by simp)
  exact TauCeti.mfderiv_mlieBracket_of_eventually_related
    (contMDiff_const_smul (I := IB.prod IG) (n := ∞) (op g) x) (by simp)
    (X.contMDiff.mdifferentiableAt (by simp)) (Y.contMDiff.mdifferentiableAt (by simp))
    (X.contMDiff.mdifferentiableAt (by simp)) (Y.contMDiff.mdifferentiableAt (by simp))
    (Eventually.of_forall (mem_invariantVectorFields.1 hX g))
    (Eventually.of_forall (mem_invariantVectorFields.1 hY g))

/-! ### The Lie algebra of sections of the Atiyah bundle -/

/-- The **bracket of smooth sections of the Atiyah bundle**: the section of the Lie bracket of
their invariant vector fields (`TauCeti.AtiyahBundle.coe_invariantVectorFieldsEquiv_symm_lie`). -/
instance instBracket :
    Bracket Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯
      Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯ where
  bracket s t :=
    letI X := ((invariantVectorFieldsEquiv IB IG G P).symm s).val
    letI Y := ((invariantVectorFieldsEquiv IB IG G P).symm t).val
    invariantVectorFieldsEquiv IB IG G P ⟨⟨mlieBracket (IB.prod IG) X Y, by
        have : CompleteSpace EB := FiniteDimensional.completeSpace ℝ EB
        have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
        exact contMDiff_mlieBracket X.contMDiff Y.contMDiff⟩,
      mem_invariantVectorFields.2 (mfderiv_op_smul_mlieBracket
        ((invariantVectorFieldsEquiv IB IG G P).symm s).property
        ((invariantVectorFieldsEquiv IB IG G P).symm t).property)⟩

/-- **The invariant field of a bracket** is the Lie bracket of the invariant fields. -/
@[simp]
theorem coe_invariantVectorFieldsEquiv_symm_lie
    (s t : Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯) :
    ⇑((invariantVectorFieldsEquiv IB IG G P).symm ⁅s, t⁆).val =
      mlieBracket (IB.prod IG) ((invariantVectorFieldsEquiv IB IG G P).symm s).val
        ((invariantVectorFieldsEquiv IB IG G P).symm t).val := by
  -- Unfold the bracket: it is the section of a field whose underlying function is the Lie bracket.
  rw [Bracket.bracket, instBracket, LinearEquiv.symm_apply_apply]
  rfl

/-- The bracket of two sections takes at `π x` the class of the bracket of their invariant fields
at `x`. -/
theorem lie_apply_proj (s t : Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯)
    (x : ManifoldTotalSpace G P) :
    ⁅s, t⁆ (proj G P x) = mk IB IG x (mlieBracket (IB.prod IG)
      ((invariantVectorFieldsEquiv IB IG G P).symm s).val
        ((invariantVectorFieldsEquiv IB IG G P).symm t).val x) := by
  rw [← coe_invariantVectorFieldsEquiv_symm_lie, ← invariantVectorFieldsEquiv_apply_proj,
    LinearEquiv.apply_symm_apply]

/-- The **Lie ring of smooth sections of the Atiyah bundle**, whose bracket is that of the
invariant vector fields. -/
instance instLieRing : LieRing Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯ where
  add_lie s t u := (invariantVectorFieldsEquiv IB IG G P).symm.injective <| Subtype.ext <|
    ContMDiffSection.ext fun x ↦ by
      simp only [coe_invariantVectorFieldsEquiv_symm_lie, map_add, Submodule.coe_add,
        ContMDiffSection.coe_add, Pi.add_apply]
      exact mlieBracket_add_left ((ContMDiffSection.contMDiff _ x).mdifferentiableAt (by simp))
        ((ContMDiffSection.contMDiff _ x).mdifferentiableAt (by simp))
  lie_add s t u := (invariantVectorFieldsEquiv IB IG G P).symm.injective <| Subtype.ext <|
    ContMDiffSection.ext fun x ↦ by
      simp only [coe_invariantVectorFieldsEquiv_symm_lie, map_add, Submodule.coe_add,
        ContMDiffSection.coe_add, Pi.add_apply]
      exact mlieBracket_add_right ((ContMDiffSection.contMDiff _ x).mdifferentiableAt (by simp))
        ((ContMDiffSection.contMDiff _ x).mdifferentiableAt (by simp))
  lie_self s := (invariantVectorFieldsEquiv IB IG G P).symm.injective <| Subtype.ext <|
    ContMDiffSection.ext fun x ↦ by
      simp only [coe_invariantVectorFieldsEquiv_symm_lie, map_zero, ZeroMemClass.coe_zero,
        ContMDiffSection.coe_zero, Pi.zero_apply, mlieBracket_self]
  leibniz_lie s t u := (invariantVectorFieldsEquiv IB IG G P).symm.injective <| Subtype.ext <|
    ContMDiffSection.ext fun x ↦ by
      have : CompleteSpace EB := FiniteDimensional.completeSpace ℝ EB
      have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
      have : IsManifold (IB.prod IG) (minSmoothness ℝ 3) (ManifoldTotalSpace G P) :=
        .of_le (n := ∞) (by simp)
      simp only [coe_invariantVectorFieldsEquiv_symm_lie, map_add, Submodule.coe_add,
        ContMDiffSection.coe_add, Pi.add_apply]
      exact leibniz_identity_mlieBracket_apply ((ContMDiffSection.contMDiff _ x).of_le (by simp))
        ((ContMDiffSection.contMDiff _ x).of_le (by simp))
        ((ContMDiffSection.contMDiff _ x).of_le (by simp))

/-- The smooth sections of the Atiyah bundle form a **real Lie algebra**. -/
instance instLieAlgebra :
    LieAlgebra ℝ Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯ where
  lie_smul c s t := (invariantVectorFieldsEquiv IB IG G P).symm.injective <| Subtype.ext <|
    ContMDiffSection.ext fun x ↦ by
      simp only [coe_invariantVectorFieldsEquiv_symm_lie, map_smul, Submodule.coe_smul,
        ContMDiffSection.coe_smul, Pi.smul_apply]
      exact mlieBracket_const_smul_right
        ((ContMDiffSection.contMDiff _ x).mdifferentiableAt (by simp))

/-- **The anchor preserves brackets**: the anchor of `⁅s, t⁆` is the Lie bracket of the vector
fields `b ↦ anchor (s b)` and `b ↦ anchor (t b)` on the base. -/
theorem anchor_lie_apply (s t : Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯)
    (b : B) :
    anchor b (⁅s, t⁆ b) =
      mlieBracket IB (fun b ↦ anchor b (s b)) (fun b ↦ anchor b (t b)) b := by
  have : CompleteSpace EB := FiniteDimensional.completeSpace ℝ EB
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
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
  rw [lie_apply_proj, anchor_mk]
  exact TauCeti.mfderiv_mlieBracket_of_eventually_related
    (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x) (by simp)
    ((ContMDiffSection.contMDiff _ x).mdifferentiableAt (by simp))
    ((ContMDiffSection.contMDiff _ x).mdifferentiableAt (by simp)) (hanchor s) (hanchor t)
    (Eventually.of_forall (hrel s)) (Eventually.of_forall (hrel t))

/-! ### The bracket defect of the horizontal splitting -/

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- The **horizontal splitting of a vector field**: the smooth section `b ↦ s (X b)` of the Atiyah
bundle, for the horizontal splitting `s` of a connection form `A`. Its invariant vector field is
the horizontal lift `X^h` of `X`
(`TauCeti.AtiyahBundle.coe_invariantVectorFieldsEquiv_symm_horizontalSplittingSection`). -/
def horizontalSplittingSection (hA : IsConnectionForm A)
    (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) :
    Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯ where
  toFun b := horizontalSplitting IB A b (X b)
  contMDiff_toFun := (contMDiff_horizontalSplitting IB hA).comp X.contMDiff

@[simp]
theorem horizontalSplittingSection_apply (hA : IsConnectionForm A)
    (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) (b : B) :
    horizontalSplittingSection hA X b = horizontalSplitting IB A b (X b) :=
  (rfl)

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
  rw [lie_apply_proj, coe_invariantVectorFieldsEquiv_symm_horizontalSplittingSection,
    coe_invariantVectorFieldsEquiv_symm_horizontalSplittingSection,
    hA.mlieBracket_horizontalLiftField β (X.contMDiff.mdifferentiableAt (by simp))
      (Y.contMDiff.mdifferentiableAt (by simp)), map_sub, ← hXY, sub_sub_cancel_left, hF]
  exact (adjointInclusion_mk x _).symm

end TauCeti.AtiyahBundle
