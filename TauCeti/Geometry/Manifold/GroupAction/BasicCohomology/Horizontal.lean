/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff.Family
public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-!
# The horizontal part of an invariant one-form

Let a Lie group `G` act smoothly on `M`, and let `A` be a connection form of the action: a
`𝔤`-valued one-form with `(g • ·)^* A = Ad(g) ∘ A` and `A(ξ_M) = -ξ`. Such a form splits every
tangent vector `v` into the vertical part `-(A v)_M` and the horizontal part `v + (A v)_M`. This
file shows that restricting an invariant one-form `η` to horizontal parts,

`γ(v) = η(v + (A v)_M) = η(v) + η((A v)_M)`,

gives a basic form (`TauCeti.add_mapCoeffFamily_fundamentalContraction_mem_basicForms`): it is
invariant, and it vanishes on the fundamental vector fields. So an invariant one-form differs from
a basic one by the form `v ↦ η((A v)_M)`, which only involves `A` and the functions `η(ξ_M)`.

The correction term is the connection form `A` with its coefficients contracted by the smooth
family of functionals `x ↦ (ξ ↦ η(ξ_M(x)))` (`TauCeti.SmoothForm.mapCoeffFamily`).

## Main definitions

* `TauCeti.SmoothForm.fundamentalContraction I G η`: the smooth map `x ↦ (ξ ↦ η(ξ_M(x)))` from `M`
  to the dual of the Lie algebra.

## Main results

* `TauCeti.SmoothForm.fundamentalContraction_smul_adjoint`: for an invariant one-form this map is
  equivariant for the coadjoint action.
* `TauCeti.add_mapCoeffFamily_fundamentalContraction_mem_basicForms`: the horizontal part of an
  invariant one-form is basic.

## References

* V. Guillemin and S. Sternberg, *Supersymmetry and Equivariant de Rham Theory*, Springer, 1999,
  Chapters 2 and 3 (connection forms and basic forms).
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [ContMDiffSMul I I' ∞ G M] in
private theorem ofSubsingleton_symm_comp_mfderiv_apply (η : SmoothForm I' M ℝ 1) (x : M)
    (ξ : GroupLieAlgebra I G) :
    ((ContinuousAlternatingMap.ofSubsingleton ℝ E' ℝ (0 : Fin 1)).symm (η.val x) ∘L
      mfderiv I I' (fun g : G ↦ g • x) 1) ξ = η.val x ![fundamentalVectorField I' ξ x] := by
  refine congrArg (η.val x) (funext fun i ↦ ?_)
  rw [Subsingleton.elim i 0]
  exact (fundamentalVectorField_apply ξ x).symm

variable (I G) in
/-- The contraction of a one-form `η` with the fundamental vector fields of a Lie group action, as
the smooth map `x ↦ (ξ ↦ η(ξ_M(x)))` from `M` to the dual of the Lie algebra. -/
def SmoothForm.fundamentalContraction (η : SmoothForm I' M ℝ 1) :
    C^∞⟮I', M; 𝓘(ℝ, E →L[ℝ] ℝ), E →L[ℝ] ℝ⟯ :=
  ⟨fun x ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ E' ℝ (0 : Fin 1)).symm (η.val x) ∘L
      mfderiv I I' (fun g : G ↦ g • x) 1, fun x ↦ contMDiffAt_clm_apply.2 fun ξ ↦
    ((η.contMDiff_apply_vectorField
      (contMDiff_fundamentalVectorField (I' := I') (m := ∞) (n := ∞) (by simp)
        (ξ : GroupLieAlgebra I G))).congr fun y ↦
          ofSubsingleton_symm_comp_mfderiv_apply η y ξ) x⟩

/-- The contraction of `η` at `x` sends `ξ` to the value of `η` on the fundamental vector field of
`ξ` at `x`. -/
@[simp]
theorem SmoothForm.fundamentalContraction_apply (η : SmoothForm I' M ℝ 1) (x : M)
    (ξ : GroupLieAlgebra I G) :
    SmoothForm.fundamentalContraction I G η x ξ = η.val x ![fundamentalVectorField I' ξ x] :=
  ofSubsingleton_symm_comp_mfderiv_apply η x ξ

/-- If a one-form `η` is invariant under the action of a Lie group, its contraction with the
fundamental vector fields is equivariant for the coadjoint action:
`η((Ad(g) ξ)_M)(g • x) = η(ξ_M)(x)`. -/
theorem SmoothForm.fundamentalContraction_smul_adjoint {η : SmoothForm I' M ℝ 1} {g : G}
    (hη : SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) η = η) (x : M) (ξ : GroupLieAlgebra I G) :
    SmoothForm.fundamentalContraction I G η (g • x) (Lie.adjointContinuousLinearMap (I := I) g ξ) =
      SmoothForm.fundamentalContraction I G η x ξ := by
  have := LieGroup.of_le (I := I) (G := G) (m := 1) (n := ∞) (by simp)
  have : ContMDiffSMul I I' 1 G M := ContMDiffSMul.of_le (m := ∞) (by simp)
  have : IsManifold I' 1 M := .of_le (n := ∞) (by simp)
  rw [SmoothForm.fundamentalContraction_apply, SmoothForm.fundamentalContraction_apply,
    ← mfderiv_smul_fundamentalVectorField, ← SmoothForm.mpullback_apply_one _
      (ContMDiffSMul.contMDiff_const_smul (I := I) g), hη]

/-- **The horizontal part of an invariant one-form is basic.** Let `A` be a connection form of an
action of a Lie group `G` on `M`: a `𝔤`-valued one-form with `(g • ·)^* A = Ad(g) ∘ A` and
`A(ξ_M) = -ξ`. For an invariant one-form `η`, the one-form `v ↦ η(v) + η((A v)_M)`, the value of `η`
on the horizontal part of `v`, is basic. -/
theorem add_mapCoeffFamily_fundamentalContraction_mem_basicForms [CompleteSpace E']
    {A : SmoothForm I' M E 1}
    (hAinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) g) A)
    (hA : ∀ x (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ)
    {η : SmoothForm I' M ℝ 1}
    (hη : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) η = η) :
    η + SmoothForm.mapCoeffFamily (SmoothForm.fundamentalContraction I G η) A ∈
      basicForms I G I' M ℝ 1 := by
  refine mem_basicForms_succ.2 ⟨fun g ↦ ?_, fun x ξ v ↦ ?_⟩
  · rw [map_add, hη]
    congr 1
    refine SmoothBundleForm.ext fun x v ↦ ?_
    obtain ⟨w, rfl⟩ : ∃ w : TangentSpace I' x, v = ![w] :=
      ⟨v 0, funext (Fin.forall_fin_one.2 rfl)⟩
    have h : A.val (g • x) ![mfderiv I' I' (fun y : M ↦ g • y) x w] =
        Lie.adjointContinuousLinearMap (I := I) g (A.val x ![w]) :=
      (SmoothForm.mpullback_apply_one _ (ContMDiffSMul.contMDiff_const_smul (I := I) g) A x w).symm
        |>.trans ((congrArg (fun θ : SmoothForm I' M E 1 ↦ θ.val x ![w]) (hAinv g)).trans
          (DFunLike.congr_fun (SmoothForm.mapCoeff_val_apply _ A x) ![w]))
    rw [SmoothForm.mpullback_apply_one, SmoothForm.mapCoeffFamily_apply, h,
      SmoothForm.mapCoeffFamily_apply]
    exact SmoothForm.fundamentalContraction_smul_adjoint (hη g) x _
  · rw [Subsingleton.elim v ![]]
    have h : (SmoothForm.mapCoeffFamily (SmoothForm.fundamentalContraction I G η) A).val x
        ![fundamentalVectorField I' ξ x] = -η.val x ![fundamentalVectorField I' ξ x] := by
      rw [SmoothForm.mapCoeffFamily_apply, hA]
      exact (map_neg _ _).trans (congrArg Neg.neg (SmoothForm.fundamentalContraction_apply η x ξ))
    exact (congrArg (η.val x ![fundamentalVectorField I' ξ x] + ·) h).trans (add_neg_cancel _)

end TauCeti
