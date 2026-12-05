/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Coorientation.Pullback
public import TauCeti.Geometry.Manifold.Distribution.Coorientation.Quotient
public import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.Distribution.Quotient.Dual.Naturality

/-!
# Pulling orientations of the quotient line back along local diffeomorphisms

Let `f : M → N` be a smooth local diffeomorphism, for instance a diffeomorphism or the inclusion
of an open subset, let `D'` be a smooth hyperplane field on `N`, and let `D = f^* D'`, with
`D x = (df_x)⁻¹ (D' (f x))`. At each point the differential induces an isomorphism of quotient
lines `T_x M ⧸ D x ≃ T_(f x) N ⧸ D' (f x)`, `[v] ↦ [df_x v]`
(`IsLocalDiffeomorphAt.mfderivQuotientEquiv`); for a contact structure these are the contact
lines. Transporting fibre orientations back along these isomorphisms pulls a family `o'` of
orientations of the lines `TN ⧸ D'` back to a family
`IsLocalDiffeomorph.pullbackQuotientOrientation hf hD o'` of orientations of the lines `TM ⧸ D`:
the class `[v]` is positive for it exactly when `[df_x v]` is positive for `o' (f x)`.

A coorientation of a hyperplane field is equivalently an orientation of its quotient line
(`TauCeti.IsContMDiffDistribution.orientationQuotientEquivAnnihilator`,
`TauCeti.IsContMDiffDistribution.isCoorientation_iff_exists_vectorBundleOrientation_quotient`).
This file shows that the correspondence is natural: pulling back an orientation of `TN ⧸ D'` and
passing to the coorientation of `D` is passing to the coorientation of `D'` and pulling it back
along `f` (`orientationQuotientEquivAnnihilator_pullbackQuotientOrientation`, in the namespace
`TauCeti.IsContMDiffDistribution`, with `IsLocalDiffeomorph.pullbackCoorientation`). Consequently

* the pullback of an orientation of the line bundle `TN ⧸ D'` is an orientation of the line
  bundle `TM ⧸ D`
  (`TauCeti.IsContMDiffDistribution.exists_vectorBundleOrientation_pullbackQuotientOrientation`);
* if a one-form `β` vanishes nowhere and has kernel `D'`, the orientation of `TM ⧸ D` defined by
  `f^* β` is the pullback of the orientation of `TN ⧸ D'` defined by `β`
  (`TauCeti.SmoothForm.quotientOrientation_mpullback`).

Pulling back commutes with passing to the opposite orientations
(`IsLocalDiffeomorph.pullbackQuotientOrientation_neg`), is the identity along the identity map
(`IsLocalDiffeomorph.pullbackQuotientOrientation_id`), and pulling back along a composite is
pulling back twice (`IsLocalDiffeomorph.pullbackQuotientOrientation_comp`). For a diffeomorphism
`e` these apply to `e.isLocalDiffeomorph`, and the isomorphisms of quotient lines are the fibres of
the bundle isomorphism `TauCeti.IsContMDiffDistribution.quotientDiffeomorph`; for an open subset
they apply to its inclusion, which pulls `D'` back to its restriction.

## Main definitions

* `IsLocalDiffeomorph.pullbackQuotientOrientation`: the pullback of fibre orientations of the
  quotient lines.

## Main results

* `orientationQuotientEquivAnnihilator_pullbackQuotientOrientation`, in the namespace
  `TauCeti.IsContMDiffDistribution`: the correspondence between orientations of the quotient
  line and coorientations commutes with pullback.
* `TauCeti.IsContMDiffDistribution.exists_vectorBundleOrientation_pullbackQuotientOrientation`: the
  pullback of an orientation of the quotient line bundle is an orientation of the quotient line
  bundle.
* `IsLocalDiffeomorph.pullbackQuotientOrientation_id`,
  `IsLocalDiffeomorph.pullbackQuotientOrientation_comp`: functoriality.
* `TauCeti.SmoothForm.quotientOrientation_mpullback`: the orientation of the quotient line defined
  by a pulled-back defining form is the pulled-back orientation.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008, Section 1.1
  (coorientations of hyperplane fields).
-/

public section

noncomputable section

open Bundle Module TauCeti TauCeti.CotangentBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} {D' : Π y : N, Submodule ℝ (TangentSpace J y)}
  {f : M → N}

namespace IsLocalDiffeomorph

/-- The **pullback of fibre orientations** of the quotient lines `TN ⧸ D'` along a local
diffeomorphism `f` with `D = f^* D'`: at `x`, the orientation of `T_x M ⧸ D x` obtained by
transporting `o' (f x)` back along the isomorphism `[v] ↦ [df_x v]` of quotient lines
(`IsLocalDiffeomorphAt.mfderivQuotientEquiv`). -/
def pullbackQuotientOrientation (hf : IsLocalDiffeomorph I J ∞ f)
    (hD : ∀ x, (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    (o' : Π y : N, Orientation ℝ (TangentSpace J y ⧸ D' y) (Fin 1)) (x : M) :
    Orientation ℝ (TangentSpace I x ⧸ D x) (Fin 1) :=
  Orientation.map (Fin 1) ((hf x).mfderivQuotientEquiv (by simp) (hD x).symm).symm (o' (f x))

/-- Unfolding `IsLocalDiffeomorph.pullbackQuotientOrientation`. -/
theorem pullbackQuotientOrientation_apply (hf : IsLocalDiffeomorph I J ∞ f)
    (hD : ∀ x, (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    (o' : Π y : N, Orientation ℝ (TangentSpace J y ⧸ D' y) (Fin 1)) (x : M) :
    hf.pullbackQuotientOrientation hD o' x =
      Orientation.map (Fin 1) ((hf x).mfderivQuotientEquiv (by simp) (hD x).symm).symm
        (o' (f x)) :=
  (rfl)

/-- **The pulled-back orientation on bases.** A basis `b` of the quotient line at `f x` has the
orientation `o' (f x)` exactly when its image under the inverse of `[v] ↦ [df_x v]` has the
pulled-back orientation. -/
theorem orientation_map_eq_pullbackQuotientOrientation_iff (hf : IsLocalDiffeomorph I J ∞ f)
    (hD : ∀ x, (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    (o' : Π y : N, Orientation ℝ (TangentSpace J y ⧸ D' y) (Fin 1)) {x : M}
    (b : Basis (Fin 1) ℝ (TangentSpace J (f x) ⧸ D' (f x))) :
    (b.map ((hf x).mfderivQuotientEquiv (by simp) (hD x).symm).symm).orientation =
        hf.pullbackQuotientOrientation hD o' x ↔ b.orientation = o' (f x) := by
  rw [Basis.orientation_map, pullbackQuotientOrientation_apply]
  exact (Orientation.map (Fin 1) _).injective.eq_iff

/-- The pullback of the opposite fibre orientations is the opposite of the pullback. -/
@[simp]
theorem pullbackQuotientOrientation_neg (hf : IsLocalDiffeomorph I J ∞ f)
    (hD : ∀ x, (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    (o' : Π y : N, Orientation ℝ (TangentSpace J y ⧸ D' y) (Fin 1)) :
    hf.pullbackQuotientOrientation hD (-o') = -hf.pullbackQuotientOrientation hD o' :=
  funext fun x ↦ Orientation.map_neg _ (o' (f x))

/-- **Pulling back along the identity.** Pulling fibre orientations of quotient lines back along
the identity map does not change them. -/
@[simp]
theorem pullbackQuotientOrientation_id (hf : IsLocalDiffeomorph I I ∞ (id : M → M))
    (hD : ∀ x, (D (id x)).comap (mfderiv I I id x).toLinearMap = D x)
    (o : Π x : M, Orientation ℝ (TangentSpace I x ⧸ D x) (Fin 1)) :
    hf.pullbackQuotientOrientation hD o = o := by
  funext x
  have he : (hf x).mfderivQuotientEquiv (by simp) (hD x).symm =
      LinearEquiv.refl ℝ (TangentSpace I x ⧸ D x) := by
    ext a
    induction a using Submodule.Quotient.induction_on with
    | H u =>
      rw [IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk, mfderiv_id,
        ContinuousLinearMap.id_apply]
      rfl
  simp [pullbackQuotientOrientation_apply, he]

/-- **Pulling back along a composite.** Pulling fibre orientations of quotient lines back along
`g ∘ f` is pulling them back along `g` and then along `f`. -/
theorem pullbackQuotientOrientation_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ G H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    {D'' : Π z : P, Submodule ℝ (TangentSpace K z)} {g : N → P}
    (hf : IsLocalDiffeomorph I J ∞ f) (hg : IsLocalDiffeomorph J K ∞ g)
    (hgf : IsLocalDiffeomorph I K ∞ (g ∘ f))
    (hD : ∀ x, (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    (hD' : ∀ y, (D'' (g y)).comap (mfderiv J K g y).toLinearMap = D' y)
    (hD'' : ∀ x, (D'' ((g ∘ f) x)).comap (mfderiv I K (g ∘ f) x).toLinearMap = D x)
    (o'' : Π z : P, Orientation ℝ (TangentSpace K z ⧸ D'' z) (Fin 1)) :
    hgf.pullbackQuotientOrientation hD'' o'' =
      hf.pullbackQuotientOrientation hD (hg.pullbackQuotientOrientation hD' o'') := by
  funext x
  have he : (hgf x).mfderivQuotientEquiv (by simp) (hD'' x).symm =
      ((hf x).mfderivQuotientEquiv (by simp) (hD x).symm).trans
        ((hg (f x)).mfderivQuotientEquiv (by simp) (hD' (f x)).symm) := by
    ext a
    induction a using Submodule.Quotient.induction_on with
    | H u =>
      rw [IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk, LinearEquiv.trans_apply,
        IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk, IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk,
        mfderiv_comp_apply x ((hg (f x)).mdifferentiableAt (by simp))
          ((hf x).mdifferentiableAt (by simp))]
  rw [pullbackQuotientOrientation_apply, he, LinearEquiv.trans_symm, Orientation.map_trans,
    pullbackQuotientOrientation_apply, pullbackQuotientOrientation_apply]
  simp only [Function.comp_apply]

end IsLocalDiffeomorph

namespace TauCeti

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]
  {k k' : ℕ} (hD : IsContMDiffDistribution I ∞ k D) (hk : k + 1 = finrank ℝ E)
  (hD' : IsContMDiffDistribution J ∞ k' D') (hk' : k' + 1 = finrank ℝ F)

namespace IsContMDiffDistribution

/-- **Coorientations of quotient-line orientations are natural.** For a local diffeomorphism `f`
with `D = f^* D'`, the coorientation of `D` corresponding to the pullback of an orientation of
`T_(f x) N ⧸ D' (f x)` is the pullback of the coorientation of `D'` corresponding to it. -/
theorem orientationQuotientEquivAnnihilator_pullbackQuotientOrientation
    (hf : IsLocalDiffeomorph I J ∞ f)
    (hDf : ∀ x, (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    (o' : Π y : N, Orientation ℝ (TangentSpace J y ⧸ D' y) (Fin 1)) (x : M) :
    hD.orientationQuotientEquivAnnihilator hk x (hf.pullbackQuotientOrientation hDf o' x) =
      hf.pullbackCoorientation hDf (fun y ↦ hD'.orientationQuotientEquivAnnihilator hk' y (o' y))
        x := by
  -- A basis `b` of the quotient line at `f x` with orientation `o' (f x)`, and a basis `β` of the
  -- annihilator line at `f x` with the corresponding orientation, so that `β₀ b₀ > 0`.
  let b : Basis (Fin 1) ℝ (TangentSpace J (f x) ⧸ D' (f x)) :=
    (finBasisOfFinrankEq ℝ _ (hD'.finrank_quotient hk' (f x))).adjustToOrientation (o' (f x))
  have hb : b.orientation = o' (f x) := Basis.orientation_adjustToOrientation _ _
  let β : Basis (Fin 1) ℝ (annihilatorSpace J D' (f x)) :=
    (b.dualBasis.map (annihilatorSpaceLinearEquivDualQuotient J D' (f x)).symm).adjustToOrientation
      (hD'.orientationQuotientEquivAnnihilator hk' (f x) (o' (f x)))
  have hβ : β.orientation = hD'.orientationQuotientEquivAnnihilator hk' (f x) b.orientation := by
    rw [hb]
    exact Basis.orientation_adjustToOrientation _ _
  have hpos := (hD'.orientation_eq_orientationQuotientEquivAnnihilator_iff hk' b β).1 hβ
  -- Their images at `x` under the identifications induced by `df_x` keep the positive pairing.
  let e := (hf x).mfderivQuotientEquiv (by simp) (hDf x).symm
  let P := (hf x).annihilatorPullback (by simp) (hDf x)
  have hbx : (b.map e.symm).orientation = hf.pullbackQuotientOrientation hDf o' x :=
    (IsLocalDiffeomorph.orientation_map_eq_pullbackQuotientOrientation_iff hf hDf o' b).2 hb
  have hβx : (β.map P).orientation = hf.pullbackCoorientation hDf
      (fun y ↦ hD'.orientationQuotientEquivAnnihilator hk' y (o' y)) x := by
    rw [Basis.orientation_map, hβ, hb, IsLocalDiffeomorph.pullbackCoorientation_apply]
  rw [← hbx, ← hβx, eq_comm, orientation_eq_orientationQuotientEquivAnnihilator_iff,
    Basis.map_apply, Basis.map_apply,
    IsLocalDiffeomorphAt.annihilatorSpaceEquivDualQuotient_annihilatorPullback_apply,
    LinearEquiv.apply_symm_apply]
  exact hpos

/-- **Pulling back an orientation of the quotient line bundle.** If `o'` is an orientation of the
line bundle `TN ⧸ D'` and `f` is a local diffeomorphism with `D = f^* D'`, then the pulled-back
fibre orientations form an orientation of the line bundle `TM ⧸ D`. -/
theorem exists_vectorBundleOrientation_pullbackQuotientOrientation
    (hf : IsLocalDiffeomorph I J ∞ f)
    (hDf : ∀ x, (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    {o' : Π y : N, Orientation ℝ (TangentSpace J y ⧸ D' y) (Fin 1)}
    (ho' : haveI : IsManifold J (∞ + 1) N := .of_le (n := ∞) (by simp)
      letI := (hD'.quotientPrebundle hk').totalSpaceTopology
      letI := (hD'.quotientPrebundle hk').toFiberBundle
      letI := (hD'.quotientPrebundle hk').toVectorBundle
      ∃ O : VectorBundleOrientation (Fin 1 → ℝ) (fun y ↦ TangentSpace J y ⧸ D' y) (Fin 1),
        ⇑O = o') :
    haveI : IsManifold I (∞ + 1) M := .of_le (n := ∞) (by simp)
    letI := (hD.quotientPrebundle hk).totalSpaceTopology
    letI := (hD.quotientPrebundle hk).toFiberBundle
    letI := (hD.quotientPrebundle hk).toVectorBundle
    ∃ O : VectorBundleOrientation (Fin 1 → ℝ) (fun x ↦ TangentSpace I x ⧸ D x) (Fin 1),
      ⇑O = hf.pullbackQuotientOrientation hDf o' := by
  rw [← hD.isCoorientation_orientationQuotientEquivAnnihilator_iff hk]
  simp only [hD.orientationQuotientEquivAnnihilator_pullbackQuotientOrientation hk hD' hk']
  exact ((hD'.isCoorientation_orientationQuotientEquivAnnihilator_iff hk' o').2 ho').pullback hf
    hDf

end IsContMDiffDistribution

namespace SmoothForm

variable {β : SmoothForm J N ℝ 1}

/-- **The orientation of the quotient line defined by a pulled-back defining form.** If `β`
vanishes nowhere and has kernel `D'`, the orientation of `TM ⧸ D` defined by the pullback of `β`
along a local diffeomorphism `f` with `D = f^* D'` is the pullback of the orientation of `TN ⧸ D'`
defined by `β`. -/
theorem quotientOrientation_mpullback (hf : IsLocalDiffeomorph I J ∞ f)
    (hDf : ∀ x, (D' (f x)).comap (mfderiv I J f x).toLinearMap = D x)
    (hβ : ∀ y, β.val y ≠ 0 ∧ RoughForm.ker β.val y = D' y) :
    (mpullback f hf.contMDiff β).quotientOrientation hD hk
        (mpullback_val_ne_zero_and_ker_eq hf hDf hβ) =
      hf.pullbackQuotientOrientation hDf (β.quotientOrientation hD' hk' hβ) := by
  funext x
  apply (hD.orientationQuotientEquivAnnihilator hk x).injective
  rw [orientationQuotientEquivAnnihilator_quotientOrientation,
    hD.orientationQuotientEquivAnnihilator_pullbackQuotientOrientation hk hD' hk',
    coorientation_mpullback hf hDf hβ]
  simp only [orientationQuotientEquivAnnihilator_quotientOrientation]

end SmoothForm

end TauCeti
