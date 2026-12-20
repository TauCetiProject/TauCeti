/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Gray.Relative
public import TauCeti.Geometry.Contact.VectorField.PrescribedLinearization
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap
import TauCeti.Geometry.Contact.Flat
import TauCeti.Geometry.Contact.Gray.Stationary
import TauCeti.Geometry.Contact.Levi
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Opens
import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint.Linearization
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.PartitionOfUnity.TangentCoordinates
import TauCeti.Geometry.Symplectic.Manifold.Flat.Apply

/-!
# Gray's isotopy of contact structures, corrected along an isotropic submanifold

Let `ξ_t` be a smooth family of contact structures on a Hausdorff, second countable,
finite-dimensional manifold `M` without boundary (`TauCeti.IsContactDistributionFamily`), given by
their hyperplanes alone: the contact lines `TM ⧸ ξ_t` may be nontrivial and there need be no global
contact form. Let `i : Q → M` be a smooth embedding with closed image, isotropic for `ξ_0`, along
which the first-order contact data of the family do not move: near every point `i q` the
hyperplanes are, at all times, the kernels of the slices `α_t` of a smooth family of one-forms
contact there, and at `i q` these slices are proportional to first order on the contact
hyperplane. Gray's partial isotopy `Θ = φ_{0,1}`
(`TauCeti.IsContactDistributionFamily.grayPartialDiffeomorph`) then fixes `i(Q)` and carries `ξ_0`
onto `ξ_1`, but its differential along `i(Q)` can act nontrivially on the contact hyperplanes, and
so on the conformal symplectic normal spaces of `i(Q)`.

This file corrects it
(`TauCeti.IsContactDistributionFamily.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`):
there is a partial diffeomorphism `φ` fixing `i(Q)`, carrying `ξ_0` onto `ξ_1`, inducing the
identity on the contact lines along `i(Q)`, whose differential at every point of `i(Q)` is the
identity on the contact hyperplane. This is the version for contact structures of
`TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_forall_isContactFormAt`
and of `TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_self`,
which need global contact forms. It is the correcting step of the isotropic neighbourhood theorem
for contact structures with nontrivial contact lines: there the first germ, built by Gray's
isotopy of an interpolation, induces a conformal symplectic normal map that is only homotopic to the
prescribed one, and the correction undoes that homotopy.

**The linearized isotopy.** At a point `x = i q` the Gray vector field of `ξ` agrees near `x`, at
all times, with that of the local family `α_t` restricted to an open set, so the differentials of
the flow `φ_{τ,u}` at `x` are those of the flow of `α_t`. Where the slices of `α_t` are
proportional to first order, these preserve `(α_0)ₓ`, and `(dα_0)ₓ` on its kernel `ξ_0 x`
(`TauCeti.SmoothForm.apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul`,
`mextDeriv_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul`). Differentiating
at `u = τ` (`TauCeti.hasDerivAt_mfderiv_timeDependentFlowOf_self_of_forall_eq_zero`), the
linearization `Λ_τ` of the Gray vector field at `x` takes values in `ξ_0 x` and is infinitesimally
symplectic on it. It kills the tangent space of `Q`
(`TauCeti.fderiv_mpullbackWithin_mfderiv_eq_zero_of_forall_eq_zero`).

**The correcting flow.** Gluing the projections along the Reeb vectors of the local forms by a
partition of unity on `Q` gives projections `P q` of `T_{i q} M` onto `ξ_0 (i q)`, smooth along `i`.
The family `L u q = -Λ_{1-u}(i q) ∘ P q` is smooth in tangent coordinates
(`TauCeti.contMDiffAt_inTangentCoordinates_neg_fderiv_mpullbackWithin_comp_of_forall_eq_zero`),
takes values in the Levi orthogonal of the tangent image of `i`, and is symmetric for the Levi
form (`TauCeti.distributionLeviForm`) on `ξ_0`, as the local forms compute it
(`TauCeti.distributionLeviForm_eq_iff_mextDeriv_eq`). The contact flow with prescribed
linearization (`TauCeti.IsContactDistribution.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_eq`)
gives a contactomorphism germ `Γ` of `ξ_0` fixing `i(Q)`, inducing the identity on the contact
lines, with differential `A(1)` at `i q` for the solution of `A' = L A`, `A(0) = 1`. That solution
is `A(u) = dφ_{1,1-u} ∘ P + (1 - P)`, as `dφ_{1,τ}` preserves `ξ_0 (i q)`, so on `ξ_0 (i q)` the
differential of `Γ` is that of `φ_{1,0}`, the inverse of `dΘ`. The composite `φ = Θ ∘ Γ` has the
required properties.

## Main results

* `TauCeti.IsContactDistributionFamily.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`:
  Gray's isotopy of a family of contact structures along an isotropic submanifold of stationary
  first-order data, corrected to have the identity as differential on the contact hyperplanes along
  the submanifold.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Theorem 2.2.2 (Gray stability) and Section 2.5 (the isotropic neighbourhood theorem).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

open Bundle Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ξ : ℝ → (x : M) → Submodule ℝ (TangentSpace I x)}

namespace IsContactDistributionFamily

/-! ### The linearized Gray isotopy at a point of stationary first-order data -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- At a point of an open set `U`, the slices of the restriction to `U` of a smooth family of
one-forms have the values and the exterior derivatives of the slices of the family. -/
private theorem apply_and_mextDeriv_mpullback_prodMap_subtypeVal {U : Opens M}
    (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (t : ℝ) (y : U) :
    (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (SmoothForm.mpullback (Prod.map id (Subtype.val : U → M))
          (contMDiff_id.prodMap contMDiff_subtypeVal) α)).val y =
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val y ∧
    ∀ v w : TangentSpace I y,
      mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
          (SmoothForm.mpullback (Prod.map id (Subtype.val : U → M))
            (contMDiff_id.prodMap contMDiff_subtypeVal) α)).val y ![v, w] =
        mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val y
          ![v, w] := by
  rw [SmoothForm.mpullback_prodMk_mpullback_prodMap _ contMDiff_subtypeVal]
  refine ⟨SmoothForm.coe_mpullback_subtype_val_apply _ y, fun v w ↦ ?_⟩
  rw [SmoothForm.mextDeriv_mpullback_apply_two, Manifold.mfderiv_subtype_val_apply,
    Manifold.mfderiv_subtype_val_apply]

section Stationary

variable {U : Set M} {x : M} (hxU : x ∈ U) {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1}
  (hα : ∀ t, ∀ y ∈ U,
    IsContactFormAt (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val
        y ∧
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution
        y = ξ t y)
  {f : ℝ → ℝ}
  (hx : ∀ u, (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x =
    f u • (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x)
include hxU hα hx

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Where the slices of a local defining family are proportional at `x`, the contact hyperplane at
`x` does not move. -/
private theorem eq_of_forall_apply_eq_smul (u : ℝ) : ξ u x = ξ 0 x := by
  have hne (u : ℝ) : f u ≠ 0 := fun h0 ↦ (hα u x hxU).1.ne_zero (by rw [hx u, h0, zero_smul])
  rw [← (hα u x hxU).2, ← (hα 0 x hxU).2]
  exact SmoothForm.kerDistribution_eq_of_forall_apply_eq_smul hne hx u

variable (hξ : IsContactDistributionFamily ξ)
include hξ

omit [T2Space M] in
/-- The Gray vector field vanishes where the slices of a local defining family are proportional. -/
private theorem distributionGrayVectorField_eq_zero_of_forall_apply_eq_smul (u : ℝ) :
    distributionGrayVectorField ξ u x = 0 :=
  hξ.distributionGrayVectorField_eq_zero_of_forall_eq (eq_of_forall_apply_eq_smul hxU hα hx) u

variable (hU : IsOpen U)
  (hd : ∀ u, ∀ v ∈ RoughForm.ker
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x,
    ∀ w ∈ RoughForm.ker
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x,
      mextDeriv (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x
          ![v, w] =
        f u * mextDeriv (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id)
          α).val x ![v, w])
include hU hd

/-- **The linearized Gray isotopy preserves the first-order data at a stationary point.** Let a
local defining family `α_t` of `ξ`, at all times on an open set containing `x`, have slices
proportional at `x` to first order on the contact hyperplane. Then the differentials at `x` of the
flow of the Gray vector field of `ξ` preserve `(α_0)ₓ`, and `(dα_0)ₓ` on its kernel. -/
private theorem apply_mfderiv_and_mextDeriv_mfderiv (τ u : ℝ) :
    (∀ v : TangentSpace I x,
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
          ![mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) τ u) x v] =
        (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x ![v]) ∧
      ∀ v ∈ RoughForm.ker
          (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x,
        ∀ w ∈ RoughForm.ker
          (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x,
          mextDeriv (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
              ![mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) τ u) x v,
                mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) τ u) x w] =
            mextDeriv (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val
              x ![v, w] := by
  -- Restricted to `U`, the family is a family of contact forms at all times, whose values and
  -- exterior derivatives at `y = x` are those of `α`.
  let U' : Opens M := ⟨U, hU⟩
  set α' := SmoothForm.mpullback (Prod.map id (Subtype.val : U' → M))
    (contMDiff_id.prodMap contMDiff_subtypeVal) α
  have hfam (t : ℝ) : IsLocalContactFormFamily ξ U' α' t :=
    isLocalContactFormFamily_mpullback_prodMap_subtypeVal hα t
  have hc (t : ℝ) := (hfam t).isContactForm
  set y : U' := ⟨x, hxU⟩
  have hval (t : ℝ) := (apply_and_mextDeriv_mpullback_prodMap_subtypeVal α t y).1
  have hdval (t : ℝ) := (apply_and_mextDeriv_mpullback_prodMap_subtypeVal α t y).2
  -- The tangent spaces of `U'` at `y` and of `M` at `x` are both the model space `E`.
  have hker {v : TangentSpace I x} (hv : v ∈ RoughForm.ker
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x) :
      (v : TangentSpace I y) ∈ RoughForm.ker
        (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α').val y :=
    RoughForm.mem_ker.2 ((congrArg (· ![v]) (hval 0)).trans (RoughForm.mem_ker.1 hv))
  have hx' (t : ℝ) := (hval t).trans ((hx t).trans (congrArg (f t • ·) (hval 0).symm))
  have hd' (t : ℝ) (v : TangentSpace I y) (hv : v ∈ RoughForm.ker
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α').val y)
      (w : TangentSpace I y) (hw : w ∈ RoughForm.ker
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α').val y) :=
    (hdval t v w).trans ((hd t v (RoughForm.mem_ker.2 ((congrArg (· ![v]) (hval 0)).symm.trans
      (RoughForm.mem_ker.1 hv))) w (RoughForm.mem_ker.2 ((congrArg (· ![w]) (hval 0)).symm.trans
        (RoughForm.mem_ker.1 hw)))).trans (congrArg (f t * ·) (hdval 0 v w).symm))
  -- The flow of the Gray vector field of `α'` is defined at `y`, and computes the differentials.
  have hdiff (v : TangentSpace I x) :
      mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) τ u) x v =
        mfderiv I I (timeDependentFlowOf α'.grayVectorField τ u) y v :=
    hξ.mfderiv_timeDependentFlowOf_eq_of_isLocalContactFormFamily hfam
      ((SmoothForm.mem_grayPartialDiffeomorph_source_iff hc).1
        (SmoothForm.mem_grayPartialDiffeomorph_source hc
          (SmoothForm.ne_zero_and_kerDistribution_eq_of_forall_apply_eq_smul hc hx').2 τ u)) v
  refine ⟨fun v ↦ ?_, fun v hv w hw ↦ ?_⟩
  · rw [hdiff, ← hval 0]
    exact SmoothForm.apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul hc
      hx' τ u v
  · rw [hdiff, hdiff]
    exact (hdval 0 _ _).symm.trans
      ((SmoothForm.mextDeriv_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul
        hc hx' hd' τ u (hker hv) (hker hw)).trans (hdval 0 v w))

/-- **The linearization of the Gray vector field at a stationary point.** Under the hypotheses of
`apply_mfderiv_and_mextDeriv_mfderiv`, the linearization `Λ_τ` of the Gray vector field of `ξ` at
`x`, read in the preferred chart at `x`, takes values in `ker (α_0)ₓ` and is infinitesimally
symplectic on it for `(dα_0)ₓ`. -/
private theorem apply_fderiv_and_mextDeriv_fderiv_add (τ : ℝ) :
    (∀ v : TangentSpace I x,
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
        ![(fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
          (distributionGrayVectorField ξ τ) (range I)) (extChartAt I x x) : E →L[ℝ] E) v] = 0) ∧
      ∀ v ∈ RoughForm.ker
          (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x,
        ∀ w ∈ RoughForm.ker
          (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x,
          mextDeriv (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val x
              ![(fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
                (distributionGrayVectorField ξ τ) (range I)) (extChartAt I x x) : E →L[ℝ] E) v,
                w] +
            mextDeriv (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val
              x ![v, (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
                (distributionGrayVectorField ξ τ) (range I)) (extChartAt I x x) : E →L[ℝ] E) w] =
            0 := by
  set β := SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α
  -- Name `(α_0)ₓ`, `(dα_0)ₓ`, the linearization and the linearized flow on the model space `E`.
  obtain ⟨μ, hμ⟩ : ∃ μ : E →L[ℝ] ℝ, ∀ z : E, μ z = β.val x ![z] :=
    ⟨SmoothForm.degreeOneEquiv β x, SmoothForm.degreeOneEquiv_apply_apply_vec β x⟩
  obtain ⟨B, hB⟩ : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, ∀ a b : E, B a b = mextDeriv β.val x ![a, b] :=
    ⟨SmoothTwoForm.flat (mextDerivₗ I 1 β) x, SmoothTwoForm.flat_mextDerivₗ_apply β x⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : E →L[ℝ] E, Λ = fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I
      (extChartAt I x).symm (distributionGrayVectorField ξ τ) (range I)) (extChartAt I x x) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → E →L[ℝ] E,
      G = fun u ↦ mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) τ u) x :=
    ⟨_, rfl⟩
  -- The differentials `G u = dφ_{τ,u}(x)` start at `1`, with derivative `Λ`, and preserve `μ`, and
  -- `B` on its kernel.
  have hD : HasDerivAt G Λ τ := by
    subst hG hΛ
    exact hasDerivAt_mfderiv_timeDependentFlowOf_self_of_forall_eq_zero
      (hξ.contMDiff_distributionGrayVectorField.of_le (by simp))
      (distributionGrayVectorField_eq_zero_of_forall_apply_eq_smul hxU hα hx hξ) τ
  have hG₁ (z : E) : G τ z = z := by
    subst hG
    dsimp only
    rw [mfderiv_timeDependentFlowOf_self]
    rfl
  have hpres (u : ℝ) := apply_mfderiv_and_mextDeriv_mfderiv hxU hα hx hξ hU hd τ u
  have hGμ (u : ℝ) (z : E) : μ (G u z) = μ z := by
    subst hG
    exact (hμ _).trans (((hpres u).1 z).trans (hμ z).symm)
  rw [← hΛ]
  refine ⟨fun (v : E) ↦ ?_, fun (v : E) hv (w : E) hw ↦ ?_⟩
  · have h := μ.hasFDerivAt.comp_hasDerivAt τ (hD.clm_apply (hasDerivAt_const τ v))
    simp only [Function.comp_def, map_zero, add_zero, hGμ] at h
    exact (hμ _).symm.trans (h.unique (hasDerivAt_const τ _))
  · have hGB (u : ℝ) : B (G u v) (G u w) = B v w := by
      subst hG
      exact (hB _ _).trans (((hpres u).2 v hv w hw).trans (hB v w).symm)
    have h := (B.hasFDerivAt.comp_hasDerivAt τ
      (hD.clm_apply (hasDerivAt_const τ v))).clm_apply (hD.clm_apply (hasDerivAt_const τ w))
    simp only [Function.comp_def, add_zero, hGB, hG₁] at h
    exact (congrArg₂ (· + ·) (hB _ _) (hB _ _)).symm.trans (h.unique (hasDerivAt_const τ _))

end Stationary

end IsContactDistributionFamily

variable {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace Q]
  [ChartedSpace H' Q] [IsManifold J ∞ Q]

/-! ### A smooth projection onto the contact hyperplanes along a submanifold -/

omit [I.Boundaryless] [J.Boundaryless] in
/-- **Projections onto a contact structure along an embedding.** Let `D` be a hyperplane field on a
Hausdorff, second countable manifold which near every point of the image of an embedding
`i : Q → M` is the kernel of a one-form contact there. Then there are projections `P q` of
`T_{i q} M` onto `D (i q)`, smooth in `q` in tangent coordinates. They are glued by a partition of
unity from the projections along the Reeb vectors of the local forms. -/
private theorem exists_projection [SecondCountableTopology M] (i : SmoothEmbedding J I ∞ Q M)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hloc : ∀ q, ∃ U : Set M, IsOpen U ∧ i q ∈ U ∧ ∃ β : SmoothForm I M ℝ 1,
      ∀ y ∈ U, IsContactFormAt β.val y ∧ β.kerDistribution y = D y) :
    ∃ P : (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q),
      (∀ q, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] E) ∞ (inTangentCoordinates I I i i P q) q) ∧
      ∀ q, (∀ v, P q v ∈ D (i q)) ∧ ∀ a ∈ D (i q), P q a = a := by
  have : T2Space Q := i.isEmbedding.t2Space
  have : SecondCountableTopology Q := i.isEmbedding.isInducing.secondCountableTopology
  have : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional J
  refine exists_forall_contMDiffAt_inTangentCoordinates_forall_mem_of_local
    (S := fun q ↦ {P | (∀ v, P v ∈ D (i q)) ∧ ∀ a ∈ D (i q), P a = a}) (fun q ↦ ?_) fun q₀ ↦ ?_
  · -- Affine combinations of projections onto `D (i q)` are projections onto `D (i q)`.
    intro P₁ hP₁ P₂ hP₂ a b _ _ hab
    refine ⟨fun v ↦ ?_, fun w hw ↦ ?_⟩
    · exact add_mem (Submodule.smul_mem _ _ (hP₁.1 v)) (Submodule.smul_mem _ _ (hP₂.1 v))
    · change a • P₁ w + b • P₂ w = w
      rw [hP₁.2 w hw, hP₂.2 w hw, ← add_smul, hab, one_smul]
  obtain ⟨U, hU, hq₀, β, hβ⟩ := hloc q₀
  let V : Opens Q := ⟨i ⁻¹' U, hU.preimage i.contMDiff.continuous⟩
  refine ⟨V, V.isOpen, hq₀, fun q ↦ β.reebProj (i q), fun q hq ↦ ?_,
    fun q hq ↦ ⟨fun v ↦ ?_, fun a ha ↦ ?_⟩⟩
  · -- On `V`, the projections along the Reeb vectors of `β` are smooth in tangent coordinates.
    exact (contMDiffAt_subtype_iff (U := V) (x := ⟨q, hq⟩)
      (f := inTangentCoordinates I I i i (fun q ↦ β.reebProj (i q)) q)).1
      (SmoothForm.contMDiffAt_inTangentCoordinates_reebProj_comp (b := fun y : V ↦ i y)
        (i.contMDiff.comp contMDiff_subtypeVal) (fun y ↦ (hβ _ y.property).1) ⟨q, hq⟩)
  · rw [← (hβ _ hq).2, SmoothForm.mem_kerDistribution]
    exact SmoothForm.apply_reebProj_of_isContactFormAt (hβ _ hq).1 v
  · rw [← (hβ _ hq).2, SmoothForm.mem_kerDistribution] at ha
    exact SmoothForm.reebProj_of_apply_eq_zero ha

/-! ### The generator of the correcting flow -/

section Generator

variable {D : Π x : M, Submodule ℝ (TangentSpace I x)} {i : SmoothEmbedding J I ∞ Q M} {q : Q}
  {β : SmoothForm I M ℝ 1} (hβ : ∀ᶠ z in 𝓝 (i q), RoughForm.ker β.val z = D z)
  {Λ P : TangentSpace I (i q) →L[ℝ] TangentSpace I (i q)}
  (hΛ : ∀ v ∈ RoughForm.ker β.val (i q), ∀ w ∈ RoughForm.ker β.val (i q),
    mextDeriv β.val (i q) ![Λ v, w] + mextDeriv β.val (i q) ![v, Λ w] = 0)
include hβ hΛ

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q] [I.Boundaryless] [T2Space M] in
/-- At `i q`, let `β` define `D` near `i q`, and let `Λ` take values in `ker β`, be infinitesimally
symplectic on it for `dβ`, and kill the tangent image of `i`, isotropic for `D`. Then for every
`P` with values in `D (i q)`, the endomorphism `-Λ ∘ P` takes values in the Levi orthogonal of the
tangent image of `i`. -/
private theorem neg_comp_mem_leviOrthogonal {k : ℕ} (hD : IsContMDiffDistribution I 1 k D)
    (hiD : IsHorizontalMap J D i) (hΛβ : ∀ v, β.val (i q) ![Λ v] = 0)
    (hΛi : ∀ t, Λ (mfderiv J I i q t) = 0) (hP : ∀ v, P v ∈ D (i q)) (v : TangentSpace I (i q)) :
    (-Λ).comp P v ∈ leviOrthogonal J D i q := by
  have hmem {w : TangentSpace I (i q)} (hw : w ∈ D (i q)) : w ∈ RoughForm.ker β.val (i q) := by
    rwa [hβ.self_of_nhds]
  refine (mem_leviOrthogonal_iff_of_ker_eq hD hiD hβ).2 ⟨?_, fun t ↦ ?_⟩
  · change β.val (i q) ![-(Λ (P v))] = 0
    rw [SmoothForm.apply_neg_vec, hΛβ, neg_zero]
  · -- `dβ(di t, Λ (P v)) = -dβ(Λ (di t), P v) = 0`.
    have h := hΛ _ (hmem (hiD.mfderiv_mem q t)) _ (hmem (hP v))
    rw [hΛi, ← SmoothTwoForm.flat_mextDerivₗ_apply, ← SmoothTwoForm.flat_mextDerivₗ_apply,
      map_zero] at h
    have h0 : (0 : TangentSpace I (i q) →L[ℝ] ℝ) (P v) = 0 := rfl
    change mextDeriv β.val (i q) ![mfderiv J I i q t, -(Λ (P v))] = 0
    rw [← SmoothTwoForm.flat_mextDerivₗ_apply, map_neg]
    linarith

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q] [I.Boundaryless] [T2Space M] in
/-- At `i q`, let `β` define `D` near `i q` and let `Λ` be infinitesimally symplectic on `ker β` for
`dβ`. Then for every projection `P` onto `D (i q)`, the endomorphism `-Λ ∘ P` is symmetric for the
Levi form of `D` at `i q`, as long as it takes values in `D (i q)`. -/
private theorem distributionLeviForm_neg_comp_comm {k : ℕ} (hD : IsContMDiffDistribution I 1 k D)
    (hP : ∀ a ∈ D (i q), P a = a) (hL : ∀ v, (-Λ).comp P v ∈ D (i q)) (a b : D (i q)) :
    distributionLeviForm D (i q) ⟨(-Λ).comp P a, hL a⟩ b =
      distributionLeviForm D (i q) ⟨(-Λ).comp P b, hL b⟩ a := by
  have hmem {w : TangentSpace I (i q)} (hw : w ∈ D (i q)) : w ∈ RoughForm.ker β.val (i q) := by
    rwa [hβ.self_of_nhds]
  -- In the local defining form `β`, the claim is `dβ(-Λ a, b) = dβ(-Λ b, a)`.
  refine (distributionLeviForm_eq_iff_mextDeriv_eq hD hD hβ hβ (C := ContinuousLinearMap.id ℝ _)
    (c := LinearMap.id) (fun _ ↦ rfl) (fun _ ↦ (one_mul _).symm) ⟨(-Λ).comp P b, hL b⟩ a
    ⟨(-Λ).comp P a, hL a⟩ b).2 ?_
  have h := hΛ a (hmem a.property) b (hmem b.property)
  have hswap := mextDeriv_apply_swap β.val (i q) a (Λ b)
  change mextDeriv β.val (i q) ![-(Λ (P a)), b] = 1 * mextDeriv β.val (i q) ![-(Λ (P b)), a]
  rw [hP a a.property, hP b b.property, one_mul, ← SmoothTwoForm.flat_mextDerivₗ_apply,
    ← SmoothTwoForm.flat_mextDerivₗ_apply, map_neg, map_neg]
  rw [← SmoothTwoForm.flat_mextDerivₗ_apply, ← SmoothTwoForm.flat_mextDerivₗ_apply] at h hswap
  rw [hswap] at h
  -- `h` reads `dβ(Λ a, b) - dβ(Λ b, a) = 0`.
  change -(SmoothTwoForm.flat (mextDerivₗ I 1 β) (i q) (Λ a) b) =
    -(SmoothTwoForm.flat (mextDerivₗ I 1 β) (i q) (Λ b) a)
  linarith

end Generator

namespace IsContactDistributionFamily

omit [FiniteDimensional ℝ E'] in
/-- **The inverse of the linearized Gray isotopy solves the correcting equation.** At a point `x`
where the Gray vector field of `ξ` vanishes at all times, let `P` be a projection whose range is
preserved by the differentials of the flow `φ_{1,τ}` at `x`. Then the solution of `A' = L A`,
`A(0) = 1`, for the generator `L u = -Λ_{1-u}(x) ∘ P`, agrees on the range of `P` with the
differential of `φ_{1,0}`: it is `A u = dφ_{1,1-u}(x) ∘ P + (1 - P)`. -/
private theorem exists_hasDerivAt_neg_comp (hξ : IsContactDistributionFamily ξ) {x : M}
    (hz : ∀ u, distributionGrayVectorField ξ u x = 0) {P : TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPP : ∀ w, P (P w) = P w)
    (hGP : ∀ τ w, P (mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 1 τ) x
      (P w)) = mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 1 τ) x (P w)) :
    ∃ A : ℝ → E →L[ℝ] E, (∀ u, HasDerivAt A
      (((-((fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (distributionGrayVectorField ξ (1 - u)) (range I)) (extChartAt I x x) : E →L[ℝ] E) :
          TangentSpace I x →L[ℝ] TangentSpace I x)).comp P : E →L[ℝ] E).comp (A u)) u) ∧
      A 0 = 1 ∧ ∀ v, P v = v →
        A 1 v = mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 1 0) x v := by
  -- Name `P` and the linearized flow `G τ = dφ_{1,τ}(x)` as operators on the model space `E`.
  obtain ⟨Pq, hPq⟩ : ∃ Pq : E →L[ℝ] E, Pq = P := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → E →L[ℝ] E,
      G = fun τ ↦ mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 1 τ) x :=
    ⟨_, rfl⟩
  have hGd (τ : ℝ) : HasDerivAt G ((fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I
      (extChartAt I x).symm (distributionGrayVectorField ξ τ) (range I)) (extChartAt I x x) :
        E →L[ℝ] E).comp (G τ)) τ := by
    subst hG
    exact hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero
      (hξ.contMDiff_distributionGrayVectorField.of_le (by simp)) hz 1 τ
  have hG₁ (w : E) : G 1 w = w := by
    subst hG
    dsimp only
    rw [mfderiv_timeDependentFlowOf_self]
    rfl
  have hPP' (w : E) : Pq (Pq w) = Pq w := by
    subst hPq
    exact hPP w
  have hGP' (τ : ℝ) (w : E) : Pq (G τ (Pq w)) = G τ (Pq w) := by
    subst hPq hG
    exact hGP τ w
  refine ⟨fun u ↦ (G (1 - u)).comp Pq + (1 - Pq), fun u ↦ ?_, by ext w; simp [hG₁],
    fun v hv ↦ ?_⟩
  · have h := (hGd (1 - u)).clm_comp_add_one_sub hPP' (hGP' (1 - u))
    subst hPq hG
    exact h
  · -- On the range of `P`, `A 1 = G 0`.
    have key (w : E) (hw : Pq w = w) : ((G (1 - 1)).comp Pq + (1 - Pq)) w = G 0 w := by
      rw [sub_self]
      change G 0 (Pq w) + (w - Pq w) = G 0 w
      rw [hw, sub_self, add_zero]
    have hv' : Pq v = v := by
      subst hPq
      exact hv
    subst hG
    exact key v hv'

/-! ### The correcting contact flow -/

section Correction

variable (hξ : IsContactDistributionFamily ξ) (hc₀ : IsContactDistribution I ∞ (ξ 0))
  (i : SmoothEmbedding J I ∞ Q M) (hiD : IsHorizontalMap J (ξ 0) i)
  {U : Q → Set M} (hU : ∀ q, IsOpen (U q)) (hqU : ∀ q, i q ∈ U q)
  {α : Q → SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1}
  (hα : ∀ q t, ∀ y ∈ U q,
    IsContactFormAt
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) (α q)).val y ∧
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (α q)).kerDistribution y = ξ t y)
  {f : Q → ℝ → ℝ}
  (hx : ∀ q u,
    (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) (α q)).val (i q) =
      f q u • (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) (α q)).val
        (i q))
  (hd : ∀ q u, ∀ v ∈ RoughForm.ker
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) (α q)).val (i q),
    ∀ w ∈ RoughForm.ker
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) (α q)).val (i q),
      mextDeriv (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) (α q)).val
          (i q) ![v, w] =
        f q u * mextDeriv (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id)
          (α q)).val (i q) ![v, w])
include hξ hc₀ hiD hU hqU hα hx hd

/-- **The inverse of the linearized Gray isotopy along an isotropic submanifold is realized by a
contact flow.** Under the hypotheses of
`TauCeti.IsContactDistributionFamily.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self`,
there is a partial diffeomorphism `Γ` fixing `i(Q)`, whose differential carries `ξ_0` onto `ξ_0`,
inducing the identity on the contact lines along `i(Q)`, and whose differential at `i q` agrees on
`ξ_0 (i q)` with that of the flow `φ_{1,0}` of the Gray vector field from time `1` to time `0`. -/
private theorem exists_partialDiffeomorph_mfderiv_apply_eq_mfderiv_timeDependentFlowOf
    [SecondCountableTopology M] (hi : IsClosed (range i)) :
    ∃ Γ : PartialDiffeomorph I I M M ∞, range i ⊆ Γ.source ∧ range i ⊆ Γ.target ∧
      (∀ q, Γ (i q) = i q) ∧
      (∀ x ∈ Γ.source, (ξ 0 x).map (mfderiv I I Γ x).toLinearMap = ξ 0 (Γ x)) ∧
      (∀ q v, (ξ 0 (i q)).mkQ (mfderiv I I Γ (i q) v) = (ξ 0 (i q)).mkQ v) ∧
      ∀ q, ∀ v ∈ ξ 0 (i q), mfderiv I I Γ (i q) v =
        mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 1 0) (i q) v := by
  have hD := hc₀.isContMDiffDistribution.of_le (m := 1) (by simp)
  have hz (u : ℝ) (q : Q) : distributionGrayVectorField ξ u (i q) = 0 :=
    distributionGrayVectorField_eq_zero_of_forall_apply_eq_smul (hqU q) (hα q) (hx q) hξ u
  -- Near `i q`, the kernel of `α_0` is `ξ_0`.
  have hker (q : Q) : ∀ᶠ z in 𝓝 (i q), RoughForm.ker
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) (α q)).val z =
        ξ 0 z :=
    eventually_of_mem ((hU q).mem_nhds (hqU q)) fun z hz ↦
      (SmoothForm.kerDistribution_eq_ker _ z).symm.trans (hα q 0 z hz).2
  -- A projection `P` onto `ξ_0` along `i`, smooth in tangent coordinates.
  obtain ⟨P, hPs, hP⟩ := exists_projection i (D := ξ 0) fun q ↦ ⟨U q, hU q, hqU q, _,
    fun y hy ↦ hα q 0 y hy⟩
  -- The generator `L u q = -Λ_{1-u}(i q) ∘ P q`, where `Λ` is the linearization of the Gray
  -- vector field along `i(Q)`.
  set L : ℝ → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) := fun u q ↦
    (-((fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I (i q)).symm
      (distributionGrayVectorField ξ (1 - u)) (range I)) (extChartAt I (i q) (i q)) : E →L[ℝ] E) :
        TangentSpace I (i q) →L[ℝ] TangentSpace I (i q))).comp (P q)
  have hlin (u : ℝ) (q : Q) :=
    apply_fderiv_and_mextDeriv_fderiv_add (hqU q) (hα q) (hx q) hξ (hU q) (hd q) (1 - u)
  have hLD (u : ℝ) (q : Q) (v : TangentSpace I (i q)) : L u q v ∈ leviOrthogonal J (ξ 0) i q :=
    neg_comp_mem_leviOrthogonal (hker q) (hlin u q).2 hD hiD (hlin u q).1
      (fderiv_mpullbackWithin_mfderiv_eq_zero_of_forall_eq_zero
        (hξ.contMDiff_distributionGrayVectorField.of_le (by simp))
        (i.contMDiff.mdifferentiableAt (by simp)) hz _) (hP q).1 v
  -- The contact flow with linearization `L` along `i(Q)`.
  obtain ⟨Γ, hΓs, hΓt, hΓfix, hΓmap, hΓline, hΓd⟩ :=
    hc₀.exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_eq i hi hiD L
      (contMDiffAt_inTangentCoordinates_neg_fderiv_mpullbackWithin_comp_of_forall_eq_zero
        hξ.contMDiff_distributionGrayVectorField i.contMDiff hz hPs 1) hLD
      (fun u q ↦ distributionLeviForm_neg_comp_comm (hker q) (hlin u q).2 hD (hP q).2
        fun v ↦ leviOrthogonal_le (hLD u q v)) 0 1
  refine ⟨Γ, hΓs, hΓt, hΓfix, hΓmap, hΓline, fun q v hv ↦ ?_⟩
  -- At `i q`, the solution of `A' = L A`, `A 0 = 1`, agrees with `dφ_{1,0}` on `ξ_0`.
  have hmem {w : TangentSpace I (i q)} (hw : (SmoothForm.mpullback (Prod.mk 0)
      (contMDiff_const.prodMk contMDiff_id) (α q)).val (i q) ![w] = 0) : w ∈ ξ 0 (i q) := by
    rw [← (hker q).self_of_nhds]
    exact RoughForm.mem_ker.2 hw
  obtain ⟨A, hA, hA₀, hA₁⟩ := exists_hasDerivAt_neg_comp hξ (hz · q)
    (fun w ↦ (hP q).2 _ ((hP q).1 w)) fun τ w ↦ (hP q).2 _ (hmem
      (((apply_mfderiv_and_mextDeriv_mfderiv (hqU q) (hα q) (hx q) hξ (hU q) (hd q) 1 τ).1 _).trans
        (by rw [← RoughForm.mem_ker, (hker q).self_of_nhds]; exact (hP q).1 w)))
  rw [hΓd q A hA hA₀]
  exact hA₁ v ((hP q).2 v hv)

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q] hc₀ hiD in
/-- Composing Gray's partial isotopy `Θ = φ_{0,1}` with a partial diffeomorphism `Γ` which realizes
`dφ_{1,0}` on `ξ_0` along `i(Q)` gives a partial diffeomorphism carrying `ξ_0` onto `ξ_1`, with
identity differential on `ξ_0` along `i(Q)`. -/
private theorem exists_trans_grayPartialDiffeomorph {Γ : PartialDiffeomorph I I M M ∞}
    (hΓs : range i ⊆ Γ.source) (hΓt : range i ⊆ Γ.target) (hΓfix : ∀ q, Γ (i q) = i q)
    (hΓmap : ∀ x ∈ Γ.source, (ξ 0 x).map (mfderiv I I Γ x).toLinearMap = ξ 0 (Γ x))
    (hΓline : ∀ q v, (ξ 0 (i q)).mkQ (mfderiv I I Γ (i q) v) = (ξ 0 (i q)).mkQ v)
    (hΓd : ∀ q, ∀ v ∈ ξ 0 (i q), mfderiv I I Γ (i q) v =
      mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 1 0) (i q) v) :
    ∃ φ : PartialDiffeomorph I I M M ∞, range i ⊆ φ.source ∧ range i ⊆ φ.target ∧
      (∀ q, φ (i q) = i q) ∧
      (∀ x ∈ φ.source, (ξ 0 x).map (mfderiv I I φ x).toLinearMap = ξ 1 (φ x)) ∧
      (∀ q v, (ξ 0 (i q)).mkQ (mfderiv I I φ (i q) v) = (ξ 0 (i q)).mkQ v) ∧
      ∀ q, ∀ v ∈ ξ 0 (i q), mfderiv I I φ (i q) v = v := by
  have hK (q : Q) := eq_of_forall_apply_eq_smul (hqU q) (hα q) (hx q)
  set Θ := hξ.grayPartialDiffeomorph 0 1
  have hΘs (q : Q) : i q ∈ Θ.source := hξ.mem_grayPartialDiffeomorph_source (hK q) 0 1
  have hΘfix (q : Q) : Θ (i q) = i q := hξ.grayPartialDiffeomorph_apply_eq_self (hK q) 0 1
  -- At `i q`, the differential of `Θ` is that of `φ_{0,1}`, which preserves `α_0`.
  have hΘd (q : Q) (y : M) (hy : y = i q) (w : TangentSpace I y) : mfderiv I I Θ y w =
      mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 0 1) (i q) w := by
    subst hy
    rw [hξ.coe_grayPartialDiffeomorph]
  have hΘline (q : Q) (w : TangentSpace I (i q)) : (ξ 0 (i q)).mkQ
      (mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 0 1) (i q) w) =
        (ξ 0 (i q)).mkQ w := by
    refine (Submodule.Quotient.eq _).2 ?_
    rw [← (hα q 0 (i q) (hqU q)).2, SmoothForm.mem_kerDistribution]
    exact (ContinuousAlternatingMap.map_vecCons_sub _ _ _ ![]).trans (sub_eq_zero.2
      ((apply_mfderiv_and_mextDeriv_mfderiv (hqU q) (hα q) (hx q) hξ (hU q) (hd q) 0 1).1 w))
  have hsrc (q : Q) : i q ∈ (Γ.trans Θ).source := by
    rw [PartialDiffeomorph.trans_source]
    exact ⟨hΓs (mem_range_self q), by rw [mem_preimage, hΓfix]; exact hΘs q⟩
  refine ⟨Γ.trans Θ, ?_, ?_, fun q ↦ ?_, fun x hx ↦ ?_, fun q v ↦ ?_, fun q v hv ↦ ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact hsrc q
  · rintro _ ⟨q, rfl⟩
    rw [PartialDiffeomorph.trans_target]
    have hsymm : Θ.symm (i q) = i q := by
      conv_lhs => rw [← hΘfix q]
      exact Θ.left_inv (hΘs q)
    exact ⟨hξ.mem_grayPartialDiffeomorph_target (hK q) 0 1,
      by rw [mem_preimage, hsymm]; exact hΓt (mem_range_self q)⟩
  · rw [PartialDiffeomorph.coe_trans, Function.comp_apply, hΓfix, hΘfix]
  · have hx' := (PartialDiffeomorph.trans_source Γ Θ ▸ hx)
    rw [PartialDiffeomorph.mfderiv_trans Γ Θ (by simp) hx]
    exact (Submodule.map_comp _ _ _).trans
      ((congrArg (Submodule.map (mfderiv I I Θ (Γ x)).toLinearMap) (hΓmap x hx'.1)).trans
        (hξ.map_mfderiv_grayPartialDiffeomorph hx'.2))
  · rw [PartialDiffeomorph.mfderiv_trans Γ Θ (by simp) (hsrc q)]
    exact (congrArg (ξ 0 (i q)).mkQ (hΘd q _ (hΓfix q) _)).trans ((hΘline q _).trans (hΓline q v))
  · -- At `i q`, the differential of `Γ.trans Θ` is `dφ_{0,1} ∘ dφ_{1,0} = dφ_{1,1} = 1` on `ξ_0`.
    rw [PartialDiffeomorph.mfderiv_trans Γ Θ (by simp) (hsrc q)]
    have h := mfderiv_timeDependentFlowOf_eq_comp_of_forall_eq_zero
      (hξ.contMDiff_distributionGrayVectorField.of_le (by simp))
      (distributionGrayVectorField_eq_zero_of_forall_apply_eq_smul (hqU q) (hα q) (hx q) hξ) 1 0 1
    rw [mfderiv_timeDependentFlowOf_self] at h
    exact (hΘd q _ (hΓfix q) _).trans ((congrArg
      (mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) 0 1) (i q))
        (hΓd q v hv)).trans (congrArg (fun T ↦ T v) h).symm)

end Correction

/-! ### Gray's isotopy corrected along an isotropic submanifold -/

/-- **Gray's isotopy of contact structures corrected along an isotropic submanifold.** Let `ξ_t`
be a smooth family of contact structures on a Hausdorff, second countable, finite-dimensional
manifold `M` without boundary, given by their hyperplanes alone, and let `i : Q → M` be a smooth
embedding with closed image, isotropic for `ξ_0`. Suppose that the first-order contact data of the
family do not move along `i(Q)`: near every point `i q` the hyperplanes `ξ_t` are, at all times, the
kernels of the slices `α_t` of a smooth family of one-forms on `M` which are contact there, and at
`i q` these slices are proportional to first order on the contact hyperplanes,
`(α_u)_{i q} = f u • (α_0)_{i q}` and `(dα_u)_{i q} = f u • (dα_0)_{i q}` on `ξ_0 (i q)`. Then there
is a partial diffeomorphism `φ` of `M`, whose source and target contain `i(Q)`, which fixes `i(Q)`
pointwise, whose differential carries `ξ_0` onto `ξ_1` at every point of its source, which induces
the identity on the contact lines `T_{i q} M ⧸ ξ_0 (i q)`, and whose differential at every point of
`i(Q)` is the identity on the contact hyperplane `ξ_0 (i q)`. In particular `φ` induces the identity
on the conformal symplectic normal spaces of `i(Q)`. Neither `Q` nor `M` need be compact, and the
contact lines need not be trivial, even along `i(Q)`. -/
theorem exists_partialDiffeomorph_map_mfderiv_eq_mfderiv_apply_eq_self
    [SecondCountableTopology M] (hξ : IsContactDistributionFamily ξ)
    (hc₀ : IsContactDistribution I ∞ (ξ 0)) (i : SmoothEmbedding J I ∞ Q M)
    (hi : IsClosed (range i)) (hiD : IsHorizontalMap J (ξ 0) i)
    (hloc : ∀ q, ∃ U : Set M, IsOpen U ∧ i q ∈ U ∧
      ∃ α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1, ∃ f : ℝ → ℝ,
        (∀ t, ∀ y ∈ U,
          IsContactFormAt
              (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val y ∧
            (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
              α).kerDistribution y = ξ t y) ∧
        (∀ u,
          (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
            f u • (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val
              (i q)) ∧
        ∀ u, ∀ v ∈ RoughForm.ker
            (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q),
          ∀ w ∈ RoughForm.ker
            (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q),
            mextDeriv (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id)
                α).val (i q) ![v, w] =
              f u * mextDeriv (SmoothForm.mpullback (Prod.mk 0)
                (contMDiff_const.prodMk contMDiff_id) α).val (i q) ![v, w]) :
    ∃ φ : PartialDiffeomorph I I M M ∞, range i ⊆ φ.source ∧ range i ⊆ φ.target ∧
      (∀ q, φ (i q) = i q) ∧
      (∀ x ∈ φ.source, (ξ 0 x).map (mfderiv I I φ x).toLinearMap = ξ 1 (φ x)) ∧
      (∀ q v, (ξ 0 (i q)).mkQ (mfderiv I I φ (i q) v) = (ξ 0 (i q)).mkQ v) ∧
      ∀ q, ∀ v ∈ ξ 0 (i q), mfderiv I I φ (i q) v = v := by
  choose U hU hqU α f hα hx hd using hloc
  obtain ⟨Γ, hΓs, hΓt, hΓfix, hΓmap, hΓline, hΓd⟩ :=
    exists_partialDiffeomorph_mfderiv_apply_eq_mfderiv_timeDependentFlowOf hξ hc₀ i hiD hU hqU hα
      hx hd hi
  exact exists_trans_grayPartialDiffeomorph hξ i hU hqU hα hx hd hΓs hΓt hΓfix hΓmap hΓline hΓd

end IsContactDistributionFamily

end TauCeti
