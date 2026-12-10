/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Gray.Stationary
public import TauCeti.Geometry.Contact.Hamiltonian.PrescribedLinearization
import TauCeti.Geometry.Contact.Flat
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Gray's isotopy corrected to the identity on the contact hyperplanes

Let `α_t = ι_t^* α` be a smooth family of contact forms on a Hausdorff, second countable,
finite-dimensional manifold `M` without boundary, represented by a one-form `α` on `ℝ × M`, and let
`i : Q → M` be a smooth embedding with closed image which is isotropic, `i^* α_0 = 0`. Suppose
that along `i(Q)` the first-order contact data of the family do not move: the values
`(α_t)_{i q}` and the restrictions of `(dα_t)_{i q}` to the contact hyperplanes do not depend on
`t`. Gray's isotopy `φ_{s,t}` then fixes `i(Q)` pointwise, pulls `α_t` back to a positive multiple
of `α_s`, and to `α_s` itself along `i(Q)`
(`TauCeti.SmoothForm.mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq`).
Its differentials `G_u = dφ_{s,u}(i q)` preserve `α_s` and `dα_s` on the contact hyperplane
(`TauCeti.Geometry.Contact.Gray.Stationary`), but they need not be the identity there, so
Gray's isotopy can act nontrivially on the conformal symplectic normal spaces of `i(Q)`.

This file corrects it. There is a partial diffeomorphism `φ` fixing `i(Q)` pointwise, pulling
`α_t` back to a positive multiple of `α_s` and to `α_s` itself along `i(Q)`, whose differential at
every point of `i(Q)` is the identity on the contact hyperplane
(`TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_self`). So it
induces the identity on the contact lines and on the conformal symplectic normal spaces. This is
the correcting step of the isotropic neighbourhood theorem of contact geometry: there the first
germ, built by Gray's isotopy of an interpolation, induces a conformal symplectic normal map that is
only homotopic to the prescribed one, through the path of normal maps of the isotopy, and an
additional contact flow undoes that path.

**The correction.** Let `R` be the Reeb vector of `α_s` at `i q` and `π v = v - α_s(v) R` the
projection along it. The corrected normal maps `B_u = G_u π + (1 - π)` agree with `G_u` on the
contact hyperplane, fix `R`, preserve `α_s` and are invertible, with `B_s = 1`. Their inverses solve
the linear equation `A' = L A`, `A(s) = 1`, for the generator `L_u = -B_u⁻¹ B_u'`. Differentiating
the invariance of `α_s` and of `dα_s` shows that `L_u` takes values in the contact hyperplane, is
symmetric for `dα_s` (`dα_s(L v, w) = dα_s(L w, v)`), and kills the tangent vectors of `i(Q)`,
since `i(Q)` is isotropic and fixed by the isotopy. In tangent coordinates `L` is a smooth function
of `(u, q)`: the normal maps are differentials of the jointly smooth isotopy
(`ContMDiffAt.mfderiv`), their time derivatives are smooth by the regularity of parameter
derivatives (`TauCeti.Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry`), the Reeb projection is
smooth along `i`, and inversion is smooth. So `L` is realized along `i(Q)` by a contactomorphism
germ `θ` of `α_s` fixing `i(Q)`
(`TauCeti.SmoothForm.IsContactForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_eq`), with
differential `B_t⁻¹` along `i(Q)`, and `φ = φ_{s,t} ∘ θ` has differential `G_t B_t⁻¹`, the
identity on the contact hyperplane.

## Main results

* `TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_self`: Gray's
  isotopy along an isotropic submanifold of stationary first-order data, corrected to have the
  identity as differential on the contact hyperplanes along the submanifold.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem, Theorem 2.5.8, and its proof).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1}
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q]
  {i : SmoothEmbedding J I ∞ Q M}

/-! ### The normal path corrected to fix the Reeb vector -/

/-! ### Algebra of conjugation -/

/-- Conjugating by mutually inverse elements commutes with `Ring.inverse`. -/
private theorem ringInverse_mul_mul {R : Type*} [MonoidWithZero R] {C D X : R} (hCD : C * D = 1)
    (hDC : D * C = 1) : Ring.inverse (C * X * D) = C * Ring.inverse X * D := by
  by_cases hX : IsUnit X
  · obtain ⟨u, rfl⟩ := hX
    let v : Rˣ := ⟨C * u * D, C * ↑u⁻¹ * D, by
      rw [show C * ↑u * D * (C * ↑u⁻¹ * D) = C * ↑u * (D * C) * ↑u⁻¹ * D by simp only [mul_assoc],
        hDC, mul_one, mul_assoc C, Units.mul_inv, mul_one, hCD], by
      rw [show C * ↑u⁻¹ * D * (C * ↑u * D) = C * ↑u⁻¹ * (D * C) * ↑u * D by simp only [mul_assoc],
        hDC, mul_one, mul_assoc C, Units.inv_mul, mul_one, hCD]⟩
    rw [show C * ↑u * D = ↑v from rfl, Ring.inverse_unit, Ring.inverse_unit]
    rfl
  · rw [Ring.inverse_non_unit X hX, mul_zero, zero_mul]
    refine Ring.inverse_non_unit _ fun h ↦ hX ?_
    -- `X = D (C X D) C` is then a product of units.
    have hC : IsUnit C := (⟨C, D, hCD, hDC⟩ : Rˣ).isUnit
    have hD : IsUnit D := (⟨D, C, hDC, hCD⟩ : Rˣ).isUnit
    have : X = D * (C * X * D) * C := by
      rw [show D * (C * X * D) * C = (D * C) * X * (D * C) by simp only [mul_assoc], hDC, one_mul,
        mul_one]
    rw [this]
    exact (hD.mul h).mul hC

/-- The conjugate of a corrected map. -/
private theorem mul_add_one_sub_mul {R : Type*} [Ring R] {C D G P : R} (hCD : C * D = 1)
    (hDC : D * C = 1) :
    C * (G * P + (1 - P)) * D = (C * G * D) * (C * P * D) + (1 - C * P * D) := by
  rw [show (C * G * D) * (C * P * D) = C * G * (D * C) * P * D by simp only [mul_assoc], hDC,
    mul_one, mul_add, add_mul, mul_sub, sub_mul, mul_one, hCD]
  simp only [mul_assoc]

/-- The conjugate of the generator of the corrected path. -/
private theorem mul_neg_ringInverse_mul_mul {R : Type*} [Ring R] {C D G G' P : R}
    (hCD : C * D = 1) (hDC : D * C = 1) :
    C * (-Ring.inverse (G * P + (1 - P)) * (G' * P)) * D =
      -Ring.inverse ((C * G * D) * (C * P * D) + (1 - C * P * D)) *
        ((C * G' * D) * (C * P * D)) := by
  rw [← mul_add_one_sub_mul hCD hDC, ringInverse_mul_mul hCD hDC]
  rw [show -(C * Ring.inverse (G * P + (1 - P)) * D) * (C * G' * D * (C * P * D)) =
      -(C * Ring.inverse (G * P + (1 - P)) * (D * C) * G' * (D * C) * P * D) by
    simp only [mul_assoc, neg_mul]]
  rw [hDC, mul_one, mul_one]
  simp only [mul_assoc, neg_mul, mul_neg]

/-! ### The data along the submanifold, in the model space -/

/-- The value of `α_s` at `i q`, as a covector on the model space. -/
private def formAt (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (i : SmoothEmbedding J I ∞ Q M) (s : ℝ) (q : Q) : E →L[ℝ] ℝ :=
  degreeOneEquiv (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α) (i q)

/-- The exterior derivative of `α_s` at `i q`, as a bilinear form on the model space. -/
private def leviAt (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (i : SmoothEmbedding J I ∞ Q M) (s : ℝ) (q : Q) : E →L[ℝ] E →L[ℝ] ℝ :=
  SmoothTwoForm.flat
    (mextDerivₗ I 1 (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α)) (i q)

/-- The Reeb vector of `α_s` at `i q`. -/
private def reebAt (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (i : SmoothEmbedding J I ∞ Q M) (s : ℝ) (q : Q) : E :=
  (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).reebVectorField (i q)

/-- The projection `v ↦ v - α_s(v) R` along the Reeb vector `R` of `α_s` at `i q`. -/
private def reebProjAlong (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (i : SmoothEmbedding J I ∞ Q M) (s : ℝ) (q : Q) : E →L[ℝ] E :=
  1 - (formAt α i s q).smulRight (reebAt α i s q)

/-- The differential at `i q` of Gray's isotopy from time `s` to time `u`: Gray's isotopy fixes
`i q`, so this is an endomorphism of `T_{i q} M`, read on the model space. -/
private def grayNormalMap (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (i : SmoothEmbedding J I ∞ Q M) (s u : ℝ) (q : Q) : E →L[ℝ] E :=
  mfderiv I I (timeDependentFlowOf α.grayVectorField s u) (i q)

/-- The normal map `G` of Gray's isotopy corrected to fix the Reeb vector `R` of `α_s`:
`v ↦ G (v - α_s(v) R) + α_s(v) R`. On the contact hyperplane it is `G`. -/
private def correctedNormalMap (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (i : SmoothEmbedding J I ∞ Q M) (s u : ℝ) (q : Q) : E →L[ℝ] E :=
  grayNormalMap α i s u q * reebProjAlong α i s q + (1 - reebProjAlong α i s q)

/-- The time derivative of the normal maps of Gray's isotopy. -/
private def grayNormalMapDeriv (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (i : SmoothEmbedding J I ∞ Q M) (s u : ℝ) (q : Q) : E →L[ℝ] E :=
  deriv (fun u ↦ grayNormalMap α i s u q) u

/-- The generator `L = -B⁻¹ B'` of the inverse path of the corrected normal maps `B`: the
solution of `A' = L A`, `A(s) = 1`, is `A(u) = B(u)⁻¹`. -/
private def correctionGenerator (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (i : SmoothEmbedding J I ∞ Q M) (s u : ℝ) (q : Q) : E →L[ℝ] E :=
  -Ring.inverse (correctedNormalMap α i s u q) *
    (grayNormalMapDeriv α i s u q * reebProjAlong α i s q)

private theorem formAt_apply (s : ℝ) (q : Q) (v : TangentSpace I (i q)) :
    formAt α i s q v =
      (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val (i q) ![v] :=
  degreeOneEquiv_apply_apply_vec _ _ v

private theorem leviAt_apply (s : ℝ) (q : Q) (a b : TangentSpace I (i q)) :
    leviAt α i s q a b =
      mextDeriv (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
        ![a, b] := by
  change SmoothTwoForm.flat
    (mextDerivₗ I 1 (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α)) (i q) a b = _
  rw [SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]

private theorem leviAt_swap (s : ℝ) (q : Q) (a b : E) :
    leviAt α i s q a b = -leviAt α i s q b a :=
  (leviAt_apply s q a b).trans ((mextDeriv_apply_swap _ _ a b).trans
    (congrArg Neg.neg (leviAt_apply s q b a).symm))

private theorem reebProjAlong_apply (s : ℝ) (q : Q) (v : E) :
    reebProjAlong α i s q v = v - formAt α i s q v • reebAt α i s q :=
  rfl

private theorem correctedNormalMap_apply (s u : ℝ) (q : Q) (v : E) :
    correctedNormalMap α i s u q v =
      grayNormalMap α i s u q (reebProjAlong α i s q v) + (v - reebProjAlong α i s q v) :=
  rfl

private theorem correctionGenerator_apply (s u : ℝ) (q : Q) (v : E) :
    correctionGenerator α i s u q v =
      -Ring.inverse (correctedNormalMap α i s u q)
        (grayNormalMapDeriv α i s u q (reebProjAlong α i s q v)) :=
  rfl

/-- At the initial time the normal map is the identity. -/
private theorem grayNormalMap_self (s : ℝ) (q : Q) : grayNormalMap α i s s q = 1 :=
  mfderiv_timeDependentFlowOf_self _ _ _

/-- At the initial time the corrected normal map is the identity. -/
private theorem correctedNormalMap_self (s : ℝ) (q : Q) : correctedNormalMap α i s s q = 1 := by
  rw [correctedNormalMap, grayNormalMap_self, one_mul, add_sub_cancel]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-! ### The Reeb projection -/

section Reeb

variable (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)

include hc

omit [I.Boundaryless] [T2Space M] in
private theorem formAt_reebAt (s : ℝ) (q : Q) : formAt α i s q (reebAt α i s q) = 1 :=
  (formAt_apply s q _).trans (apply_reebVectorField_of_isContactFormAt
    (isContactForm_iff_forall_isContactFormAt.1 (hc s) (i q)))

omit [I.Boundaryless] [T2Space M] in
private theorem leviAt_reebAt_right (s : ℝ) (q : Q) (a : E) :
    leviAt α i s q a (reebAt α i s q) = 0 :=
  (leviAt_apply s q _ _).trans (mextDeriv_reebVectorField_right_of_isContactFormAt
    (isContactForm_iff_forall_isContactFormAt.1 (hc s) (i q)) a)

omit [I.Boundaryless] [T2Space M] in
private theorem formAt_reebProjAlong (s : ℝ) (q : Q) (v : E) :
    formAt α i s q (reebProjAlong α i s q v) = 0 := by
  rw [reebProjAlong_apply, map_sub, map_smul, formAt_reebAt hc, smul_eq_mul, mul_one, sub_self]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] hc in
private theorem reebProjAlong_of_formAt_eq_zero {s : ℝ} {q : Q} {v : E}
    (hv : formAt α i s q v = 0) : reebProjAlong α i s q v = v := by
  rw [reebProjAlong_apply, hv, zero_smul, sub_zero]

omit [I.Boundaryless] [T2Space M] in
private theorem reebProjAlong_reebAt (s : ℝ) (q : Q) :
    reebProjAlong α i s q (reebAt α i s q) = 0 := by
  rw [reebProjAlong_apply, formAt_reebAt hc, one_smul, sub_self]

omit [I.Boundaryless] [T2Space M] in
/-- The exterior derivative of `α_s` does not see the Reeb component. -/
private theorem leviAt_reebProjAlong_right (s : ℝ) (q : Q) (a w : E) :
    leviAt α i s q a (reebProjAlong α i s q w) = leviAt α i s q a w := by
  rw [reebProjAlong_apply, map_sub, map_smul, leviAt_reebAt_right hc, smul_zero, sub_zero]

end Reeb

section NormalMap

variable (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
  (hx : ∀ q u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
    (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q))

include hc hx

omit [T2Space M] in
/-- The Gray vector field vanishes along the submanifold. -/
private theorem grayVectorField_apply_eq_zero (q : Q) (u : ℝ) : α.grayVectorField u (i q) = 0 :=
  grayVectorField_eq_zero_of_kerDistribution_eq hc (kerDistribution_eq_of_forall_apply_eq (hx q))
    u

/-- Gray's isotopy fixes the submanifold. -/
private theorem timeDependentFlowOf_grayVectorField_apply_eq_self (q : Q) (s u : ℝ) :
    timeDependentFlowOf α.grayVectorField s u (i q) = i q :=
  timeDependentFlowOf_eq_self_of_forall_eq_zero ((contMDiff_grayVectorField hc).of_le (by simp))
    (grayVectorField_apply_eq_zero hc hx q) s u

/-- Gray's partial isotopy is defined along the submanifold. -/
private theorem mem_grayPartialDiffeomorph_source_apply (q : Q) (s u : ℝ) :
    i q ∈ (grayPartialDiffeomorph hc s u).source :=
  mem_grayPartialDiffeomorph_source hc (kerDistribution_eq_of_forall_apply_eq (hx q)) s u


/-- The normal maps preserve the values of all the forms `α_r`, equal along the submanifold. -/
private theorem formAt_grayNormalMap (q : Q) (s u r : ℝ) (w : E) :
    formAt α i r q (grayNormalMap α i s u q w) = formAt α i r q w := by
  have h := apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq hc (hx q) s u w
  calc formAt α i r q (grayNormalMap α i s u q w)
      = (mpullback (Prod.mk r) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
          ![grayNormalMap α i s u q w] := formAt_apply r q _
    _ = (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
          ![grayNormalMap α i s u q w] := congrArg (fun f ↦ f ![grayNormalMap α i s u q w]) (hx q r)
    _ = (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q) ![w] := h
    _ = (mpullback (Prod.mk r) (contMDiff_const.prodMk contMDiff_id) α).val (i q) ![w] :=
          congrArg (fun f ↦ f ![w]) (hx q r).symm
    _ = formAt α i r q w := (formAt_apply r q _).symm

/-- The normal maps are injective. -/
private theorem injective_grayNormalMap (q : Q) (s u : ℝ) :
    Injective (grayNormalMap α i s u q) := by
  have h := (grayPartialDiffeomorph hc s u).isInvertible_mfderiv (by simp)
    (mem_grayPartialDiffeomorph_source_apply hc hx q s u)
  rw [coe_grayPartialDiffeomorph hc] at h
  exact h.injective

/-- The normal maps fix the tangent vectors of the submanifold. -/
private theorem grayNormalMap_mfderiv (q : Q) (s u : ℝ) (v : TangentSpace J q) :
    grayNormalMap α i s u q (mfderiv J I i q v) = mfderiv J I i q v := by
  have hfix : timeDependentFlowOf α.grayVectorField s u ∘ i = i :=
    funext fun q ↦ timeDependentFlowOf_grayVectorField_apply_eq_self hc hx q s u
  have hd : MDifferentiableAt I I (timeDependentFlowOf α.grayVectorField s u) (i q) := by
    rw [← coe_grayPartialDiffeomorph hc]
    exact (grayPartialDiffeomorph hc s u).mdifferentiableAt (by simp)
      (mem_grayPartialDiffeomorph_source_apply hc hx q s u)
  have h := mfderiv_comp_apply (I' := I) q hd (i.contMDiff.mdifferentiableAt (by simp)) v
  rw [hfix] at h
  exact h.symm

/-- The normal maps are differentiable in time. -/
private theorem hasDerivAt_grayNormalMap (q : Q) (s u : ℝ) :
    HasDerivAt (fun u ↦ grayNormalMap α i s u q) (grayNormalMapDeriv α i s u q) u :=
  (hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero (X := α.grayVectorField) (p := i q)
    ((contMDiff_grayVectorField hc).of_le (by simp)) (grayVectorField_apply_eq_zero hc hx q) s
    u).differentiableAt.hasDerivAt

/-- A time derivative of a quantity `u ↦ f (G_u w)` which does not depend on time vanishes. -/
private theorem apply_grayNormalMapDeriv_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (q : Q) (s u : ℝ) (f : E →L[ℝ] F) (w : E)
    (hf : ∀ u, f (grayNormalMap α i s u q w) = f w) : f (grayNormalMapDeriv α i s u q w) = 0 := by
  have h := f.hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_grayNormalMap hc hx q s u).clm_apply (hasDerivAt_const u w))
  simp only [Function.comp_def, hf, map_zero, add_zero] at h
  exact h.unique (hasDerivAt_const u (f w))

/-- The time derivatives of the normal maps take values in the contact hyperplanes. -/
private theorem formAt_grayNormalMapDeriv (q : Q) (s u : ℝ) (w : E) :
    formAt α i s q (grayNormalMapDeriv α i s u q w) = 0 :=
  apply_grayNormalMapDeriv_eq_zero hc hx q s u _ w fun u ↦ formAt_grayNormalMap hc hx q s u s w

/-- The time derivatives of the normal maps kill the tangent vectors of the submanifold. -/
private theorem grayNormalMapDeriv_mfderiv (q : Q) (s u : ℝ) (v : TangentSpace J q) :
    grayNormalMapDeriv α i s u q (mfderiv J I i q v) = 0 :=
  apply_grayNormalMapDeriv_eq_zero hc hx q s u (ContinuousLinearMap.id ℝ E) _ fun u ↦
    grayNormalMap_mfderiv hc hx q s u v

end NormalMap

/-! ### The corrected normal maps and the generator -/

section Corrected

variable (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
  (hx : ∀ q u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
    (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The corrected normal map agrees with the normal map on the contact hyperplane. -/
private theorem correctedNormalMap_of_formAt_eq_zero {s u : ℝ} {q : Q} {v : E}
    (hv : formAt α i s q v = 0) : correctedNormalMap α i s u q v = grayNormalMap α i s u q v := by
  rw [correctedNormalMap_apply, reebProjAlong_of_formAt_eq_zero hv, sub_self, add_zero]

include hc hx

/-- The corrected normal map preserves the value of `α_s`. -/
private theorem formAt_correctedNormalMap (s u : ℝ) (q : Q) (v : E) :
    formAt α i s q (correctedNormalMap α i s u q v) = formAt α i s q v := by
  rw [correctedNormalMap_apply, map_add, map_sub, formAt_grayNormalMap hc hx,
    formAt_reebProjAlong hc, zero_add, sub_zero]

/-- The corrected normal map is injective, hence a unit. -/
private theorem isUnit_correctedNormalMap (s u : ℝ) (q : Q) :
    IsUnit (correctedNormalMap α i s u q) := by
  rw [← ContinuousLinearMap.isInvertible_iff_isUnit,
    ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl]
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  -- The vector lies in the contact hyperplane, where the map is the normal map.
  have h0 : formAt α i s q v = 0 := by
    rw [← formAt_correctedNormalMap hc hx s u q v, hv, map_zero]
  rw [correctedNormalMap_of_formAt_eq_zero h0] at hv
  exact injective_grayNormalMap hc hx q s u (hv.trans (map_zero _).symm)

private theorem correctedNormalMap_ringInverse_apply (s u : ℝ) (q : Q) (v : E) :
    correctedNormalMap α i s u q (Ring.inverse (correctedNormalMap α i s u q) v) = v :=
  congrArg (fun X : E →L[ℝ] E ↦ X v)
    (Ring.mul_inverse_cancel _ (isUnit_correctedNormalMap hc hx s u q))

/-- The inverse of the corrected normal map preserves the value of `α_s`. -/
private theorem formAt_ringInverse_correctedNormalMap (s u : ℝ) (q : Q) (v : E) :
    formAt α i s q (Ring.inverse (correctedNormalMap α i s u q) v) = formAt α i s q v := by
  have h := formAt_correctedNormalMap hc hx s u q (Ring.inverse (correctedNormalMap α i s u q) v)
  rw [correctedNormalMap_ringInverse_apply hc hx] at h
  exact h.symm

/-- The corrected normal maps fix the tangent vectors of an isotropic submanifold. -/
private theorem correctedNormalMap_mfderiv {s u : ℝ} {q : Q} {v : TangentSpace J q}
    (hv : formAt α i s q (mfderiv J I i q v) = 0) :
    correctedNormalMap α i s u q (mfderiv J I i q v) = mfderiv J I i q v := by
  exact (correctedNormalMap_of_formAt_eq_zero hv).trans (grayNormalMap_mfderiv hc hx q s u v)

/-- The generator takes values in the contact hyperplane. -/
private theorem formAt_correctionGenerator (s u : ℝ) (q : Q) (v : E) :
    formAt α i s q (correctionGenerator α i s u q v) = 0 := by
  rw [correctionGenerator_apply, map_neg, formAt_ringInverse_correctedNormalMap hc hx,
    formAt_grayNormalMapDeriv hc hx, neg_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] hc hx in
/-- The generator kills the contact vectors which the time derivative of the normal map kills. -/
private theorem correctionGenerator_eq_zero {s u : ℝ} {q : Q} {w : E} (hw : formAt α i s q w = 0)
    (hG : grayNormalMapDeriv α i s u q w = 0) : correctionGenerator α i s u q w = 0 := by
  rw [correctionGenerator_apply, reebProjAlong_of_formAt_eq_zero hw, hG, map_zero, neg_zero]

/-- The generator kills the tangent vectors of an isotropic submanifold. -/
private theorem correctionGenerator_mfderiv {s u : ℝ} {q : Q} {v : TangentSpace J q}
    (hv : formAt α i s q (mfderiv J I i q v) = 0) :
    correctionGenerator α i s u q (mfderiv J I i q v) = 0 :=
  correctionGenerator_eq_zero hv (grayNormalMapDeriv_mfderiv hc hx q s u v)

/-- The inverses of the corrected normal maps solve `A' = L A`. -/
private theorem hasDerivAt_ringInverse_correctedNormalMap (s u : ℝ) (q : Q) :
    HasDerivAt (fun u ↦ Ring.inverse (correctedNormalMap α i s u q))
      (correctionGenerator α i s u q * Ring.inverse (correctedNormalMap α i s u q)) u := by
  obtain ⟨B, hB⟩ := isUnit_correctedNormalMap hc hx s u q
  have hd : HasDerivAt (fun u ↦ correctedNormalMap α i s u q)
      (grayNormalMapDeriv α i s u q * reebProjAlong α i s q) u :=
    ((hasDerivAt_grayNormalMap hc hx q s u).mul_const (reebProjAlong α i s q)).add_const
      (1 - reebProjAlong α i s q)
  refine ((hasFDerivAt_ringInverse (𝕜 := ℝ) B).comp_hasDerivAt_of_eq u hd hB).congr_deriv ?_
  rw [correctionGenerator, ← hB, Ring.inverse_unit, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply]
  simp only [neg_mul, mul_assoc]

variable (hd : ∀ q u, ∀ v ∈ RoughForm.ker
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q),
    ∀ w ∈ RoughForm.ker (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q),
      mextDeriv (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val (i q) ![v, w] =
        mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q) ![v, w])

include hd

/-- The normal maps preserve `dα_s` on the contact hyperplane. -/
private theorem leviAt_grayNormalMap (q : Q) (s u : ℝ) {a b : E} (ha : formAt α i s q a = 0)
    (hb : formAt α i s q b = 0) :
    leviAt α i s q (grayNormalMap α i s u q a) (grayNormalMap α i s u q b) =
      leviAt α i s q a b := by
  have h0 {z : E} (hz : formAt α i s q z = 0) :
      z ∈ RoughForm.ker (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val
        (i q) := by
    refine RoughForm.mem_ker.2 ?_
    have h := (formAt_apply s q z).symm.trans hz
    exact (congrArg (fun f ↦ f ![z]) (hx q s)).symm.trans h
  have hGa := h0 ((formAt_grayNormalMap hc hx q s u s a).trans ha)
  have hGb := h0 ((formAt_grayNormalMap hc hx q s u s b).trans hb)
  calc leviAt α i s q (grayNormalMap α i s u q a) (grayNormalMap α i s u q b)
      = mextDeriv (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
          ![grayNormalMap α i s u q a, grayNormalMap α i s u q b] := leviAt_apply s q _ _
    _ = mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
          ![grayNormalMap α i s u q a, grayNormalMap α i s u q b] := hd q s _ hGa _ hGb
    _ = mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
          ![a, b] :=
        mextDeriv_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq hc (hx q) (hd q)
          s u (h0 ha) (h0 hb)
    _ = mextDeriv (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
          ![a, b] := (hd q s _ (h0 ha) _ (h0 hb)).symm
    _ = leviAt α i s q a b := (leviAt_apply s q a b).symm

/-- Differentiating the invariance of `dα_s` on the contact hyperplane. -/
private theorem leviAt_grayNormalMapDeriv_add (q : Q) (s u : ℝ) {a b : E}
    (ha : formAt α i s q a = 0) (hb : formAt α i s q b = 0) :
    leviAt α i s q (grayNormalMapDeriv α i s u q a) (grayNormalMap α i s u q b) +
      leviAt α i s q (grayNormalMap α i s u q a) (grayNormalMapDeriv α i s u q b) = 0 := by
  set B := leviAt α i s q
  have hG := hasDerivAt_grayNormalMap hc hx q s u
  have h := (B.hasFDerivAt.comp_hasDerivAt u (hG.clm_apply (hasDerivAt_const u a))).clm_apply
    (hG.clm_apply (hasDerivAt_const u b))
  simp only [Function.comp_def, map_zero, add_zero] at h
  have hconst : (fun u ↦ B (grayNormalMap α i s u q a) (grayNormalMap α i s u q b)) =
      fun _ ↦ B a b :=
    funext fun u ↦ leviAt_grayNormalMap hc hx hd q s u ha hb
  rw [hconst] at h
  exact h.unique (hasDerivAt_const u (B a b))

/-- The inverse of the corrected normal map is adjoint to it for `dα_s` on the contact
hyperplane. -/
private theorem leviAt_ringInverse_correctedNormalMap (q : Q) (s u : ℝ) {c b : E}
    (hc' : formAt α i s q c = 0) (hb : formAt α i s q b = 0) :
    leviAt α i s q (Ring.inverse (correctedNormalMap α i s u q) c) b =
      leviAt α i s q c (grayNormalMap α i s u q b) := by
  set c' := Ring.inverse (correctedNormalMap α i s u q) c
  have hc'0 : formAt α i s q c' = 0 :=
    (formAt_ringInverse_correctedNormalMap hc hx s u q c).trans hc'
  have hcc : grayNormalMap α i s u q c' = c :=
    (correctedNormalMap_of_formAt_eq_zero hc'0).symm.trans
      (correctedNormalMap_ringInverse_apply hc hx s u q c)
  rw [← leviAt_grayNormalMap hc hx hd q s u hc'0 hb, hcc]

/-- The generator is symmetric for `dα_s`: `dα_s(L v, w) = dα_s(L w, v)`. -/
private theorem leviAt_correctionGenerator_comm (s u : ℝ) (q : Q) (v w : E) :
    leviAt α i s q (correctionGenerator α i s u q v) w =
      leviAt α i s q (correctionGenerator α i s u q w) v := by
  set a := reebProjAlong α i s q v
  set b := reebProjAlong α i s q w
  have ha : formAt α i s q a = 0 := formAt_reebProjAlong hc s q v
  have hb : formAt α i s q b = 0 := formAt_reebProjAlong hc s q w
  -- Only the contact components of `v` and `w` matter.
  have key (v w : E) : leviAt α i s q (correctionGenerator α i s u q v) w =
      -leviAt α i s q (grayNormalMapDeriv α i s u q (reebProjAlong α i s q v))
        (grayNormalMap α i s u q (reebProjAlong α i s q w)) := by
    rw [← leviAt_reebProjAlong_right hc s q _ w, correctionGenerator_apply, map_neg, neg_apply,
      leviAt_ringInverse_correctedNormalMap hc hx hd q s u
        (formAt_grayNormalMapDeriv hc hx q s u _) (formAt_reebProjAlong hc s q w)]
  rw [key, key]
  have h := leviAt_grayNormalMapDeriv_add hc hx hd q s u ha hb
  rw [leviAt_swap s q (grayNormalMap α i s u q a)] at h
  linear_combination -h

end Corrected

/-! ### Tangent coordinates along the submanifold -/

section Coordinates

variable (i) in
/-- An endomorphism field along `p ↦ i p.2`, read in the tangent coordinates at `p₀`. -/
private def alongCoord (X : ℝ × Q → E →L[ℝ] E) (p₀ p : ℝ × Q) : E →L[ℝ] E :=
  inTangentCoordinates I I (fun p : ℝ × Q ↦ i p.2) (fun p ↦ i p.2) X p₀ p

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Reading an endomorphism along `p ↦ i p.2` in the tangent coordinates at `p₀` conjugates it by
the changes of coordinates. -/
private theorem alongCoord_eq_mul {p₀ p : ℝ × Q} (hp : i p.2 ∈ (chartAt H (i p₀.2)).source)
    (X : ℝ × Q → E →L[ℝ] E) :
    alongCoord i X p₀ p = tangentCoordChange I (i p.2) (i p₀.2) (i p.2) * X p *
      tangentCoordChange I (i p₀.2) (i p.2) (i p.2) :=
  inTangentCoordinates_eq _ _ X hp hp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The two changes of coordinates between the charts at `z₀` and `z` are mutually inverse at
`z`. -/
private theorem tangentCoordChange_mul_tangentCoordChange {z₀ z : M}
    (hz : z ∈ (chartAt H z₀).source) :
    tangentCoordChange I z z₀ z * tangentCoordChange I z₀ z z = 1 ∧
      tangentCoordChange I z₀ z z * tangentCoordChange I z z₀ z = 1 := by
  have hz' : z ∈ (extChartAt I z₀).source := by rwa [extChartAt_source]
  have hzz : z ∈ (extChartAt I z).source := mem_extChartAt_source z
  refine ⟨ContinuousLinearMap.ext fun v ↦ ?_, ContinuousLinearMap.ext fun v ↦ ?_⟩
  · exact (tangentCoordChange_comp ⟨⟨hz', hzz⟩, hz'⟩).trans (tangentCoordChange_self hz')
  · exact (tangentCoordChange_comp ⟨⟨hzz, hz'⟩, hzz⟩).trans (tangentCoordChange_self hzz)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- Near `p₀`, the points `i p.2` lie in the chart at `i p₀.2`. -/
private theorem eventually_mem_chartAt_source (p₀ : ℝ × Q) :
    ∀ᶠ p in 𝓝 p₀, i p.2 ∈ (chartAt H (i p₀.2)).source :=
  (i.contMDiff.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
    ((chartAt H (i p₀.2)).open_source.mem_nhds (mem_chart_source H _))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Reading a linear map between tangent spaces in coordinates only depends on its base points. -/
private theorem inCoordinates_tangentSpace_congr {x₀ x y₀ y : M} (hy : y = x) (hy₀ : y₀ = x₀)
    (ϕ : TangentSpace I x →L[ℝ] TangentSpace I y) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x₀ x y₀ y ϕ =
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x₀ x x₀ x ϕ := by
  subst hy hy₀
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- The partial time derivative of a smooth family of operators is smooth. -/
private theorem contMDiffAt_deriv_fst {F : ℝ × Q → E →L[ℝ] E} {p₀ : ℝ × Q}
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞ F p₀) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞ (fun p ↦ deriv (fun u ↦ F (u, p.2)) p.1)
      p₀ := by
  -- Shift the time, so that the derivative is taken at the fixed time `0`.
  have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, E →L[ℝ] E) ∞
      (Function.uncurry fun (r : ℝ) (p : ℝ × Q) ↦ F (p.1 + r, p.2)) (0, p₀) :=
    hF.comp_of_eq ((contMDiffAt_snd.fst.add contMDiffAt_fst).prodMk contMDiffAt_snd.snd)
      (by simp)
  refine (TauCeti.Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry hf
    (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  simp only
  rw [deriv_comp_const_add (f := fun u ↦ F (u, p.2)), add_zero]

end Coordinates

section Smooth

variable [IsManifold J ∞ Q]
  (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
  (hx : ∀ q u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
    (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q))

include hc

omit [I.Boundaryless] [T2Space M] [IsManifold J ∞ Q] in
/-- The Reeb projections along the submanifold are smooth in tangent coordinates. -/
private theorem contMDiffAt_alongCoord_reebProjAlong (s : ℝ) (p₀ : ℝ × Q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (alongCoord i (fun p ↦ reebProjAlong α i s p.2) p₀) p₀ := by
  set β := mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α
  have hβ (x : M) : IsContactFormAt β.val x := isContactForm_iff_forall_isContactFormAt.1 (hc s) x
  have hib : ContMDiff (J.prod 𝓘(ℝ, E)) I ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦ i p.proj) :=
    i.contMDiff.comp (contMDiff_proj _)
  have hv := Pullback.contMDiff_lift (F := E) (E := TangentSpace I) i i.contMDiff
  have hdeg : ContMDiff (J.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : TotalSpace E ((i : Q → M) *ᵖ (TangentSpace I)) ↦
        degreeOneEquiv β (i p.proj) p.snd) := fun p ↦
    (contMDiff_degreeOneEquiv_comp β hib p).clm_bundle_apply_scalar (hv p)
  have hπ := (hv.sub_sectionAlong (hdeg.smul_totalSpace
    (contMDiff_reebVectorField_comp (α := β) hib fun p ↦ hβ (i p.proj))))
  have hQ := Bundle.Pullback.contMDiffAt_inCoordinates_of_contMDiffAt i i (i.contMDiff p₀.2)
    (fun q ↦ reebProjAlong α i s q) fun v ↦ (hπ ⟨p₀.2, v⟩).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ rfl)
  exact hQ.comp p₀ contMDiffAt_snd

include hx

/-- The normal maps of Gray's isotopy are smooth in tangent coordinates. -/
private theorem contMDiffAt_alongCoord_grayNormalMap (s : ℝ) (p₀ : ℝ × Q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (alongCoord i (fun p ↦ grayNormalMap α i s p.1 p.2) p₀) p₀ := by
  have hf : ContMDiffAt ((𝓘(ℝ, ℝ).prod J).prod I) I ∞
      (Function.uncurry fun p : ℝ × Q ↦ timeDependentFlowOf α.grayVectorField s p.1)
      (p₀, i p₀.2) :=
    (contMDiffAt_uncurry_timeDependentFlowOf (n := ⊤) le_top (contMDiff_grayVectorField hc)
      (mem_timeDependentFlowDomain_of_forall_eq_zero (grayVectorField_apply_eq_zero hc hx p₀.2) s
        p₀.1)).comp (p₀, i p₀.2) (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)
  have h := ContMDiffAt.mfderiv (m := ∞)
    (fun p : ℝ × Q ↦ timeDependentFlowOf α.grayVectorField s p.1) (fun p ↦ i p.2) hf
    ((i.contMDiff p₀.2).comp p₀ contMDiffAt_snd) (by simp)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  exact (inCoordinates_tangentSpace_congr
    (timeDependentFlowOf_grayVectorField_apply_eq_self hc hx p.2 s p.1)
    (timeDependentFlowOf_grayVectorField_apply_eq_self hc hx p₀.2 s p₀.1) _).symm

omit [IsManifold J ∞ Q] in
/-- The time derivatives of the normal maps, read in tangent coordinates, are the time derivatives
of the coordinate expressions. -/
private theorem alongCoord_grayNormalMapDeriv (s : ℝ) {p₀ p : ℝ × Q}
    (hp : i p.2 ∈ (chartAt H (i p₀.2)).source) :
    alongCoord i (fun p ↦ grayNormalMapDeriv α i s p.1 p.2) p₀ p =
      deriv (fun u ↦ alongCoord i (fun p ↦ grayNormalMap α i s p.1 p.2) p₀ (u, p.2)) p.1 := by
  have hfun : (fun u ↦ alongCoord i (fun p ↦ grayNormalMap α i s p.1 p.2) p₀ (u, p.2)) =
      fun u ↦ tangentCoordChange I (i p.2) (i p₀.2) (i p.2) * grayNormalMap α i s u p.2 *
        tangentCoordChange I (i p₀.2) (i p.2) (i p.2) :=
    funext fun u ↦ alongCoord_eq_mul (p := (u, p.2)) hp _
  rw [hfun, (((hasDerivAt_grayNormalMap hc hx p.2 s p.1).const_mul _).mul_const _).deriv,
    alongCoord_eq_mul hp]

/-- The generator of the inverse path is smooth in tangent coordinates. -/
private theorem contMDiffAt_alongCoord_correctionGenerator (s : ℝ) (p₀ : ℝ × Q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (alongCoord i (fun p ↦ correctionGenerator α i s p.1 p.2) p₀) p₀ := by
  have hG := contMDiffAt_alongCoord_grayNormalMap hc hx s p₀
  have hP := contMDiffAt_alongCoord_reebProjAlong (i := i) hc s p₀
  have hG' := contMDiffAt_deriv_fst hG
  -- The corrected normal map in coordinates is invertible at `p₀`.
  obtain ⟨hCD, hDC⟩ := tangentCoordChange_mul_tangentCoordChange (I := I)
    (mem_chart_source H (i p₀.2))
  have hunit : IsUnit (alongCoord i (fun p ↦ grayNormalMap α i s p.1 p.2) p₀ p₀ *
      alongCoord i (fun p ↦ reebProjAlong α i s p.2) p₀ p₀ +
        (1 - alongCoord i (fun p ↦ reebProjAlong α i s p.2) p₀ p₀)) := by
    rw [alongCoord_eq_mul (mem_chart_source H (i p₀.2)),
      alongCoord_eq_mul (mem_chart_source H (i p₀.2)), ← mul_add_one_sub_mul hCD hDC]
    exact (((⟨_, _, hCD, hDC⟩ : (E →L[ℝ] E)ˣ).isUnit.mul
      (isUnit_correctedNormalMap hc hx s p₀.1 p₀.2)).mul (⟨_, _, hDC, hCD⟩ : (E →L[ℝ] E)ˣ).isUnit)
  have hB : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun p ↦ (alongCoord i (fun p ↦ grayNormalMap α i s p.1 p.2) p₀ p).comp
          (alongCoord i (fun p ↦ reebProjAlong α i s p.2) p₀ p) +
        (1 - alongCoord i (fun p ↦ reebProjAlong α i s p.2) p₀ p)) p₀ :=
    (hG.clm_comp hP).add (contMDiffAt_const.sub hP)
  have hinv := ((contDiffAt_ringInverse (𝕜 := ℝ) (n := ∞) hunit.unit).contMDiffAt).comp p₀ hB
  refine ((hinv.neg).clm_comp (hG'.clm_comp hP)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_chartAt_source (i := i) p₀] with p hp
  obtain ⟨hCD, hDC⟩ := tangentCoordChange_mul_tangentCoordChange (I := I) hp
  simp only [Function.comp_apply]
  rw [← alongCoord_grayNormalMapDeriv hc hx s hp, alongCoord_eq_mul hp, alongCoord_eq_mul hp,
    alongCoord_eq_mul hp, alongCoord_eq_mul hp]
  exact mul_neg_ringInverse_mul_mul hCD hDC

end Smooth

/-! ### Gray's isotopy corrected along an isotropic submanifold -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- Pulling back along a composite, where each factor rescales a form at the relevant point. -/
private theorem mpullback_comp_apply_eq_smul {f g : M → M} {σ₁ σ₂ σ₃ : RoughForm I M ℝ 1} {x : M}
    {a b : ℝ} (hf : MDifferentiableAt I I f x) (hg : MDifferentiableAt I I g (f x))
    (hgx : TauCeti.mpullback I I g σ₁ (f x) = a • σ₂ (f x))
    (hfx : TauCeti.mpullback I I f σ₂ x = b • σ₃ x) :
    TauCeti.mpullback I I (g ∘ f) σ₁ x = (a * b) • σ₃ x := by
  rw [TauCeti.mpullback_comp_on (s := {x}) (fun _ h ↦ h ▸ hf) (fun _ h ↦ h ▸ hg) σ₁ x rfl]
  ext v
  rw [TauCeti.mpullback_apply, hgx, smul_apply, ← TauCeti.mpullback_apply, hfx, smul_apply,
    smul_apply, mul_smul]

section Main

variable [IsManifold J ∞ Q]
  (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
  (hx : ∀ q u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
    (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q))

include hc hx

omit [IsManifold J ∞ Q] in
/-- The normal map undoes the inverse of the corrected normal map on the contact hyperplane. -/
private theorem grayNormalMap_ringInverse_correctedNormalMap {s u : ℝ} {q : Q} {v : E}
    (hv : formAt α i s q v = 0) :
    grayNormalMap α i s u q (Ring.inverse (correctedNormalMap α i s u q) v) = v :=
  (correctedNormalMap_of_formAt_eq_zero
    ((formAt_ringInverse_correctedNormalMap hc hx s u q v).trans hv)).symm.trans
    (correctedNormalMap_ringInverse_apply hc hx s u q v)

omit [IsManifold J ∞ Q] in
/-- Following a partial diffeomorphism which fixes `i(Q)` and pulls `α_s` back to a positive
multiple of itself, equal to `α_s` along `i(Q)`, by Gray's isotopy from `s` to `t`. -/
private theorem trans_grayPartialDiffeomorph (s t : ℝ) (θ : PartialDiffeomorph I I M M ∞)
    (hθs : range i ⊆ θ.source) (hθt : range i ⊆ θ.target) (hθfix : ∀ q, θ (i q) = i q)
    (hθ : ∀ x ∈ θ.source, ∃ c : ℝ, 0 < c ∧
      TauCeti.mpullback I I θ (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val
        x = c • (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val x)
    (hθK : ∀ q, TauCeti.mpullback I I θ
      (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
        (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val (i q)) :
    range i ⊆ (θ.trans (grayPartialDiffeomorph hc s t)).source ∧
      range i ⊆ (θ.trans (grayPartialDiffeomorph hc s t)).target ∧
      (∀ q, θ.trans (grayPartialDiffeomorph hc s t) (i q) = i q) ∧
      (∀ x ∈ (θ.trans (grayPartialDiffeomorph hc s t)).source, ∃ g : ℝ, 0 < g ∧
        TauCeti.mpullback I I (θ.trans (grayPartialDiffeomorph hc s t))
            (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x =
          g • (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val x) ∧
      ∀ q, TauCeti.mpullback I I (θ.trans (grayPartialDiffeomorph hc s t))
          (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
        (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val (i q) := by
  have hK (q : Q) := kerDistribution_eq_of_forall_apply_eq (hx q)
  set Φ := grayPartialDiffeomorph hc s t
  have hΦs (q : Q) : i q ∈ Φ.source := mem_grayPartialDiffeomorph_source hc (hK q) s t
  have hΦsymm (q : Q) : Φ.symm (i q) = i q :=
    (grayPartialDiffeomorph_symm_apply hc s t (i q)).trans
      (timeDependentFlowOf_grayVectorField_apply_eq_self hc hx q t s)
  refine ⟨?_, ?_, fun q ↦ ?_, fun x hx' ↦ ?_, fun q ↦ ?_⟩
  · rintro _ ⟨q, rfl⟩
    rw [PartialDiffeomorph.trans_source]
    exact ⟨hθs ⟨q, rfl⟩, by rw [mem_preimage, hθfix q]; exact hΦs q⟩
  · rintro _ ⟨q, rfl⟩
    rw [PartialDiffeomorph.trans_target]
    exact ⟨mem_grayPartialDiffeomorph_target hc (hK q) s t, by
      rw [mem_preimage, hΦsymm q]; exact hθt ⟨q, rfl⟩⟩
  · rw [PartialDiffeomorph.coe_trans, Function.comp_apply, hθfix q,
      grayPartialDiffeomorph_apply_eq_self hc (hK q) s t]
  · rw [PartialDiffeomorph.trans_source] at hx'
    obtain ⟨c, hc0, hcx⟩ := hθ x hx'.1
    have h := mpullback_comp_apply_eq_smul (θ.mdifferentiableAt (by simp) hx'.1)
      (Φ.mdifferentiableAt (by simp) hx'.2) (mpullback_grayPartialDiffeomorph_apply hc hx'.2) hcx
    rw [← PartialDiffeomorph.coe_trans] at h
    exact ⟨_, mul_pos (Real.exp_pos _) hc0, h⟩
  · have hΦK : TauCeti.mpullback I I Φ
        (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val (θ (i q)) =
        (1 : ℝ) • (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val
          (θ (i q)) := by
      rw [hθfix q, one_smul, coe_grayPartialDiffeomorph hc]
      exact mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq hc (hx q) s t
    have hθK' : TauCeti.mpullback I I θ
        (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
        (1 : ℝ) • (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val (i q) := by
      rw [one_smul]
      exact hθK q
    have h := mpullback_comp_apply_eq_smul (θ.mdifferentiableAt (by simp) (hθs ⟨q, rfl⟩))
      (Φ.mdifferentiableAt (by simp) (by rw [hθfix q]; exact hΦs q)) hΦK hθK'
    rw [PartialDiffeomorph.coe_trans, h, one_mul, one_smul]

variable (i) in
/-- **Gray's isotopy corrected to the identity on the contact hyperplanes along an isotropic
submanifold.** Let `α_t` be a smooth family of contact forms on a Hausdorff, second countable,
finite-dimensional manifold `M` without boundary, and let `i : Q → M` be a smooth embedding with
closed image, isotropic for `α_0`, along which the first-order contact data of the family do not
move: the values `(α_t)_{i q}` and the restrictions of `(dα_t)_{i q}` to the contact hyperplane
`ξ_{i q}` do not depend on `t`. Then for all times `s` and `t` there is a partial diffeomorphism
`φ` of `M`, whose source and target contain `i(Q)`, which fixes `i(Q)` pointwise, pulls `α_t` back
to a positive multiple of `α_s` on its source and to `α_s` itself along `i(Q)`, and whose
differential at every point of `i(Q)` is the identity on the contact hyperplane. In particular `φ`
induces the identity on the contact lines and on the conformal symplectic normal spaces of
`i(Q)`. -/
theorem exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_self
    [SecondCountableTopology M] [FiniteDimensional ℝ E'] [J.Boundaryless]
    (hi : _root_.IsClosed (range i))
    (hd : ∀ q u, ∀ v ∈ RoughForm.ker
        (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q),
      ∀ w ∈ RoughForm.ker (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val
        (i q),
        mextDeriv (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
            ![v, w] =
          mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
            ![v, w])
    (hiso : ∀ q v,
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
        ![mfderiv J I i q v] = 0)
    (s t : ℝ) :
    ∃ φ : PartialDiffeomorph I I M M ∞, range i ⊆ φ.source ∧ range i ⊆ φ.target ∧
      (∀ q, φ (i q) = i q) ∧
      (∀ x ∈ φ.source, ∃ g : ℝ, 0 < g ∧
        TauCeti.mpullback I I φ
            (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val x =
          g • (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val x) ∧
      (∀ q, TauCeti.mpullback I I φ
          (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
        (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val (i q)) ∧
      ∀ q, ∀ v ∈ RoughForm.ker
          (mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) α).val (i q),
        mfderiv I I φ (i q) v = v := by
  -- The tangent vectors of the submanifold lie in the contact hyperplanes of `α_s`.
  have hiso' (q : Q) (v : TangentSpace J q) : formAt α i s q (mfderiv J I i q v) = 0 :=
    (formAt_apply s q _).trans
      ((congrArg (fun f ↦ f ![mfderiv J I i q v]) (hx q s)).trans (hiso q v))
  -- The correcting flow, whose differential along `i(Q)` inverts the corrected normal maps.
  obtain ⟨θ, hθs, hθt, hθfix, hθ, hθK, hθd⟩ :=
    (hc s).exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_eq i hi
      (correctionGenerator α i s)
      (fun p₀ ↦ contMDiffAt_alongCoord_correctionGenerator hc hx s p₀)
      (fun u q v ↦ (formAt_apply s q _).symm.trans (formAt_correctionGenerator hc hx s u q v))
      (fun u q v w ↦ (leviAt_apply s q _ _).symm.trans
        ((leviAt_correctionGenerator_comm hc hx hd s u q v w).trans (leviAt_apply s q _ _)))
      (fun u q v ↦ correctionGenerator_mfderiv hc hx (hiso' q v)) s t
  obtain ⟨hsrc, htgt, hfix, hpull, hpullK⟩ :=
    trans_grayPartialDiffeomorph hc hx s t θ hθs hθt hθfix hθ hθK
  refine ⟨θ.trans (grayPartialDiffeomorph hc s t), hsrc, htgt, hfix, hpull, hpullK, fun q v hv ↦ ?_⟩
  -- The differential is that of Gray's isotopy after the inverse of the corrected normal map.
  have hA := hθd q (fun u ↦ Ring.inverse (correctedNormalMap α i s u q))
    (fun u ↦ hasDerivAt_ringInverse_correctedNormalMap hc hx s u q)
    (by rw [correctedNormalMap_self, Ring.inverse_one])
  have hΦd : mfderiv I I (grayPartialDiffeomorph hc s t) (θ (i q)) = grayNormalMap α i s t q := by
    rw [hθfix q, coe_grayPartialDiffeomorph hc]
    rfl
  have key : mfderiv I I (grayPartialDiffeomorph hc s t) (θ (i q)) (mfderiv I I θ (i q) v) = v := by
    rw [hA, hΦd]
    exact grayNormalMap_ringInverse_correctedNormalMap hc hx
      ((formAt_apply s q v).trans (RoughForm.mem_ker.1 hv))
  rw [PartialDiffeomorph.mfderiv_trans θ _ (by simp) (hsrc ⟨q, rfl⟩)]
  exact key

end Main

end TauCeti.SmoothForm
