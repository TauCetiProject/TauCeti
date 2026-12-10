/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Interpolation
public import TauCeti.Geometry.Contact.Hamiltonian.PrescribedLinearization
import TauCeti.Geometry.Contact.Flat
import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Contact.Gray.Stationary
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.PartialDiffeomorph
import TauCeti.Geometry.Manifold.Flow.TimeDependent.MFDeriv
import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint.Linearization
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Gray's isotopy along an isotropic submanifold, corrected to first order

Let `α₀` and `α₁` be one-forms on a Hausdorff, second countable, finite-dimensional manifold `M`
without boundary, and let `i : Q → M` be a smooth embedding with closed image which is isotropic
for `α₀`, with `α₀` contact along it. Suppose that the two forms agree to first order along `i(Q)`
up to a positive function `c`: `α₁ = c α₀` and `dα₁ = c dα₀` on the contact hyperplanes
`ξ = ker α₀` at the points of `i(Q)`. Relative Gray stability
(`TauCeti.SmoothForm.exists_partialDiffeomorph_mpullback_eq_smul_of_eq_smul`) gives a partial
diffeomorphism `Θ` fixing `i(Q)` which pulls `α₁` back to a positive multiple of `α₀`, equal to
`c α₀` along `i(Q)`. Its differential along `i(Q)` preserves `ξ` and `dα₀` on it, but it need not
be the identity there. This file corrects `Θ` so that it is
(`exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_eq_smul`, in the namespace
`TauCeti.SmoothForm`): there is a partial diffeomorphism `φ` with the same properties whose
differential at every point `i q` is the identity on the contact hyperplane `ξ_{i q}`. Neither `Q`
nor `M` need be compact.

**The correcting flow.** Restricting to an open neighbourhood of `i(Q)`, every interpolation
`α₀ + s (α₁ - α₀)`, `s ∈ [0, 1]`, may be assumed contact
(`exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_forall_isContactFormAt`). Let
`φ_{s,t}` be the flow of the Gray vector field `Y_t` of the segment, reparametrized by a smooth
step function `σ`, so that `Θ = φ_{0,1}`. Along `i(Q)` the slices of the segment are the multiples
`(1 + σ(t) (c - 1)) α₀`, with `dα_t` the same multiple of `dα₀` on `ξ`, so `Y_t` vanishes there and
the differentials of `φ_{s,t}` at `i q` preserve `α₀` and `dα₀` on `ξ`
(`TauCeti.SmoothForm.apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul`,
`mextDeriv_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul`). The linearization
`Λ_t` of `Y_t` at `i q` therefore takes values in `ξ` and is infinitesimally symplectic on it
(`TauCeti.SmoothForm.apply_fderiv_mpullbackWithin_grayVectorField_of_forall_apply_eq_smul`,
`TauCeti.SmoothForm.mextDeriv_fderiv_mpullbackWithin_grayVectorField_add_eq_zero`); it kills the
tangent space of `Q`, since `φ_{s,t}` fixes `i(Q)` pointwise
(`TauCeti.fderiv_mpullbackWithin_mfderiv_eq_zero_of_forall_eq_zero`); and it is jointly smooth in
`t` and `q` in tangent coordinates
(`TauCeti.contMDiffAt_inTangentCoordinates_fderiv_mpullbackWithin_of_forall_eq_zero`). Let `π` be
the projection onto `ξ` along the Reeb vector of `α₀` (`TauCeti.SmoothForm.reebProj`). The family
`L u = -Λ_{1-u} ∘ π` then satisfies the hypotheses of the contact flow with prescribed
linearization
(`TauCeti.SmoothForm.IsContactForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_eq`): the
projection `π` makes `dα₀(L ·, ·)` symmetric on the whole tangent space, and the isotropy of
`i` makes `L` kill the tangent space of `Q`. That theorem gives a partial diffeomorphism `Γ` fixing
`i(Q)`, pulling `α₀` back to a positive multiple of itself, equal to `α₀` along `i(Q)`, with
differential `A(1)` at `i q` for the solution of `A' = L A`, `A(0) = 1`. That solution is
`A(u) = dφ_{1,1-u} ∘ π + (1 - π)`, because `dφ_{1,1-u}` preserves `ξ`, so on `ξ` the differential
of `Γ` is that of `φ_{1,0}`, the inverse of `dΘ`
(`exists_partialDiffeomorph_mfderiv_apply_eq_mfderiv_timeDependentFlowOf_grayVectorField`). The
composite `φ = Θ ∘ Γ` has the required properties.

This is the correcting step of the isotropic neighbourhood theorem of contact geometry: there `α₁`
is the pullback of the target contact form by a first identification of the full first-order data
along the submanifold, and `φ` turns that identification into a contactomorphism germ whose
differential along the submanifold is the given one on the contact hyperplanes, so that it induces
exactly the prescribed map of conformal symplectic normal bundles.

## Main results

All declarations are in the namespace `TauCeti.SmoothForm`.

* `exists_partialDiffeomorph_mfderiv_apply_eq_mfderiv_timeDependentFlowOf_grayVectorField`: along
  a closed isotropic embedding where a smooth family of contact forms is proportional to first
  order, the inverse of the linearized Gray isotopy is realized on the contact hyperplanes by a
  partial diffeomorphism pulling the initial form back to a positive multiple of itself.
* `exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_forall_isContactFormAt`:
  relative Gray stability along a closed isotropic embedding, for a segment of contact forms, by a
  partial diffeomorphism whose differential along the submanifold is the identity on the contact
  hyperplanes.
* `exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_eq_smul`: the same for two
  forms agreeing to first order along the submanifold up to a positive function, with only the
  first assumed contact, and only along the submanifold.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Theorem 2.2.2 (Gray stability) and Section 2.5 (the isotropic neighbourhood theorem).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace Q]
  [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {α₀ α₁ : SmoothForm I M ℝ 1}

omit [FiniteDimensional ℝ E] in
/-- Let `G' = K G` for a family `G` of operators on `E`, and let `P` be a projection with
`P (G τ (P w)) = G τ (P w)`. Then `A u = G (1 - u) ∘ P + (1 - P)` solves `A' = (-K (1 - u) ∘ P) A`.
-/
private theorem hasDerivAt_comp_add_one_sub {G K : ℝ → E →L[ℝ] E} {P : E →L[ℝ] E}
    (hG : ∀ τ, HasDerivAt G ((K τ).comp (G τ)) τ) (hPP : ∀ w, P (P w) = P w)
    (hGP : ∀ τ w, P (G τ (P w)) = G τ (P w)) (u : ℝ) :
    HasDerivAt (fun u ↦ (G (1 - u)).comp P + (1 - P))
      (((-K (1 - u)).comp P).comp ((G (1 - u)).comp P + (1 - P))) u := by
  have h₁ : HasDerivAt (fun u ↦ G (1 - u)) (-(K (1 - u)).comp (G (1 - u))) u := by
    have h := (hG (1 - u)).scomp u ((hasDerivAt_id u).const_sub 1)
    rw [neg_one_smul] at h
    exact h
  refine ((h₁.clm_comp (hasDerivAt_const u P)).add_const (1 - P)).congr_deriv ?_
  ext w
  -- Evaluate both operators at `w`; `simp` does not unfold the applications of these composites.
  change -(K (1 - u) (G (1 - u) (P w))) + G (1 - u) 0 =
    -(K (1 - u) (P (G (1 - u) (P w) + (w - P w))))
  rw [map_zero, add_zero, map_add, map_sub, hGP, hPP, sub_self, add_zero]

/-! ### The correcting flow of Gray's isotopy -/

section Correction

variable {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1}
  (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
  (h₀ : mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α = α₀)
include hc h₀

omit [FiniteDimensional ℝ E'] [J.Boundaryless] in
/-- The generator `L u q = -Λ_{1-u}(i q) ∘ π` of the correcting flow, where `Λ_τ(x)` is the
linearization of the Gray vector field at its zero `x` and `π` the projection along the Reeb
vector, is smooth in tangent coordinates. -/
private theorem contMDiffAt_inTangentCoordinates_neg_comp_reebProj (i : SmoothEmbedding J I ∞ Q M)
    (hz : ∀ u q, α.grayVectorField u (i q) = 0) (p₀ : ℝ × Q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I (fun p : ℝ × Q ↦ i p.2) (fun p ↦ i p.2)
        (fun p ↦ (-((fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I (i p.2)).symm
          (α.grayVectorField (1 - p.1)) (range I)) (extChartAt I (i p.2) (i p.2)) : E →L[ℝ] E) :
            TangentSpace I (i p.2) →L[ℝ] TangentSpace I (i p.2))).comp
              (α₀.reebProj (i p.2))) p₀) p₀ := by
  have hα₀ : ∀ q, IsContactFormAt α₀.val (i q) := fun q ↦
    isContactForm_iff_forall_isContactFormAt.1 (h₀ ▸ hc 0) (i q)
  have hΛs := (contMDiffAt_inTangentCoordinates_fderiv_mpullbackWithin_of_forall_eq_zero
    (contMDiff_grayVectorField hc) i.contMDiff hz (1 - p₀.1, p₀.2)).comp p₀
      (f := fun p : ℝ × Q ↦ (1 - p.1, p.2))
      (((contMDiffAt_const (I := 𝓘(ℝ, ℝ).prod J) (I' := 𝓘(ℝ, ℝ)) (c := (1 : ℝ))).sub
        contMDiffAt_fst).prodMk contMDiffAt_snd)
  have hπs := (contMDiffAt_inTangentCoordinates_reebProj_comp i.contMDiff hα₀ p₀.2).comp p₀
    (f := fun p : ℝ × Q ↦ p.2) (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (J := J))
  refine (hΛs.neg.clm_comp hπs).congr_of_eventuallyEq ?_
  filter_upwards [((i.contMDiff.continuous.comp continuous_snd).continuousAt (x := p₀))
    |>.preimage_mem_nhds ((trivializationAt E (TangentSpace I) (i p₀.2)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (i p₀.2)))] with p hp
  -- In the trivialization at `i p₀.2`, the coordinates of a composite are the composite of the
  -- coordinates.
  refine (ContinuousLinearMap.inCoordinates_comp (F := E) (V := TangentSpace I) (F' := E)
    (W := TangentSpace I) (F'' := E) (U := TangentSpace I) (x₀ := i p₀.2) (x := i p.2)
    (y₀ := i p₀.2) (y := i p.2) (z₀ := i p₀.2) (z := i p.2) (σ := RingHom.id ℝ)
    (τ := RingHom.id ℝ) (ρ := RingHom.id ℝ) _ (α₀.reebProj (i p.2)) hp).trans ?_
  congr 1
  ext v
  exact map_neg ((trivializationAt E (TangentSpace I) (i p₀.2)).continuousLinearMapAt ℝ (i p.2)) _

omit [T2Space M] [I.Boundaryless] hc h₀ in
/-- At a contact point, `dα(-Λ (π v), w)` is symmetric in `v` and `w` when `Λ` is infinitesimally
symplectic on `ker α`, where `π` is the projection along the Reeb vector. -/
private theorem mextDeriv_neg_comp_reebProj_comm {x : M} (hα₀ : IsContactFormAt α₀.val x)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hΛ : ∀ v w : TangentSpace I x, α₀.val x ![v] = 0 → α₀.val x ![w] = 0 →
      mextDeriv α₀.val x ![Λ v, w] + mextDeriv α₀.val x ![v, Λ w] = 0)
    (v w : TangentSpace I x) :
    mextDeriv α₀.val x ![(-Λ).comp (α₀.reebProj x) v, w] =
      mextDeriv α₀.val x ![(-Λ).comp (α₀.reebProj x) w, v] := by
  -- The two-form `dα₀` at `x` as a bilinear form.
  set B := (mextDerivₗ I 1 α₀).bilinFormAt x
  have hB (a b : TangentSpace I x) : mextDeriv α₀.val x ![a, b] = B a b :=
    mextDeriv_eq_bilinFormAt _ x a b
  -- It is alternating and kills the Reeb vector, so it only sees the projections to `ker α₀`.
  have hswap (a b : TangentSpace I x) : B a b = -B b a := by
    rw [← hB, ← hB]
    simpa using (mextDeriv α₀.val x).apply_vecCons_swap b a
  have hπ (a b : TangentSpace I x) : B a b = B a (α₀.reebProj x b) := by
    conv_lhs => rw [← reebProj_add_smul_reebVectorField (α := α₀) x b]
    rw [map_add, map_smul, ← hB a (α₀.reebVectorField x),
      mextDeriv_reebVectorField_right_of_isContactFormAt hα₀, smul_zero, add_zero]
  have key : B (Λ (α₀.reebProj x v)) (α₀.reebProj x w) =
      B (Λ (α₀.reebProj x w)) (α₀.reebProj x v) := by
    have h := hΛ _ _ (apply_reebProj_of_isContactFormAt hα₀ v)
      (apply_reebProj_of_isContactFormAt hα₀ w)
    rw [hB, hB, hswap (α₀.reebProj x v)] at h
    linarith
  rw [hB, hB, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    neg_apply, neg_apply, map_neg, map_neg,
    LinearMap.neg_apply, LinearMap.neg_apply, hπ _ w, hπ _ v, key]

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q] in
/-- **The inverse of the linearized Gray isotopy solves the correcting equation on `ker α₀`.** At a
point `x` where the slices of the family are proportional, the solution of `A' = L A`, `A(0) = 1`,
for the generator `L u = -Λ_{1-u}(x) ∘ π`, agrees on `ker α₀` with the differential of the Gray
flow from `1` to `0`: it is `A u = dφ_{1,1-u}(x) ∘ π + (1 - π)`, as `dφ_{1,τ}(x)` preserves
`ker α₀`. -/
private theorem exists_hasDerivAt_neg_comp_reebProj {x : M} {f : ℝ → ℝ}
    (hx : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x =
      f u • α₀.val x) :
    ∃ A : ℝ → E →L[ℝ] E, (∀ u, HasDerivAt A
      (((-((fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (α.grayVectorField (1 - u)) (range I)) (extChartAt I x x) : E →L[ℝ] E) :
          TangentSpace I x →L[ℝ] TangentSpace I x)).comp (α₀.reebProj x) : E →L[ℝ] E).comp (A u))
        u) ∧ A 0 = 1 ∧ ∀ v : TangentSpace I x, α₀.val x ![v] = 0 →
          A 1 v = mfderiv I I (timeDependentFlowOf α.grayVectorField 1 0) x v := by
  subst h₀
  have hα₀ := isContactForm_iff_forall_isContactFormAt.1 (hc 0) x
  have hz (u : ℝ) : α.grayVectorField u x = 0 :=
    grayVectorField_eq_zero_of_kerDistribution_eq hc (kerDistribution_eq_of_forall_apply_eq_smul
      (fun u ↦ (smul_ne_zero_iff.1 ((hx u).symm ▸
        (isContactForm_iff_forall_isContactFormAt.1 (hc u) x).ne_zero)).1) hx) u
  -- Name the projection, the linearizations and the linearized flow as operators on `E`.
  obtain ⟨P, hP⟩ : ∃ P : E →L[ℝ] E,
      P = (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).reebProj x := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ → E →L[ℝ] E, K = fun τ ↦ fderiv ℝ (VectorField.mpullbackWithin
      𝓘(ℝ, E) I (extChartAt I x).symm (α.grayVectorField τ) (range I)) (extChartAt I x x) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → E →L[ℝ] E,
      G = fun τ ↦ mfderiv I I (timeDependentFlowOf α.grayVectorField 1 τ) x := ⟨_, rfl⟩
  have hGd (τ : ℝ) : HasDerivAt G ((K τ).comp (G τ)) τ := by
    subst hG hK
    exact hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero
      ((contMDiff_grayVectorField hc).of_le (by simp)) hz 1 τ
  have hG₁ : G 1 = 1 := by
    subst hG
    exact mfderiv_timeDependentFlowOf_self _ 1 x
  -- `π` is a projection, and the differentials of the flow preserve its range `ker α₀`.
  have hPP (w : E) : P (P w) = P w := by
    subst hP
    exact reebProj_of_apply_eq_zero (apply_reebProj_of_isContactFormAt hα₀ w)
  have hGP (τ : ℝ) (w : E) : P (G τ (P w)) = G τ (P w) := by
    subst hP hG
    exact reebProj_of_apply_eq_zero
      ((apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq_smul hc hx 1 τ _).trans
        (apply_reebProj_of_isContactFormAt hα₀ w))
  refine ⟨fun u ↦ (G (1 - u)).comp P + (1 - P), fun u ↦ ?_, ?_, fun v hv ↦ ?_⟩
  · have hL : ((-((fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (α.grayVectorField (1 - u)) (range I)) (extChartAt I x x) : E →L[ℝ] E) :
          TangentSpace I x →L[ℝ] TangentSpace I x)).comp
            ((mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).reebProj x) :
              E →L[ℝ] E) = (-K (1 - u)).comp P := by
      -- The two sides differ only in reading the tangent space at `x` as the model space `E`.
      subst hP hK
      rfl
    rw [hL]
    exact hasDerivAt_comp_add_one_sub hGd hPP hGP u
  · ext w
    simp [hG₁]
  · have hPv : P v = v := by
      subst hP
      exact reebProj_of_apply_eq_zero hv
    have key (w : E) (hw : P w = w) : ((G (1 - 1)).comp P + (1 - P)) w = G 0 w := by
      rw [sub_self]
      simp [hw]
    subst hG
    exact key v hPv

/-- **The inverse of the linearized Gray isotopy along an isotropic submanifold is realized by a
contact flow.** Let `α_t` be a smooth family of contact forms on a Hausdorff, second countable,
finite-dimensional manifold without boundary, with `α_0 = α₀`, and let `i : Q → M` be a smooth
embedding with closed image, isotropic for `α₀`, along which the slices are proportional to first
order on the contact hyperplanes: `α_u = f q u • α₀` and `dα_u = f q u • dα₀` on `ker α₀` at
`i q`. Then there is a partial diffeomorphism `Γ` whose source and target contain `i(Q)`, which
fixes `i(Q)` pointwise, pulls `α₀` back to a positive multiple of itself on its source and to `α₀`
itself along `i(Q)`, and whose differential at `i q` agrees on `ker α₀` with that of the flow
`φ_{1,0}` of the Gray vector field from time `1` to time `0`. No compactness is assumed. -/
theorem exists_partialDiffeomorph_mfderiv_apply_eq_mfderiv_timeDependentFlowOf_grayVectorField
    [SecondCountableTopology M] (i : SmoothEmbedding J I ∞ Q M) (hi : _root_.IsClosed (range i))
    (hiso : ∀ q t, α₀.val (i q) ![mfderiv J I i q t] = 0) {f : Q → ℝ → ℝ}
    (hx : ∀ q u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
      f q u • α₀.val (i q))
    (hd : ∀ q u, ∀ v ∈ RoughForm.ker α₀.val (i q), ∀ w ∈ RoughForm.ker α₀.val (i q),
      mextDeriv (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
        ![v, w] = f q u * mextDeriv α₀.val (i q) ![v, w]) :
    ∃ Γ : PartialDiffeomorph I I M M ∞, range i ⊆ Γ.source ∧ range i ⊆ Γ.target ∧
      (∀ q, Γ (i q) = i q) ∧
      (∀ x ∈ Γ.source, ∃ g : ℝ, 0 < g ∧ TauCeti.mpullback I I Γ α₀.val x = g • α₀.val x) ∧
      (∀ q, TauCeti.mpullback I I Γ α₀.val (i q) = α₀.val (i q)) ∧
      ∀ q, ∀ v ∈ RoughForm.ker α₀.val (i q),
        mfderiv I I Γ (i q) v =
          mfderiv I I (timeDependentFlowOf α.grayVectorField 1 0) (i q) v := by
  subst h₀
  have hα₀ (q : Q) := isContactForm_iff_forall_isContactFormAt.1 (hc 0) (i q)
  -- The Gray vector field `Y` vanishes along `i(Q)`, since the hyperplanes do not move there.
  have hz (u : ℝ) (q : Q) : α.grayVectorField u (i q) = 0 :=
    grayVectorField_eq_zero_of_kerDistribution_eq hc (kerDistribution_eq_of_forall_apply_eq_smul
      (fun u ↦ (smul_ne_zero_iff.1 ((hx q u).symm ▸
        (isContactForm_iff_forall_isContactFormAt.1 (hc u) (i q)).ne_zero)).1) (hx q)) u
  -- Its linearization `Λ τ q` at `i q` takes values in `ker α₀`, is infinitesimally symplectic on
  -- it, and kills the tangent space of `Q`.
  set Λ : ℝ → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) := fun τ q ↦
    ((fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I (i q)).symm
      (α.grayVectorField τ) (range I)) (extChartAt I (i q) (i q)) : E →L[ℝ] E) :
        TangentSpace I (i q) →L[ℝ] TangentSpace I (i q))
  set L : ℝ → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) := fun u q ↦
    (-Λ (1 - u) q).comp ((mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).reebProj
      (i q))
  have hLα (u : ℝ) (q : Q) (v : TangentSpace I (i q)) :
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q) ![L u q v] = 0 :=
    (apply_neg_vec _ (i q) _).trans (neg_eq_zero.2
      (apply_fderiv_mpullbackWithin_grayVectorField_of_forall_apply_eq_smul hc (hx q) _ _))
  have hLi (u : ℝ) (q : Q) (t : TangentSpace J q) : L u q (mfderiv J I i q t) = 0 := by
    -- Unfold the local definition `L` at the vector `di_q t`.
    change -Λ (1 - u) q (reebProj _ (i q) (mfderiv J I i q t)) = 0
    rw [reebProj_of_apply_eq_zero (hiso q t)]
    exact neg_eq_zero.2 (fderiv_mpullbackWithin_mfderiv_eq_zero_of_forall_eq_zero
      ((contMDiff_grayVectorField hc).of_le (by simp)) (i.contMDiff.mdifferentiableAt (by simp))
      hz _ t)
  have hLsymm (u : ℝ) (q : Q) (v w : TangentSpace I (i q)) :
      mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
          ![L u q v, w] =
        mextDeriv (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (i q)
          ![L u q w, v] :=
    mextDeriv_neg_comp_reebProj_comm (hα₀ q) (Λ (1 - u) q) (fun v w hv hw ↦
      mextDeriv_fderiv_mpullbackWithin_grayVectorField_add_eq_zero hc (hx q) (hd q) _
        (RoughForm.mem_ker.2 hv) (RoughForm.mem_ker.2 hw)) v w
  -- The contact flow with linearization `L` along `i(Q)`.
  obtain ⟨Γ, hΓs, hΓt, hΓfix, hΓ, hΓi, hΓd⟩ :=
    (hc 0).exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_eq i hi L
      (contMDiffAt_inTangentCoordinates_neg_comp_reebProj hc rfl i hz) hLα hLsymm hLi 0 1
  refine ⟨Γ, hΓs, hΓt, hΓfix, hΓ, hΓi, fun q v hv ↦ ?_⟩
  obtain ⟨A, hA, hA₀, hA₁⟩ := exists_hasDerivAt_neg_comp_reebProj hc rfl (hx q)
  rw [hΓd q A hA hA₀]
  exact hA₁ v (RoughForm.mem_ker.1 hv)

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q] in
/-- Composing Gray's partial isotopy `Θ = φ_{0,1}` with a partial diffeomorphism `Γ` which realizes
`dφ_{1,0}` on `ker α₀` along `i(Q)` gives a partial diffeomorphism pulling `α_1` back to a positive
multiple of `α₀`, equal to `(f q 1 / f q 0) • α₀` at `i q`, with identity differential on
`ker α₀` along `i(Q)`. -/
private theorem exists_trans_grayPartialDiffeomorph (i : SmoothEmbedding J I ∞ Q M)
    {f : Q → ℝ → ℝ}
    (hx : ∀ q u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
      f q u • α₀.val (i q))
    {Γ : PartialDiffeomorph I I M M ∞} (hΓs : range i ⊆ Γ.source) (hΓt : range i ⊆ Γ.target)
    (hΓfix : ∀ q, Γ (i q) = i q)
    (hΓ : ∀ x ∈ Γ.source, ∃ g : ℝ, 0 < g ∧ TauCeti.mpullback I I Γ α₀.val x = g • α₀.val x)
    (hΓi : ∀ q, TauCeti.mpullback I I Γ α₀.val (i q) = α₀.val (i q))
    (hΓd : ∀ q, ∀ v ∈ RoughForm.ker α₀.val (i q),
      mfderiv I I Γ (i q) v = mfderiv I I (timeDependentFlowOf α.grayVectorField 1 0) (i q) v) :
    ∃ φ : PartialDiffeomorph I I M M ∞, range i ⊆ φ.source ∧ range i ⊆ φ.target ∧
      (∀ q, φ (i q) = i q) ∧
      (∀ x ∈ φ.source, ∃ g : ℝ, 0 < g ∧ TauCeti.mpullback I I φ
        (mpullback (Prod.mk 1) (contMDiff_const.prodMk contMDiff_id) α).val x = g • α₀.val x) ∧
      (∀ q, TauCeti.mpullback I I φ
        (mpullback (Prod.mk 1) (contMDiff_const.prodMk contMDiff_id) α).val (i q) =
          (f q 1 / f q 0) • α₀.val (i q)) ∧
      ∀ q, ∀ v ∈ RoughForm.ker α₀.val (i q), mfderiv I I φ (i q) v = v := by
  subst h₀
  have hK (q : Q) := kerDistribution_eq_of_forall_apply_eq_smul (fun u ↦ (smul_ne_zero_iff.1
    ((hx q u).symm ▸ (isContactForm_iff_forall_isContactFormAt.1 (hc u) (i q)).ne_zero)).1) (hx q)
  have hY₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, α.grayVectorField p.1 p.2⟩ : TangentBundle I M)) :=
    (contMDiff_grayVectorField hc).of_le (by simp)
  have hz (q : Q) := grayVectorField_eq_zero_of_kerDistribution_eq hc (hK q)
  set Θ := grayPartialDiffeomorph hc 0 1
  have hΘ : ⇑Θ = timeDependentFlowOf α.grayVectorField 0 1 := coe_grayPartialDiffeomorph hc 0 1
  have hΘs (q : Q) : i q ∈ Θ.source := mem_grayPartialDiffeomorph_source hc (hK q) 0 1
  have hΘfix (q : Q) : Θ (i q) = i q := grayPartialDiffeomorph_apply_eq_self hc (hK q) 0 1
  have hsrc (q : Q) : i q ∈ (Γ.trans Θ).source := by
    rw [PartialDiffeomorph.trans_source]
    exact ⟨hΓs (mem_range_self q), by rw [mem_preimage, hΓfix]; exact hΘs q⟩
  refine ⟨Γ.trans Θ, ?_, ?_, fun q ↦ ?_, fun x hx ↦ ?_, fun q ↦ ?_, fun q v hv ↦ ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact hsrc q
  · rintro _ ⟨q, rfl⟩
    rw [PartialDiffeomorph.trans_target]
    have hsymm : Θ.symm (i q) = i q := by
      conv_lhs => rw [← hΘfix q]
      exact Θ.left_inv (hΘs q)
    exact ⟨mem_grayPartialDiffeomorph_target hc (hK q) 0 1,
      by rw [mem_preimage, hsymm]; exact hΓt (mem_range_self q)⟩
  · rw [PartialDiffeomorph.coe_trans, Function.comp_apply, hΓfix, hΘfix]
  · obtain ⟨g, hg, hΓx⟩ := hΓ x ((PartialDiffeomorph.trans_source Γ Θ ▸ hx).1)
    obtain ⟨e, he, hΘx⟩ : ∃ e : ℝ, 0 < e ∧ TauCeti.mpullback I I Θ
        (mpullback (Prod.mk 1) (contMDiff_const.prodMk contMDiff_id) α).val (Γ x) =
          e • (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val (Γ x) :=
      ⟨_, Real.exp_pos _, mpullback_grayPartialDiffeomorph_apply hc
        ((PartialDiffeomorph.trans_source Γ Θ ▸ hx).2)⟩
    exact ⟨e * g, mul_pos he hg, by rw [Γ.mpullback_trans_apply_eq_smul Θ hx hΘx, hΓx, smul_smul]⟩
  · have hΘq := mpullback_timeDependentFlowOf_grayVectorField_apply_of_forall_apply_eq_smul hc
      (hx q) 0 1
    rw [← hΘ, ← hΓfix q] at hΘq
    rw [Γ.mpullback_trans_apply_eq_smul Θ (hsrc q) hΘq, hΓi]
  · -- At `i q`, the differential of `Γ.trans Θ` is `dφ_{0,1} ∘ dφ_{1,0} = dφ_{1,1} = 1` on
    -- `ker α₀`.
    rw [PartialDiffeomorph.mfderiv_trans Γ Θ (by simp) (hsrc q)]
    have h := mfderiv_timeDependentFlowOf_eq_comp_of_forall_eq_zero hY₁ (hz q) 1 0 1
    rw [mfderiv_timeDependentFlowOf_self] at h
    have hΘd (y : M) (hy : y = i q) (w : TangentSpace I y) :
        mfderiv I I Θ y w = mfderiv I I (timeDependentFlowOf α.grayVectorField 0 1) (i q) w := by
      subst hy
      rw [hΘ]
    exact (hΘd _ (hΓfix q) _).trans ((congrArg
      (mfderiv I I (timeDependentFlowOf α.grayVectorField 0 1) (i q)) (hΓd q v hv)).trans
        (congrArg (fun T ↦ T v) h).symm)

end Correction

/-- **Relative Gray stability along an isotropic submanifold, with identity differential on the
contact hyperplanes.** Let `M` be a Hausdorff, second countable, finite-dimensional manifold
without boundary, and let every interpolation `α₀ + s (α₁ - α₀)`, `s ∈ [0, 1]`, of two one-forms
be a contact form. Let `i : Q → M` be a smooth embedding with closed image, isotropic for `α₀`,
along which `α₁ = c q • α₀` and `dα₁ = c q • dα₀` on the contact hyperplanes `ker α₀`. Then there
is a smooth partial diffeomorphism `φ` of `M`, whose source and target contain `i(Q)`, which fixes
every point of `i(Q)`, pulls `α₁` back to a positive multiple of `α₀` on its source and to exactly
`c q • α₀` at `i q`, and whose differential at `i q` is the identity on the contact hyperplane
`ker α₀`. Neither `Q` nor `M` need be compact. -/
theorem exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_forall_isContactFormAt
    [SecondCountableTopology M] (i : SmoothEmbedding J I ∞ Q M) (hi : _root_.IsClosed (range i))
    (hiso : ∀ q t, α₀.val (i q) ![mfderiv J I i q t] = 0)
    (hc : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, IsContactFormAt (α₀ + s • (α₁ - α₀)).val x)
    {c : Q → ℝ} (hval : ∀ q, α₁.val (i q) = c q • α₀.val (i q))
    (hd : ∀ q, ∀ v ∈ RoughForm.ker α₀.val (i q), ∀ w ∈ RoughForm.ker α₀.val (i q),
      mextDeriv α₁.val (i q) ![v, w] = c q * mextDeriv α₀.val (i q) ![v, w]) :
    ∃ φ : PartialDiffeomorph I I M M ∞, range i ⊆ φ.source ∧ range i ⊆ φ.target ∧
      (∀ q, φ (i q) = i q) ∧
      (∀ x ∈ φ.source, ∃ g : ℝ, 0 < g ∧ TauCeti.mpullback I I φ α₁.val x = g • α₀.val x) ∧
      (∀ q, TauCeti.mpullback I I φ α₁.val (i q) = c q • α₀.val (i q)) ∧
      ∀ q, ∀ v ∈ RoughForm.ker α₀.val (i q), mfderiv I I φ (i q) v = v := by
  -- The segment, reparametrized by the smooth step function `σ`, and its slices.
  set F := lineMapFamily α₀ α₁ (Real.smoothTransition.contDiff (n := ⊤))
  have hS (u : ℝ) : mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) F =
      α₀ + Real.smoothTransition u • (α₁ - α₀) := mpullback_prodMk_lineMapFamily _ _ _ u
  have hS₀ : mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) F = α₀ := by
    rw [hS, Real.smoothTransition.zero, zero_smul, add_zero]
  have hS₁ : mpullback (Prod.mk 1) (contMDiff_const.prodMk contMDiff_id) F = α₁ := by
    rw [hS, Real.smoothTransition.one, one_smul, add_sub_cancel]
  have hcF (t : ℝ) :
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) F).IsContactForm := by
    rw [hS, isContactForm_iff_forall_isContactFormAt]
    exact fun x ↦ hc x _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- Along `i(Q)`, the slice at time `u` is the multiple `1 + σ(u) (c q - 1)` of `α₀`, to first
  -- order on the contact hyperplanes.
  have hslice (q : Q) (u : ℝ) :
      (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) F).val (i q) =
        (1 + Real.smoothTransition u * (c q - 1)) • α₀.val (i q) := by
    rw [hS]
    simp only [Submodule.coe_add, SetLike.val_smul, AddSubgroupClass.coe_sub, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, hval q]
    module
  have hdslice (q : Q) (u : ℝ) (v : TangentSpace I (i q)) (hv : v ∈ RoughForm.ker α₀.val (i q))
      (w : TangentSpace I (i q)) (hw : w ∈ RoughForm.ker α₀.val (i q)) :
      mextDeriv (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) F).val (i q)
          ![v, w] =
        (1 + Real.smoothTransition u * (c q - 1)) * mextDeriv α₀.val (i q) ![v, w] := by
    rw [hS, ← mextDerivₗ_apply I 1 (α₀ + Real.smoothTransition u • (α₁ - α₀)), map_add, map_smul,
      map_sub]
    simp [hd q v hv w hw]
    ring
  obtain ⟨Γ, hΓs, hΓt, hΓfix, hΓ, hΓi, hΓd⟩ :=
    exists_partialDiffeomorph_mfderiv_apply_eq_mfderiv_timeDependentFlowOf_grayVectorField hcF hS₀
      i hi hiso hslice hdslice
  obtain ⟨φ, hφs, hφt, hφfix, hφ, hφi, hφd⟩ :=
    exists_trans_grayPartialDiffeomorph hcF hS₀ i hslice hΓs hΓt hΓfix hΓ hΓi hΓd
  refine ⟨φ, hφs, hφt, hφfix, by rwa [hS₁] at hφ, fun q ↦ ?_, hφd⟩
  rw [← hS₁, hφi q]
  congr 1
  simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E']
  [TopologicalSpace Q] [J.Boundaryless] [IsManifold J ∞ Q] in
/-- A partial diffeomorphism of an open subset `W` with the conclusions of
`exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_forall_isContactFormAt` for the
restrictions of `α₀` and `α₁` to `W` gives one of `M` with the same conclusions for `α₀` and
`α₁`. -/
private theorem exists_partialDiffeomorph_of_opens {W : Opens M} (hW : Nonempty W) {iW : Q → W}
    {c : Q → ℝ} {φ : PartialDiffeomorph I I W W ∞} (hsrc : range iW ⊆ φ.source)
    (htgt : range iW ⊆ φ.target) (hfix : ∀ q, φ (iW q) = iW q)
    (hφ : ∀ y ∈ φ.source, ∃ g : ℝ, 0 < g ∧
      TauCeti.mpullback I I φ (mpullback (Subtype.val : W → M) contMDiff_subtypeVal α₁).val y =
        g • (mpullback (Subtype.val : W → M) contMDiff_subtypeVal α₀).val y)
    (hφi : ∀ q,
      TauCeti.mpullback I I φ (mpullback (Subtype.val : W → M) contMDiff_subtypeVal α₁).val (iW q) =
        c q • (mpullback (Subtype.val : W → M) contMDiff_subtypeVal α₀).val (iW q))
    (hφd : ∀ q, ∀ v ∈ RoughForm.ker
      (mpullback (Subtype.val : W → M) contMDiff_subtypeVal α₀).val (iW q),
        mfderiv I I φ (iW q) v = v) :
    ∃ Φ : PartialDiffeomorph I I M M ∞, range (Subtype.val ∘ iW) ⊆ Φ.source ∧
      range (Subtype.val ∘ iW) ⊆ Φ.target ∧ (∀ q, Φ (iW q) = iW q) ∧
      (∀ x ∈ Φ.source, ∃ g : ℝ, 0 < g ∧ TauCeti.mpullback I I Φ α₁.val x = g • α₀.val x) ∧
      (∀ q, TauCeti.mpullback I I Φ α₁.val (iW q) = c q • α₀.val (iW q)) ∧
      ∀ q, ∀ v ∈ RoughForm.ker α₀.val (iW q), mfderiv I I Φ (iW q) v = v := by
  -- A multiple of the restriction of `α₀` read at `y` is the same multiple of `α₀` at `y`.
  have hread {y : W} (hy : y ∈ φ.source) {g : ℝ}
      (h : TauCeti.mpullback I I φ (mpullback (Subtype.val : W → M) contMDiff_subtypeVal α₁).val y =
        g • (mpullback (Subtype.val : W → M) contMDiff_subtypeVal α₀).val y) :
      TauCeti.mpullback I I (φ.liftOpens hW hW) α₁.val y = g • α₀.val y := by
    rw [mpullback_liftOpens_apply_coe φ (by simp) hW hW _ hy]
    rw [coe_mpullback, coe_mpullback] at h
    exact h.trans (congrArg (g • ·) (mpullback_subtype_val_apply α₀.val y))
  refine ⟨φ.liftOpens hW hW, ?_, ?_, fun q ↦ ?_, fun x hx ↦ ?_, fun q ↦ ?_, fun q v hv ↦ ?_⟩
  · rintro _ ⟨q, rfl⟩
    rw [PartialDiffeomorph.liftOpens_source]
    exact ⟨iW q, hsrc (mem_range_self q), rfl⟩
  · rintro _ ⟨q, rfl⟩
    rw [PartialDiffeomorph.liftOpens_target]
    exact ⟨iW q, htgt (mem_range_self q), rfl⟩
  · exact (φ.liftOpens_apply_coe hW hW (iW q)).trans (congrArg Subtype.val (hfix q))
  · rw [PartialDiffeomorph.liftOpens_source] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨g, hg, hφy⟩ := hφ y hy
    exact ⟨g, hg, hread hy hφy⟩
  · exact hread (hsrc (mem_range_self q))
      ((hφi q).trans (by rw [coe_mpullback_subtype_val_apply]))
  · have hv' : (mpullback (Subtype.val : W → M) contMDiff_subtypeVal α₀).val (iW q) ![v] = 0 :=
      (congrArg (fun T ↦ T ![v]) (coe_mpullback_subtype_val_apply α₀ (iW q))).trans
        (RoughForm.mem_ker.1 hv)
    exact (φ.mfderiv_liftOpens_apply_coe hW hW (iW q) v).trans
      (hφd q v (RoughForm.mem_ker.2 hv'))

/-- **Relative Gray stability along an isotropic submanifold for contact forms agreeing to first
order, with identity differential on the contact hyperplanes.** Let `M` be a Hausdorff, second
countable, finite-dimensional manifold without boundary, and let `i : Q → M` be a smooth embedding
with closed image, isotropic for a one-form `α₀` which is contact along it. Let `α₁ = c q • α₀` at
`i q`, with `dα₁ = c q • dα₀` on the contact hyperplanes `ker α₀`, for a positive function `c`.
Then there is a smooth partial diffeomorphism `φ` of `M`, whose source and target contain `i(Q)`,
which fixes every point of `i(Q)`, pulls `α₁` back to a positive multiple of `α₀` on its source and
to exactly `c q • α₀` at `i q`, and whose differential at `i q` is the identity on `ker α₀`.
Neither `Q` nor `M` need be compact. -/
theorem exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_eq_smul
    [SecondCountableTopology M] (i : SmoothEmbedding J I ∞ Q M) (hi : _root_.IsClosed (range i))
    (hiso : ∀ q t, α₀.val (i q) ![mfderiv J I i q t] = 0)
    (hα : ∀ q, IsContactFormAt α₀.val (i q)) {c : Q → ℝ} (hc : ∀ q, 0 < c q)
    (hval : ∀ q, α₁.val (i q) = c q • α₀.val (i q))
    (hd : ∀ q, ∀ v ∈ RoughForm.ker α₀.val (i q), ∀ w ∈ RoughForm.ker α₀.val (i q),
      mextDeriv α₁.val (i q) ![v, w] = c q * mextDeriv α₀.val (i q) ![v, w]) :
    ∃ φ : PartialDiffeomorph I I M M ∞, range i ⊆ φ.source ∧ range i ⊆ φ.target ∧
      (∀ q, φ (i q) = i q) ∧
      (∀ x ∈ φ.source, ∃ g : ℝ, 0 < g ∧ TauCeti.mpullback I I φ α₁.val x = g • α₀.val x) ∧
      (∀ q, TauCeti.mpullback I I φ α₁.val (i q) = c q • α₀.val (i q)) ∧
      ∀ q, ∀ v ∈ RoughForm.ker α₀.val (i q), mfderiv I I φ (i q) v = v := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · -- For empty `Q`, the partial diffeomorphism with empty source will do.
    refine ⟨(Diffeomorph.refl I M ∞).toPartialDiffeomorph.restrOpen ∅ isOpen_empty, ?_, ?_,
      isEmptyElim, fun x hx ↦ by simp at hx, isEmptyElim, isEmptyElim⟩ <;>
    simp [range_eq_empty]
  -- Restrict both forms to an open neighbourhood `W` of `i(Q)` on which the segment is contact.
  have hext (q : Q) : Function.extend i c 1 (i q) = c q :=
    i.isEmbedding.injective.extend_apply c 1 q
  obtain ⟨N, hN, hKN, hcN⟩ := exists_isOpen_forall_isContactFormAt_add_smul_sub_of_eq_smul
    (K := range i) (c := Function.extend i c 1) (by rintro _ ⟨q, rfl⟩; exact hα q)
    (by rintro _ ⟨q, rfl⟩; rw [hext]; exact hc q) (by rintro _ ⟨q, rfl⟩; rw [hext]; exact hval q)
    (by rintro _ ⟨q, rfl⟩ v hv w hw; rw [hext]; exact hd q v hv w hw)
  set W : Opens M := ⟨N, hN⟩
  have hiW (q : Q) : i q ∈ W := hKN (mem_range_self q)
  set iW := i.codRestrict W hiW
  -- Write `i` as the corestriction `iW` followed by the inclusion of `W`.
  have hdi (q : Q) (t : TangentSpace J q) : mfderiv J I i q t = mfderiv J I iW q t := by
    rw [← Manifold.mfderiv_subtype_val_comp_apply, SmoothEmbedding.val_comp_codRestrict]
  simp only [hdi] at hiso
  rw [show (⇑i : Q → M) = Subtype.val ∘ iW from (SmoothEmbedding.val_comp_codRestrict i W hiW).symm]
    at hi hiso hval hd ⊢
  simp only [Function.comp_apply] at hiso hval hd ⊢
  -- On `W`, the restricted forms and the corestricted embedding satisfy the hypotheses of
  -- `exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_forall_isContactFormAt`.
  have hdW (β : SmoothForm I M ℝ 1) (y : W) (v w : TangentSpace I y) :
      mextDeriv (mpullback (Subtype.val : W → M) contMDiff_subtypeVal β).val y ![v, w] =
        mextDeriv β.val y ![v, w] := by
    rw [mextDeriv_mpullback_apply_two, Manifold.mfderiv_subtype_val_apply,
      Manifold.mfderiv_subtype_val_apply]
  have hcW (y : W) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      IsContactFormAt (mpullback (Subtype.val : W → M) contMDiff_subtypeVal α₀ +
        s • (mpullback (Subtype.val : W → M) contMDiff_subtypeVal α₁ -
          mpullback (Subtype.val : W → M) contMDiff_subtypeVal α₀)).val y := by
    rw [← map_sub, ← map_smul, ← map_add]
    exact (isContactFormAt_mpullback_subtype_val_iff _ y).2 (hcN y y.property s hs)
  have hiWc : _root_.IsClosed (range iW) := by
    rw [range_comp] at hi
    convert hi.preimage continuous_subtypeVal using 1
    exact (preimage_image_eq _ Subtype.val_injective).symm
  obtain ⟨φ, hsrc, htgt, hfix, hφ, hφi, hφd⟩ :=
    exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_apply_eq_of_forall_isContactFormAt iW hiWc
      (fun q t ↦ by rw [coe_mpullback_subtype_val_apply]; exact hiso q t) hcW (c := c)
      (fun q ↦ by
        rw [coe_mpullback_subtype_val_apply, coe_mpullback_subtype_val_apply]
        exact hval q)
      (fun q v hv w hw ↦ by
        rw [RoughForm.mem_ker, coe_mpullback_subtype_val_apply] at hv hw
        rw [hdW, hdW]
        exact hd q v (RoughForm.mem_ker.2 hv) w (RoughForm.mem_ker.2 hw))
  -- Read `φ` in `M`.
  exact exists_partialDiffeomorph_of_opens ⟨iW hQ.some⟩ hsrc htgt hfix hφ hφi hφd

end TauCeti.SmoothForm
