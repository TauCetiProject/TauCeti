/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Hamiltonian.TimeDependent
public import TauCeti.Geometry.Manifold.TubularNeighborhood.PrescribedHessian
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Manifold.Flat.Apply
import TauCeti.Topology.VectorBundle.Coordinates.Apply

/-!
# Contact flows with a prescribed linearization along a submanifold

Let `α` be a contact form on a Hausdorff, second countable, finite-dimensional manifold `M`
without boundary, with contact hyperplanes `ξ = ker α`, and let `i : Q → M` be a smooth embedding
of a finite-dimensional smooth manifold `Q` without boundary, with closed image. Along the image,
prescribe a time-dependent family of endomorphisms `L u q` of `T_{i q} M`, jointly smooth in
`(u, q)` in tangent coordinates, such that

* `L u q` takes values in `ξ_{i q}`;
* the bilinear form `(v, w) ↦ dα(L u q v, w)` is symmetric;
* `L u q` vanishes on the tangent space `d i_q (T_q Q)` of the submanifold.

Since `dα` is nondegenerate on `ξ` and vanishes on the Reeb direction, the first two conditions
say that `L u q` maps into `ξ`, kills the Reeb vector, and is infinitesimally symplectic on
`(ξ, dα)`; with the third, it also takes values in the `dα`-orthogonal of the tangent space of the
submanifold.

This file realizes any such family by a contactomorphism germ
(`TauCeti.SmoothForm.IsContactForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_eq`): for
all times `s` and `t` there is a partial diffeomorphism `φ` whose source and target are open
neighbourhoods of `i(Q)`, which fixes `i(Q)` pointwise, pulls `α` back to a positive multiple of
itself, equal to `α` itself along `i(Q)`, and whose differential at `i q` is `A(t)` for the
solution `A` of the linear equation `A' = L(u, q) A` with `A(s) = 1`. Neither `Q` nor `M` need be
compact.

**Construction.** The forms `S u q (v, w) = -dα(L u q v, w)` are symmetric, vanish on the tangent
space of the submanifold, and are smooth in tangent coordinates, so they are the critical Hessians
of a jointly smooth time-dependent function `G` vanishing to first order along `i(Q)`
(`TauCeti.SmoothEmbedding.exists_contMDiff_uncurry_criticalHessian_eq`). The time map `φ` of the
contact Hamiltonian vector fields of `G` is defined near `i(Q)`, since the trajectories there are
stationary and the flow domain is open
(`TauCeti.SmoothForm.IsContactForm.exists_partialDiffeomorph_mpullback_eq_smul_of_jet_eq_zero`).
The differentials `dφ_{s,u}(i q)` solve the variational equation whose velocity is determined by
the Hessian of `G_u`
(`hasDerivAt_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_iff`, in the namespace
`TauCeti.SmoothForm.IsContactForm`);
for these Hessians the velocity is `L u q`, and uniqueness of solutions of linear equations
identifies the differentials with `A`
(`TauCeti.eq_of_hasDerivAt_comp_of_continuousAt_inTangentCoordinates`, which uses that `L u q`
is continuous in `u`, `TauCeti.continuous_of_continuousAt_inTangentCoordinates`).

This is the correcting flow of the isotropic neighbourhood theorem of contact geometry: there `L`
is a path of infinitesimally symplectic endomorphisms of the conformal symplectic normal bundle,
extended by zero on the tangent space of the submanifold and on the Reeb direction, and the flow
realizes the corresponding path of symplectic normal maps. At a single point, with the normal data
given explicitly, the differential is computed in
`TauCeti.SmoothForm.IsContactForm.mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_apply`.

## Main results

* `TauCeti.SmoothForm.IsContactForm.exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_eq`: a
  contactomorphism germ fixing a closed embedded submanifold, with differential along it the
  solution of a prescribed linear equation.
* `TauCeti.eq_of_hasDerivAt_comp_of_continuousAt_inTangentCoordinates`: solutions of
  `A' = L(u, q) A` agreeing at one time agree everywhere, for `L` continuous in tangent
  coordinates.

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

namespace TauCeti

section LinearEquation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {Q : Type*} [TopologicalSpace Q] {i : Q → M}
  {L : ℝ → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q)}

/-- **A family of endomorphisms continuous in tangent coordinates is continuous in time.** If the
endomorphisms `L u q` of `T_{i q} M` are jointly continuous in `(u, q)` in tangent coordinates,
then `u ↦ L u q` is continuous for each `q`: at points with the same `q`, reading in the tangent
coordinates of `(u₀, q)` changes nothing. -/
theorem continuous_of_continuousAt_inTangentCoordinates
    (hL : ∀ p₀ : ℝ × Q, ContinuousAt
      (inTangentCoordinates I I (fun p : ℝ × Q ↦ i p.2) (fun p ↦ i p.2)
        (fun p ↦ L p.1 p.2) p₀) p₀) (q : Q) :
    Continuous fun u ↦ (L u q : E →L[ℝ] E) := continuous_iff_continuousAt.2 fun u₀ ↦
  ((hL (u₀, q)).comp (f := fun u : ℝ ↦ (u, q))
    (continuous_id.prodMk continuous_const).continuousAt).congr
    (Eventually.of_forall fun _ ↦ Manifold.inTangentCoordinates_eq_self_of_eq _ _ _ rfl rfl)

/-- **Uniqueness for the linear equation `A' = L(u, q) A`.** If the endomorphisms `L u q` of
`T_{i q} M` are jointly continuous in `(u, q)` in tangent coordinates, then two solutions of
`A' = L(u, q) A` which agree at one time `s` agree at every time `t`. -/
theorem eq_of_hasDerivAt_comp_of_continuousAt_inTangentCoordinates
    (hL : ∀ p₀ : ℝ × Q, ContinuousAt
      (inTangentCoordinates I I (fun p : ℝ × Q ↦ i p.2) (fun p ↦ i p.2)
        (fun p ↦ L p.1 p.2) p₀) p₀) (q : Q) {A B : ℝ → E →L[ℝ] E}
    (hA : ∀ u, HasDerivAt A ((L u q : E →L[ℝ] E).comp (A u)) u)
    (hB : ∀ u, HasDerivAt B ((L u q : E →L[ℝ] E).comp (B u)) u) {s : ℝ} (hs : A s = B s)
    (t : ℝ) : A t = B t :=
  congrFun (((ContinuousLinearMap.compL ℝ E E E).continuous.comp
    (continuous_of_continuousAt_inTangentCoordinates hL q)).eq_of_hasDerivAt_clm_apply hA hB hs) t

end LinearEquation

namespace SmoothForm.IsContactForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {α : SmoothForm I M ℝ 1}
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q]
  {i : SmoothEmbedding J I ∞ Q M}
  {L : ℝ → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q)}

omit [FiniteDimensional ℝ E] in
/-- **The forms `-dα(L ·, ·)` are smooth in tangent coordinates.** If the endomorphisms `L u q` of
`T_{i q} M` are jointly smooth in `(u, q)` in tangent coordinates, then so are the bilinear forms
`(v, w) ↦ -dα(L u q v, w)`, in the form used by
`TauCeti.SmoothEmbedding.exists_contMDiff_uncurry_criticalHessian_eq`. -/
private theorem exists_contMDiffAt_neg_flat_comp
    (hL : ∀ p₀ : ℝ × Q, ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I (fun p : ℝ × Q ↦ i p.2) (fun p ↦ i p.2)
        (fun p ↦ L p.1 p.2) p₀) p₀) (p₀ : ℝ × Q) :
    ∃ R : ℝ × Q → E →L[ℝ] E →L[ℝ] ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ R p₀ ∧
        ∀ᶠ p in 𝓝 p₀, ∀ a b,
          (-(SmoothTwoForm.flat (mextDerivₗ I 1 α) (i p.2)).comp (L p.1 p.2))
            ((trivializationAt E (TangentSpace I) (i p₀.2)).symm (i p.2) a)
            ((trivializationAt E (TangentSpace I) (i p₀.2)).symm (i p.2) b) = R p a b := by
  set e := trivializationAt E (TangentSpace I) (i p₀.2)
  have hb : ContMDiffAt (𝓘(ℝ, ℝ).prod J) I ∞ (fun p : ℝ × Q ↦ i p.2) p₀ :=
    i.contMDiff.contMDiffAt.comp p₀ contMDiffAt_snd
  -- The flat maps of `dα` along `i`, read in the coordinates of `i p₀.2`, are smooth.
  have hΩ := SmoothTwoForm.contMDiffAt_inCoordinates_flat (mextDerivₗ I 1 α) hb
  refine ⟨fun p ↦ -(ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) (i p₀.2) (i p.2) (i p₀.2) (i p.2)
      (SmoothTwoForm.flat (mextDerivₗ I 1 α) (i p.2))).comp
      (inTangentCoordinates I I (fun p : ℝ × Q ↦ i p.2) (fun p ↦ i p.2)
        (fun p ↦ L p.1 p.2) p₀ p), (hΩ.clm_comp (hL p₀)).neg, ?_⟩
  filter_upwards [hb.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) (i p₀.2)))] with p
    (hp : i p.2 ∈ e.baseSet) a b
  -- In coordinates, `L` is `e ∘ L ∘ e⁻¹`, and the flat map is `dα (e⁻¹ ·, e⁻¹ ·)`.
  have hLa : L p.1 p.2 (e.symm (i p.2) a) = e.symm (i p.2)
      (inTangentCoordinates I I (fun p : ℝ × Q ↦ i p.2) (fun p ↦ i p.2)
        (fun p ↦ L p.1 p.2) p₀ p a) :=
    (ContinuousLinearMap.symm_inCoordinates_apply hp hp _ a).symm
  simp only [neg_apply, ContinuousLinearMap.comp_apply]
  rw [hLa, SmoothTwoForm.inCoordinates_flat_apply _ hp]

variable [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [IsManifold J ∞ Q]

/-- **A contactomorphism germ with prescribed linearization along a closed embedded
submanifold.** Let `α` be a contact form on a Hausdorff, second countable, finite-dimensional
manifold without boundary, and `i : Q → M` a smooth embedding of a finite-dimensional smooth
manifold `Q` without boundary, with closed image. Let `L u q` be
endomorphisms of `T_{i q} M`, jointly smooth in `(u, q)` in tangent coordinates, with values in the
contact hyperplane `ξ_{i q} = ker α_{i q}`, with `(v, w) ↦ dα(L u q v, w)` symmetric, and vanishing
on the tangent space of the submanifold. Then for all times `s` and `t` there is a partial
diffeomorphism `φ` of `M` whose source and target contain `i(Q)`, which fixes `i(Q)` pointwise,
pulls `α` back to a positive multiple of `α` on its source and to `α` itself at the points of
`i(Q)`, and whose differential at `i q` is `A(t)` for every solution `A` of `A' = L(u, q) A` with
`A(s) = 1`. -/
theorem exists_partialDiffeomorph_mpullback_eq_smul_mfderiv_eq [SecondCountableTopology M]
    (hα : α.IsContactForm) (i : SmoothEmbedding J I ∞ Q M) (hi : _root_.IsClosed (range i))
    (L : ℝ → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q))
    (hL : ∀ p₀ : ℝ × Q, ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I (fun p : ℝ × Q ↦ i p.2) (fun p ↦ i p.2)
        (fun p ↦ L p.1 p.2) p₀) p₀)
    (hLα : ∀ u q v, α.val (i q) ![L u q v] = 0)
    (hLsymm : ∀ u q v w,
      mextDeriv α.val (i q) ![L u q v, w] = mextDeriv α.val (i q) ![L u q w, v])
    (hLi : ∀ u q x, L u q (mfderiv J I i q x) = 0) (s t : ℝ) :
    ∃ φ : PartialDiffeomorph I I M M ∞, range i ⊆ φ.source ∧ range i ⊆ φ.target ∧
      (∀ q, φ (i q) = i q) ∧
      (∀ x ∈ φ.source, ∃ c : ℝ, 0 < c ∧ TauCeti.mpullback I I φ α.val x = c • α.val x) ∧
      (∀ q, TauCeti.mpullback I I φ α.val (i q) = α.val (i q)) ∧
      ∀ q (A : ℝ → E →L[ℝ] E), (∀ u, HasDerivAt A ((L u q : E →L[ℝ] E).comp (A u)) u) →
        A s = 1 → mfderiv I I φ (i q) = A t := by
  -- The prescribed Hessians `-dα(L u q ·, ·)`.
  set S : ℝ → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) →L[ℝ] ℝ :=
    fun u q ↦ -(SmoothTwoForm.flat (mextDerivₗ I 1 α) (i q)).comp (L u q)
  have hS (u : ℝ) (q : Q) (v w : TangentSpace I (i q)) :
      S u q v w = -mextDeriv α.val (i q) ![L u q v, w] := by
    simp only [S, neg_apply, ContinuousLinearMap.comp_apply, SmoothTwoForm.flat_mextDerivₗ_apply]
  obtain ⟨G, hG, hGi⟩ := i.exists_contMDiff_uncurry_criticalHessian_eq (IT := 𝓘(ℝ, ℝ)) hi S
    (fun t₀ q₀ ↦ exists_contMDiffAt_neg_flat_comp hL (t₀, q₀))
    (fun u q v w ↦ by rw [hS, hS, hLsymm])
    (fun u q x w ↦ by simp [S, hLi])
  have hp (q : Q) (u : ℝ) : G u (i q) = 0 ∧ mvfderiv I (G u) (i q) = 0 :=
    ⟨(hGi u q).1, (hGi u q).2.1⟩
  obtain ⟨φ, hφ, hsrc, htgt, hfix, hpull⟩ :=
    hα.exists_partialDiffeomorph_mpullback_eq_smul_of_jet_eq_zero hG (K := range i)
      (by rintro _ ⟨q, rfl⟩; exact hp q) s t
  refine ⟨φ, hsrc, htgt, fun q ↦ hfix _ (mem_range_self q), hpull, fun q ↦ ?_,
    fun q A hA hAs ↦ ?_⟩
  · rw [hφ]
    exact hα.mpullback_timeDependentFlowOf_contactHamiltonianVectorField_of_jet_eq_zero
      (hG.of_le (by simp)) (hp q) s t
  -- The differentials of the flow at `i q` solve `A' = L A`: the velocity characterized by the
  -- Hessian `-dα(L ·, ·)` is `L`.
  set Af : ℝ → E →L[ℝ] E := fun u ↦ mfderiv I I
    (timeDependentFlowOf (fun u ↦ α.contactHamiltonianVectorField (G u)) s u) (i q)
  have hd (u : ℝ) : HasDerivAt Af ((L u q : E →L[ℝ] E).comp (Af u)) u :=
    (hα.hasDerivAt_mfderiv_timeDependentFlowOf_contactHamiltonianVectorField_iff
      (hG.of_le (by simp)) (hp q) s u _).2 fun w ↦ ⟨mem_kerDistribution.2 (hLα u q _),
        fun v _ ↦ by
          rw [(hGi u q).2.2]
          exact (neg_neg _).symm.trans (congrArg Neg.neg (hS u q _ v).symm)⟩
  -- Both solve the same linear equation with value `1` at time `s`.
  rw [hφ]
  exact eq_of_hasDerivAt_comp_of_continuousAt_inTangentCoordinates (fun p ↦ (hL p).continuousAt)
    q hd hA (by
      rw [hAs]
      simp only [Af, mfderiv_timeDependentFlowOf_self]
      exact ContinuousLinearMap.one_def.symm) t

end SmoothForm.IsContactForm

end TauCeti
