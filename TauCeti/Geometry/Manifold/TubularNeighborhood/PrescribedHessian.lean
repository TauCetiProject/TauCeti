/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Riemannian
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Coordinates
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Fiber
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Functions with a prescribed Hessian along an embedded submanifold

Let `i : Q → M` be a smooth embedding with closed image into a Hausdorff, second countable,
finite-dimensional manifold without boundary. Along the image, a smooth function `G` which
vanishes together with its differential has a critical Hessian `Hess G (i q)` at every `i q`
(`TauCeti.criticalHessian`), and these forms are symmetric
(`TauCeti.criticalHessian_apply_swap`) and vanish on the tangent space of the submanifold
(`TauCeti.criticalHessian_mfderiv_apply_eq_zero`). This file proves the converse: every family
`S q` of symmetric bilinear forms on the tangent spaces `T_{i q} M`, vanishing on the tangent
spaces of the submanifold and smooth in tangent coordinates, is the critical Hessian of a smooth
function vanishing to first order along the submanifold
(`TauCeti.SmoothEmbedding.exists_contMDiff_criticalHessian_eq`). The construction is smooth in
parameters: a family `S t q`, jointly smooth in `(t, q)` for `t` in a manifold, is realized by a
jointly smooth family `G t`
(`TauCeti.SmoothEmbedding.exists_contMDiff_uncurry_criticalHessian_eq`).

This is the step of the isotropic neighbourhood theorem of contact geometry which extends a
quadratic Hamiltonian `H_t(s) = -½ L_ξ(K_t s, s)`, prescribed in the normal directions of an
isotropic submanifold, to a time-dependent function on the ambient manifold with value and first
derivative zero along the submanifold (Geiges, Section 2.5). The linearization of its contact
Hamiltonian vector field along the submanifold is then computed from this Hessian, by
`fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff` in the namespace
`TauCeti.SmoothForm.IsContactForm`.

## Construction

Choose an auxiliary smooth Riemannian metric on `M`. The normal exponential is a partial
diffeomorphism `Φ` from a neighbourhood of the zero section of the normal bundle of `i` onto a
neighbourhood of the image of `i`
(`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_normalExp_subset`).
On the normal bundle, the function `(t, v) ↦ ½ S t q (v, v)`, with a normal vector `v` over `q`
read through its orthogonal representative, is smooth: in normal-bundle coordinates it is the
quadratic form of the coordinate expression of `S`. With a smooth bump function `χ` equal to `1`
near the image of `i` and to `0` near the complement of the target of `Φ`, which exists because
the image is closed, set

`G t x = χ x · ½ S t q (v, v)`, where `Φ (q, v) = x`.

Along the normal fibre over `q`, `v ↦ G t (exp_{i q} v)` is the quadratic form `v ↦ ½ S t q (v, v)`
near `0`. Its derivative at `0` vanishes, and so does the derivative of `G t` along the
submanifold, where `G t` vanishes; so every `i q` is a critical point of `G t`. The second-order
chain rule at a critical point (`TauCeti.criticalHessian_comp_apply`) then identifies the Hessian
of `G t` on normal vectors with `S t q`, and both forms vanish on tangent vectors.

## Main results

* `TauCeti.SmoothEmbedding.exists_contMDiff_criticalHessian_eq`: a smooth function vanishing to
  first order along a closed embedded submanifold with prescribed critical Hessian.
* `TauCeti.SmoothEmbedding.exists_contMDiff_uncurry_criticalHessian_eq`: the same for smooth
  families of Hessians, with a jointly smooth family of functions.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the isotropic neighbourhood theorem).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24 (tubular
  neighbourhoods).
-/

public section

open Bundle Filter Function Manifold Set Topology
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.SmoothEmbedding

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q]
  {F HT T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ F HT} [TopologicalSpace T] [ChartedSpace HT T]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q]

section Riemannian

variable [T2Space M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (i : SmoothEmbedding J I ∞ Q M)
  (S : T → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) →L[ℝ] ℝ)

omit [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [IsManifold J ∞ Q] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] in
/-- A symmetric bilinear form which vanishes on the tangent range takes the same values on a
vector and on its orthogonal projection to the normal directions. -/
private theorem apply_starProjection_orthogonal {q : Q}
    {B : TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) →L[ℝ] ℝ}
    (hsymm : ∀ v w, B v w = B w v) (hker : ∀ u w, B (mfderiv J I i q u) w = 0)
    (v w : TangentSpace I (i q)) :
    B ((i.isImmersion.tangentRange q (by simp))ᗮ.starProjection v)
        ((i.isImmersion.tangentRange q (by simp))ᗮ.starProjection w) = B v w := by
  set K := i.isImmersion.tangentRange q (by simp)
  have hK (k : TangentSpace I (i q)) (hk : k ∈ K) (x) : B k x = 0 := by
    obtain ⟨u, rfl⟩ := hk
    exact hker u x
  have hv := K.starProjection_add_starProjection_orthogonal v
  have hw := K.starProjection_add_starProjection_orthogonal w
  conv_rhs => rw [← hv, ← hw]
  simp only [map_add, add_apply, hK _ (K.starProjection_apply_mem v),
    zero_add]
  rw [hsymm _ (K.starProjection w), hK _ (K.starProjection_apply_mem w), zero_add,
    hsymm]

/-- `∞ ≠ 0` in `ℕ∞ω`, the regularity of the embeddings considered here. -/
private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

variable (P) in
/-- The fibrewise quadratic function `(t, v) ↦ ½ S t q (v, v)` on the normal bundle of `i`, a
normal vector `v` over `q` being read through its orthogonal representative. -/
private def normalQuadratic
    (p : T × TotalSpace P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero)) : ℝ :=
  S p.1 p.2.proj (i.normalRepresentative p.2.proj infty_ne_zero p.2.snd)
      (i.normalRepresentative p.2.proj infty_ne_zero p.2.snd) / 2

omit [TopologicalSpace T] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q]
  [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] in
/-- On the normal class of a tangent vector `v`, the fibrewise quadratic function is
`S t q v v / 2`. -/
private theorem normalQuadratic_normalClass (hsymm : ∀ t q v w, S t q v w = S t q w v)
    (hker : ∀ t q u w, S t q (mfderiv J I i q u) w = 0) (t : T) (q : Q)
    (v : TangentSpace I (i q)) :
    normalQuadratic P i S (t, ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩) =
      S t q v v / 2 := by
  rw [normalQuadratic, normalRepresentative_normalClass,
    apply_starProjection_orthogonal i (hsymm t q) (hker t q)]

omit [I.Boundaryless] [J.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] in
/-- The fibrewise quadratic function is smooth on the product of the parameter space and the
normal bundle, when the forms are smooth in tangent coordinates. -/
private theorem contMDiff_normalQuadratic
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (hS : ∀ t₀ q₀, ∃ R : T × Q → E →L[ℝ] E →L[ℝ] ℝ,
      ContMDiffAt (IT.prod J) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ R (t₀, q₀) ∧
        ∀ᶠ p in 𝓝 (t₀, q₀), ∀ a b,
          S p.1 p.2 ((trivializationAt E (TangentSpace I) (i q₀)).symm (i p.2) a)
            ((trivializationAt E (TangentSpace I) (i q₀)).symm (i p.2) b) = R p a b)
    (hsymm : ∀ t q v w, S t q v w = S t q w v)
    (hker : ∀ t q u w, S t q (mfderiv J I i q u) w = 0) :
    letI := i.normalSpaceFiberBundle infty_ne_zero hdim
    ContMDiff (IT.prod (J.prod 𝓘(ℝ, P))) 𝓘(ℝ) ∞ (normalQuadratic P i S) := by
  let := i.normalSpaceFiberBundle infty_ne_zero hdim
  let := i.normalSpaceVectorBundle infty_ne_zero hdim
  have : IsManifold J (∞ + 1) Q := by simpa using (inferInstance : IsManifold J ∞ Q)
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have := i.normalSpaceContMDiffVectorBundle infty_ne_zero (m := ∞) (by simp) hdim
  rintro ⟨t₀, x₀⟩
  obtain ⟨B, hsub, hBe⟩ := i.exists_normalSpaceTrivialization_symm_apply infty_ne_zero hdim x₀.proj
  rw [← i.normalSpaceFiberBundle_trivializationAt infty_ne_zero hdim] at hsub hBe
  set e := trivializationAt P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero) x₀.proj
  have hx₀ : x₀.proj ∈ e.baseSet := mem_baseSet_trivializationAt P _ x₀.proj
  obtain ⟨R, hR, hRe⟩ := hS t₀ x₀.proj
  have hpr : ContMDiffAt (IT.prod (J.prod 𝓘(ℝ, P))) (IT.prod J) ∞
      (fun p : T × TotalSpace P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero) ↦
        (p.1, p.2.proj)) (t₀, x₀) :=
    contMDiffAt_fst.prodMk ((Bundle.contMDiff_proj _).contMDiffAt.comp _ contMDiffAt_snd)
  have hT : ContMDiffAt (IT.prod (J.prod 𝓘(ℝ, P))) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p : T × TotalSpace P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero) ↦
        R (p.1, p.2.proj)) (t₀, x₀) := by
    -- Elaborate the composite first; unifying it directly with the stated function fails.
    have h := hR.comp (t₀, x₀) hpr
    exact h
  have he₀ : ContMDiffAt (J.prod 𝓘(ℝ, P)) 𝓘(ℝ, P) ∞ (fun x ↦ (e x).2) x₀ :=
    ((e.contMDiffOn (IB := J) (n := ∞)).contMDiffAt
      (e.open_source.mem_nhds (e.mem_source.mpr hx₀))).snd
  have he : ContMDiffAt (IT.prod (J.prod 𝓘(ℝ, P))) 𝓘(ℝ, E) ∞
      (fun p : T × TotalSpace P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero) ↦
        B (e p.2).2) (t₀, x₀) := by
    have hsnd : ContMDiffAt (IT.prod (J.prod 𝓘(ℝ, P))) (J.prod 𝓘(ℝ, P)) ∞ Prod.snd (t₀, x₀) :=
      contMDiffAt_snd
    -- Elaborate the composite first; unifying it directly with the stated function fails.
    have h := B.contMDiff.contMDiffAt.comp (t₀, x₀) (he₀.comp (t₀, x₀) hsnd)
    exact h
  refine (((hT.clm_apply he).clm_apply he).div_const 2).congr_of_eventuallyEq ?_
  filter_upwards [(((FiberBundle.continuous_proj P _).comp continuous_snd).continuousAt
    (x := (t₀, x₀))).preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀),
    hpr.continuousAt.eventually hRe] with p hp hpR
  obtain ⟨t, q, v⟩ := p
  set u := (e ⟨q, v⟩).2
  have hv : v = e.symm q u := (e.symm_proj_apply ⟨q, v⟩ hp).symm
  simp only [normalQuadratic]
  rw [hv, hBe q hp, normalRepresentative_normalClass,
    apply_starProjection_orthogonal i (hsymm t q) (hker t q)]
  exact congrArg (· / 2) (hpR (B u) (B u))

omit [TopologicalSpace T] [J.Boundaryless] in
/-- Near the zero normal vector over `q`, the function `χ x · normalQuadratic (t, Φ⁻¹ x)` read
along the normal exponential of the orthogonal normal space is `v ↦ S t q v v / 2`. -/
private theorem eventually_comp_normalExp_eq
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (hsymm : ∀ t q v w, S t q v w = S t q w v)
    (hker : ∀ t q u w, S t q (mfderiv J I i q u) w = 0)
    {χ : M → ℝ} (hχ : ∀ᶠ x in 𝓝ˢ (range i), χ x = 1)
    (Φ : letI := i.normalSpaceFiberBundle infty_ne_zero hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero)) M ∞)
    (hzero : ∀ q, zeroSection P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero) q ∈ Φ.source)
    (hΦ : ⇑Φ = i.normalExp (P := P) infty_ne_zero) (t : T) (q : Q) :
    letI := i.normalSpaceFiberBundle infty_ne_zero hdim
    (fun v : (i.isImmersion.tangentRange q infty_ne_zero)ᗮ ↦
      χ (i.normalExp (P := P) infty_ne_zero ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩) *
        normalQuadratic P i S (t, Φ.symm
          (i.normalExp (P := P) infty_ne_zero ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩)))
      =ᶠ[𝓝 0] fun v ↦ (S t q).bilinearComp (i.isImmersion.tangentRange q infty_ne_zero)ᗮ.subtypeL
        (i.isImmersion.tangentRange q infty_ne_zero)ᗮ.subtypeL v v / 2 := by
  let := i.normalSpaceFiberBundle infty_ne_zero hdim
  set W := (i.isImmersion.tangentRange q infty_ne_zero)ᗮ
  -- The normal vectors `⟨q, [v]⟩` depend continuously on `v`.
  have hp : Continuous fun v : W ↦
      (⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩ :
        TotalSpace P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero)) :=
    (FiberBundle.totalSpaceMk_isInducing P _ q).continuous.comp
      (((i.isImmersion.normalClassL q infty_ne_zero).continuous.comp continuous_subtypeVal).congr
        fun v ↦ i.isImmersion.normalClassL_apply q infty_ne_zero v)
  have hp0 : (⟨q, i.isImmersion.normalClass q infty_ne_zero ((0 : W) : TangentSpace I (i q))⟩ :
      TotalSpace P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero)) =
        zeroSection P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero) q := by
    simp [zeroSection]
  have hsource : ∀ᶠ v : W in 𝓝 0,
      (⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩ :
        TotalSpace P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero)) ∈ Φ.source :=
    hp.continuousAt.preimage_mem_nhds (by rw [hp0]; exact Φ.open_source.mem_nhds (hzero q))
  have hγ : ContinuousAt (fun v : W ↦ i.normalExp (P := P) infty_ne_zero
      ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩) 0 :=
    (i.contMDiffAt_normalExp_fiber_zero (P := P) infty_ne_zero q).continuousAt
  have hχ' : ∀ᶠ v : W in 𝓝 0, χ (i.normalExp (P := P) infty_ne_zero
      ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩) = 1 := by
    refine hγ.eventually (?_ : ∀ᶠ x in 𝓝 _, χ x = 1)
    beta_reduce
    rw [i.normalExp_fiber_zero infty_ne_zero q]
    exact hχ.filter_mono (nhds_le_nhdsSet (mem_range_self q))
  filter_upwards [hsource, hχ'] with v hv hχv
  have hinv : Φ.symm (Φ ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩) =
      ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩ :=
    Φ.toPartialEquiv.left_inv hv
  rw [hχv, one_mul, ← hΦ, hinv, normalQuadratic_normalClass i S hsymm hker,
    ContinuousLinearMap.bilinearComp_apply]
  -- The inclusion `W.subtypeL` is by definition the coercion of `W`.
  rfl

omit [I.Boundaryless] [J.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] in
/-- The function `(t, x) ↦ χ x · normalQuadratic (t, Φ⁻¹ x)` is smooth when `χ` is smooth and
vanishes near the complement of the target of the tubular neighbourhood `Φ`. -/
private theorem contMDiff_bumpQuadratic
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (hQ : letI := i.normalSpaceFiberBundle infty_ne_zero hdim
      ContMDiff (IT.prod (J.prod 𝓘(ℝ, P))) 𝓘(ℝ) ∞ (normalQuadratic P i S))
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (Φ : letI := i.normalSpaceFiberBundle infty_ne_zero hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero)) M ∞)
    (hχ0 : ∀ᶠ x in 𝓝ˢ Φ.targetᶜ, χ x = 0) :
    letI := i.normalSpaceFiberBundle infty_ne_zero hdim
    ContMDiff (IT.prod I) 𝓘(ℝ) ∞
      fun p : T × M ↦ χ p.2 * normalQuadratic P i S (p.1, Φ.symm p.2) := by
  let := i.normalSpaceFiberBundle infty_ne_zero hdim
  rintro ⟨t₀, x₀⟩
  by_cases hx₀ : x₀ ∈ Φ.target
  · have hsymm' : ContMDiffAt I (J.prod 𝓘(ℝ, P)) ∞ Φ.symm x₀ :=
      Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hx₀)
    have hpair : ContMDiffAt (IT.prod I) (IT.prod (J.prod 𝓘(ℝ, P))) ∞
        (fun p : T × M ↦ (p.1, Φ.symm p.2)) (t₀, x₀) :=
      contMDiffAt_fst.prodMk (hsymm'.comp (t₀, x₀) contMDiffAt_snd)
    exact (hχ.contMDiffAt.comp (t₀, x₀) contMDiffAt_snd).mul
      (hQ.contMDiffAt.comp (t₀, x₀) hpair)
  · -- Outside the target, `χ` vanishes nearby, and so does the function.
    have h0 : ∀ᶠ x in 𝓝 x₀, χ x = 0 := hχ0.filter_mono (nhds_le_nhdsSet hx₀)
    refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt (x := (t₀, x₀)) h0] with p hp
    rw [show χ p.2 = 0 from hp, zero_mul]

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
variable (P) in
/-- The tangent vector `w` projected to the orthogonal normal space at `q` is the derivative of the
normal exponential along the orthogonal normal space, applied to that projection. -/
private theorem starProjection_eq_mfderiv_normalExp (q : Q) (w : TangentSpace I (i q)) :
    (i.isImmersion.tangentRange q infty_ne_zero)ᗮ.starProjection w =
      mfderiv 𝓘(ℝ, (i.isImmersion.tangentRange q infty_ne_zero)ᗮ) I
        (fun v : (i.isImmersion.tangentRange q infty_ne_zero)ᗮ ↦ i.normalExp (P := P)
          infty_ne_zero ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩) 0
        -- The tangent space of the orthogonal normal space at `0` is that space itself.
        (show TangentSpace 𝓘(ℝ, (i.isImmersion.tangentRange q infty_ne_zero)ᗮ) 0 from
          (i.isImmersion.tangentRange q infty_ne_zero)ᗮ.orthogonalProjectionOnto w) := by
  rw [i.mfderiv_normalExp_fiber_zero_apply (P := P) infty_ne_zero q,
    Submodule.starProjection_apply]
  -- `NormedSpace.fromTangentSpace` is by definition the identity of the model space.
  rfl

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
variable (P) in
/-- **Criticality from the normal slice.** A smooth function vanishing along `i`, whose normal
slice `v ↦ G (exp_{i q} v)` at `q` agrees near `0` with a quadratic form, is critical at `i q`. -/
private theorem mvfderiv_eq_zero_of_comp_normalExp_eventuallyEq {G : M → ℝ}
    (hG : ContMDiff I 𝓘(ℝ) ∞ G) (hval : ∀ q, G (i q) = 0) {q : Q}
    {B : (i.isImmersion.tangentRange q infty_ne_zero)ᗮ →L[ℝ]
      (i.isImmersion.tangentRange q infty_ne_zero)ᗮ →L[ℝ] ℝ}
    (hslice : (G ∘ fun v : (i.isImmersion.tangentRange q infty_ne_zero)ᗮ ↦ i.normalExp (P := P)
      infty_ne_zero ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩) =ᶠ[𝓝 0]
        fun v ↦ B v v / 2) :
    mvfderiv I G (i q) = 0 := by
  set K := i.isImmersion.tangentRange q infty_ne_zero
  have hGd : MDifferentiableAt I 𝓘(ℝ) G (i q) := hG.mdifferentiableAt (by simp)
  rw [mvfderiv_eq_zero_iff]
  ext w
  rw [← K.starProjection_add_starProjection_orthogonal w, map_add, zero_apply]
  obtain ⟨u, hu⟩ : K.starProjection w ∈ K := K.starProjection_apply_mem w
  -- Along the image of `i` the function vanishes, so its derivative kills tangent vectors.
  have h1 : mfderiv I 𝓘(ℝ) G (i q) (mfderiv J I i q u) = 0 := by
    have h := mfderiv_comp q hGd ((i.contMDiff q).mdifferentiableAt (by simp))
    rw [show G ∘ i = fun _ ↦ (0 : ℝ) from funext hval, mfderiv_const] at h
    exact (congrArg (fun L ↦ L u) h).symm
  -- Along the normal fibre the function is quadratic, so its derivative kills normal vectors.
  have h2 : mfderiv I 𝓘(ℝ) G (i q) (Kᗮ.starProjection w) = 0 := by
    have hγ := (i.contMDiffAt_normalExp_fiber_zero (P := P) infty_ne_zero q).mdifferentiableAt
      (by simp)
    have hquad (C : Kᗮ →L[ℝ] Kᗮ →L[ℝ] ℝ) : fderiv ℝ (fun v : Kᗮ ↦ C v v / 2) 0 = 0 := by
      rw [show (fun v : Kᗮ ↦ C v v / 2) = fun v ↦ ((2 : ℝ)⁻¹ • C) v v by
        ext v; simp [div_eq_inv_mul], ContinuousLinearMap.fderiv_apply_self]
      simp
    -- The chain rule along the normal exponential, stated at a variable base point `x` so that
    -- the dependent tangent spaces at `exp_{i q} 0` and at `i q` can be identified by `subst`.
    have key {x : M} (hx : i.normalExp (P := P) infty_ne_zero
        ⟨q, i.isImmersion.normalClass q infty_ne_zero ((0 : Kᗮ) : TangentSpace I (i q))⟩ = x)
        (hGx : MDifferentiableAt I 𝓘(ℝ) G x) (v : TangentSpace 𝓘(ℝ, Kᗮ) (0 : Kᗮ)) :
        mfderiv I 𝓘(ℝ) G x (mfderiv 𝓘(ℝ, Kᗮ) I (fun v : Kᗮ ↦ i.normalExp (P := P) infty_ne_zero
          ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩) 0 v) =
          fderiv ℝ (G ∘ fun v : Kᗮ ↦ i.normalExp (P := P) infty_ne_zero
            ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩) 0 v := by
      subst hx
      refine (congrArg (fun L ↦ L v) (mfderiv_comp 0 hGx hγ)).symm.trans ?_
      rw [mfderiv_eq_fderiv]
      -- `NormedSpace.fromTangentSpace` is by definition the identity of the model space.
      rfl
    rw [starProjection_eq_mfderiv_normalExp P i q w,
      key (i.normalExp_fiber_zero infty_ne_zero q) hGd, hslice.fderiv_eq, hquad, zero_apply]
    -- The zero of the tangent space `TangentSpace 𝓘(ℝ) _` is by definition the zero of `ℝ`.
    rfl
  rw [← show mfderiv J I i q u = K.starProjection w from hu, h1, h2, add_zero]

omit [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
variable (P) in
/-- **The Hessian from the normal slices.** Let `G` be a smooth function vanishing along `i` whose
normal slice `v ↦ G (exp_{i q} v)` at every `q` agrees near `0` with `v ↦ S q v v / 2`, for
symmetric forms `S q` vanishing on the tangent range. Then the critical Hessian of `G` at `i q` is
`S q`. -/
private theorem criticalHessian_eq_of_comp_normalExp_eventuallyEq {G : M → ℝ}
    (hG : ContMDiff I 𝓘(ℝ) ∞ G) (hval : ∀ q, G (i q) = 0)
    {S : (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) →L[ℝ] ℝ}
    (hsymm : ∀ q v w, S q v w = S q w v) (hker : ∀ q u w, S q (mfderiv J I i q u) w = 0)
    (hslice : ∀ q, (G ∘ fun v : (i.isImmersion.tangentRange q infty_ne_zero)ᗮ ↦
      i.normalExp (P := P) infty_ne_zero ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩)
        =ᶠ[𝓝 0] fun v ↦ (S q).bilinearComp (i.isImmersion.tangentRange q infty_ne_zero)ᗮ.subtypeL
          (i.isImmersion.tangentRange q infty_ne_zero)ᗮ.subtypeL v v / 2) (q : Q) :
    criticalHessian I G (i q) = S q := by
  set K := i.isImmersion.tangentRange q infty_ne_zero
  have hG2 : ContMDiffAt I 𝓘(ℝ) 2 G (i q) := hG.contMDiffAt.of_le (by norm_cast)
  have hcrit (q : Q) : i q ∈ criticalPoints I G :=
    mem_criticalPoints.2 (mvfderiv_eq_zero_of_comp_normalExp_eventuallyEq P i hG hval (hslice q))
  -- Both forms are symmetric and vanish on the tangent range, so it suffices to compare them on
  -- the orthogonal normal space.
  ext w w'
  rw [← apply_starProjection_orthogonal i (criticalHessian_apply_swap hG2)
      (criticalHessian_mfderiv_apply_eq_zero hG2 ((i.contMDiff q).mdifferentiableAt (by simp))
        (Eventually.of_forall hcrit)),
    ← apply_starProjection_orthogonal i (hsymm q) (hker q)]
  -- There it is the Hessian of the normal slice, which is `S q / 2` as a quadratic form.
  conv_lhs => rw [starProjection_eq_mfderiv_normalExp P i q w,
    starProjection_eq_mfderiv_normalExp P i q w']
  rw [← criticalHessian_comp_apply (φ := fun v : Kᗮ ↦ i.normalExp (P := P) infty_ne_zero
      ⟨q, i.isImmersion.normalClass q infty_ne_zero v⟩) (y := 0)
      (i.normalExp_fiber_zero infty_ne_zero q) hG2
      ((i.contMDiffAt_normalExp_fiber_zero (P := P) infty_ne_zero q).of_le (by norm_cast))
      (hcrit q), criticalHessian_modelSpace, (hslice q).fderiv.fderiv_eq]
  -- The second derivative of `v ↦ B v v / 2` is `B`, for the symmetric restriction `B` of `S q`.
  set B := (S q).bilinearComp Kᗮ.subtypeL Kᗮ.subtypeL
  have hB : fderiv ℝ (fderiv ℝ fun v : Kᗮ ↦ B v v / 2) 0 = B := by
    rw [show (fun v : Kᗮ ↦ B v v / 2) = fun v ↦ ((2 : ℝ)⁻¹ • B) v v by
      ext v; simp [div_eq_inv_mul], ContinuousLinearMap.fderiv_fderiv_apply_self]
    ext v v'
    simp only [add_apply, ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul, B,
      ContinuousLinearMap.bilinearComp_apply, hsymm q (Kᗮ.subtypeL v')]
    ring
  refine (congrArg (fun L : Kᗮ →L[ℝ] Kᗮ →L[ℝ] ℝ ↦
    L (Kᗮ.orthogonalProjectionOnto w) (Kᗮ.orthogonalProjectionOnto w')) hB).trans ?_
  rw [ContinuousLinearMap.bilinearComp_apply, Kᗮ.starProjection_apply, Kᗮ.starProjection_apply]
  -- The inclusion `Kᗮ.subtypeL` is by definition the coercion of `Kᗮ`.
  rfl

/-- The construction with an auxiliary Riemannian metric on `M` and a nonempty source. -/
private theorem exists_contMDiff_uncurry_criticalHessian_eq_of_riemannian
    [SecondCountableTopology M] [Nonempty Q] (hi : IsClosed (range i))
    (hS : ∀ t₀ q₀, ∃ R : T × Q → E →L[ℝ] E →L[ℝ] ℝ,
      ContMDiffAt (IT.prod J) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ R (t₀, q₀) ∧
        ∀ᶠ p in 𝓝 (t₀, q₀), ∀ a b,
          S p.1 p.2 ((trivializationAt E (TangentSpace I) (i q₀)).symm (i p.2) a)
            ((trivializationAt E (TangentSpace I) (i q₀)).symm (i p.2) b) = R p a b)
    (hsymm : ∀ t q v w, S t q v w = S t q w v)
    (hker : ∀ t q u w, S t q (mfderiv J I i q u) w = 0) :
    ∃ G : T → M → ℝ, ContMDiff (IT.prod I) 𝓘(ℝ) ∞ (uncurry G) ∧
      ∀ t q, G t (i q) = 0 ∧ mvfderiv I (G t) (i q) = 0 ∧
        criticalHessian I (G t) (i q) = S t q := by
  have : IsManifold J (∞ + 1) Q := by simpa using (inferInstance : IsManifold J ∞ Q)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  -- The tubular neighbourhood given by the normal exponential, with model fibre `P`.
  let P := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ E'))
  have hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E' :=
    finrank_euclideanSpace_fin
  let := i.normalSpaceFiberBundle infty_ne_zero hdim
  obtain ⟨Φ, hzero, -, -, -, hΦ⟩ := i.exists_partialDiffeomorph_normalExp_subset (P := P)
    (m := ∞) infty_ne_zero (by simp) (by simp) hdim isOpen_univ (subset_univ _)
  have hiΦ (q : Q) :
      Φ (zeroSection P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero) q) = i q := by
    rw [hΦ, normalExp_zeroSection]
  have hinv (q : Q) :
      Φ.symm (i q) = zeroSection P (fun q ↦ i.isImmersion.NormalSpace q infty_ne_zero) q := by
    rw [← hiΦ q]
    exact Φ.toPartialEquiv.left_inv (hzero q)
  have hrange : range i ⊆ Φ.target :=
    range_subset_iff.2 fun q ↦ hiΦ q ▸ Φ.map_source (hzero q)
  -- A bump function equal to `1` near the image of `i` and to `0` near the complement of the
  -- tubular neighbourhood.
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    Φ.open_target.isClosed_compl hi (disjoint_compl_left_iff_subset.2 hrange)
  set G : T → M → ℝ := fun t x ↦ χ x * normalQuadratic P i S (t, Φ.symm x)
  have hG : ContMDiff (IT.prod I) 𝓘(ℝ) ∞ (uncurry G) :=
    contMDiff_bumpQuadratic i S hdim (contMDiff_normalQuadratic i S hdim hS hsymm hker)
      χ.contMDiff Φ hχ0
  have hGt (t : T) : ContMDiff I 𝓘(ℝ) ∞ (G t) :=
    hG.comp (contMDiff_const (c := t).prodMk contMDiff_id)
  -- `G` vanishes along `i`, where the fibrewise quadratic function vanishes.
  have hval (t : T) (q : Q) : G t (i q) = 0 := by
    -- Unfold the local definition of `G`.
    change χ (i q) * normalQuadratic P i S (t, Φ.symm (i q)) = 0
    rw [hinv, normalQuadratic]
    -- The fibre value of the zero section is the zero of the fibre over `q`.
    change χ (i q) * (S t q (i.normalRepresentative q infty_ne_zero 0)
      (i.normalRepresentative q infty_ne_zero 0) / 2) = 0
    simp
  have hslice (t : T) := eventually_comp_normalExp_eq i S hdim hsymm hker hχ1 Φ hzero hΦ t
  exact ⟨G, hG, fun t q ↦ ⟨hval t q,
    mvfderiv_eq_zero_of_comp_normalExp_eventuallyEq P i (hGt t) (hval t) (hslice t q),
    criticalHessian_eq_of_comp_normalExp_eventuallyEq P i (hGt t) (hval t) (hsymm t) (hker t)
      (hslice t) q⟩⟩

end Riemannian

/-- **Functions with a prescribed Hessian along a closed embedded submanifold, for families.**
Let `i : Q → M` be a smooth embedding with closed image into a Hausdorff, second countable,
finite-dimensional manifold without boundary, and let `S t q` be bilinear forms on the tangent
spaces `T_{i q} M`, depending on a parameter `t` in a manifold `T`. Assume that each `S t q` is
symmetric and vanishes on the tangent space of the submanifold, `S t q (d i_q u) w = 0`, and that
the forms are jointly smooth in `(t, q)` in the tangent coordinates of `M`: near each `(t₀, q₀)`,
their values on the tangent vectors with coordinates `a` and `b` in the tangent chart at `i q₀`
are given by a family of bilinear forms on the model space, smooth at `(t₀, q₀)`. Then there is a
jointly smooth `G : T → M → ℝ` such that every `G t` vanishes along `i` together with its
differential, and has critical Hessian `S t q` at `i q`.

The function is `χ x · ½ S t q (v, v)` on a tubular neighbourhood, where `x` is the normal
exponential of the normal vector `v` over `q`, and `χ` is a bump function equal to `1` near the
image of `i`. Closedness of the image is used for the bump function; it cannot simply be dropped,
since along a non-closed image the forms may be unbounded near a limit point of the image, and the
critical Hessians of a `C²` function are bounded near every point in chart coordinates. -/
theorem exists_contMDiff_uncurry_criticalHessian_eq [T2Space M] [SecondCountableTopology M]
    (i : SmoothEmbedding J I ∞ Q M) (hi : IsClosed (range i))
    (S : T → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) →L[ℝ] ℝ)
    (hS : ∀ t₀ q₀, ∃ R : T × Q → E →L[ℝ] E →L[ℝ] ℝ,
      ContMDiffAt (IT.prod J) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ R (t₀, q₀) ∧
        ∀ᶠ p in 𝓝 (t₀, q₀), ∀ a b,
          S p.1 p.2 ((trivializationAt E (TangentSpace I) (i q₀)).symm (i p.2) a)
            ((trivializationAt E (TangentSpace I) (i q₀)).symm (i p.2) b) = R p a b)
    (hsymm : ∀ t q v w, S t q v w = S t q w v)
    (hker : ∀ t q u w, S t q (mfderiv J I i q u) w = 0) :
    ∃ G : T → M → ℝ, ContMDiff (IT.prod I) 𝓘(ℝ) ∞ (uncurry G) ∧
      ∀ t q, G t (i q) = 0 ∧ mvfderiv I (G t) (i q) = 0 ∧
        criticalHessian I (G t) (i q) = S t q := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨fun _ _ ↦ 0, contMDiff_const, fun _ q ↦ isEmptyElim q⟩
  -- An auxiliary smooth Riemannian metric on `M`, for the normal exponential.
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun y : M ↦ TangentSpace I y)
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact exists_contMDiff_uncurry_criticalHessian_eq_of_riemannian i S hi hS hsymm hker

/-- **Functions with a prescribed Hessian along a closed embedded submanifold.** Let `i : Q → M`
be a smooth embedding with closed image into a Hausdorff, second countable, finite-dimensional
manifold without boundary, and let `S q` be symmetric bilinear forms on the tangent spaces
`T_{i q} M` which vanish on the tangent space of the submanifold and depend smoothly on `q` in the
tangent coordinates of `M`. Then there is a smooth function `G` on `M` which vanishes along `i`
together with its differential and has critical Hessian `S q` at every `i q`. This is the case of
a constant family in `TauCeti.SmoothEmbedding.exists_contMDiff_uncurry_criticalHessian_eq`. -/
theorem exists_contMDiff_criticalHessian_eq [T2Space M] [SecondCountableTopology M]
    (i : SmoothEmbedding J I ∞ Q M) (hi : IsClosed (range i))
    (S : (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) →L[ℝ] ℝ)
    (hS : ∀ q₀, ∃ R : Q → E →L[ℝ] E →L[ℝ] ℝ, ContMDiffAt J 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ R q₀ ∧
      ∀ᶠ q in 𝓝 q₀, ∀ a b, S q ((trivializationAt E (TangentSpace I) (i q₀)).symm (i q) a)
        ((trivializationAt E (TangentSpace I) (i q₀)).symm (i q) b) = R q a b)
    (hsymm : ∀ q v w, S q v w = S q w v) (hker : ∀ q u w, S q (mfderiv J I i q u) w = 0) :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ G ∧
      ∀ q, G (i q) = 0 ∧ mvfderiv I G (i q) = 0 ∧ criticalHessian I G (i q) = S q := by
  obtain ⟨G, hG, hGi⟩ := exists_contMDiff_uncurry_criticalHessian_eq (IT := 𝓘(ℝ, ℝ)) (T := ℝ) i hi
    (fun _ ↦ S) (fun t q₀ ↦ by
      obtain ⟨R, hR, hRe⟩ := hS q₀
      exact ⟨fun p ↦ R p.2, hR.comp _ contMDiffAt_snd,
        (continuous_snd.continuousAt (x := (t, q₀))).eventually hRe⟩)
    (fun _ ↦ hsymm) (fun _ ↦ hker)
  exact ⟨G 0, hG.comp (contMDiff_const.prodMk contMDiff_id), hGi 0⟩

end TauCeti.SmoothEmbedding
