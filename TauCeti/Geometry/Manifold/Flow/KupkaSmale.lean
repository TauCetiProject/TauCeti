/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Return.Derivative
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
import TauCeti.Geometry.Manifold.Flow.SectionFixedPoint
import TauCeti.Geometry.Manifold.Flow.ShiftPerturbation
import TauCeti.Geometry.Manifold.RegularValue.Partial

/-!
# Generic perturbations make closed orbits nondegenerate

Let `v` be a `C¹` vector field on a finite-dimensional smooth boundaryless manifold. Near a
point `p` on a closed orbit of least period `T₀ > 0`, assume `v` is smooth. The flow-box shifts of
`TauCeti.Geometry.Manifold.Flow.ShiftPerturbation` make all nearby returns nondegenerate for
almost every parameter. A single finite sum of shifts does the same near a compact family of
closed orbits. This is the density step of the Kupka–Smale theorem.

## The argument for a general family

Consider a jointly `C¹` family `V` indexed by a finite-dimensional space `Λ`. Its time map
`(w, t) ↦ Φ^{V w}_t(p)` has derivative `(u, s) ↦ D u + s • V w (Φ^{V w}_t(p))`, where `D` is
the parameter derivative at fixed time. If these directions span the tangent space, the model
is finite-dimensional and they continue to span for all nearby parameters, times and initial
points. This uses openness of regularity for the map `((w,t), x) ↦ (Φ^{V w}_t(x), x)`.

At each nearby nonstationary return, choose a transverse section. Its fixed-point equation
(`TauCeti.TransverseSection.equation`) has an onto parameter derivative by the spanning
condition. The unknown and the value have the same dimension, so parametric transversality
applies at regularity `C¹`. For almost every parameter the nearby returns are nondegenerate.
Countably many such neighbourhoods cover the nonstationary returns in one chart, so the
union of all the exceptional sets is still null. A stationary return admits no transverse
section. Thus the statement works even at a stationary centre and with no countability
assumption on the manifold.

## Flow-box perturbations

`TauCeti.exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top` supplies a linear family `W`
of smooth fields supported in a compact subset of any prescribed neighbourhood of `p`.
The family `v + W · w` satisfies the spanning condition at `(0, T₀, p)`, which persists nearby.
Finitely many of these neighbourhoods cover a compact set `S` of pairs `(T, x)`. Summing the
families with independent parameters preserves spanning at each pair. The local measure
conclusions combine by a second finite cover of `{0} × S`. The constructions only require
that each trajectory is defined through `T` and has no return at times in `(0,T)`. The
conclusions apply to all nearby returns, even if the centre itself is not a return.

## Main results

* `TauCeti.surjective_mfderiv_flowOf_param_iff` expresses spanning in terms of the derivative
  in the parameter at fixed time and the value of the field at the endpoint.
* `TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_surjective_mfderiv` gives
  generic nondegeneracy for a `C¹` family satisfying the spanning condition.
* `TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add`: for almost every small `w`,
  every closed orbit of `v + W · w` through a point near `p` with period near `T₀` is
  nondegenerate.
* `TauCeti.exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add`: the parameters with this
  property are dense.
* `TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact`: for a compact
  set `S` of closed orbits of least period, a finite-dimensional linear family `W` such that for
  almost every small `w`, every closed orbit of `v + W · w` near `S` is nondegenerate.
* `TauCeti.exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact`: the
  parameters with this property are dense.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (the Kupka–Smale theorem).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [BoundarylessManifold I M] {p : M}

section Families

variable [IsManifold I 1 M]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {V : Λ → (x : M) → TangentSpace I x} {a : Λ} {t : ℝ}

open TransverseSection in
/-- The section equation at a nonstationary return of the central field has exactly as
many unknowns as equations. In particular, `C¹` regularity suffices for transversality. -/
private theorem exists_ae_not_hasEigenvalue_returnDerivative_of_transverse_section
    [FiniteDimensional ℝ Λ] [CompleteSpace E] {T₀ : ℝ}
    [MeasurableSpace Λ] [BorelSpace Λ] (μ : Measure Λ) [μ.IsAddHaarMeasure]
    (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
      (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
    (hP : (T₀, p) ∈ flowDomain (V 0)) (hp : flowOf (V 0) T₀ p = p) (hp0 : V 0 p ≠ 0)
    {D : Λ →L[ℝ] TangentSpace I (flowOf (V 0) T₀ p)}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) T₀ p) 0 D)
    (hDrange : LinearMap.range (D : Λ →ₗ[ℝ] TangentSpace I (flowOf (V 0) T₀ p)) ⊔
      (ℝ ∙ V 0 (flowOf (V 0) T₀ p)) = ⊤) :
    ∃ U ∈ 𝓝 ((0 : Λ), T₀, p),
      ∀ᵐ w ∂μ, ∀ t x, (w, t, x) ∈ U → flowOf (V w) t x = x →
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (V w x) ≠ 0 →
        ¬(returnDerivative (V w) g t x).HasEigenvalue 1 := by
  have : Module.Finite ℝ (TangentSpace I (flowOf (V 0) T₀ p)) := by
    rw [Module.finite_def, ← hDrange, ← Module.Finite.iff_fg]
    infer_instance
  have : FiniteDimensional ℝ E :=
    (tangentSpaceCastModel I (flowOf (V 0) T₀ p)).toLinearEquiv.finiteDimensional
  -- A linear form `ℓ` with `ℓ (V 0 p) ≠ 0` cuts out a section `{ℓ ∘ φ = ℓ (φ p)}` through `p`.
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : StrongDual ℝ E, ℓ (V 0 p) ≠ 0 := SeparatingDual.exists_ne_zero hp0
  set π := ℓ.projKerAlong (V 0 p) hℓ
  have hπid : (fun u : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ π u) = id :=
    funext (ℓ.projKerAlong_apply_idem _ hℓ)
  have hπ : Bijective fun u : LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) ↦ π u := by
    rw [hπid]
    exact bijective_id
  set S := equation V p T₀ ℓ π
  -- Parametric transversality for the section equation.
  have hsurj : Surjective (fderiv ℝ S 0) := by
    refine surjective_fderiv_equation hV hP hp hℓ π hπ.2 (D := D) hD ?_
    have hv : (V 0 p : E) = V 0 (flowOf (V 0) T₀ p) := by rw [hp]
    rw [hv]
    exact hDrange
  obtain ⟨Q, hQ, hnull⟩ :=
    exists_mem_nhds_addHaar_setOf_exists_not_surjective_fderiv_comp_inl_eq_zero μ
      (f := S) (x := 0) (l := 0) (c := 0)
      (by
        rw [Prod.mk_zero_zero]
        exact contDiffAt_equation_zero le_rfl hV hP (by rw [hp]; exact mem_extChartAt_source p) _)
      (by rwa [Prod.mk_zero_zero])
      (by rw [Prod.mk_zero_zero]; exact equation_zero (hV.apply_param 0) (by simpa using hp) _)
      (by simp)
  rw [Prod.mk_zero_zero] at hQ
  -- Every nearby closed orbit gives a zero in `Q` where surjectivity of the derivative in
  -- the section variable implies nondegeneracy.
  refine ⟨_, eventually_exists_equation_eq_zero hV hP hp hℓ π (inter_mem hQ
    (eventually_not_hasEigenvalue_returnDerivative_extChartAtSymmAdd hV hP hp hℓ π hπ.1)), ?_⟩
  rw [ae_iff]
  refine measure_mono_null (fun w hw ↦ ?_) hnull
  simp only [mem_ofPred_eq, not_forall] at hw
  obtain ⟨t, z, ⟨htz, hU⟩, hfz, g', hg', hgv', heig⟩ := hw
  obtain ⟨y, s, ⟨hQw, hnd⟩, -, hsz, ht, hSy, hgx, hgvx⟩ := hU hfz
  refine ⟨y, hQw, hSy, fun hsurj ↦ ?_⟩
  have h1 := hnd hSy (LinearMap.injective_iff_surjective.2 hsurj)
  rw [ht] at h1
  exact h1 ((hasEigenvalue_returnDerivative_iff (hV.apply_param w) hsz htz hfz hg' hgv' hgx
    hgvx 1).1 (not_not.1 heig))

variable (hV : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
    (fun z : Λ × M ↦ (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
include hV

/-- For a fixed initial point in the flow domain, the time map is jointly differentiable
in parameter and time. -/
private theorem mdifferentiableAt_flowOf_param_time [CompleteSpace Λ] [CompleteSpace E]
    (hP : (t, p) ∈ flowDomain (V a)) :
    MDifferentiableAt (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I (fun q ↦ flowOf (V q.1) q.2 p) (a, t) :=
  ((contMDiffAt_flowOf_param le_rfl hV hP).comp (a, t)
    (contMDiffAt_fst.prodMk (contMDiffAt_snd.prodMk contMDiffAt_const))).mdifferentiableAt
    one_ne_zero

/-- The derivative in parameter and time is onto precisely when the parameter derivative
and the field together span the tangent space at the endpoint. -/
theorem surjective_mfderiv_flowOf_param_iff [CompleteSpace Λ] [CompleteSpace E]
    (hP : (t, p) ∈ flowDomain (V a))
    {D : Λ →L[ℝ] TangentSpace I (flowOf (V a) t p)}
    (hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) t p) a D) :
    Surjective (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (V q.1) q.2 p) (a, t)) ↔
    LinearMap.range (D : Λ →ₗ[ℝ] TangentSpace I (flowOf (V a) t p)) ⊔
      (ℝ ∙ V a (flowOf (V a) t p)) = ⊤ := by
  have hf := mdifferentiableAt_flowOf_param_time hV hP
  have ht := (isMIntegralCurveAt_flowOf (hV.apply_param a) hP).hasMFDerivAt
  have key (u : TangentSpace (𝓘(ℝ, Λ).prod 𝓘(ℝ)) (a, t)) :
      mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I (fun q ↦ flowOf (V q.1) q.2 p) (a, t) u =
        D u.1 + u.2 • V a (flowOf (V a) t p) := by
    rw [mfderiv_prod_eq_add_apply hf, hD.mfderiv, ht.mfderiv]
    rfl
  rw [Submodule.eq_top_iff']
  constructor
  · intro hs y
    obtain ⟨u, rfl⟩ := hs y
    exact Submodule.mem_sup.2 ⟨_, ⟨u.1, rfl⟩, _, Submodule.mem_span_singleton.2 ⟨u.2, rfl⟩,
      (key u).symm⟩
  · intro hs y
    obtain ⟨_, ⟨w, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (hs y)
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨(w, s), key _⟩

/-- Restricting the parameters along a linear map restricts the derivative. Thus spanning
in the restricted family implies spanning in the original one. -/
private theorem surjective_mfderiv_flowOf_param_of_comp [CompleteSpace Λ] [CompleteSpace E]
    {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] (L : Λ' →L[ℝ] Λ)
    (hP : (t, p) ∈ flowDomain (V 0))
    (hs : Surjective (mfderiv (𝓘(ℝ, Λ').prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (V (L q.1)) q.2 p) (0, t))) :
    Surjective (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (V q.1) q.2 p) (0, t)) := by
  let F : Λ × ℝ → M := fun q ↦ flowOf (V q.1) q.2 p
  let G : Λ' × ℝ → Λ × ℝ := fun q ↦ (L q.1, q.2)
  have hG : MDifferentiableAt (𝓘(ℝ, Λ').prod 𝓘(ℝ)) (𝓘(ℝ, Λ).prod 𝓘(ℝ)) G (0, t) :=
    ((L.contDiff.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffAt.mdifferentiableAt (by simp : (1 : ℕ∞ω) ≠ 0)
  have hG0 : G (0, t) = (0, t) := by simp [G]
  have hF : MDifferentiableAt (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I F (G (0, t)) := by
    rw [hG0]
    exact mdifferentiableAt_flowOf_param_time hV hP
  have hr : IsRegularPoint (𝓘(ℝ, Λ').prod 𝓘(ℝ)) I (F ∘ G) (0, t) :=
    isRegularPoint_iff.2 hs
  have h := hr.of_comp hF hG
  rw [hG0] at h
  exact isRegularPoint_iff.1 h

variable [FiniteDimensional ℝ Λ]

/-- Parameter and time continue to span the tangent space when the parameter, time and initial
point vary. -/
private theorem eventually_surjective_mfderiv_flowOf_param
    (hP : (t, p) ∈ flowDomain (V a))
    (hs : Surjective (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (V q.1) q.2 p) (a, t))) :
    ∀ᶠ z in 𝓝 (a, t, p), z.2 ∈ flowDomain (V z.1) ∧
      Surjective (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I
        (fun q ↦ flowOf (V q.1) q.2 z.2.2) (z.1, z.2.1)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_surjective
    (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I (fun q ↦ flowOf (V q.1) q.2 p) (a, t)).toLinearMap hs
  let F : (Λ × ℝ) × M → M := fun q ↦ flowOf (V q.1.1) q.1.2 q.2
  have hf {z : Λ × ℝ × M} (hz : z.2 ∈ flowDomain (V z.1)) :
      ContMDiffAt ((𝓘(ℝ, Λ).prod 𝓘(ℝ)).prod I) I 1 F ((z.1, z.2.1), z.2.2) :=
    (contMDiffAt_flowOf_param le_rfl hV hz).comp ((z.1, z.2.1), z.2.2)
      (contMDiffAt_fst.fst.prodMk (contMDiffAt_fst.snd.prodMk contMDiffAt_snd))
  have h := hf (z := (a, t, p)) hP
  have hr := (isRegularPoint_prodMk_snd_iff (h.mdifferentiableAt one_ne_zero)).2 hs
  have ho := hr.eventually_isRegularPoint (h.prodMk contMDiffAt_snd) le_rfl
  have hc : ContinuousAt (fun z : Λ × ℝ × M ↦ ((z.1, z.2.1), z.2.2)) (a, t, p) :=
    (continuousAt_fst.prodMk continuousAt_snd.fst).prodMk continuousAt_snd.snd
  filter_upwards [eventually_mem_flowDomain_param hV hP, hc.eventually ho] with z hz hreg
  exact ⟨hz, (isRegularPoint_prodMk_snd_iff
    ((hf (z := z) hz).mdifferentiableAt one_ne_zero)).1 hreg⟩

variable [MeasurableSpace Λ] [BorelSpace Λ]
  (μ : Measure Λ) [μ.IsAddHaarMeasure]

/-- Translate the parameter so the transverse section argument applies at a nonstationary
return of any member of the family. -/
private theorem exists_ae_not_hasEigenvalue_returnDerivative_of_ne_zero
    [CompleteSpace E] (hP : (t, p) ∈ flowDomain (V a))
    (hp : flowOf (V a) t p = p) (hp0 : V a p ≠ 0)
    (hs : Surjective (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (V q.1) q.2 p) (a, t))) :
    ∃ U ∈ 𝓝 (a, t, p), ∀ᵐ w ∂μ, ∀ s x, (w, s, x) ∈ U → flowOf (V w) s x = x →
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (V w x) ≠ 0 →
        ¬(returnDerivative (V w) g s x).HasEigenvalue 1 := by
  let W : Λ → (x : M) → TangentSpace I x := fun w ↦ V (w + a)
  have hW : ContMDiff (𝓘(ℝ, Λ).prod I) I.tangent 1
      (fun z : Λ × M ↦ (⟨z.2, W z.1 z.2⟩ : TangentBundle I M)) :=
    hV.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  have hW0 : W 0 = V a := by simp [W]
  have hd : MDifferentiableAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) t p) a :=
    ((contMDiffAt_flowOf_param le_rfl hV hP).comp a
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt one_ne_zero
  let D : Λ →L[ℝ] E := mfderiv 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) t p) a
  have hD : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (W w) t p) 0 D := by
    have ha : HasMFDerivAt 𝓘(ℝ, Λ) 𝓘(ℝ, Λ) (fun w ↦ w + a) 0 (ContinuousLinearMap.id ℝ Λ) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Λ)).add_const a).hasMFDerivAt
    have hd' (b : Λ) (hb : b = a) : HasMFDerivAt 𝓘(ℝ, Λ) I (fun w ↦ flowOf (V w) t p) b D := by
      subst b
      exact hd.hasMFDerivAt
    exact (hd' _ (zero_add a)).comp (f := fun w ↦ w + a) 0 ha
  obtain ⟨U, hU, hae⟩ :=
    exists_ae_not_hasEigenvalue_returnDerivative_of_transverse_section
      μ hW (by rwa [hW0]) (by rwa [hW0]) (by rwa [hW0]) hD (by
        rw [hW0]
        exact (surjective_mfderiv_flowOf_param_iff hV hP hd.hasMFDerivAt).1 hs)
  refine ⟨(fun z : Λ × ℝ × M ↦ (z.1 + -a, z.2)) ⁻¹' U, ?_, ?_⟩
  · exact ((continuousAt_fst.add continuousAt_const).prodMk continuousAt_snd).preimage_mem_nhds
      (by simpa using hU)
  filter_upwards [(quasiMeasurePreserving_add_right μ (-a)).ae hae] with w hw s x h
  simpa [W] using hw s x h

/-- **Generic parameters for a `C¹` family.** Suppose that varying the parameter and time
of the flow from `p` spans the tangent space at the endpoint. The flow is defined on a
neighbourhood of `(a, t, p)` where, for almost every parameter, every return is nondegenerate on
every transverse section. The spanning condition itself forces the model to be finite-dimensional.

Use `surjective_mfderiv_flowOf_param_iff` to check spanning from the derivative at fixed time.
The centre need not be a return, and may be stationary. -/
theorem exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_surjective_mfderiv
    [CompleteSpace E] (hP : (t, p) ∈ flowDomain (V a))
    (hs : Surjective (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (V q.1) q.2 p) (a, t))) :
    ∃ U ∈ 𝓝 (a, t, p), (∀ q ∈ U, q.2 ∈ flowDomain (V q.1)) ∧
      ∀ᵐ w ∂μ, ∀ s x, (w, s, x) ∈ U → flowOf (V w) s x = x →
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (V w x) ≠ 0 →
        ¬(returnDerivative (V w) g s x).HasEigenvalue 1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_surjective
    (mfderiv (𝓘(ℝ, Λ).prod 𝓘(ℝ)) I (fun q ↦ flowOf (V q.1) q.2 p) (a, t)).toLinearMap hs
  let φ := chartAt (ModelProd Λ (ModelProd ℝ H)) (a, t, p)
  obtain ⟨U, hU, hreg⟩ := eventually_iff_exists_mem.1
    (eventually_surjective_mfderiv_flowOf_param hV hP hs)
  let S := {q : Λ × ℝ × M | q ∈ U ∩ φ.source ∧ flowOf (V q.1) q.2.1 q.2.2 = q.2.2 ∧
    V q.1 q.2.2 ≠ 0}
  -- Restricting to one chart makes the set of nonstationary returns Lindelöf.
  have hS : IsLindelof S := by
    have := (𝓘(ℝ, Λ).prod (𝓘(ℝ).prod I)).secondCountableTopology
    have := φ.secondCountableTopology_source
    have := (Topology.IsEmbedding.inclusion (show S ⊆ φ.source from fun _ hx ↦ hx.1.2))
      |>.secondCountableTopology
    exact isLindelof_iff_lindelofSpace.2 inferInstance
  choose! B hB hgood using fun q (hq : q ∈ S) ↦
    exists_ae_not_hasEigenvalue_returnDerivative_of_ne_zero hV μ
      (hreg q hq.1.1).1 hq.2.1 hq.2.2 (hreg q hq.1.1).2
  obtain ⟨A, hA, hAS, hcov⟩ := hS.elim_nhds_subcover B hB
  refine ⟨U ∩ φ.source, inter_mem hU (chart_source_mem_nhds (ModelProd Λ (ModelProd ℝ H)) _),
    fun q hq ↦ (hreg q hq.1).1, ?_⟩
  have hae := (ae_ball_iff hA).2 fun q hq ↦ hgood q (hAS q hq)
  filter_upwards [hae] with w hw s x hx hfx g hg hgv
  have hn : V w x ≠ 0 := fun e ↦ hgv (by rw [e, map_zero])
  obtain ⟨q, hq, hBq⟩ := mem_iUnion₂.1 (hcov (show (w, s, x) ∈ S from ⟨hx, hfx, hn⟩))
  exact hw q hq s x hBq hfx g hg hgv

end Families

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {v : (x : M) → TangentSpace I x} {T₀ : ℝ}

/-- A local flow-box shift spans in parameter and time throughout a neighbourhood of the
chosen time and base point, at parameter zero. -/
private theorem exists_eventually_surjective_mfderiv_flowOf_add
    (hv : CMDiff 1 (T% v)) {B : Set M} (hvB : ContMDiffOn I I.tangent ∞ (T% v) B)
    (hB : B ∈ 𝓝 p) (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∀ᶠ z in 𝓝 (T₀, p), Surjective (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ)) I
        (fun q ↦ flowOf (fun x ↦ v x + W x q.1) q.2 z.2) (0, z.1)) := by
  obtain ⟨W, hW, hK, -, D, hD, hDrange⟩ :=
    exists_hasMFDerivAt_flowOf_add_range_sup_span_eq_top hv hvB hB hT₀ hP hmin hN
  let V : E → (x : M) → TangentSpace I x := fun w x ↦ v x + W x w
  have hV0 : V 0 = v := by ext x; simp [V]
  have hVs := hv.add_clm_apply_param (W := W) (fun w ↦ (hW w).of_le (by simp))
  have hP' : (T₀, p) ∈ flowDomain (V 0) := by rwa [hV0]
  have hs := (surjective_mfderiv_flowOf_param_iff (V := V) hVs hP' hD).2 (by rwa [hV0])
  refine ⟨W, hW, hK, ?_⟩
  have hc : ContinuousAt (fun z : ℝ × M ↦ ((0 : E), z)) (T₀, p) :=
    continuousAt_const.prodMk continuousAt_id
  exact (hc.eventually (eventually_surjective_mfderiv_flowOf_param hVs hP' hs)).mono
    fun _ h ↦ h.2

/-- **Generic flow-box shifts at one point.** Assume `v` is `C¹` and smooth near `p`.
If the trajectory of `p` is defined through `T₀ > 0` without an earlier positive return, there
is a linear family of smooth shifts supported in a compact subset of any prescribed neighbourhood
of `p`. In a neighbourhood of `(0, T₀, p)` the perturbed trajectories are defined and, for almost
every parameter, every return is nondegenerate on every transverse section. -/
theorem exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hv : CMDiff 1 (T% v)) {B : Set M} (hvB : ContMDiffOn I I.tangent ∞ (T% v) B)
    (hB : B ∈ 𝓝 p) (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ U ∈ 𝓝 ((0 : E), T₀, p), (∀ q ∈ U, q.2 ∈ flowDomain (fun y ↦ v y + W y q.1)) ∧
        ∀ᵐ w ∂μ, ∀ t x, (w, t, x) ∈ U → flowOf (fun y ↦ v y + W y w) t x = x →
        ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (v x + W x w) ≠ 0 →
          ¬(returnDerivative (fun y ↦ v y + W y w) g t x).HasEigenvalue 1 := by
  obtain ⟨W, hW, hK, hs⟩ :=
    exists_eventually_surjective_mfderiv_flowOf_add hv hvB hB hT₀ hP hmin hN
  refine ⟨W, hW, hK, ?_⟩
  exact exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_surjective_mfderiv
    (V := fun w x ↦ v x + W x w) (hv.add_clm_apply_param (fun w ↦ (hW w).of_le (by simp)))
    μ (by simpa using hP) hs.self_of_nhds

/-- The parameters giving nondegenerate returns near `(T₀, p)` are dense in `E`. -/
theorem exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add
    (hv : CMDiff 1 (T% v)) {B : Set M} (hvB : ContMDiffOn I I.tangent ∞ (T% v) B)
    (hB : B ∈ 𝓝 p) (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → E →L[ℝ] TangentSpace I x,
      (∀ w : E, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ U ∈ 𝓝 ((0 : E), T₀, p), (∀ q ∈ U, q.2 ∈ flowDomain (fun y ↦ v y + W y q.1)) ∧
        Dense {w : E | ∀ t x, (w, t, x) ∈ U → flowOf (fun y ↦ v y + W y w) t x = x →
        ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (v x + W x w) ≠ 0 →
          ¬(returnDerivative (fun y ↦ v y + W y w) g t x).HasEigenvalue 1} := by
  borelize E
  obtain ⟨W, hW, hK, U, hU, hdom, hae⟩ :=
    exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add Measure.addHaar hv hvB hB
      hT₀ hP hmin hN
  exact ⟨W, hW, hK, U, hU, hdom, Measure.dense_of_ae hae⟩

/-- A compact family of trajectories admits a single finite sum of flow-box shifts spanning
at each trajectory. Each block of parameters controls a neighbourhood of one centre. -/
private theorem exists_forall_surjective_mfderiv_flowOf_add
    (hv : CMDiff 1 (T% v)) {B : Set M} (hvB : ContMDiffOn I I.tangent ∞ (T% v) B)
    {S : Set (ℝ × M)} (hS : IsCompact S)
    (hSv : ∀ z ∈ S, 0 < z.1 ∧ z ∈ flowDomain v ∧ ∀ t ∈ Ioo 0 z.1, flowOf v t z.2 ≠ z.2)
    (hB : B ∈ 𝓝ˢ (Prod.snd '' S)) {N : Set M} (hN : N ∈ 𝓝ˢ (Prod.snd '' S)) :
    ∃ (n : ℕ) (W : (x : M) → (Fin n → E) →L[ℝ] TangentSpace I x),
      (∀ w, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∀ z ∈ S, Surjective (mfderiv (𝓘(ℝ, Fin n → E).prod 𝓘(ℝ)) I
        (fun q ↦ flowOf (fun x ↦ v x + W x q.1) q.2 z.2) (0, z.1)) := by
  choose! W₀ hW₀ hK₀ hO₀ using fun z (hz : z ∈ S) ↦
    exists_eventually_surjective_mfderiv_flowOf_add hv hvB
      (mem_nhdsSet_iff_forall.1 hB _ (mem_image_of_mem Prod.snd hz))
      (hSv z hz).1 (hSv z hz).2.1 (hSv z hz).2.2
      (mem_nhdsSet_iff_forall.1 hN _ (mem_image_of_mem Prod.snd hz))
  -- Finitely many of these neighbourhoods cover `S`; enumerate their centres as `σ i`.
  obtain ⟨t, htS, hcover⟩ := hS.elim_nhds_subcover _ hO₀
  set n := t.card
  set σ : Fin n → ℝ × M := fun i ↦ t.equivFin.symm i
  have hσS (i : Fin n) : σ i ∈ S := htS _ (t.equivFin.symm i).property
  -- The sum of these families, indexed by `Fin n → E`.
  set W : (x : M) → (Fin n → E) →L[ℝ] TangentSpace I x :=
    fun x ↦ ∑ i, (W₀ (σ i) x).comp (ContinuousLinearMap.proj i)
  have hWapply (x : M) (w : Fin n → E) : W x w = ∑ i, W₀ (σ i) x (w i) := by
    simp [W]
  have hW (w : Fin n → E) : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M)) := by
    simp_rw [hWapply]
    exact ContMDiff.sum_section fun i _ ↦ hW₀ _ (hσS i) (w i)
  refine ⟨n, W, hW, ?_, fun z hz ↦ ?_⟩
  · choose K hKN hKc hK using fun i ↦ hK₀ _ (hσS i)
    refine ⟨⋃ i, K i, iUnion_subset hKN, isCompact_iUnion hKc, fun x hx ↦ ?_⟩
    simp only [mem_iUnion, not_exists] at hx
    simp [W, hK _ x (hx _)]
  set V : (Fin n → E) → (x : M) → TangentSpace I x := fun w y ↦ v y + W y w
  have hV0 : V 0 = v := by ext y; simp [V]
  obtain ⟨z', hz't, hzz'⟩ := mem_iUnion₂.1 (hcover hz)
  set i := t.equivFin ⟨z', hz't⟩
  have hs : Surjective (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ)) I
      (fun q ↦ flowOf (fun x ↦ v x + W₀ (σ i) x q.1) q.2 z.2) (0, z.1)) := by
    rw [show σ i = z' by simp [σ, i]]
    exact hzz'
  -- Restricted to the `i`-th block of parameters, the sum is the `i`-th family.
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ E) i
  have hVi (u : E) : V (L u) = fun y ↦ v y + W₀ (σ i) y u := by
    funext y
    dsimp only [L]
    simp only [V, hWapply]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  refine surjective_mfderiv_flowOf_param_of_comp (V := V)
    (hv.add_clm_apply_param (fun w ↦ (hW w).of_le (by simp)))
    L (by rw [hV0]; exact (hSv z hz).2.1) ?_
  have heq : (fun q : E × ℝ ↦ flowOf (V (L q.1)) q.2 z.2) =
      fun q ↦ flowOf (fun x ↦ v x + W₀ (σ i) x q.1) q.2 z.2 := by
    funext q
    rw [hVi]
  rwa [heq]

/-- **Generic flow-box shifts for a compact family.** Let `S` be a compact set of pairs
`(T, x)` with `T > 0`, where each trajectory is defined through `T` without an earlier positive
return. Assume `v` is `C¹` and smooth near the initial points. A finite sum of smooth shifts
supported in a compact subset of any prescribed neighbourhood of these points gives a family
defined near `{0} × S` with all nearby returns nondegenerate for almost every parameter.
This holds for every additive Haar measure. -/
theorem exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact
    [MeasurableSpace E] [BorelSpace E]
    (hv : CMDiff 1 (T% v)) {B : Set M} (hvB : ContMDiffOn I I.tangent ∞ (T% v) B)
    {S : Set (ℝ × M)} (hS : IsCompact S)
    (hSv : ∀ z ∈ S, 0 < z.1 ∧ z ∈ flowDomain v ∧ ∀ t ∈ Ioo 0 z.1, flowOf v t z.2 ≠ z.2)
    (hB : B ∈ 𝓝ˢ (Prod.snd '' S)) {N : Set M} (hN : N ∈ 𝓝ˢ (Prod.snd '' S)) :
    ∃ (n : ℕ) (W : (x : M) → (Fin n → E) →L[ℝ] TangentSpace I x),
      (∀ w, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ U ∈ 𝓝ˢ ({(0 : Fin n → E)} ×ˢ S), (∀ q ∈ U, q.2 ∈ flowDomain (fun y ↦ v y + W y q.1)) ∧
        ∀ (μ : Measure (Fin n → E)) [μ.IsAddHaarMeasure], ∀ᵐ w ∂μ, ∀ t x, (w, t, x) ∈ U →
          flowOf (fun y ↦ v y + W y w) t x = x →
          ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (v x + W x w) ≠ 0 →
            ¬(returnDerivative (fun y ↦ v y + W y w) g t x).HasEigenvalue 1 := by
  obtain ⟨n, W, hW, hWK, hs⟩ := exists_forall_surjective_mfderiv_flowOf_add hv hvB hS hSv hB hN
  let V : (Fin n → E) → (x : M) → TangentSpace I x := fun w y ↦ v y + W y w
  have hV0 : V 0 = v := by ext y; simp [V]
  let μ₀ : Measure (Fin n → E) := Measure.addHaar
  choose! U hUn hUdom hUae using fun z (hz : z ∈ S) ↦
    exists_ae_not_hasEigenvalue_returnDerivative_flowOf_of_surjective_mfderiv (V := V)
      (hv.add_clm_apply_param (fun w ↦ (hW w).of_le (by simp))) μ₀
      (by rw [hV0]; exact (hSv z hz).2.1) (hs z hz)
  -- Finitely many of these neighbourhoods cover `{0} × S`.
  obtain ⟨t, htS, htU⟩ := (isCompact_singleton.prod hS).elim_nhds_subcover_nhdsSet
    (U := fun a ↦ U a.2) fun a ha ↦ by
      obtain ⟨h0, hz⟩ := mem_prod.1 ha
      rw [show a = (0, a.2) from Prod.ext h0 rfl]
      exact hUn _ hz
  refine ⟨n, W, hW, hWK, ⋃ a ∈ t, U a.2, htU, ?_, fun μ _ ↦ ?_⟩
  · intro q hq
    obtain ⟨a, ha, hqa⟩ := mem_iUnion₂.1 hq
    exact hUdom _ (htS a ha).2 q hqa
  have hae₀ := (eventually_all_finset t).2 fun a ha ↦ hUae _ (htS a ha).2
  -- Every additive Haar measure has the null sets of `μ₀`.
  filter_upwards [(Measure.absolutelyContinuous_isAddHaarMeasure μ μ₀).ae_le hae₀]
    with w hw t x hU' hfx g hg hgv
  obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.1 hU'
  exact hw a ha t x hwa hfx g hg hgv

/-- The parameters giving nondegenerate returns near a compact family are dense. -/
theorem exists_dense_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact
    (hv : CMDiff 1 (T% v)) {B : Set M} (hvB : ContMDiffOn I I.tangent ∞ (T% v) B)
    {S : Set (ℝ × M)} (hS : IsCompact S)
    (hSv : ∀ z ∈ S, 0 < z.1 ∧ z ∈ flowDomain v ∧ ∀ t ∈ Ioo 0 z.1, flowOf v t z.2 ≠ z.2)
    (hB : B ∈ 𝓝ˢ (Prod.snd '' S)) {N : Set M} (hN : N ∈ 𝓝ˢ (Prod.snd '' S)) :
    ∃ (n : ℕ) (W : (x : M) → (Fin n → E) →L[ℝ] TangentSpace I x),
      (∀ w, ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x w⟩ : TangentBundle I M))) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧
      ∃ U ∈ 𝓝ˢ ({(0 : Fin n → E)} ×ˢ S), (∀ q ∈ U, q.2 ∈ flowDomain (fun y ↦ v y + W y q.1)) ∧
        Dense {w : Fin n → E | ∀ t x, (w, t, x) ∈ U →
          flowOf (fun y ↦ v y + W y w) t x = x →
          ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x → mvfderiv I g x (v x + W x w) ≠ 0 →
            ¬(returnDerivative (fun y ↦ v y + W y w) g t x).HasEigenvalue 1} := by
  borelize E
  obtain ⟨n, W, hW, hK, U, hU, hdom, hae⟩ :=
    exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact hv hvB hS hSv hB hN
  exact ⟨n, W, hW, hK, U, hU, hdom, Measure.dense_of_ae (hae Measure.addHaar)⟩

end TauCeti
