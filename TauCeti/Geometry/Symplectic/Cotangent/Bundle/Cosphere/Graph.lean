/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.Symplectization
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain
public import TauCeti.Geometry.Symplectic.Liouville.Graph.ContactForm
public import TauCeti.Geometry.Symplectic.Liouville.Graph.Level
public import TauCeti.Geometry.Symplectic.Liouville.Graph.Region

/-!
# Liouville graphs over the unit cosphere bundle

Let `M` be a Riemannian manifold without boundary, with cotangent bundle `T*M`, canonical symplectic
form `ω = -dλ` and unit codisc and cosphere bundles `D*M = {‖p‖ ≤ 1}` and `S*M = {‖p‖ = 1}`. The
radial field `Z = p ∂_p` is the Liouville field of the primitive `-λ`, its flow is the fibre
dilation `ψ_t(p) = eᵗ p`, and for compact `M` the cotangent bundle is the completion of the
Liouville domain `D*M` (`TauCeti.CotangentBundle.isLiouvilleCompletion_codiscBundle`), with radial
coordinate `r = ‖p‖` on its cylindrical end
(`TauCeti.CotangentBundle.liouvilleRadialCoordinate_codiscBundle`). This file makes the graph
construction behind Corollary E of Barraud–Damian–Humilière–Oancea explicit on `S*M`.

For a function `f > 0` on `S*M`, the Liouville graph `j_f(s) = ψ_{log f(s)}(s)`
(`TauCeti.liouvilleGraph`) moves a unit covector `s` along its ray to the covector `f(s) s`
(`TauCeti.CotangentBundle.liouvilleGraph_vectorBundleEulerField_cosphereBundle`). Its image is the
hypersurface `{p ≠ 0 | ‖p‖ = f(p / ‖p‖)}`, the level `1`
(`TauCeti.CotangentBundle.setOf_cosphereGraphFunction_eq_one`) of the function

`K(p) = ‖p‖ / f(p / ‖p‖)`

(`TauCeti.CotangentBundle.cosphereGraphFunction`, set to `0` on the zero section), which is
positively homogeneous of degree one in the fibres
(`TauCeti.CotangentBundle.cosphereGraphFunction_mk_smul`). For smooth `f` without zeros `K` is
smooth off the zero section, its differential sends `Z` to `K`, and every nonzero value of `K` is
regular (`TauCeti.CotangentBundle.isRegularValue_cosphereGraphFunction`). For `f > 1` the region
bounded by the graph is the sublevel set `{K < 1}`, which contains `D*M`
(`TauCeti.CotangentBundle.cosphereGraphFunction_lt_one_iff`), and outside `D*M` the function `K` is
the general defining function `r / f` of the graph
(`TauCeti.CotangentBundle.liouvilleGraphFunction_codiscBundle`).

The graph pulls `-λ` back to the contact form `f · (-λ|S*M)`
(`TauCeti.mpullback_liouvilleGraph_apply`), and the Hamiltonian vector field of `K` has a
`T`-periodic orbit on its level `1` exactly when this contact form has a `T`-periodic Reeb orbit
(`TauCeti.CotangentBundle.exists_periodic_hamiltonianVectorField_cosphereGraphFunction_iff`). These
hypersurfaces are in general not cosphere bundles: the graph of `f` is the cosphere bundle of some
radius `c` exactly when `f` is the constant `c`
(`TauCeti.CotangentBundle.range_liouvilleGraph_vectorBundleEulerField_cosphereBundle_eq_iff`). So
the contact-type step from almost existence to existence, applied to the cosphere bundles, the
levels of the kinetic energy, only reaches the constant multiples of `-λ|S*M`. The graphs of all
smooth `f > 1` reach every contact form `β` on `S*M` defining the contact structure of `-λ|S*M`,
with either coorientation: a contractible closed characteristic on a suitable graph `{K = 1}` gives
a closed Reeb orbit of `β` contractible in `T*M`
(`exists_one_lt_forall_exists_isMIntegralCurve_reebVectorField_cosphereBundle` in
`TauCeti.CotangentBundle`). For instance `λ|S*M = -(-λ|S*M)` defines the same contact structure, and
after rescaling by `-2` it is reached through `f = 2`, whose graph is the cosphere bundle of radius
`2`.

## Main definitions

* `TauCeti.CotangentBundle.cosphereGraphFunction f`: the function `p ↦ ‖p‖ / f(p / ‖p‖)`.

## Main results

* `TauCeti.CotangentBundle.liouvilleGraph_vectorBundleEulerField_cosphereBundle`: the Liouville
  graph over `S*M` is `s ↦ f(s) s`.
* `TauCeti.CotangentBundle.cosphereGraphFunction_eq_one_iff`: the graph is the level `K = 1`.
* `TauCeti.CotangentBundle.range_liouvilleGraph_vectorBundleEulerField_cosphereBundle_eq_iff`: the
  graph is a cosphere bundle only for constant `f`.
* `TauCeti.CotangentBundle.cosphereGraphFunction_lt_one_iff`: the region bounded by the graph is
  `{K < 1}`, which contains `D*M`.
* `TauCeti.CotangentBundle.contMDiffAt_cosphereGraphFunction`,
  `TauCeti.CotangentBundle.isRegularValue_cosphereGraphFunction`: `K` is smooth off the zero
  section and its nonzero values are regular.
* `TauCeti.CotangentBundle.liouvilleGraphFunction_codiscBundle`: outside `D*M`, `K` is the
  defining function `r / f` of the graph.
* `TauCeti.CotangentBundle.exists_periodic_hamiltonianVectorField_cosphereGraphFunction_iff`: the
  level `{K = 1}` carries a `T`-periodic Hamiltonian orbit exactly when `f · (-λ|S*M)` has a
  `T`-periodic Reeb orbit.
* `exists_one_lt_forall_exists_isMIntegralCurve_reebVectorField_cosphereBundle` in
  `TauCeti.CotangentBundle`: every contact form defining the contact structure of `S*M` is reached
  through a graph.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Corollary E and its proof.
* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Section 4.2 (closed characteristics on hypersurfaces of contact type from almost existence).
-/

public section

open Bundle Function Module Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

namespace CotangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : cosphereBundle I M → ℝ} {z : CotangentBundle I M}

/-! ### The fibrewise homogeneous defining function -/

open scoped Classical in
variable (f) in
/-- The **defining function of the graph of `f` over the unit cosphere bundle**,
`K(z) = ‖z‖ / f(z / ‖z‖)` for a covector `z ≠ 0`, and `0` on the zero section. It is positively
homogeneous of degree one in the fibres (`TauCeti.CotangentBundle.cosphereGraphFunction_mk_smul`),
and for `f > 0` its level `1` is the hypersurface `{z ≠ 0 | ‖z‖ = f(z / ‖z‖)}` obtained by moving
each unit covector `s` to the radius `f(s)` of its ray
(`TauCeti.CotangentBundle.cosphereGraphFunction_eq_one_iff`). Unlike the general defining function
`r / f` of a Liouville graph (`TauCeti.liouvilleGraphFunction`), which it equals outside the unit
codisc bundle (`TauCeti.CotangentBundle.liouvilleGraphFunction_codiscBundle`), it is given by one
formula on all of `T*M`. -/
noncomputable def cosphereGraphFunction (z : CotangentBundle I M) : ℝ :=
  if hz : z.snd = 0 then 0 else ‖z.snd‖ / f ⟨normalize z, normalize_mem_cosphereBundle hz⟩

/-- On the zero section the defining function is `0`. -/
theorem cosphereGraphFunction_of_snd_eq_zero (hz : z.snd = 0) : cosphereGraphFunction f z = 0 :=
  dite_eq_left hz

/-- At a covector `z ≠ 0` the defining function is `‖z‖ / f(z / ‖z‖)`. -/
theorem cosphereGraphFunction_of_snd_ne_zero (hz : z.snd ≠ 0) :
    cosphereGraphFunction f z = ‖z.snd‖ / f ⟨normalize z, normalize_mem_cosphereBundle hz⟩ :=
  dite_eq_right hz

/-- On a unit covector `s` the defining function is `1 / f(s)`. -/
@[simp]
theorem cosphereGraphFunction_coe (s : cosphereBundle I M) :
    cosphereGraphFunction f s = (f s)⁻¹ := by
  have hs : (⟨normalize s.val, normalize_mem_cosphereBundle (snd_ne_zero_of_mem_cosphereBundle
      s.property)⟩ : cosphereBundle I M) = s :=
    Subtype.ext (normalize_eq_self_of_norm_eq_one s.property)
  rw [cosphereGraphFunction_of_snd_ne_zero (snd_ne_zero_of_mem_cosphereBundle s.property), hs,
    mem_cosphereBundle.1 s.property, one_div]

/-- **The defining function is homogeneous of degree one in the fibres**: `K(c z) = c K(z)` for
`c ≥ 0`. -/
theorem cosphereGraphFunction_mk_smul {c : ℝ} (hc : 0 ≤ c) (z : CotangentBundle I M) :
    cosphereGraphFunction f (⟨z.proj, c • z.snd⟩ : CotangentBundle I M) =
      c * cosphereGraphFunction f z := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [cosphereGraphFunction_of_snd_eq_zero (zero_smul ℝ z.snd), zero_mul]
  by_cases hz : z.snd = 0
  · rw [cosphereGraphFunction_of_snd_eq_zero hz, cosphereGraphFunction_of_snd_eq_zero
      (show c • z.snd = 0 by rw [hz, smul_zero]), mul_zero]
  have hcz : c • z.snd ≠ 0 := smul_ne_zero hc.ne' hz
  have hs : (⟨normalize (⟨z.proj, c • z.snd⟩ : CotangentBundle I M),
      normalize_mem_cosphereBundle hcz⟩ : cosphereBundle I M) =
      ⟨normalize z, normalize_mem_cosphereBundle hz⟩ :=
    Subtype.ext (normalize_mk_smul_of_pos z hc)
  rw [cosphereGraphFunction_of_snd_ne_zero hz, cosphereGraphFunction_of_snd_ne_zero hcz, hs]
  simp only [norm_smul_snd c z, Real.norm_of_nonneg hc.le, mul_div_assoc]

/-! ### The graph over the unit cosphere bundle and its region -/

section Graph

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- **The Liouville graph over the unit cosphere bundle moves each unit covector along its ray.**
For the radial field `p ∂_p`, whose flow is `ψ_t(z) = eᵗ z`, the Liouville graph of `f` sends a
unit covector `s` with `f(s) > 0` to the covector `f(s) s`. -/
theorem liouvilleGraph_vectorBundleEulerField_cosphereBundle {s : cosphereBundle I M}
    (hs : 0 < f s) :
    liouvilleGraph (vectorBundleEulerField I) (Subtype.val : cosphereBundle I M → _) f s =
      ⟨s.val.proj, f s • s.val.snd⟩ := by
  rw [liouvilleGraph_apply, flowOf_vectorBundleEulerField, Real.exp_log hs]

/-- The Liouville graph of `f` over the unit cosphere bundle sends a unit covector `s` with
`f(s) > 0` to a covector of norm `f(s)`. -/
theorem norm_snd_liouvilleGraph_vectorBundleEulerField_cosphereBundle {s : cosphereBundle I M}
    (hs : 0 < f s) :
    ‖(liouvilleGraph (vectorBundleEulerField I) (Subtype.val : cosphereBundle I M → _) f s).snd‖ =
      f s := by
  rw [liouvilleGraph_vectorBundleEulerField_cosphereBundle hs]
  exact (norm_smul_snd (f s) s.val).trans
    (by rw [mem_cosphereBundle.1 s.property, mul_one, Real.norm_of_nonneg hs.le])

/-- On the Liouville graph of `f` over the unit cosphere bundle, at a point where `f > 0`, the
defining function takes the value `1`. -/
theorem cosphereGraphFunction_liouvilleGraph {s : cosphereBundle I M} (hs : 0 < f s) :
    cosphereGraphFunction f
      (liouvilleGraph (vectorBundleEulerField I) (Subtype.val : cosphereBundle I M → _) f s) =
        1 := by
  rw [liouvilleGraph_vectorBundleEulerField_cosphereBundle hs, cosphereGraphFunction_mk_smul hs.le,
    cosphereGraphFunction_coe, mul_inv_cancel₀ hs.ne']

/-- **The Liouville graph over the unit cosphere bundle is the level `1` of its defining
function.** For `f > 0`, a covector `z` lies on the Liouville graph of `f` exactly when
`K(z) = ‖z‖ / f(z / ‖z‖) = 1`, that is when `z ≠ 0` and `‖z‖ = f(z / ‖z‖)`. -/
theorem cosphereGraphFunction_eq_one_iff (hf : ∀ s, 0 < f s) :
    cosphereGraphFunction f z = 1 ↔
      z ∈ range (liouvilleGraph (vectorBundleEulerField I)
        (Subtype.val : cosphereBundle I M → _) f) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hz : z.snd ≠ 0 := fun hz ↦ by
      rw [cosphereGraphFunction_of_snd_eq_zero hz] at h
      exact zero_ne_one h
    set s : cosphereBundle I M := ⟨normalize z, normalize_mem_cosphereBundle hz⟩
    rw [cosphereGraphFunction_of_snd_ne_zero hz, div_eq_one_iff_eq (hf s).ne'] at h
    refine ⟨s, ?_⟩
    rw [liouvilleGraph_vectorBundleEulerField_cosphereBundle (hf s), ← h]
    exact mk_norm_smul_normalize z
  · rintro ⟨s, rfl⟩
    exact cosphereGraphFunction_liouvilleGraph (hf s)

/-- The level `1` of the defining function is the Liouville graph over the unit cosphere bundle,
as a set. -/
theorem setOf_cosphereGraphFunction_eq_one (hf : ∀ s, 0 < f s) :
    {z | cosphereGraphFunction f z = 1} =
      range (liouvilleGraph (vectorBundleEulerField I)
        (Subtype.val : cosphereBundle I M → _) f) :=
  Set.ext fun _ ↦ cosphereGraphFunction_eq_one_iff hf

/-- **Only constant functions have a cosphere bundle as their Liouville graph.** For `f > 0` and
`c > 0`, the Liouville graph of `f` over the unit cosphere bundle is the cosphere bundle
`{‖z‖ = c}` of radius `c` exactly when `f` is the constant `c`. The cosphere bundles of all radii
are the images of the unit one under the Liouville flow, so a graph of a function that is not
constant is a hypersurface of contact type which is not obtained from `S*M` by that flow. -/
theorem range_liouvilleGraph_vectorBundleEulerField_cosphereBundle_eq_iff (hf : ∀ s, 0 < f s)
    {c : ℝ} (hc : 0 < c) :
    range (liouvilleGraph (vectorBundleEulerField I) (Subtype.val : cosphereBundle I M → _) f) =
      {z | ‖z.snd‖ = c} ↔ ∀ s, f s = c := by
  refine ⟨fun h s ↦ ?_, fun h ↦ Set.ext fun z ↦ ⟨?_, fun (hz : ‖z.snd‖ = c) ↦ ?_⟩⟩
  · have hs : ‖(liouvilleGraph (vectorBundleEulerField I) Subtype.val f s).snd‖ = c :=
      (h ▸ mem_range_self s :
        liouvilleGraph (vectorBundleEulerField I) Subtype.val f s ∈ {z | ‖z.snd‖ = c})
    rwa [norm_snd_liouvilleGraph_vectorBundleEulerField_cosphereBundle (hf s)] at hs
  · rintro ⟨s, rfl⟩
    exact (norm_snd_liouvilleGraph_vectorBundleEulerField_cosphereBundle (hf s)).trans (h s)
  · have hz0 : z.snd ≠ 0 := (norm_pos_iff (a := z.snd)).1 (hz ▸ hc)
    refine ⟨⟨normalize z, normalize_mem_cosphereBundle hz0⟩, ?_⟩
    rw [liouvilleGraph_vectorBundleEulerField_cosphereBundle (hf _), h, ← hz]
    exact mk_norm_smul_normalize z

/-- **The region bounded by the Liouville graph is the sublevel set `K < 1`.** For `f > 1`, the
region bounded by the Liouville graph of `f` over the unit codisc bundle `D*M`, that is `D*M`
together with the covectors `eᵗ s` with `s ∈ S*M` and `t < log f(s)`, is the set of covectors with
`K(z) < 1`: the zero section together with the covectors with `‖z‖ < f(z / ‖z‖)`. -/
theorem cosphereGraphFunction_lt_one_iff (hf : ∀ s, 1 < f s) :
    cosphereGraphFunction f z < 1 ↔
      z ∈ liouvilleGraphRegion (vectorBundleEulerField I) (codiscBundle I M)
        (Subtype.val : cosphereBundle I M → _) f := by
  rw [mem_liouvilleGraphRegion, mem_codiscBundle]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hz : z.snd = 0
    · exact Or.inl (by rw [hz, (ContinuousLinearMap.opNorm_zero_iff _).2 rfl]; exact zero_le_one)
    rcases le_or_gt ‖z.snd‖ 1 with h1 | h1
    · exact Or.inl h1
    set s : cosphereBundle I M := ⟨normalize z, normalize_mem_cosphereBundle hz⟩
    have hzpos : 0 < ‖z.snd‖ := one_pos.trans h1
    rw [cosphereGraphFunction_of_snd_ne_zero hz, div_lt_one (one_pos.trans (hf s))] at h
    refine Or.inr ⟨Real.log ‖z.snd‖, s, Real.log_lt_log hzpos h, ?_⟩
    rw [flowOf_vectorBundleEulerField, Real.exp_log hzpos]
    exact mk_norm_smul_normalize z
  · rintro (h | ⟨t, s, ht, rfl⟩)
    · by_cases hz : z.snd = 0
      · rw [cosphereGraphFunction_of_snd_eq_zero hz]
        exact zero_lt_one
      rw [cosphereGraphFunction_of_snd_ne_zero hz, div_lt_one (one_pos.trans (hf _))]
      exact h.trans_lt (hf _)
    · have hfs : 0 < f s := one_pos.trans (hf s)
      rw [flowOf_vectorBundleEulerField, cosphereGraphFunction_mk_smul (Real.exp_pos t).le,
        cosphereGraphFunction_coe, ← div_eq_mul_inv, div_lt_one hfs]
      exact (Real.lt_log_iff_exp_lt hfs).1 ht

/-- For `f > 1`, the sublevel set `K < 1` contains the unit codisc bundle. -/
theorem codiscBundle_subset_setOf_cosphereGraphFunction_lt_one (hf : ∀ s, 1 < f s) :
    codiscBundle I M ⊆ {z | cosphereGraphFunction f z < 1} :=
  fun _ hz ↦ (cosphereGraphFunction_lt_one_iff hf).2 (subset_liouvilleGraphRegion hz)

end Graph

/-! ### Smoothness and regular values -/

section Smooth

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **The defining function is smooth off the zero section**, for a smooth `f` without zeros. -/
theorem contMDiffAt_cosphereGraphFunction
    (hf : ContMDiff 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) 𝓘(ℝ) ∞ f)
    (hf₀ : ∀ s, f s ≠ 0) (hz : z.snd ≠ 0) :
    ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ (cosphereGraphFunction f) z := by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hval : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (Subtype.val : punctured I M → CotangentBundle I M) :=
    contMDiff_subtypeVal
  have hq (q : punctured I M) : q.val.snd ≠ 0 := mem_punctured.1 q.property
  -- On the punctured bundle the defining function is `‖q‖ * f(q / ‖q‖)⁻¹`.
  have heq : (fun q : punctured I M ↦ cosphereGraphFunction f q.val) = fun q ↦
      ‖q.val.snd‖ * (f ⟨normalize q.val, normalize_mem_cosphereBundle (hq q)⟩)⁻¹ :=
    funext fun q ↦ by rw [cosphereGraphFunction_of_snd_ne_zero (hq q), div_eq_mul_inv]
  have hK : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞
      (fun q : punctured I M ↦ cosphereGraphFunction f q.val) := by
    rw [heq]
    exact fun q ↦ ((contMDiffAt_norm_snd (n := ∞) (hq q)).comp q (hval q)).mul
      (((hf.comp (contMDiff_normalize_cosphereBundle hval hq)) q).inv₀ (hf₀ _))
  exact contMDiffAt_subtype_iff.1 (hK ⟨z, mem_punctured.2 hz⟩)

/-- **The defining function along the radial field.** At a covector `z ≠ 0` the differential of
`K` sends the radial field `p ∂_p` to `K(z)`, since `K` is homogeneous of degree one in the
fibres. -/
theorem mfderiv_cosphereGraphFunction_vectorBundleEulerField
    (hf : ContMDiff 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) 𝓘(ℝ) ∞ f)
    (hf₀ : ∀ s, f s ≠ 0) (hz : z.snd ≠ 0) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) (cosphereGraphFunction f) z
      (vectorBundleEulerField I z) = cosphereGraphFunction f z := by
  have hK : MDifferentiableAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) (cosphereGraphFunction f) z :=
    (contMDiffAt_cosphereGraphFunction hf hf₀ hz).mdifferentiableAt (by simp)
  -- Near `t = 1`, the defining function along the ray is `t ↦ t * K(z)`.
  have hray : HasDerivAt (cosphereGraphFunction f ∘
      fun t : ℝ ↦ (⟨z.proj, t • z.snd⟩ : CotangentBundle I M)) (cosphereGraphFunction f z) 1 := by
    refine (hasDerivAt_mul_const (cosphereGraphFunction f z)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds one_pos] with t ht
    exact cosphereGraphFunction_mk_smul ht.le z
  rw [mfderiv_vectorBundleEulerField hK, hray.hasFDerivAt.hasMFDerivAt.mfderiv]
  -- `toSpanSingleton ℝ v` sends `1` to `1 • v`, read in the tangent spaces of `ℝ`.
  exact one_smul ℝ _

/-- **Covectors other than zero are regular points of the defining function**, for a smooth `f`
without zeros: its differential sends the radial field to `K(z) = ‖z‖ / f(z / ‖z‖) ≠ 0`. -/
theorem isRegularPoint_cosphereGraphFunction
    (hf : ContMDiff 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) 𝓘(ℝ) ∞ f)
    (hf₀ : ∀ s, f s ≠ 0) (hz : z.snd ≠ 0) :
    IsRegularPoint (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) (cosphereGraphFunction f) z := by
  have hK : cosphereGraphFunction f z ≠ 0 := by
    rw [cosphereGraphFunction_of_snd_ne_zero hz]
    exact div_ne_zero ((norm_ne_zero_iff (a := z.snd)).2 hz) (hf₀ _)
  rw [isRegularPoint_iff]
  intro y
  refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) (cosphereGraphFunction f z) y /
    cosphereGraphFunction f z) • vectorBundleEulerField I z, ?_⟩
  rw [map_smul, mfderiv_cosphereGraphFunction_vectorBundleEulerField hf hf₀ hz]
  exact div_mul_cancel₀ _ hK

/-- **Every nonzero value is a regular value of the defining function**, for a smooth `f` without
zeros; in particular its level `1`, the Liouville graph of `f > 0`, is a regular level. -/
theorem isRegularValue_cosphereGraphFunction
    (hf : ContMDiff 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) 𝓘(ℝ) ∞ f)
    (hf₀ : ∀ s, f s ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) (cosphereGraphFunction f) c := by
  rw [isRegularValue_iff]
  rintro z rfl
  exact isRegularPoint_cosphereGraphFunction hf hf₀ fun hz ↦
    hc (cosphereGraphFunction_of_snd_eq_zero hz)

/-- The Liouville graph over the unit cosphere bundle of a smooth function without zeros is
smooth. -/
theorem contMDiff_liouvilleGraph_vectorBundleEulerField_cosphereBundle [T2Space M]
    (hf : ContMDiff 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) 𝓘(ℝ) ∞ f)
    (hf₀ : ∀ s, f s ≠ 0) :
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (liouvilleGraph (vectorBundleEulerField I) (Subtype.val : cosphereBundle I M → _) f) :=
  contMDiff_liouvilleGraph le_top contMDiff_vectorBundleEulerField
    isCompleteVectorField_vectorBundleEulerField isSmoothEmbedding_coe_cosphereBundle.contMDiff hf
    hf₀

end Smooth

/-! ### The cotangent bundle as the completion of the unit codisc bundle -/

section Completion

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable [CompactSpace M] [T2Space M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
  [T2Space M] in
/-- The radial field is the Liouville field of the primitive `-λ` of `ω`, in the form of the
hypotheses of the Liouville-graph results. -/
private theorem interior_vectorBundleEulerField_symplecticForm :
    RoughForm.interior (vectorBundleEulerField I) (symplecticForm I M).val =
      (-liouvilleForm I M).val := by
  rw [NegMemClass.coe_neg, symplecticForm_interior_vectorBundleEulerField]

/-- **The defining function of a Liouville graph over `S*M` is `K`.** Outside the unit codisc
bundle, the defining function `r / f` of the Liouville graph of `f` over the unit cosphere bundle,
with `r` the radial coordinate of the completion `T*M`, is `K(z) = ‖z‖ / f(z / ‖z‖)`. -/
theorem liouvilleGraphFunction_codiscBundle [Nonempty (cosphereBundle I M)]
    (hz : z ∉ codiscBundle I M) :
    liouvilleGraphFunction (vectorBundleEulerField I) (codiscBundle I M)
      (Subtype.val : cosphereBundle I M → _) f z = cosphereGraphFunction f z := by
  rw [mem_codiscBundle, not_le] at hz
  have hzpos : 0 < ‖z.snd‖ := zero_lt_one.trans hz
  have hz0 : z.snd ≠ 0 := (norm_pos_iff (a := z.snd)).1 hzpos
  have hF := (isLiouvilleCompletion_codiscBundle (I := I) (M := M)).liouvilleGraphFunction_flowOf
    (f := f)
    interior_vectorBundleEulerField_symplecticForm
    (fun s : cosphereBundle I M ↦ by rw [frontier_codiscBundle]; exact s.property)
    Subtype.val_injective
    (Real.log_pos hz) ⟨normalize z, normalize_mem_cosphereBundle hz0⟩
  rw [flowOf_vectorBundleEulerField, Real.exp_log hzpos, mk_norm_smul_normalize] at hF
  rw [hF, cosphereGraphFunction_of_snd_ne_zero hz0]

omit [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]
  [T2Space M] in
/-- When the unit cosphere bundle is not empty, it has one dimension less than the cotangent
bundle. -/
private theorem finrank_add_one_of_nonempty [Nonempty (cosphereBundle I M)] :
    finrank ℝ (Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) + 1 = finrank ℝ (E × (E →L[ℝ] ℝ)) := by
  obtain ⟨z⟩ := ‹Nonempty (cosphereBundle I M)›
  -- A unit covector exists, so the dimension of `T*M` is positive.
  have : Nontrivial (E →L[ℝ] ℝ) := ⟨⟨z.val.snd, 0, snd_ne_zero_of_mem_cosphereBundle z.property⟩⟩
  rw [finrank_fin_fun]
  exact Nat.sub_add_cancel finrank_pos

omit [CompactSpace M] [T2Space M] in
/-- The unit cosphere bundle is the boundary of the unit codisc bundle, as the range of its
inclusion. -/
private theorem range_coe_cosphereBundle :
    range (Subtype.val : cosphereBundle I M → CotangentBundle I M) =
      frontier (codiscBundle I M) := by
  rw [Subtype.range_coe, frontier_codiscBundle]

/-- **Closed Reeb orbits of `f · (-λ|S*M)` and closed characteristics of `K = 1`.** Let `f > 1` be
smooth on the unit cosphere bundle. The Hamiltonian vector field of `K(z) = ‖z‖ / f(z / ‖z‖)` has
a `T`-periodic orbit on the level `K = 1` exactly when the Reeb vector field of the contact form
`j^*(-λ) = f · (-λ|S*M)` has a `T`-periodic orbit, where `j` is the Liouville graph of `f`
(`TauCeti.mpullback_liouvilleGraph_apply`). -/
theorem exists_periodic_hamiltonianVectorField_cosphereGraphFunction_iff
    [Nonempty (cosphereBundle I M)]
    (hf : ContMDiff 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) 𝓘(ℝ) ∞ f)
    (hf₁ : ∀ s, 1 < f s) {T : ℝ} :
    (∃ δ : ℝ → CotangentBundle I M,
        IsMIntegralCurve δ ((symplecticForm I M).hamiltonianVectorField (cosphereGraphFunction f)) ∧
          Periodic δ T ∧ ∀ τ, cosphereGraphFunction f (δ τ) = 1) ↔
      ∃ γ : ℝ → cosphereBundle I M, IsMIntegralCurve γ (SmoothForm.mpullback
        (liouvilleGraph (vectorBundleEulerField I) (Subtype.val : cosphereBundle I M → _) f)
        (contMDiff_liouvilleGraph_vectorBundleEulerField_cosphereBundle hf
          fun s ↦ (one_pos.trans (hf₁ s)).ne') (-liouvilleForm I M)).reebVectorField ∧
        Periodic γ T := by
  have h := isLiouvilleCompletion_codiscBundle (I := I) (M := M)
  rw [← h.exists_periodic_hamiltonianVectorField_liouvilleGraphFunction_iff
    interior_vectorBundleEulerField_symplecticForm isSmoothEmbedding_coe_cosphereBundle.contMDiff
    (isSmoothEmbedding_coe_cosphereBundle.isImmersion.mfderiv_injective (by simp))
    Subtype.val_injective range_coe_cosphereBundle (finrank_add_one_of_nonempty (I := I) (M := M))
    hf hf₁]
  -- Outside `D*M`, an open set containing both levels `1`, the two defining functions agree, and
  -- so do their Hamiltonian vector fields.
  have hloc (x : CotangentBundle I M) (hx : x ∉ codiscBundle I M) :
      liouvilleGraphFunction (vectorBundleEulerField I) (codiscBundle I M)
        (Subtype.val : cosphereBundle I M → _) f =ᶠ[nhds x] cosphereGraphFunction f :=
    Filter.eventually_of_mem (isClosed_codiscBundle.isOpen_compl.mem_nhds hx)
      fun y hy ↦ liouvilleGraphFunction_codiscBundle hy
  have hK (x : CotangentBundle I M) (hx : cosphereGraphFunction f x = 1) :
      x ∉ codiscBundle I M := fun hxW ↦
    (codiscBundle_subset_setOf_cosphereGraphFunction_lt_one hf₁ hxW).ne hx
  have hF (x : CotangentBundle I M)
      (hx : liouvilleGraphFunction (vectorBundleEulerField I) (codiscBundle I M)
        (Subtype.val : cosphereBundle I M → _) f x = 1) : x ∉ codiscBundle I M := fun hxW ↦
    (h.liouvilleGraphFunction_lt_one_of_mem interior_vectorBundleEulerField_symplecticForm hf₁
      hxW).ne hx
  refine ⟨fun ⟨δ, hδ, hper, hlev⟩ ↦ ⟨δ, ?_, hper, fun τ ↦ ?_⟩,
    fun ⟨δ, hδ, hper, hlev⟩ ↦ ⟨δ, ?_, hper, fun τ ↦ ?_⟩⟩
  · exact (isMIntegralCurve_congr_vectorField fun τ ↦
      (hloc _ (hK _ (hlev τ))).hamiltonianVectorField_eq _).2 hδ
  · rw [liouvilleGraphFunction_codiscBundle (hK _ (hlev τ)), hlev τ]
  · exact (isMIntegralCurve_congr_vectorField fun τ ↦
      (hloc _ (hF _ (hlev τ))).hamiltonianVectorField_eq _).1 hδ
  · rw [← liouvilleGraphFunction_codiscBundle (hF _ (hlev τ)), hlev τ]

/-- **Corollary E of Barraud–Damian–Humilière–Oancea on the unit cosphere bundle, from the
closed characteristics of the graphs.** Let `M` be a compact Riemannian manifold without boundary
and `β` a contact form on its unit cosphere bundle with the contact distribution of `-λ|S*M`, with
either coorientation. Then there is a smooth `f > 1` on `S*M` with the following property: if the
hypersurface `{z | ‖z‖ = f(z / ‖z‖)}`, the level `1` of `K(z) = ‖z‖ / f(z / ‖z‖)`, is the regular
level `K'⁻¹(c)` of a `C²` function `K'` and carries a closed characteristic contractible in some
set, then `β` has a closed Reeb orbit `γ` whose loop in `S*M`, run at another speed, is
contractible in `T*M`.

The contact-type step reaches only the constant multiples of `-λ|S*M`, whose graphs are the
cosphere bundles of other radii
(`TauCeti.CotangentBundle.range_liouvilleGraph_vectorBundleEulerField_cosphereBundle_eq_iff`);
the graphs of functions that are not constant reach every other contact form defining the same
contact structure. -/
theorem exists_one_lt_forall_exists_isMIntegralCurve_reebVectorField_cosphereBundle
    {β : SmoothForm 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) (cosphereBundle I M) ℝ 1}
    (hβ : β.IsContactForm)
    (hker : β.kerDistribution = (SmoothForm.mpullback (Subtype.val : cosphereBundle I M → _)
      isSmoothEmbedding_coe_cosphereBundle.contMDiff (-liouvilleForm I M)).kerDistribution) :
    ∃ f : cosphereBundle I M → ℝ,
      ContMDiff 𝓘(ℝ, Fin (finrank ℝ (E × (E →L[ℝ] ℝ)) - 1) → ℝ) 𝓘(ℝ) ∞ f ∧ (∀ s, 1 < f s) ∧
      ∀ {K : CotangentBundle I M → ℝ} {c : ℝ} {V : Set (CotangentBundle I M)},
        ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) 2 K →
        IsRegularValue (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) K c →
        {z | K z = c} = {z | cosphereGraphFunction f z = 1} →
        (symplecticForm I M).HasContractibleClosedCharacteristic V K c →
        ∃ γ : ℝ → cosphereBundle I M, IsMIntegralCurve γ β.reebVectorField ∧
          (∃ τ, τ ≠ 0 ∧ Periodic γ τ) ∧ ∃ (T : ℝ) (ψ : ℝ ≃ₜ ℝ), 0 < T ∧
            ∃ g : C(AddCircle T, CotangentBundle I M), g.Nullhomotopic ∧
              ∀ t : ℝ, g t = (γ (ψ t) : CotangentBundle I M) := by
  rcases isEmpty_or_nonempty (cosphereBundle I M) with hS | hS
  · -- Without unit covectors the level `K = 1` is empty, so it carries no closed characteristic.
    refine ⟨fun _ ↦ 2, contMDiff_const, fun _ ↦ one_lt_two, fun _ _ hlevel hV ↦ ?_⟩
    obtain ⟨-, δ, -, -, -, -, hδ, -⟩ := SmoothTwoForm.hasContractibleClosedCharacteristic_iff.1 hV
    have h1 : δ 0 ∈ {z | cosphereGraphFunction (fun _ ↦ (2 : ℝ)) z = 1} := hlevel ▸ hδ 0
    obtain ⟨s, -⟩ := (cosphereGraphFunction_eq_one_iff fun _ ↦ two_pos).1 h1
    exact isEmptyElim s
  obtain ⟨f, hf, hf₁, hE⟩ :=
    isLiouvilleDomain_codiscBundle.exists_one_lt_forall_exists_isMIntegralCurve_reebVectorField
      interior_vectorBundleEulerField_symplecticForm isCompleteVectorField_vectorBundleEulerField
      isSmoothEmbedding_coe_cosphereBundle.contMDiff Subtype.val_injective
      (isSmoothEmbedding_coe_cosphereBundle.isImmersion.mfderiv_injective (by simp))
      (fun s ↦ by rw [frontier_codiscBundle]; exact s.property)
      (finrank_add_one_of_nonempty (I := I) (M := M)) hβ hker
  refine ⟨f, hf, hf₁, fun hK hreg hlevel hV ↦ hE hK hreg ?_ hV⟩
  rw [hlevel, setOf_cosphereGraphFunction_eq_one fun s ↦ one_pos.trans (hf₁ s)]

end Completion

end CotangentBundle

end TauCeti
