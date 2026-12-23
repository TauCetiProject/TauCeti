/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Flow.Out
public import TauCeti.Geometry.Symplectic.Liouville.Scaling
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Symplectic.Hamiltonian.AlmostExistence
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reeb.Basic
public import TauCeti.Geometry.Symplectic.Liouville.ContactType
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Symplectic.Hamiltonian.Reeb.ClosedCharacteristic

/-!
# Graphs over the boundary of a Liouville domain

Let `Z` be a smooth complete vector field on a manifold `M`, the Liouville field of a one-form `α`,
`ι_Z dα = α`, with flow `φ`, and let `ι : S → M` be a smooth map, typically the inclusion of the
boundary `Σ` of a Liouville domain `W`. For a smooth positive function `f` on `S`, the
**Liouville graph** of `f` (`TauCeti.liouvilleGraph`) is the map

`j_f : S → M`,  `j_f(s) = φ_{log f(s)}(ι s)`,

which pushes each point of `ι` along its Liouville trajectory to the radius `r = f(s)` of the
symplectization `((0, ∞) × Σ, d(r α|_Σ))`, the coordinate `r` being `eᵗ` for the time `t` of the
flow. Since the flow rescales the primitive and the primitive vanishes on its Liouville field, the
graph pulls `α` back to `f` times its restriction to `ι`
(`TauCeti.mpullback_liouvilleGraph_apply`):

`j_f^* α = f ι^* α`.

So every contact form `f ι^* α` defining the same cooriented contact structure as `ι^* α` is the
restriction of the single ambient primitive `α` to the graph `j_f`. This is the graph
construction of Barraud, Damian, Humilière and Oancea in their proof of Corollary E, which turns
a closed Reeb orbit of `f ι^* α` into a closed characteristic of the hypersurface `j_f(S)`.

The graph keeps the transversality of the Liouville field: if `ι` is an immersion and `Z` is
transverse to it, then `j_f` is an immersion (`TauCeti.injective_mfderiv_liouvilleGraph`) and `Z`
is transverse to it (`TauCeti.isTransverseAlong_liouvilleGraph`). Indeed the differential of
`j_f` at `s` is `w ↦ dφₜ(d(log f)(w) Z + dι(w))`, and `dφₜ` carries `Z` to `Z`. For the boundary
of a Liouville domain `W`, along which `Z` points outwards, transversality along `ι` is automatic
(`TauCeti.IsLiouvilleDomain.isTransverseAlong`), and the graph is of restricted contact type with
the same primitive and the same Liouville field
(`TauCeti.IsLiouvilleDomain.isRestrictedContactType_liouvilleGraph`); in codimension one the
restriction of the primitive to the graph is a contact form
(`TauCeti.IsLiouvilleDomain.isContactForm_mpullback_liouvilleGraph`). For `f > 1` it lies
outside `W` (`TauCeti.IsLiouvilleDomain.liouvilleGraph_notMem`). It is injective when `ι` is
(`TauCeti.IsLiouvilleDomain.injective_liouvilleGraph`), hence a closed embedding when `S` is
compact (`TauCeti.IsLiouvilleDomain.isClosedEmbedding_liouvilleGraph`). On a completion of `W`,
the graph over a boundary point `ι s` with `f s ≥ 1` lies on the level `f s` of the radial
coordinate (`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_liouvilleGraph`). Moving `f`
linearly to the constant `1` deforms the graph back to `ι` through the graphs of the functions
`(1 - τ) f + τ` (`TauCeti.liouvilleGraphHomotopy`).

Closed characteristics of the graph come from closed Reeb orbits of `f ι^* α`. Let `S` be compact,
of one dimension less than `M`, let `ι` be an injective immersion into the boundary of `W`, and let
the graph be a regular level `K⁻¹(c)`. If this level carries a closed characteristic, contractible
in some set, then the contact form `j_f^* α = f ι^* α` has a closed Reeb orbit `γ` whose loop
`ι ∘ γ` on `Σ`, run at another speed, is contractible in `M`; see
`IsLiouvilleDomain.exists_isMIntegralCurve_reebVectorField_of_hasContractibleClosedCharacteristic`.
This is how Corollary E brings a closed characteristic of the hypersurface `Σ_α = j_f(S)` back to
a closed Reeb orbit of the contact form `f ι^* α` on `Σ`, contractible in the ambient manifold.

## Main definitions

* `TauCeti.liouvilleGraph Z ι f`: the map `s ↦ φ_{log f(s)}(ι s)`.
* `TauCeti.liouvilleGraphHomotopy`: the homotopy from `j_f` to `ι` through the graphs of the
  functions `(1 - τ) f + τ`.

Completeness of the field in the introduction is convenient for describing the geometry.
For the homotopy, regularity and differential formulas on Banach models, it suffices that
the flow through `ι s` exists at time `log f(s)` for each `s`. The injectivity result also
covers undefined times, when the flow returns its starting point.

## Main results

* `TauCeti.mfderiv_liouvilleGraph_apply`: the differential `w ↦ dφₜ(d(log f)(w) Z + dι(w))`.
* `TauCeti.mpullback_liouvilleGraph_apply`: `j_f^* α = f ι^* α`.
* `TauCeti.injective_mfderiv_liouvilleGraph`, `TauCeti.isTransverseAlong_liouvilleGraph`: the
  graph of an immersion transverse to `Z` is an immersion transverse to `Z`.
* `TauCeti.IsLiouvilleDomain.isRestrictedContactType_liouvilleGraph`: a graph over the boundary of
  a Liouville domain is of restricted contact type.
* `TauCeti.IsLiouvilleDomain.isContactForm_mpullback_liouvilleGraph`: in codimension one,
  the primitive restricts to a contact form on a graph over the boundary.
* `TauCeti.IsLiouvilleDomain.liouvilleGraph_notMem`,
  `TauCeti.IsLiouvilleDomain.injective_liouvilleGraph`,
  `TauCeti.IsLiouvilleDomain.isClosedEmbedding_liouvilleGraph`: the graph is injective for any `f`
  over an injective boundary map. For `f > 1` it lies outside the domain wherever defined.
  For continuous nowhere zero `f`, a compact embedded boundary gives a closed embedding if
  the flow exists up to each graph time.
* `TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_liouvilleGraph`: on a completion, for a
  boundary point `ι s` and `f s ≥ 1`, the radial coordinate of `j_f(s)` is `f(s)`.
* `IsLiouvilleDomain.exists_isMIntegralCurve_reebVectorField_of_hasContractibleClosedCharacteristic`
  in `TauCeti`: a contractible closed characteristic of a graph which is a regular level comes
  from a closed Reeb orbit `γ` of `f ι^* α` whose loop `ι ∘ γ` is contractible in `M`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Corollary E and its proof (the graph of a
  contact form in the symplectization of a hypersurface of restricted contact type).
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x} {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {ι : S → M} {f : S → ℝ}

variable (Z ι f) in
/-- The **Liouville graph** of a function `f` over a map `ι : S → M`: the point `ι s` flowed along
the vector field `Z` for the time `log f(s)`. For the Liouville field of a primitive `α` and
positive `f`, it pulls `α` back to `f ι^* α` (`TauCeti.mpullback_liouvilleGraph_apply`). -/
noncomputable def liouvilleGraph (s : S) : M :=
  flowOf Z (Real.log (f s)) (ι s)

@[simp]
theorem liouvilleGraph_apply (s : S) : liouvilleGraph Z ι f s = flowOf Z (Real.log (f s)) (ι s) :=
  (rfl)

/-- The Liouville graph as a function: `s ↦ φ_{log f(s)}(ι s)`. -/
theorem liouvilleGraph_def : liouvilleGraph Z ι f = fun s ↦ flowOf Z (Real.log (f s)) (ι s) :=
  funext liouvilleGraph_apply

/-- The Liouville graph of the constant function `1` is the map itself. -/
@[simp]
theorem liouvilleGraph_one : liouvilleGraph Z ι (fun _ ↦ 1) = ι :=
  funext fun s ↦ by simp

section Domain

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}
  {W : Set M}

namespace IsLiouvilleDomain

omit [T2Space M] in
/-- **A graph over the boundary of a Liouville domain lies outside the domain.** If `ι s` is not an
interior point of the Liouville domain `W` and `f s > 1`, then the Liouville graph of `f` at `s`,
the point `ι s` flowed for the positive time `log f(s)`, is outside `W` if defined. -/
theorem liouvilleGraph_notMem (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {s : S}
    (hp : (Real.log (f s), ι s) ∈ flowDomain Z) (hιW : ι s ∉ interior W) (hfs : 1 < f s) :
    liouvilleGraph Z ι f s ∉ W :=
  h.flowOf_notMem hZ hιW (Real.log_pos hfs) hp

/-- **A graph over the boundary of a Liouville domain is injective** when the boundary map
`ι` is injective. This includes undefined graph times, when the flow fixes the starting point. -/
theorem injective_liouvilleGraph (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hι : Injective ι)
    (hιW : ∀ s, ι s ∈ frontier W) : Injective (liouvilleGraph Z ι f) := by
  intro s s' he
  simp only [liouvilleGraph_apply] at he
  have step {a b : S} (ha : (Real.log (f a), ι a) ∈ flowDomain Z)
      (hab : flowOf Z (Real.log (f a)) (ι a) = flowOf Z (Real.log (f b)) (ι b)) : a = b := by
    obtain ⟨t, ht, heq⟩ : ∃ t, (t, ι b) ∈ flowDomain Z ∧
        flowOf Z (Real.log (f a)) (ι a) = flowOf Z t (ι b) := by
      by_cases hb : (Real.log (f b), ι b) ∈ flowDomain Z
      · exact ⟨_, hb, hab⟩
      -- The endpoint can flow back to the start, so time zero is defined there.
      rw [flowOf_of_notMem hb] at hab
      exact ⟨0, hab ▸ mem_flowDomain_zero_of_mem (neg_mem_flowDomain_flowOf ha),
        hab.trans (flowOf_zero Z _).symm⟩
    exact hι (congrArg Prod.fst (h.injOn_flowOf hZ
      (x₁ := (ι a, Real.log (f a))) (x₂ := (ι b, t)) ⟨hιW a, ha⟩ ⟨hιW b, ht⟩ heq))
  by_cases hs : (Real.log (f s), ι s) ∈ flowDomain Z
  · exact step hs he
  by_cases hs' : (Real.log (f s'), ι s') ∈ flowDomain Z
  · exact (step hs' he.symm).symm
  rw [flowOf_of_notMem hs, flowOf_of_notMem hs'] at he
  exact hι he

end IsLiouvilleDomain

/-- **A graph over the boundary lies on the level `f` of the radial coordinate.** On a completion of
the Liouville domain `W`, the radial coordinate of the Liouville graph of `f` at a boundary point
`ι s` is `f s`, as soon as `f s ≥ 1`. -/
theorem IsLiouvilleCompletion.liouvilleRadialCoordinate_liouvilleGraph [FiniteDimensional ℝ E]
    [I.Boundaryless] (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {s : S} (hιW : ι s ∈ frontier W) (hfs : 1 ≤ f s) :
    liouvilleRadialCoordinate Z W (liouvilleGraph Z ι f s) = f s := by
  rw [liouvilleGraph_apply, h.liouvilleRadialCoordinate_flowOf hZ hιW (Real.log_nonneg hfs),
    Real.exp_log (zero_lt_one.trans_le hfs)]

end Domain

variable [TopologicalSpace S] [ChartedSpace H' S]

variable [I.Boundaryless] [T2Space M]

section Flow

variable [IsManifold I 1 M] (hZ : ContMDiff I I.tangent 1 (T% Z))
include hZ

/-- The Liouville graph of a continuous nowhere vanishing function over a continuous map is
continuous if the trajectories are defined up to the prescribed times. -/
theorem continuous_liouvilleGraph [CompleteSpace E] (hι : Continuous ι) (hf : Continuous f)
    (hf₀ : ∀ s, f s ≠ 0) (hdom : ∀ s, (Real.log (f s), ι s) ∈ flowDomain Z) :
    Continuous (liouvilleGraph Z ι f) := by
  rw [liouvilleGraph_def]
  exact (contMDiffOn_flowOf le_rfl hZ).continuousOn.comp_continuous
    ((hf.log hf₀).prodMk hι) hdom

variable [CompleteSpace E] (hdom : ∀ s, (Real.log (f s), ι s) ∈ flowDomain Z)

/-- **The radial homotopy.** For a continuous positive function `f`, the Liouville graphs of the
functions `(1 - τ) f + τ`, `τ ∈ [0, 1]`, form a homotopy from the Liouville graph of `f` to the map
`ι` itself, the graph of the constant `1`. Composed with a loop of `S`, it joins the loop of the
graph to the loop of `ι` along the trajectories of `Z`. Only the flow up to each graph point
is needed, since the logarithm of the interpolated radius lies between zero and `log f(s)`. -/
noncomputable def liouvilleGraphHomotopy (hι : Continuous ι) (hf : Continuous f)
    (hf₀ : ∀ s, 0 < f s) :
    ContinuousMap.Homotopy ⟨liouvilleGraph Z ι f,
      continuous_liouvilleGraph hZ hι hf (fun s ↦ (hf₀ s).ne') hdom⟩
      ⟨ι, hι⟩ where
  toFun := liouvilleGraph Z (ι ∘ Prod.snd) fun p : unitInterval × S ↦ (1 - (p.1 : ℝ)) * f p.2 + p.1
  continuous_toFun := by
    have hpos (p : unitInterval × S) : 0 < (1 - (p.1 : ℝ)) * f p.2 + p.1 := by
      nlinarith [unitInterval.nonneg p.1, hf₀ p.2,
        mul_nonneg (sub_nonneg.2 (unitInterval.le_one p.1)) (hf₀ p.2).le]
    refine continuous_liouvilleGraph hZ (hι.comp continuous_snd) (by fun_prop)
      (fun p ↦ (hpos p).ne') fun p ↦ uIcc_subset_setOf_mem_flowDomain (hdom p.2) ?_
    rw [← Real.log_one, ← Real.image_log_uIcc one_pos (hf₀ p.2)]
    refine ⟨_, ?_, rfl⟩
    rw [uIcc_comm, ← segment_eq_uIcc]
    simpa only [AffineMap.lineMap_apply_module, smul_eq_mul, mul_one] using
      lineMap_mem_segment ℝ (f p.2) 1 p.1.property
  map_zero_left s := by simp
  map_one_left s := by simp

@[simp]
theorem liouvilleGraphHomotopy_apply (hι : Continuous ι) (hf : Continuous f) (hf₀ : ∀ s, 0 < f s)
    (p : unitInterval × S) :
    liouvilleGraphHomotopy hZ hdom hι hf hf₀ p =
      liouvilleGraph Z ι (fun s ↦ (1 - (p.1 : ℝ)) * f s + p.1) p.2 :=
  (rfl)

/-- **The differential of the Liouville graph.** At a point `s` where `ι` and `f` are
differentiable and `f s ≠ 0`, it sends `w` to `dφₜ(d(log f)(w) Z + dι(w))`, where
`t = log f(s)`, provided `ι s` stays in the flow domain up to time `t`. -/
theorem mfderiv_liouvilleGraph_apply {s : S} (hp : (Real.log (f s), ι s) ∈ flowDomain Z)
    (hι : MDifferentiableAt J I ι s) (hf : MDifferentiableAt J 𝓘(ℝ) f s) (hf₀ : f s ≠ 0)
    (w : TangentSpace J s) :
    mfderiv J I (liouvilleGraph Z ι f) s w =
      mfderiv I I (flowOf Z (Real.log (f s))) (ι s)
        (mvfderiv J (fun s ↦ Real.log (f s)) s w • Z (ι s) + mfderiv J I ι s w) := by
  have hτ : MDifferentiableAt J 𝓘(ℝ) (fun s ↦ Real.log (f s)) s :=
    (Real.differentiableAt_log hf₀).comp_mdifferentiableAt hf
  rw [liouvilleGraph_def, mfderiv_flowOf_comp_prodMk_apply hZ hτ hι hp w,
    map_add, map_smul, mfderiv_flowOf_apply_self hZ hp]

/-- **The graph of an immersion is an immersion.** Suppose `ι` is transverse to `Z` at `s`, where
`ι` has injective differential, `f` is differentiable and `f s ≠ 0`. In the flow domain the
graph of `f` over `ι` has injective differential at `s`. -/
theorem injective_mfderiv_liouvilleGraph {s : S} (hp : (Real.log (f s), ι s) ∈ flowDomain Z)
    (hι : MDifferentiableAt J I ι s)
    (hf : MDifferentiableAt J 𝓘(ℝ) f s) (hf₀ : f s ≠ 0) (hιs : Injective (mfderiv J I ι s))
    (hZι : Z (ι s) ∉ (mfderiv J I ι s).range) :
    Injective (mfderiv J I (liouvilleGraph Z ι f) s) := by
  intro w w' he
  rw [mfderiv_liouvilleGraph_apply hZ hp hι hf hf₀,
    mfderiv_liouvilleGraph_apply hZ hp hι hf hf₀] at he
  let L := mvfderiv J (fun s ↦ Real.log (f s)) s
  exact congrArg Prod.snd ((injective_smul_add_mfderiv_iff_notMem_range (Z := Z) hιs).2 hZι
    (a₁ := (L w, w)) (a₂ := (L w', w')) ((bijective_mfderiv_flowOf hZ hp).1 he))

include hdom in
/-- **The graph keeps transversality.** If `ι` is a differentiable immersion transverse to `Z`,
then `Z` is transverse to the Liouville graph of every differentiable nowhere vanishing function
over `ι` whose graph times lie in the flow domain. -/
theorem isTransverseAlong_liouvilleGraph (hι : MDifferentiable J I ι)
    (hf : MDifferentiable J 𝓘(ℝ) f) (hf₀ : ∀ s, f s ≠ 0)
    (hιs : ∀ s, Injective (mfderiv J I ι s)) (hZι : IsTransverseAlong J Z ι) :
    IsTransverseAlong J Z (liouvilleGraph Z ι f) := by
  refine isTransverseAlong_iff.2 fun s ⟨w, hw⟩ ↦ ?_
  rw [ContinuousLinearMap.coe_coe] at hw
  set t := Real.log (f s)
  set a := mvfderiv J (fun s ↦ Real.log (f s)) s w
  -- `Z` at the graph point is the image of `Z (ι s)` under `dφₜ`.
  have hZt : Z (liouvilleGraph Z ι f s) = mfderiv I I (flowOf Z t) (ι s) (Z (ι s)) :=
    (mfderiv_flowOf_apply_self hZ (hdom s)).symm
  rw [mfderiv_liouvilleGraph_apply hZ (hdom s) (hι s) (hf s) (hf₀ s), hZt] at hw
  have h : (a - 1) • Z (ι s) + mfderiv J I ι s w = 0 := by
    refine (bijective_mfderiv_flowOf hZ (hdom s)).1 ?_
    rw [liouvilleGraph_apply] at hw
    simpa [sub_smul, sub_add_eq_add_sub, map_sub, a] using
      sub_eq_zero.2 hw
  obtain ⟨ha, hw0⟩ := hZι.eq_zero_of_smul_add_eq_zero (hιs s) h
  subst hw0
  rw [show a = 0 from map_zero _, zero_sub] at ha
  exact absurd ha (by norm_num)

end Flow

variable [FiniteDimensional ℝ E] in
/-- **The graph restricts the primitive to `f` times its restriction.** If `Z` is the Liouville
field of a differentiable one-form `α`, `ι_Z dα = α`, then the Liouville graph
`s ↦ φ_{log f(s)}(ι s)` pulls `α` back to `f ι^* α` at every point `s` where `ι` and `f` are
differentiable, `f s > 0` and `ι s` stays in the flow domain up to time `log f(s)`: the flow
rescales the primitive by `e^{log f} = f`, and the primitive vanishes on its Liouville field. For a
smooth form `α`, apply it to `α.val` with `α.mdifferentiable`. -/
theorem mpullback_liouvilleGraph_apply [IsManifold I 2 M] (hZ : ContMDiff I I.tangent 1 (T% Z))
    {α : RoughForm I M ℝ 1} {σ : RoughForm I M ℝ 2}
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)))
    (hdα : mextDeriv α = σ) (hZα : σ.interior Z = α) {s : S}
    (hp : (Real.log (f s), ι s) ∈ flowDomain Z) (hι : MDifferentiableAt J I ι s)
    (hf : MDifferentiableAt J 𝓘(ℝ) f s) (hfs : 0 < f s) :
    mpullback J I (liouvilleGraph Z ι f) α s = f s • mpullback J I ι α s := by
  -- The flow rescales the primitive: `(φₜ^* α)_x = eᵗ α_x`.
  have hscale := mpullback_flowOf_apply_eq_exp_smul_of_interior_eq hZ hα hdα hZα hp
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, funext fun i ↦ by fin_cases i; rfl⟩
  have hs := congrArg (fun β ↦ β ![mvfderiv J (fun s ↦ Real.log (f s)) s w • Z (ι s) +
    mfderiv J I ι s w]) hscale
  simp only [mpullback_apply, _root_.smul_apply, smul_eq_mul,
    Matrix.cons_val_fin_one, ← Matrix.vec_single_eq_const] at hs ⊢
  -- Differentiate the graph, then use that `α` is linear and vanishes on `Z`.
  rw [mfderiv_liouvilleGraph_apply hZ hp hι hf hfs.ne', liouvilleGraph_apply, hs]
  simp [Real.exp_log hfs, ContinuousAlternatingMap.vecCons_add,
    ContinuousAlternatingMap.vecCons_smul, RoughForm.apply_eq_zero_of_interior_eq hZα]

/-- The Liouville graph of a `C^n` nowhere vanishing function over a `C^n` map, for a
`C^n` field `Z` and `1 ≤ n`, is `C^n` when all graph times lie in the flow domain. -/
theorem contMDiff_liouvilleGraph [CompleteSpace E] {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I 1 M] [IsManifold I n M]
    (hZ : ContMDiff I I.tangent n (T% Z)) (hdom : ∀ s, (Real.log (f s), ι s) ∈ flowDomain Z)
    (hι : ContMDiff J I n ι)
    (hf : ContMDiff J 𝓘(ℝ) n f) (hf₀ : ∀ s, f s ≠ 0) :
    ContMDiff J I n (liouvilleGraph Z ι f) := fun s ↦
  contMDiffAt_flowOf_comp hn hZ ((hf.log hf₀).contMDiffAt) hι.contMDiffAt (hdom s)

namespace IsLiouvilleDomain

variable [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}

variable [CompleteSpace E] in
/-- **A graph over the boundary of a Liouville domain is of restricted contact type.** Let `ι` be a
differentiable immersion into the frontier of a Liouville domain `W` whose Liouville field `Z` is
defined up to the graph times of a differentiable nowhere vanishing function `f`. Its graph over
`ι` is of restricted contact type, with the same primitive `α` and the same Liouville field `Z`.
For positive `f` its restriction of `α` is `f ι^* α` (`TauCeti.mpullback_liouvilleGraph_apply`). -/
theorem isRestrictedContactType_liouvilleGraph (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val)
    (hdom : ∀ s, (Real.log (f s), ι s) ∈ flowDomain Z)
    (hι : MDifferentiable J I ι) (hιs : ∀ s, Injective (mfderiv J I ι s))
    (hιW : ∀ s, ι s ∈ frontier W) (hf : MDifferentiable J 𝓘(ℝ) f) (hf₀ : ∀ s, f s ≠ 0) :
    IsRestrictedContactType J ω.val α.val (liouvilleGraph Z ι f) :=
  isRestrictedContactType_iff.2 ⟨h.mextDeriv_eq, Z, h.contMDiff_of_interior_eq hZ, hZ,
    isTransverseAlong_liouvilleGraph ((h.contMDiff_of_interior_eq hZ).of_le (by simp))
      hdom hι hf hf₀ hιs (h.isTransverseAlong hZ hι hιW)⟩

/-- **A graph over the boundary of a Liouville domain is a contact hypersurface.** Let `ι` be a
smooth immersion into the frontier of a Liouville domain `W`, from a manifold of one dimension
less. For smooth nowhere vanishing `f` whose graph times are all defined, the restriction `j^* α`
of the primitive to the Liouville graph `j` of `f` over `ι` is a contact form. For positive
`f` it is `f ι^* α` (`TauCeti.mpullback_liouvilleGraph_apply`). -/
theorem isContactForm_mpullback_liouvilleGraph [IsManifold J 2 S]
    (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hdom : ∀ s, (Real.log (f s), ι s) ∈ flowDomain Z)
    (hι : ContMDiff J I (⊤ : ℕ∞) ι) (hιW : ∀ s, ι s ∈ frontier W)
    (hιs : ∀ s, Injective (mfderiv J I ι s))
    (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E) (hf : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f)
    (hf₀ : ∀ s, f s ≠ 0) :
    (SmoothForm.mpullback (liouvilleGraph Z ι f)
      (have : FiniteDimensional ℝ E := .of_finrank_eq_succ hdim.symm
       contMDiff_liouvilleGraph le_top (h.contMDiff_of_interior_eq hZ) hdom hι hf hf₀)
      α).IsContactForm := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ hdim.symm
  have hZs := h.contMDiff_of_interior_eq hZ
  exact (h.isRestrictedContactType_liouvilleGraph hZ hdom
    (hι.mdifferentiable (by simp)) hιs hιW
    (hf.mdifferentiable (by simp)) hf₀).isContactType.isContactForm_mpullback h.isNondegenerate _
    (fun s ↦ injective_mfderiv_liouvilleGraph (hZs.of_le (by simp)) (hdom s)
      ((hι s).mdifferentiableAt (by simp)) ((hf s).mdifferentiableAt (by simp)) (hf₀ s) (hιs s)
      (isTransverseAlong_iff.mp (h.isTransverseAlong hZ (hι.mdifferentiable (by simp)) hιW) s)) hdim

variable [CompleteSpace E] in
/-- **A graph over a compact boundary is a closed embedding.** If `S` is compact and `ι` is an
injective continuous map into the frontier of a Liouville domain whose Liouville field `Z` is
defined up to the graph times of a continuous nowhere vanishing function `f`, then the graph over
`ι` is a closed embedding of `S` into `M`. -/
theorem isClosedEmbedding_liouvilleGraph [CompactSpace S] (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hdom : ∀ s, (Real.log (f s), ι s) ∈ flowDomain Z)
    (hι : Continuous ι)
    (hιi : Injective ι) (hιW : ∀ s, ι s ∈ frontier W) (hf : Continuous f) (hf₀ : ∀ s, f s ≠ 0) :
    Topology.IsClosedEmbedding (liouvilleGraph Z ι f) :=
  (continuous_liouvilleGraph ((h.contMDiff_of_interior_eq hZ).of_le (by simp)) hι hf hf₀
    hdom).isClosedEmbedding
      (h.injective_liouvilleGraph hZ hιi hιW)

/-! ### Closed characteristics of a graph and closed Reeb orbits -/

section ClosedCharacteristic

variable [CompactSpace S]

/-- A contractible map into a set, with values on a Liouville graph over a compact boundary, lifts
through the graph to a map into `S` whose composite with `ι` is contractible in `M`: the radial
homotopy joins the two composites. -/
private theorem exists_nullhomotopic_of_forall_mem_range_liouvilleGraph [CompleteSpace E]
    (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hdom : ∀ s, (Real.log (f s), ι s) ∈ flowDomain Z)
    (hι : Continuous ι) (hιi : Injective ι)
    (hιW : ∀ s, ι s ∈ frontier W) (hf : Continuous f) (hf₀ : ∀ s, 0 < f s) {X : Type*}
    [TopologicalSpace X] {V : Set M} (g : C(X, V)) (hg : g.Nullhomotopic)
    (hgj : ∀ x, (g x : M) ∈ range (liouvilleGraph Z ι f)) :
    ∃ ℓ : C(X, S), (∀ x, liouvilleGraph Z ι f (ℓ x) = g x) ∧
      (ContinuousMap.comp ⟨ι, hι⟩ ℓ).Nullhomotopic := by
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := (h.contMDiff_of_interior_eq hZ).of_le (by simp)
  choose ℓ hℓ using hgj
  have hℓc : Continuous ℓ :=
    (h.isClosedEmbedding_liouvilleGraph hZ hdom hι hιi hιW hf fun s ↦ (hf₀ s).ne').isInducing
      |>.continuous_iff.2 <| (continuous_subtypeVal.comp g.continuous).congr fun x ↦ (hℓ x).symm
  obtain ⟨y, hy⟩ := hg.comp_right ⟨Subtype.val, continuous_subtypeVal⟩
  refine ⟨⟨ℓ, hℓc⟩, hℓ, y, (ContinuousMap.Homotopic.symm ⟨(liouvilleGraphHomotopy hZ1
    hdom hι hf hf₀).compContinuousMap ⟨ℓ, hℓc⟩⟩).trans ?_⟩
  convert hy using 1
  ext x
  exact hℓ x

variable [BoundarylessManifold J S] [IsManifold J (⊤ : ℕ∞) S]

/-- **Closed characteristics of a Liouville graph come from contractible closed Reeb orbits.**
Let `ι` be a smooth injective immersion of a compact manifold `S`, of one dimension less than `M`,
into the frontier of a Liouville domain `W`. Assume that all graph times are defined. Let `f > 0` be
smooth, and let the Liouville graph `j_f` of `f` over `ι` be the regular level `K⁻¹(c)` of a `C²`
function `K`. If this level carries a closed characteristic, contractible in some set `V`, then
the contact form `j_f^* α`, which is `f ι^* α` (`TauCeti.mpullback_liouvilleGraph_apply`), has a
closed Reeb orbit `γ` whose loop `ι ∘ γ` on the boundary of `W`, run at another speed, is
contractible in `M`.

This is the step of the proof of Corollary E of Barraud–Damian–Humilière–Oancea that brings a
closed characteristic of the graph `Σ_α` back to a closed Reeb orbit of the contact form
`f ι^* α` on `Σ`. -/
theorem exists_isMIntegralCurve_reebVectorField_of_hasContractibleClosedCharacteristic
    (h : IsLiouvilleDomain ω α W) (hZ : RoughForm.interior Z ω.val = α.val)
    (hdom : ∀ s, (Real.log (f s), ι s) ∈ flowDomain Z)
    (hι : ContMDiff J I (⊤ : ℕ∞) ι) (hιi : Injective ι)
    (hιs : ∀ s, Injective (mfderiv J I ι s)) (hιW : ∀ s, ι s ∈ frontier W)
    (hf : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f) (hf₀ : ∀ s, 0 < f s)
    (hdim : Module.finrank ℝ E' + 1 = Module.finrank ℝ E)
    {K : M → ℝ} {c : ℝ} (hK : ContMDiff I 𝓘(ℝ) 2 K) (hreg : IsRegularValue I 𝓘(ℝ) K c)
    (hlevel : {x | K x = c} = range (liouvilleGraph Z ι f)) {V : Set M}
    (hV : ω.HasContractibleClosedCharacteristic V K c) :
    ∃ γ : ℝ → S, IsMIntegralCurve γ (SmoothForm.mpullback (liouvilleGraph Z ι f)
        (have : FiniteDimensional ℝ E := .of_finrank_eq_succ hdim.symm
         contMDiff_liouvilleGraph le_top (h.contMDiff_of_interior_eq hZ) hdom hι hf
          fun s ↦ (hf₀ s).ne') α).reebVectorField ∧ (∃ τ, τ ≠ 0 ∧ Periodic γ τ) ∧
      ∃ (T : ℝ) (ψ : ℝ ≃ₜ ℝ), 0 < T ∧
        ∃ g : C(AddCircle T, M), g.Nullhomotopic ∧ ∀ t : ℝ, g t = ι (γ (ψ t)) := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ hdim.symm
  have : T2Space S := T2Space.of_injective_continuous hιi hι.continuous
  set j := liouvilleGraph Z ι f
  have hZs := h.contMDiff_of_interior_eq hZ
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZs.of_le (by simp)
  have hj : ContMDiff J I (⊤ : ℕ∞) j :=
    contMDiff_liouvilleGraph le_top hZs hdom hι hf fun s ↦ (hf₀ s).ne'
  have hιd : MDifferentiable J I ι := hι.mdifferentiable (by simp)
  have hfd : MDifferentiable J 𝓘(ℝ) f := hf.mdifferentiable (by simp)
  have hjs (s : S) : Injective (mfderiv J I j s) :=
    injective_mfderiv_liouvilleGraph hZ1 (hdom s) (hιd s) (hfd s) (hf₀ s).ne' (hιs s)
      (isTransverseAlong_iff.mp (h.isTransverseAlong hZ hιd hιW) s)
  have hji : Injective j := h.injective_liouvilleGraph hZ hιi hιW
  -- The graph carries the contact form `j^* α`.
  have hα : (SmoothForm.mpullback j hj α).IsContactForm :=
    h.isContactForm_mpullback_liouvilleGraph hZ hdom hι hιW hιs hdim hf fun s ↦ (hf₀ s).ne'
  have hKj (s : S) : (mfderiv J I j s).range = (mvfderiv I K (j s)).ker := by
    have hjK : ∀ s, K (j s) = c := fun s ↦ (hlevel.symm ▸ mem_range_self s : j s ∈ {x | K x = c})
    rw [ker_mvfderiv]
    exact (hreg.isRegularPoint (hjK s)).range_mfderiv_eq_ker_mfderiv
      (Filter.Eventually.of_forall hjK) (hjs s) (by simpa using hdim)
  -- The closed characteristic is a closed Reeb orbit of `j^* α` run backwards at another speed.
  obtain ⟨γ, hγ, hper, T, ψ, hT, g, hg, hgγ⟩ :=
    h.isNondegenerate.exists_isMIntegralCurve_reebVectorField_of_hasContractibleClosedCharacteristic
      hj hji hα (fun s ↦ congrFun h.mextDeriv_eq _) hK hKj (fun x hx ↦ hlevel ▸ hx) hV
  refine ⟨γ, hγ, hper, T, ψ, hT, ?_⟩
  -- The loop of the closed characteristic lies on the graph, through a loop `ℓ` of `S`, and the
  -- radial homotopy joins it to the loop `ι ∘ ℓ`.
  obtain ⟨ℓ, hℓ, hιℓ⟩ := exists_nullhomotopic_of_forall_mem_range_liouvilleGraph h hZ hdom
    hι.continuous hιi hιW hf.continuous hf₀ g hg fun x ↦ by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact hgγ t ▸ mem_range_self _
  exact ⟨_, hιℓ, fun t ↦ congrArg ι (hji ((hℓ t).trans (hgγ t)))⟩

end ClosedCharacteristic

end IsLiouvilleDomain

namespace IsLiouvilleCompletion

variable [CompleteSpace E]

variable [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}

/-- The Liouville graph of a smooth nowhere vanishing function over a smooth map is smooth, on a
completion of a Liouville domain, whose Liouville field is smooth and complete. -/
theorem contMDiff_liouvilleGraph (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hι : ContMDiff J I (⊤ : ℕ∞) ι)
    (hf : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) f) (hf₀ : ∀ s, f s ≠ 0) :
    ContMDiff J I (⊤ : ℕ∞) (liouvilleGraph Z ι f) :=
  TauCeti.contMDiff_liouvilleGraph le_top (h.contMDiff_of_interior_eq hZ)
    (fun _ ↦ (h.isCompleteVectorField hZ).mem_flowDomain _ _) hι hf hf₀

end IsLiouvilleCompletion

end TauCeti
