/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Straightening
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.Flow.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Flow.PartialDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The straightening theorem for vector fields on a manifold

Near an interior point `x` of a manifold with finite-dimensional model at which a `C^m` vector
field `v` does not vanish, some chart of the `C^m` maximal atlas carries `v` to a constant vector
field: the differential of the chart, read in the model vector space, sends `v y` to one fixed
nonzero vector `u` at every point `y` of its domain (`TauCeti.exists_chart_mfderiv_eq_const`). In
such a chart the integral curves of `v` are parallel straight lines traversed with constant
velocity `u`.

The manifold is `C^n` with `m + 1 ≤ n`, since a vector field read in a chart loses one derivative
of the chart's regularity. The model `I` itself may have a boundary, since only the base point has
to be interior, and on a boundaryless manifold `BoundarylessManifold.isInteriorPoint` supplies this
at every point. At a boundary point the statement fails: a chart preserves the boundary, while a
field tangent to the boundary at one boundary point and transverse to it at nearby ones cannot
become constant.

For a boundaryless model the chart, followed by the model and a translation, is a partial
diffeomorphism onto an open subset of the model space sending `x` to `0`
(`TauCeti.exists_partialDiffeomorph_mfderiv_eq_const`); in it the trajectories of `v` are the lines
`t ↦ z + t • u` for as long as they stay in the chart
(`PartialDiffeomorph.flowOf_symm_eq_symm_add_smul`). Such a chart centred at a point `p` with
`v p ≠ 0` carries an initial piece of the trajectory of `p` onto an axis segment `[0, σ] • u`, with
`σ` below any given `T₀ > 0` (`TauCeti.exists_partialDiffeomorph_flowOf_eq_symm_smul`). For a
trajectory that does not return to `p` in `(0, T₀)`, as on a closed orbit of least period `T₀`,
this is the flow box in which closed orbits are perturbed.

The same holds for finitely many `C^m` vector fields `V i` whose values at `x` are linearly
independent and whose pairwise Lie brackets vanish near `x`: one chart carries every `V i` to a
constant field `u i`, with the `u i` linearly independent
(`TauCeti.exists_chart_mfderiv_eq_const_of_eventually_mlieBracket_eq_zero`); a single nonvanishing
field is the case of a one-element index set. The fields read in the extended chart at `x` are
`C^m` vector fields on the interior of its target, and by naturality of the bracket under the
inverse extended chart they have vanishing flat brackets (in the `VectorField` namespace,
`lieBracket_mpullback_extChartAt_symm_eventuallyEq_zero_of_eventually_mlieBracket_eq_zero`). So the
simultaneous flat straightening theorem
`TauCeti.exists_openPartialHomeomorph_fderiv_eq_const_of_lieBracket_eventuallyEq_zero` produces a
change of coordinates there. Translated to fix the chart image of `x` and read back through the
interior chart of the model, it is a chart of the manifold
(`PartialDiffeomorph.trans_trans_interiorChart_symm_mem_maximalAtlas`).

## Main results

* `TauCeti.exists_chart_mfderiv_eq_const`: a nonvanishing `C^m` vector field is constant in a
  suitable chart of the `C^m` maximal atlas.
* `TauCeti.exists_partialDiffeomorph_mfderiv_eq_const`: for a boundaryless model, the same chart
  as a partial diffeomorphism onto an open subset of the model space, centred at the given point.
* `TauCeti.exists_chart_mfderiv_eq_const_of_eventually_mlieBracket_eq_zero`: finitely many
  pointwise independent `C^m` vector fields with vanishing brackets are simultaneously constant in a
  suitable chart of the `C^m` maximal atlas.
* `PartialDiffeomorph.flowOf_symm_eq_symm_add_smul`: in a straightening chart the trajectories are
  straight lines.
* `TauCeti.exists_partialDiffeomorph_flowOf_eq_symm_smul`: a centred straightening chart in which
  an initial piece of the trajectory of a non-rest point runs along an axis segment.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 9.22 (canonical form near a regular point) and Theorem 9.46 (canonical
  form for commuting vector fields).
-/

public section

noncomputable section

open Metric Set Filter Topology VectorField
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- **The canonical form for commuting vector fields** [Lee, Thm. 9.46]. Let `V i` be vector
fields on a `C^n` manifold with finite-dimensional model, `C^m` on a neighbourhood of an interior
point `x`, with `1 ≤ m` and `m + 1 ≤ n`, whose values at `x` are linearly independent (so the index
type is finite) and whose pairwise Lie brackets vanish near `x`. Then some chart `e` of the `C^m`
maximal atlas whose domain contains `x` carries all of them to constant vector fields: the
differential of `I ∘ e` sends `V i y` to the same vector `u i` at every point `y` of the domain of
`e`, and the vectors `u i` are linearly independent. On a boundaryless manifold
`BoundarylessManifold.isInteriorPoint` gives the interior hypothesis at every point. -/
theorem exists_chart_mfderiv_eq_const_of_eventually_mlieBracket_eq_zero {ι : Type*} {m : ℕ∞}
    {n : ℕ∞ω} (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) + 1 ≤ n) [IsManifold I 1 M] [IsManifold I n M]
    {V : ι → (y : M) → TangentSpace I y} {U : Set M} {x : M} (hx : I.IsInteriorPoint x)
    (hV : ∀ i, ContMDiffOn I I.tangent m (fun y ↦ (⟨y, V i y⟩ : TangentBundle I M)) U)
    (hU : U ∈ 𝓝 x) (hli : LinearIndependent ℝ fun i ↦ V i x)
    (hbr : Pairwise fun i j ↦ ∀ᶠ y in 𝓝 x, mlieBracket I (V i) (V j) y = 0) :
    ∃ (e : OpenPartialHomeomorph M H) (u : ι → E), e ∈ IsManifold.maximalAtlas I m M ∧
      x ∈ e.source ∧ LinearIndependent ℝ u ∧
        ∀ y ∈ e.source, ∀ i, mfderiv I 𝓘(ℝ, E) (I ∘ e) y (V i y) = u i := by
  have : IsManifold I m M := .of_le (le_self_add.trans hmn)
  have h2n : (2 : ℕ∞ω) ≤ n := by
    have : (1 : ℕ∞ω) + 1 ≤ (m : ℕ∞ω) + 1 := by gcongr; exact_mod_cast hm
    exact (one_add_one_eq_two.symm.le.trans this).trans hmn
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact .of_le h2n
  set e₀ := extChartAt I x with he₀
  have hx' : e₀ x ∈ interior e₀.target := by
    have h := (mem_extChartPartialDiffeomorph_source I m x).2 hx
    rw [extChartPartialDiffeomorph_source] at h
    exact h.2
  -- The fields read in the extended chart at `x` are `C^m` near `e₀ x`.
  set w : ι → E → E := fun i z ↦ mpullback 𝓘(ℝ, E) I e₀.symm (V i) z
  set S := interior e₀.target ∩ e₀.symm ⁻¹' interior U
  have hSo : IsOpen S :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage isOpen_interior
      isOpen_interior
  have hxS : e₀ x ∈ S := by
    refine ⟨hx', ?_⟩
    rw [mem_preimage, he₀, extChartAt_to_inv]
    exact mem_interior_iff_mem_nhds.2 hU
  have hwS (i : ι) : ContDiffOn ℝ m (w i) S :=
    ((hV i).mono interior_subset).contDiffOn_mpullback_extChartAt_symm hmn
  -- Where the model range is a neighbourhood of `e₀ y`, the coordinate fields at `e₀ y` are the
  -- images of the `V i y` under the differential of `e₀`.
  have hwe (i : ι) {y : M} (hy : y ∈ e₀.source ∧ range I ∈ 𝓝 (e₀ y)) :
      w i (e₀ y) = mfderiv I 𝓘(ℝ, E) e₀ y (V i y) :=
    mpullback_extChartAt_symm_apply_eq_mfderiv (V i) hy.1 hy.2
  -- The differential of `e₀` at `x` is injective, so it keeps the `V i x` independent.
  have hli' : LinearIndependent ℝ fun i ↦ w i (e₀ x) := by
    have h := hli.map' (mfderiv I 𝓘(ℝ, E) e₀ x).toLinearMap
      (LinearMap.ker_eq_bot.2 (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).injective)
    have hcomp : (fun i ↦ w i (e₀ x)) = (mfderiv I 𝓘(ℝ, E) e₀ x).toLinearMap ∘ fun i ↦ V i x :=
      funext fun i ↦ hwe i ⟨mem_extChartAt_source x,
        mem_interior_iff_mem_nhds.1 (interior_mono (extChartAt_target_subset_range x) hx')⟩
    rw [hcomp]
    -- The tangent spaces of `E` are `E` by definition, with the same module structure.
    exact h
  -- The coordinate fields have vanishing brackets near `e₀ x`, by naturality of the bracket.
  have hdiff (k : ι) : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V k y⟩ : TangentBundle I M)) y :=
    (eventually_mem_nhds_iff.2 hU).mono fun y hy ↦
      ((hV k).contMDiffAt hy).mdifferentiableAt (by exact_mod_cast (zero_lt_one.trans_le hm).ne')
  have hbr' : Pairwise fun i j ↦ lieBracket ℝ (w i) (w j) =ᶠ[𝓝 (e₀ x)] 0 := fun i j hij ↦
    lieBracket_mpullback_extChartAt_symm_eventuallyEq_zero_of_eventually_mlieBracket_eq_zero hx
      (hdiff i) (hdiff j) (hbr hij)
  -- Straighten the coordinate fields, and read the straightening as a chart of `M`.
  obtain ⟨φ, hxφ, hφ, hφs, hφw⟩ :=
    exists_openPartialHomeomorph_fderiv_eq_const_of_lieBracket_eventuallyEq_zero hm hwS
      (hSo.mem_nhds hxS) hli' hbr'
  obtain ⟨e, he, hxe, hed⟩ :=
    exists_mem_maximalAtlas_mfderiv_eq (by exact_mod_cast hm) hx hxφ hφ hφs
  refine ⟨e, fun i ↦ w i (e₀ x), he, hxe, hli', fun y hy i ↦ ?_⟩
  obtain ⟨hy₀, hyφ, -, hd⟩ := hed y hy
  rw [hd]
  exact (congrArg (fderiv ℝ φ (e₀ y)) (hwe i hy₀).symm).trans (hφw _ hyφ i)

/-- **The straightening theorem** [Lee, Thm. 9.22]. Let `v` be a vector field on a `C^n` manifold
with finite-dimensional model, `C^m` on a neighbourhood of an interior point `x`, with `1 ≤ m`,
`m + 1 ≤ n` and `v x ≠ 0`. Then some chart `e` of the `C^m` maximal atlas whose domain contains `x`
carries `v` to a constant nonzero vector field: the differential of `I ∘ e` sends `v y` to the same
vector `u ≠ 0` at every point `y` of the domain of `e`. This is the case of a single field in
`TauCeti.exists_chart_mfderiv_eq_const_of_eventually_mlieBracket_eq_zero`. -/
theorem exists_chart_mfderiv_eq_const {m : ℕ∞} {n : ℕ∞ω} (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) + 1 ≤ n)
    [IsManifold I 1 M] [IsManifold I n M] {v : (y : M) → TangentSpace I y} {U : Set M} {x : M}
    (hxI : I.IsInteriorPoint x)
    (hv : ContMDiffOn I I.tangent m (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) U) (hU : U ∈ 𝓝 x)
    (hx : v x ≠ 0) :
    ∃ (e : OpenPartialHomeomorph M H) (u : E), e ∈ IsManifold.maximalAtlas I m M ∧
      x ∈ e.source ∧ u ≠ 0 ∧ ∀ y ∈ e.source, mfderiv I 𝓘(ℝ, E) (I ∘ e) y (v y) = u := by
  obtain ⟨e, u, he, hxe, hu, heu⟩ :=
    exists_chart_mfderiv_eq_const_of_eventually_mlieBracket_eq_zero hm hmn (V := fun _ : Unit ↦ v)
      hxI (fun _ ↦ hv) hU (linearIndependent_unique_iff.2 hx)
      fun i j h ↦ (h (Subsingleton.elim i j)).elim
  exact ⟨e, u (), he, hxe, linearIndependent_unique_iff.1 hu, fun y hy ↦ heu y hy ()⟩

/-- **The straightening theorem in a centred partial diffeomorphism.** Let `v` be a vector field on
a `C^n` manifold with finite-dimensional boundaryless model, `C^m` on a neighbourhood of `x`, with
`1 ≤ m`, `m + 1 ≤ n` and `v x ≠ 0`. Then some `C^m` partial diffeomorphism `Φ` from `M` onto an
open subset of the model space, with `x` in its source and `Φ x = 0`, carries `v` to a constant
nonzero vector field: `dΦ_y (v y) = u ≠ 0` at every point `y` of its source. -/
theorem exists_partialDiffeomorph_mfderiv_eq_const [I.Boundaryless] {m : ℕ∞} {n : ℕ∞ω}
    (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) + 1 ≤ n) [IsManifold I 1 M] [IsManifold I n M]
    {v : (y : M) → TangentSpace I y} {U : Set M} {x : M}
    (hv : ContMDiffOn I I.tangent m (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) U) (hU : U ∈ 𝓝 x)
    (hx : v x ≠ 0) :
    ∃ (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E m) (u : E), x ∈ Φ.source ∧ Φ x = 0 ∧ u ≠ 0 ∧
      ∀ y ∈ Φ.source, mfderiv I 𝓘(ℝ, E) Φ y (v y) = u := by
  obtain ⟨e, u, he, hxe, hu, heu⟩ :=
    exists_chart_mfderiv_eq_const hm hmn BoundarylessManifold.isInteriorPoint hv hU hx
  -- Follow the extended chart by the translation sending the image of `x` to `0`.
  set Φ₀ := e.toPartialDiffeomorphOfMemMaximalAtlas he
  let T : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E m :=
    { toPartialEquiv := (Homeomorph.subRight (Φ₀ x)).toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
      contMDiffOn_invFun := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn }
  have hT (z : E) : T z = z - Φ₀ x := rfl
  have hsource : (Φ₀.trans T).source = e.source := by
    simp [Φ₀, T]
  refine ⟨Φ₀.trans T, u, hsource ▸ hxe, by simp [hT], hu, fun y hy ↦ ?_⟩
  rw [hsource] at hy
  have hcomp : ⇑(Φ₀.trans T) = (fun z ↦ z - Φ₀ x) ∘ (I ∘ e) := by
    ext z
    simp [hT, Φ₀]
  have hd : MDifferentiableAt I 𝓘(ℝ, E) (I ∘ e) y := by
    rw [← OpenPartialHomeomorph.coe_toPartialDiffeomorphOfMemMaximalAtlas e he]
    exact Φ₀.mdifferentiableAt (by simpa using (zero_lt_one.trans_le hm).ne')
      (by simpa [Φ₀] using hy)
  -- The translation has derivative the identity, so it does not change the image of `v y`.
  have hsub : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : E ↦ z - Φ₀ x) (I (e y))
      (ContinuousLinearMap.id ℝ E) :=
    ((hasFDerivAt_id _).sub_const _).hasMFDerivAt
  rw [hcomp, (hsub.comp y hd.hasMFDerivAt).mfderiv]
  exact heu y hy

/-! ### Trajectories in a straightening chart -/

/-- **Trajectories in a straightening chart.** Let a partial diffeomorphism `φ` onto an open subset
of the model space carry a `C¹` vector field `v` to the constant field `u`. If the segment from `z`
to `z + t • u`, with `t ≥ 0`, lies in the target of `φ`, then the trajectory of `φ⁻¹ z` is defined
up to time `t` and its time-`t` point is `φ⁻¹ (z + t • u)`. -/
theorem _root_.PartialDiffeomorph.flowOf_symm_eq_symm_add_smul [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M] {n : ℕ∞ω} (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n) (hn : n ≠ 0)
    {v : (x : M) → TangentSpace I x} (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {u : E} (hφv : ∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) {t : ℝ} (ht : 0 ≤ t)
    {z : E} (hz : ∀ s ∈ Icc 0 t, z + s • u ∈ φ.target) :
    (t, φ.symm z) ∈ flowDomain v ∧ flowOf v t (φ.symm z) = φ.symm (z + t • u) := by
  have hz0 : z ∈ φ.target := by simpa using hz 0 ⟨le_rfl, ht⟩
  have h := φ.flowOf_eq_symm_flowOf hn hv (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)
    hφv (φ.map_target hz0) ((isCompleteVectorField_const u).mem_flowDomain t _) fun s hs ↦ by
      rw [φ.right_inv hz0, flowOf_const]
      rw [uIcc_of_le ht] at hs
      exact hz s hs
  rwa [φ.right_inv hz0, flowOf_const] at h

/-- **A centred straightening chart at a non-rest point.** Let `v` be a smooth field with
`v p ≠ 0`, let `T₀ > 0`, and let `N` be a neighbourhood of `p`. There are a smooth partial
diffeomorphism `φ` with `φ p = 0` carrying `v` to a constant field `u`, a functional `ℓ` with
`ℓ u = 1`, a ball `ball 0 r` in the target of `φ` which `φ⁻¹` maps into the interior of `N`, and a
time `0 < σ < T₀` such that the axis segment `[0, σ] • u` lies in the ball and `φ⁻¹` carries it
onto the trajectory of `p` up to time `σ`, the time-`σ` map of `v` having derivative
`dφ⁻¹ ∘ dφ_p` at `p`. For a trajectory that does not return to `p` in `(0, T₀)`, as on a closed
orbit of least period `T₀`, `TauCeti.apply_ne_zero_of_forall_flowOf_ne` gives `v p ≠ 0`. -/
theorem exists_partialDiffeomorph_flowOf_eq_symm_smul [T2Space M] [I.Boundaryless]
    [IsManifold I ∞ M] {v : (x : M) → TangentSpace I x} {p : M} {T₀ : ℝ}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hvp : v p ≠ 0) (hT₀ : 0 < T₀) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (u : E) (ℓ : StrongDual ℝ E) (r σ : ℝ),
      p ∈ φ.source ∧ φ p = 0 ∧ ℓ u = 1 ∧ (∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (v y) = u) ∧
      ball (0 : E) r ⊆ φ.target ∩ φ.symm ⁻¹' interior N ∧ 0 < σ ∧ σ < T₀ ∧
      (∀ τ ∈ Icc 0 σ, τ • u ∈ ball (0 : E) r) ∧
      (∀ t ∈ Icc 0 σ, (t, p) ∈ flowDomain v ∧ flowOf v t p = φ.symm (t • u)) ∧
      ∀ ξ : TangentSpace I p, @Eq E (mfderiv I I (flowOf v σ) p ξ)
        (mfderiv 𝓘(ℝ, E) I φ.symm (σ • u) (mfderiv I 𝓘(ℝ, E) φ p ξ)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  -- A partial diffeomorphism `φ` centred at `p` carries `v` to a constant field `u`.
  obtain ⟨φ, u, hpφ, hφp, hu, hφv⟩ := exists_partialDiffeomorph_mfderiv_eq_const (m := ⊤)
    (n := ∞) le_top (by simp) hv.contMDiffOn univ_mem hvp
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu
  -- A ball around `0 = φ p` in the target of `φ`, which `φ⁻¹` maps into the interior of `N`.
  have hO : φ.target ∩ φ.symm ⁻¹' interior N ∈ 𝓝 (0 : E) := by
    refine (φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage φ.symm.open_source
      isOpen_interior).mem_nhds ⟨hφp ▸ φ.map_source hpφ, ?_⟩
    rw [mem_preimage, ← hφp, PartialDiffeomorph.symm_toPartialEquiv, φ.left_inv hpφ]
    exact mem_interior_iff_mem_nhds.2 hN
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨σ, hσ, hσT, hball⟩ := exists_forall_smul_mem_ball u hr hT₀
  -- In `φ`, the flow of `v` is translation along `u`.
  obtain ⟨hv_axis, hv_deriv⟩ := φ.flowOf_eq_symm_smul_of_axis (by simp) hpφ hφp hv1
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const) hφv hσ.le
    (fun t ht ↦ (hrO (hball t ht)).1) (fun t _ ↦ ⟨(isCompleteVectorField_const u).mem_flowDomain
      t 0, by rw [flowOf_const, zero_add]⟩) (L := ContinuousLinearMap.id ℝ E)
    (by rw [funext (flowOf_const u σ)]; exact (hasFDerivAt_id (0 : E)).add_const (σ • u))
  exact ⟨φ, u, ℓ, r, σ, hpφ, hφp, hℓ, hφv, hrO, hσ, hσT, hball, hv_axis, hv_deriv⟩

end TauCeti
