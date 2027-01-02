/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.LinearAlgebra.Projectivization.Constructions
public import TauCeti.Analysis.Calculus.ContDiff.FinInsertNth
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Topology.Algebra.Projectivization

/-!
# Projective space as an analytic manifold

For a nontrivially normed field `𝕜`, the standard affine charts
`Projectivization.affineOpenPartialHomeomorph i` identify the open sets `U_i = {[v] | v i ≠ 0}` of
the projective space `ℙ 𝕜 (Fin (n + 1) → 𝕜)`, with its quotient topology, with the affine space
`Fin n → 𝕜`. Their transition maps divide the homogeneous coordinates `Fin.insertNth i 1 z` by one
of their entries, so they are analytic where defined. Hence these `n + 1` charts form an atlas
making projective space a manifold modelled on `𝓘(𝕜, Fin n → 𝕜)` at every order of smoothness
`r`, including the analytic order `ω`.

Over `ℂ` this is the standard complex manifold structure on complex projective space `ℂℙⁿ`, and
over `ℝ` the standard smooth structure on real projective space `ℝℙⁿ`.

## Main declarations

* `Projectivization.instChartedSpace`: the atlas of standard affine charts.
* `Projectivization.contDiffOn_affineChart_symm_trans`: the transition maps are `C^r` for
  every `r`.
* `Projectivization.instIsManifold`: projective space is a `C^r` manifold for every `r`.
* `Projectivization.instIsManifoldReal`: over a normed `ℝ`-algebra, such as `ℂ`, it is also a real
  `C^r` manifold with the same charts.
* `Projectivization.affineOpenPartialHomeomorph_mem_maximalAtlas`: the affine charts lie in the
  maximal atlas of either manifold structure.
* `Projectivization.contMDiffOn_affineChart` and `Projectivization.contMDiff_affineChart_symm`:
  the affine charts and their inverses are `C^r` maps.
* `Projectivization.contMDiffOn_insertNth_affineChart`: the homogeneous coordinates normalized in
  a standard affine chart are a local `C^r` lift of points to nonzero vectors.
* `Projectivization.contMDiffOn_of_contDiffOn_mk`, `Projectivization.contMDiff_of_contDiffOn_mk`:
  a function on projective space given, on an open set or everywhere, by a `C^r` function of the
  nonzero homogeneous coordinates is `C^r` there.
* `Projectivization.contMDiffOn_map_rep_div_map_rep`: a ratio `[v] ↦ φ v / γ v` of linear forms is
  `C^r` where `γ` does not vanish.
* `Projectivization.contMDiffAt_of_eventually_eq_mk`: a map to projective space given near a point
  by `C^r` nonzero homogeneous coordinates is `C^r` at that point.
* `Projectivization.exists_contMDiffAt_eventually_eq_mk`: conversely, a map to projective space that
  is `C^r` at a point has `C^r` nonzero homogeneous coordinates near that point.
* `Projectivization.contMDiffAt_cross`: the cross product `(v, w) ↦ cross v w` of two points of the
  projective plane is `C^r` at every pair of distinct points.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Chapter 0, §1.
* The atlas `range affineOpenPartialHomeomorph`, the choice of `chartAt` through
  `exists_mem_affineOpen`, and the proof of the manifold instance by `isManifold_of_contDiffOn`
  are adapted from the sphere-quotient construction of `TauCeti.ComplexProjectiveSpace` in
  `TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic`.
-/

public section

open Set
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}

/-- The atlas of projective space consisting of its `n + 1` standard affine charts. -/
noncomputable instance instChartedSpace : ChartedSpace (Fin n → 𝕜) (ℙ 𝕜 (Fin (n + 1) → 𝕜)) where
  atlas := range affineOpenPartialHomeomorph
  chartAt x := affineOpenPartialHomeomorph (exists_mem_affineOpen x).choose
  mem_chart_source x := by
    simpa using (exists_mem_affineOpen x).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The charts of the atlas of projective space are exactly its standard affine charts. -/
theorem mem_atlas_iff (e : OpenPartialHomeomorph (ℙ 𝕜 (Fin (n + 1) → 𝕜)) (Fin n → 𝕜)) :
    e ∈ atlas (Fin n → 𝕜) (ℙ 𝕜 (Fin (n + 1) → 𝕜)) ↔ ∃ i, affineOpenPartialHomeomorph i = e :=
  Iff.rfl

/-- Each standard affine chart belongs to the atlas of projective space. -/
theorem affineOpenPartialHomeomorph_mem_atlas (i : Fin (n + 1)) :
    affineOpenPartialHomeomorph i ∈ atlas (Fin n → 𝕜) (ℙ 𝕜 (Fin (n + 1) → 𝕜)) :=
  mem_range_self i

/-- The preferred chart at the coordinate point `[eᵢ]` is the standard affine chart of `i`, the only
one containing it. -/
theorem chartAt_mk_single (i : Fin (n + 1)) :
    chartAt (Fin n → 𝕜) (mk 𝕜 (Pi.single i 1) (by simp)) = affineOpenPartialHomeomorph i := by
  have h := (exists_mem_affineOpen (K := 𝕜) (mk 𝕜 (Pi.single i 1) (by simp))).choose_spec
  rw [mk_single_mem_affineOpen_iff] at h
  exact congrArg affineOpenPartialHomeomorph h

/-- The transition maps between the standard affine charts of projective space are `C^r` for
every `r`, including the analytic order `ω`. -/
theorem contDiffOn_affineChart_symm_trans (i j : Fin (n + 1)) (r : ℕ∞ω) :
    ContDiffOn 𝕜 r ((affineChart i).symm.trans (affineChart j))
      ((affineChart (K := 𝕜) i).symm.trans (affineChart j)).source := by
  rw [affineChart_symm_trans_source]
  exact (Fin.contDiffOn_insertNth_div i j 1).congr fun z _ ↦ affineChart_symm_trans_apply i j z

/-- Projective space over a nontrivially normed field, with its standard affine charts, is a
`C^r` manifold for every `r`; for `r = ω` it is an analytic manifold. Over `ℂ` this is the
standard complex manifold structure on `ℂℙⁿ`. -/
instance instIsManifold (r : ℕ∞ω) :
    IsManifold 𝓘(𝕜, Fin n → 𝕜) r (ℙ 𝕜 (Fin (n + 1) → 𝕜)) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  simpa using contDiffOn_affineChart_symm_trans i j r

/-- Projective space over a normed `ℝ`-algebra `𝕜` is, with the same affine charts, a real `C^r`
manifold for every `r`. Over `ℂ` this is the underlying real smooth structure of `ℂℙⁿ`, modelled
on `𝓘(ℝ, Fin n → ℂ)`. -/
instance instIsManifoldReal [NormedAlgebra ℝ 𝕜] (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, Fin n → 𝕜) r (ℙ 𝕜 (Fin (n + 1) → 𝕜)) :=
  (instIsManifold r).restrictScalars ℝ

section Model

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' (Fin n → 𝕜)]

/-- Each standard affine chart lies in the maximal atlas of any `C^r` manifold structure on
projective space built on its atlas, such as `𝓘(𝕜, Fin n → 𝕜)` or, over a normed `ℝ`-algebra,
`𝓘(ℝ, Fin n → 𝕜)`. -/
theorem affineOpenPartialHomeomorph_mem_maximalAtlas
    {I : ModelWithCorners 𝕜' (Fin n → 𝕜) (Fin n → 𝕜)} {r : ℕ∞ω}
    [IsManifold I r (ℙ 𝕜 (Fin (n + 1) → 𝕜))] (i : Fin (n + 1)) :
    affineOpenPartialHomeomorph i ∈ IsManifold.maximalAtlas I r (ℙ 𝕜 (Fin (n + 1) → 𝕜)) :=
  IsManifold.subset_maximalAtlas (affineOpenPartialHomeomorph_mem_atlas i)

/-- For a trivial model `𝓘(𝕜', Fin n → 𝕜)`, the extended standard affine chart of `i` is the
affine chart itself. -/
theorem affineOpenPartialHomeomorph_extend_apply (i : Fin (n + 1)) (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (affineOpenPartialHomeomorph i).extend 𝓘(𝕜', Fin n → 𝕜) x = affineChart i x := by
  rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply, modelWithCornersSelf_coe, id_eq,
    coe_affineOpenPartialHomeomorph]

/-- For a trivial model `𝓘(𝕜', Fin n → 𝕜)`, the extended standard affine chart of `i` sends the
coordinate point `[eᵢ]` to `0`. -/
theorem affineOpenPartialHomeomorph_extend_mk_single (i : Fin (n + 1)) :
    (affineOpenPartialHomeomorph i).extend 𝓘(𝕜', Fin n → 𝕜) (mk 𝕜 (Pi.single i 1) (by simp)) =
      0 := by
  rw [affineOpenPartialHomeomorph_extend_apply, affineChart_mk_single]

end Model

/-- Each standard affine chart of projective space is a `C^r` map on its domain. -/
theorem contMDiffOn_affineChart (i : Fin (n + 1)) (r : ℕ∞ω) :
    ContMDiffOn 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜) r (affineChart i) (affineOpen (K := 𝕜) i) := by
  simpa using contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (n := r) (affineOpenPartialHomeomorph_mem_atlas (𝕜 := 𝕜) i))

/-- The inverse `z ↦ [Fin.insertNth i 1 z]` of each standard affine chart of projective space is
a `C^r` map. -/
theorem contMDiff_affineChart_symm (i : Fin (n + 1)) (r : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin n → 𝕜) r (affineChart (K := 𝕜) i).symm := by
  rw [← contMDiffOn_univ]
  simpa using contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (n := r) (affineOpenPartialHomeomorph_mem_atlas (𝕜 := 𝕜) i))

/-- The homogeneous coordinates `Fin.insertNth i 1 (affineChart i x)` of `x`, normalized to have
`i`-th entry `1`, are a `C^r` function of `x` on the standard affine open of `i`; for `r = ω` they
are analytic. They represent `x` there, being `(affineChart i).symm (affineChart i x) = x`, so they
give a local `C^r` lift of points of projective space to nonzero vectors. -/
theorem contMDiffOn_insertNth_affineChart (i : Fin (n + 1)) (r : ℕ∞ω) :
    ContMDiffOn 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, Fin (n + 1) → 𝕜) r
      (fun x ↦ Fin.insertNth (α := fun _ ↦ 𝕜) i 1 (affineChart i x)) (affineOpen (K := 𝕜) i) :=
  ((contDiff_const (c := (1 : 𝕜))).finInsertNth (F := fun _ ↦ 𝕜) i
    contDiff_id).contMDiff.comp_contMDiffOn (contMDiffOn_affineChart i r)

/-- A function on projective space with values in a normed space, given on an open set `s` in
homogeneous coordinates by a function `F` which is `C^r` on the nonzero vectors spanning points of
`s`, is `C^r` on `s`; for `r = ω` it is analytic there. On the affine open at `i` it is
`z ↦ F (Fin.insertNth i 1 z)` read in the chart at `i`. A ratio `[v] ↦ φ v / γ v` of two linear
forms, on the open set where `γ` does not vanish, is an example
(`Projectivization.contMDiffOn_map_rep_div_map_rep`). -/
theorem contMDiffOn_of_contDiffOn_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : ℙ 𝕜 (Fin (n + 1) → 𝕜) → E} {F : (Fin (n + 1) → 𝕜) → E}
    {s : Set (ℙ 𝕜 (Fin (n + 1) → 𝕜))} {r : ℕ∞ω} (hs : IsOpen s)
    (hF : ContDiffOn 𝕜 r F {v | ∃ hv : v ≠ 0, mk 𝕜 v hv ∈ s})
    (hf : ∀ v (hv : v ≠ 0), mk 𝕜 v hv ∈ s → f (mk 𝕜 v hv) = F v) :
    ContMDiffOn 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, E) r f s := by
  intro x hx
  obtain ⟨i, hi⟩ := exists_mem_affineOpen x
  -- In the chart at `i`, `f` reads `z ↦ F [1 : z]`, which is `C^r` on the chart values of `s`.
  have hw : ContDiffOn 𝕜 r (fun z : Fin n → 𝕜 ↦ F (Fin.insertNth (α := fun _ ↦ 𝕜) i 1 z))
      ((affineChart i).symm ⁻¹' s) :=
    hF.comp ((contDiff_const (c := (1 : 𝕜))).finInsertNth (F := fun _ ↦ 𝕜) i
      contDiff_id).contDiffOn fun z hz ↦
        ⟨Fin.insertNth_ne_zero_of_ne_zero one_ne_zero,
          by rwa [mem_preimage, affineChart_symm_apply] at hz⟩
  refine (ContMDiffOn.contMDiffAt ?_ (((isOpen_affineOpen i).inter hs).mem_nhds ⟨hi, hx⟩))
    |>.contMDiffWithinAt
  refine (hw.contMDiffOn.comp ((contMDiffOn_affineChart i r).mono inter_subset_left)
    fun y hy ↦ ?_).congr fun y hy ↦ ?_
  · simp only [mem_preimage]
    rw [(affineChart i).left_inv (by simpa using hy.1)]
    exact hy.2
  · have hy' : (affineChart i).symm (affineChart i y) = y :=
      (affineChart i).left_inv (by simpa using hy.1)
    rw [affineChart_symm_apply] at hy'
    exact (congrArg f hy').symm.trans (hf _ _ (hy'.symm ▸ hy.2))

/-- A function on projective space with values in a normed space, given in homogeneous coordinates
by a function `F` which is `C^r` on the nonzero vectors, is `C^r`; for `r = ω` it is analytic.
On the affine open at `i` it is `z ↦ F (Fin.insertNth i 1 z)` read in the chart at `i`. -/
theorem contMDiff_of_contDiffOn_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : ℙ 𝕜 (Fin (n + 1) → 𝕜) → E} {F : (Fin (n + 1) → 𝕜) → E} {r : ℕ∞ω}
    (hF : ContDiffOn 𝕜 r F {v | v ≠ 0}) (hf : ∀ v (hv : v ≠ 0), f (mk 𝕜 v hv) = F v) :
    ContMDiff 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, E) r f := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_of_contDiffOn_mk isOpen_univ (hF.mono fun v ⟨hv, _⟩ ↦ hv) fun v hv _ ↦ hf v hv

/-- **A ratio of linear forms is `C^r` where its denominator does not vanish.** For linear forms
`φ` and `γ` on `𝕜ⁿ⁺¹`, the function `[v] ↦ φ v / γ v` on projective space, computed on
representatives (`Projectivization.map_rep_div_map_rep_mk`), is `C^r` on the open set
`Projectivization.linearProjectionDomain γ` where `γ` does not vanish; for `r = ω` it is analytic
there. -/
theorem contMDiffOn_map_rep_div_map_rep (φ γ : (Fin (n + 1) → 𝕜) →ₗ[𝕜] 𝕜) (r : ℕ∞ω) :
    ContMDiffOn 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜) r (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ φ x.rep / γ x.rep)
      (linearProjectionDomain γ) := by
  -- Linear forms on `𝕜ⁿ⁺¹` are continuous.
  let φ' : (Fin (n + 1) → 𝕜) →L[𝕜] 𝕜 := { toLinearMap := φ, cont := φ.continuous_on_pi }
  let γ' : (Fin (n + 1) → 𝕜) →L[𝕜] 𝕜 := { toLinearMap := γ, cont := γ.continuous_on_pi }
  refine contMDiffOn_of_contDiffOn_mk (isOpen_linearProjectionDomain γ.continuous_on_pi)
    (φ'.contDiff.contDiffOn.div γ'.contDiff.contDiffOn fun v ⟨hv0, hmem⟩ ↦ ?_)
    fun v hv _ ↦ map_rep_div_map_rep_mk φ γ hv
  exact (mk_mem_linearProjectionDomain_iff γ hv0).1 hmem

/-- A map to projective space which near `x` sends `y` to the line `[F y]` spanned by `C^r`
nonzero homogeneous coordinates `F y` is `C^r` at `x`; for `r = ω` it is analytic there. In the
standard affine chart at a coordinate `j` with `F x j ≠ 0` it is
`y ↦ (F y (j.succAbove k) / F y j)_k`. The coordinates need not be nonzero, nor describe the map,
away from `x`. -/
theorem contMDiffAt_of_eventually_eq_mk {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℙ 𝕜 (Fin (n + 1) → 𝕜)} {F : M → Fin (n + 1) → 𝕜} {x : M} {r : ℕ∞ω}
    (hF : ContMDiffAt I 𝓘(𝕜, Fin (n + 1) → 𝕜) r F x)
    (hf : ∀ᶠ y in 𝓝 x, ∃ hy : F y ≠ 0, f y = mk 𝕜 (F y) hy) :
    ContMDiffAt I 𝓘(𝕜, Fin n → 𝕜) r f x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hf.self_of_nhds.1
  have hratio : ContDiffAt 𝕜 r (fun v : Fin (n + 1) → 𝕜 ↦ fun k ↦ v (j.succAbove k) / v j) (F x) :=
    contDiffAt_pi.2 fun k ↦ (contDiffAt_apply 𝕜 (fun _ ↦ 𝕜) _ _).div
      (contDiffAt_apply 𝕜 (fun _ ↦ 𝕜) _ _) hj
  have hj' : ∀ᶠ y in 𝓝 x, F y j ≠ 0 :=
    ((continuous_apply j).continuousAt.comp hF.continuousAt).eventually_ne hj
  refine ((contMDiff_affineChart_symm j r).contMDiffAt.comp x
    (hratio.comp_contMDiffAt hF)).congr_of_eventuallyEq ?_
  filter_upwards [hf, hj'] with y ⟨hy, hfy⟩ hyj
  rw [Function.comp_apply, hfy, affineChart_symm_apply, eq_comm, mk_eq_mk_iff']
  exact ⟨(F y j)⁻¹, (Fin.insertNth_one_div_eq_inv_smul j (F y) hyj).symm⟩

/-- **Local homogeneous coordinates of a `C^r` map to projective space.** A map to projective space
that is `C^r` at `x` is given near `x` by nonzero homogeneous coordinates `F y` that are `C^r` at
`x`: those normalized in a standard affine chart containing the image of `x`. This is the converse
of `Projectivization.contMDiffAt_of_eventually_eq_mk`. -/
theorem exists_contMDiffAt_eventually_eq_mk {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℙ 𝕜 (Fin (n + 1) → 𝕜)} {x : M} {r : ℕ∞ω}
    (hf : ContMDiffAt I 𝓘(𝕜, Fin n → 𝕜) r f x) :
    ∃ F : M → Fin (n + 1) → 𝕜, ContMDiffAt I 𝓘(𝕜, Fin (n + 1) → 𝕜) r F x ∧
      ∀ᶠ y in 𝓝 x, ∃ hy : F y ≠ 0, f y = mk 𝕜 (F y) hy := by
  obtain ⟨i, hi⟩ := exists_mem_affineOpen (f x)
  have hU := (isOpen_affineOpen (K := 𝕜) i).mem_nhds hi
  refine ⟨fun y ↦ Fin.insertNth (α := fun _ ↦ 𝕜) i 1 (affineChart i (f y)),
    ((contMDiffOn_insertNth_affineChart i r).contMDiffAt hU).comp x hf, ?_⟩
  filter_upwards [hf.continuousAt.preimage_mem_nhds hU] with y hy
  exact ⟨Fin.insertNth_ne_zero_of_ne_zero one_ne_zero, ((affineChart i).left_inv
    (by rwa [affineChart_source])).symm.trans (affineChart_symm_apply i _)⟩


/-- **The cross product of the projective plane is `C^r` off the diagonal.** The map
`(v, w) ↦ cross v w` sending two points of `ℙ 𝕜 (Fin 3 → 𝕜)` to the point spanned by the cross
product of their homogeneous coordinates is `C^r` at every pair of distinct points; for `r = ω`
it is analytic there. Over `ℂ` it is holomorphic: dually, it sends two distinct lines of `ℂℙ²` to
their intersection point. -/
theorem contMDiffAt_cross [DecidableEq 𝕜] {v w : ℙ 𝕜 (Fin 3 → 𝕜)} (hvw : v ≠ w) {r : ℕ∞ω} :
    ContMDiffAt (𝓘(𝕜, Fin 2 → 𝕜).prod 𝓘(𝕜, Fin 2 → 𝕜)) 𝓘(𝕜, Fin 2 → 𝕜) r
      (fun p : ℙ 𝕜 (Fin 3 → 𝕜) × ℙ 𝕜 (Fin 3 → 𝕜) ↦ cross p.1 p.2) (v, w) := by
  obtain ⟨F, hF, hFe⟩ := exists_contMDiffAt_eventually_eq_mk
    (contMDiffAt_fst (I := 𝓘(𝕜, Fin 2 → 𝕜)) (J := 𝓘(𝕜, Fin 2 → 𝕜)) (n := r) (p := (v, w)))
  obtain ⟨G, hG, hGe⟩ := exists_contMDiffAt_eventually_eq_mk
    (contMDiffAt_snd (I := 𝓘(𝕜, Fin 2 → 𝕜)) (J := 𝓘(𝕜, Fin 2 → 𝕜)) (n := r) (p := (v, w)))
  have hcross : ContDiff 𝕜 r fun p : (Fin 3 → 𝕜) × (Fin 3 → 𝕜) ↦ crossProduct p.1 p.2 := by
    simp only [cross_apply]
    exact contDiff_pi.2 fun i ↦ by
      fin_cases i <;> simp only [Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        fun_prop
  have hH : ContMDiffAt (𝓘(𝕜, Fin 2 → 𝕜).prod 𝓘(𝕜, Fin 2 → 𝕜)) 𝓘(𝕜, Fin 3 → 𝕜) r
      (fun p ↦ crossProduct (F p) (G p)) (v, w) :=
    hcross.comp_contMDiffAt (hF.prodMk_space hG)
  have hne : crossProduct (F (v, w)) (G (v, w)) ≠ 0 := by
    obtain ⟨⟨hF0, hFv⟩, hG0, hGw⟩ := (hFe.and hGe).self_of_nhds
    exact fun h0 ↦ hvw (hFv.trans (((mk_eq_mk_iff_crossProduct_eq_zero hF0 hG0).2 h0).trans
      hGw.symm))
  refine contMDiffAt_of_eventually_eq_mk hH ?_
  filter_upwards [hFe, hGe, hH.continuousAt.eventually_ne hne] with p ⟨hp1, hFp⟩ ⟨hp2, hGp⟩ hne
  exact ⟨hne, by rw [hFp, hGp, cross_mk_of_cross_ne_zero hp1 hp2 hne]⟩

end Projectivization
