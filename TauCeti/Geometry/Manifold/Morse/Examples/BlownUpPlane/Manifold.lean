/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.LinearSlice
public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.FixedPoints
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.Projectivization.Map
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.LinearAlgebra.Projectivization.AffineChart

/-!
# The blown-up plane is a compact complex surface

The plane blown up at `[0 : 1 : 0]` is the incidence surface

`B = {([z₀ : z₁ : z₂], [w₀ : w₁]) | z₀ w₁ = z₂ w₀} ⊆ ℂP² × ℂP¹`

(`TauCeti.projectiveBlownUpPlane`). This file makes `B` a compact complex analytic surface, embedded
in `ℂP² × ℂP¹`, shows that its projection to `ℂP²` is biholomorphic away from the exceptional
sphere `E = {[0 : 1 : 0]} × ℂP¹`, and identifies `E` with `ℂP¹`. These are the manifold inputs of
the classical observation that the circle-invariant height of
`TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Basic` admits no invariant Morse–Smale
metric: that argument reads gradients tangent to `E`, inside the manifold `B`.

**The atlas.** In a product `U_i × V_j` of standard affine opens of `ℂP²` and `ℂP¹`, dividing the
incidence relation by `z_i w_j` writes `B` as the zero set of a polynomial in the affine coordinates
which is linear, with coefficient `±1`, in one of them. So `B` is a graph there, and the ambient
affine coordinates followed by a polynomial change of coordinates of `ℂ³` flatten it onto
`ℂ² × {0}`. Four such products cover `B`:

* `U₁ × V₀`, where `B` is `z₂/z₁ = (z₀/z₁)(w₁/w₀)`, with coordinates `(u, v) = (z₀/z₁, w₁/w₀)`;
* `U₁ × V₁`, where `B` is `z₀/z₁ = (w₀/w₁)(z₂/z₁)`, with coordinates `(s, w) = (w₀/w₁, z₂/z₁)`;
* `U₀ × V₀`, where `B` is `w₁/w₀ = z₂/z₀`, with coordinates `(x, y) = (z₁/z₀, z₂/z₀)`;
* `U₂ × V₁`, where `B` is `w₀/w₁ = z₀/z₂`, with coordinates `(x, y) = (z₀/z₂, z₁/z₂)`.

The first two are the two blowup charts over `z₁ ≠ 0`, around the lower and upper poles of `E`;
the last two cover the points with `z₁ = 0`, where the incidence relation forces `w₀ ≠ 0` when
`z₀ ≠ 0` and `w₁ ≠ 0` when `z₂ ≠ 0`. The inverse charts are the parametrizations
`TauCeti.blownUpPlaneLowerPoleChart`, `TauCeti.blownUpPlaneUpperPoleChart`,
`TauCeti.blownUpPlaneMinChart` and `TauCeti.blownUpPlaneMaxChart` read in `ℂP² × ℂP¹`
(for instance `TauCeti.coe_chartAt_blownUpPlaneLowerPole_symm`), so the Hessians computed in those
coordinates are Hessians in charts of the manifold `B`. The induced atlas
(`TauCeti.linearSliceChartedSpace`) makes `B` an analytic manifold modelled on `ℂ × ℂ`, and its
inclusion into `ℂP² × ℂP¹` an analytic embedding
(`TauCeti.isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane`), so a map into `B` is analytic
exactly when it is analytic into `ℂP² × ℂP¹` (`Manifold.IsSmoothEmbedding.contMDiff_iff_comp`).

**The blow-down.** Away from the centre `c = [0 : 1 : 0]`, the point `[z₀ : z₁ : z₂]` determines
the unique point `[z₀ : z₂]` of `ℂP¹` with `([z₀ : z₁ : z₂], [z₀ : z₂]) ∈ B`, its projection from
the centre (`Projectivization.linearProjection` of `TauCeti.blownUpPlaneCenterProjection`). The
projection `B → ℂP²` restricts to a biholomorphism from the complement of `E` onto `ℂP² ∖ {c}`,
with inverse the lift `x ↦ (x, [z₀ : z₂])` (`TauCeti.blownUpPlaneBlowDown`,
`TauCeti.blownUpPlaneLift`).

**The exceptional sphere.** The map `w ↦ (c, w)` from `ℂP¹` to `B` is analytic
(`TauCeti.contMDiff_blownUpPlaneExceptionalSphereEmbedding`) and a topological closed embedding
with image `E` (`TauCeti.isClosedEmbedding_blownUpPlaneExceptionalSphereEmbedding`,
`TauCeti.range_blownUpPlaneExceptionalSphereEmbedding`).

**The circle action.** Each rotation of the circle action is induced by linear automorphisms of the
homogeneous coordinates, so it is holomorphic on `ℂP² × ℂP¹`
(`TauCeti.contMDiff_projectiveBlownUpPlaneCircleAction`) and restricts to a diffeomorphism of the
underlying real manifold of `B` (`TauCeti.projectiveBlownUpPlaneCircleDiffeomorph`).

## Main declarations

* `TauCeti.projectiveBlownUpPlaneChartedSpace` (the instance
  `TauCeti.instChartedSpaceProjectiveBlownUpPlane`) and
  `TauCeti.instIsManifoldProjectiveBlownUpPlane`: the analytic structure of `B`, which is also a
  compact space. `TauCeti.instIsManifoldRealProjectiveBlownUpPlane` is the underlying real-analytic
  structure.
* `TauCeti.isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane`: `B` is an embedded complex
  submanifold of `ℂP² × ℂP¹`.
* `TauCeti.coe_chartAt_blownUpPlaneLowerPole_symm` and its three analogues: the charts of `B` at
  the four fixed points of the circle action.
* `TauCeti.blownUpPlaneBlowDown`: the projection to `ℂP²` as a biholomorphism off `E`.
* `TauCeti.blownUpPlaneExceptionalSphereEmbedding`: the parametrization of the exceptional sphere
  by `ℂP¹`, an analytic map and a topological closed embedding.
* `TauCeti.projectiveBlownUpPlaneCircleDiffeomorph`: the circle action by diffeomorphisms of `B`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §4 (the
  blow-up of a point of a surface and its affine charts).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Chapter 7 (complex blowing up).
-/

public section

open Set Function Projectivization Topology
open scoped LinearAlgebra.Projectivization Manifold ContDiff

namespace TauCeti

/-! ### Ambient slice charts -/

section SliceChart

variable (Ψ : (Fin 2 → ℂ) × (Fin 1 → ℂ) ≃ₜ (ℂ × ℂ) × ℂ)

/-- The chart of `ℂP² × ℂP¹` given by the product of the standard affine charts `i` and `j`,
followed by a change of coordinates `Ψ` of `ℂ³`. -/
private noncomputable def sliceChart (i : Fin 3) (j : Fin 2) :
    OpenPartialHomeomorph (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ((ℂ × ℂ) × ℂ) :=
  ((affineOpenPartialHomeomorph i).prod (affineOpenPartialHomeomorph j)).transHomeomorph Ψ

private theorem sliceChart_source (i : Fin 3) (j : Fin 2) :
    (sliceChart Ψ i j).source = affineOpen i ×ˢ affineOpen j := by
  simp [sliceChart, affineOpenPartialHomeomorph_toPartialEquiv]

private theorem sliceChart_target (i : Fin 3) (j : Fin 2) : (sliceChart Ψ i j).target = univ := by
  simp [sliceChart, affineOpenPartialHomeomorph_toPartialEquiv]

private theorem coe_sliceChart (i : Fin 3) (j : Fin 2) :
    ⇑(sliceChart Ψ i j) = Ψ ∘ Prod.map (affineChart i) (affineChart j) := by
  funext x
  simp only [sliceChart, OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
    OpenPartialHomeomorph.prod_apply, coe_affineOpenPartialHomeomorph, Prod.map_apply']

private theorem coe_sliceChart_symm (i : Fin 3) (j : Fin 2) :
    ⇑(sliceChart Ψ i j).symm = Prod.map (affineChart i).symm (affineChart j).symm ∘ Ψ.symm := by
  funext x
  simp only [sliceChart, OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply,
    OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_apply,
    coe_affineOpenPartialHomeomorph_symm, Prod.map_apply']

private theorem contMDiffOn_sliceChart (i : Fin 3) (j : Fin 2) (hΨ : ContDiff ℂ ω Ψ)
    (r : ℕ∞ω) :
    ContMDiffOn (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) 𝓘(ℂ, (ℂ × ℂ) × ℂ) r (sliceChart Ψ i j)
      (sliceChart Ψ i j).source := by
  have h : ContMDiff 𝓘(ℂ, (Fin 2 → ℂ) × (Fin 1 → ℂ)) 𝓘(ℂ, (ℂ × ℂ) × ℂ) r Ψ :=
    (hΨ.of_le le_top).contMDiff
  rw [coe_sliceChart, sliceChart_source]
  exact h.comp_contMDiffOn
    (((contMDiffOn_affineChart i r).comp contMDiff_fst.contMDiffOn
        fun _ hx ↦ (mem_prod.1 hx).1).prodMk_space
      ((contMDiffOn_affineChart j r).comp contMDiff_snd.contMDiffOn
        fun _ hx ↦ (mem_prod.1 hx).2))

private theorem contMDiff_sliceChart_symm (i : Fin 3) (j : Fin 2) (hΨ : ContDiff ℂ ω Ψ.symm)
    (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, (ℂ × ℂ) × ℂ) (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) r
      (sliceChart Ψ i j).symm := by
  rw [coe_sliceChart_symm]
  exact ((contMDiff_affineChart_symm i r).comp
      (contDiff_fst.comp (hΨ.of_le le_top)).contMDiff).prodMk
    ((contMDiff_affineChart_symm j r).comp (contDiff_snd.comp (hΨ.of_le le_top)).contMDiff)

end SliceChart

/-! ### The four coordinate changes -/

/-- A map into `ℂ² × ℂ` whose two vector components are given by polynomial entries is analytic;
this covers the inverses of the four coordinate changes. -/
private theorem contDiff_vecCons_prod {f₀ f₁ g : (ℂ × ℂ) × ℂ → ℂ} (h₀ : ContDiff ℂ ω f₀)
    (h₁ : ContDiff ℂ ω f₁) (hg : ContDiff ℂ ω g) :
    ContDiff ℂ ω fun q ↦ ((![f₀ q, f₁ q], ![g q]) : (Fin 2 → ℂ) × (Fin 1 → ℂ)) := by
  refine .prodMk (contDiff_pi.2 fun k ↦ ?_) (contDiff_pi.2 fun k ↦ ?_)
  · fin_cases k <;> simpa
  · fin_cases k; simpa

/-- The coordinate change of the lower pole chart on `U₁ × V₀`, in the affine coordinates
`(a, b) = (z₀/z₁, z₂/z₁)` and `v = w₁/w₀`: it keeps `(u, v) = (a, v)` and records the incidence
equation `a v - b`. -/
@[simps apply symm_apply]
private noncomputable def lowerPoleCoord : (Fin 2 → ℂ) × (Fin 1 → ℂ) ≃ₜ (ℂ × ℂ) × ℂ where
  toFun p := ((p.1 0, p.2 0), p.1 0 * p.2 0 - p.1 1)
  invFun q := (![q.1.1, q.1.1 * q.1.2 - q.2], ![q.1.2])
  left_inv p := by
    ext k
    · fin_cases k <;> simp
    · fin_cases k; simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := (contDiff_vecCons_prod (by fun_prop) (by fun_prop) (by fun_prop)).continuous

/-- The coordinate change of the upper pole chart on `U₁ × V₁`, in the affine coordinates
`(a, b) = (z₀/z₁, z₂/z₁)` and `s = w₀/w₁`: it keeps `(s, w) = (s, b)` and records the incidence
equation `a - s b`. -/
@[simps apply symm_apply]
private noncomputable def upperPoleCoord : (Fin 2 → ℂ) × (Fin 1 → ℂ) ≃ₜ (ℂ × ℂ) × ℂ where
  toFun p := ((p.2 0, p.1 1), p.1 0 - p.2 0 * p.1 1)
  invFun q := (![q.1.1 * q.1.2 + q.2, q.1.2], ![q.1.1])
  left_inv p := by
    ext k
    · fin_cases k <;> simp
    · fin_cases k; simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := (contDiff_vecCons_prod (by fun_prop) (by fun_prop) (by fun_prop)).continuous

/-- The coordinate change on `U₀ × V₀`, in the affine coordinates `(x, y) = (z₁/z₀, z₂/z₀)` and
`v = w₁/w₀`: it keeps `(x, y)` and records the incidence equation `v - y`. -/
@[simps apply symm_apply]
private noncomputable def minCoord : (Fin 2 → ℂ) × (Fin 1 → ℂ) ≃ₜ (ℂ × ℂ) × ℂ where
  toFun p := ((p.1 0, p.1 1), p.2 0 - p.1 1)
  invFun q := (![q.1.1, q.1.2], ![q.1.2 + q.2])
  left_inv p := by
    ext k
    · fin_cases k <;> simp
    · fin_cases k; simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := (contDiff_vecCons_prod (by fun_prop) (by fun_prop) (by fun_prop)).continuous

/-- The coordinate change on `U₂ × V₁`, in the affine coordinates `(x, y) = (z₀/z₂, z₁/z₂)` and
`s = w₀/w₁`: it keeps `(x, y)` and records the incidence equation `x - s`. -/
@[simps apply symm_apply]
private noncomputable def maxCoord : (Fin 2 → ℂ) × (Fin 1 → ℂ) ≃ₜ (ℂ × ℂ) × ℂ where
  toFun p := ((p.1 0, p.1 1), p.1 0 - p.2 0)
  invFun q := (![q.1.1, q.1.2], ![q.1.1 - q.2])
  left_inv p := by
    ext k
    · fin_cases k <;> simp
    · fin_cases k; simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := (contDiff_vecCons_prod (by fun_prop) (by fun_prop) (by fun_prop)).continuous

private theorem contDiff_lowerPoleCoord : ContDiff ℂ ω lowerPoleCoord := by
  rw [show ⇑lowerPoleCoord = _ from funext lowerPoleCoord_apply]
  fun_prop

private theorem contDiff_upperPoleCoord : ContDiff ℂ ω upperPoleCoord := by
  rw [show ⇑upperPoleCoord = _ from funext upperPoleCoord_apply]
  fun_prop

private theorem contDiff_minCoord : ContDiff ℂ ω minCoord := by
  rw [show ⇑minCoord = _ from funext minCoord_apply]
  fun_prop

private theorem contDiff_maxCoord : ContDiff ℂ ω maxCoord := by
  rw [show ⇑maxCoord = _ from funext maxCoord_apply]
  fun_prop

private theorem contDiff_lowerPoleCoord_symm : ContDiff ℂ ω lowerPoleCoord.symm :=
  contDiff_vecCons_prod (by fun_prop) (by fun_prop) (by fun_prop)

private theorem contDiff_upperPoleCoord_symm : ContDiff ℂ ω upperPoleCoord.symm :=
  contDiff_vecCons_prod (by fun_prop) (by fun_prop) (by fun_prop)

private theorem contDiff_minCoord_symm : ContDiff ℂ ω minCoord.symm :=
  contDiff_vecCons_prod (by fun_prop) (by fun_prop) (by fun_prop)

private theorem contDiff_maxCoord_symm : ContDiff ℂ ω maxCoord.symm :=
  contDiff_vecCons_prod (by fun_prop) (by fun_prop) (by fun_prop)

/-! ### The incidence relation in affine coordinates -/

private theorem insertNth_zero_three (a : Fin 2 → ℂ) :
    Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin 3) 1 a = ![1, a 0, a 1] := by
  funext k; fin_cases k <;> rfl

private theorem insertNth_one_three (a : Fin 2 → ℂ) :
    Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 3) 1 a = ![a 0, 1, a 1] := by
  funext k; fin_cases k <;> rfl

private theorem insertNth_two_three (a : Fin 2 → ℂ) :
    Fin.insertNth (α := fun _ ↦ ℂ) (2 : Fin 3) 1 a = ![a 0, a 1, 1] := by
  funext k; fin_cases k <;> rfl

private theorem insertNth_zero_two (b : Fin 1 → ℂ) :
    Fin.insertNth (α := fun _ ↦ ℂ) (0 : Fin 2) 1 b = ![1, b 0] := by
  funext k; fin_cases k <;> rfl

private theorem insertNth_one_two (b : Fin 1 → ℂ) :
    Fin.insertNth (α := fun _ ↦ ℂ) (1 : Fin 2) 1 b = ![b 0, 1] := by
  funext k; fin_cases k <;> rfl

/-- In the product of the standard affine charts `i` and `j`, the blown-up plane is cut out by the
incidence relation of the homogeneous coordinates normalized in those charts. -/
private theorem mem_projectiveBlownUpPlane_iff_of_mem {i : Fin 3} {j : Fin 2}
    {y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)} (hy : y ∈ affineOpen i ×ˢ affineOpen j) :
    y ∈ projectiveBlownUpPlane ↔
      Fin.insertNth (α := fun _ ↦ ℂ) i 1 (affineChart i y.1) 0 *
          Fin.insertNth (α := fun _ ↦ ℂ) j 1 (affineChart j y.2) 1 =
        Fin.insertNth (α := fun _ ↦ ℂ) i 1 (affineChart i y.1) 2 *
          Fin.insertNth (α := fun _ ↦ ℂ) j 1 (affineChart j y.2) 0 := by
  obtain ⟨y₁, y₂⟩ := y
  obtain ⟨h₁, h₂⟩ := mem_prod.1 hy
  have e₁ : (affineChart i).symm (affineChart i y₁) = y₁ :=
    (affineChart i).left_inv (by rwa [affineChart_source])
  have e₂ : (affineChart j).symm (affineChart j y₂) = y₂ :=
    (affineChart j).left_inv (by rwa [affineChart_source])
  conv_lhs => rw [← e₁, ← e₂]
  rw [affineChart_symm_apply, affineChart_symm_apply, mk_mem_projectiveBlownUpPlane_iff,
    mem_blownUpPlane_iff]
  simp [Fin.insertNth_one_ne_zero]

/-- A product chart flattens the blown-up plane when the second component of its coordinate change
is a defining equation of the incidence relation in the affine coordinates. -/
private theorem isSliceChart_sliceChart {Ψ : (Fin 2 → ℂ) × (Fin 1 → ℂ) ≃ₜ (ℂ × ℂ) × ℂ}
    {i : Fin 3} {j : Fin 2}
    (h : ∀ a b, Fin.insertNth (α := fun _ ↦ ℂ) i 1 a 0 * Fin.insertNth (α := fun _ ↦ ℂ) j 1 b 1 =
        Fin.insertNth (α := fun _ ↦ ℂ) i 1 a 2 * Fin.insertNth (α := fun _ ↦ ℂ) j 1 b 0 ↔
      (Ψ (a, b)).2 = 0) :
    IsSliceChart (sliceChart Ψ i j) ((univ : Set (ℂ × ℂ)) ×ˢ ({0} : Set ℂ))
      projectiveBlownUpPlane := by
  refine isSliceChart_iff.2 fun ⟨y₁, y₂⟩ hy ↦ ?_
  rw [sliceChart_source] at hy
  rw [mem_projectiveBlownUpPlane_iff_of_mem hy, h, coe_sliceChart]
  simp only [Function.comp_apply, Prod.map_apply, mem_prod, mem_univ, mem_singleton_iff, true_and]

/-! ### The atlas -/

/-- The lower pole chart `(u, v)` on `U₁ × V₀`. -/
private noncomputable abbrev lowerPoleSliceChart :
    OpenPartialHomeomorph (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ((ℂ × ℂ) × ℂ) :=
  sliceChart lowerPoleCoord 1 0

/-- The upper pole chart `(s, w)` on `U₁ × V₁`. -/
private noncomputable abbrev upperPoleSliceChart :
    OpenPartialHomeomorph (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ((ℂ × ℂ) × ℂ) :=
  sliceChart upperPoleCoord 1 1

/-- The chart `(x, y)` on `U₀ × V₀`, around `([1 : 0 : 0], [1 : 0])`. -/
private noncomputable abbrev minSliceChart :
    OpenPartialHomeomorph (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ((ℂ × ℂ) × ℂ) :=
  sliceChart minCoord 0 0

/-- The chart `(x, y)` on `U₂ × V₁`, around `([0 : 0 : 1], [0 : 1])`. -/
private noncomputable abbrev maxSliceChart :
    OpenPartialHomeomorph (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ((ℂ × ℂ) × ℂ) :=
  sliceChart maxCoord 2 1

open scoped Classical in
/-- The slice chart used at a point `x`: the lower pole chart where `z₁ ≠ 0` and `w₀ ≠ 0`, the
upper pole chart where `z₁ ≠ 0` and `w₀ = 0`, and otherwise the chart on `U₀ × V₀` or on
`U₂ × V₁`, according to whether `z₀ ≠ 0`. -/
private noncomputable def chartOf (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :
    OpenPartialHomeomorph (ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ((ℂ × ℂ) × ℂ) :=
  if x.1 ∈ affineOpen 1 then
    if x.2 ∈ affineOpen 0 then lowerPoleSliceChart else upperPoleSliceChart
  else if x.1 ∈ affineOpen 0 then minSliceChart else maxSliceChart

private theorem isSliceChart_chartOf (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :
    IsSliceChart (chartOf x) ((univ : Set (ℂ × ℂ)) ×ˢ ({0} : Set ℂ)) projectiveBlownUpPlane := by
  unfold chartOf
  split_ifs
  · refine isSliceChart_sliceChart fun a b ↦ ?_
    rw [insertNth_one_three, insertNth_zero_two]
    simp [lowerPoleCoord, sub_eq_zero]
  · refine isSliceChart_sliceChart fun a b ↦ ?_
    rw [insertNth_one_three, insertNth_one_two]
    simp [upperPoleCoord, sub_eq_zero, mul_comm]
  · refine isSliceChart_sliceChart fun a b ↦ ?_
    rw [insertNth_zero_three, insertNth_zero_two]
    simp [minCoord, sub_eq_zero]
  · refine isSliceChart_sliceChart fun a b ↦ ?_
    rw [insertNth_two_three, insertNth_one_two]
    simp [maxCoord, sub_eq_zero]

private theorem chartOf_target (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :
    (chartOf x).target = univ := by
  unfold chartOf
  split_ifs <;> exact sliceChart_target _ _ _

/-- Each point of the blown-up plane lies in the source of its chart. When `z₁ = 0`, the incidence
relation `z₀ w₁ = z₂ w₀` forces `w₀ ≠ 0` if `z₀ ≠ 0`, and `w₁ ≠ 0` if `z₀ = 0`. -/
private theorem mem_chartOf_source {x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)}
    (hx : x ∈ projectiveBlownUpPlane) : x ∈ (chartOf x).source := by
  obtain ⟨hz, hw, hzw⟩ := mem_blownUpPlane_iff.1 (mem_projectiveBlownUpPlane_iff.1 hx)
  have hw' : x.2.rep 0 ≠ 0 ∨ x.2.rep 1 ≠ 0 := by
    simpa [Function.ne_iff, Fin.exists_fin_two] using hw
  have hz' : x.1.rep 0 ≠ 0 ∨ x.1.rep 1 ≠ 0 ∨ x.1.rep 2 ≠ 0 := by
    simpa [Function.ne_iff, Fin.exists_fin_succ] using hz
  unfold chartOf
  simp only [mem_affineOpen_iff] at *
  split_ifs with h₁ h₂ h₃ <;>
    simp only [sliceChart_source, mem_prod, mem_affineOpen_iff]
  · exact ⟨h₁, h₂⟩
  · exact ⟨h₁, hw'.resolve_left h₂⟩
  · refine ⟨h₃, fun h₄ ↦ ?_⟩
    rw [h₄, mul_zero] at hzw
    exact hw (funext fun k ↦ by fin_cases k <;> simp_all)
  · refine ⟨by tauto, fun h₄ ↦ ?_⟩
    rw [h₄, mul_zero] at hzw
    exact hw (funext fun k ↦ by fin_cases k <;> simp_all)

private theorem contMDiffOn_chartOf (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) (r : ℕ∞ω) :
    ContMDiffOn (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) 𝓘(ℂ, (ℂ × ℂ) × ℂ) r (chartOf x)
      (chartOf x).source := by
  unfold chartOf
  split_ifs
  exacts [contMDiffOn_sliceChart _ _ _ contDiff_lowerPoleCoord r,
    contMDiffOn_sliceChart _ _ _ contDiff_upperPoleCoord r,
    contMDiffOn_sliceChart _ _ _ contDiff_minCoord r,
    contMDiffOn_sliceChart _ _ _ contDiff_maxCoord r]

private theorem contMDiff_chartOf_symm (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, (ℂ × ℂ) × ℂ) (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) r (chartOf x).symm := by
  unfold chartOf
  split_ifs
  exacts [contMDiff_sliceChart_symm _ _ _ contDiff_lowerPoleCoord_symm r,
    contMDiff_sliceChart_symm _ _ _ contDiff_upperPoleCoord_symm r,
    contMDiff_sliceChart_symm _ _ _ contDiff_minCoord_symm r,
    contMDiff_sliceChart_symm _ _ _ contDiff_maxCoord_symm r]

private theorem hsmooth_chartOf (r : ℕ∞ω) (x : projectiveBlownUpPlane) :
    ∀ z ∈ (chartOf x).source, ContMDiffAt (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ))
      𝓘(ℂ, (ℂ × ℂ) × ℂ) r (chartOf x) z :=
  fun _ hz ↦ (contMDiffOn_chartOf x r).contMDiffAt ((chartOf x).open_source.mem_nhds hz)

private theorem hinv_chartOf (r : ℕ∞ω) (x : projectiveBlownUpPlane) :
    ∀ z ∈ (chartOf x).target, ContMDiffAt 𝓘(ℂ, (ℂ × ℂ) × ℂ)
      (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) r (chartOf x).symm z :=
  fun _ _ ↦ (contMDiff_chartOf_symm x r).contMDiffAt

/-- **The atlas of the blown-up plane**, modelled on `ℂ × ℂ`: the charts induced by the four
product charts of `ℂP² × ℂP¹` that flatten `B` (the lower and upper pole blowup charts over
`z₁ ≠ 0`, and the charts around `([1 : 0 : 0], [1 : 0])` and `([0 : 0 : 1], [0 : 1])`). -/
@[instance_reducible]
noncomputable def projectiveBlownUpPlaneChartedSpace :
    ChartedSpace (ℂ × ℂ) projectiveBlownUpPlane :=
  linearSliceChartedSpace (fun x ↦ chartOf x) (fun x ↦ isSliceChart_chartOf x)
    (fun x ↦ mem_chartOf_source x.property)

-- An instance body is exposed to importing modules, so it cannot name the private charts above;
-- the atlas is therefore the unexposed definition `projectiveBlownUpPlaneChartedSpace`.
noncomputable instance instChartedSpaceProjectiveBlownUpPlane :
    ChartedSpace (ℂ × ℂ) projectiveBlownUpPlane :=
  projectiveBlownUpPlaneChartedSpace

/-- **The blown-up plane is a complex analytic surface**: its atlas has analytic transition maps,
so it is a `C^r` manifold over `ℂ` for every `r`, including `ω`. -/
instance instIsManifoldProjectiveBlownUpPlane (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, ℂ × ℂ) r projectiveBlownUpPlane :=
  isManifold_linearSliceChartedSpace _ _ (hsmooth_chartOf r) (hinv_chartOf r) _

/-- **The underlying real manifold of the blown-up plane.** With the same charts, `B` is a real
`C^r` manifold modelled on `ℂ × ℂ` for every `r`, real-analytic for `r = ω`. -/
instance instIsManifoldRealProjectiveBlownUpPlane (r : ℕ∞ω) :
    IsManifold 𝓘(ℝ, ℂ × ℂ) r projectiveBlownUpPlane :=
  (instIsManifoldProjectiveBlownUpPlane r).restrictScalars ℝ

instance instCompactSpaceProjectiveBlownUpPlane : CompactSpace projectiveBlownUpPlane :=
  isCompact_iff_compactSpace.1 isCompact_projectiveBlownUpPlane

/-- **The blown-up plane is an embedded complex submanifold of `ℂP² × ℂP¹`**: its inclusion is a
`C^r` embedding for every `r`, analytic for `r = ω`. -/
theorem isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane (r : ℕ∞ω) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) r
      (Subtype.val : projectiveBlownUpPlane → ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :=
  isSmoothEmbedding_subtypeVal_linearSliceChartedSpace (fun x ↦ chartOf x)
    (fun x ↦ isSliceChart_chartOf x)
    (fun _ ↦ (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm.prodCongr
      (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)
    (fun x ↦ contMDiffOn_chartOf x r) (fun x ↦ (contMDiff_chartOf_symm x r).contMDiffOn)
    (fun x ↦ mem_chartOf_source x.property)

/-! ### The charts at the fixed points of the circle action -/

private theorem chartAt_eq (x : projectiveBlownUpPlane) :
    chartAt (ℂ × ℂ) x =
      linearSliceChart (fun x ↦ chartOf x) (fun x ↦ isSliceChart_chartOf x) x :=
  linearSliceChartedSpace_chartAt _ _ (fun x ↦ mem_chartOf_source x.property) x

/-- The inverse of the chart of the blown-up plane at a point is the inverse of its ambient slice
chart on the slice `ℂ² × {0}`. -/
private theorem coe_chartAt_symm (x : projectiveBlownUpPlane) (q : ℂ × ℂ) :
    ((chartAt (ℂ × ℂ) x).symm q : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) = (chartOf x).symm (q, 0) := by
  rw [chartAt_eq, coe_linearSliceChart_symm_apply _ _ x (by rw [chartOf_target]; exact mem_univ _)]

private theorem chartAt_apply (x y : projectiveBlownUpPlane) :
    chartAt (ℂ × ℂ) x y = (chartOf x y).1 := by
  rw [chartAt_eq, linearSliceChart_apply]

/-- Every chart of the blown-up plane is defined on all of `ℂ × ℂ`: the coordinate changes of the
four ambient slice charts are polynomial automorphisms of `ℂ³`. -/
@[simp]
theorem chartAt_projectiveBlownUpPlane_target (x : projectiveBlownUpPlane) :
    (chartAt (ℂ × ℂ) x).target = univ := by
  rw [chartAt_eq, linearSliceChart_target, chartOf_target, preimage_univ]

private theorem chartOf_lowerPole : chartOf blownUpPlaneLowerPole = lowerPoleSliceChart := by
  simp [chartOf, blownUpPlaneLowerPole_def]

private theorem chartOf_upperPole : chartOf blownUpPlaneUpperPole = upperPoleSliceChart := by
  simp [chartOf, blownUpPlaneUpperPole_def]

private theorem chartOf_minPoint : chartOf blownUpPlaneMinPoint = minSliceChart := by
  simp [chartOf, blownUpPlaneMinPoint_def]

private theorem chartOf_maxPoint : chartOf blownUpPlaneMaxPoint = maxSliceChart := by
  simp [chartOf, blownUpPlaneMaxPoint_def]

/-- **The chart of the blown-up plane at the lower pole** `([0 : 1 : 0], [1 : 0])` of the
exceptional sphere is the inverse of the blowup chart `(u, v) ↦ ([u : 1 : u v], [1 : v])`. -/
theorem coe_chartAt_blownUpPlaneLowerPole_symm (q : ℂ × ℂ) :
    ((chartAt (ℂ × ℂ) (⟨blownUpPlaneLowerPole, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane)).symm q : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      (mk ℂ (blownUpPlaneLowerPoleChart q).1 (by simp),
        mk ℂ (blownUpPlaneLowerPoleChart q).2
          (by simp)) := by
  rw [coe_chartAt_symm, chartOf_lowerPole, coe_sliceChart_symm]
  simp [lowerPoleCoord_symm_apply, insertNth_one_three]

/-- **The chart of the blown-up plane at the upper pole** `([0 : 1 : 0], [0 : 1])` of the
exceptional sphere is the inverse of the blowup chart `(s, w) ↦ ([s w : 1 : w], [s : 1])`. -/
theorem coe_chartAt_blownUpPlaneUpperPole_symm (q : ℂ × ℂ) :
    ((chartAt (ℂ × ℂ) (⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane)).symm q : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      (mk ℂ (blownUpPlaneUpperPoleChart q).1 (by simp),
        mk ℂ (blownUpPlaneUpperPoleChart q).2
          (by simp)) := by
  rw [coe_chartAt_symm, chartOf_upperPole, coe_sliceChart_symm]
  simp [upperPoleCoord_symm_apply, insertNth_one_three, insertNth_one_two]

/-- **The chart of the blown-up plane at `([1 : 0 : 0], [1 : 0])`** is the inverse of
`(x, y) ↦ ([1 : x : y], [1 : y])`. -/
theorem coe_chartAt_blownUpPlaneMinPoint_symm (q : ℂ × ℂ) :
    ((chartAt (ℂ × ℂ) (⟨blownUpPlaneMinPoint, blownUpPlaneMinPoint_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane)).symm q : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      (mk ℂ (blownUpPlaneMinChart q).1 (by simp),
        mk ℂ (blownUpPlaneMinChart q).2 (by simp)) := by
  rw [coe_chartAt_symm, chartOf_minPoint, coe_sliceChart_symm]
  simp [minCoord_symm_apply]

/-- **The chart of the blown-up plane at `([0 : 0 : 1], [0 : 1])`** is the inverse of
`(x, y) ↦ ([x : y : 1], [x : 1])`. -/
theorem coe_chartAt_blownUpPlaneMaxPoint_symm (q : ℂ × ℂ) :
    ((chartAt (ℂ × ℂ) (⟨blownUpPlaneMaxPoint, blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane)).symm q : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      (mk ℂ (blownUpPlaneMaxChart q).1 (by simp),
        mk ℂ (blownUpPlaneMaxChart q).2 (by simp)) := by
  rw [coe_chartAt_symm, chartOf_maxPoint, coe_sliceChart_symm]
  simp [maxCoord_symm_apply, insertNth_two_three, insertNth_one_two]

/-- The chart of the blown-up plane at the lower pole is centred there. -/
@[simp]
theorem chartAt_blownUpPlaneLowerPole_self :
    chartAt (ℂ × ℂ) (⟨blownUpPlaneLowerPole, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane) ⟨blownUpPlaneLowerPole,
        blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ = 0 := by
  rw [chartAt_apply, chartOf_lowerPole, coe_sliceChart]
  simp [blownUpPlaneLowerPole_def, lowerPoleCoord]

/-- The chart of the blown-up plane at the upper pole is centred there. -/
@[simp]
theorem chartAt_blownUpPlaneUpperPole_self :
    chartAt (ℂ × ℂ) (⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane) ⟨blownUpPlaneUpperPole,
        blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ = 0 := by
  rw [chartAt_apply, chartOf_upperPole, coe_sliceChart]
  simp [blownUpPlaneUpperPole_def, upperPoleCoord]

/-- The chart of the blown-up plane at `([1 : 0 : 0], [1 : 0])` is centred there. -/
@[simp]
theorem chartAt_blownUpPlaneMinPoint_self :
    chartAt (ℂ × ℂ) (⟨blownUpPlaneMinPoint, blownUpPlaneMinPoint_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane) ⟨blownUpPlaneMinPoint,
        blownUpPlaneMinPoint_mem_projectiveBlownUpPlane⟩ = 0 := by
  rw [chartAt_apply, chartOf_minPoint, coe_sliceChart]
  simp [blownUpPlaneMinPoint_def, minCoord]

/-- The chart of the blown-up plane at `([0 : 0 : 1], [0 : 1])` is centred there. -/
@[simp]
theorem chartAt_blownUpPlaneMaxPoint_self :
    chartAt (ℂ × ℂ) (⟨blownUpPlaneMaxPoint, blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane) ⟨blownUpPlaneMaxPoint,
        blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane⟩ = 0 := by
  rw [chartAt_apply, chartOf_maxPoint, coe_sliceChart]
  simp [blownUpPlaneMaxPoint_def, maxCoord]

/-! ### The blow-down -/

/-- The linear map `(z₀, z₁, z₂) ↦ (z₀, z₂)` from `ℂ³` to `ℂ²`, whose kernel is the line of the
centre `[0 : 1 : 0]` of the blow-up. Its map `Projectivization.linearProjection` is the projection
of `ℂP²` from the centre: it sends a point `[z₀ : z₁ : z₂]` other than the centre to the unique
point `[z₀ : z₂]` of `ℂP¹` paired with it in the blown-up plane
(`TauCeti.eq_linearProjection_blownUpPlaneCenterProjection`). Every point of `ℂP¹` is paired with
the centre. -/
noncomputable def blownUpPlaneCenterProjection : (Fin 3 → ℂ) →ₗ[ℂ] Fin 2 → ℂ :=
  LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 2]

@[simp]
theorem blownUpPlaneCenterProjection_apply (v : Fin 3 → ℂ) :
    blownUpPlaneCenterProjection v = ![v 0, v 2] := by
  funext k
  fin_cases k <;> simp [blownUpPlaneCenterProjection, LinearMap.pi_apply]

/-- The projection from the centre is defined at every point of `ℂP²` other than the centre. -/
private theorem mem_linearProjectionDomain_blownUpPlaneCenterProjection {x : ℙ ℂ (Fin 3 → ℂ)}
    (hx : x ≠ mk ℂ (Pi.single 1 1) (by simp)) :
    x ∈ linearProjectionDomain blownUpPlaneCenterProjection := by
  induction x using Projectivization.ind with | h z hz =>
  rw [mk_mem_linearProjectionDomain_iff, blownUpPlaneCenterProjection_apply]
  exact fun h ↦ hx (mem_blownUpPlaneExceptionalSphere_iff.1
    ((mk_mem_blownUpPlaneExceptionalSphere_iff hz (Classical.arbitrary _)).2
      ⟨congrFun h 0, congrFun h 1⟩))

/-- Every point of `ℂP²` is paired in the blown-up plane with its projection from the centre. -/
theorem prodMk_linearProjection_mem_projectiveBlownUpPlane (x : ℙ ℂ (Fin 3 → ℂ)) :
    (x, linearProjection blownUpPlaneCenterProjection x) ∈ projectiveBlownUpPlane := by
  induction x using Projectivization.ind with | h v hv =>
  by_cases h : blownUpPlaneCenterProjection v = 0
  · rw [blownUpPlaneCenterProjection_apply] at h
    rw [← mk_rep (linearProjection blownUpPlaneCenterProjection (mk ℂ v hv)),
      mk_mem_projectiveBlownUpPlane_iff, mem_blownUpPlane_iff]
    exact ⟨hv, rep_ne_zero _,
      by simp [show v 0 = 0 from congrFun h 0, show v 2 = 0 from congrFun h 1]⟩
  · rw [linearProjection_mk _ hv h, mk_mem_projectiveBlownUpPlane_iff, mem_blownUpPlane_iff]
    exact ⟨hv, h, by simp [mul_comm]⟩

/-- **Uniqueness of the lift away from the centre.** A point of the blown-up plane whose first
factor is not the centre `[0 : 1 : 0]` has second factor the projection of its first factor from
the centre: the incidence relation `z₀ w₁ = z₂ w₀` with `(z₀, z₂) ≠ 0` makes `(w₀, w₁)`
proportional to `(z₀, z₂)`. -/
theorem eq_linearProjection_blownUpPlaneCenterProjection
    {y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)} (hy : y ∈ projectiveBlownUpPlane)
    (hc : y.1 ≠ mk ℂ (Pi.single 1 1) (by simp)) :
    y.2 = linearProjection blownUpPlaneCenterProjection y.1 := by
  obtain ⟨y₁, y₂⟩ := y
  induction y₁ using Projectivization.ind with | h z hz =>
  induction y₂ using Projectivization.ind with | h w hw =>
  have h := (mk_mem_linearProjectionDomain_iff _ hz).1
    (mem_linearProjectionDomain_blownUpPlaneCenterProjection hc)
  rw [mk_mem_projectiveBlownUpPlane_iff, mem_blownUpPlane_iff] at hy
  obtain ⟨-, -, hzw⟩ := hy
  dsimp only at hzw ⊢
  rw [linearProjection_mk _ hz h, mk_eq_mk_iff', blownUpPlaneCenterProjection_apply]
  rw [blownUpPlaneCenterProjection_apply] at h
  by_cases h₀ : z 0 = 0
  · have h₂ : z 2 ≠ 0 := fun h₂ ↦ h (by ext k; fin_cases k <;> simp [h₀, h₂])
    have hw₀ : w 0 = 0 := by simpa [h₀, h₂] using hzw
    refine ⟨w 1 / z 2, ?_⟩
    ext k
    fin_cases k
    · simp [h₀, hw₀]
    · simp [div_mul_cancel₀ _ h₂]
  · refine ⟨w 0 / z 0, ?_⟩
    ext k
    fin_cases k
    · simp [div_mul_cancel₀ _ h₀]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
        smul_eq_mul]
      rw [div_mul_eq_mul_div, div_eq_iff h₀]
      linear_combination -hzw

/-- The lift `x ↦ (x, [z₀ : z₂])` of `ℂP²` to the blown-up plane, the inverse of the blow-down away
from the centre. -/
noncomputable def blownUpPlaneLift (x : ℙ ℂ (Fin 3 → ℂ)) : projectiveBlownUpPlane :=
  ⟨(x, linearProjection blownUpPlaneCenterProjection x),
    prodMk_linearProjection_mem_projectiveBlownUpPlane x⟩

@[simp]
theorem coe_blownUpPlaneLift (x : ℙ ℂ (Fin 3 → ℂ)) :
    (blownUpPlaneLift x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      (x, linearProjection blownUpPlaneCenterProjection x) :=
  (rfl)

/-- **The blow-down.** The projection of the blown-up plane to `ℂP²` restricts to a biholomorphism
from the complement of the exceptional sphere `E` onto the complement of the centre `[0 : 1 : 0]`,
with inverse `TauCeti.blownUpPlaneLift`; it is a `C^r` partial diffeomorphism for every `r`,
analytic for `r = ω`. Over the centre itself the projection collapses the whole sphere `E`. -/
noncomputable def blownUpPlaneBlowDown (r : ℕ∞ω) :
    PartialDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) projectiveBlownUpPlane (ℙ ℂ (Fin 3 → ℂ)) r where
  toFun x := (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).1
  invFun := blownUpPlaneLift
  source := Subtype.val ⁻¹' blownUpPlaneExceptionalSphereᶜ
  target := {mk ℂ (Pi.single 1 1) (by simp)}ᶜ
  map_source' _ hx h := hx (mem_blownUpPlaneExceptionalSphere_iff.2 h)
  map_target' _ hx h := hx (mem_blownUpPlaneExceptionalSphere_iff.1 h)
  left_inv' x hx := Subtype.ext (Prod.ext rfl
    (eq_linearProjection_blownUpPlaneCenterProjection x.property
      fun h ↦ hx (mem_blownUpPlaneExceptionalSphere_iff.2 h)).symm)
  right_inv' _ _ := rfl
  open_source :=
    (isClosed_blownUpPlaneExceptionalSphere.preimage continuous_subtypeVal).isOpen_compl
  open_target := isOpen_compl_singleton
  contMDiffOn_toFun :=
    (contMDiff_fst.comp
      (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane r).contMDiff).contMDiffOn
  contMDiffOn_invFun x hx :=
    ((isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane r).contMDiffAt_iff_comp.2
      (contMDiffAt_id.prodMk ((contMDiffOn_linearProjection _ r).contMDiffAt
        ((isOpen_linearProjectionDomain (LinearMap.continuous_on_pi _)).mem_nhds
          (mem_linearProjectionDomain_blownUpPlaneCenterProjection hx))))).contMDiffWithinAt

@[simp]
theorem blownUpPlaneBlowDown_apply (r : ℕ∞ω) (x : projectiveBlownUpPlane) :
    blownUpPlaneBlowDown r x = (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).1 :=
  (rfl)

theorem blownUpPlaneBlowDown_source (r : ℕ∞ω) :
    (blownUpPlaneBlowDown r).source = Subtype.val ⁻¹' blownUpPlaneExceptionalSphereᶜ :=
  (rfl)

theorem blownUpPlaneBlowDown_target (r : ℕ∞ω) :
    (blownUpPlaneBlowDown r).target = {mk ℂ (Pi.single 1 1) (by simp)}ᶜ :=
  (rfl)

/-- The inverse of the blow-down is the lift. This is stated through `toPartialEquiv.symm`, the
simp normal form of `(blownUpPlaneBlowDown r).symm x` (`PartialDiffeomorph.symm_toPartialEquiv`),
so `simp` also evaluates the bundled inverse. -/
@[simp]
theorem blownUpPlaneBlowDown_symm_apply (r : ℕ∞ω) (x : ℙ ℂ (Fin 3 → ℂ)) :
    (blownUpPlaneBlowDown r).toPartialEquiv.symm x = blownUpPlaneLift x :=
  (rfl)

/-! ### The exceptional sphere -/

/-- The exceptional sphere `E = {[0 : 1 : 0]} × ℂP¹` parametrized by `ℂP¹`: `w ↦ ([0 : 1 : 0], w)`.
It is an analytic map, and a topological closed embedding with image `E`. -/
noncomputable def blownUpPlaneExceptionalSphereEmbedding (w : ℙ ℂ (Fin 2 → ℂ)) :
    projectiveBlownUpPlane :=
  ⟨(mk ℂ (Pi.single 1 1) (by simp), w), blownUpPlaneExceptionalSphere_subset_projectiveBlownUpPlane
    (mem_blownUpPlaneExceptionalSphere_iff.2 rfl)⟩

@[simp]
theorem coe_blownUpPlaneExceptionalSphereEmbedding (w : ℙ ℂ (Fin 2 → ℂ)) :
    (blownUpPlaneExceptionalSphereEmbedding w : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      (mk ℂ (Pi.single 1 1) (by simp), w) :=
  (rfl)

/-- The parametrization of the exceptional sphere is `C^r` for every `r`, analytic for `r = ω`. -/
theorem contMDiff_blownUpPlaneExceptionalSphereEmbedding (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ × ℂ) r blownUpPlaneExceptionalSphereEmbedding :=
  (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane r).contMDiff_iff_comp.2
    (contMDiff_const.prodMk contMDiff_id)

theorem injective_blownUpPlaneExceptionalSphereEmbedding :
    Injective blownUpPlaneExceptionalSphereEmbedding :=
  fun _ _ h ↦ by simpa using congrArg (fun x : projectiveBlownUpPlane ↦ (x : ℙ ℂ (Fin 3 → ℂ) ×
    ℙ ℂ (Fin 2 → ℂ)).2) h

/-- The image of the parametrization is the exceptional sphere. -/
theorem range_blownUpPlaneExceptionalSphereEmbedding :
    range blownUpPlaneExceptionalSphereEmbedding =
      Subtype.val ⁻¹' blownUpPlaneExceptionalSphere := by
  ext ⟨⟨x₁, x₂⟩, hx⟩
  refine ⟨?_, fun h ↦ ⟨x₂, Subtype.ext (Prod.ext (mem_blownUpPlaneExceptionalSphere_iff.1 h).symm
    rfl)⟩⟩
  rintro ⟨w, hw⟩
  rw [← hw]
  exact mem_blownUpPlaneExceptionalSphere_iff.2 rfl

/-- **The exceptional sphere is a copy of `ℂP¹`**: its parametrization is a closed embedding,
hence a homeomorphism of `ℂP¹` onto `E`. -/
theorem isClosedEmbedding_blownUpPlaneExceptionalSphereEmbedding :
    IsClosedEmbedding blownUpPlaneExceptionalSphereEmbedding :=
  ((contMDiff_blownUpPlaneExceptionalSphereEmbedding 0).continuous).isClosedEmbedding
    injective_blownUpPlaneExceptionalSphereEmbedding

/-! ### The circle action by diffeomorphisms -/

/-- The circle action on `ℂP² × ℂP¹` is the product of the maps of projective spaces induced by
the linear automorphisms `diag(e^{it}, 1, e^{-it})` and `diag(e^{it}, e^{-it})`. -/
private theorem projectiveBlownUpPlaneCircleAction_eq_prodMap (t : ℝ) :
    projectiveBlownUpPlaneCircleAction t =
      Prod.map
        (map (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfNeZero ℂ ℂ
            (![Complex.exp (t * Complex.I), 1, Complex.exp (-(t * Complex.I))] i)
            (by fin_cases i <;> simp [Complex.exp_ne_zero])).toLinearMap
          (LinearEquiv.injective _))
        (map (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfNeZero ℂ ℂ
            (![Complex.exp (t * Complex.I), Complex.exp (-(t * Complex.I))] i)
            (by fin_cases i <;> simp [Complex.exp_ne_zero])).toLinearMap
          (LinearEquiv.injective _)) := by
  funext ⟨x₁, x₂⟩
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  rw [projectiveBlownUpPlaneCircleAction_mk, Prod.map_apply, map_mk, map_mk]
  congr 2 <;> funext i <;> fin_cases i <;>
    simp [blownUpPlaneCircleAction_fst, blownUpPlaneCircleAction_snd]

/-- The circle action on `ℂP² × ℂP¹` is holomorphic, indeed `C^r` over `ℂ` for every `r`. -/
theorem contMDiff_projectiveBlownUpPlaneCircleAction (t : ℝ) (r : ℕ∞ω) :
    ContMDiff (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) r
      (projectiveBlownUpPlaneCircleAction t) := by
  rw [projectiveBlownUpPlaneCircleAction_eq_prodMap]
  exact (contMDiff_map _ _ r).prodMap (contMDiff_map _ _ r)

/-- The rotation by `t` of the blown-up plane is holomorphic. -/
private theorem contMDiff_restrict_projectiveBlownUpPlaneCircleAction (t : ℝ) (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) r
      ((mapsTo_projectiveBlownUpPlaneCircleAction t).restrict _ _ _) :=
  (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane r).contMDiff_iff_comp.2
    ((contMDiff_projectiveBlownUpPlaneCircleAction t r).comp
      (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane r).contMDiff)

/-- The rotation by `t` of the blown-up plane is smooth on its underlying real manifold. -/
private theorem contMDiff_real_restrict_projectiveBlownUpPlaneCircleAction (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      ((mapsTo_projectiveBlownUpPlaneCircleAction t).restrict _ _ _) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_restrict_projectiveBlownUpPlaneCircleAction t ∞).restrictScalars ℝ

/-- **The circle action on the blown-up plane by diffeomorphisms.** The rotation by `t`,
`([z₀ : z₁ : z₂], [w₀ : w₁]) ↦ ([e^{it} z₀ : z₁ : e^{-it} z₂], [e^{it} w₀ : e^{-it} w₁])`, is a
diffeomorphism of the underlying real manifold of `B`, with inverse the rotation by `-t`. It is
holomorphic (`TauCeti.contMDiff_projectiveBlownUpPlaneCircleAction`). -/
noncomputable def projectiveBlownUpPlaneCircleDiffeomorph (t : ℝ) :
    projectiveBlownUpPlane ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ projectiveBlownUpPlane where
  toFun := (mapsTo_projectiveBlownUpPlaneCircleAction t).restrict _ _ _
  invFun := (mapsTo_projectiveBlownUpPlaneCircleAction (-t)).restrict _ _ _
  left_inv x := Subtype.ext <| by
    simp [← projectiveBlownUpPlaneCircleAction_add]
  right_inv x := Subtype.ext <| by
    simp [← projectiveBlownUpPlaneCircleAction_add]
  contMDiff_toFun := contMDiff_real_restrict_projectiveBlownUpPlaneCircleAction t
  contMDiff_invFun := contMDiff_real_restrict_projectiveBlownUpPlaneCircleAction (-t)

@[simp]
theorem coe_projectiveBlownUpPlaneCircleDiffeomorph_apply (t : ℝ) (x : projectiveBlownUpPlane) :
    (projectiveBlownUpPlaneCircleDiffeomorph t x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      projectiveBlownUpPlaneCircleAction t x :=
  (rfl)

@[simp]
theorem projectiveBlownUpPlaneCircleDiffeomorph_symm (t : ℝ) :
    (projectiveBlownUpPlaneCircleDiffeomorph t).symm =
      projectiveBlownUpPlaneCircleDiffeomorph (-t) :=
  Diffeomorph.ext fun _ ↦ rfl

end TauCeti
