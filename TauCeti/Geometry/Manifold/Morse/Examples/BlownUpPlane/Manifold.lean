/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.LinearSlice
public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.FixedPoints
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
the unique point `[z₀ : z₂]` of `ℂP¹` with `([z₀ : z₁ : z₂], [z₀ : z₂]) ∈ B`
(`TauCeti.blownUpPlaneSection`). The projection `B → ℂP²` restricts to a biholomorphism from the
complement of `E` onto `ℂP² ∖ {c}`, with this section as inverse
(`TauCeti.blownUpPlaneBlowDown`).

**The exceptional sphere.** The map `w ↦ (c, w)` is an analytic closed embedding of `ℂP¹` into `B`
with image `E` (`TauCeti.isClosedEmbedding_blownUpPlaneExceptionalSphereEmbedding`,
`TauCeti.range_blownUpPlaneExceptionalSphereEmbedding`); the analytic projection of `B` to its
second factor is a left inverse.

## Main declarations

* `TauCeti.projectiveBlownUpPlaneChartedSpace` (the instance
  `TauCeti.instChartedSpaceProjectiveBlownUpPlane`) and
  `TauCeti.instIsManifoldProjectiveBlownUpPlane`: the analytic structure of `B`, which is also a
  compact space.
* `TauCeti.isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane`: `B` is an embedded complex
  submanifold of `ℂP² × ℂP¹`.
* `TauCeti.coe_chartAt_blownUpPlaneLowerPole_symm` and its three analogues: the charts of `B` at
  the four fixed points of the circle action.
* `TauCeti.blownUpPlaneBlowDown`: the projection to `ℂP²` as a biholomorphism off `E`.
* `TauCeti.blownUpPlaneExceptionalSphereEmbedding`: the exceptional sphere as an embedded `ℂP¹`.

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
    OpenPartialHomeomorph.prod_apply, coe_affineOpenPartialHomeomorph]
  rfl

private theorem coe_sliceChart_symm (i : Fin 3) (j : Fin 2) :
    ⇑(sliceChart Ψ i j).symm = Prod.map (affineChart i).symm (affineChart j).symm ∘ Ψ.symm := by
  funext x
  simp only [sliceChart, OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply,
    OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_apply,
    coe_affineOpenPartialHomeomorph_symm]
  rfl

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
  -- The coercion of the homeomorphism unfolds to its defining formula, which `fun_prop` reads.
  change ContDiff ℂ ω fun p : (Fin 2 → ℂ) × (Fin 1 → ℂ) ↦ ((p.1 0, p.2 0), p.1 0 * p.2 0 - p.1 1)
  fun_prop

private theorem contDiff_upperPoleCoord : ContDiff ℂ ω upperPoleCoord := by
  -- The coercion of the homeomorphism unfolds to its defining formula, which `fun_prop` reads.
  change ContDiff ℂ ω fun p : (Fin 2 → ℂ) × (Fin 1 → ℂ) ↦ ((p.2 0, p.1 1), p.1 0 - p.2 0 * p.1 1)
  fun_prop

private theorem contDiff_minCoord : ContDiff ℂ ω minCoord := by
  -- The coercion of the homeomorphism unfolds to its defining formula, which `fun_prop` reads.
  change ContDiff ℂ ω fun p : (Fin 2 → ℂ) × (Fin 1 → ℂ) ↦ ((p.1 0, p.1 1), p.2 0 - p.1 1)
  fun_prop

private theorem contDiff_maxCoord : ContDiff ℂ ω maxCoord := by
  -- The coercion of the homeomorphism unfolds to its defining formula, which `fun_prop` reads.
  change ContDiff ℂ ω fun p : (Fin 2 → ℂ) × (Fin 1 → ℂ) ↦ ((p.1 0, p.1 1), p.1 0 - p.2 0)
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

noncomputable instance instChartedSpaceProjectiveBlownUpPlane :
    ChartedSpace (ℂ × ℂ) projectiveBlownUpPlane :=
  projectiveBlownUpPlaneChartedSpace

/-- **The blown-up plane is a complex analytic surface**: its atlas has analytic transition maps,
so it is a `C^r` manifold over `ℂ` for every `r`, including `ω`. -/
instance instIsManifoldProjectiveBlownUpPlane (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, ℂ × ℂ) r projectiveBlownUpPlane :=
  isManifold_linearSliceChartedSpace _ _ (hsmooth_chartOf r) (hinv_chartOf r) _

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
  -- The inverse coordinate change evaluated on the slice, by its defining formula.
  change ((affineChart 1).symm ![q.1, q.1 * q.2 - 0], (affineChart 0).symm ![q.2]) = _
  simp [insertNth_one_three]

/-- **The chart of the blown-up plane at the upper pole** `([0 : 1 : 0], [0 : 1])` of the
exceptional sphere is the inverse of the blowup chart `(s, w) ↦ ([s w : 1 : w], [s : 1])`. -/
theorem coe_chartAt_blownUpPlaneUpperPole_symm (q : ℂ × ℂ) :
    ((chartAt (ℂ × ℂ) (⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane)).symm q : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      (mk ℂ (blownUpPlaneUpperPoleChart q).1 (by simp),
        mk ℂ (blownUpPlaneUpperPoleChart q).2
          (by simp)) := by
  rw [coe_chartAt_symm, chartOf_upperPole, coe_sliceChart_symm]
  -- The inverse coordinate change evaluated on the slice, by its defining formula.
  change ((affineChart 1).symm ![q.1 * q.2 + 0, q.2], (affineChart 1).symm ![q.1]) = _
  simp [insertNth_one_three, insertNth_one_two]

/-- **The chart of the blown-up plane at `([1 : 0 : 0], [1 : 0])`** is the inverse of
`(x, y) ↦ ([1 : x : y], [1 : y])`. -/
theorem coe_chartAt_blownUpPlaneMinPoint_symm (q : ℂ × ℂ) :
    ((chartAt (ℂ × ℂ) (⟨blownUpPlaneMinPoint, blownUpPlaneMinPoint_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane)).symm q : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      (mk ℂ (blownUpPlaneMinChart q).1 (by simp),
        mk ℂ (blownUpPlaneMinChart q).2 (by simp)) := by
  rw [coe_chartAt_symm, chartOf_minPoint, coe_sliceChart_symm]
  -- The inverse coordinate change evaluated on the slice, by its defining formula.
  change ((affineChart 0).symm ![q.1, q.2], (affineChart 0).symm ![q.2 + 0]) = _
  simp

/-- **The chart of the blown-up plane at `([0 : 0 : 1], [0 : 1])`** is the inverse of
`(x, y) ↦ ([x : y : 1], [x : 1])`. -/
theorem coe_chartAt_blownUpPlaneMaxPoint_symm (q : ℂ × ℂ) :
    ((chartAt (ℂ × ℂ) (⟨blownUpPlaneMaxPoint, blownUpPlaneMaxPoint_mem_projectiveBlownUpPlane⟩ :
      projectiveBlownUpPlane)).symm q : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      (mk ℂ (blownUpPlaneMaxChart q).1 (by simp),
        mk ℂ (blownUpPlaneMaxChart q).2 (by simp)) := by
  rw [coe_chartAt_symm, chartOf_maxPoint, coe_sliceChart_symm]
  -- The inverse coordinate change evaluated on the slice, by its defining formula.
  change ((affineChart 2).symm ![q.1, q.2], (affineChart 1).symm ![q.1 - 0]) = _
  simp [insertNth_two_three, insertNth_one_two]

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

/-- The point `[z₀ : z₂]` of `ℂP¹` attached to a point `[z₀ : z₁ : z₂]` of `ℂP²` other than the
centre `[0 : 1 : 0]` of the blow-up: the unique point of `ℂP¹` paired with it in the blown-up plane
(`TauCeti.eq_blownUpPlaneSection`). At the centre, where `z₀ = z₂ = 0`, it is `[1 : 0]`; every
point of `ℂP¹` is paired with the centre. -/
noncomputable def blownUpPlaneSection (x : ℙ ℂ (Fin 3 → ℂ)) : ℙ ℂ (Fin 2 → ℂ) :=
  if h : ![x.rep 0, x.rep 2] = 0 then mk ℂ (Pi.single 0 1) (by simp)
  else mk ℂ ![x.rep 0, x.rep 2] h

/-- The pair `(z₀, z₂)` of homogeneous coordinates vanishes exactly at the centre `[0 : 1 : 0]`. -/
private theorem mk_eq_mk_single_one_iff (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    mk ℂ v hv = mk ℂ (Pi.single 1 1) (by simp) ↔ ![v 0, v 2] = 0 := by
  rw [mk_eq_mk_single_iff]
  constructor
  · intro h
    ext k
    fin_cases k
    exacts [h 0 (by decide), h 2 (by decide)]
  · intro h k hk
    fin_cases k
    exacts [congrFun h 0, absurd rfl hk, congrFun h 1]

/-- Away from the centre, `TauCeti.blownUpPlaneSection` reads `[z₀ : z₂]` off any homogeneous
coordinates. -/
theorem blownUpPlaneSection_mk (v : Fin 3 → ℂ) (hv : v ≠ 0) (h : ![v 0, v 2] ≠ 0) :
    blownUpPlaneSection (mk ℂ v hv) = mk ℂ ![v 0, v 2] h := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  have hrep : ![(mk ℂ v hv).rep 0, (mk ℂ v hv).rep 2] = a • ![v 0, v 2] := by
    rw [← ha]
    ext k
    fin_cases k <;> simp
  have hne : ![(mk ℂ v hv).rep 0, (mk ℂ v hv).rep 2] ≠ 0 := by
    rw [hrep]
    exact (smul_ne_zero_iff_ne a).2 h
  simp only [blownUpPlaneSection, hne, ↓reduceDIte]
  rw [mk_eq_mk_iff]
  exact ⟨a, hrep.symm⟩

/-- Every point of `ℂP²` is paired with `TauCeti.blownUpPlaneSection` of it in the blown-up
plane. -/
theorem mk_blownUpPlaneSection_mem_projectiveBlownUpPlane (x : ℙ ℂ (Fin 3 → ℂ)) :
    (x, blownUpPlaneSection x) ∈ projectiveBlownUpPlane := by
  induction x using Projectivization.ind with | h v hv =>
  by_cases h : ![v 0, v 2] = 0
  · rw [← mk_rep (blownUpPlaneSection (mk ℂ v hv)), mk_mem_projectiveBlownUpPlane_iff,
      mem_blownUpPlane_iff]
    exact ⟨hv, rep_ne_zero _,
      by simp [show v 0 = 0 from congrFun h 0, show v 2 = 0 from congrFun h 1]⟩
  · rw [blownUpPlaneSection_mk v hv h, mk_mem_projectiveBlownUpPlane_iff, mem_blownUpPlane_iff]
    exact ⟨hv, h, by simp [mul_comm]⟩

/-- **Uniqueness of the lift away from the centre.** A point of the blown-up plane whose first
factor is not the centre `[0 : 1 : 0]` has second factor `TauCeti.blownUpPlaneSection` of its first
factor: the incidence relation `z₀ w₁ = z₂ w₀` with `(z₀, z₂) ≠ 0` makes `(w₀, w₁)` proportional to
`(z₀, z₂)`. -/
theorem eq_blownUpPlaneSection {y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)}
    (hy : y ∈ projectiveBlownUpPlane) (hc : y.1 ≠ mk ℂ (Pi.single 1 1) (by simp)) :
    y.2 = blownUpPlaneSection y.1 := by
  obtain ⟨y₁, y₂⟩ := y
  induction y₁ using Projectivization.ind with | h z hz =>
  induction y₂ using Projectivization.ind with | h w hw =>
  have h : ![z 0, z 2] ≠ 0 := fun h ↦ hc ((mk_eq_mk_single_one_iff z hz).2 h)
  rw [mk_mem_projectiveBlownUpPlane_iff, mem_blownUpPlane_iff] at hy
  obtain ⟨-, -, hzw⟩ := hy
  dsimp only at hzw ⊢
  rw [blownUpPlaneSection_mk z hz h, mk_eq_mk_iff']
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

/-- **The blow-down section is analytic away from the centre.** Near a point other than
`[0 : 1 : 0]`, `TauCeti.blownUpPlaneSection` is `[z₀ : z₂]` for analytic local homogeneous
coordinates `z`, so it is `C^r` there for every `r`. -/
theorem contMDiffAt_blownUpPlaneSection {x : ℙ ℂ (Fin 3 → ℂ)}
    (hx : x ≠ mk ℂ (Pi.single 1 1) (by simp)) (r : ℕ∞ω) :
    ContMDiffAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) r blownUpPlaneSection x := by
  obtain ⟨F, hF, hFx⟩ := exists_contMDiffAt_eventually_eq_mk (contMDiffAt_id (I := 𝓘(ℂ, Fin 2 → ℂ))
    (n := r) (x := x))
  have hG : ContMDiffAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) r (fun y ↦ ![F y 0, F y 2]) x := by
    have hπ : ContDiff ℂ r fun v : Fin 3 → ℂ ↦ ![v 0, v 2] := by
      refine contDiff_pi.2 fun k ↦ ?_
      fin_cases k <;> simpa using contDiff_apply ℂ (fun _ : Fin 3 ↦ ℂ) _
    exact hπ.contMDiff.contMDiffAt.comp x hF
  refine contMDiffAt_of_eventually_eq_mk hG ?_
  filter_upwards [hFx, isOpen_compl_singleton.mem_nhds hx] with y ⟨hy, hyF⟩ hyc
  have hyF' : y = mk ℂ (F y) hy := hyF
  have h : ![F y 0, F y 2] ≠ 0 := by
    rw [mem_compl_iff, mem_singleton_iff, hyF', mk_eq_mk_single_one_iff] at hyc
    exact hyc
  exact ⟨h, (congrArg blownUpPlaneSection hyF').trans (blownUpPlaneSection_mk _ _ h)⟩

/-- The lift `x ↦ (x, [z₀ : z₂])` of `ℂP²` to the blown-up plane, the inverse of the blow-down away
from the centre. -/
noncomputable def blownUpPlaneLift (x : ℙ ℂ (Fin 3 → ℂ)) : projectiveBlownUpPlane :=
  ⟨(x, blownUpPlaneSection x), mk_blownUpPlaneSection_mem_projectiveBlownUpPlane x⟩

@[simp]
theorem coe_blownUpPlaneLift (x : ℙ ℂ (Fin 3 → ℂ)) :
    (blownUpPlaneLift x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) = (x, blownUpPlaneSection x) :=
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
    (eq_blownUpPlaneSection x.property fun h ↦ hx (mem_blownUpPlaneExceptionalSphere_iff.2 h)).symm)
  right_inv' _ _ := rfl
  open_source :=
    (isClosed_blownUpPlaneExceptionalSphere.preimage continuous_subtypeVal).isOpen_compl
  open_target := isOpen_compl_singleton
  contMDiffOn_toFun :=
    (contMDiff_fst.comp
      (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane r).contMDiff).contMDiffOn
  contMDiffOn_invFun x hx :=
    ((isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane r).contMDiffAt_iff_comp.2
      (contMDiffAt_id.prodMk (contMDiffAt_blownUpPlaneSection hx r))).contMDiffWithinAt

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

theorem blownUpPlaneBlowDown_symm_apply (r : ℕ∞ω) (x : ℙ ℂ (Fin 3 → ℂ)) :
    (blownUpPlaneBlowDown r).toPartialEquiv.symm x = blownUpPlaneLift x :=
  (rfl)

/-! ### The exceptional sphere -/

/-- The exceptional sphere `E = {[0 : 1 : 0]} × ℂP¹` parametrized by `ℂP¹`: `w ↦ ([0 : 1 : 0], w)`.
It is an analytic closed embedding of `ℂP¹` into the blown-up plane with image `E`. -/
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

end TauCeti
