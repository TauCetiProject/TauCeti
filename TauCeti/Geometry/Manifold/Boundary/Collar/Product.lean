/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Topology.Constructions.Basic

/-!
# The product chart of a collar of the boundary

Let `M` be a charted space modelled with corners on a finite-dimensional real space, and let
`c : ∂M × [0, 1) → M` be a collar of its boundary (`TauCeti.IsCollar`). The part of positive depth
of the collar, reparametrized by the sigmoid, is an open embedding
`ℝ × ∂M → M°`, `(s, y) ↦ c (y, Real.sigmoid s)`, into the interior of `M`
(`TauCeti.IsCollar.productChart`, `TauCeti.IsCollar.isOpenEmbedding_productChart`), whose normal
coordinate `s` increases with the depth.

Following the collar from depth `1 / 2` down to depth `0` is a homotopy from the slice
`y ↦ c (y, 1 / 2)` of the product chart at normal coordinate `0` to the inclusion of the boundary
(`TauCeti.IsCollar.rayHomotopy`). Its path over a boundary point `y` is the collar ray
`t ↦ c (y, (1 - t) / 2)` (`TauCeti.IsCollar.collarRay`).

The construction needs no manifold: for any collar `c` of a map `f : N → X` and any open embedding
`ι : M → X` whose range contains the complement of the range of `f`, the part of positive depth of
`c` is an open embedding `ℝ × N → M` (`TauCeti.IsCollar.exists_isOpenEmbedding_sigmoidDepth`).

These are the geometric input of the identification of the orientation local system of the
boundary in `TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Boundary`.

## Main definitions

* `TauCeti.IsCollar.sigmoidDepth`, `TauCeti.IsCollar.rayDepth`: the depths `Real.sigmoid s` of the
  normal coordinate `s` of the product chart and `(1 - τ) / 2` of the collar ray at time `τ`.
* `TauCeti.IsCollar.productChart`: the open embedding `ℝ × ∂M → M°` of the interior part of a
  collar.
* `TauCeti.IsCollar.rayHomotopy`: the homotopy along the collar from the slice of the product chart
  at normal coordinate `0` to the inclusion of the boundary.
* `TauCeti.IsCollar.collarRay`: the path along the collar from the product chart down to a boundary
  point.

## Main results

* `TauCeti.IsCollar.isOpenEmbedding_productChart`: the product chart is an open embedding.
* `TauCeti.IsCollar.exists_isOpenEmbedding_sigmoidDepth`: the part of positive depth of any collar
  is an open embedding into the complement of the collared set.
* `TauCeti.IsCollared.subtypeVal_compl_range`: the complement of the interior of a space with
  collared boundary is collared.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti

namespace IsCollar

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : I.boundary M × Ico (0 : ℝ) 1 → M}

/-- The depth `Real.sigmoid s ∈ (0, 1)` of the normal coordinate `s` of the product chart of a
collar (`TauCeti.IsCollar.productChart`). -/
def sigmoidDepth : ℝ → Ico (0 : ℝ) 1 :=
  (Ico 0 1).codRestrict Real.sigmoid fun s ↦ ⟨(Real.sigmoid_pos s).le, Real.sigmoid_lt_one s⟩

/-- The depth of the normal coordinate `s` is `Real.sigmoid s`. -/
@[simp]
theorem coe_sigmoidDepth (s : ℝ) : (sigmoidDepth s : ℝ) = Real.sigmoid s :=
  (rfl)

/-- The depth of the normal coordinate of the product chart is an open embedding
`ℝ → [0, 1)`, onto the depths in `(0, 1)`. -/
theorem isOpenEmbedding_sigmoidDepth : IsOpenEmbedding sigmoidDepth :=
  Real.isOpenEmbedding_sigmoid.codRestrict _ _

/-- The part of positive depth of a collar `c`, as the map `(s, y) ↦ c (y, Real.sigmoid s)` into the
ambient space, is an open embedding. -/
private theorem isOpenEmbedding_apply_sigmoidDepth {N X : Type*} [TopologicalSpace N]
    [TopologicalSpace X] {f : N → X} {b : N × Ico (0 : ℝ) 1 → X} (hb : IsCollar f b) :
    IsOpenEmbedding fun p : ℝ × N ↦ b (p.2, sigmoidDepth p.1) :=
  hb.isOpenEmbedding.comp ((IsOpenEmbedding.id.prodMap isOpenEmbedding_sigmoidDepth).comp
    (Homeomorph.prodComm ℝ N).isOpenEmbedding)

/-- The depth `(1 - τ) / 2` at time `τ` of the collar ray (`TauCeti.IsCollar.collarRay`), from the
depth `Real.sigmoid 0 = 1 / 2` of the slice of the product chart down to the boundary. -/
def rayDepth (τ : unitInterval) : Ico (0 : ℝ) 1 :=
  ⟨(1 - τ) * 2⁻¹, by
    have h₀ := τ.property
    constructor <;> linarith [h₀.1, h₀.2]⟩

/-- The depth of the collar ray at time `τ` is `(1 - τ) / 2`. -/
@[simp]
theorem coe_rayDepth (τ : unitInterval) : (rayDepth τ : ℝ) = (1 - τ) * 2⁻¹ :=
  (rfl)

/-- The depth of the collar ray is continuous in time. -/
theorem continuous_rayDepth : Continuous rayDepth :=
  (by fun_prop : Continuous fun τ : unitInterval ↦ (1 - (τ : ℝ)) * 2⁻¹).subtype_mk _

variable (hc : IsCollar (Subtype.val : I.boundary M → M) c)
include hc

/-- **The product chart of a collar.** The interior part of a collar `c` of the boundary, read as
the map `ℝ × ∂M → M°`, `(s, y) ↦ c (y, Real.sigmoid s)`, whose normal coordinate `s` increases with
the depth. It is an open embedding (`TauCeti.IsCollar.isOpenEmbedding_productChart`). -/
def productChart : C(ℝ × I.boundary M, I.interior M) where
  toFun p := ⟨c (p.2, sigmoidDepth p.1), (hc.apply_mem_interior_iff _).2 (Real.sigmoid_pos p.1).ne'⟩
  continuous_toFun := (hc.isOpenEmbedding.continuous.comp (continuous_snd.prodMk
    (isOpenEmbedding_sigmoidDepth.continuous.comp continuous_fst))).subtype_mk _

/-- The product chart sends `(s, y)` to the point `c (y, Real.sigmoid s)` of the collar, at depth
`TauCeti.IsCollar.sigmoidDepth s`. -/
@[simp]
theorem coe_productChart_apply (p : ℝ × I.boundary M) :
    (hc.productChart p : M) = c (p.2, sigmoidDepth p.1) :=
  (rfl)

/-- The product chart of a collar is an open embedding. -/
theorem isOpenEmbedding_productChart [FiniteDimensional ℝ E] :
    IsOpenEmbedding hc.productChart := by
  refine (IsOpenEmbedding.of_comp_iff _
    (I.isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal).1 ?_
  exact isOpenEmbedding_apply_sigmoidDepth hc

/-- **The homotopy along the collar rays.** The homotopy `(τ, y) ↦ c (y, (1 - τ) / 2)` from the
slice `y ↦ c (y, 1 / 2)` of the product chart at normal coordinate `0` to the inclusion of the
boundary. -/
def rayHomotopy : ContinuousMap.Homotopy
    ((ContinuousMap.subtypeVal _).comp (hc.productChart.comp
      ((ContinuousMap.const (I.boundary M) (0 : ℝ)).prodMk (ContinuousMap.id _))))
    (ContinuousMap.subtypeVal (I.boundary M)) where
  toFun q := c (q.2, rayDepth q.1)
  continuous_toFun := hc.isOpenEmbedding.continuous.comp
    (continuous_snd.prodMk (continuous_rayDepth.comp continuous_fst))
  map_zero_left y := congrArg (fun t ↦ c (y, t)) (Subtype.ext (by simp [rayDepth, sigmoidDepth]))
  map_one_left y := (congrArg (fun t ↦ c (y, t)) (Subtype.ext (by simp [rayDepth]))).trans
    (hc.apply_zero y)

/-- At time `τ` the homotopy along the collar rays is at the point `c (y, (1 - τ) / 2)` of the
collar, at depth `TauCeti.IsCollar.rayDepth τ`. -/
@[simp]
theorem rayHomotopy_apply (q : unitInterval × I.boundary M) :
    hc.rayHomotopy q = c (q.2, rayDepth q.1) :=
  (rfl)

/-- **The collar ray.** The path `t ↦ c (y, (1 - t) / 2)` along the collar from the point of the
product chart over a boundary point `y` at normal coordinate `0` down to `y`. -/
def collarRay (y : I.boundary M) : Path (hc.productChart ((0 : ℝ), y) : M) y :=
  hc.rayHomotopy.evalAt y

/-- The path of the homotopy along the collar rays over a boundary point is its collar ray. -/
@[simp]
theorem evalAt_rayHomotopy (y : I.boundary M) : hc.rayHomotopy.evalAt y = hc.collarRay y :=
  (rfl)

/-- At time `t` the collar ray over `y` is at the point `c (y, (1 - t) / 2)` of the collar, at
depth `TauCeti.IsCollar.rayDepth t`. -/
@[simp]
theorem collarRay_apply (y : I.boundary M) (t : unitInterval) :
    hc.collarRay y t = c (y, rayDepth t) :=
  (rfl)

end IsCollar

section Interior

variable {X M N : Type*} [TopologicalSpace X] [TopologicalSpace N] {f : N → X} {ι : M → X}

/-- **The part of positive depth of a collar.** Let `c` be a collar of `f : N → X`, and let
`ι : M → X` be an open embedding whose range contains the complement of the range of `f`. Then
`(t, z) ↦ c (z, Real.sigmoid t)` is an open embedding of `ℝ × N` into `M`. -/
theorem IsCollar.exists_isOpenEmbedding_sigmoidDepth [TopologicalSpace M]
    {c : N × Ico (0 : ℝ) 1 → X} (hc : IsCollar f c) (hι : IsOpenEmbedding ι)
    (hιf : (range f)ᶜ ⊆ range ι) :
    ∃ l : C(ℝ × N, M), IsOpenEmbedding l ∧ ∀ t z, ι (l (t, z)) = c (z, sigmoidDepth t) := by
  have hmem (w : ℝ × N) : c (w.2, sigmoidDepth w.1) ∈ range ι :=
    hιf fun h ↦ (Real.sigmoid_pos w.1).ne' (hc.apply_mem_range_iff.1 h)
  choose l hl using hmem
  have hlo : IsOpenEmbedding l := (IsOpenEmbedding.of_comp_iff l hι).1 <|
    (funext hl : ι ∘ l = fun w ↦ c (w.2, sigmoidDepth w.1)) ▸
      isOpenEmbedding_apply_sigmoidDepth hc
  exact ⟨⟨l, hlo.continuous⟩, hlo, fun t z ↦ hl (t, z)⟩

/-- If the range of `ι` is the complement of the range of a collared map, then the inclusion of
the complement of the range of `ι` is collared. -/
theorem IsCollared.subtypeVal_compl_range (hf : IsCollared f) (hιf : range ι = (range f)ᶜ) :
    IsCollared (Subtype.val : ↥((range ι)ᶜ : Set X) → X) := by
  rw [hιf, compl_compl]
  exact hf.subtypeVal_range

end Interior

end TauCeti
