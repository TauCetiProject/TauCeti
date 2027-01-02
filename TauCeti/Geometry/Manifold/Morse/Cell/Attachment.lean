/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.AdmissibleCharts
public import TauCeti.Geometry.Manifold.Morse.Deformation
public import TauCeti.Geometry.Manifold.Morse.HandleRetraction
public import TauCeti.Geometry.Manifold.Morse.MilnorFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Morse.QuadraticHandle
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.OpenPartialHomeomorph.Basic

/-!
# Cell and handle attachment across a critical level

Let `f` be a smooth function on a boundaryless finite-dimensional manifold, and let `c` be a
critical value at which `f` has finitely many critical points, all nondegenerate, such that the band
`f⁻¹[c - δ, c + δ]` is compact for some `δ > 0`. By Milnor's Theorem 3.2, which treats one critical
point, and his Remark 3.3, which treats several on one level, passing the level `c` attaches one
cell at each of these critical points: for small `ε > 0`, the sublevel `M_{c+ε} = {f ≤ c + ε}`
deformation retracts onto the lower sublevel `M_{c-ε} = {f ≤ c - ε}` with one `λ`-cell attached at
each critical point of index `λ`.

The cells are explicit. In a normalized Morse chart `ψ` at a critical point of index `λ`,

`f = c - Σ_{j < λ} yⱼ² + Σ_{j ≥ λ} yⱼ²`,

and the cell is the disc `{‖y‖² ≤ ε, yⱼ = 0 for j ≥ λ}` of the negative coordinates, read in `M`.
Its boundary sphere lies on the level `f⁻¹(c - ε)`.

Following Milnor, write `u` for the negative and `v` for the positive coordinates of a chart. The
function `F = f - μ(‖u‖² + 2‖v‖²)` agrees with `f` outside the ellipsoids `‖u‖² + 2‖v‖² ≤ 2ε`,
where `μ` is a smooth nonincreasing cutoff with `μ = 2ε` on `[0, ε]` and `μ = 0` on `[2ε, ∞)`
(`TauCeti.exists_contDiff_antitone_cutoff`). It has the same sublevel `{F ≤ c + ε} = M_{c+ε}`.
When the band `f⁻¹[c - ε, c + ε]` is compact and its critical points lie in the charts, `F` has no
critical points in the band `F⁻¹[c - ε, c + ε]`: outside the ellipsoids it agrees with `f`, whose
critical points in the band are the chart centres
(`TauCeti.apply_eq_zero_of_mem_criticalPoints_of_mem_source`); along the positive directions `F`
strictly increases away from `v = 0`, and on `v = 0` it lies below `c - ε`. So `M_{c+ε}`
deformation retracts onto `{F ≤ c - ε}` (`TauCeti.exists_sublevelDeformation`), which in turn
retracts onto `M_{c-ε}` with the cells attached
(`TauCeti.exists_inter_sublevel_union_cells_deformation`), since lowering the positive coordinates
lowers `F`. The two retractions compose.

Milnor's argument also gives a handle attachment, up to a diffeomorphism rather than a homotopy, as
he remarks in the proof of Theorem 3.2, after Assertion 3. Since `F` has no critical points in the
compact band, the descending flow of `TauCeti.exists_diffeomorph_sublevel` is a diffeomorphism of
`M` carrying `M_{c+ε} = {F ≤ c + ε}` onto `{F ≤ c - ε}`, and the level `f⁻¹(c + ε)` onto
`F⁻¹(c - ε)`. For a cutoff positive on `(-∞, 2ε)`, the sublevel `{F ≤ c - ε}` is `M_{c-ε}` together
with one handle in each chart, the points of `{F ≤ c - ε}` on or above the level `f = c - ε` in
Milnor's ellipsoid `‖u‖² + 2‖v‖² ≤ 2ε`. In the coordinates `(u, v)` it is Milnor's handle
`TauCeti.quadraticHandle ε μ`, which is homeomorphic to `D^λ × D^(m-λ)` with its attaching region
`{f = c - ε}` carried onto `∂D^λ × D^(m-λ)` (`TauCeti.quadraticHandleHomeomorph`). On the core
`v = 0` this homeomorphism divides the coordinates by `√ε`
(`TauCeti.quadraticHandleMap_sqrt_smul_mk_zero`), so it carries the cell onto `D^λ × {0}`, the point
with coordinates `√ε • (w, 0)` going to `(w, 0)`.

## Main results

* `TauCeti.exists_sublevel_union_cells_deformation`: for normal-form charts with disjoint sources
  around the critical points of a compact band `f⁻¹[c - ε, c + ε]`, the sublevel `M_{c+ε}`
  strong deformation retracts onto its intersection with `M_{c-ε}` with the cells of the charts
  attached; for `0 ≤ ε` this is `M_{c-ε}` with the cells attached, and for `ε ≤ 0` the retraction
  is the identity.
* `TauCeti.IsMorse.exists_sublevel_union_cells_deformation`: **Milnor's cell attachment
  theorem** for a Morse function with a compact band around a critical value, with the charts and
  the width `ε₀` supplied by `TauCeti.IsMorse.exists_admissible_morseCharts`, valid for all
  smaller widths too.
* `TauCeti.exists_diffeomorph_sublevel_eq_union_handles`: for such charts, a diffeomorphism of `M`
  carries `M_{c+ε}`, `ε > 0`, onto `M_{c-ε}` with one handle `D^λ × D^(m-λ)` attached in each chart,
  along `∂D^λ × D^(m-λ)`, whose core `D^λ × {0}` is the cell of the chart.
* `TauCeti.IsMorse.exists_diffeomorph_sublevel_eq_union_handles`: **Milnor's handle attachment
  theorem** for a Morse function with a compact band around a critical value.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2, the remark on handles in its proof (p. 17), and Remark 3.3 (several critical points
  on one level, for cells).
-/

public section

noncomputable section

open Function Set Filter Topology Metric
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {n : ℕ} {f : M → ℝ} {c ε : ℝ}

/-- **A critical point in a normal-form chart is its centre.** If `f` has the normal form
`f = c - Σ_{j < k} yⱼ² + Σ_{j ≥ k} yⱼ²` in a smooth chart `φ`, then a critical point `x` of `f` in
the source of `φ` is the centre of the chart: `φ x = 0`. -/
theorem apply_eq_zero_of_mem_criticalPoints_of_mem_source
    {φ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞}
    {k : ℕ} (hf : ∀ y ∈ φ.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * φ y j ^ 2)
    {x : M} (hx : x ∈ φ.source) (hcrit : x ∈ criticalPoints I f) : φ x = 0 := by
  have hy : φ x ∈ φ.target := φ.map_source hx
  -- `φ x` is a critical point of `f ∘ φ⁻¹`, which near `φ x` is `z ↦ c + Σ ±zⱼ²`.
  have h₁ : φ x ∈ criticalPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (f ∘ φ.symm) :=
    ((PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ φ.symm hy).mem_criticalPoints_comp_iff
      (by simp)).2 (by rwa [show φ.symm (φ x) = x from φ.left_inv hx])
  have heq : f ∘ φ.symm =ᶠ[𝓝 (φ x)]
      fun z ↦ c + ∑ j, (if j.val < k then -1 else 1 : ℝ) * z j ^ 2 := by
    filter_upwards [φ.open_target.mem_nhds hy] with z hz
    have h := hf _ (φ.map_target hz)
    rw [φ.right_inv hz] at h
    exact h
  have hd : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦ c + ∑ j, (if j.val < k then -1 else 1 : ℝ) * z j ^ 2)
      (∑ j, ((if j.val < k then -1 else 1 : ℝ) * (2 * φ x j)) • EuclideanSpace.proj (𝕜 := ℝ) j)
      (φ x) := by
    refine HasFDerivAt.const_add c (HasFDerivAt.fun_sum fun j _ ↦ ?_)
    have h : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) (φ x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).hasFDerivAt
    convert (h.pow 2).const_mul (if j.val < k then -1 else 1 : ℝ) using 1
    ext v
    simp
  rw [mem_criticalPoints_iff_fderiv_eq_zero, heq.fderiv_eq, hd.fderiv] at h₁
  -- The `j`-th partial derivative `±2 (φ x)ⱼ` vanishes, so `φ x = 0`.
  have h0 (j : Fin n) : φ x j = 0 := by
    have := congr($h₁ (EuclideanSpace.single j 1))
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.proj_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_apply] at this
    have hs : (if j.val < k then -1 else 1 : ℝ) ≠ 0 := by split_ifs <;> norm_num
    simpa using (mul_eq_zero.1 this).resolve_left hs
  exact PiLp.ext h0

/-- If `f` has the normal form `f = c - Σ_{j < k} yⱼ² + Σ_{j ≥ k} yⱼ²` in a smooth chart `φ`, then
`f` takes the value `c` at each of its critical points in the source of `φ`. -/
theorem eq_of_mem_criticalPoints_of_mem_source
    {φ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞}
    {k : ℕ} (hf : ∀ y ∈ φ.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * φ y j ^ 2)
    {x : M} (hx : x ∈ φ.source) (hcrit : x ∈ criticalPoints I f) : f x = c := by
  simp [hf x hx, apply_eq_zero_of_mem_criticalPoints_of_mem_source hf hx hcrit]

/-- In a band `f⁻¹[a, b]` whose critical points lie in the sources of normal-form charts at the
level `c`, a point off the level `c` is not a critical point. -/
theorem mfderiv_ne_zero_of_apply_ne
    {ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞}
    {k : ι → ℕ}
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    {a b : ℝ} (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ ⋃ i, (ψ i).source) {x : M}
    (ha : a ≤ f x) (hb : f x ≤ b) (hc : f x ≠ c) : mfderiv I 𝓘(ℝ) f x ≠ 0 := fun h0 ↦ by
  have hx : x ∈ criticalPoints I f := mem_criticalPoints_iff_mfderiv_eq_zero.2 h0
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcrit ⟨hx, ha, hb⟩)
  exact hc (eq_of_mem_criticalPoints_of_mem_source (hf i) hi hx)

section MilnorFunction

variable
  {ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞}
  {k : ι → ℕ} {μ : ℝ → ℝ} {i : ι} {x : M}

/-- Milnor's function `f - μ(‖u‖² + 2‖v‖²)`, lowered in each chart `ψ i` and equal to `f` outside
the chart sources (`TauCeti.lowerOn`). Where `f` has the normal form `c - ‖u‖² + ‖v‖²` in the
chart, the argument `(3‖ψ i x‖² + (f x - c)) / 2` of `μ` is `‖u‖² + 2‖v‖²`. -/
private def milnorFunction [Fintype ι]
    (ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (f : M → ℝ) (c : ℝ) (μ : ℝ → ℝ) : M → ℝ :=
  lowerOn (fun i ↦ (ψ i).source) (fun i y ↦ μ ((3 * ‖ψ i y‖ ^ 2 + (f y - c)) / 2)) f

/-- The handle of the chart `ψ i`: the points of its source whose coordinates `(u, v)`, split into
the first `k i` and the remaining coordinates, lie in Milnor's handle
`TauCeti.quadraticHandle ε μ`. -/
private def milnorHandle
    (ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (k : ι → ℕ) (ε : ℝ) (μ : ℝ → ℝ) (i : ι) : Set M :=
  (ψ i).source ∩ ψ i ⁻¹'
    (EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) ⁻¹' quadraticHandle ε μ)

variable [Fintype ι]

private theorem milnorFunction_of_mem (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source))
    (hx : x ∈ (ψ i).source) :
    milnorFunction ψ f c μ x = f x - μ ((3 * ‖ψ i x‖ ^ 2 + (f x - c)) / 2) :=
  lowerOn_of_mem hψ hx

private theorem milnorFunction_of_forall_notMem (hx : ∀ i, x ∉ (ψ i).source) :
    milnorFunction ψ f c μ x = f x :=
  lowerOn_of_forall_notMem hx

private theorem milnorFunction_le (hμ : ∀ r, 0 ≤ μ r) (x : M) : milnorFunction ψ f c μ x ≤ f x :=
  lowerOn_le (fun _ _ _ ↦ hμ _) x

variable (k) in
/-- In the coordinates `(u, v)` of a chart in which `f` has the normal form, `f` is
`c - ‖u‖² + ‖v‖²` and Milnor's function is `c - ‖u‖² + ‖v‖² - μ(‖u‖² + 2‖v‖²)`. -/
private theorem milnorFunction_symm_apply (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source))
    (hf : ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (ψ i).target) :
    f ((ψ i).toOpenPartialHomeomorph.symm z) =
        c + (-‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).1‖ ^ 2 +
          ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).2‖ ^ 2) ∧
      milnorFunction ψ f c μ ((ψ i).toOpenPartialHomeomorph.symm z) =
        c + (-‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).1‖ ^ 2 +
          ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).2‖ ^ 2) -
          μ (‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).1‖ ^ 2 +
            2 * ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).2‖ ^ 2) := by
  set φ := (ψ i).toOpenPartialHomeomorph
  have hx : φ.symm z ∈ (ψ i).source := φ.map_target hz
  have hψz : ψ i (φ.symm z) = z := φ.right_inv hz
  have hfz := hf _ hx
  rw [hψz, EuclideanSpace.sum_ite_neg_one_mul_sq_eq] at hfz
  refine ⟨hfz, ?_⟩
  rw [milnorFunction_of_mem hψ hx, hψz, hfz,
    ← EuclideanSpace.norm_fst_sumComplEquivProd_sq_add_norm_snd_sq
      (p := fun j : Fin n ↦ j.val < k i)]
  ring_nf

variable (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source))
  (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
include hψ hf

/-- `f` and Milnor's function at a chart point `x`, in the coordinates `(u, v)` given by
`EuclideanSpace.sumComplEquivProd` applied to `ψ i x`. -/
private theorem milnorFunction_of_mem_source (hx : x ∈ (ψ i).source) :
    f x = c + (-‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).1‖ ^ 2 +
          ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).2‖ ^ 2) ∧
      milnorFunction ψ f c μ x =
        c + (-‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).1‖ ^ 2 +
          ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).2‖ ^ 2) -
          μ (‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).1‖ ^ 2 +
            2 * ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i)
              (ψ i x)).2‖ ^ 2) := by
  have h := milnorFunction_symm_apply k hψ (hf i) (μ := μ)
    ((ψ i).toOpenPartialHomeomorph.map_source hx)
  rwa [OpenPartialHomeomorph.left_inv _ hx] at h

/-- At a critical point `x` of Milnor's function in a chart, the positive coordinates `v` of `x`
vanish. Along the curve scaling `v` by `t`, Milnor's function is
`c - ‖u‖² + t²‖v‖² - μ(‖u‖² + 2t²‖v‖²)`, whose derivative `2‖v‖²(1 - 2μ')` at `t = 1` is
`0`, while `μ' ≤ 0`. -/
private theorem snd_eq_zero_of_mfderiv_milnorFunction_eq_zero (hμ : ContDiff ℝ ∞ μ)
    (hμa : Antitone μ) (hF : MDifferentiableAt I 𝓘(ℝ) (milnorFunction ψ f c μ) x)
    (hx : x ∈ (ψ i).source) (h0 : mfderiv I 𝓘(ℝ) (milnorFunction ψ f c μ) x = 0) :
    (EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).2 = 0 := by
  set φ := (ψ i).toOpenPartialHomeomorph
  set e := EuclideanSpace.sumComplEquivProd ℝ fun j : Fin n ↦ j.val < k i
  set a := ‖(e (ψ i x)).1‖ ^ 2
  set b := ‖(e (ψ i x)).2‖ ^ 2
  -- The curve `γ` scales the positive coordinates of `x` by `t`.
  set L : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ e.symm ((e (ψ i x)).1, t • (e (ψ i x)).2)
  set γ : ℝ → M := fun t ↦ (ψ i).symm (L t)
  have hL1 : L 1 = ψ i x := by simp [L]
  have hLt : L 1 ∈ (ψ i).target := hL1 ▸ φ.map_source hx
  -- The inverse of the partial diffeomorphism `ψ i` is the inverse of `φ`: both are the inverse
  -- function of `ψ i`.
  have hγ1 : γ 1 = x := by
    simp only [γ, hL1]
    exact φ.left_inv hx
  -- `F ∘ γ` has derivative `0` at `1`, since `x = γ 1` is a critical point of `F`.
  rw [← hγ1] at hF h0
  have hd := (ψ i).hasDerivAt_comp_symm_of_mfderiv_eq_zero (by simp) (L := L)
    (e.symm.differentiableAt.comp _
      ((differentiableAt_const _).prodMk (differentiableAt_id.smul_const _))) hLt hF h0
  -- Explicitly, `F (γ t) = c - a + t² b - μ (a + 2 t² b)` near `t = 1`.
  have heq : milnorFunction ψ f c μ ∘ γ =ᶠ[𝓝 1]
      fun t ↦ c + (-a + t ^ 2 * b) - μ (a + 2 * (t ^ 2 * b)) := by
    filter_upwards [(e.symm.continuous.comp (continuous_const.prodMk (continuous_id.smul
      continuous_const))).continuousAt.preimage_mem_nhds ((ψ i).open_target.mem_nhds hLt)] with t ht
    simpa [L, e, γ, norm_smul, mul_pow] using (milnorFunction_symm_apply k hψ (hf i) (μ := μ) ht).2
  simpa [b] using eq_zero_of_hasDerivAt_add_sq_mul_sub_comp (a := a) (b := b) (C := c - a)
    (hμ.differentiable (by simp)) hμa (heq.trans (.of_eq (funext fun t ↦ by ring))) hd

/-- **Milnor's function has no critical points at chart points of the band.** At a critical
point in a chart, the positive coordinates vanish, and there Milnor's function is
`c - ‖u‖² - μ(‖u‖²) < c - ε`. -/
private theorem mfderiv_milnorFunction_ne_zero (hε : 0 < ε) (hμ : ContDiff ℝ ∞ μ)
    (hμa : Antitone μ) (hμ_nonneg : ∀ r, 0 ≤ μ r) (hμ_eq : ∀ r ≤ ε, μ r = 2 * ε)
    (hF : MDifferentiableAt I 𝓘(ℝ) (milnorFunction ψ f c μ) x) (hx : x ∈ (ψ i).source)
    (hxε : c - ε ≤ milnorFunction ψ f c μ x) :
    mfderiv I 𝓘(ℝ) (milnorFunction ψ f c μ) x ≠ 0 := by
  intro h0
  have hv := snd_eq_zero_of_mfderiv_milnorFunction_eq_zero hψ hf hμ hμa hF hx h0
  rw [(milnorFunction_of_mem_source hψ hf (μ := μ) hx).2, hv, norm_zero] at hxε
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hxε
  set a := ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).1‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  rcases le_or_gt a ε with h | h
  · rw [hμ_eq a h] at hxε
    linarith
  · linarith [hμ_nonneg a]

/-- Scaling the positive coordinates of a chart point inside the ball of radius `√(2ε)` by a
factor in `[0, 1]` does not increase Milnor's function. -/
private theorem milnorFunction_symm_scale_le (hμa : Antitone μ)
    (hball : closedBall 0 √(2 * ε) ⊆ (ψ i).target) (hx : x ∈ (ψ i).source)
    (hxε : ‖ψ i x‖ ≤ √(2 * ε)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    milnorFunction ψ f c μ ((ψ i).toOpenPartialHomeomorph.symm
      (WithLp.toLp 2 fun j ↦ if j.val < k i then ψ i x j else s * ψ i x j)) ≤
      milnorFunction ψ f c μ x := by
  set e := EuclideanSpace.sumComplEquivProd ℝ fun j : Fin n ↦ j.val < k i
  rw [← EuclideanSpace.sumComplEquivProd_symm_smul_snd]
  have hw : e.symm ((e (ψ i x)).1, s • (e (ψ i x)).2) ∈ (ψ i).target :=
    hball (mem_closedBall_zero_iff.2 ((EuclideanSpace.norm_sumComplEquivProd_symm_smul_snd_le _
      ((Real.norm_of_nonneg hs.1).trans_le hs.2)).trans hxε))
  rw [(milnorFunction_symm_apply k hψ (hf i) (μ := μ) hw).2,
    (milnorFunction_of_mem_source hψ hf (μ := μ) hx).2]
  simp only [e, ContinuousLinearEquiv.apply_symm_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have hμle := hμa (show ‖(e (ψ i x)).1‖ ^ 2 + 2 * (s ^ 2 * ‖(e (ψ i x)).2‖ ^ 2) ≤
    ‖(e (ψ i x)).1‖ ^ 2 + 2 * ‖(e (ψ i x)).2‖ ^ 2 by nlinarith)
  nlinarith

/-- Milnor's function lies below `c - ε` on the cell `{‖y‖² ≤ ε, yⱼ = 0 for j ≥ k i}` of a
chart. -/
private theorem milnorFunction_le_of_mem_cell (hμ_eq : ∀ r ≤ ε, μ r = 2 * ε)
    (hx : x ∈ (ψ i).source) (hxε : ‖ψ i x‖ ^ 2 ≤ ε)
    (hxv : ∀ j : Fin n, k i ≤ j.val → ψ i x j = 0) :
    milnorFunction ψ f c μ x ≤ c - ε := by
  obtain ⟨hu, hv⟩ := EuclideanSpace.norm_fst_sumComplEquivProd_sq_le_and_snd_eq_zero_iff.2
    ⟨hxε, fun j hj ↦ hxv j (not_lt.1 hj)⟩
  rw [(milnorFunction_of_mem_source hψ hf (μ := μ) hx).2, hv, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  rw [hμ_eq _ hu]
  linarith [sq_nonneg ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i)
    (ψ i x)).1‖]

variable (hμ₀ : ∀ r, 2 * ε ≤ r → μ r = 0)
include hμ₀

/-- Outside the ball of radius `√(2ε)` of a chart, Milnor's function agrees with `f`. -/
private theorem milnorFunction_eq_of_sqrt_lt (hx : x ∈ (ψ i).source) (hxε : √(2 * ε) < ‖ψ i x‖) :
    milnorFunction ψ f c μ x = f x := by
  obtain ⟨hfx, hFx⟩ := milnorFunction_of_mem_source hψ hf (μ := μ) hx
  -- Outside the ball, `‖u‖² + 2‖v‖² ≥ ‖u‖² + ‖v‖² = ‖ψ i x‖² > 2ε`.
  have h := EuclideanSpace.norm_fst_sumComplEquivProd_sq_add_norm_snd_sq
    (p := fun j : Fin n ↦ j.val < k i) (ψ i x)
  have h2 : 2 * ε < ‖ψ i x‖ ^ 2 := Real.lt_sq_of_sqrt_lt hxε
  rw [hFx, hfx, hμ₀ _ (by nlinarith [sq_nonneg ‖(EuclideanSpace.sumComplEquivProd ℝ
    (fun j : Fin n ↦ j.val < k i) (ψ i x)).2‖]), sub_zero]

omit [Fintype ι] in
/-- Each lowering term of Milnor's function vanishes in its chart outside the image of the closed
ball of radius `√(2ε)`. -/
private theorem eqOn_zero_of_notMem_image [Finite ι] (i : ι) :
    EqOn (fun y ↦ μ ((3 * ‖ψ i y‖ ^ 2 + (f y - c)) / 2)) 0
      ((ψ i).source \ (ψ i).toOpenPartialHomeomorph.symm '' closedBall 0 √(2 * ε)) := by
  have := Fintype.ofFinite ι
  rintro y ⟨hys, hy⟩
  have hlt : √(2 * ε) < ‖ψ i y‖ := by
    by_contra h
    exact hy ⟨ψ i y, mem_closedBall_zero_iff.2 (not_lt.1 h),
      (ψ i).toOpenPartialHomeomorph.left_inv hys⟩
  have h := milnorFunction_of_mem (f := f) (c := c) (μ := μ) hψ hys
  rwa [milnorFunction_eq_of_sqrt_lt hψ hf hμ₀ hys hlt, eq_comm, sub_eq_self] at h

/-- **The sublevel `{F ≤ c - ε}` is the lower sublevel with the handles attached.** A point with
`F ≤ c - ε` and `f > c - ε` lies in a chart, where its coordinates satisfy the inequalities of
Milnor's handle. -/
private theorem setOf_milnorFunction_le_sub (hμ_nonneg : ∀ r, 0 ≤ μ r) :
    {x | milnorFunction ψ f c μ x ≤ c - ε} =
      {x | f x ≤ c - ε} ∪ ⋃ i, milnorHandle ψ k ε μ i := by
  ext x
  simp only [mem_union, mem_ofPred_eq, mem_iUnion]
  constructor
  · intro hx
    by_cases hxs : ∃ i, x ∈ (ψ i).source
    · obtain ⟨i, hi⟩ := hxs
      obtain ⟨hfx, hFx⟩ := milnorFunction_of_mem_source hψ hf (μ := μ) hi
      refine or_iff_not_imp_left.2 fun hlt ↦ ⟨i, hi, ?_⟩
      rcases mem_quadraticHandle_or_eq_of_le hμ₀ (by rw [hfx] at hlt; linarith)
        (by rw [hFx] at hx; linarith) with h | h
      · exact h
      · rw [hfx, h] at hlt
        exact absurd (le_of_eq (by ring)) hlt
    · rw [milnorFunction_of_forall_notMem (not_exists.1 hxs)] at hx
      exact .inl hx
  · rintro (hx | ⟨i, hi, hz⟩)
    · exact (milnorFunction_le hμ_nonneg x).trans hx
    · rw [(milnorFunction_of_mem_source hψ hf (μ := μ) hi).2]
      linarith [(mem_quadraticHandle.1 hz).2.1]

/-- **The boundary of `{F ≤ c - ε}`.** A point lies on the level `F = c - ε` exactly when it lies
on the top of every handle containing it, and on the level `f = c - ε` if it lies in no handle. -/
private theorem milnorFunction_eq_sub_iff (hμ_nonneg : ∀ r, 0 ≤ μ r) {y : M} :
    milnorFunction ψ f c μ y = c - ε ↔
      (∀ i, y ∈ milnorHandle ψ k ε μ i →
        -‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i y)).1‖ ^ 2 +
          ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i y)).2‖ ^ 2 -
          μ (‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i y)).1‖ ^ 2 +
            2 * ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i)
              (ψ i y)).2‖ ^ 2) = -ε) ∧
      (y ∉ ⋃ i, milnorHandle ψ k ε μ i → f y = c - ε) := by
  have hle := setOf_milnorFunction_le_sub hψ hf hμ₀ (k := k) hμ_nonneg
  constructor
  · intro hy
    refine ⟨fun i hi ↦ ?_, fun hy' ↦ ?_⟩
    · rw [(milnorFunction_of_mem_source hψ hf (μ := μ) hi.1).2] at hy
      linarith
    · have hmem : y ∈ {x | milnorFunction ψ f c μ x ≤ c - ε} := hy.le
      rw [hle] at hmem
      exact le_antisymm (hmem.resolve_right hy') (hy ▸ milnorFunction_le hμ_nonneg y)
  · rintro ⟨h₁, h₂⟩
    by_cases hy : ∃ i, y ∈ milnorHandle ψ k ε μ i
    · obtain ⟨i, hi⟩ := hy
      rw [(milnorFunction_of_mem_source hψ hf (μ := μ) hi.1).2]
      linarith [h₁ i hi]
    · have hfy := h₂ fun h ↦ hy (mem_iUnion.1 h)
      by_cases hys : ∃ i, y ∈ (ψ i).source
      · obtain ⟨i, hi⟩ := hys
        obtain ⟨hfx, hFx⟩ := milnorFunction_of_mem_source hψ hf (μ := μ) hi
        set e := EuclideanSpace.sumComplEquivProd ℝ fun j : Fin n ↦ j.val < k i
        rcases le_or_gt (2 * ε) (‖(e (ψ i y)).1‖ ^ 2 + 2 * ‖(e (ψ i y)).2‖ ^ 2) with h | h
        · rw [hFx, hμ₀ _ h, sub_zero, ← hfx, hfy]
        · -- Inside the ellipsoid, a point of the level `f = c - ε` lies in the handle.
          refine absurd ⟨i, hi, mem_quadraticHandle.2 ⟨?_, ?_, h.le⟩⟩ hy <;> linarith [hμ_nonneg
            (‖(e (ψ i y)).1‖ ^ 2 + 2 * ‖(e (ψ i y)).2‖ ^ 2)]
      · rwa [milnorFunction_of_forall_notMem (not_exists.1 hys)]

/-- Milnor's function and `f` have the same level `c + ε`: inside Milnor's ellipsoid
`‖u‖² + 2‖v‖² < 2ε` of a chart, `F ≤ f = c - ‖u‖² + ‖v‖² < c + ε`, and outside the ellipsoids
`F = f`. -/
private theorem milnorFunction_eq_add_iff (hμ_nonneg : ∀ r, 0 ≤ μ r) :
    milnorFunction ψ f c μ x = c + ε ↔ f x = c + ε := by
  by_cases hxs : ∃ i, x ∈ (ψ i).source
  · obtain ⟨i, hi⟩ := hxs
    obtain ⟨hfx, hFx⟩ := milnorFunction_of_mem_source hψ hf (μ := μ) hi
    set e := EuclideanSpace.sumComplEquivProd ℝ fun j : Fin n ↦ j.val < k i
    rcases le_or_gt (2 * ε) (‖(e (ψ i x)).1‖ ^ 2 + 2 * ‖(e (ψ i x)).2‖ ^ 2) with h | h
    · rw [hFx, hμ₀ _ h, sub_zero, ← hfx]
    · have hμx := hμ_nonneg (‖(e (ψ i x)).1‖ ^ 2 + 2 * ‖(e (ψ i x)).2‖ ^ 2)
      rw [hFx, hfx]
      constructor <;> intro h' <;> nlinarith
  · rw [milnorFunction_of_forall_notMem (not_exists.1 hxs)]

variable (hball : ∀ i, closedBall 0 √(2 * ε) ⊆ (ψ i).target)
include hball

variable [T2Space M]

omit [Fintype ι] hψ hf hμ₀ in
/-- The image of the closed ball of radius `√(2ε)` of a chart is closed, as the ball is compact. -/
private theorem isClosed_image_closedBall (i : ι) :
    IsClosed ((ψ i).toOpenPartialHomeomorph.symm '' closedBall 0 √(2 * ε)) :=
  (ψ i).toOpenPartialHomeomorph.isClosed_image_symm_of_isCompact (isCompact_closedBall _ _)
    (hball i)

/-- **Milnor's function is smooth.** -/
private theorem contMDiff_milnorFunction (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hμ : ContDiff ℝ ∞ μ) :
    ContMDiff I 𝓘(ℝ) ∞ (milnorFunction ψ f c μ) :=
  contMDiff_lowerOn (eqOn_zero_of_notMem_image hψ hf hμ₀)
    (isClosed_image_closedBall hball) (fun i ↦ (ψ i).open_source)
    (fun i ↦ ((ψ i).toOpenPartialHomeomorph.mapsTo_symm.mono_left (hball i)).image_subset) hfs
    fun i ↦
    -- `μ ((3 s + (t - c)) / 2)` is a smooth function of `(s, t) = (‖ψ i y‖², f y)`.
    have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ μ ((3 * p.1 + (p.2 - c)) / 2) :=
      hμ.comp (by fun_prop)
    hg.contMDiff.comp_contMDiffOn (((contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn
      (ψ i).contMDiffOn).prodMk_space hfs.contMDiffOn)

omit hball [T2Space M] in
/-- Milnor's function has the same sublevel `{F ≤ c + ε}` as `f`: inside Milnor's ellipsoid
`‖u‖² + 2‖v‖² < 2ε` of a chart, `f = c - ‖u‖² + ‖v‖² < c + ε`. -/
private theorem setOf_milnorFunction_le (hμ_nonneg : ∀ r, 0 ≤ μ r) :
    {x | milnorFunction ψ f c μ x ≤ c + ε} = {x | f x ≤ c + ε} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ (milnorFunction_le hμ_nonneg x).trans hx⟩
  by_cases hxs : ∃ i, x ∈ (ψ i).source
  · obtain ⟨i, hi⟩ := hxs
    obtain ⟨hfx, hFx⟩ := milnorFunction_of_mem_source hψ hf (μ := μ) hi
    set a := ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).1‖ ^ 2
    set b := ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).2‖ ^ 2
    rcases le_or_gt (2 * ε) (a + 2 * b) with h | h
    · rw [mem_ofPred_eq, hFx, hμ₀ _ h, sub_zero, ← hfx] at hx
      exact hx
    · have ha : 0 ≤ a := sq_nonneg _
      rw [mem_ofPred_eq, hfx]
      linarith
  · rwa [mem_ofPred_eq, milnorFunction_of_forall_notMem (not_exists.1 hxs)] at hx

omit hball [T2Space M] in
/-- A point with `F ≤ c - ε` outside the balls of radius `√(2ε)` of the charts lies in the lower
sublevel `{f ≤ c - ε}`. -/
private theorem le_of_milnorFunction_le (hx : milnorFunction ψ f c μ x ≤ c - ε)
    (hxε : ∀ i, x ∈ (ψ i).source → √(2 * ε) < ‖ψ i x‖) : f x ≤ c - ε := by
  by_cases hxs : ∃ i, x ∈ (ψ i).source
  · obtain ⟨i, hi⟩ := hxs
    rwa [← milnorFunction_eq_of_sqrt_lt hψ hf hμ₀ hi (hxε i hi)]
  · rwa [← milnorFunction_of_forall_notMem (f := f) (c := c) (μ := μ) (not_exists.1 hxs)]

/-- Milnor's function has no critical points in the band `F⁻¹[c - ε, c + ε]`, provided the
critical points of `f` in the band `f⁻¹[c - ε, c + ε]` lie in the chart sources. -/
private theorem mfderiv_milnorFunction_ne_zero_of_mem_Icc
    (hε : 0 < ε) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hμ : ContDiff ℝ ∞ μ) (hμa : Antitone μ)
    (hμ_nonneg : ∀ r, 0 ≤ μ r) (hμ_eq : ∀ r ≤ ε, μ r = 2 * ε)
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source)
    (h₁ : c - ε ≤ milnorFunction ψ f c μ x) (h₂ : milnorFunction ψ f c μ x ≤ c + ε) :
    mfderiv I 𝓘(ℝ) (milnorFunction ψ f c μ) x ≠ 0 := by
  by_cases hxs : ∃ i, x ∈ (ψ i).source
  · obtain ⟨i, hi⟩ := hxs
    exact mfderiv_milnorFunction_ne_zero hψ hf hε hμ hμa hμ_nonneg hμ_eq
      ((contMDiff_milnorFunction hψ hf hμ₀ hball hfs hμ).mdifferentiableAt (by simp)) hi h₁
  · exact mfderiv_lowerOn_ne_zero_of_forall_notMem (eqOn_zero_of_notMem_image hψ hf hμ₀)
      (isClosed_image_closedBall hball)
      (fun i ↦ ((ψ i).toOpenPartialHomeomorph.mapsTo_symm.mono_left (hball i)).image_subset) hcrit
      (not_exists.1 hxs) ⟨h₁, h₂⟩

end MilnorFunction

/-- In a normal-form chart `φ` of `f`, every critical point lies on the level `c`: along the
curve `t ↦ φ⁻¹(t • φ x)` the function is `c + t² (f x - c)`, with derivative `2 (f x - c)` at
`t = 1`. -/
theorem _root_.PartialDiffeomorph.mfderiv_ne_zero_of_mem_source_of_ne_level {m : WithTop ℕ∞}
    (φ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) m)
    (hm : m ≠ 0) {k : ℕ}
    (hfφ : ∀ y ∈ φ.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * φ y j ^ 2)
    {x : M} (hfx : MDifferentiableAt I 𝓘(ℝ) f x) (hx : x ∈ φ.source) (hxc : f x ≠ c) :
    mfderiv I 𝓘(ℝ) f x ≠ 0 := by
  intro h0
  set y := φ x
  have hy : y ∈ φ.target := φ.map_source hx
  set γ : ℝ → M := fun t ↦ φ.symm (t • y)
  have hγ1 : γ 1 = x := by simp only [γ, one_smul]; exact φ.left_inv hx
  rw [← hγ1] at h0 hfx
  have hd := φ.hasDerivAt_comp_symm_of_mfderiv_eq_zero hm
    (differentiableAt_id.smul_const y) (by simpa using hy) hfx h0
  have hsum (t : ℝ) : ∑ j, (if j.val < k then -1 else 1) * (t • y) j ^ 2 =
      t ^ 2 * ∑ j, (if j.val < k then (-1 : ℝ) else 1) * y j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have heq : f ∘ γ =ᶠ[𝓝 1] fun t ↦ c + t ^ 2 * (f x - c) := by
    filter_upwards [((continuous_id.smul continuous_const).continuousAt (x := (1 : ℝ))
      (f := fun t : ℝ ↦ t • y)).preimage_mem_nhds
        (φ.open_target.mem_nhds (by simpa using hy))] with t (ht : t • y ∈ φ.target)
    refine (hfφ _ (φ.map_target ht)).trans ?_
    rw [φ.right_inv ht, hsum, hfφ x hx]
    ring
  have hq := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (f x - c)).const_add c
  have hval := (hq.congr_of_eventuallyEq heq).unique hd
  exact hxc (by linear_combination hval / 2)

/-- **The handle of a chart is a product of discs.** In the coordinates of the chart `ψ i`, split
into the first `k i` and the remaining coordinates, the handle `milnorHandle ψ k ε μ i` is Milnor's
handle `TauCeti.quadraticHandle ε μ`, which the rescaling `TauCeti.quadraticHandleMap` identifies
with the product of the closed unit balls. On the core it divides the coordinates by `√ε`: the
point with coordinates `√ε • (w, 0)` corresponds to `(w, 0)`. -/
private theorem exists_milnorHandle_homeomorph
    {ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞}
    {k : ι → ℕ} {μ : ℝ → ℝ} (hε : 0 < ε) (hμ : Continuous μ) (hμa : Antitone μ) (hμε : ε < μ ε)
    (hμ₀ : ∀ r, 2 * ε ≤ r → μ r = 0) (hμ_pos : ∀ r < 2 * ε, 0 < μ r)
    (hball : ∀ i, closedBall 0 √(2 * ε) ⊆ (ψ i).target) (i : ι) :
    ∃ e : milnorHandle ψ k ε μ i ≃ₜ closedBall (0 : EuclideanSpace ℝ {j : Fin n // j.val < k i}) 1 ×
        closedBall (0 : EuclideanSpace ℝ {j : Fin n // ¬j.val < k i}) 1,
      (∀ x, ((e x).1 : EuclideanSpace ℝ {j : Fin n // j.val < k i}) = (quadraticHandleMap ε μ
          (EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x))).1 ∧
        ((e x).2 : EuclideanSpace ℝ {j : Fin n // ¬j.val < k i}) = (quadraticHandleMap ε μ
          (EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x))).2) ∧
      ∀ w : closedBall (0 : EuclideanSpace ℝ {j : Fin n // j.val < k i}) 1,
        (e.symm (w, ⟨0, mem_closedBall_self zero_le_one⟩) : M) =
          (ψ i).toOpenPartialHomeomorph.symm
            (√ε • (EuclideanSpace.sumComplEquivProd ℝ fun j : Fin n ↦ j.val < k i).symm
              (w, 0)) := by
  set L := EuclideanSpace.sumComplEquivProd ℝ fun j : Fin n ↦ j.val < k i
  set φ := (ψ i).toOpenPartialHomeomorph
  -- Milnor's handle lies in the ellipsoid `‖u‖² + 2‖v‖² ≤ 2ε`, inside the chart target.
  have htarget : L ⁻¹' quadraticHandle ε μ ⊆ (ψ i).target := fun z hz ↦ by
    have h := EuclideanSpace.norm_fst_sumComplEquivProd_sq_add_norm_snd_sq
      (p := fun j : Fin n ↦ j.val < k i) z
    refine hball i (mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_))
    nlinarith [(mem_quadraticHandle.1 hz).2.2, sq_nonneg ‖(L z).2‖]
  have himage : (ψ i).toOpenPartialHomeomorph '' milnorHandle ψ k ε μ i =
      L ⁻¹' quadraticHandle ε μ := by
    rw [milnorHandle]
    exact ((ψ i).toOpenPartialHomeomorph.image_source_inter_eq' _).trans <|
      ((ψ i).toOpenPartialHomeomorph.target_inter_inv_preimage_preimage _).trans <|
        inter_eq_right.2 htarget
  set e := (φ.homeomorphOfImageSubsetSource inter_subset_left himage).trans
    ((L.toHomeomorph.subtype fun _ ↦ Iff.rfl).trans
      (quadraticHandleHomeomorph hε hμa hμε hμ hμ₀ hμ_pos))
  have he (x) : ((e x).1 : EuclideanSpace ℝ {j : Fin n // j.val < k i}) =
        (quadraticHandleMap ε μ (L (ψ i x))).1 ∧
      ((e x).2 : EuclideanSpace ℝ {j : Fin n // ¬j.val < k i}) =
        (quadraticHandleMap ε μ (L (ψ i x))).2 :=
    ⟨coe_fst_quadraticHandleHomeomorph hε hμa hμε hμ hμ₀ hμ_pos _,
      coe_snd_quadraticHandleHomeomorph hε hμa hμε hμ hμ₀ hμ_pos _⟩
  refine ⟨e, he, fun w ↦ ?_⟩
  -- The point with coordinates `√ε • (w, 0)` lies in the handle, and the rescaling
  -- `TauCeti.quadraticHandleMap` sends it to `(w, 0)`.
  set z := √ε • L.symm ((w : EuclideanSpace ℝ {j : Fin n // j.val < k i}), 0)
  have hLz : L z = (√ε • (w : EuclideanSpace ℝ {j : Fin n // j.val < k i}), 0) := by
    simp [z]
  have hzH : L z ∈ quadraticHandle ε μ :=
    hLz ▸ sqrt_smul_mk_zero_mem_quadraticHandle hε hμa hμε (mem_closedBall_zero_iff.1 w.property)
  have hz : z ∈ φ.target := htarget hzH
  have hψz : ψ i (φ.symm z) = z := φ.right_inv hz
  -- `milnorHandle ψ k ε μ i` is the intersection of the source of `ψ i` with the preimage of
  -- Milnor's handle, so membership is a pair of memberships.
  have hx : φ.symm z ∈ milnorHandle ψ k ε μ i :=
    ⟨φ.map_target hz, by rwa [mem_preimage, mem_preimage, hψz]⟩
  have hq : quadraticHandleMap ε μ (L (ψ i (φ.symm z))) =
      ((w : EuclideanSpace ℝ {j : Fin n // j.val < k i}), 0) := by
    rw [hψz, hLz, quadraticHandleMap_sqrt_smul_mk_zero hε]
  suffices e.symm (w, ⟨0, mem_closedBall_self zero_le_one⟩) = ⟨φ.symm z, hx⟩ from
    congrArg Subtype.val this
  rw [Homeomorph.symm_apply_eq]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [(he _).1]
    exact (congrArg Prod.fst hq).symm
  · rw [(he _).2]
    exact (congrArg Prod.snd hq).symm

section CellAttachment

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- **Cell attachment in disjoint Morse charts.** Let `f` be smooth, and let `ψ i` be charts of
`M` with pairwise disjoint sources, each containing the closed ball of radius `√(2ε)` about `0`
in its target, in which `f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²`. Suppose the band
`f⁻¹[c - ε, c + ε]` is compact and its critical points lie in the chart sources. The cell of the
chart `ψ i` is the disc `{‖y‖² ≤ ε, yⱼ = 0 for j ≥ k i}` of the first `min (k i) n` coordinates,
read in `M`.

Then the intersection with `{f ≤ c + ε}` of the lower sublevel `{f ≤ c - ε}` with these cells
attached is a strong deformation retract of `{f ≤ c + ε}`: there is a retraction of
`{f ≤ c + ε}` onto it, and a homotopy in `{f ≤ c + ε}` from this retraction to the identity which
fixes it pointwise. For `0 ≤ ε` the cells lie in `{f ≤ c}`, so the intersection does not change
the retract: it is the lower sublevel with the cells attached. For `ε ≤ 0` the sublevel
`{f ≤ c + ε}` lies in `{f ≤ c - ε}`, and the retraction is the identity. -/
theorem exists_sublevel_union_cells_deformation [Finite ι] (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source)) (k : ι → ℕ)
    (hball : ∀ i, closedBall 0 √(2 * ε) ⊆ (ψ i).target)
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source) :
    ∃ r : C({x | f x ≤ c + ε}, ↥({x | f x ≤ c + ε} ∩ ({x | f x ≤ c - ε} ∪
        ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0}))),
      (∀ x, r (ContinuousMap.inclusion inter_subset_left x) = x) ∧
      Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel
        (ContinuousMap.id _) {x | (x : M) ∈ {x | f x ≤ c - ε} ∪
          ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0}}) := by
  rcases le_or_gt ε 0 with hε | hε
  · -- For `ε ≤ 0` the sublevel `{f ≤ c + ε}` lies in `{f ≤ c - ε}`, so the retraction is trivial.
    have hsub : ∀ x : {x | f x ≤ c + ε}, (x : M) ∈ {x | f x ≤ c - ε} ∪
        ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0} :=
      -- `x.2 : (x : M) ∈ {x | f x ≤ c + ε}` is the inequality `f x ≤ c + ε` by the definition of
      -- membership in a set-builder set.
      fun x ↦ Or.inl (le_trans (b := c + ε) x.property (by linarith))
    exact ⟨⟨fun x ↦ ⟨x.val, x.property, hsub x⟩, continuous_subtypeVal.subtype_mk _⟩, fun x ↦ rfl,
      ⟨ContinuousMap.HomotopyRel.refl _ _⟩⟩
  have := Fintype.ofFinite ι
  -- Milnor's cutoff, equal to `2ε` on `(-∞, ε]` and to `0` on `[2ε, ∞)`.
  obtain ⟨μ, hμ, hμa, hμ_nonneg, hμ₀, hμ_eq, -⟩ :=
    exists_contDiff_antitone_cutoff (by linarith : ε < 2 * ε) (by positivity : 0 ≤ 2 * ε)
  set F := milnorFunction ψ f c μ
  set S := {x | f x ≤ c - ε} ∪
    ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0}
  have hFs : ContMDiff I 𝓘(ℝ) ∞ F := contMDiff_milnorFunction hψ hf hμ₀ hball hfs hμ
  have hX : {x | F x ≤ c + ε} = {x | f x ≤ c + ε} := setOf_milnorFunction_le hψ hf hμ₀ hμ_nonneg
  have hSY : S ⊆ {x | F x ≤ c - ε} :=
    union_subset (fun x hx ↦ (milnorFunction_le hμ_nonneg x).trans hx) <| iUnion_subset
      fun i x ⟨hxi, hxε, hxv⟩ ↦ milnorFunction_le_of_mem_cell hψ hf hμ_eq hxi hxε hxv
  have hab : c - ε ≤ c + ε := by linarith
  have hYX : {x | F x ≤ c - ε} ⊆ {x | F x ≤ c + ε} := fun _ hx ↦ le_trans hx hab
  have hFcompact : IsCompact (F ⁻¹' Icc (c - ε) (c + ε)) :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hFs.continuous) fun x hx ↦
      ⟨hx.1.trans (milnorFunction_le hμ_nonneg x), (Set.ext_iff.1 hX x).1 hx.2⟩
  -- `{F ≤ c + ε}` retracts onto `{F ≤ c - ε}`, as `F` has no critical points in the compact band,
  -- which retracts onto `S`, as lowering the positive coordinates of a chart lowers `F`. The charts
  -- enter through their open partial homeomorphisms, with the same source and forward map.
  exact hX ▸ ContinuousMap.HomotopicRel.exists_inter_deformation_trans hYX
    (inter_subset_right.trans hSY)
    (sublevelInclusion_eq_inclusion F hab ▸ exists_sublevelDeformation hFs hab hFcompact fun _ ↦
      mfderiv_milnorFunction_ne_zero_of_mem_Icc hψ hf hμ₀ hball hε hfs hμ hμa hμ_nonneg hμ_eq hcrit)
    (exists_inter_sublevel_union_cells_deformation
      (fun i ↦ (ψ i).toOpenPartialHomeomorph) hψ k hball hf (X := {x | F x ≤ c - ε})
      (fun _ ↦ le_of_milnorFunction_le hψ hf hμ₀)
      (fun i x hx hxε s hs ↦
        (milnorFunction_symm_scale_le hψ hf hμa (hball i) hx.2 hxε hs).trans hx.1))

/-- **Handle attachment in disjoint Morse charts** (Milnor, remark in the proof of Theorem 3.2, for
one critical point). Let `0 < ε`, let `f` be smooth, and let `ψ i` be charts of `M` with pairwise
disjoint sources, each containing the closed ball of radius `√(2ε)` about `0` in its target, in
which `f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²`. Suppose the band `f⁻¹[c - ε, c + ε]` is compact
and its critical points lie in the chart sources.

Then there are handles `H i` in the chart sources, on or above the level `f⁻¹(c - ε)`, and a
diffeomorphism `Φ` of `M` carrying the upper sublevel `{f ≤ c + ε}` onto the lower sublevel
`{f ≤ c - ε}` with the handles attached. Each handle is homeomorphic to the product
`D^{k i} × D^{n - k i}` of closed unit balls in the first `k i` and in the remaining coordinates (if
`k i > n`, read `n` for `k i`: all `n` coordinates are then negative), by a homeomorphism `e i`
carrying:
* its intersection with `{f ≤ c - ε}` onto `∂D^{k i} × D^{n - k i}`;
* its core, the points whose coordinates beyond the first `k i` vanish, onto `D^{k i} × 0`;
* on that core, the point with coordinates `√ε • (w, 0)` to `(w, 0)`, so that `e i` restricts to
  the cell `{‖y‖² ≤ ε, yⱼ = 0 for j ≥ k i}` of the chart as the rescaling by `1 / √ε`.

`Φ` carries the level `f⁻¹(c + ε)` onto the boundary of the attached space: the points on the top
`D^{k i} × ∂D^{n - k i}` of every handle containing them, and on the level `f⁻¹(c - ε)` outside the
handles. -/
theorem exists_diffeomorph_sublevel_eq_union_handles [Finite ι] (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source)) (k : ι → ℕ) (hε : 0 < ε)
    (hball : ∀ i, closedBall 0 √(2 * ε) ⊆ (ψ i).target)
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source) :
    ∃ (H : ι → Set M)
      (e : ∀ i, H i ≃ₜ closedBall (0 : EuclideanSpace ℝ {j : Fin n // j.val < k i}) 1 ×
        closedBall (0 : EuclideanSpace ℝ {j : Fin n // ¬j.val < k i}) 1) (Φ : M ≃ₘ⟮I, I⟯ M),
      (∀ i, H i ⊆ (ψ i).source) ∧ (∀ i (x : H i), c - ε ≤ f x) ∧
      (∀ i (x : H i),
        f x ≤ c - ε ↔ ‖((e i x).1 : EuclideanSpace ℝ {j : Fin n // j.val < k i})‖ = 1) ∧
      (∀ i (x : H i), ((e i x).2 : EuclideanSpace ℝ {j : Fin n // ¬j.val < k i}) = 0 ↔
        ∀ j : Fin n, k i ≤ j.val → ψ i x j = 0) ∧
      (∀ i (w : closedBall (0 : EuclideanSpace ℝ {j : Fin n // j.val < k i}) 1),
        ((e i).symm (w, ⟨0, mem_closedBall_self zero_le_one⟩) : M) =
          (ψ i).toOpenPartialHomeomorph.symm
            (√ε • (EuclideanSpace.sumComplEquivProd ℝ fun j : Fin n ↦ j.val < k i).symm (w, 0))) ∧
      (∀ x, Φ x ∈ {x | f x ≤ c - ε} ∪ ⋃ i, H i ↔ f x ≤ c + ε) ∧
      ∀ x, f x = c + ε ↔
        (∀ i (h : Φ x ∈ H i),
          ‖((e i ⟨Φ x, h⟩).2 : EuclideanSpace ℝ {j : Fin n // ¬j.val < k i})‖ = 1) ∧
        (Φ x ∉ ⋃ i, H i → f (Φ x) = c - ε) := by
  have := Fintype.ofFinite ι
  -- Milnor's cutoff, equal to `2ε` on `(-∞, ε]`, positive on `(-∞, 2ε)` and `0` on `[2ε, ∞)`.
  obtain ⟨μ, hμ, hμa, hμ_nonneg, hμ₀, hμ_eq, hμ_pos⟩ :=
    exists_contDiff_antitone_cutoff (by linarith : ε < 2 * ε) (by positivity : 0 ≤ 2 * ε)
  have hμε : ε < μ ε := by rw [hμ_eq ε le_rfl]; linarith
  set F := milnorFunction ψ f c μ
  have hFs : ContMDiff I 𝓘(ℝ) ∞ F := contMDiff_milnorFunction hψ hf hμ₀ hball hfs hμ
  have hX : {x | F x ≤ c + ε} = {x | f x ≤ c + ε} := setOf_milnorFunction_le hψ hf hμ₀ hμ_nonneg
  have hab : c - ε ≤ c + ε := by linarith
  have hFcompact : IsCompact (F ⁻¹' Icc (c - ε) (c + ε)) :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hFs.continuous) fun x hx ↦
      ⟨hx.1.trans (milnorFunction_le hμ_nonneg x), (Set.ext_iff.1 hX x).1 hx.2⟩
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_sublevel hFs hab hFcompact fun _ ↦
    mfderiv_milnorFunction_ne_zero_of_mem_Icc hψ hf hμ₀ hball hε hfs hμ hμa hμ_nonneg hμ_eq hcrit
  -- In the coordinates of the chart `ψ i`, its handle is Milnor's handle, a product of discs.
  choose e he hcore using fun i ↦ exists_milnorHandle_homeomorph (k := k) hε hμ.continuous hμa
    hμε hμ₀ (hμ_pos (by positivity)) hball i
  refine ⟨milnorHandle ψ k ε μ, e, Φ, fun i ↦ inter_subset_left, fun i x ↦ ?_, fun i x ↦ ?_,
    fun i x ↦ ?_, hcore, fun x ↦ ?_, fun x ↦ ?_⟩
  · -- The handle lies on or above the level `c - ε` of `f`.
    rw [(milnorFunction_of_mem_source hψ hf (μ := μ) x.property.1).1]
    linarith [(mem_quadraticHandle.1 x.property.2).1]
  · -- The handle meets the lower sublevel in its attaching region.
    have hfx := (milnorFunction_of_mem_source hψ hf (μ := μ) x.property.1).1
    rw [(he i x).1, norm_fst_quadraticHandleMap_eq_one_iff hε, hfx]
    have := (mem_quadraticHandle.1 x.property.2).1
    constructor <;> intro h <;> linarith
  · -- The core of the handle is the set where the coordinates beyond the first `k i` vanish.
    rw [(he i x).2, quadraticHandleMap_snd_eq_zero_iff hμa hμε x.property.2,
      EuclideanSpace.snd_sumComplEquivProd_eq_zero_iff]
    simp only [not_lt]
  · rw [← setOf_milnorFunction_le_sub hψ hf hμ₀ hμ_nonneg, mem_ofPred_eq, (hΦ x).1,
      ← mem_ofPred_eq (p := fun x ↦ F x ≤ c + ε), hX, mem_ofPred_eq]
  · rw [← milnorFunction_eq_add_iff hψ hf hμ₀ hμ_nonneg, ← (hΦ x).2,
      milnorFunction_eq_sub_iff hψ hf hμ₀ hμ_nonneg]
    refine and_congr_left' (forall_congr' fun i ↦ ⟨fun h hi ↦ ?_, fun h hi ↦ ?_⟩)
    · rw [(he i ⟨Φ x, hi⟩).2, norm_snd_quadraticHandleMap_eq_one_iff hμa hμε hi.2]
      exact h hi
    · have h' := h hi
      rwa [(he i ⟨Φ x, hi⟩).2, norm_snd_quadraticHandleMap_eq_one_iff hμa hμε hi.2] at h'

/-- **Milnor's cell attachment theorem.** Let `f` be a Morse function on a Hausdorff manifold whose
band `f⁻¹[c - δ, c + δ]` is compact, for some `0 < δ`. Then there are a width `0 < ε₀ ≤ δ` and
normalized Morse charts `ψ p` with pairwise disjoint sources, indexed by the critical points `p`
on the level `f⁻¹(c)`, with `ψ p p = 0`, with the closed ball of radius `√(2ε₀)` in the target of
`ψ p`, and in which `f = c - Σ_{i < λ} yᵢ² + Σ_{i ≥ λ} yᵢ²`, where `λ` is the Morse index of `f`
at `p`. For every width `0 < ε ≤ ε₀`, the cell at `p` is the disc
`{‖y‖² ≤ ε, yᵢ = 0 for i ≥ λ}` of its negative coordinates, read in `M` through `ψ p`.

The lower sublevel `{f ≤ c - ε}` with these cells attached is a strong deformation retract of
`{f ≤ c + ε}`, for every such `ε`: there is a retraction of `{f ≤ c + ε}` onto it, and a
homotopy in `{f ≤ c + ε}` from this retraction to the identity which fixes it pointwise. -/
theorem IsMorse.exists_sublevel_union_cells_deformation (hf : IsMorse I f) {δ : ℝ} (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε₀, 0 < ε₀ ∧ ε₀ ≤ δ ∧
      ∃ ψ : ↥(criticalPoints I f ∩ f ⁻¹' {c}) →
          PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧
        (∀ p, ↑p ∈ (ψ p).source ∧ ψ p p = 0 ∧ closedBall 0 √(2 * ε₀) ⊆ (ψ p).target ∧
          ∀ y ∈ (ψ p).source,
            f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2) ∧
        ∀ ε, 0 < ε → ε ≤ ε₀ →
        ∃ r : C({x | f x ≤ c + ε}, ↥({x | f x ≤ c + ε} ∩ ({x | f x ≤ c - ε} ∪
            ⋃ p, (ψ p).source ∩ ψ p ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧
              ∀ i : Fin (Module.finrank ℝ E), manifoldMorseIndex I f p ≤ i.val → y i = 0}))),
          (∀ x, r (ContinuousMap.inclusion inter_subset_left x) = x) ∧
          Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel
            (ContinuousMap.id _) {x | (x : M) ∈ {x | f x ≤ c - ε} ∪
              ⋃ p, (ψ p).source ∩ ψ p ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧
                ∀ i : Fin (Module.finrank ℝ E), manifoldMorseIndex I f p ≤ i.val → y i = 0}}) := by
  obtain ⟨_, ε₀, hε₀, hε₀δ, ψ, hψ, hψ₀, hball, hψf, hband, hcrit⟩ :=
    hf.exists_morseCharts_of_isCompact hδ hcompact
  refine ⟨ε₀, hε₀, hε₀δ, ψ, hψ, fun p ↦ ⟨(hψ₀ p).1, (hψ₀ p).2, hball p, hψf p⟩,
    fun ε hε hεε₀ ↦ TauCeti.exists_sublevel_union_cells_deformation hf.contMDiff ψ hψ _
      (fun p ↦ (closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))).trans (hball p))
      hψf
      (hband.of_isClosed_subset (isClosed_Icc.preimage hf.contMDiff.continuous)
        (preimage_mono (Icc_subset_Icc (by linarith) (by linarith))))
      fun x hx ↦ hcrit ⟨hx.1, Icc_subset_Icc (by linarith) (by linarith) hx.2⟩⟩

/-- **Milnor's handle attachment theorem** (Milnor, remark in the proof of Theorem 3.2, for one
critical point). Let `f` be a Morse function on a Hausdorff manifold of dimension `m` whose band
`f⁻¹[c - δ, c + δ]` is compact, for some `0 < δ`. Then there are a width `0 < ε ≤ δ` and normalized
Morse charts `ψ p` with pairwise disjoint sources, indexed by the critical points `p` on the level
`f⁻¹(c)`, with `ψ p p = 0`, with the closed ball of radius `√(2ε)` in the target of `ψ p`, and in
which `f = c - Σ_{i < λ} yᵢ² + Σ_{i ≥ λ} yᵢ²`, where `λ` is the Morse index of `f` at `p`.

Attaching one handle `D^λ × D^(m-λ)` at each critical point turns the lower sublevel
`{f ≤ c - ε}` into the upper one `{f ≤ c + ε}`, up to a diffeomorphism `Φ` of `M`: the conclusion
of `TauCeti.exists_diffeomorph_sublevel_eq_union_handles` holds for these charts. -/
theorem IsMorse.exists_diffeomorph_sublevel_eq_union_handles (hf : IsMorse I f) {δ : ℝ}
    (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧
      ∃ ψ : ↥(criticalPoints I f ∩ f ⁻¹' {c}) →
          PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧
        (∀ p, ↑p ∈ (ψ p).source ∧ ψ p p = 0 ∧ closedBall 0 √(2 * ε) ⊆ (ψ p).target ∧
          ∀ y ∈ (ψ p).source,
            f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2) ∧
        ∃ (H : ↥(criticalPoints I f ∩ f ⁻¹' {c}) → Set M)
          (e : ∀ p, H p ≃ₜ closedBall (0 : EuclideanSpace ℝ
              {i : Fin (Module.finrank ℝ E) // i.val < manifoldMorseIndex I f p}) 1 ×
            closedBall (0 : EuclideanSpace ℝ
              {i : Fin (Module.finrank ℝ E) // ¬i.val < manifoldMorseIndex I f p}) 1)
          (Φ : M ≃ₘ⟮I, I⟯ M),
          (∀ p, H p ⊆ (ψ p).source) ∧ (∀ p (x : H p), c - ε ≤ f x) ∧
          (∀ p (x : H p), f x ≤ c - ε ↔ ‖((e p x).1 : EuclideanSpace ℝ
            {i : Fin (Module.finrank ℝ E) // i.val < manifoldMorseIndex I f p})‖ = 1) ∧
          (∀ p (x : H p), ((e p x).2 : EuclideanSpace ℝ
              {i : Fin (Module.finrank ℝ E) // ¬i.val < manifoldMorseIndex I f p}) = 0 ↔
            ∀ i : Fin (Module.finrank ℝ E), manifoldMorseIndex I f p ≤ i.val → ψ p x i = 0) ∧
          (∀ (p : ↥(criticalPoints I f ∩ f ⁻¹' {c})) (w : closedBall (0 : EuclideanSpace ℝ
              {i : Fin (Module.finrank ℝ E) // i.val < manifoldMorseIndex I f p}) 1),
            ((e p).symm (w, ⟨0, mem_closedBall_self zero_le_one⟩) : M) =
              (ψ p).toOpenPartialHomeomorph.symm (√ε • (EuclideanSpace.sumComplEquivProd ℝ
                fun i : Fin (Module.finrank ℝ E) ↦ i.val < manifoldMorseIndex I f p).symm (w, 0))) ∧
          (∀ x, Φ x ∈ {x | f x ≤ c - ε} ∪ ⋃ p, H p ↔ f x ≤ c + ε) ∧
          ∀ x, f x = c + ε ↔
            (∀ p (h : Φ x ∈ H p), ‖((e p ⟨Φ x, h⟩).2 : EuclideanSpace ℝ
              {i : Fin (Module.finrank ℝ E) // ¬i.val < manifoldMorseIndex I f p})‖ = 1) ∧
            (Φ x ∉ ⋃ p, H p → f (Φ x) = c - ε) := by
  obtain ⟨_, ε, hε, hεδ, ψ, hψ, hψ₀, hball, hψf, hband, hcrit⟩ :=
    hf.exists_morseCharts_of_isCompact hδ hcompact
  exact ⟨ε, hε, hεδ, ψ, hψ, fun p ↦ ⟨(hψ₀ p).1, (hψ₀ p).2, hball p, hψf p⟩,
    TauCeti.exists_diffeomorph_sublevel_eq_union_handles hf.contMDiff ψ hψ _ hε hball hψf hband
      hcrit⟩

end CellAttachment

end TauCeti
