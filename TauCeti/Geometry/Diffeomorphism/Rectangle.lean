/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Diffeomorphism.Topology
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Icc
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.Instances.Rectangle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Diffeomorphisms of a rectangle that slide along its horizontal segments

Let `R = [a, b] × [c, d]`. This file studies the diffeomorphisms of `R` that are the identity on
a neighbourhood of the boundary and map each horizontal segment `[a, b] × {y}` to itself
(`TauCeti.rectangleRowSubgroup`). Such a diffeomorphism has the form `(x, y) ↦ (h_y x, y)`, a
family, smooth in the vertical parameter `y`, of diffeomorphisms `h_y` of `[a, b]` equal to the
identity near both ends, with `h_y` the identity for `y` near `c` and `d`; its differential maps
the horizontal unit field to a positive multiple of itself. In Smale's proof that the
diffeomorphisms of the square equal to the identity near the boundary form a contractible space,
these are the diffeomorphisms that remain once the pushed-forward horizontal field has been
deformed back to the horizontal field.

They form a contractible space for the weak Whitney topology. The contraction straightens each
row by the straight line to the identity, as `TauCeti.straightenIcc` does for one interval: at
time `t ∈ [0, 1]` a diffeomorphism `f` is moved to

`(x, y) ↦ ((1 - t) (f (x, y)).1 + t x, y)`

(`TauCeti.straightenRectangle`). The contraction is smooth in the time and the point jointly
(`TauCeti.contMDiff_straightenRectangle`), fixes the identity at all times, and is continuous in
the diffeomorphism (`TauCeti.continuous_straightenRectangle`).

Each intermediate map is a diffeomorphism. Extend the horizontal displacement
`(x, y) ↦ (f (x, y)).1 - x` of `f` to the plane through the projection onto `R`; it vanishes off
the open rectangle and it is `C^n`, because `f` is the identity near the boundary. Then
`F (x, y) = (x + δ (x, y), y)` is inverted by the corresponding map of `f⁻¹`, so on each
horizontal line `x ↦ x + δ (x, y)` is a continuous injection, the identity far out, hence strictly
increasing, with nonvanishing and so positive derivative. The deformation
`(x, y) ↦ (x + s δ (x, y), y)`, `s ∈ [0, 1]`, is then a bijection of the plane whose differential
is triangular with positive diagonal; by the inverse function theorem it is a homeomorphism with
`C^n` inverse (`Homeomorph.contDiff_symm`), and it restricts to a diffeomorphism of `R`.

## Main definitions

* `Diffeomorph.sndPreservingSubgroup`: the diffeomorphisms of a product `M × N` that preserve
  the second coordinate.
* `TauCeti.rectangleRowSubgroup`: the diffeomorphisms of `[a, b] × [c, d]` equal to the identity
  near the boundary that preserve the second coordinate.
* `TauCeti.straightenRectangle`: the row-wise straight-line contraction of such a diffeomorphism.
* `TauCeti.straighteningHomotopyRectangle`: the contraction as a homotopy from the identity to the
  constant map at the identity, fixing the identity.

## Main results

* `TauCeti.contMDiff_straightenRectangle`: the contraction is smooth in the time parameter.
* `TauCeti.continuous_straightenRectangle`: the contraction is jointly continuous.
* `TauCeti.contractibleSpace_rectangleRowSubgroup`: the diffeomorphisms of `[a, b] × [c, d]`
  equal to the identity near the boundary that preserve the horizontal segments form a
  contractible space.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626.
-/

public section

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney TauCeti.ManifoldWeakWhitney

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}

/-- The subgroup of self-diffeomorphisms of a product `M × N` that preserve the second coordinate,
that is, map each slice `M × {y}` to itself. -/
def sndPreservingSubgroup : Subgroup ((M × N) ≃ₘ^n⟮I.prod J, I.prod J⟯ (M × N)) where
  carrier := {f | ∀ p, (f p).2 = p.2}
  one_mem' _ := rfl
  mul_mem' {f g} hf hg p := (hf (g p)).trans (hg p)
  inv_mem' {f} hf p := by
    have h := hf (f.symm p)
    rw [apply_symm_apply] at h
    exact h.symm

/-- Membership in `Diffeomorph.sndPreservingSubgroup` is preservation of the second coordinate. -/
@[simp]
theorem mem_sndPreservingSubgroup_iff {f : (M × N) ≃ₘ^n⟮I.prod J, I.prod J⟯ (M × N)} :
    f ∈ sndPreservingSubgroup ↔ ∀ p, (f p).2 = p.2 :=
  Iff.rfl

end Diffeomorph

namespace TauCeti

variable {a b c d : ℝ} [Fact (a < b)] [Fact (c < d)] {n : ℕ∞ω}

variable (a b c d n) in
/-- The `C^n` diffeomorphisms of the rectangle `[a, b] × [c, d]` that are the identity on a
neighbourhood of the boundary and map each horizontal segment `[a, b] × {y}` to itself. -/
abbrev rectangleRowSubgroup : Subgroup
    ((Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)) :=
  Diffeomorph.nhdsFixingSubgroup (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)) ⊓
    Diffeomorph.sndPreservingSubgroup

/-- The projection of the plane onto the rectangle `[a, b] × [c, d]`. -/
private def projRect (z : ℝ × ℝ) : Icc a b × Icc c d :=
  (projIcc a b (Fact.out : a < b).le z.1, projIcc c d (Fact.out : c < d).le z.2)

private theorem continuous_projRect : Continuous (projRect (a := a) (b := b) (c := c) (d := d)) :=
  (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)

private theorem projRect_of_mem {z : ℝ × ℝ} (h₁ : z.1 ∈ Icc a b) (h₂ : z.2 ∈ Icc c d) :
    projRect z = (⟨z.1, h₁⟩, ⟨z.2, h₂⟩) :=
  Prod.ext (projIcc_of_mem (Fact.out : a < b).le h₁) (projIcc_of_mem (Fact.out : c < d).le h₂)

/-- A real number outside `(a, b)` projects to an endpoint of `[a, b]`. -/
private theorem projIcc_mem_boundary {x : ℝ} (hx : x ∉ Ioo a b) :
    projIcc a b (Fact.out : a < b).le x ∈ (𝓡∂ 1).boundary (Icc a b) := by
  rw [boundary_Icc]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hx | hx
  · exact Or.inl (Subtype.ext (by rw [projIcc_of_le_left _ hx, Icc.coe_bot]))
  · exact Or.inr (Subtype.ext (by rw [projIcc_of_right_le _ hx, Icc.coe_top]))

/-- A point of the plane outside the open rectangle projects to the boundary of the rectangle. -/
private theorem projRect_mem_boundary {z : ℝ × ℝ} (hz : z.1 ∉ Ioo a b ∨ z.2 ∉ Ioo c d) :
    projRect z ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d) := by
  rw [ModelWithCorners.boundary_prod]
  rcases hz with hz | hz
  · exact Or.inr ⟨projIcc_mem_boundary hz, mem_univ _⟩
  · exact Or.inl ⟨mem_univ _, projIcc_mem_boundary hz⟩

/-- The horizontal displacement `(x, y) ↦ (f (x, y)).1 - x` of a self-map of the rectangle,
extended to the plane through the projection onto the rectangle. -/
private def rectDisplacement (f : Icc a b × Icc c d → Icc a b × Icc c d) (z : ℝ × ℝ) : ℝ :=
  ((f (projRect z)).1 : ℝ) - (projRect (a := a) (b := b) (c := c) (d := d) z).1

variable
  {f : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d)}

/-- The extended displacement vanishes off the open rectangle. -/
private theorem rectDisplacement_eq_zero (hf : f ∈ rectangleRowSubgroup a b c d n) {z : ℝ × ℝ}
    (hz : z.1 ∉ Ioo a b ∨ z.2 ∉ Ioo c d) : rectDisplacement f z = 0 := by
  rw [rectDisplacement, Diffeomorph.apply_eq_of_mem_fixingSubgroup
    (Diffeomorph.nhdsFixingSubgroup_le_fixingSubgroup _ hf.1) (projRect_mem_boundary hz), sub_self]

/-- The extended displacement of a diffeomorphism equal to the identity near the boundary is
`C^n` on the plane. -/
private theorem contDiff_rectDisplacement (hf : f ∈ rectangleRowSubgroup a b c d n) :
    ContDiff ℝ n (rectDisplacement f) := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases hz : z.1 ∈ Ioo a b ∧ z.2 ∈ Ioo c d
  · -- Inside the open rectangle, the displacement is a smooth map read through the projection.
    have hg : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) n
        fun p : Icc a b × Icc c d ↦ ((f p).1 : ℝ) - p.1 :=
      (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp f.contMDiff)).sub
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst)
    have hπ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod (𝓡∂ 1)) n
        (projRect (a := a) (b := b) (c := c) (d := d)) (Icc a b ×ˢ Icc c d) := by
      have h := (contMDiffOn_projIcc (x := a) (y := b) (n := n)).prodMap
        (contMDiffOn_projIcc (x := c) (y := d) (n := n))
      -- Normalize the product source model and its self-chart instance to the plane.
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      exact h
    have hdef :
        rectDisplacement f = (fun p : Icc a b × Icc c d ↦ ((f p).1 : ℝ) - p.1) ∘ projRect :=
      rfl
    rw [hdef]
    exact (hg.comp_contMDiffOn hπ).contDiffOn.contDiffAt
      (prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2) (Icc_mem_nhds hz.2.1 hz.2.2))
  · -- Near a point projecting to the boundary, `f` is the identity, so the displacement is zero.
    rw [not_and_or] at hz
    have hU := (Diffeomorph.mem_nhdsFixingSubgroup_iff.mp hf.1).filter_mono
      (nhds_le_nhdsSet (projRect_mem_boundary hz))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_projRect.continuousAt.eventually hU] with w hw
    rw [rectDisplacement, hw, sub_self]

/-- The extended map `(x, y) ↦ (x + δ (x, y), y)` of `f` is inverted by that of `f⁻¹`. -/
private theorem rectDisplacement_inv_add (hf : f ∈ rectangleRowSubgroup a b c d n)
    (z : ℝ × ℝ) :
    z.1 + rectDisplacement f z + rectDisplacement ⇑f⁻¹ (z.1 + rectDisplacement f z, z.2) =
      z.1 := by
  by_cases hz : z.1 ∈ Icc a b ∧ z.2 ∈ Icc c d
  · set p : Icc a b × Icc c d := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
    have hp : projRect z = p := projRect_of_mem hz.1 hz.2
    have h₁ : z.1 + rectDisplacement f z = (f p).1 := by
      rw [rectDisplacement, hp]
      ring
    have h₂ : projRect (((f p).1 : ℝ), z.2) = f p := by
      refine Prod.ext (projIcc_val (Fact.out : a < b).le _) ?_
      rw [Diffeomorph.mem_sndPreservingSubgroup_iff.mp hf.2 p]
      exact projIcc_of_mem (Fact.out : c < d).le hz.2
    rw [h₁, rectDisplacement, h₂, Diffeomorph.inv_apply, Diffeomorph.symm_apply_apply]
    ring
  · have hz' : z.1 ∉ Ioo a b ∨ z.2 ∉ Ioo c d := by
      contrapose! hz
      exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    rw [rectDisplacement_eq_zero hf hz', add_zero,
      rectDisplacement_eq_zero (inv_mem hf) (z := (z.1, z.2)) hz', add_zero]

/-- A real-valued `C^n` function on the plane, `n ≠ 0`, restricted to a horizontal line has the
derivative of `x ↦ x + D (x, y)` that the chain rule predicts. -/
private theorem hasDerivAt_add_comp_prodMk (hn : n ≠ 0) {D : ℝ × ℝ → ℝ} (hD : ContDiff ℝ n D)
    (y x : ℝ) :
    HasDerivAt (fun x ↦ x + D (x, y)) (1 + deriv (fun x ↦ D (x, y)) x) x :=
  (hasDerivAt_id x).add
    ((hD.comp (contDiff_id.prodMk contDiff_const)).differentiable hn x).hasDerivAt

/-- Along each horizontal line, the extended map `x ↦ x + δ (x, y)` of `f` has positive
derivative: it is a continuous injection, the identity far out, hence strictly increasing, and its
derivative does not vanish since it has a differentiable inverse. -/
private theorem one_add_deriv_rectDisplacement_pos (hn : n ≠ 0)
    (hf : f ∈ rectangleRowSubgroup a b c d n) (x y : ℝ) :
    0 < 1 + deriv (fun x ↦ rectDisplacement f (x, y)) x := by
  have hd := contDiff_rectDisplacement hf
  have hinv : ((fun x ↦ x + rectDisplacement ⇑f⁻¹ (x, y)) ∘
      fun x ↦ x + rectDisplacement f (x, y)) = id :=
    funext fun x ↦ rectDisplacement_inv_add hf (x, y)
  have hne : 1 + deriv (fun x ↦ rectDisplacement f (x, y)) x ≠ 0 := by
    intro h0
    have hcomp := (hasDerivAt_add_comp_prodMk hn (contDiff_rectDisplacement (inv_mem hf)) y _).comp
      x (hasDerivAt_add_comp_prodMk hn hd y x)
    rw [h0, mul_zero, hinv] at hcomp
    exact zero_ne_one (hcomp.unique (hasDerivAt_id x))
  have hcont : Continuous fun x ↦ x + rectDisplacement f (x, y) :=
    continuous_id.add (hd.continuous.comp (continuous_id.prodMk continuous_const))
  have hfix (x : ℝ) (hx : x < a) : x + rectDisplacement f (x, y) = x := by
    rw [rectDisplacement_eq_zero hf (z := (x, y)) (Or.inl fun h ↦ (h.1.trans hx).false), add_zero]
  have hmono : StrictMono fun x ↦ x + rectDisplacement f (x, y) := by
    refine (hcont.strictMono_of_inj (Function.LeftInverse.injective
      (g := fun x ↦ x + rectDisplacement ⇑f⁻¹ (x, y)) (congrFun hinv))).resolve_right fun hanti ↦ ?_
    have h : a - 1 + rectDisplacement f (a - 1, y) < a - 2 + rectDisplacement f (a - 2, y) :=
      hanti (show a - 2 < a - 1 by linarith)
    rw [hfix _ (by linarith), hfix _ (by linarith)] at h
    linarith
  have hge := hmono.monotone.deriv_nonneg (x := x)
  rw [(hasDerivAt_add_comp_prodMk hn hd y x).deriv] at hge
  exact lt_of_le_of_ne hge (Ne.symm hne)

/-- The straight-line deformation `(x, y) ↦ (x + s δ (x, y), y)` of the extended map of `f`. -/
private def rectStraighten (f : Icc a b × Icc c d → Icc a b × Icc c d) (s : ℝ) (z : ℝ × ℝ) :
    ℝ × ℝ :=
  (z.1 + s * rectDisplacement f z, z.2)

/-- The deformation is the identity off the open rectangle. -/
private theorem rectStraighten_eq_self (hf : f ∈ rectangleRowSubgroup a b c d n) (s : ℝ)
    {z : ℝ × ℝ} (hz : z.1 ∉ Ioo a b ∨ z.2 ∉ Ioo c d) : rectStraighten f s z = z := by
  rw [rectStraighten, rectDisplacement_eq_zero hf hz, mul_zero, add_zero]

/-- For `s ∈ [0, 1]`, the deformation is strictly increasing along each horizontal line. -/
private theorem strictMono_rectStraighten (hn : n ≠ 0) (hf : f ∈ rectangleRowSubgroup a b c d n)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    StrictMono fun x ↦ (rectStraighten f s (x, y)).1 := by
  have hd := contDiff_rectDisplacement hf
  refine strictMono_of_deriv_pos fun x ↦ ?_
  have h : HasDerivAt (fun x ↦ (rectStraighten f s (x, y)).1)
      (1 + s * deriv (fun x ↦ rectDisplacement f (x, y)) x) x :=
    (hasDerivAt_id x).add (((hd.comp (contDiff_id.prodMk contDiff_const)).differentiable
      hn x).hasDerivAt.const_mul s)
  rw [h.deriv]
  have hpos := one_add_deriv_rectDisplacement_pos hn hf x y
  rcases hs.2.lt_or_eq with hs₁ | rfl
  · nlinarith [hs.1]
  · simpa [one_mul] using hpos

/-- For `s ∈ [0, 1]`, the deformation is a bijection of the plane. -/
private theorem bijective_rectStraighten (hn : n ≠ 0) (hf : f ∈ rectangleRowSubgroup a b c d n)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Function.Bijective (rectStraighten f s) := by
  refine ⟨fun z w h ↦ ?_, fun w ↦ ?_⟩
  · have h₂ := congrArg Prod.snd h
    obtain ⟨x, y⟩ := z
    obtain ⟨x', y'⟩ := w
    obtain rfl : y = y' := h₂
    rw [(strictMono_rectStraighten hn hf hs y).injective (congrArg Prod.fst h)]
  · -- Each horizontal line is mapped onto itself: the map is continuous and the identity far out.
    have hcont : Continuous fun x ↦ (rectStraighten f s (x, w.2)).1 :=
      continuous_id.add (continuous_const.mul ((contDiff_rectDisplacement hf).continuous.comp
        (continuous_id.prodMk continuous_const)))
    have hfix (x : ℝ) (hx : x ∉ Ioo a b) : (rectStraighten f s (x, w.2)).1 = x := by
      rw [rectStraighten_eq_self hf s (z := (x, w.2)) (Or.inl hx)]
    obtain ⟨x, hx⟩ := hcont.surjective
      (tendsto_id.congr' ((eventually_ge_atTop b).mono fun x hx ↦
        (hfix x fun h ↦ (h.2.trans_le hx).false).symm))
      (tendsto_id.congr' ((eventually_le_atBot a).mono fun x hx ↦
        (hfix x fun h ↦ (hx.trans_lt h.1).false).symm)) w.1
    exact ⟨(x, w.2), Prod.ext hx rfl⟩

/-- For `s ∈ [0, 1]`, the differential of the deformation is invertible everywhere: it is
triangular, with diagonal entries `1 + s ∂ₓδ` and `1`. -/
private theorem exists_hasStrictFDerivAt_rectStraighten (hn : n ≠ 0)
    (hf : f ∈ rectangleRowSubgroup a b c d n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ × ℝ) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ,
      HasStrictFDerivAt (rectStraighten f s) (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) z := by
  have hd := contDiff_rectDisplacement hf
  set D := fderiv ℝ (rectDisplacement f) z
  have hD : HasStrictFDerivAt (rectDisplacement f) D z :=
    hd.contDiffAt.hasStrictFDerivAt (hd.differentiable hn z).hasFDerivAt hn
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + s • D).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : HasStrictFDerivAt (rectStraighten f s) L z :=
    (hasStrictFDerivAt_fst.add (hD.const_smul s)).prodMk hasStrictFDerivAt_snd
  -- The horizontal partial derivative is the derivative along the horizontal line.
  have hq : D (1, 0) = deriv (fun x ↦ rectDisplacement f (x, z.2)) z.1 :=
    ((hD.hasFDerivAt.comp_hasDerivAt z.1
      (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2))).deriv).symm
  have hpos : 0 < 1 + s * D (1, 0) := by
    have h := one_add_deriv_rectDisplacement_pos hn hf z.1 z.2
    rw [← hq] at h
    rcases hs.2.lt_or_eq with hs₁ | rfl
    · nlinarith [hs.1]
    · simpa [one_mul] using h
  have hinj : Function.Injective (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, v⟩ h
    have h₂ : v = 0 := congrArg Prod.snd h
    subst h₂
    have h₁ : u + s * D (u, 0) = 0 := congrArg Prod.fst h
    have hu : D (u, 0) = u * D (1, 0) := by
      rw [← smul_eq_mul, ← D.map_smul, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
    rw [hu] at h₁
    have : u * (1 + s * D (1, 0)) = 0 := by linarith
    refine Prod.ext ?_ rfl
    exact (mul_eq_zero.mp this).resolve_right hpos.ne'
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
  convert hL using 1
  exact ContinuousLinearMap.ext fun _ ↦ rfl

/-- For `s ∈ [0, 1]`, the deformation `(x, y) ↦ (x + s δ (x, y), y)` as a homeomorphism of the
plane. -/
private def rectStraightenHomeomorph (hn : n ≠ 0) (hf : f ∈ rectangleRowSubgroup a b c d n)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  (Equiv.ofBijective _ (bijective_rectStraighten hn hf hs)).toHomeomorphOfContinuousOpen
    (continuous_iff_continuousAt.mpr fun z ↦
      (exists_hasStrictFDerivAt_rectStraighten hn hf hs z).choose_spec.continuousAt)
    (isOpenMap_of_hasStrictFDerivAt_equiv fun z ↦
      (exists_hasStrictFDerivAt_rectStraighten hn hf hs z).choose_spec)

private theorem coe_rectStraightenHomeomorph (hn : n ≠ 0)
    (hf : f ∈ rectangleRowSubgroup a b c d n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ⇑(rectStraightenHomeomorph hn hf hs) = rectStraighten f s :=
  rfl

/-- The inverse of the deformation is `C^n`, by the inverse function theorem. -/
private theorem contDiff_rectStraightenHomeomorph_symm (hn : n ≠ 0)
    (hf : f ∈ rectangleRowSubgroup a b c d n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ n (rectStraightenHomeomorph hn hf hs).symm :=
  Homeomorph.contDiff_symm _
    (fun z ↦ (exists_hasStrictFDerivAt_rectStraighten hn hf hs z).choose_spec.hasFDerivAt)
    ((contDiff_fst.add (contDiff_const.mul (contDiff_rectDisplacement hf))).prodMk contDiff_snd)

/-- For `t ∈ [0, 1]`, the deformation with `s = 1 - t` restricts to
`(x, y) ↦ ((1 - t) (f (x, y)).1 + t x, y)` on the rectangle. -/
private theorem rectStraighten_one_sub (t : unitInterval) (p : Icc a b × Icc c d) :
    rectStraighten f (1 - t) ((p.1 : ℝ), (p.2 : ℝ)) =
      ((Icc.convexComb (f p).1 p.1 t : ℝ), (p.2 : ℝ)) := by
  have hp : projRect ((p.1 : ℝ), (p.2 : ℝ)) = p := projRect_of_mem p.1.property p.2.property
  rw [rectStraighten, rectDisplacement, hp, Icc.coe_convexComb]
  ext
  · simp only
    ring
  · rfl

/-- The inverse of the deformation preserves the second coordinate. -/
private theorem snd_rectStraightenHomeomorph_symm (hn : n ≠ 0)
    (hf : f ∈ rectangleRowSubgroup a b c d n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (w : ℝ × ℝ) :
    ((rectStraightenHomeomorph hn hf hs).symm w).2 = w.2 := by
  have h := congrArg Prod.snd ((rectStraightenHomeomorph hn hf hs).apply_symm_apply w)
  exact h

/-- The inverse of the deformation maps the rectangle into itself, since the deformation fixes
every point off the open rectangle. -/
private theorem fst_rectStraightenHomeomorph_symm_mem (hn : n ≠ 0)
    (hf : f ∈ rectangleRowSubgroup a b c d n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (p : Icc a b × Icc c d) :
    ((rectStraightenHomeomorph hn hf hs).symm ((p.1 : ℝ), (p.2 : ℝ))).1 ∈ Icc a b := by
  set e := rectStraightenHomeomorph hn hf hs
  by_contra h
  have hfix : e (e.symm ((p.1 : ℝ), (p.2 : ℝ))) = e.symm ((p.1 : ℝ), (p.2 : ℝ)) :=
    rectStraighten_eq_self hf _ (Or.inl fun h' ↦ h (Ioo_subset_Icc_self h'))
  rw [e.apply_symm_apply] at hfix
  exact h (congrArg Prod.fst hfix ▸ p.1.property)

/-- For `t ∈ [0, 1]`, the map `(x, y) ↦ ((1 - t) (f (x, y)).1 + t x, y)` is a diffeomorphism of the
rectangle: it is the restriction of the deformation with `s = 1 - t`, whose inverse maps the
rectangle into itself. -/
private theorem exists_diffeomorph_rectangle (hn : n ≠ 0)
    (hf : f ∈ rectangleRowSubgroup a b c d n) (t : unitInterval) :
    ∃ g : (Icc a b × Icc c d) ≃ₘ^n⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ (Icc a b × Icc c d),
      ∀ p, g p = (Icc.convexComb (f p).1 p.1 t, p.2) := by
  have hs : (1 - t : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩
  set e := rectStraightenHomeomorph hn hf hs
  have hinv : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) n
      fun p : Icc a b × Icc c d ↦ (e.symm ((p.1 : ℝ), (p.2 : ℝ))).1 :=
    (contDiff_fst.comp (contDiff_rectStraightenHomeomorph_symm hn hf hs)).contMDiff.comp
      contMDiff_subtypeVal_rectangle
  refine ⟨{ toFun p := (Icc.convexComb (f p).1 p.1 t, p.2)
            invFun p := (⟨(e.symm ((p.1 : ℝ), (p.2 : ℝ))).1,
              fst_rectStraightenHomeomorph_symm_mem hn hf hs p⟩, p.2)
            left_inv p := by
              have h := e.symm_apply_apply ((p.1 : ℝ), (p.2 : ℝ))
              rw [coe_rectStraightenHomeomorph, rectStraighten_one_sub] at h
              exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) rfl
            right_inv p := by
              set w : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))
              have h := rectStraighten_one_sub (f := f) t
                (⟨(e.symm w).1, fst_rectStraightenHomeomorph_symm_mem hn hf hs p⟩, p.2)
              have hq : (((e.symm w).1 : ℝ), (p.2 : ℝ)) = e.symm w :=
                Prod.ext rfl (snd_rectStraightenHomeomorph_symm hn hf hs w).symm
              rw [hq, ← coe_rectStraightenHomeomorph hn hf hs, e.apply_symm_apply] at h
              exact Prod.ext (Subtype.ext (congrArg Prod.fst h).symm) rfl
            contMDiff_toFun := (ContMDiff.convexComb (contMDiff_fst.comp f.contMDiff) contMDiff_fst
              contMDiff_const).prodMk contMDiff_snd
            contMDiff_invFun := (contMDiff_iff_comp_subtypeVal_Icc.mpr
              ⟨continuous_induced_rng.mpr hinv.continuous, hinv⟩).prodMk contMDiff_snd },
    fun _ ↦ rfl⟩

/-- **The row-wise straight-line contraction of the diffeomorphisms of a rectangle that slide
along its horizontal segments.** For `n ≠ 0`, a `C^n` diffeomorphism `f` of `[a, b] × [c, d]` equal
to the identity near the boundary and preserving the second coordinate, and a time `t ∈ [0, 1]`,
give the diffeomorphism `(x, y) ↦ ((1 - t) (f (x, y)).1 + t x, y)`
(`TauCeti.straightenRectangle_apply`), again of this kind. It is `f` at time `0` and the identity at
time `1`; on each horizontal segment it is given by the formula of the straight-line contraction
`TauCeti.straightenIcc`. -/
def straightenRectangle (hn : n ≠ 0) (f : rectangleRowSubgroup a b c d n) (t : unitInterval) :
    rectangleRowSubgroup a b c d n :=
  ⟨(exists_diffeomorph_rectangle hn f.property t).choose, by
    have h := (exists_diffeomorph_rectangle hn f.property t).choose_spec
    refine Subgroup.mem_inf.mpr
      ⟨?_, Diffeomorph.mem_sndPreservingSubgroup_iff.mpr fun p ↦ by rw [h p]⟩
    rw [Diffeomorph.mem_nhdsFixingSubgroup_iff]
    filter_upwards [Diffeomorph.mem_nhdsFixingSubgroup_iff.mp f.property.1] with p hp
    rw [h p, hp, Icc.convexComb_eq]⟩

/-- The row-wise straight-line contraction at time `t` is
`(x, y) ↦ ((1 - t) (f (x, y)).1 + t x, y)`. -/
@[simp]
theorem straightenRectangle_apply (hn : n ≠ 0) (f : rectangleRowSubgroup a b c d n)
    (t : unitInterval) (p : Icc a b × Icc c d) :
    (straightenRectangle hn f t).val p = (Icc.convexComb (f.val p).1 p.1 t, p.2) :=
  (exists_diffeomorph_rectangle hn f.property t).choose_spec p

/-- At time `0` the row-wise straight-line contraction is the diffeomorphism itself. -/
@[simp]
theorem straightenRectangle_zero (hn : n ≠ 0) (f : rectangleRowSubgroup a b c d n) :
    straightenRectangle hn f 0 = f :=
  Subtype.ext (Diffeomorph.ext fun p ↦ by
    rw [straightenRectangle_apply, Icc.convexComb_zero]
    exact Prod.ext rfl (Diffeomorph.mem_sndPreservingSubgroup_iff.mp f.property.2 p).symm)

/-- At time `1` the row-wise straight-line contraction is the identity. -/
@[simp]
theorem straightenRectangle_one (hn : n ≠ 0) (f : rectangleRowSubgroup a b c d n) :
    straightenRectangle hn f 1 = 1 :=
  Subtype.ext (Diffeomorph.ext fun p ↦ by
    rw [straightenRectangle_apply, Icc.convexComb_one, OneMemClass.coe_one, Diffeomorph.one_apply])

/-- The row-wise straight-line contraction fixes the identity at all times. -/
@[simp]
theorem straightenRectangle_one_left (hn : n ≠ 0) (t : unitInterval) :
    straightenRectangle (a := a) (b := b) (c := c) (d := d) hn 1 t = 1 :=
  Subtype.ext (Diffeomorph.ext fun p ↦ by
    rw [straightenRectangle_apply, OneMemClass.coe_one, Diffeomorph.one_apply, Icc.convexComb_eq])

/-- **The row-wise straight-line contraction is smooth in the time parameter**: for a fixed `f`,
the map `(t, (x, y)) ↦ ((1 - t) (f (x, y)).1 + t x, y)` is jointly `C^n`. -/
theorem contMDiff_straightenRectangle (hn : n ≠ 0) (f : rectangleRowSubgroup a b c d n) :
    ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ 1))) ((𝓡∂ 1).prod (𝓡∂ 1)) n
      fun q : unitInterval × (Icc a b × Icc c d) ↦ (straightenRectangle hn f q.1).val q.2 := by
  simp only [straightenRectangle_apply]
  exact (ContMDiff.convexComb (contMDiff_fst.comp (f.val.contMDiff.comp contMDiff_snd))
    (contMDiff_fst.comp contMDiff_snd) contMDiff_fst).prodMk (contMDiff_snd.comp contMDiff_snd)

/-- **The row-wise straight-line contraction is continuous** in the diffeomorphism and the time
jointly, for the weak Whitney topology. -/
theorem continuous_straightenRectangle (hn : n ≠ 0) :
    Continuous fun q : rectangleRowSubgroup a b c d n × unitInterval ↦
      straightenRectangle hn q.1 q.2 := by
  have := ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney
    (I := (𝓡∂ 1).prod (𝓡∂ 1)) (M := Icc a b × Icc c d) (F := ℝ) (n := n)
  have := (ContMDiffMap.withSeminorms_manifoldWeakWhitney (I := (𝓡∂ 1).prod (𝓡∂ 1))
    (M := Icc a b × Icc c d) (F := ℝ) (n := n)).continuousSMul
  set ι : C^n⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d; 𝓘(ℝ), ℝ⟯ :=
    ContMDiffMap.subtypeValIcc.comp ContMDiffMap.fst
  set T := fun q : rectangleRowSubgroup a b c d n × unitInterval ↦
    (straightenRectangle hn q.1 q.2).val.toContMDiffMap
  have hemb := ContMDiffMap.isEmbedding_subtypeValIcc_comp (I := (𝓡∂ 1).prod (𝓡∂ 1))
    (M := Icc a b × Icc c d) (n := n) (a := a) (b := b)
  -- The horizontal coordinate is continuous: on real functions it is the affine expression
  -- `x + (1 - t) ((f (x, y)).1 - x)`.
  have hA : Continuous fun q ↦ (ContMDiffMap.fst.comp (T q) :
      C^n⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc a b × Icc c d; 𝓡∂ 1, Icc a b⟯) := by
    refine hemb.continuous_iff.mpr ?_
    have hf : Continuous fun q : rectangleRowSubgroup a b c d n × unitInterval ↦
        ι.comp q.1.val.toContMDiffMap :=
      (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney ι).comp
        (Diffeomorph.continuous_toContMDiffMap.comp (continuous_subtypeVal.comp continuous_fst))
    refine Continuous.congr (f := fun q ↦ ι + (1 - (q.2 : ℝ)) • (ι.comp q.1.val.toContMDiffMap - ι))
      (continuous_const.add ((continuous_const.sub (continuous_subtypeVal.comp continuous_snd)).smul
        (hf.sub continuous_const))) fun q ↦ ContMDiffMap.ext fun p ↦ ?_
    simp only [ι, T, Function.comp_apply, ContMDiffMap.comp_apply, ContMDiffMap.coe_add,
      ContMDiffMap.coe_smul, ContMDiffMap.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      ContMDiffMap.coe_subtypeValIcc, ContMDiffMap.fst_apply, Diffeomorph.coe_toContMDiffMap,
      straightenRectangle_apply, smul_eq_mul, Icc.coe_convexComb]
    ring
  refine continuous_induced_rng.mpr (Diffeomorph.continuous_weakWhitney_iff.mpr ?_)
  -- A map into the rectangle is the pair of its coordinates, and the vertical one is constant.
  refine Continuous.congr (f := fun q ↦ (ContMDiffMap.fst.comp (T q)).prodMk ContMDiffMap.snd)
    (ContMDiffMap.continuous_prodMk_manifoldWeakWhitney.comp (hA.prodMk continuous_const))
    fun q ↦ ContMDiffMap.ext fun p ↦ ?_
  simp only [T, Function.comp_apply, ContMDiffMap.prodMk_apply, ContMDiffMap.comp_apply,
    ContMDiffMap.fst_apply, ContMDiffMap.snd_apply, Diffeomorph.coe_toContMDiffMap,
    straightenRectangle_apply]

variable (a b c d) in
/-- **The row-wise straight-line contraction as a homotopy.** It joins the identity map of the
group of diffeomorphisms of `[a, b] × [c, d]` equal to the identity near the boundary and
preserving the horizontal segments to the constant map at the identity diffeomorphism, and fixes
the identity diffeomorphism throughout. -/
def straighteningHomotopyRectangle (hn : n ≠ 0) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (rectangleRowSubgroup a b c d n))
      (ContinuousMap.const _ 1) {1} where
  toFun q := straightenRectangle hn q.2 q.1
  continuous_toFun := (continuous_straightenRectangle hn).comp continuous_swap
  map_zero_left := straightenRectangle_zero hn
  map_one_left := straightenRectangle_one hn
  prop' t f hf := by
    obtain rfl := mem_singleton_iff.mp hf
    exact straightenRectangle_one_left hn t

/-- The row-wise straight-line homotopy at time `t` is the row-wise straight-line contraction at
time `t`. -/
@[simp]
theorem straighteningHomotopyRectangle_apply (hn : n ≠ 0) (t : unitInterval)
    (f : rectangleRowSubgroup a b c d n) :
    straighteningHomotopyRectangle a b c d hn (t, f) = straightenRectangle hn f t :=
  (rfl)

variable (a b c d) in
/-- **The diffeomorphisms of a rectangle that slide along its horizontal segments form a
contractible space.** For `a < b`, `c < d` and `n ≠ 0`, the `C^n` diffeomorphisms of
`[a, b] × [c, d]` that are the identity on a neighbourhood of the boundary and map each horizontal
segment to itself form a contractible space in the weak Whitney topology. -/
theorem contractibleSpace_rectangleRowSubgroup (hn : n ≠ 0) :
    ContractibleSpace (rectangleRowSubgroup a b c d n) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨1, ⟨(straighteningHomotopyRectangle a b c d hn).toHomotopy⟩⟩

end TauCeti
