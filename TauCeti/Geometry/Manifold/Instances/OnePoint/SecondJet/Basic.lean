/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FirstJet
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Mobius
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Deriv

/-!
# Second jets of Möbius transformations

Let `𝕜` be a proper nontrivially normed field, such as `ℂ`. This file computes the second
derivatives of Möbius transformations of the projective line `OnePoint 𝕜`, read in its preferred
charts (`writtenInExtChartAt`), and shows that a Möbius transformation is determined by its value,
derivative and second derivative at `0`. The derivative of the chart expression on `𝕜` is the
derivative `mfderiv` on the tangent vector `1` used for the first-jet coordinates in
`TauCeti.Geometry.Manifold.Instances.OnePoint.FirstJet`
(`MDifferentiableAt.mfderiv_apply_one_eq_deriv_writtenInExtChartAt`).

* At a finite point `z` with finite image, the second derivative of
  `z ↦ (a z + b) / (c z + d)` is `-2 c (a d - b c) / (c z + d) ^ 3`
  (`Matrix.GeneralLinearGroup.iteratedDeriv_two_writtenInExtChartAt_smul_coe`).
* **Composition laws.** Read in charts, the derivative of a product `g * h` at a point `x` is
  `g'(h x) h'(x)` (`OnePoint.deriv_writtenInExtChartAt_mul_smul`), while its second derivative is
  `g''(h x) h'(x) ^ 2 + g'(h x) h''(x)`
  (`OnePoint.iteratedDeriv_two_writtenInExtChartAt_mul_smul`), so second jets do not transform
  linearly. These are the chain rules in charts of `TauCeti.Manifold.deriv_writtenInExtChartAt_comp`
  and `TauCeti.Manifold.iteratedDeriv_two_writtenInExtChartAt_comp`, applied to Möbius
  transformations. Taking for `h` an element fixing `x`, these laws say how the jet at `x`
  changes under a Möbius reparametrization of the source fixing `x`; taking for `g` an element
  fixing `h • x`, how it changes under a Möbius reparametrization of the target.
* **Second-jet coordinates.** In characteristic different from two, for every point `p`, every
  nonzero `v` and every `w`, exactly one element of `PGL(2, 𝕜)` sends `0` to `p` and has, in the
  affine chart at `0` and the preferred chart at `p`, derivative `v` and second derivative `w` at
  `0` (`OnePoint.existsUnique_pgl_smul_zero_deriv_iteratedDeriv_eq`). So
  `g ↦ (g • 0, g'(0), g''(0))` identifies `PGL(2, 𝕜)` with the triples of a point, a nonzero
  first derivative and an arbitrary second derivative. This is the analogue, with two points
  replaced by the first and second derivatives at the remaining one, of the parametrization of
  `PGL(2, 𝕜)` by ordered triples of distinct points
  (`OnePoint.existsUnique_pgl_smul_zero_one_infty_eq`), and of the first-jet coordinates
  (`OnePoint.existsUnique_pgl_smul_zero_infty_mfderiv_eq`). Taking `p = 0`, it identifies the
  stabilizer of `0` with the pairs `(v, w)` with `v ≠ 0`. The derivative of a Möbius
  transformation in charts never vanishes (`OnePoint.deriv_writtenInExtChartAt_pgl_smul_ne_zero`),
  so these coordinates form an equivalence `PGL(2, 𝕜) ≃ OnePoint 𝕜 × 𝕜ˣ × 𝕜`
  (`OnePoint.pglSecondJetEquiv`).
* **Change of target chart.** When `g • z₀ = p` is finite and nonzero at a finite point `z₀`,
  both the affine chart and the inverted chart `z ↦ z⁻¹` apply at `p`. Read in the inverted chart,
  the first and second derivatives `v` and `w` at `z₀` become `-v / p ^ 2`, as computed in
  `TauCeti.Geometry.Manifold.Instances.OnePoint.FirstJet` (`OnePoint.deriv_invChart_pgl_smul_coe`),
  and `2 v ^ 2 / p ^ 3 - w / p ^ 2` (`OnePoint.iteratedDeriv_two_invChart_pgl_smul_coe`).
* **The second-jet chart.** Over an algebraically closed field of characteristic other than two,
  such as `ℂ`, where `PSL(2, 𝕜)` and `PGL(2, 𝕜)` agree, the second-jet coordinates are also
  topological, for the quotient topology of `PSL(2, 𝕜)` from `SL(2, 𝕜)`. On the open set of the
  transformations sending `0` to a finite point
  (`OnePoint.isOpen_setOf_psl_smul_ne_infty`), where the affine chart applies at the target,
  `g ↦ (g • 0, g'(0), g''(0))` is a homeomorphism onto `𝕜 × 𝕜ˣ × 𝕜`
  (`OnePoint.pslSecondJetHomeomorph`). For the class of `!![a, b; c, d]` in `SL(2, 𝕜)`, with
  `d ≠ 0`, the coordinates are `(b / d, d⁻², -2 c / d ^ 3)`
  (`OnePoint.pslSecondJetHomeomorph_mk`), which gives their continuity. The second derivative is
  determined by the first jet and the image of `∞`: it is `2 v ^ 2 / (p - q)` when `∞` goes to the
  finite point `q` (`OnePoint.snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_coe`), and `0` when
  `∞` is fixed (`OnePoint.snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_infty`). Conversely the
  transformation `z ↦ ((v + p c) z + p) / (c z + 1)` with `c = -w / (2 v)` has second jet
  `(p, v, w)` at `0`, and depends continuously on it, since it carries `(0, 1, ∞)` to a
  continuously moving triple (`OnePoint.continuous_of_psl_smul_eq`). The chart does not cover the
  transformations sending `0` to `∞`, whose jets at `0` are read in the inverted chart at the
  target.

The proof of the second-jet coordinates
(`OnePoint.existsUnique_pgl_smul_zero_deriv_iteratedDeriv_eq`) reduces to the stabilizer of `0`:
its elements are the transformations `z ↦ a z / (c z + 1)` with `a ≠ 0`, whose derivative and
second derivative at `0` are `a` and `-2 c a`, and the composition laws move these coordinates
to any other element sending `0` to `p`. In characteristic two every second derivative of a
Möbius transformation vanishes, so the second jet carries no information there.

For the Riemann sphere, where `PGL(2, ℂ)` is the group of automorphisms, these coordinates
normalize the reparametrizations of a genus-zero domain carrying one marked point and a second
jet there, in the way that ordered triples normalize three marked points.

## Main definitions

* `OnePoint.pglSecondJetEquiv`: the second-jet coordinates `PGL(2, 𝕜) ≃ OnePoint 𝕜 × 𝕜ˣ × 𝕜`.
* `OnePoint.pslSecondJetHomeomorph`: the second-jet chart, a homeomorphism from the elements of
  `PSL(2, 𝕜)` sending `0` to a finite point onto `𝕜 × 𝕜ˣ × 𝕜`.

## Main results

* `Matrix.GeneralLinearGroup.iteratedDeriv_two_writtenInExtChartAt_smul_coe`: the second
  derivative of a Möbius transformation at a finite point with finite image.
* `OnePoint.deriv_writtenInExtChartAt_mul_smul` and
  `OnePoint.iteratedDeriv_two_writtenInExtChartAt_mul_smul`: the first- and second-order chain
  rules for a product of Möbius transformations.
* `OnePoint.existsUnique_pgl_smul_zero_deriv_iteratedDeriv_eq`: the second-jet coordinates of
  `PGL(2, 𝕜)`.
* `OnePoint.pglSecondJetEquiv_symm_smul_zero`,
  `OnePoint.deriv_writtenInExtChartAt_pglSecondJetEquiv_symm` and
  `OnePoint.iteratedDeriv_two_writtenInExtChartAt_pglSecondJetEquiv_symm`: the Möbius
  transformation with second jet `(p, v, w)` has value `p`, derivative `v` and second derivative
  `w` at `0`.
* `OnePoint.iteratedDeriv_two_invChart_pgl_smul_coe`: the change of the second derivative from
  the affine to the inverted chart at the target.
* `OnePoint.pslSecondJetHomeomorph_symm_smul_zero`,
  `OnePoint.deriv_writtenInExtChartAt_pslSecondJetHomeomorph_symm` and
  `OnePoint.iteratedDeriv_two_writtenInExtChartAt_pslSecondJetHomeomorph_symm`: the inverse of
  the second-jet chart.
* `OnePoint.pslSecondJetHomeomorph_mk`: the second-jet chart in the entries of a matrix of
  `SL(2, 𝕜)`.
* `OnePoint.snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_coe` and
  `OnePoint.snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_infty`: the second derivative at `0`
  from the first jet and the image of `∞`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81,
  Springer, 1981, §§1–2.
* Alan Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91,
  Springer, 1983, §§3.2 and 4.3.
-/

public section

open Filter Matrix MulAction Set Topology

open scoped Manifold MatrixGroups ContDiff

namespace Matrix.GeneralLinearGroup

open OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- **The second derivative of a Möbius transformation.** At a finite point `z` that is not a
pole, `z ↦ (a z + b) / (c z + d)` has second derivative `-2 c (a d - b c) / (c z + d) ^ 3`, read
in the affine charts at `z` and at its image. -/
theorem iteratedDeriv_two_writtenInExtChartAt_smul_coe (g : GL (Fin 2) 𝕜) {z : 𝕜}
    (hz : g 1 0 * z + g 1 1 ≠ 0) :
    iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z : OnePoint 𝕜) fun x ↦ g • x) z =
      -2 * g 1 0 * (g : Matrix (Fin 2) (Fin 2) 𝕜).det / (g 1 0 * z + g 1 1) ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (writtenInExtChartAt_smul_coe_eventuallyEq g hz).deriv.deriv_eq,
    (TauCeti.hasDerivAt_deriv_mul_add_div_mul_add hz).deriv, det_fin_two]

end Matrix.GeneralLinearGroup

namespace OnePoint

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [DecidableEq 𝕜] [ProperSpace 𝕜]

/-- A Möbius transformation of `PGL(2, 𝕜)` is `C^n` for every `n`. -/
private theorem contMDiffAt_pgl_smul {n : WithTop ℕ∞} (g : PGL(2, 𝕜)) (x : OnePoint 𝕜) :
    ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) n (fun y ↦ g • y) x :=
  (contMDiff_const_smul (I := 𝓘(𝕜)) (n := ω) g).of_le le_top x

omit [ProperSpace 𝕜] in
private theorem pgl_mul_smul_eq_comp (g h : PGL(2, 𝕜)) :
    (fun y : OnePoint 𝕜 ↦ (g * h) • y) = (fun y ↦ g • y) ∘ fun y ↦ h • y :=
  funext fun y ↦ mul_smul g h y

/-- **The chain rule for Möbius transformations.** Read in the preferred charts, the derivative
of `g * h` at `x` is `g'(h x) h'(x)`. -/
theorem deriv_writtenInExtChartAt_mul_smul (g h : PGL(2, 𝕜)) (x : OnePoint 𝕜) :
    deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) x fun y ↦ (g * h) • y) (extChartAt 𝓘(𝕜) x x) =
      deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (h • x) fun y ↦ g • y)
          (extChartAt 𝓘(𝕜) (h • x) (h • x)) *
        deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) x fun y ↦ h • y) (extChartAt 𝓘(𝕜) x x) := by
  rw [pgl_mul_smul_eq_comp, TauCeti.Manifold.deriv_writtenInExtChartAt_comp
    ((contMDiffAt_pgl_smul (n := 1) g _).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_pgl_smul (n := 1) h x).mdifferentiableAt one_ne_zero), smul_eq_mul, mul_comm]

/-- **The second-order chain rule for Möbius transformations.** Read in the preferred charts, the
second derivative of `g * h` at `x` is `g''(h x) h'(x) ^ 2 + g'(h x) h''(x)`. -/
theorem iteratedDeriv_two_writtenInExtChartAt_mul_smul (g h : PGL(2, 𝕜)) (x : OnePoint 𝕜) :
    iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) x fun y ↦ (g * h) • y)
        (extChartAt 𝓘(𝕜) x x) =
      iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (h • x) fun y ↦ g • y)
          (extChartAt 𝓘(𝕜) (h • x) (h • x)) *
          deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) x fun y ↦ h • y) (extChartAt 𝓘(𝕜) x x) ^ 2 +
        deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (h • x) fun y ↦ g • y)
            (extChartAt 𝓘(𝕜) (h • x) (h • x)) *
          iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) x fun y ↦ h • y)
            (extChartAt 𝓘(𝕜) x x) := by
  rw [pgl_mul_smul_eq_comp, TauCeti.Manifold.iteratedDeriv_two_writtenInExtChartAt_comp
    (contMDiffAt_pgl_smul g _) (contMDiffAt_pgl_smul h x), smul_eq_mul, smul_eq_mul]
  ring

omit [DecidableEq 𝕜] in
/-- The affine chart at `0` sends `0` to `0`. -/
private theorem extChartAt_coe_zero_self :
    extChartAt 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜) ((0 : 𝕜) : OnePoint 𝕜) = 0 := by
  simp

/-- The Möbius transformation `z ↦ a z / (c z + 1)`, which fixes `0`. -/
private noncomputable def stabZero (a : 𝕜ˣ) (c : 𝕜) : PGL(2, 𝕜) :=
  ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![(a : 𝕜), 0; c, 1] (by simp))

omit [ProperSpace 𝕜] in
private theorem stabZero_smul_zero (a : 𝕜ˣ) (c : 𝕜) :
    stabZero a c • ((0 : 𝕜) : OnePoint 𝕜) = ((0 : 𝕜) : OnePoint 𝕜) := by
  simp [stabZero, smul_some_eq_ite, GeneralLinearGroup.mkOfDetNeZero]

private theorem deriv_stabZero_smul_zero (a : 𝕜ˣ) (c : 𝕜) :
    deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
      fun y ↦ stabZero a c • y) 0 = a := by
  simp only [stabZero, pglMk_smul]
  rw [(GeneralLinearGroup.hasDerivAt_writtenInExtChartAt_smul_coe _
    (by simp [GeneralLinearGroup.mkOfDetNeZero])).deriv]
  simp [GeneralLinearGroup.mkOfDetNeZero]

private theorem iteratedDeriv_two_stabZero_smul_zero (a : 𝕜ˣ) (c : 𝕜) :
    iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
      fun y ↦ stabZero a c • y) 0 = -2 * c * a := by
  simp only [stabZero, pglMk_smul]
  rw [GeneralLinearGroup.iteratedDeriv_two_writtenInExtChartAt_smul_coe _
    (by simp [GeneralLinearGroup.mkOfDetNeZero])]
  simp [GeneralLinearGroup.mkOfDetNeZero]

omit [ProperSpace 𝕜] in
/-- Every element of `PGL(2, 𝕜)` fixing `0` is a transformation `z ↦ a z / (c z + 1)`. -/
private theorem exists_eq_stabZero {k : PGL(2, 𝕜)}
    (hk : k • ((0 : 𝕜) : OnePoint 𝕜) = ((0 : 𝕜) : OnePoint 𝕜)) :
    ∃ (a : 𝕜ˣ) (c : 𝕜), k = stabZero a c := by
  obtain ⟨M, rfl⟩ := ProjGenLinGroup.mk_surjective k
  rw [pglMk_smul, smul_some_eq_ite] at hk
  simp only [mul_zero, zero_add] at hk
  split_ifs at hk with hd
  · exact absurd hk (infty_ne_coe 0)
  have hb : M 0 1 = 0 := by simpa [hd] using hk
  have hdet := M.det_ne_zero
  rw [det_fin_two, hb, zero_mul, sub_zero] at hdet
  refine ⟨Units.mk0 (M 0 0 / M 1 1) (div_ne_zero (left_ne_zero_of_mul hdet) hd),
    M 1 0 / M 1 1, (ProjGenLinGroup.mk_eq_mk_iff.2 ⟨Units.mk0 (M 1 1) hd, Units.ext ?_⟩).symm⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearGroup.mkOfDetNeZero, hb, hd, Matrix.mul_apply, Fin.sum_univ_two]

/-- Precomposing with `z ↦ a z / (c z + 1)` multiplies the derivative at `0` by `a` and moves the
second derivative at `0` from `w` to `w a ^ 2 - 2 c a v`, where `v` is the derivative at `0`. -/
private theorem jets_mul_stabZero (g : PGL(2, 𝕜)) (a : 𝕜ˣ) (c : 𝕜) :
    (g * stabZero a c) • ((0 : 𝕜) : OnePoint 𝕜) = g • ((0 : 𝕜) : OnePoint 𝕜) ∧
      deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
          fun y ↦ (g * stabZero a c) • y) 0 =
        deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜) fun y ↦ g • y) 0 * a ∧
      iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
          fun y ↦ (g * stabZero a c) • y) 0 =
        iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
            fun y ↦ g • y) 0 * (a : 𝕜) ^ 2 +
          deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜) fun y ↦ g • y) 0 *
            (-2 * c * a) := by
  have h0 := stabZero_smul_zero a c
  have hd := deriv_writtenInExtChartAt_mul_smul g (stabZero a c) ((0 : 𝕜) : OnePoint 𝕜)
  have hdd := iteratedDeriv_two_writtenInExtChartAt_mul_smul g (stabZero a c)
    ((0 : 𝕜) : OnePoint 𝕜)
  rw [h0, extChartAt_coe_zero_self, deriv_stabZero_smul_zero] at hd
  rw [h0, extChartAt_coe_zero_self, deriv_stabZero_smul_zero,
    iteratedDeriv_two_stabZero_smul_zero] at hdd
  exact ⟨by rw [mul_smul, h0], hd, hdd⟩

/-- **Second-jet coordinates of `PGL(2, 𝕜)`.** In characteristic different from two, for a point
`p` of the projective line, a nonzero `v` and any `w`, exactly one Möbius transformation sends `0`
to `p` and has, read in the affine chart at `0` and the preferred chart at `p`, derivative `v` and
second derivative `w` at `0`. -/
theorem existsUnique_pgl_smul_zero_deriv_iteratedDeriv_eq [NeZero (2 : 𝕜)] (p : OnePoint 𝕜)
    {v : 𝕜} (hv : v ≠ 0) (w : 𝕜) :
    ∃! g : PGL(2, 𝕜), g • ((0 : 𝕜) : OnePoint 𝕜) = p ∧
      deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜) fun y ↦ g • y) 0 = v ∧
      iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
        fun y ↦ g • y) 0 = w := by
  -- Some transformation `g₁` sends `0` to `p`; every other one is `g₁` followed by an element
  -- `z ↦ a z / (c z + 1)` of the stabilizer of `0`, and the jets determine `a` and `c`.
  obtain ⟨g₀, hg₀⟩ := exists_smul_eq PSL(2, 𝕜) ((0 : 𝕜) : OnePoint 𝕜) p
  set g₁ := ProjectiveSpecialLinearGroup.toPGL g₀
  have hg₁ : g₁ • ((0 : 𝕜) : OnePoint 𝕜) = p := by
    rw [ProjectiveSpecialLinearGroup.toPGL_smul, hg₀]
  obtain ⟨v₁, hv₁e⟩ : ∃ v₁, deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
      fun y ↦ g₁ • y) 0 = v₁ := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁e⟩ : ∃ w₁, iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜)
      ((0 : 𝕜) : OnePoint 𝕜) fun y ↦ g₁ • y) 0 = w₁ := ⟨_, rfl⟩
  have hv₁ : v₁ ≠ 0 := hv₁e ▸ deriv_writtenInExtChartAt_pgl_smul_coe_ne_zero g₁ 0
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  set a : 𝕜ˣ := Units.mk0 (v / v₁) (div_ne_zero hv hv₁)
  have ha : (a : 𝕜) = v / v₁ := rfl
  have ha0 : (a : 𝕜) ≠ 0 := a.ne_zero
  set c : 𝕜 := (w₁ * (a : 𝕜) ^ 2 - w) / (2 * v₁ * a)
  have hc : w₁ * (a : 𝕜) ^ 2 + v₁ * (-2 * c * a) = w := by
    simp only [c]
    field_simp
    ring
  obtain ⟨hp, hd, hdd⟩ := jets_mul_stabZero g₁ a c
  rw [hv₁e] at hd hdd
  rw [hw₁e] at hdd
  refine ⟨g₁ * stabZero a c, ⟨hp.trans hg₁, ?_, ?_⟩, ?_⟩
  · rw [hd, ha]
    field_simp
  · rw [hdd, hc]
  · rintro g ⟨hg0, hgd, hgdd⟩
    have hk : (g₁⁻¹ * g) • ((0 : 𝕜) : OnePoint 𝕜) = ((0 : 𝕜) : OnePoint 𝕜) := by
      rw [mul_smul, hg0, ← hg₁, inv_smul_smul]
    obtain ⟨a', c', hk'⟩ := exists_eq_stabZero hk
    have hg : g = g₁ * stabZero a' c' := by rw [← hk', mul_inv_cancel_left]
    obtain ⟨-, hd', hdd'⟩ := jets_mul_stabZero g₁ a' c'
    rw [← hg, hgd, hv₁e] at hd'
    rw [← hg, hgdd, hv₁e, hw₁e, ← hc] at hdd'
    have haa : a' = a := Units.ext (by rw [ha, hd']; field_simp)
    subst haa
    have hcc : c' = c := by
      have : v₁ * (-2 * (a : 𝕜)) * (c' - c) = 0 := by linear_combination -hdd'
      simpa [hv₁, h2, ha0, sub_eq_zero] using this
    rw [hg, hcc]

/-- **The second-jet coordinates of `PGL(2, 𝕜)`.** In characteristic different from two, a Möbius
transformation `g` corresponds to the image `g • 0` and the derivative and second derivative at
`0` of `g`, read in the affine chart at `0` and the preferred chart at `g • 0`. -/
noncomputable def pglSecondJetEquiv [NeZero (2 : 𝕜)] : PGL(2, 𝕜) ≃ OnePoint 𝕜 × 𝕜ˣ × 𝕜 :=
  Equiv.ofBijective
    (fun g ↦ (g • ((0 : 𝕜) : OnePoint 𝕜),
      Units.mk0 _ (deriv_writtenInExtChartAt_pgl_smul_coe_ne_zero g 0),
      iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
        fun y ↦ g • y) 0))
    ⟨fun g h hgh ↦ by
      simp only [Prod.mk.injEq, Units.ext_iff, Units.val_mk0] at hgh
      exact (existsUnique_pgl_smul_zero_deriv_iteratedDeriv_eq _
        (deriv_writtenInExtChartAt_pgl_smul_coe_ne_zero g 0) _).unique ⟨rfl, rfl, rfl⟩
          ⟨hgh.1.symm, hgh.2.1.symm, hgh.2.2.symm⟩,
    fun ⟨p, v, w⟩ ↦ by
      obtain ⟨g, hg0, hg1, hg2⟩ :=
        (existsUnique_pgl_smul_zero_deriv_iteratedDeriv_eq p v.ne_zero w).exists
      exact ⟨g, Prod.ext hg0 (Prod.ext (Units.ext hg1) hg2)⟩⟩

@[simp]
theorem pglSecondJetEquiv_apply [NeZero (2 : 𝕜)] (g : PGL(2, 𝕜)) :
    pglSecondJetEquiv g = (g • ((0 : 𝕜) : OnePoint 𝕜),
      Units.mk0 _ (deriv_writtenInExtChartAt_pgl_smul_coe_ne_zero g 0),
      iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
        fun y ↦ g • y) 0) :=
  (rfl)

/-- The Möbius transformation with second jet `x = (p, v, w)` at `0` sends `0` to `p`. -/
@[simp]
theorem pglSecondJetEquiv_symm_smul_zero [NeZero (2 : 𝕜)] (x : OnePoint 𝕜 × 𝕜ˣ × 𝕜) :
    pglSecondJetEquiv.symm x • ((0 : 𝕜) : OnePoint 𝕜) = x.1 :=
  congrArg Prod.fst (pglSecondJetEquiv.apply_symm_apply x)

/-- The Möbius transformation with second jet `x = (p, v, w)` at `0` has derivative `v` at `0`. -/
theorem deriv_writtenInExtChartAt_pglSecondJetEquiv_symm [NeZero (2 : 𝕜)]
    (x : OnePoint 𝕜 × 𝕜ˣ × 𝕜) :
    deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
      fun y ↦ pglSecondJetEquiv.symm x • y) 0 = x.2.1 :=
  congrArg (fun x ↦ (x.2.1 : 𝕜)) (pglSecondJetEquiv.apply_symm_apply x)

/-- The Möbius transformation with second jet `x = (p, v, w)` at `0` has second derivative `w` at
`0`. -/
theorem iteratedDeriv_two_writtenInExtChartAt_pglSecondJetEquiv_symm [NeZero (2 : 𝕜)]
    (x : OnePoint 𝕜 × 𝕜ˣ × 𝕜) :
    iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
      fun y ↦ pglSecondJetEquiv.symm x • y) 0 = x.2.2 :=
  congrArg (fun x ↦ x.2.2) (pglSecondJetEquiv.apply_symm_apply x)

/-! ### Changing the chart at the target -/

private theorem contDiffAt_writtenInExtChartAt_pgl_smul_coe {n : WithTop ℕ∞} (g : PGL(2, 𝕜))
    (z : 𝕜) :
    ContDiffAt 𝕜 n (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z : OnePoint 𝕜) fun y ↦ g • y) z := by
  have h : extChartAt 𝓘(𝕜) (z : OnePoint 𝕜) (z : OnePoint 𝕜) = z := by simp
  simpa only [h] using
    (contMDiffAt_pgl_smul (n := n) g (z : OnePoint 𝕜)).contDiffAt_writtenInExtChartAt

/-- **Second jets in the inverted chart.** When `g • z₀ = p` is finite and nonzero, reading `g` in
the inverted chart at `p` instead of the affine chart changes its second derivative at `z₀` from
`w` to `2 v ^ 2 / p ^ 3 - w / p ^ 2`, where `v` is its derivative at `z₀`. -/
theorem iteratedDeriv_two_invChart_pgl_smul_coe {g : PGL(2, 𝕜)} {z₀ p : 𝕜} (hp0 : p ≠ 0)
    (hp : g • (z₀ : OnePoint 𝕜) = p) :
    iteratedDeriv 2 (fun z : 𝕜 ↦ invChart (g • (z : OnePoint 𝕜))) z₀ =
      2 * deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z₀ : OnePoint 𝕜) fun y ↦ g • y) z₀ ^ 2 /
          p ^ 3 -
        iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z₀ : OnePoint 𝕜)
          fun y ↦ g • y) z₀ / p ^ 2 := by
  have h0 : writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z₀ : OnePoint 𝕜) (fun y ↦ g • y) z₀ = p :=
    writtenInExtChartAt_coe_self_of_eq_coe hp
  have hinv : ContDiffAt 𝕜 2 (fun x : 𝕜 ↦ x⁻¹)
      (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z₀ : OnePoint 𝕜) (fun y ↦ g • y) z₀) := by
    rw [h0]
    exact contDiffAt_inv 𝕜 hp0
  have hcomp := iteratedDeriv_comp_two hinv (contDiffAt_writtenInExtChartAt_pgl_smul_coe g z₀)
  rw [h0] at hcomp
  have hd2 : iteratedDeriv 2 (fun x : 𝕜 ↦ x⁻¹) p = 2 / p ^ 3 := by
    rw [iteratedDeriv_eq_iterate, iter_deriv_inv]
    simp only [even_two, Even.neg_pow, one_pow, Nat.factorial_two, Nat.cast_ofNat, one_mul,
      Int.reduceNeg, Int.reduceSub, _root_.zpow_neg, zpow_ofNat]
    ring
  have hfun : (fun z : 𝕜 ↦ invChart (g • (z : OnePoint 𝕜))) =
      (fun x : 𝕜 ↦ x⁻¹) ∘
        writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) (z₀ : OnePoint 𝕜) (fun y ↦ g • y) :=
    funext (invChart_eq_inv_writtenInExtChartAt_coe (f := fun y ↦ g • y) (hp ▸ coe_ne_infty p))
  rw [hfun, hcomp, hd2, deriv_inv]
  field_simp
  ring

/-! ### The second-jet chart of `PSL(2, 𝕜)` -/

section Chart

omit [ProperSpace 𝕜] in
/-- An element of `PSL(2, 𝕜)` acts as its image in `PGL(2, 𝕜)`. -/
private theorem psl_smul_eq_toPGL_smul (g : PSL(2, 𝕜)) :
    (fun y : OnePoint 𝕜 ↦ g • y) = fun y ↦ ProjectiveSpecialLinearGroup.toPGL g • y :=
  funext fun y ↦ (ProjectiveSpecialLinearGroup.toPGL_smul g y).symm

/-- The second jet at `0` of a Möbius transformation: the image of `0` read in the affine chart,
and the derivative and second derivative at `0` read in the affine chart at `0` and the preferred
chart at the image of `0`. It is the coordinate map of `OnePoint.pslSecondJetHomeomorph`. -/
private noncomputable def secondJet (g : PSL(2, 𝕜)) : 𝕜 × 𝕜ˣ × 𝕜 :=
  (affineChart (g • ((0 : 𝕜) : OnePoint 𝕜)),
    Units.mk0 (deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜) fun y ↦ g • y) 0)
      (by
        rw [psl_smul_eq_toPGL_smul]
        exact deriv_writtenInExtChartAt_pgl_smul_coe_ne_zero _ 0),
    iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜) fun y ↦ g • y) 0)

/-- The second jet at `0` of an element of `PSL(2, 𝕜)` acting as an invertible matrix
`!![a, b; c, d]` with `d ≠ 0` is `(b / d, (a d - b c) / d ^ 2, -2 c (a d - b c) / d ^ 3)`. -/
private theorem secondJet_of_forall_smul_eq {g : PSL(2, 𝕜)} {M : GL (Fin 2) 𝕜}
    (hM : ∀ y : OnePoint 𝕜, g • y = M • y) (hd : M 1 1 ≠ 0) :
    (secondJet g).1 = M 0 1 / M 1 1 ∧
      ((secondJet g).2.1 : 𝕜) = (M : Matrix (Fin 2) (Fin 2) 𝕜).det / M 1 1 ^ 2 ∧
      (secondJet g).2.2 = -2 * M 1 0 * (M : Matrix (Fin 2) (Fin 2) 𝕜).det / M 1 1 ^ 3 := by
  have hfun : (fun y : OnePoint 𝕜 ↦ g • y) = fun y ↦ M • y := funext hM
  have hz : M 1 0 * 0 + M 1 1 ≠ 0 := by rwa [mul_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · simp [secondJet, hM, smul_some_eq_ite, hd]
  · simp only [secondJet, Units.val_mk0, hfun,
      (GeneralLinearGroup.hasDerivAt_writtenInExtChartAt_smul_coe M hz).deriv, mul_zero, zero_add]
  · simp only [secondJet, hfun,
      GeneralLinearGroup.iteratedDeriv_two_writtenInExtChartAt_smul_coe M hz, mul_zero, zero_add]

/-- The second jet at `0` of the class of `!![a, b; c, d]` in `SL(2, 𝕜)`, with `d ≠ 0`, is
`(b / d, d⁻², -2 c / d ^ 3)`. -/
private theorem secondJet_mk {A : SL(2, 𝕜)} (hd : A 1 1 ≠ 0) :
    (secondJet (A : PSL(2, 𝕜))).1 = A 0 1 / A 1 1 ∧
      ((secondJet (A : PSL(2, 𝕜))).2.1 : 𝕜) = (A 1 1 ^ 2)⁻¹ ∧
      (secondJet (A : PSL(2, 𝕜))).2.2 = -2 * A 1 0 / A 1 1 ^ 3 := by
  simpa [one_div] using secondJet_of_forall_smul_eq (g := (A : PSL(2, 𝕜)))
    (M := (A : GL (Fin 2) 𝕜)) (fun y ↦ pslMk_smul A y) (by simpa using hd)

/-- The coordinate map `OnePoint.secondJet` is continuous on the Möbius transformations sending
`0` to a finite point: lifted to `SL(2, 𝕜)` it is a rational function of the matrix entries. -/
private theorem continuousOn_secondJet :
    ContinuousOn (secondJet (𝕜 := 𝕜))
      {g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)} := by
  refine fun g hg ↦ ContinuousAt.continuousWithinAt ?_
  induction g using QuotientGroup.induction_on with | H A => ?_
  have hA : A 1 1 ≠ 0 := mt (ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff A).2 hg
  refine ((QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center SL(2, 𝕜))).continuousAt_comp_iff
    (g := secondJet) (x := A)).1 ?_
  -- Near `A` the entry `d` stays nonzero, and the second jet is a rational function of the entries.
  have hent (i j : Fin 2) : Continuous fun B : SL(2, 𝕜) ↦ B i j :=
    (continuous_apply j).comp (SpecialLinearGroup.continuous_apply _ continuous_id i)
  have hjet : ∀ᶠ B in 𝓝 A, (secondJet ((B : SL(2, 𝕜)) : PSL(2, 𝕜))).1 = B 0 1 / B 1 1 ∧
      ((secondJet ((B : SL(2, 𝕜)) : PSL(2, 𝕜))).2.1 : 𝕜) = (B 1 1 ^ 2)⁻¹ ∧
      (secondJet ((B : SL(2, 𝕜)) : PSL(2, 𝕜))).2.2 = -2 * B 1 0 / B 1 1 ^ 3 := by
    filter_upwards [(hent 1 1).continuousAt.eventually_ne hA] with B hB
    exact secondJet_mk hB
  have h1 : ContinuousAt (fun B : SL(2, 𝕜) ↦ (secondJet ((B : SL(2, 𝕜)) : PSL(2, 𝕜))).1) A :=
    ((hent 0 1).continuousAt.div (hent 1 1).continuousAt hA).congr
      (hjet.mono fun _ h ↦ h.1.symm)
  have h2 : ContinuousAt (fun B : SL(2, 𝕜) ↦ (secondJet ((B : SL(2, 𝕜)) : PSL(2, 𝕜))).2.1) A :=
    Units.isEmbedding_val₀.continuousAt_iff.2 <|
      (((hent 1 1).continuousAt.pow 2).inv₀ (pow_ne_zero 2 hA)).congr
        (hjet.mono fun _ h ↦ h.2.1.symm)
  have h3 : ContinuousAt (fun B : SL(2, 𝕜) ↦ (secondJet ((B : SL(2, 𝕜)) : PSL(2, 𝕜))).2.2) A :=
    ((continuousAt_const.mul (hent 1 0).continuousAt).div ((hent 1 1).continuousAt.pow 3)
      (pow_ne_zero 3 hA)).congr (hjet.mono fun _ h ↦ h.2.2.symm)
  exact h1.prodMk (h2.prodMk h3)

/-- On the Möbius transformations sending `0` to a finite point, the second jet at `0` gives the
coordinates `OnePoint.pglSecondJetEquiv` of the image in `PGL(2, 𝕜)`. -/
private theorem pglSecondJetEquiv_toPGL_eq_secondJet [NeZero (2 : 𝕜)] {g : PSL(2, 𝕜)}
    (hg : g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)) :
    pglSecondJetEquiv (ProjectiveSpecialLinearGroup.toPGL g) =
      (((secondJet g).1 : OnePoint 𝕜), (secondJet g).2.1, (secondJet g).2.2) := by
  refine Prod.ext ?_ (Prod.ext (Units.ext ?_) ?_)
  · rw [pglSecondJetEquiv_apply, ProjectiveSpecialLinearGroup.toPGL_smul]
    exact (coe_affineChart_of_ne_infty hg).symm
  · dsimp only [secondJet, Units.val_mk0]
    rw [psl_smul_eq_toPGL_smul, pglSecondJetEquiv_apply, Units.val_mk0]
  · dsimp only [secondJet]
    rw [psl_smul_eq_toPGL_smul, pglSecondJetEquiv_apply]

/-- On the Möbius transformations sending `0` to a finite point, the second jet at `0` determines
the transformation. -/
private theorem secondJet_injOn [NeZero (2 : 𝕜)] :
    InjOn (secondJet (𝕜 := 𝕜))
      {g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)} := fun g hg h hh hgh ↦
  ProjectiveSpecialLinearGroup.toPGL_injective <| pglSecondJetEquiv.injective <| by
    rw [pglSecondJetEquiv_toPGL_eq_secondJet hg, pglSecondJetEquiv_toPGL_eq_secondJet hh, hgh]

omit [DecidableEq 𝕜] [ProperSpace 𝕜] in
/-- The coefficient `c = -w / (2 v)` of the Möbius transformation with second jet `(p, v, w)`
at `0`. -/
private noncomputable def secondJetCoeff (x : 𝕜 × 𝕜ˣ × 𝕜) : 𝕜 :=
  -(x.2.2 * ((x.2.1⁻¹ : 𝕜ˣ) : 𝕜)) / 2

omit [DecidableEq 𝕜] [ProperSpace 𝕜] in
/-- The invertible matrix `!![v + p c, p; c, 1]`, with determinant `v`, of the Möbius
transformation `z ↦ ((v + p c) z + p) / (c z + 1)` with second jet `x = (p, v, w)` at `0`, where
`c = -w / (2 v)`. -/
private noncomputable def secondJetGL (x : 𝕜 × 𝕜ˣ × 𝕜) : GL (Fin 2) 𝕜 :=
  GeneralLinearGroup.mkOfDetNeZero !![x.2.1 + x.1 * secondJetCoeff x, x.1; secondJetCoeff x, 1]
    (by simp [det_fin_two])

omit [DecidableEq 𝕜] [ProperSpace 𝕜] in
private theorem continuous_secondJetGL : Continuous (secondJetGL (𝕜 := 𝕜)) := by
  have hp : Continuous fun x : 𝕜 × 𝕜ˣ × 𝕜 ↦ x.1 := continuous_fst
  have hv : Continuous fun x : 𝕜 × 𝕜ˣ × 𝕜 ↦ (x.2.1 : 𝕜) :=
    Units.continuous_val.comp (continuous_fst.comp continuous_snd)
  have hvi : Continuous fun x : 𝕜 × 𝕜ˣ × 𝕜 ↦ ((x.2.1⁻¹ : 𝕜ˣ) : 𝕜) :=
    Units.continuous_coe_inv.comp (continuous_fst.comp continuous_snd)
  have hw : Continuous fun x : 𝕜 × 𝕜ˣ × 𝕜 ↦ x.2.2 := continuous_snd.comp continuous_snd
  have hc : Continuous (secondJetCoeff (𝕜 := 𝕜)) := ((hw.mul hvi).neg).div_const 2
  have hval : Continuous fun x ↦ (secondJetGL (𝕜 := 𝕜) x : Matrix (Fin 2) (Fin 2) 𝕜) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    exacts [hv.add (hp.mul hc), hp, hc, continuous_const]
  refine Units.continuous_iff.2 ⟨hval, ?_⟩
  simpa only [Matrix.coe_units_inv] using hval.matrix_inv fun x ↦ (secondJetGL x).det_ne_zero

/-- The second jet at `0` of the matrix `OnePoint.secondJetGL x` is `x`. -/
private theorem secondJet_of_forall_smul_eq_secondJetGL [NeZero (2 : 𝕜)] {g : PSL(2, 𝕜)}
    {x : 𝕜 × 𝕜ˣ × 𝕜} (hg : ∀ y : OnePoint 𝕜, g • y = secondJetGL x • y) : secondJet g = x := by
  have hv := x.2.1.ne_zero
  have hdet : ((secondJetGL x : GL (Fin 2) 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜).det = x.2.1 := by
    simp [secondJetGL, det_fin_two]
  obtain ⟨h1, h2, h3⟩ := secondJet_of_forall_smul_eq hg (by simp [secondJetGL])
  rw [hdet] at h2 h3
  refine Prod.ext (by simpa [secondJetGL] using h1) (Prod.ext (Units.ext ?_) ?_)
  · simpa [secondJetGL] using h2
  · rw [h3]
    simp only [secondJetGL, GeneralLinearGroup.val_mkOfDetNeZero, secondJetCoeff, of_apply,
      cons_val_one, cons_val_zero, Units.val_inv_eq_inv_val]
    field_simp

variable [IsAlgClosed 𝕜]

/-- The element of `PSL(2, 𝕜)` with second jet `x` at `0`, acting as `OnePoint.secondJetGL x`. -/
private noncomputable def secondJetInv (x : 𝕜 × 𝕜ˣ × 𝕜) : PSL(2, 𝕜) :=
  (GeneralLinearGroup.exists_psl_forall_smul_eq_smul (secondJetGL x)).choose

omit [ProperSpace 𝕜] in
private theorem secondJetInv_smul (x : 𝕜 × 𝕜ˣ × 𝕜) (y : OnePoint 𝕜) :
    secondJetInv x • y = secondJetGL x • y :=
  (GeneralLinearGroup.exists_psl_forall_smul_eq_smul (secondJetGL x)).choose_spec y

omit [ProperSpace 𝕜] in
private theorem secondJetInv_smul_zero_ne_infty (x : 𝕜 × 𝕜ˣ × 𝕜) :
    secondJetInv x • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜) := by
  simp [secondJetInv_smul, secondJetGL, smul_some_eq_ite]

private theorem continuous_secondJetInv : Continuous (secondJetInv (𝕜 := 𝕜)) :=
  continuous_of_psl_smul_eq (zeroOneInftyDistinctTriples 𝕜)
    (continuous_pi fun _ ↦ continuous_secondJetGL.smul continuous_const)
    fun x _ ↦ secondJetInv_smul x _

variable [NeZero (2 : 𝕜)]

/-- **The second-jet chart of `PSL(2, 𝕜)`.** Over an algebraically closed proper normed field of
characteristic other than two, such as `ℂ`, the Möbius transformations `g` sending `0` to a finite
point form an open subset of `PSL(2, 𝕜)` (`OnePoint.isOpen_setOf_psl_smul_ne_infty`), and
`g ↦ (g • 0, g'(0), g''(0))` is a homeomorphism from it onto `𝕜 × 𝕜ˣ × 𝕜`. The derivatives are
read in the affine charts at `0` and at `g • 0`. This is the topological form of the second-jet
coordinates `OnePoint.pglSecondJetEquiv`, on the part of the group where the affine chart at the
target applies. -/
noncomputable def pslSecondJetHomeomorph :
    ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)} ≃ₜ 𝕜 × 𝕜ˣ × 𝕜 where
  toFun g := secondJet g
  invFun x := ⟨secondJetInv x, secondJetInv_smul_zero_ne_infty x⟩
  left_inv g := Subtype.ext <| secondJet_injOn (secondJetInv_smul_zero_ne_infty _) g.property
    (secondJet_of_forall_smul_eq_secondJetGL (secondJetInv_smul _))
  right_inv x := secondJet_of_forall_smul_eq_secondJetGL (secondJetInv_smul x)
  continuous_toFun := continuousOn_secondJet.domRestrict
  continuous_invFun := continuous_secondJetInv.subtype_mk _

private theorem pslSecondJetHomeomorph_apply
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    pslSecondJetHomeomorph g = secondJet (g : PSL(2, 𝕜)) :=
  (rfl)

/-- The first coordinate of `OnePoint.pslSecondJetHomeomorph g` is the image of `0` under `g`. -/
@[simp]
theorem coe_fst_pslSecondJetHomeomorph
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    ((pslSecondJetHomeomorph g).1 : OnePoint 𝕜) = (g : PSL(2, 𝕜)) • ((0 : 𝕜) : OnePoint 𝕜) :=
  coe_affineChart_of_ne_infty g.property

/-- The second coordinate of `OnePoint.pslSecondJetHomeomorph g` is the derivative of `g` at `0`,
read in the affine charts at `0` and at `g • 0`. -/
theorem coe_fst_snd_pslSecondJetHomeomorph
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    ((pslSecondJetHomeomorph g).2.1 : 𝕜) =
      deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
        fun y ↦ (g : PSL(2, 𝕜)) • y) 0 :=
  (rfl)

/-- The third coordinate of `OnePoint.pslSecondJetHomeomorph g` is the second derivative of `g` at
`0`, read in the affine charts at `0` and at `g • 0`. -/
theorem snd_snd_pslSecondJetHomeomorph
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    (pslSecondJetHomeomorph g).2.2 =
      iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
        fun y ↦ (g : PSL(2, 𝕜)) • y) 0 :=
  (rfl)

/-- The Möbius transformation with second jet `x = (p, v, w)` at `0` sends `0` to `p`. -/
@[simp]
theorem pslSecondJetHomeomorph_symm_smul_zero (x : 𝕜 × 𝕜ˣ × 𝕜) :
    (pslSecondJetHomeomorph.symm x : PSL(2, 𝕜)) • ((0 : 𝕜) : OnePoint 𝕜) = x.1 := by
  rw [← coe_fst_pslSecondJetHomeomorph, Homeomorph.apply_symm_apply]

/-- The Möbius transformation with second jet `x = (p, v, w)` at `0` has derivative `v` at `0`. -/
theorem deriv_writtenInExtChartAt_pslSecondJetHomeomorph_symm (x : 𝕜 × 𝕜ˣ × 𝕜) :
    deriv (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
      fun y ↦ (pslSecondJetHomeomorph.symm x : PSL(2, 𝕜)) • y) 0 = x.2.1 := by
  rw [← coe_fst_snd_pslSecondJetHomeomorph, Homeomorph.apply_symm_apply]

/-- The Möbius transformation with second jet `x = (p, v, w)` at `0` has second derivative `w` at
`0`. -/
theorem iteratedDeriv_two_writtenInExtChartAt_pslSecondJetHomeomorph_symm (x : 𝕜 × 𝕜ˣ × 𝕜) :
    iteratedDeriv 2 (writtenInExtChartAt 𝓘(𝕜) 𝓘(𝕜) ((0 : 𝕜) : OnePoint 𝕜)
      fun y ↦ (pslSecondJetHomeomorph.symm x : PSL(2, 𝕜)) • y) 0 = x.2.2 := by
  rw [← snd_snd_pslSecondJetHomeomorph, Homeomorph.apply_symm_apply]

/-- **The second-jet chart in matrix entries.** The class of `!![a, b; c, d]` in `SL(2, 𝕜)`, with
`d ≠ 0`, has second-jet coordinates `(b / d, d⁻², -2 c / d ^ 3)`. -/
theorem pslSecondJetHomeomorph_mk (A : SL(2, 𝕜))
    (hA : (A : PSL(2, 𝕜)) • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)) :
    pslSecondJetHomeomorph ⟨(A : PSL(2, 𝕜)), hA⟩ =
      (A 0 1 / A 1 1,
        Units.mk0 (A 1 1 ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2
          (mt (ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff A).2 hA))),
        -2 * A 1 0 / A 1 1 ^ 3) := by
  obtain ⟨h1, h2, h3⟩ :=
    secondJet_mk (mt (ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff A).2 hA)
  rw [pslSecondJetHomeomorph_apply]
  exact Prod.ext h1 (Prod.ext (Units.ext (by rw [h2, Units.val_mk0])) h3)

/-- **Second jets of transformations fixing `∞`.** A Möbius transformation sending `0` to a finite
point and fixing `∞` is affine, so its second derivative at `0` vanishes. -/
theorem snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_infty
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)})
    (hg : (g : PSL(2, 𝕜)) • (∞ : OnePoint 𝕜) = (∞ : OnePoint 𝕜)) :
    (pslSecondJetHomeomorph g).2.2 = 0 := by
  obtain ⟨g, hg0⟩ := g
  induction g using QuotientGroup.induction_on with
  | H A =>
    rw [ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff] at hg
    simp [pslSecondJetHomeomorph_mk A hg0, hg]

/-- **The second derivative from the first jet and the image of `∞`.** If a Möbius transformation
sends `0` to the finite point `p`, with derivative `v` there, and `∞` to the finite point `q`, then
its second derivative at `0` is `2 v ^ 2 / (p - q)`. For the class of `!![a, b; c, d]` with `d ≠ 0`
and `c ≠ 0`, this is `-2 c / d ^ 3 = 2 d⁻⁴ / (b / d - a / c)`, since `a d - b c = 1`. -/
theorem snd_snd_pslSecondJetHomeomorph_of_smul_infty_eq_coe
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) {q : 𝕜}
    (hq : (g : PSL(2, 𝕜)) • (∞ : OnePoint 𝕜) = q) :
    (pslSecondJetHomeomorph g).2.2 =
      2 * ((pslSecondJetHomeomorph g).2.1 : 𝕜) ^ 2 / ((pslSecondJetHomeomorph g).1 - q) := by
  obtain ⟨g, hg0⟩ := g
  induction g using QuotientGroup.induction_on with
  | H A =>
    obtain ⟨hc, ha⟩ := ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff.1 hq
    have hd : A 1 1 ≠ 0 := mt (ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff A).2 hg0
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
      have h := A.det_coe
      rwa [det_fin_two] at h
    rw [pslSecondJetHomeomorph_mk A hg0]
    simp only [Units.val_mk0]
    -- `b / d - q = -1 / (c d)`, since `a = q c` and `a d - b c = 1`.
    have hsub : A 0 1 / A 1 1 - q = -(A 1 0 * A 1 1)⁻¹ := by
      field_simp
      linear_combination (-1 : 𝕜) * hdet + A 1 1 * ha
    rw [hsub]
    field_simp

/-- The second-jet coordinates of `OnePoint.pslSecondJetHomeomorph` are those of
`OnePoint.pglSecondJetEquiv`, for the image in `PGL(2, 𝕜)`. -/
theorem pglSecondJetEquiv_toPGL
    (g : ↥{g : PSL(2, 𝕜) | g • ((0 : 𝕜) : OnePoint 𝕜) ≠ (∞ : OnePoint 𝕜)}) :
    pglSecondJetEquiv (ProjectiveSpecialLinearGroup.toPGL (g : PSL(2, 𝕜))) =
      (((pslSecondJetHomeomorph g).1 : OnePoint 𝕜), (pslSecondJetHomeomorph g).2.1,
        (pslSecondJetHomeomorph g).2.2) :=
  pglSecondJetEquiv_toPGL_eq_secondJet g.property

end Chart

end OnePoint
