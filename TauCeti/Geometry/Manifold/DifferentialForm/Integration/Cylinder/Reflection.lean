/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Reflections and exchange of coordinates in integrals over rectangles

Let `φ` be a two-form on a manifold `M` and `u : ℝ × ℝ → M` a map of the plane, with the integral
`∫_u φ = ∫_{a.1}^{b.1} ∫_{a.2}^{b.2} φ_{u(s, t)}(∂_s u, ∂_t u) dt ds` over the rectangle with
opposite corners `a` and `b` (`TauCeti.rectangleIntegral`). This file computes how this integral
changes when the domain is reflected in one coordinate, when the two coordinates are exchanged,
and under the quarter turn `(s, t) ↦ (t, -s)`.

**Densities.** Write `v(s, t) = u(-s, t)` for the reflection of `u` in its first coordinate. Then
`∂_s v = -∂_s u` and `∂_t v = ∂_t u`, at the reflected point, so the densities satisfy

`φ(∂_s v, ∂_t v) = φ(∂_t u, ∂_s u)`

with the right side taken at `(-s, t)`
(`TauCeti.mpullback_comp_prodMap_neg_id_apply_eq_mpullback_apply_swap`), equivalently
`φ(∂_s v, ∂_t v) = -φ(∂_s u, ∂_t u)` (`TauCeti.mpullback_comp_prodMap_neg_id_apply`). The same
holds for the reflection in the second coordinate (`TauCeti.mpullback_comp_prodMap_id_neg_apply`),
and exchanging the coordinates, `u ∘ Prod.swap`, also negates the density, taken at the exchanged
point
(`TauCeti.mpullback_comp_prod_swap_apply`).

**Integrals.** Each reflection negates the integrand and reverses one interval of integration, so
the integral over the reflected map is the integral over `u` on the reflected rectangle, with its
corners reflected and in the same order (`TauCeti.rectangleIntegral_comp_prodMap_neg_id`,
`TauCeti.rectangleIntegral_comp_prodMap_id_neg`). Exchanging the coordinates is orientation
reversing: for a continuous form and a `C¹` map, Fubini's theorem gives

`∫_{u ∘ swap} φ` over `a, b` `= -∫_u φ` over `a.swap, b.swap`

(`TauCeti.rectangleIntegral_comp_prod_swap`). The quarter turn `(s, t) ↦ (t, -s)` is the
reflection of the first coordinate followed by the exchange; its Jacobian determinant is `+1`, and
for a continuous form and a `C¹` map the integral over `(s, t) ↦ u(t, -s)` on the rectangle
`[a₁, b₁] × [a₂, b₂]` is the integral over `u` on its image `[a₂, b₂] × [-b₁, -a₁]`, with no sign
(`TauCeti.rectangleIntegral_comp_quarterTurn`).

**Sweeps of a reflected cylinder.** These identities compare the two ways of reading a cylinder in
Floer–Novikov theory. A cylinder `u(s, t)` in the source convention sweeps `F(t, s) = u(s, t)` on
the domain ordered `(t, s)`, oriented by `dt ∧ ds`. Its reflection `v(s, t) = u(-s, t)`, read on
the native domain ordered `(s, t)` and oriented by `ds ∧ dt`, is `G(s, t) = F(t, -s)`, the quarter
turn of `F`; so, for a `C¹` cylinder, the integral of every continuous two-form over the native
sweep `G` agrees with that over the source sweep `F`, on corresponding rectangles, as its density
identity
`φ(∂_s v, ∂_t v) = φ(∂_t u, ∂_s u)` says pointwise. By contrast the fixed-order sweep
`F_v(t, s) = v(s, t) = F(t, -s)`, read on `(t, s)`, is `F` reflected in its second coordinate, and
its integral over a rectangle is minus the integral of `F` over the image rectangle with its
corners in increasing order.

## Main results

* `TauCeti.mpullback_comp_prodMap_neg_id_apply_eq_mpullback_apply_swap`: the density identity
  `φ(∂_s v, ∂_t v) = φ(∂_t u, ∂_s u)` for `v(s, t) = u(-s, t)`.
* `TauCeti.rectangleIntegral_comp_prodMap_neg_id`, `TauCeti.rectangleIntegral_comp_prodMap_id_neg`:
  reflection of either coordinate.
* `TauCeti.rectangleIntegral_comp_prod_swap`: exchanging the coordinates negates the integral.
* `TauCeti.rectangleIntegral_comp_quarterTurn`: the quarter turn `(s, t) ↦ (t, -s)` preserves it.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1 (the tori swept by loops of sections of a
  mapping torus and their orientation).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the reflection `s ↦ -s` exchanging the two conventions for
  Floer trajectories).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped Manifold Interval

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Densities -/

/-- **Reflecting the first coordinate negates the density.** For `v(s, t) = u(-s, t)`, the
integrand `φ(∂_s v, ∂_t v)` of `TauCeti.rectangleIntegral` at `z` is minus the integrand of `u` at
the reflected point `(-z.1, z.2)`. -/
theorem mpullback_comp_prodMap_neg_id_apply (φ : RoughForm I M F 2) {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (-z.1, z.2)) :
    mpullback 𝓘(ℝ, ℝ × ℝ) I (u ∘ Prod.map Neg.neg id) φ z ![(1, 0), (0, 1)] =
      -mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (-z.1, z.2) ![(1, 0), (0, 1)] := by
  have h := mpullback_comp_prodMap_apply φ (hasDerivAt_neg z.1) (hasDerivAt_id z.2) hu
  rw [mul_one, neg_smul, one_smul] at h
  -- `h` is stated for `u ∘ Prod.map (fun s ↦ -s) id` at `(z.1, z.2)`, which unfold to
  -- `u ∘ Prod.map Neg.neg id` and to `z`.
  exact h

/-- **The density identity of a reflected cylinder.** For `v(s, t) = u(-s, t)`, the density
`φ(∂_s v, ∂_t v)` at `z` is `φ(∂_t u, ∂_s u)` at the reflected point `(-z.1, z.2)`: the form
evaluated on the coordinate vectors of `u` in the exchanged order. -/
theorem mpullback_comp_prodMap_neg_id_apply_eq_mpullback_apply_swap (φ : RoughForm I M F 2)
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (-z.1, z.2)) :
    mpullback 𝓘(ℝ, ℝ × ℝ) I (u ∘ Prod.map Neg.neg id) φ z ![(1, 0), (0, 1)] =
      mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (-z.1, z.2) ![(0, 1), (1, 0)] := by
  rw [mpullback_comp_prodMap_neg_id_apply φ hu]
  -- Read the pullback as an alternating map on the plane, whose tangent spaces are `ℝ × ℝ`.
  let ψ : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] F := mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (-z.1, z.2)
  have hswap : (![(0, 1), (1, 0)] : Fin 2 → ℝ × ℝ) = ![(1, 0), (0, 1)] ∘ Equiv.swap 0 1 := by
    ext i : 1
    fin_cases i <;> rfl
  have h := ψ.toAlternatingMap.map_swap (v := ![(1, 0), (0, 1)]) zero_ne_one
  rw [← hswap, ContinuousAlternatingMap.coe_toAlternatingMap] at h
  exact h.symm

/-- **Reflecting the second coordinate negates the density.** For `w ↦ u (w.1, -w.2)`, the
integrand of `TauCeti.rectangleIntegral` at `z` is minus the integrand of `u` at the reflected point
`(z.1, -z.2)`. -/
theorem mpullback_comp_prodMap_id_neg_apply (φ : RoughForm I M F 2) {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (z.1, -z.2)) :
    mpullback 𝓘(ℝ, ℝ × ℝ) I (u ∘ Prod.map id Neg.neg) φ z ![(1, 0), (0, 1)] =
      -mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (z.1, -z.2) ![(1, 0), (0, 1)] := by
  have h := mpullback_comp_prodMap_apply φ (hasDerivAt_id z.1) (hasDerivAt_neg z.2) hu
  rw [one_mul, neg_smul, one_smul] at h
  -- `h` is stated for `u ∘ Prod.map id (fun t ↦ -t)` at `(z.1, z.2)`, which unfold to
  -- `u ∘ Prod.map id Neg.neg` and to `z`.
  exact h

/-! ### Integrals -/

/-- **Reflection in the first coordinate.** For a differentiable map `u` of the plane, the integral
over `(s, t) ↦ u(-s, t)` on the rectangle with corners `a` and `b` is the integral over `u` on the
rectangle with corners `(-a.1, a.2)` and `(-b.1, b.2)`. -/
theorem rectangleIntegral_comp_prodMap_neg_id (φ : RoughForm I M F 2) {u : ℝ × ℝ → M}
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) (a b : ℝ × ℝ) :
    rectangleIntegral φ (u ∘ Prod.map Neg.neg id) a b =
      rectangleIntegral φ u (-a.1, a.2) (-b.1, b.2) := by
  have h (s t : ℝ) := mpullback_comp_prodMap_neg_id_apply φ (z := (s, t)) (hu _)
  have key := intervalIntegral.integral_comp_neg (a := a.1) (b := b.1)
    fun s ↦ ∫ t in a.2..b.2, mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (s, t) ![(1, 0), (0, 1)]
  simp only [rectangleIntegral_def, h, intervalIntegral.integral_neg]
  exact (congrArg Neg.neg key).trans (intervalIntegral.integral_symm _ _).symm

/-- **Reflection in the second coordinate.** For a differentiable map `u` of the plane, the integral
over `(s, t) ↦ u(s, -t)` on the rectangle with corners `a` and `b` is the integral over `u` on the
rectangle with corners `(a.1, -a.2)` and `(b.1, -b.2)`. -/
theorem rectangleIntegral_comp_prodMap_id_neg (φ : RoughForm I M F 2) {u : ℝ × ℝ → M}
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) (a b : ℝ × ℝ) :
    rectangleIntegral φ (u ∘ Prod.map id Neg.neg) a b =
      rectangleIntegral φ u (a.1, -a.2) (b.1, -b.2) := by
  have h (s t : ℝ) := mpullback_comp_prodMap_id_neg_apply φ (z := (s, t)) (hu _)
  simp only [rectangleIntegral_def, h]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [intervalIntegral.integral_comp_neg
      (fun t ↦ -mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (s, t) ![(1, 0), (0, 1)]),
    intervalIntegral.integral_neg, ← intervalIntegral.integral_symm]

section Continuous

variable [IsManifold I 1 M]

/-- **Exchanging the coordinates.** For a continuous form `φ` and a `C¹` map `u` of the plane, the
integral over `u ∘ Prod.swap` on the rectangle with corners `a` and `b` is minus the integral over
`u` on the exchanged rectangle, with corners `a.swap` and `b.swap`: the exchange of coordinates
reverses the orientation of the plane. -/
theorem rectangleIntegral_comp_prod_swap {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (a b : ℝ × ℝ) :
    rectangleIntegral φ (u ∘ Prod.swap) a b = -rectangleIntegral φ u a.swap b.swap := by
  set g : ℝ × ℝ → F := fun z ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I u φ z ![(1, 0), (0, 1)]
  have hg : Continuous g := hφ.continuous_mpullback_apply hu ![(1, 0), (0, 1)]
  have h (s t : ℝ) :=
    mpullback_comp_prod_swap_apply (z := (s, t)) ((hu.mdifferentiable one_ne_zero) _) φ
  -- The integrand of `u ∘ Prod.swap` is `-g (t, s)`; Fubini exchanges the two integrals.
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ g p.swap) (Ι a.1 b.1 ×ˢ Ι a.2 b.2) :=
    ((hg.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  simp only [rectangleIntegral_def, h, intervalIntegral.integral_neg, Prod.fst_swap,
    Prod.snd_swap, Prod.swap_prod_mk]
  exact congrArg Neg.neg (intervalIntegral_intervalIntegral_swap (F := fun s t ↦ g (t, s)) hint)

/-- **The quarter turn.** For a continuous form `φ` and a `C¹` map `u` of the plane, the integral
over `(s, t) ↦ u(t, -s)` on the rectangle `[a.1, b.1] × [a.2, b.2]`, with corners `a` and `b`, is
the integral over `u` on its image `[a.2, b.2] × [-b.1, -a.1]`, with corners `(a.2, -b.1)` and
`(b.2, -a.1)`. The quarter turn `(s, t) ↦ (t, -s)` has Jacobian determinant `1`, so there is no
sign. -/
theorem rectangleIntegral_comp_quarterTurn {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (a b : ℝ × ℝ) :
    rectangleIntegral φ (fun z ↦ u (z.2, -z.1)) a b =
      rectangleIntegral φ u (a.2, -b.1) (b.2, -a.1) := by
  have hsw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ Prod.swap) :=
    hu.comp (contDiff_snd.prodMk contDiff_fst).contMDiff
  -- The quarter turn is the reflection of the first coordinate followed by the exchange.
  rw [show (fun z : ℝ × ℝ ↦ u (z.2, -z.1)) = (u ∘ Prod.swap) ∘ Prod.map Neg.neg id from rfl,
    rectangleIntegral_comp_prodMap_neg_id φ (hsw.mdifferentiable one_ne_zero),
    rectangleIntegral_comp_prod_swap hφ hu, Prod.swap_prod_mk, Prod.swap_prod_mk,
    ← rectangleIntegral_symm_snd]

end Continuous

end TauCeti
