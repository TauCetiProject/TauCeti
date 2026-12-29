/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Capped
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.HalfCylinder
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Integral
import TauCeti.Geometry.Symplectic.Manifold.Energy
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Rectangle
import TauCeti.Order.Monotone.Basic
import TauCeti.Topology.Constructions.SumProd

/-!
# The energy of Floer cylinders in a manifold and the action of their loops

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M` and `H : ℝ → M → ℝ` a
`C¹` time-dependent Hamiltonian. A Floer cylinder for `H` is a map `u : ℝ × ℝ → M`, `1`-periodic
in `t`, solving `∂_s u + J (∂_t u - X_{H_t}(u)) = 0`, with the convention `ι_{X_H} ω = dH`. It is
the inhomogeneous Floer equation for the **cylindrical perturbation** `K = H_t dt`, whose `ds`
component vanishes and whose `dt` component does not depend on `s`; the curvature of such a
perturbation vanishes (`TauCeti.SmoothTwoForm.hamiltonianCurvature_cylindrical`).

The energy identity for manifold targets
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity`) then says that the Floer
energy of a `C¹` map over `[a, b] × [0, 1]` is its symplectic area plus the Hamiltonian terms of
its two boundary loops `γ_a = u(a, ·)` and `γ_b = u(b, ·)`:

`E(u) = ∫ u^* ω + ∫₀¹ H(t, γ_b(t)) dt - ∫₀¹ H(t, γ_a(t)) dt`

(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cylindrical`). For a Floer
cylinder defined only on a band `(a, b) × ℝ`, with structures tamed by `ω`, the same identity
holds for the lower Lebesgue integral of the energy density over `[s₁, s₂] × [0, 1]` inside the
band (`TauCeti.SmoothTwoForm.IsNondegenerate.setLIntegral_Icc_prod_floerEnergyDensity_eq`). This
file rewrites the right-hand side as a difference of actions of the two loops, in five settings.

* For an arbitrary nondegenerate form, such as the symplectic form of a closed monotone
  manifold, and a `C¹` map `v` with `v (0, ·) = γ_b`, the energy is
  `A_H(γ_a, w # v) - A_H(γ_b, v)` for the action `A_H(γ, u) = ∫ u^* ω - ∫₀¹ H(t, γ(t)) dt` of
  `γ` measured against `u` (`TauCeti.cylinderAction`), where `w` is `u` on `[a, b] × ℝ` rescaled
  to `[0, 1] × ℝ`
  (`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub`). When `v`
  is a cap of `γ_b`, `w # v` is a cap of `γ_a`, and the energy is the drop of the capped action.
  For an `s`-dependent family `G_z` (see continuation cylinders below) the two actions are taken
  for the Hamiltonians `G(a, ·)` and `G(b, ·)` at the two ends and the integrated curvature is
  subtracted
  (`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral`).
* For an arbitrary form, such as the symplectic form of a closed symplectic manifold, the actions
  depend on caps. For a disc `D` bounding `γ_a`, the map `u` glued to `D` is a disc `D ⋆ u` bounding
  `γ_b`, and the energy is `A_H(γ_b, D ⋆ u) - A_H(γ_a, D)` for the capped action
  `A_H(γ, D) = ∫ D^* ω + ∫₀¹ H(t, γ(t)) dt` (`TauCeti.cappedLoopAction`)
  (`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub`). With
  reference discs `D_a` of `γ_a` and `D_b` of `γ_b` chosen independently, the energy is
  `A_H(γ_b, D_b) - A_H(γ_a, D_a) + ω(A)` for the sphere `A = D_a ⋆ u ⋆ D_b⁻¹`, the class of the
  cylinder relative to its reference discs
  (`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub_add`).
* For a weakly exact form (`TauCeti.IsWeaklyExact`, the area half of symplectic asphericity) and
  a `C²` cylinder whose loop `γ_b` bounds a cap, the energy is `A_H(γ_a) - A_H(γ_b)` for the
  action `A_H(γ) = ∫ v^* ω - ∫₀¹ H(t, γ(t)) dt` of contractible loops
  (`TauCeti.contractibleLoopAction`), the cap `v` running from `γ` to its centre
  (`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub`).
* For an exact form `ω = dα`, such as the form of a Liouville domain, no cap is needed: for every
  `C²` cylinder the energy is `A_H(γ_a) - A_H(γ_b)` for the action
  `A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt` of arbitrary loops
  (`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`).
  For an `s`-dependent perturbation `K = G_z dt` the energy is
  `A_{G(a, ·)}(γ_a) - A_{G(b, ·)}(γ_b)` minus the integral of the curvature `∂_s G` along `u`
  (`IsNondegenerate.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq`).
* For a form vanishing on tori (`TauCeti.VanishesOnTori`, the area half of symplectic
  atoroidality) and a smooth map `u` whose loop `γ_b` is joined to a reference loop `γ₀` by a
  smooth cylinder, the energy is `𝒜_H(γ_a) - 𝒜_H(γ_b)` for the action
  `𝒜_H(γ) = ∫ Γ^* ω - ∫₀¹ H(t, γ(t)) dt` relative to `γ₀`
  (`TauCeti.SmoothTwoForm.referenceAction`), the cylinder `Γ` running from `γ` to `γ₀`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_referenceAction_sub`).
  Choosing one reference loop in each free homotopy class, this is the energy identity on the
  whole free loop space, not only on contractible loops.

**Seamed strips.** The Floer theory of a symplectomorphism `f` replaces loops by `f`-seamed
paths, `γ 1 = f (γ 0)`, and Floer cylinders by strips through them, `u (s, 1) = f (u (s, 0))`.
The energy identity over `[a, b] × [0, 1]` needs no periodicity, so it applies to these strips
as it stands. For a form vanishing on `f`-seamed tori (`TauCeti.VanishesOnSeamedTori`) and a strip
whose path `γ_b` is joined to a reference path `γ₀` by a smooth `f`-seamed cylinder, the energy is
`𝒜_H(γ_a) - 𝒜_H(γ_b)` for the action of seamed paths relative to `γ₀`
(`TauCeti.SmoothTwoForm.seamedReferenceAction`,
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub`);
for an `s`-dependent family `G_z` the integral of `∂_s G` along `u` is subtracted
(`IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral`). The
action relative to a reference loop is the case `f = id`. As for loops, the action relative to
`γ₀` decreases along seamed Floer strips
(`TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction`), monotone
homotopies preserve this filtration
(`SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_of_monotone`), and
a seamed continuation strip from `H₀` to `H₁` shifts it by at most `∫₀¹ h` when `H₀ - H₁ ≤ h`
(`IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_continuationHomotopy`).

For a solution of the Floer equation and almost complex structures tamed by `ω`, the energy
density is nonnegative
(`TauCeti.SmoothTwoForm.IsNondegenerate.floerEnergyDensity_zero_left_nonneg`), so the capped
action decreases along a Floer cylinder when the caps are glued along it
(`TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction`), for a weakly exact
form the contractible action of the loops decreases
(`TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction`), and
for a form vanishing on tori so does the action relative to a reference loop
(`TauCeti.SmoothTwoForm.IsNondegenerate.referenceAction_le_referenceAction`). In the opposite
convention of `TauCeti.cappedLoopAction`, the capped action increases along a Floer cylinder when
the disc is transported along it
(`TauCeti.SmoothTwoForm.IsNondegenerate.cappedLoopAction_le_cappedLoopAction`).
This monotonicity underlies the action filtration of the Floer complex.

**Continuation cylinders.** For an `s`-dependent family of Hamiltonians `G_z`, `z = (s, t)`, the
perturbation `K = G_z dt` has curvature `∂_s G`, and the energy picks up the integral of
`-∂_s G` along `u`
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_zero_left`). For a weakly
exact form,

`E(u) = A_{G(a, ·)}(γ_a) - A_{G(b, ·)}(γ_b) - ∫∫ (∂_s G)(s, t, u(s, t))`

(`IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral`), so
along a solution the action at `s = b` is at most the action at `s = a` minus the integral of
`∂_s G`. Hence:

* **monotone homotopies preserve the action filtration**: if every `s ↦ G_{(s, t)}(x)` is
  monotone, the action decreases along the cylinder
  (`SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_of_monotone`);
* **general homotopies shift it by at most a Hofer-type bound**: for the continuation homotopy
  `G = H₀ + β(s) (H₁ - H₀)` (`TauCeti.Floer.continuationHomotopy`) and a cylinder over
  `[a, b] × [0, 1]` with `a ≤ 0` and `1 ≤ b`, if `H₀ - H₁ ≤ h` for an integrable `h` on `[0, 1]`,
  then `A_{H₁}(γ_b) ≤ A_{H₀}(γ_a) + ∫₀¹ h`, whatever the length of the cylinder
  (`IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_continuationHomotopy`).
  When `h(t) = sup_x (H₀ - H₁)(t, x)` is finite and integrable on `[0, 1]`, for instance on a
  compact manifold, this is the shift `∫₀¹ sup_x (H₀ - H₁) dt` of the filtration by continuation
  maps.

These are the manifold-target, capped-action versions of the estimates of
`TauCeti.Geometry.Symplectic.Floer.Continuation` for a symplectic vector space. The curvature
`∂_s G(z, u z)` along a `C¹` map is continuous, as a partial derivative of the `C¹` map
`(z, y) ↦ G z (u y)` on `ℝ² × ℝ²`, so no integrability hypothesis is needed. The existence,
compactness and counting of continuation cylinders are not treated here.

**The whole cylinder.** All of the above concern a rectangle `[a, b] × [0, 1]`. Letting
`a → -∞` and `b → ∞` gives the identity for a solution asymptotic to loops `x₀` at `s = -∞` and
`x₁` at `s = ∞`. Take a perturbation `K = K_s ds + K_t dt` equal to `H₀(t) dt` for `s ≤ -c` and
`H₁(t) dt` for `s ≥ c`, bounded for `t ∈ [0, 1]`, and a `C¹` map `u` along whose two edges the
`ds` components agree, `K_s(s, 1)(u(s, 1)) = K_s(s, 0)(u(s, 0))`, as for a loop of loops with
`K_s(s, 1) = K_s(s, 0)` or for a strip through `f`-seamed paths with `K_s(s, 1) ∘ f = K_s(s, 0)`.
On a rectangle reaching the two cylindrical ends the boundary terms are those of `H₀` and `H₁`
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_Icc_prod`). So if the area
and curvature densities of `u` are integrable over the strip `ℝ × [0, 1]`, a nonnegative energy
density, as for a solution of the Floer equation, is integrable there too, its integrals over the
rectangles being bounded
(`TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_univ_prod`). For `u` whose
energy, area and curvature densities are integrable over the strip,

`∫ E = ∫ u^*ω + ∫₀¹ H₁(t, x₁(t)) dt - ∫₀¹ H₀(t, x₀(t)) dt - ∫ R_K(u)`

(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_univ_prod`), as soon as the
loops `u(a i, ·)` and `u(b i, ·)` converge pointwise to `x₀` and `x₁` along some `a i → -∞` and
`b i → ∞`, for instance along sequences. For a Floer cylinder, `K = H_t dt`, the curvature term
vanishes and no condition relates `u(s, 1)` to `u(s, 0)`
(`IsNondegenerate.integral_floerEnergyDensity_cylindrical_univ_prod`), and nonnegativity of the
energy gives `∫₀¹ H(t, x₀(t)) dt ≤ ∫ u^*ω + ∫₀¹ H(t, x₁(t)) dt`
(`IsNondegenerate.intervalIntegral_le_integral_add_intervalIntegral_of_cylindrical`): the capped
action increases from the negative to the positive asymptotic orbit, with the cap glued along
the whole cylinder.

## Main results

* `TauCeti.Floer.neg_setIntegral_fderiv_le_setIntegral`: the integrated curvature of a homotopy
  along a map is bounded below by `-∫_a^b c` for `-∂_s G ≤ c(s)`.
* `TauCeti.Floer.neg_setIntegral_fderiv_linearHomotopy_le`: the integrated curvature of a linear
  homotopy with a monotone profile along a map is bounded below by `-(β(b) - β(a)) ∫₀¹ B` for
  `H₀ - H₁ ≤ B`.
* `TauCeti.Floer.neg_setIntegral_fderiv_linearHomotopy_le_integral`: the same bound is `∫₀¹ B` for
  a profile which is `0` for `s ≤ a` and `1` for `s ≥ b`.
* `TauCeti.Floer.setIntegral_abs_fderiv_linearHomotopy_le`,
  `TauCeti.Floer.neg_setIntegral_fderiv_linearHomotopy_le_of_abs_le`: for any `C¹` profile and
  `|H₁ - H₀| ≤ B`, the integrated curvature of a linear homotopy is at most `(∫_a^b |β'|) ∫₀¹ B`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_zero_left`: the energy of a
  map over `[a, b] × [0, 1]` for a perturbation `K = G_z dt`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cylindrical`: the energy of a
  map over `[a, b] × [0, 1]` for a cylindrical perturbation.
* `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_Icc_prod`: the energy of a
  map over a rectangle reaching the cylindrical ends of the perturbation.
* `TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_univ_prod`: a nonnegative
  energy density is integrable over the whole cylinder once the area and curvature densities are.
* `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_univ_prod`: the energy of a
  map over the whole cylinder, with the Hamiltonian terms at its asymptotic loops.
* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub`: the energy
  of a cylinder is the drop of the capped action, for any nondegenerate form.
* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral`:
  the same for a perturbation `K = G_z dt`, corrected by the curvature.
* `TauCeti.SmoothTwoForm.IsNondegenerate.cylinderAction_le_cylinderAction`: the capped action
  decreases along Floer cylinders.
* `IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral`,
  `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub`: for a
  weakly exact form, the energy of a cylinder is the drop of the contractible action, corrected by
  the curvature for an `s`-dependent perturbation.
* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub`: the energy
  of a cylinder is the increase of the capped action, with the disc transported along it.
* `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub_add`: the
  energy of a cylinder with reference discs at both ends.
* `IsNondegenerate.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`: for
  an exact form, the energy of a cylinder is the drop of the action of its loops, corrected by the
  curvature for an `s`-dependent perturbation.
* `TauCeti.SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction`: the
  contractible action decreases along Floer cylinders.
* `TauCeti.SmoothTwoForm.IsNondegenerate.cappedLoopAction_le_cappedLoopAction`: the capped action
  increases along Floer cylinders.
* `IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub`:
  for a form vanishing on `f`-seamed tori, the energy of a strip through `f`-seamed paths is the
  drop of the action relative to a reference path, corrected by the curvature for an
  `s`-dependent perturbation.
* `SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_sub_integral`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction`,
  `SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_of_monotone`: the
  action relative to a reference path along seamed Floer strips, and its monotone case.
* `IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_linearHomotopy`,
  `IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_continuationHomotopy`:
  the action shift along seamed strips of a linear homotopy and of the continuation homotopy.
* `TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_referenceAction_sub`: for a
  form vanishing on tori, the energy of a cylinder is the drop of the action relative to a
  reference loop.
* `TauCeti.SmoothTwoForm.IsNondegenerate.referenceAction_le_referenceAction`: the action relative
  to a reference loop decreases along Floer cylinders.
* `SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_sub_integral`,
  `SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_of_monotone`: the
  action estimate along a Floer cylinder for an `s`-dependent perturbation, and its monotone case.
* `IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_linearHomotopy`,
  `IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_continuationHomotopy`:
  the action shift along cylinders of a linear homotopy and of the continuation homotopy.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the energy identity for Floer cylinders, with the sign
  conventions used here).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 8.1 and the chapter on Floer homology.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the energy of Floer cylinders between capped
  orbits.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.2 and Corollaries 3.24 and 3.25.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on the action and energy of strips through paths seamed by a symplectomorphism.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1.
-/

public noncomputable section

open Set MeasureTheory Function Real
open scoped Manifold Interval

namespace TauCeti.Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- The cylindrical family `(s, t) ↦ H_t` of a `Cⁿ` time-dependent Hamiltonian on a manifold,
independent of `s`, is a `Cⁿ` family of Hamiltonians. -/
theorem contMDiff_uncurry_comp_snd {n : ℕ∞} {H : ℝ → M → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry H)) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry fun w : ℝ × ℝ ↦ H w.2) :=
  hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The linear homotopy `H₀ + β(s) (H₁ - H₀)` of two `Cⁿ` time-dependent Hamiltonians on a manifold
with a `Cⁿ` profile `β` is a `Cⁿ` family of Hamiltonians. -/
theorem contMDiff_uncurry_linearHomotopy {n : ℕ∞} {H₀ H₁ : ℝ → M → ℝ} {β : ℝ → ℝ}
    (hβ : ContDiff ℝ n β) (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry H₁)) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry (linearHomotopy β H₀ H₁)) := by
  have hs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n fun p : (ℝ × ℝ) × M ↦ β p.1.1 :=
    (hβ.comp contDiff_fst).contMDiff.comp contMDiff_fst
  exact ((contMDiff_uncurry_comp_snd hH₀).add (hs.smul ((contMDiff_uncurry_comp_snd hH₁).sub
    (contMDiff_uncurry_comp_snd hH₀)))).congr fun p ↦ linearHomotopy_def β p.1 p.2

/-- The continuation homotopy `H₀ + β(s) (H₁ - H₀)` of two `Cⁿ` time-dependent Hamiltonians on a
manifold is a `Cⁿ` family of Hamiltonians. -/
theorem contMDiff_uncurry_continuationHomotopy {n : ℕ∞} {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry H₁)) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry (continuationHomotopy H₀ H₁)) := by
  rw [continuationHomotopy_eq_linearHomotopy]
  exact contMDiff_uncurry_linearHomotopy smoothTransition.contDiff hH₀ hH₁

/-- The reparametrization `(s, t) ↦ K_{(β(s), t)}` of a `Cⁿ` family of Hamiltonians on a manifold by
a `Cⁿ` function `β` is a `Cⁿ` family of Hamiltonians. -/
theorem contMDiff_uncurry_reparam {n : ℕ∞} {K : ℝ × ℝ → M → ℝ} {β : ℝ → ℝ}
    (hβ : ContDiff ℝ n β) (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry K)) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry fun w : ℝ × ℝ ↦ K (β w.1, w.2)) :=
  hK.comp ((((hβ.comp contDiff_fst).prodMk contDiff_snd).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd)

/-- **The integrated curvature of a homotopy along a map.** Let `G_z`, `z = (s, t)`, be a `C¹`
family of Hamiltonians on a manifold and `u` a `C¹` map. If `-∂_s G(s, t, u(s, t)) ≤ c(s)` on
`[a, b] × [0, 1]` for a function `c` integrable on `[a, b]`, then minus the integral of the
curvature `∂_s G` along `u` over the rectangle is at most `∫_a^b c`. -/
theorem neg_setIntegral_fderiv_le_setIntegral {G : ℝ × ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ} {c : ℝ → ℝ} (hc : IntegrableOn c (Icc a b))
    (hGc : ∀ z ∈ Icc a b ×ˢ Icc 0 1, -deriv (fun s ↦ G (s, z.2) (u z)) z.1 ≤ c z.1) :
    -∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal ≤
      ∫ s in Icc a b, c s := by
  have hcurv : Continuous fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal :=
    (continuous_fderiv_of_contMDiff hu hG).clm_apply continuous_const
  -- On the rectangle, the restricted Lebesgue measure is the product of the restrictions.
  have hci : IntegrableOn (fun z : ℝ × ℝ ↦ c z.1) (Icc a b ×ˢ Icc 0 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.comp_fst hc _
  have hle : ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1,
      -fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal ≤ ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, c z.1 :=
    setIntegral_mono_on hcurv.neg.integrableOn_Icc_prod_Icc hci
      (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ by
        have hd : ContDiff ℝ 1 fun w ↦ G w (u z) :=
          contMDiff_iff_contDiff.mp (hG.comp (contMDiff_id.prodMk contMDiff_const))
        rw [stdComplexLineReal_eq,
          fderiv_apply_mk_one_zero (hd.differentiable one_ne_zero z)]
        exact hGc z hz
  have hrhs : ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, c z.1 = ∫ s in Icc a b, c s := by
    simpa using setIntegral_Icc_prod_comp_fst c zero_le_one
  rwa [integral_neg, hrhs] at hle

/-- The `s`-derivative of the linear homotopy `H₀ + β(s) (H₁ - H₀)` of two `C¹` time-dependent
Hamiltonians on a manifold, at a point `x` of the target, is `β'(s) (H₁ - H₀)(t, x)`. -/
private theorem fderiv_linearHomotopy_stdComplexLineReal_of_contMDiff {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (β : ℝ → ℝ) (z : ℝ × ℝ) (x : M) :
    fderiv ℝ (fun w ↦ linearHomotopy β H₀ H₁ w x) z stdComplexLineReal =
      deriv β z.1 * (H₁ z.2 x - H₀ z.2 x) := by
  have hd {K : ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) :
      DifferentiableAt ℝ (fun t ↦ K t x) z.2 :=
    (contMDiff_iff_contDiff.mp (hK.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
      one_ne_zero z.2
  exact fderiv_linearHomotopy_stdComplexLineReal (hd hH₀) (hd hH₁)

/-- **The integrated curvature of a linear homotopy along a map.** Let `H₀` and `H₁` be `C¹`
time-dependent Hamiltonians on a manifold, `β` a monotone `C¹` profile and `u` a continuous map.
If `H₀ - H₁ ≤ B` along `u` on `[a, b] × [0, 1]` for a function `B` integrable on `[0, 1]`, then
minus the integral of the `s`-derivative `∂_s H(u) = β'(s) (H₁ - H₀)(t, u)` of the linear homotopy
`H = H₀ + β(s) (H₁ - H₀)` over the rectangle is at most `(β(b) - β(a)) ∫₀¹ B`. -/
theorem neg_setIntegral_fderiv_linearHomotopy_le {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) {u : ℝ × ℝ → M} (hu : Continuous u) {a b : ℝ} (hab : a ≤ b)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    -∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ linearHomotopy β H₀ H₁ w (u z)) z
        stdComplexLineReal ≤
      (β b - β a) * ∫ t in Icc 0 1, B t := by
  simp only [fun z : ℝ × ℝ ↦
    fderiv_linearHomotopy_stdComplexLineReal_of_contMDiff hH₀ hH₁ β z (u z)]
  have hp : Continuous fun z : ℝ × ℝ ↦ (z.2, u z) := continuous_snd.prodMk hu
  have hle := neg_mul_setIntegral_le_setIntegral_deriv_mul
    (f := fun z ↦ H₁ z.2 (u z) - H₀ z.2 (u z)) hβ hβm hab
    ((hH₁.continuous.comp hp).sub (hH₀.continuous.comp hp)).continuousOn hB
    fun z hz ↦ by linarith [hHB z hz]
  linarith

/-- **The integrated curvature of a linear homotopy from `H₀` to `H₁`.** Under the hypotheses of
`TauCeti.Floer.neg_setIntegral_fderiv_linearHomotopy_le`, if the profile `β` is `0` for `s ≤ a` and
`1` for `s ≥ b`, so that the homotopy runs from `H₀` to `H₁` over `[a, b]`, then minus the
integral of `∂_s H(u)` over `[a, b] × [0, 1]` is at most `∫₀¹ B`. -/
theorem neg_setIntegral_fderiv_linearHomotopy_le_integral {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) {a b : ℝ} (hβ₀ : ∀ s ≤ a, β s = 0) (hβ₁ : ∀ s ≥ b, β s = 1)
    {u : ℝ × ℝ → M} (hu : Continuous u) {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    -∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ linearHomotopy β H₀ H₁ w (u z)) z
        stdComplexLineReal ≤
      ∫ t in Icc 0 1, B t := by
  have h := neg_setIntegral_fderiv_linearHomotopy_le hH₀ hH₁ hβ hβm hu
    (le_of_forall_le_eq_of_forall_ge_eq hβ₀ hβ₁ zero_ne_one) hB hHB
  rwa [hβ₀ a le_rfl, hβ₁ b le_rfl, sub_zero, one_mul] at h

/-- **The integrated curvature of a linear homotopy with any profile.** Let `H₀` and `H₁` be `C¹`
time-dependent Hamiltonians on a manifold, `β` a `C¹` profile and `u` a continuous map. If
`|H₁ - H₀| ≤ B` along `u` on `[a, b] × [0, 1]` for a function `B` integrable on `[0, 1]`, then the
integral of `|∂_s H(u)| = |β'(s) (H₁ - H₀)(t, u)|` over the rectangle, for the linear homotopy
`H = H₀ + β(s) (H₁ - H₀)`, is at most `(∫_a^b |β'|) ∫₀¹ B`. Unlike
`TauCeti.Floer.neg_setIntegral_fderiv_linearHomotopy_le`, the profile need not be monotone: its
total variation over `[a, b]` takes the place of its increment. -/
theorem setIntegral_abs_fderiv_linearHomotopy_le {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {u : ℝ × ℝ → M} (hu : Continuous u) {a b : ℝ} {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, |H₁ z.2 (u z) - H₀ z.2 (u z)| ≤ B z.2) :
    ∫ z in Icc a b ×ˢ Icc 0 1,
        |fderiv ℝ (fun w ↦ linearHomotopy β H₀ H₁ w (u z)) z stdComplexLineReal| ≤
      (∫ s in Icc a b, |deriv β s|) * ∫ t in Icc 0 1, B t := by
  simp only [fun z : ℝ × ℝ ↦
    fderiv_linearHomotopy_stdComplexLineReal_of_contMDiff hH₀ hH₁ β z (u z)]
  have hp : Continuous fun z : ℝ × ℝ ↦ (z.2, u z) := continuous_snd.prodMk hu
  exact setIntegral_abs_mul_le (hβ.continuous_deriv le_rfl).continuousOn
    ((hH₁.continuous.comp hp).sub (hH₀.continuous.comp hp)).continuousOn hB hHB

/-- **The integrated curvature of a linear homotopy with any profile, signed.** Under the
hypotheses of `TauCeti.Floer.setIntegral_abs_fderiv_linearHomotopy_le`, minus the integral of
`∂_s H(u)` over `[a, b] × [0, 1]` is at most `(∫_a^b |β'|) ∫₀¹ B`: the curvature term of the
energy identity of a linear homotopy is bounded by the total variation of its profile. -/
theorem neg_setIntegral_fderiv_linearHomotopy_le_of_abs_le {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    {u : ℝ × ℝ → M} (hu : Continuous u) {a b : ℝ} {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, |H₁ z.2 (u z) - H₀ z.2 (u z)| ≤ B z.2) :
    -∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ linearHomotopy β H₀ H₁ w (u z)) z
        stdComplexLineReal ≤
      (∫ s in Icc a b, |deriv β s|) * ∫ t in Icc 0 1, B t := by
  refine (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans ?_)
  exact setIntegral_abs_fderiv_linearHomotopy_le hH₀ hH₁ hβ hu hB hHB

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M]

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {G : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}
  {f : M → M}

/-! ### The energy identity for perturbations without `ds` component -/

section Energy

variable [FiniteDimensional ℝ E]

/-- **The energy identity for a perturbation without `ds` component.** Let `G_z`, `z = (s, t)`, be
a `C¹` family of Hamiltonians and `u` a `C¹` map, for a nondegenerate two-form on a
finite-dimensional manifold. For the perturbation `K = G_z dt`, the Floer energy of `u` over
`[a, b] × [0, 1]` is its symplectic area over the rectangle, plus the Hamiltonian term of the loop
at `s = b` for `G(b, ·)`, minus that of the loop at `s = a` for `G(a, ·)`, minus the integral of the
curvature `∂_s G` along `u`. Neither periodicity of `u` in `t` nor closedness of the form is
needed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_zero_left (hω : ω.IsNondegenerate)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      rectangleIntegral ω.val u (a, 0) (b, 1) + (∫ t in 0..1, G (b, t) (u (b, t))) -
        (∫ t in 0..1, G (a, t) (u (a, t))) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have hR : Icc a b ×ˢ Icc (0 : ℝ) 1 = Icc (a, 0) (b, 1) := Icc_prod_Icc _ _ _ _
  have hab' : ((a, 0) : ℝ × ℝ) ≤ (b, 1) := Prod.mk_le_mk.2 ⟨hab, zero_le_one⟩
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  -- The symplectic area density is the integrand of the rectangle integral.
  let area : ℝ × ℝ → ℝ := fun z ↦ SmoothBundleForm.eval₂ ω (u z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag)
  have harea_cont : Continuous area := continuous_eval₂_mfderiv ω hu
  -- The derivative term `d(K(u))` is continuous, since `K_t(u)` is `C¹`.
  have hf : ContDiff ℝ 1 fun w ↦ G w (u w) :=
    contMDiff_iff_contDiff.mp (hG.comp (contMDiff_id.prodMk hu))
  have hdK : Continuous fun z ↦ fderiv ℝ (fun w ↦ G w (u w)) z stdComplexLineReal :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcurv : Continuous fun z ↦ fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal :=
    (continuous_fderiv_of_contMDiff hu hG).clm_apply continuous_const
  -- Pointwise, the energy density is the area density plus `d(K(u))` minus the curvature.
  have hpt (z : ℝ × ℝ) : ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      area z + fderiv ℝ (fun w ↦ G w (u w)) z stdComplexLineReal -
        fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
    rw [hω.floerEnergyDensity_eq ((hu z).mdifferentiableAt one_ne_zero)
      (contMDiffAt_const.mdifferentiableAt one_ne_zero)
      ((hG _).mdifferentiableAt one_ne_zero), hamiltonianCurvature_zero_left]
    simp [area]
  have hE : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) G u) :=
    ((harea_cont.add hdK).sub hcurv).congr fun z ↦ (hpt z).symm
  have h := hω.integral_floerEnergyDensity (Ks := fun _ _ ↦ 0) (Kt := G) isOpen_univ
    hu.contMDiffOn contMDiffOn_const hG.contMDiffOn hab' (subset_univ _)
    (hE.continuousOn.integrableOn_compact isCompact_Icc)
    (by simpa only [hamiltonianCurvature_zero_left] using
      hcurv.continuousOn.integrableOn_compact isCompact_Icc)
  simp only [hamiltonianCurvature_zero_left, intervalIntegral.integral_zero] at h
  rw [hR, h, ← hω₀.setIntegral_eq_rectangleIntegral hu hab']
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]
  ring

/-- **The energy identity for a cylindrical perturbation.** Let `H` be a `C¹` time-dependent
Hamiltonian and `u` a `C¹` map, for a nondegenerate two-form on a finite-dimensional manifold.
For the cylindrical perturbation `K = H_t dt`, the Floer energy of `u` over `[a, b] × [0, 1]` is
its symplectic area over the rectangle, plus the Hamiltonian term of the loop at `s = b`, minus
that of the loop at `s = a`. Neither periodicity of `u` in `t` nor closedness of the form is
needed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_cylindrical (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      rectangleIntegral ω.val u (a, 0) (b, 1) + (∫ t in 0..1, H t (u (b, t))) -
        ∫ t in 0..1, H t (u (a, t)) := by
  rw [hω.integral_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH) hu hab]
  simp [fderiv_cylindrical_apply_stdComplexLineReal]

/-- **The energy identity for a Floer cylinder on a band.** For a `C¹` solution `u` of the Floer
equation on a band `(a, b) × ℝ`, of period one in `t`, for structures tamed by `ω`, the energy over
`[s₁, s₂] × [0, 1]`, for `a < s₁ ≤ s₂ < b`, is the area `∫ u^* ω` plus the Hamiltonian term of the
loop at `s₂` minus that of the loop at `s₁`. -/
theorem IsNondegenerate.setLIntegral_Icc_prod_floerEnergyDensity_eq (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {a b s₁ s₂ : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (Ioo a b ×ˢ univ))
    (hper : ∀ s ∈ Ioo a b, Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hs₁ : a < s₁) (hs₂ : s₂ < b) (hs : s₁ ≤ s₂) :
    ∫⁻ z in Icc s₁ s₂ ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (rectangleIntegral ω.val u (s₁, 0) (s₂, 1) +
        ((∫ t in 0..1, H t (u (s₂, t))) - ∫ t in 0..1, H t (u (s₁, t)))) := by
  -- Extend `u` to the whole cylinder from a slightly larger band.
  obtain ⟨m, ham, hm⟩ := exists_between hs₁
  obtain ⟨m', hm', hmb⟩ := exists_between hs₂
  obtain ⟨u', hu', -, heq⟩ := exists_contMDiff_periodic_eq_of_contMDiffOn_Ioo_prod (n := 1) ham hmb
    hu hper
  have hdens : ∀ z ∈ Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u' z := fun z hz ↦
    ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (eventuallyEq_nhds_of_forall_mem_Ioo_fst
      (fun w hw ↦ (heq w (Ioo_subset_Icc_self hw)).symm) ⟨hm.trans_le hz.1.1, hz.1.2.trans_lt hm'⟩)
  have hnonneg : ∀ z ∈ Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1,
      0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u' z := fun z hz ↦ by
    rw [← hdens z hz]
    exact floerEnergyDensity_nonneg hω (hJt _ _)
      (hfl z ⟨⟨hs₁.trans_le hz.1.1, hz.1.2.trans_lt hs₂⟩, mem_univ _⟩)
  have hmeas : MeasurableSet (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hloop {s : ℝ} (h : s ∈ Icc s₁ s₂) (t : ℝ) : u' (s, t) = u (s, t) :=
    heq (s, t) ⟨hm.le.trans h.1, h.2.trans hm'.le⟩
  rw [setLIntegral_congr_fun hmeas fun z hz ↦ congrArg ENNReal.ofReal (hdens z hz),
    ← ofReal_integral_eq_lintegral_ofReal
      ((hω.continuous_floerEnergyDensity_zero_left (Floer.contMDiff_uncurry_comp_snd hH)
        hu').continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
      (ae_restrict_of_forall_mem hmeas hnonneg),
    hω.integral_floerEnergyDensity_cylindrical hH hu' hs,
    rectangleIntegral_congr (v := u) fun z hz ↦ hloop (uIcc_of_le hs ▸ hz.1) z.2]
  simp only [hloop (left_mem_Icc.2 hs), hloop (right_mem_Icc.2 hs), add_sub_assoc]

/-- **The energy of a Floer cylinder for a perturbation without `ds` component, with caps.** Let
`G_z`, `z = (s, t)`, be a `C¹` family of Hamiltonians on a finite-dimensional manifold with a
nondegenerate two-form, `u` a `C¹` map, and `v` an arbitrary `C¹` map with `v (0, ·) = γ_b`, where
`γ_b = u(b, ·)`. Rescaling `[a, b]` to `[0, 1]` makes `u` a map `w` from `γ_a = u(a, ·)` to `γ_b`,
glued to `v` as `w # v` (`TauCeti.rectangleTrans`). For the perturbation `K = G_z dt` the Floer
energy of `u` over `[a, b] × [0, 1]` is `A_{G(a, ·)}(γ_a, w # v) - A_{G(b, ·)}(γ_b, v)` minus the
integral of the curvature `∂_s G` along `u`, for the action `TauCeti.cylinderAction` of a loop
measured against a map, the two actions being taken for the Hamiltonians at the two ends. When `v`
is a cap of `γ_b`, `w # v` is a cap of `γ_a`. Neither weak exactness nor closedness of `ω` is
needed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral
    (hω : ω.IsNondegenerate) (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      cylinderAction ω.val (fun t ↦ G (a, t))
          (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) -
        cylinderAction ω.val (fun t ↦ G (b, t)) v -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  -- Rescale `[a, b]` to `[0, 1]` to view `u` as a cylinder from `γ_a` to `γ_b`.
  have hw := hu.comp (contMDiff_prodMap_affine (n := 1) a b)
  rw [hω.integral_floerEnergyDensity_zero_left hG hu hab,
    cylinderAction_rectangleTrans hω₀ _ hw hv fun t ↦ by simp [hv₀],
    cylinderAction_def, cylinderAction_def,
    rectangleIntegral_comp_prodMap_affine hω₀ hu a b 0 1]
  simp only [Function.comp_apply, Prod.map_apply, id_eq, mul_zero, add_zero, hv₀]
  ring

/-- **The energy of a Floer cylinder is the drop of the capped action.** Let `ω` be a
nondegenerate two-form on a finite-dimensional manifold, `H` a `C¹` time-dependent Hamiltonian
and `u` a `C¹` map. Let `v` be an arbitrary `C¹` map with `v (0, ·) = γ_b`, where
`γ_b = u(b, ·)`. Rescaling `[a, b]` to `[0, 1]` makes `u` a map `w` from `γ_a = u(a, ·)` to
`γ_b`, which is glued to `v` as `w # v` (`TauCeti.rectangleTrans`). The Floer energy of `u` over
`[a, b] × [0, 1]` for the cylindrical perturbation `K = H_t dt` is
`A_H(γ_a, w # v) - A_H(γ_b, v)`, for the action `TauCeti.cylinderAction` of a loop measured
against a map. When `v` is a cap of `γ_b`, `w # v` is a cap of `γ_a`, and this is the energy
identity for capped loops: the energy is the drop of the capped action. Neither weak exactness nor
closedness of `ω` is needed, and neither `u` nor `v` needs to be periodic. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      cylinderAction ω.val H (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) -
        cylinderAction ω.val H v := by
  rw [hω.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral
    (Floer.contMDiff_uncurry_comp_snd hH) hu hab hv hv₀]
  simp [fderiv_cylindrical_apply_stdComplexLineReal]

/-- **The energy of a Floer cylinder for an `s`-dependent perturbation.** Let `ω` be a
nondegenerate weakly exact two-form on a finite-dimensional manifold, `G_z`, `z = (s, t)`, a `C¹`
family of Hamiltonians, and `u` a `C²` map, `1`-periodic in its second coordinate. If the loop
`γ_b = u(b, ·)` bounds a cap, the Floer energy of `u` over `[a, b] × [0, 1]` for the perturbation
`K = G_z dt` is `A_{G(a, ·)}(γ_a) - A_{G(b, ·)}(γ_b)` minus the integral of `∂_s G` along `u`,
where `γ_a = u(a, ·)` and `A` is the action `TauCeti.contractibleLoopAction` of contractible
loops. The loop `γ_a` is capped by gluing `u` to the cap of `γ_b`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      contractibleLoopAction ω.val (fun t ↦ G (a, t)) (fun t ↦ u (a, t)) -
        contractibleLoopAction ω.val (fun t ↦ G (b, t)) (fun t ↦ u (b, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  -- Rescale `[a, b]` to `[0, 1]` to view `u` as a cylinder from `γ_a` to `γ_b`.
  let σ : ℝ → ℝ := fun s ↦ a + (b - a) * s
  have hσ (s : ℝ) : HasDerivAt σ (b - a) s := by
    have h := ((hasDerivAt_id s).const_mul (b - a)).const_add a
    rwa [mul_one] at h
  have hw : IsLoopCylinder I (u ∘ Prod.map σ id) (fun t ↦ u (a, t)) fun t ↦ u (b, t) :=
    { contMDiff := hu.comp
        (((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMap contDiff_id).contMDiff)
      apply_add_one := fun z ↦ hper (σ z.1, z.2)
      apply_zero := fun t ↦ by simp [σ]
      apply_one := fun t ↦ by simp [σ] }
  have hrect : rectangleIntegral ω.val (u ∘ Prod.map σ id) (0, 0) (1, 1) =
      rectangleIntegral ω.val u (a, 0) (b, 1) := by
    rw [rectangleIntegral_comp_prodMap hω₀ (hu.of_le one_le_two) (fun s _ ↦ hσ s)
      continuousOn_const]
    simp [σ]
  rw [hω.integral_floerEnergyDensity_zero_left hG (hu.of_le one_le_two) hab,
    contractibleLoopAction_def, contractibleLoopAction_def,
    hωe.capArea_eq_rectangleIntegral_add hω₀ hw hv, hrect]
  ring

/-- **The energy of a Floer cylinder is the increase of the capped action.** Let `ω` be a
nondegenerate two-form on a finite-dimensional manifold, `H` a `C¹` time-dependent Hamiltonian,
and `u` a `C²` map, `1`-periodic in its second coordinate. Let `D` be a disc bounding the loop
`γ_a = u(a, ·)`. Gluing to `D` the cylinder swept by `u` from `γ_a` to `γ_b = u(b, ·)` gives a disc
`D ⋆ u` bounding `γ_b`, and the Floer energy of `u` over `[a, b] × [0, 1]` for the cylindrical
perturbation `K = H_t dt` is `A_H(γ_b, D ⋆ u) - A_H(γ_a, D)`, for the capped action
`TauCeti.cappedLoopAction`. No exactness of `ω` is assumed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ}
    (hab : a ≤ b) {D : ℝ × ℝ → M} {x : M}
    (hD : IsLoopCylinder I D (fun _ ↦ x) fun t ↦ u (a, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      cappedLoopAction ω.val H (fun t ↦ u (b, t))
          (rectangleTrans D (u ∘ Prod.map (fun σ ↦ a + (b - a) * σ) id)) -
        cappedLoopAction ω.val H (fun t ↦ u (a, t)) D := by
  rw [hω.integral_floerEnergyDensity_cylindrical hH (hu.of_le one_le_two) hab,
    cappedLoopAction_rectangleTrans_sub_cappedLoopAction (ω.isSmoothForm.of_le (by simp)) H hD
      (isLoopCylinder_comp_prodMap hu hper a b),
    rectangleIntegral_comp_prodMap_affine (ω.isSmoothForm.of_le (by simp)) (hu.of_le one_le_two) a b
      0 1]

/-- **The energy of a Floer cylinder between reference discs.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub`, let
`D_a` and `D_b` be discs bounding the loops `γ_a = u(a, ·)` and `γ_b = u(b, ·)`, chosen
independently. Gluing `D_a`, the cylinder swept by `u`, and `D_b` run backwards gives a sphere
`A = D_a ⋆ u ⋆ D_b⁻¹` (`TauCeti.IsLoopCylinder.trans`, `TauCeti.IsLoopCylinder.symm`), the class
of the cylinder relative to the reference discs, and the Floer energy of `u` over
`[a, b] × [0, 1]` is `A_H(γ_b, D_b) - A_H(γ_a, D_a) + ω(A)`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub_add
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ}
    (hab : a ≤ b) {Da Db : ℝ × ℝ → M} {xa xb : M}
    (hDa : IsLoopCylinder I Da (fun _ ↦ xa) fun t ↦ u (a, t))
    (hDb : IsLoopCylinder I Db (fun _ ↦ xb) fun t ↦ u (b, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      cappedLoopAction ω.val H (fun t ↦ u (b, t)) Db -
          cappedLoopAction ω.val H (fun t ↦ u (a, t)) Da +
        rectangleIntegral ω.val
          (rectangleTrans (rectangleTrans Da (u ∘ Prod.map (fun σ ↦ a + (b - a) * σ) id))
            (Db ∘ Prod.map (fun s ↦ 1 - s) id)) (0, 0) (1, 1) := by
  rw [hω.integral_floerEnergyDensity_eq_cappedLoopAction_sub hH hu hper hab hDa,
    ← cappedLoopAction_sub_cappedLoopAction (ω.isSmoothForm.of_le (by simp)) H hDb
      (hDa.trans (isLoopCylinder_comp_prodMap hu hper a b))]
  ring

/-- **The capped action increases along Floer cylinders.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub`, if
`u` solves the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[a, b] × [0, 1]` for almost
complex structures `J z` on `T_{u z} M` tamed by `ω`, then the capped action of `(γ_a, D)` is at
most that of `γ_b` capped by the transported disc `D ⋆ u`. -/
theorem IsNondegenerate.cappedLoopAction_le_cappedLoopAction (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {D : ℝ × ℝ → M} {x : M}
    (hD : IsLoopCylinder I D (fun _ ↦ x) fun t ↦ u (a, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    cappedLoopAction ω.val H (fun t ↦ u (a, t)) D ≤
      cappedLoopAction ω.val H (fun t ↦ u (b, t))
        (rectangleTrans D (u ∘ Prod.map (fun σ ↦ a + (b - a) * σ) id)) := by
  have h := hω.integral_floerEnergyDensity_eq_cappedLoopAction_sub hH hu hper hab hD
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJ z hz)
      (hfloer z hz)
  linarith

/-- **The energy of a Floer cylinder is the drop of the contractible action.** Let `ω` be a
nondegenerate weakly exact two-form on a finite-dimensional manifold, `H` a `C¹` time-dependent
Hamiltonian, and `u` a `C²` map, `1`-periodic in its second coordinate. If the loop
`γ_b = u(b, ·)` bounds a cap, the Floer energy of `u` over `[a, b] × [0, 1]` for the cylindrical
perturbation `K = H_t dt` is `A_H(γ_a) - A_H(γ_b)`, where `γ_a = u(a, ·)` and `A_H` is the action
`TauCeti.contractibleLoopAction` of contractible loops. The loop `γ_a` is capped by gluing `u` to
the cap of `γ_b`, so both actions are computed with genuine caps. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      contractibleLoopAction ω.val H (fun t ↦ u (a, t)) -
        contractibleLoopAction ω.val H (fun t ↦ u (b, t)) := by
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  obtain ⟨x, hv'⟩ := isCap_iff.1 hv
  rw [hω.integral_floerEnergyDensity_eq_cylinderAction_sub hH (hu.of_le one_le_two) hab
      (hv'.contMDiff.of_le one_le_two) hv'.apply_zero,
    hωe.contractibleLoopAction_eq hω₀ H ((isLoopCylinder_comp_prodMap hu hper a b).trans hv').isCap,
    hωe.contractibleLoopAction_eq hω₀ H hv'.isCap]

/-- **The capped action decreases along Floer cylinders.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub`, if
`u` solves the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[a, b] × [0, 1]` for
almost complex structures `J z` on `T_{u z} M` tamed by `ω`, then the action of the loop at
`s = b` measured against the arbitrary `C¹` map `v` is at most the action of the loop at `s = a`
measured against the glued map. When `v` is a cap of the loop at `s = b`, the glued map is a cap
of the loop at `s = a`, and this says that the capped action decreases. -/
theorem IsNondegenerate.cylinderAction_le_cylinderAction
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hv₀ : ∀ t, v (0, t) = u (b, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    cylinderAction ω.val H v ≤
      cylinderAction ω.val H (rectangleTrans (u ∘ Prod.map (fun s ↦ a + (b - a) * s) id) v) := by
  have h := hω.integral_floerEnergyDensity_eq_cylinderAction_sub hH hu hab hv hv₀
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJ z hz)
      (hfloer z hz)
  linarith

/-- **The energy of a continuation cylinder for an exact form.** Let `ω = dα` be a nondegenerate
exact two-form on a finite-dimensional manifold, `G_z`, `z = (s, t)`, a `C¹` family of
Hamiltonians, and `u` a `C²` map, `1`-periodic in its second coordinate. With the action
`A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt` of an arbitrary loop, the Floer energy of `u` over
`[a, b] × [0, 1]` for the perturbation `K = G_z dt` is
`A_{G(a, ·)}(γ_a) - A_{G(b, ·)}(γ_b)` minus the integral of the curvature `∂_s G` along `u`, for the
loops `γ_a = u(a, ·)` and `γ_b = u(b, ·)`. No cap of the loops is needed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) {α : SmoothForm I M ℝ 1} (hα : mextDeriv α.val = ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      (-pathIntegral α.val (fun t ↦ u (a, t)) 0 1 - ∫ t in 0..1, G (a, t) (u (a, t))) -
        (-pathIntegral α.val (fun t ↦ u (b, t)) 0 1 - ∫ t in 0..1, G (b, t) (u (b, t))) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  -- The two horizontal sides of the rectangle are the same curve, by periodicity.
  have hside : (fun s ↦ u (s, 1)) = fun s ↦ u (s, 0) :=
    funext fun s ↦ by simpa using hper (s, 0)
  rw [hω.integral_floerEnergyDensity_zero_left hG (hu.of_le one_le_two) hab, ← hα,
    rectangleIntegral_mextDeriv (α.isSmoothForm.of_le (by simp)) hu, hside, sub_self, sub_zero]
  ring

/-- **The energy of a Floer cylinder for an exact form.** Let `ω = dα` be a nondegenerate exact
two-form on a finite-dimensional manifold, `H` a `C¹` time-dependent Hamiltonian, and `u` a `C²`
map, `1`-periodic in its second coordinate. With the action `A_H(γ) = -∫_γ α - ∫₀¹ H(t, γ(t)) dt`
of an arbitrary loop, the Floer energy of `u` over `[a, b] × [0, 1]` for the cylindrical
perturbation `K = H_t dt` is `A_H(γ_a) - A_H(γ_b)`, for the loops `γ_a = u(a, ·)` and
`γ_b = u(b, ·)`. No cap of the loops is needed. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq
    (hω : ω.IsNondegenerate) {α : SmoothForm I M ℝ 1} (hα : mextDeriv α.val = ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      (-pathIntegral α.val (fun t ↦ u (a, t)) 0 1 - ∫ t in 0..1, H t (u (a, t))) -
        (-pathIntegral α.val (fun t ↦ u (b, t)) 0 1 - ∫ t in 0..1, H t (u (b, t))) := by
  rw [hω.integral_floerEnergyDensity_eq_sub_sub_integral_of_mextDeriv_eq hα
    (Floer.contMDiff_uncurry_comp_snd hH) hu hper hab]
  simp [fderiv_cylindrical_apply_stdComplexLineReal]

/-- **The contractible action decreases along Floer cylinders.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub`,
if `u` solves the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[a, b] × [0, 1]` for
almost complex structures `J z` on `T_{u z} M` tamed by `ω`, then the action of the loop at
`s = b` is at most that of the loop at `s = a`. -/
theorem IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    contractibleLoopAction ω.val H (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val H (fun t ↦ u (a, t)) := by
  have h := hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH hu hper hab hv
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (Kt := fun w ↦ H w.2) (hJ z hz)
      (hfloer z hz)
  linarith

/-! ### The action of seamed paths relative to a reference path -/

/-- **The energy of a seamed Floer strip for an `s`-dependent perturbation.** Let `ω` be a
nondegenerate two-form vanishing on `f`-seamed tori on a finite-dimensional manifold, `G_z`,
`z = (s, t)`, a `C¹` family of Hamiltonians, and `u` a smooth map through `f`-seamed paths,
`u (s, 1) = f (u (s, 0))`. If the path `γ_b = u(b, ·)` is joined to the reference path `γ₀` by a
smooth `f`-seamed cylinder, the Floer energy of `u` over `[a, b] × [0, 1]` for the perturbation
`K = G_z dt` is `𝒜_{G(a, ·)}(γ_a) - 𝒜_{G(b, ·)}(γ_b)` minus the integral of the curvature `∂_s G`
along `u`, where `γ_a = u(a, ·)` and `𝒜` is the action
`TauCeti.SmoothTwoForm.seamedReferenceAction` relative to `γ₀`. The path `γ_a` is joined to `γ₀`
by gluing `u` to the seamed cylinder from `γ_b`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) G u z =
      ω.seamedReferenceAction f (fun t ↦ G (a, t)) γ₀ (fun t ↦ u (a, t)) -
        ω.seamedReferenceAction f (fun t ↦ G (b, t)) γ₀ (fun t ↦ u (b, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  -- Rescale `[a, b]` to `[0, 1]` and glue the result to `v`: a seamed cylinder from `γ_a` to `γ₀`.
  have hw := (isSmoothSeamedCylinder_comp_prodMap_affine hu hseam a b).trans hv
    fun t ↦ by simp [hv.apply_zero]
  rw [hω.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral hG (hu.of_le (by simp))
    hab (hv.contMDiff.of_le (by simp)) hv.apply_zero, seamedReferenceAction_eq hωf hw,
    seamedReferenceAction_eq hωf hv]

/-- **The energy of a seamed Floer strip is the drop of the action relative to a reference
path.** Let `ω` be a nondegenerate two-form vanishing on `f`-seamed tori on a finite-dimensional
manifold, `H` a `C¹` time-dependent Hamiltonian, and `u` a smooth map through `f`-seamed paths,
`u (s, 1) = f (u (s, 0))`. If the path `γ_b = u(b, ·)` is joined to the reference path `γ₀` by a
smooth `f`-seamed cylinder, the Floer energy of `u` over `[a, b] × [0, 1]` for the cylindrical
perturbation `K = H_t dt` is `𝒜_H(γ_a) - 𝒜_H(γ_b)`, where `γ_a = u(a, ·)` and `𝒜_H` is the action
`TauCeti.SmoothTwoForm.seamedReferenceAction` relative to `γ₀`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      ω.seamedReferenceAction f H γ₀ (fun t ↦ u (a, t)) -
        ω.seamedReferenceAction f H γ₀ (fun t ↦ u (b, t)) := by
  rw [hω.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral hωf
    (Floer.contMDiff_uncurry_comp_snd hH) hu hseam hab hv]
  simp [fderiv_cylindrical_apply_stdComplexLineReal]

/-- **The action estimate along a seamed Floer strip for an `s`-dependent perturbation.** Under
the hypotheses of
`IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral`, if `u`
solves the Floer equation `∂_s u + J (∂_t u - X_{G_z}(u)) = 0` on `[a, b] × [0, 1]` for almost
complex structures `J z` on `T_{u z} M` tamed by `ω`, then the action of the path at `s = b` for
`G(b, ·)` relative to `γ₀` is at most that of the path at `s = a` for `G(a, ·)` minus the integral
of `∂_s G` along `u`. -/
theorem IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_sub_integral
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0) :
    ω.seamedReferenceAction f (fun t ↦ G (b, t)) γ₀ (fun t ↦ u (b, t)) ≤
      ω.seamedReferenceAction f (fun t ↦ G (a, t)) γ₀ (fun t ↦ u (a, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have h := hω.integral_floerEnergyDensity_eq_seamedReferenceAction_sub_sub_integral hωf hG hu
    hseam hab hv
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)
  linarith

/-- **The action relative to a reference path decreases along seamed Floer strips.** Under the
hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub`,
if `u` solves the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[a, b] × [0, 1]` for
almost complex structures `J z` on `T_{u z} M` tamed by `ω`, then the action of the path at
`s = b` relative to `γ₀` is at most that of the path at `s = a`. -/
theorem IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    ω.seamedReferenceAction f H γ₀ (fun t ↦ u (b, t)) ≤
      ω.seamedReferenceAction f H γ₀ (fun t ↦ u (a, t)) := by
  have h := hω.seamedReferenceAction_le_seamedReferenceAction_sub_integral hωf
    (Floer.contMDiff_uncurry_comp_snd hH) hu hseam hab hv J hJ hfloer
  simpa [fderiv_cylindrical_apply_stdComplexLineReal] using h

/-- **Monotone homotopies preserve the action filtration of seamed paths.** Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_sub_integral`, if
every `s ↦ G_{(s, t)}(x)` is monotone, then the action of the path at `s = b` for `G(b, ·)`
relative to `γ₀` is at most that of the path at `s = a` for `G(a, ·)`. -/
theorem IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_of_monotone
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hmono : ∀ t x, Monotone fun s ↦ G (s, t) x)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0) :
    ω.seamedReferenceAction f (fun t ↦ G (b, t)) γ₀ (fun t ↦ u (b, t)) ≤
      ω.seamedReferenceAction f (fun t ↦ G (a, t)) γ₀ (fun t ↦ u (a, t)) := by
  have h := hω.seamedReferenceAction_le_seamedReferenceAction_sub_integral hωf hG hu hseam hab
    hv J hJ hfloer
  have hc := Floer.neg_setIntegral_fderiv_le_setIntegral (a := a) (b := b) hG
    (hu.of_le (by simp)) integrableOn_zero fun z _ ↦
      neg_nonpos.mpr (hmono z.2 (u z)).deriv_nonneg
  simp only [integral_zero] at hc
  linarith

/-- **The action shift of a linear homotopy along a seamed Floer strip.** Let `ω` be a
nondegenerate two-form vanishing on `f`-seamed tori on a finite-dimensional manifold, `H₀` and
`H₁` `C¹` time-dependent Hamiltonians, `β` a monotone `C¹` profile and
`G = H₀ + β(s) (H₁ - H₀)` the linear homotopy. Let `u` be a smooth map through `f`-seamed paths
whose path at `s = b` is joined to the reference path `γ₀` by a smooth `f`-seamed cylinder,
solving the Floer equation `∂_s u + J (∂_t u - X_{G_z}(u)) = 0` on `[a, b] × [0, 1]` for almost
complex structures tamed by `ω`. If `H₀ - H₁ ≤ B` along `u` for a function `B` integrable on
`[0, 1]`, then the action of the path at `s = b` for `G(b, ·)` relative to `γ₀` is at most that of
the path at `s = a` for `G(a, ·)` plus `(β(b) - β(a)) ∫₀¹ B`. -/
theorem IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_linearHomotopy
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u)
    (hseam : ∀ s, u (s, 1) = f (u (s, 0))) {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M}
    {v : ℝ × ℝ → M} (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    ω.seamedReferenceAction f (fun t ↦ Floer.linearHomotopy β H₀ H₁ (b, t)) γ₀
        (fun t ↦ u (b, t)) ≤
      ω.seamedReferenceAction f (fun t ↦ Floer.linearHomotopy β H₀ H₁ (a, t)) γ₀
          (fun t ↦ u (a, t)) +
        (β b - β a) * ∫ t in Icc 0 1, B t := by
  have h := hω.seamedReferenceAction_le_seamedReferenceAction_sub_integral hωf
    (Floer.contMDiff_uncurry_linearHomotopy hβ hH₀ hH₁) hu hseam hab hv J hJ hfloer
  linarith [Floer.neg_setIntegral_fderiv_linearHomotopy_le hH₀ hH₁ hβ hβm hu.continuous hab hB hHB]

/-- **The action shift of a seamed continuation strip.** Let `ω` be a nondegenerate two-form
vanishing on `f`-seamed tori on a finite-dimensional manifold, and `H₀` and `H₁` `C¹`
time-dependent Hamiltonians with `H₀ - H₁ ≤ h` on `[0, 1]`, uniformly on the manifold, for a
function `h` integrable on `[0, 1]`. Let `u` be a smooth map through `f`-seamed paths whose path at
`s = b` is joined to the reference path `γ₀` by a smooth `f`-seamed cylinder, solving the Floer
equation `∂_s u + J (∂_t u - X_{G_z}(u)) = 0` on `[a, b] × [0, 1]`, with `a ≤ 0` and `1 ≤ b`, for
the continuation homotopy `G` from `H₀` to `H₁` and almost complex structures tamed by `ω`. Then
`𝒜_{H₁}(u(b, ·)) ≤ 𝒜_{H₀}(u(a, ·)) + ∫₀¹ h` for the actions relative to `γ₀`. When `H₀ ≤ H₁`,
taking `h = 0` shows that seamed continuation strips preserve the action filtration. -/
theorem
    IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction_add_of_continuationHomotopy
    (hω : ω.IsNondegenerate) (hωf : VanishesOnSeamedTori f ω.val) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hseam : ∀ s, u (s, 1) = f (u (s, 0)))
    {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothSeamedCylinder I f (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.continuationHomotopy H₀ H₁ z) (u z)) = 0)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x - H₁ t x ≤ h t)
    (hhi : IntegrableOn h (Icc 0 1)) :
    ω.seamedReferenceAction f H₁ γ₀ (fun t ↦ u (b, t)) ≤
      ω.seamedReferenceAction f H₀ γ₀ (fun t ↦ u (a, t)) + ∫ t in Icc 0 1, h t := by
  rw [Floer.continuationHomotopy_eq_linearHomotopy] at hfloer
  have h := hω.seamedReferenceAction_le_seamedReferenceAction_add_of_linearHomotopy hωf hH₀ hH₁
    (smoothTransition.contDiff (n := 1)) smoothTransition.monotone hu hseam
    (ha.trans (zero_le_one.trans hb)) hv J hJ hfloer hhi fun z hz ↦ hh z.2 hz.2 (u z)
  simpa [← Floer.continuationHomotopy_eq_linearHomotopy,
    Floer.continuationHomotopy_eq_left_of_nonpos ha,
    Floer.continuationHomotopy_eq_right_of_one_le hb,
    smoothTransition.zero_of_nonpos ha, smoothTransition.one_of_one_le hb] using h

/-! ### The action relative to a reference loop -/

/-- **The energy of a Floer cylinder is the drop of the action relative to a reference loop.**
Let `ω` be a nondegenerate two-form vanishing on tori on a finite-dimensional manifold, `H` a
`C¹` time-dependent Hamiltonian, and `u` a smooth map whose loops `u (s, ·)` close up,
`u (s, 1) = u (s, 0)`. If the loop `γ_b = u(b, ·)` is joined to the reference loop `γ₀` by a
smooth cylinder, the Floer energy of `u` over `[a, b] × [0, 1]` for the cylindrical perturbation
`K = H_t dt` is `𝒜_H(γ_a) - 𝒜_H(γ_b)`, where `γ_a = u(a, ·)` and `𝒜_H` is the action
`TauCeti.SmoothTwoForm.referenceAction` relative to `γ₀`. This is the case `f = id` of
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_seamedReferenceAction_sub`.
-/
theorem IsNondegenerate.integral_floerEnergyDensity_eq_referenceAction_sub
    (hω : ω.IsNondegenerate) (hωt : VanishesOnTori ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hper : ∀ s, u (s, 1) = u (s, 0))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothCylinder I (fun t ↦ u (b, t)) γ₀ v) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      ω.referenceAction H γ₀ (fun t ↦ u (a, t)) - ω.referenceAction H γ₀ (fun t ↦ u (b, t)) := by
  simpa only [seamedReferenceAction_id] using
    hω.integral_floerEnergyDensity_eq_seamedReferenceAction_sub
      ((vanishesOnSeamedTori_id_iff _).mpr hωt) hH hu hper hab
      (isSmoothSeamedCylinder_id_iff.mpr hv)

/-- **The action relative to a reference loop decreases along Floer cylinders.** Under the
hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_referenceAction_sub`, if
`u` solves the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on `[a, b] × [0, 1]` for
almost complex structures `J z` on `T_{u z} M` tamed by `ω`, then the action of the loop at
`s = b` relative to `γ₀` is at most that of the loop at `s = a`. This is the case `f = id` of
`TauCeti.SmoothTwoForm.IsNondegenerate.seamedReferenceAction_le_seamedReferenceAction`. -/
theorem IsNondegenerate.referenceAction_le_referenceAction
    (hω : ω.IsNondegenerate) (hωt : VanishesOnTori ω.val)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u) (hper : ∀ s, u (s, 1) = u (s, 0))
    {a b : ℝ} (hab : a ≤ b) {γ₀ : ℝ → M} {v : ℝ × ℝ → M}
    (hv : IsSmoothCylinder I (fun t ↦ u (b, t)) γ₀ v)
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (H z.2) (u z)) = 0) :
    ω.referenceAction H γ₀ (fun t ↦ u (b, t)) ≤ ω.referenceAction H γ₀ (fun t ↦ u (a, t)) := by
  simpa only [seamedReferenceAction_id] using
    hω.seamedReferenceAction_le_seamedReferenceAction ((vanishesOnSeamedTori_id_iff _).mpr hωt) hH
      hu hper hab (isSmoothSeamedCylinder_id_iff.mpr hv) J hJ hfloer

/-! ### Continuation cylinders and the action filtration -/

/-- **The action estimate along a Floer cylinder for an `s`-dependent perturbation.** Under the
hypotheses of
`IsNondegenerate.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral`, if `u`
solves the Floer equation `∂_s u + J (∂_t u - X_{G_z}(u)) = 0` on `[a, b] × [0, 1]` for almost
complex structures `J z` on `T_{u z} M` tamed by `ω`, then the action of the loop at `s = b`
for `G(b, ·)` is at most that of the loop at `s = a` for `G(a, ·)` minus the integral of `∂_s G`
along `u`. -/
theorem IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_sub_integral
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0) :
    contractibleLoopAction ω.val (fun t ↦ G (b, t)) (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val (fun t ↦ G (a, t)) (fun t ↦ u (a, t)) -
        ∫ z in Icc a b ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ G w (u z)) z stdComplexLineReal := by
  have h := hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub_sub_integral hωe hG hu
    hper hab hv
  have hnonneg := setIntegral_nonneg (μ := volume) (measurableSet_Icc.prod measurableSet_Icc)
    fun z hz ↦ hω.floerEnergyDensity_zero_left_nonneg (hJ z hz) (hfloer z hz)
  linarith

/-- **Monotone homotopies preserve the action filtration.** Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_sub_integral`, if
every `s ↦ G_{(s, t)}(x)` is monotone, then the action of the loop at `s = b` for `G(b, ·)` is at
most that of the loop at `s = a` for `G(a, ·)`. -/
theorem IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_of_monotone
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hG : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry G))
    (hmono : ∀ t x, Monotone fun s ↦ G (s, t) x) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (G z) (u z)) = 0) :
    contractibleLoopAction ω.val (fun t ↦ G (b, t)) (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val (fun t ↦ G (a, t)) (fun t ↦ u (a, t)) := by
  have h := hω.contractibleLoopAction_le_contractibleLoopAction_sub_integral hωe hG hu hper hab hv
    J hJ hfloer
  have hc := Floer.neg_setIntegral_fderiv_le_setIntegral (a := a) (b := b) hG
    (hu.of_le one_le_two) integrableOn_zero fun z _ ↦
      neg_nonpos.mpr (hmono z.2 (u z)).deriv_nonneg
  simp only [integral_zero] at hc
  linarith

/-- **The action shift of a linear homotopy.** Let `ω` be a nondegenerate weakly exact two-form on
a finite-dimensional manifold, `H₀` and `H₁` `C¹` time-dependent Hamiltonians, `β` a monotone `C¹`
profile and `G = H₀ + β(s) (H₁ - H₀)` the linear homotopy. Let `u` be a `C²` map, `1`-periodic in
its second coordinate, whose loop at `s = b` bounds a cap, solving the Floer equation
`∂_s u + J (∂_t u - X_{G_z}(u)) = 0` on `[a, b] × [0, 1]` for almost complex structures tamed by
`ω`. If `H₀ - H₁ ≤ B` along `u` for a function `B` integrable on `[0, 1]`, then the action of the
loop at `s = b` for `G(b, ·)` is at most that of the loop at `s = a` for `G(a, ·)` plus
`(β(b) - β(a)) ∫₀¹ B`. -/
theorem IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_linearHomotopy
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (hab : a ≤ b) {v : ℝ × ℝ → M}
    (hv : IsCap I v fun t ↦ u (b, t)) (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.linearHomotopy β H₀ H₁ z) (u z)) = 0)
    {B : ℝ → ℝ} (hB : IntegrableOn B (Icc 0 1))
    (hHB : ∀ z ∈ Icc a b ×ˢ Icc 0 1, H₀ z.2 (u z) - H₁ z.2 (u z) ≤ B z.2) :
    contractibleLoopAction ω.val (fun t ↦ Floer.linearHomotopy β H₀ H₁ (b, t)) (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val (fun t ↦ Floer.linearHomotopy β H₀ H₁ (a, t))
          (fun t ↦ u (a, t)) +
        (β b - β a) * ∫ t in Icc 0 1, B t := by
  have h := hω.contractibleLoopAction_le_contractibleLoopAction_sub_integral hωe
    (Floer.contMDiff_uncurry_linearHomotopy hβ hH₀ hH₁) hu hper hab hv J hJ hfloer
  linarith [Floer.neg_setIntegral_fderiv_linearHomotopy_le hH₀ hH₁ hβ hβm hu.continuous hab hB hHB]

/-- **The action shift of a continuation cylinder.** Let `ω` be a nondegenerate weakly exact
two-form on a finite-dimensional manifold, and `H₀` and `H₁` `C¹` time-dependent Hamiltonians with
`H₀ - H₁ ≤ h` on `[0, 1]`, uniformly on the manifold, for a function `h` integrable on `[0, 1]`.
Let `u` be a `C²` map, `1`-periodic in its second coordinate, whose loop at `s = b` bounds a cap,
solving the Floer equation
`∂_s u + J (∂_t u - X_{G_z}(u)) = 0` on `[a, b] × [0, 1]`, with `a ≤ 0` and `1 ≤ b`, for the
continuation homotopy `G` from `H₀` to `H₁` and almost complex structures tamed by `ω`. Then
`A_{H₁}(u(b, ·)) ≤ A_{H₀}(u(a, ·)) + ∫₀¹ h`. When `h(t) = sup_x (H₀ - H₁)(t, x)` is finite and
integrable on `[0, 1]` (for instance when `M` is compact), continuation cylinders shift the action
filtration by at most `∫₀¹ sup_x (H₀ - H₁) dt`; when `H₀ ≤ H₁`, taking `h = 0` shows that they
preserve it. -/
theorem
    IsNondegenerate.contractibleLoopAction_le_contractibleLoopAction_add_of_continuationHomotopy
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) {H₀ H₁ : ℝ → M → ℝ}
    (hH₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H₁)) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u)
    (hper : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b)
    {v : ℝ × ℝ → M} (hv : IsCap I v fun t ↦ u (b, t))
    (J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)))
    (hJ : ∀ z ∈ Icc a b ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ Icc a b ×ˢ Icc 0 1, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal +
      J z (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag -
        ω.hamiltonianVectorField (Floer.continuationHomotopy H₀ H₁ z) (u z)) = 0)
    {h : ℝ → ℝ} (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H₀ t x - H₁ t x ≤ h t)
    (hhi : IntegrableOn h (Icc 0 1)) :
    contractibleLoopAction ω.val H₁ (fun t ↦ u (b, t)) ≤
      contractibleLoopAction ω.val H₀ (fun t ↦ u (a, t)) + ∫ t in Icc 0 1, h t := by
  rw [Floer.continuationHomotopy_eq_linearHomotopy] at hfloer
  have h := hω.contractibleLoopAction_le_contractibleLoopAction_add_of_linearHomotopy hωe hH₀ hH₁
    (smoothTransition.contDiff (n := 1)) smoothTransition.monotone hu hper
    (ha.trans (zero_le_one.trans hb)) hv J hJ hfloer hhi fun z hz ↦ hh z.2 hz.2 (u z)
  simpa [← Floer.continuationHomotopy_eq_linearHomotopy,
    Floer.continuationHomotopy_eq_left_of_nonpos ha,
    Floer.continuationHomotopy_eq_right_of_one_le hb,
    smoothTransition.zero_of_nonpos ha, smoothTransition.one_of_one_le hb] using h

/-! ### The energy over the whole cylinder -/

section WholeCylinder

open Filter Topology

variable {ι : Type*} {Ks Kt : ℝ × ℝ → M → ℝ}

/-- **The energy identity on a rectangle reaching the cylindrical ends.** Let `ω` be a
nondegenerate two-form on a finite-dimensional manifold and `K = K_s ds + K_t dt` a `C¹`
perturbation with `K_t = H₀` for `s ≤ c₀` and `K_t = H₁` for `s ≥ c₁`, and let `a ≤ b` with
`a ≤ c₀` and `c₁ ≤ b`. Let `u` be a `C¹` map along whose two edges the `ds` components agree over
`[a, b]`, `K_s(s, 1)(u(s, 1)) = K_s(s, 0)(u(s, 0))`. Then

`∫ E = ∫ u^*ω + ∫₀¹ H₁(t, u(b, t)) dt - ∫₀¹ H₀(t, u(a, t)) dt - ∫ R_K(u)`

over the rectangle: the boundary terms of the edges `t = 0` and `t = 1` cancel, and those of the
loops at `s = b` and `s = a` are the Hamiltonian terms of `H₁` and `H₀`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_Icc_prod (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    {H₀ H₁ : ℝ → M → ℝ} {c₀ c₁ : ℝ}
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ c₀ → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c₁ ≤ z.1 → Kt z = H₁ z.2)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ}
    (hKsu : ∀ s ∈ Icc a b, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (hab : a ≤ b) (ha : a ≤ c₀) (hb : c₁ ≤ b) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      (∫ z in Icc a b ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, H₁ t (u (b, t))) - (∫ t in 0..1, H₀ t (u (a, t))) -
        ∫ z in Icc a b ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) := by
  have hR' : Icc a b ×ˢ Icc (0 : ℝ) 1 = Icc (a, 0) (b, 1) := Icc_prod_Icc _ _ _ _
  -- The curvature is continuous, hence integrable over the compact rectangle, and so is the
  -- energy density.
  have hK : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (Icc a b ×ˢ Icc 0 1) :=
    ((hω.continuousOn_hamiltonianCurvature_comp isOpen_univ (fun _ _ _ ↦ hKs.contMDiffAt)
      (fun _ _ _ ↦ hKt.contMDiffAt) hu.continuous.continuousOn).mono
        (subset_univ _)).integrableOn_compact hK
  have hE := hω.integrableOn_floerEnergyDensity isOpen_univ hu.contMDiffOn hKs.contMDiffOn
    hKt.contMDiffOn hK (subset_univ _) hR
  have h := hω.integral_floerEnergyDensity isOpen_univ hu.contMDiffOn hKs.contMDiffOn
    hKt.contMDiffOn (Prod.mk_le_mk.2 ⟨hab, zero_le_one⟩) (subset_univ _) (hR' ▸ hE) (hR' ▸ hR)
  rw [← hR'] at h
  rw [h]
  -- The `ds` terms along the edges `t = 0` and `t = 1` cancel, and the `dt` terms along
  -- `s = b` and `s = a` are those of `H₁` and `H₀`.
  have hs : ∫ s in a..b, Ks (s, 1) (u (s, 1)) = ∫ s in a..b, Ks (s, 0) (u (s, 0)) :=
    intervalIntegral.integral_congr fun s hs ↦ hKsu s (uIcc_of_le hab ▸ hs)
  have hbt : ∫ t in (0 : ℝ)..1, Kt (b, t) (u (b, t)) = ∫ t in (0 : ℝ)..1, H₁ t (u (b, t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [hK₁ (b, t) hb]
  have hat : ∫ t in (0 : ℝ)..1, Kt (a, t) (u (a, t)) = ∫ t in (0 : ℝ)..1, H₀ t (u (a, t)) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp only [hK₀ (a, t) ha]
  rw [hs, hbt, hat]
  ring

/-- **A nonnegative energy density is integrable over the whole cylinder.** Let `ω` be a
nondegenerate two-form on a finite-dimensional manifold and `K = K_s ds + K_t dt` a `C¹`
perturbation with `K_t = H₀` for `s ≤ -c` and `K_t = H₁` for `s ≥ c`, where `|H₀| ≤ B₀` and
`|H₁| ≤ B₁` for `t ∈ [0, 1]`. Let `u` be a `C¹` map along whose two edges the `ds` components
agree, whose symplectic area density and curvature are integrable over the strip `ℝ × [0, 1]`, and
whose Floer energy density is nonnegative there, as it is for a solution of the Floer equation with
almost complex structures tamed by `ω`. Then the energy density is integrable over the strip: by
the energy identity on the rectangles `[-n, n] × [0, 1]`
(`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_Icc_prod`), its integral over each of
them is at most `∫ |u^*ω| + B₁ + B₀ + ∫ |R_K(u)|` over the strip. No convergence of the loops of
`u` is assumed. -/
theorem IsNondegenerate.integrableOn_floerEnergyDensity_univ_prod (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    {H₀ H₁ : ℝ → M → ℝ} {c : ℝ}
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c ≤ z.1 → Kt z = H₁ z.2)
    {B₀ B₁ : ℝ} (hB₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H₀ t x| ≤ B₀)
    (hB₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H₁ t x| ≤ B₁)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    (he : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, 0 ≤ ω.floerEnergyDensity Ks Kt u z)
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1)) :
    IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1) := by
  have hQ (n : ℕ) : Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
    prod_mono (subset_univ _) le_rfl
  -- The integrals over a rectangle are bounded by those of the norms over the strip.
  have hint {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (univ ×ˢ Icc 0 1) volume) (n : ℕ) :
      |∫ z in Icc (-(n : ℝ)) n ×ˢ Icc 0 1, f z| ≤ ∫ z in univ ×ˢ Icc 0 1, ‖f z‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      (setIntegral_mono_set (Integrable.norm hf) (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun z (hz : z ∈ _) ↦ hQ n hz))
  have hloop {H : ℝ → M → ℝ} {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H t x| ≤ B) (s : ℝ) :
      |∫ t in 0..1, H t (u (s, t))| ≤ B := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      fun t ht ↦ (Real.norm_eq_abs _).trans_le
        (hB t (Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ ht)) _)
  -- Over each rectangle `[-n, n] × [0, 1]` the energy density is integrable, the other terms of
  -- the energy identity being continuous there.
  refine integrableOn_univ_prod_of_setIntegral_Icc_prod_le measurableSet_Icc (C := (∫ z in
      univ ×ˢ Icc 0 1, ‖(SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)‖) + B₁ + B₀ +
      ∫ z in univ ×ˢ Icc 0 1, ‖ω.hamiltonianCurvature Ks Kt z (u z)‖) he
    (fun n ↦ hω.integrableOn_floerEnergyDensity isOpen_univ hu.contMDiffOn hKs.contMDiffOn
      hKt.contMDiffOn (isCompact_Icc.prod isCompact_Icc) (subset_univ _) (hR.mono_set (hQ n))) ?_
  -- Far out, the energy over the rectangle is at most the area and curvature over the strip plus
  -- the bounds of the Hamiltonian terms.
  filter_upwards [eventually_ge_atTop ⌈|c|⌉₊] with n hn
  have hcn : |c| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
  rw [hω.integral_floerEnergyDensity_Icc_prod hKs hKt hK₀ hK₁ hu (fun s _ ↦ hKsu s)
    (by linarith [abs_nonneg c]) (by linarith [le_abs_self c]) (by linarith [le_abs_self c])]
  linarith [abs_le.1 (hint hA n), abs_le.1 (hint hR n), abs_le.1 (hloop hB₁ n),
    abs_le.1 (hloop hB₀ (-n))]

/-- **The energy identity over the whole cylinder.** Let `ω` be a nondegenerate two-form on a
finite-dimensional manifold, such as a closed symplectic manifold, and let `K = K_s ds + K_t dt` be
a `C¹` perturbation which is cylindrical on the two ends: `K_t = H₀` for `s ≤ -c` and `K_t = H₁`
for `s ≥ c`, with `H₀` and `H₁` bounded for `t ∈ [0, 1]`. Let `u` be a `C¹` map whose energy
density, symplectic area density and curvature are integrable over the strip `ℝ × [0, 1]`, and
along whose two edges the `ds` components agree, `K_s(s, 1)(u(s, 1)) = K_s(s, 0)(u(s, 0))`. This
holds for a loop of loops, `u(s, 1) = u(s, 0)`, when `K_s(s, 1) = K_s(s, 0)`, and for a strip
through `f`-seamed paths, `u(s, 1) = f(u(s, 0))`, when `K_s(s, 1) ∘ f = K_s(s, 0)`. If along a
countably generated filter `a i → -∞` and `b i → ∞`, and the paths `u(a i, ·)` and `u(b i, ·)`
converge pointwise to paths `x₀` and `x₁`, then

`∫ E = ∫ u^*ω + ∫₀¹ H₁(t, x₁(t)) dt - ∫₀¹ H₀(t, x₀(t)) dt - ∫ R_K(u)`

over the strip. This is the energy identity of a Floer cylinder, or of a seamed Floer strip,
asymptotic to `x₀` and `x₁`: the boundary term `∫_∂ K(u)` is evaluated at the two asymptotic
paths. The paths need only converge along sequences, as they do at the ends of a finite-energy
Floer cylinder before nondegeneracy is used. -/
theorem IsNondegenerate.integral_floerEnergyDensity_univ_prod (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    {H₀ H₁ : ℝ → M → ℝ} {c : ℝ}
    (hK₀ : ∀ z : ℝ × ℝ, z.1 ≤ -c → Kt z = H₀ z.2) (hK₁ : ∀ z : ℝ × ℝ, c ≤ z.1 → Kt z = H₁ z.2)
    {B₀ B₁ : ℝ} (hB₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H₀ t x| ≤ B₀)
    (hB₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H₁ t x| ≤ B₁)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (hKsu : ∀ s, Ks (s, 1) (u (s, 1)) = Ks (s, 0) (u (s, 0)))
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {a b : ι → ℝ} (ha : Tendsto a l atBot)
    (hb : Tendsto b l atTop) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ t, Tendsto (fun i ↦ u (a i, t)) l (𝓝 (x₀ t)))
    (hx₁ : ∀ t, Tendsto (fun i ↦ u (b i, t)) l (𝓝 (x₁ t)))
    (hE : IntegrableOn (ω.floerEnergyDensity Ks Kt u) (univ ×ˢ Icc 0 1))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature Ks Kt z (u z)) (univ ×ˢ Icc 0 1)) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, H₁ t (x₁ t)) - (∫ t in 0..1, H₀ t (x₀ t)) -
        ∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) := by
  -- The end Hamiltonians are restrictions of `K_t`, hence continuous.
  have hH₀c : Continuous (uncurry H₀) :=
    continuous_uncurry_of_eq hKt.continuous fun t ↦ hK₀ (-c, t) le_rfl
  have hH₁c : Continuous (uncurry H₁) :=
    continuous_uncurry_of_eq hKt.continuous fun t ↦ hK₁ (c, t) le_rfl
  -- Along converging loops, the Hamiltonian terms converge by dominated convergence.
  have hloop {H : ℝ → M → ℝ} (hHc : Continuous (uncurry H)) {B : ℝ}
      (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H t x| ≤ B)
      {d : ι → ℝ} {x : ℝ → M} (hx : ∀ t, Tendsto (fun i ↦ u (d i, t)) l (𝓝 (x t))) :
      Tendsto (fun i ↦ ∫ t in 0..1, H t (u (d i, t))) l (𝓝 (∫ t in 0..1, H t (x t))) :=
    tendsto_intervalIntegral_comp_of_tendsto_of_norm_le hHc
      (Eventually.of_forall fun i ↦ (hu.continuous.comp (by fun_prop)).continuousOn)
      (Eventually.of_forall fun i t ht ↦ (Real.norm_eq_abs _).trans_le
        (hB t (Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ ht)) _))
      fun t _ ↦ hx t
  -- Far out on the ends, the identity holds on the rectangle `[a i, b i] × [0, 1]`.
  have hrect : ∀ᶠ i in l, ∫ z in Icc (a i) (b i) ×ˢ Icc 0 1, ω.floerEnergyDensity Ks Kt u z =
      (∫ z in Icc (a i) (b i) ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, H₁ t (u (b i, t))) - (∫ t in 0..1, H₀ t (u (a i, t))) -
        ∫ z in Icc (a i) (b i) ×ˢ Icc 0 1, ω.hamiltonianCurvature Ks Kt z (u z) := by
    filter_upwards [ha.eventually_le_atBot (-|c|), hb.eventually_ge_atTop |c|] with i hai hbi
    exact hω.integral_floerEnergyDensity_Icc_prod hKs hKt hK₀ hK₁ hu (fun s _ ↦ hKsu s)
      (by linarith [abs_nonneg c]) (hai.trans (neg_le_neg (le_abs_self c)))
      ((le_abs_self c).trans hbi)
  -- Both sides are limits of the two sides of the rectangle identity.
  refine tendsto_nhds_unique (tendsto_setIntegral_Icc_prod ha hb measurableSet_Icc hE) ?_
  refine ((((tendsto_setIntegral_Icc_prod ha hb measurableSet_Icc hA).add
    (hloop hH₁c hB₁ hx₁)).sub (hloop hH₀c hB₀ hx₀)).sub
    (tendsto_setIntegral_Icc_prod ha hb measurableSet_Icc hR)).congr' ?_
  filter_upwards [hrect] with i hi
  exact hi.symm

/-- **The energy identity of a Floer cylinder over the whole cylinder.** For the cylindrical
perturbation `K = H_t dt` of a `C¹` Hamiltonian bounded for `t ∈ [0, 1]`, under the hypotheses of
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_univ_prod`, the curvature vanishes and
the energy of `u` over the strip `ℝ × [0, 1]` is its symplectic area plus the Hamiltonian terms of
the asymptotic loops:

`∫ E = ∫ u^*ω + ∫₀¹ H(t, x₁(t)) dt - ∫₀¹ H(t, x₀(t)) dt`.

The perturbation has no `ds` component, so nothing relates `u(s, 1)` to `u(s, 0)`: this is also
the energy identity of a strip through `f`-seamed paths asymptotic to the paths `x₀` and `x₁`. -/
theorem IsNondegenerate.integral_floerEnergyDensity_cylindrical_univ_prod
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H t x| ≤ B) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a b : ι → ℝ} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ t, Tendsto (fun i ↦ u (a i, t)) l (𝓝 (x₀ t)))
    (hx₁ : ∀ t, Tendsto (fun i ↦ u (b i, t)) l (𝓝 (x₁ t)))
    (hE : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (univ ×ˢ Icc 0 1))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1)) :
    ∫ z in univ ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, H t (x₁ t)) - ∫ t in 0..1, H t (x₀ t) := by
  have h := hω.integral_floerEnergyDensity_univ_prod (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2)
    (c := 0) contMDiff_const (Floer.contMDiff_uncurry_comp_snd hH) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hB hB hu (fun _ ↦ rfl) ha hb hx₀ hx₁ hE hA
    (by simp only [hamiltonianCurvature_cylindrical]; exact integrableOn_zero)
  simpa only [hamiltonianCurvature_cylindrical, integral_zero, sub_zero] using h

/-- **The action of the asymptotic loops along a Floer cylinder.** Under the hypotheses of
`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_cylindrical_univ_prod`, if `u` solves
the Floer equation `∂_s u + J (∂_t u - X_{H_t}(u)) = 0` on the strip for almost complex structures
`J z` on `T_{u z} M` tamed by `ω`, then its energy is nonnegative, so

`∫₀¹ H(t, x₀(t)) dt ≤ ∫ u^*ω + ∫₀¹ H(t, x₁(t)) dt`.

For a disc `D` bounding `x₀`, this says that the capped action `∫ D^*ω + ∫₀¹ H(t, x₀(t)) dt` of the
output is at most that of the input capped by `D` glued to `u`: the action increases along Floer
cylinders, from the negative end to the positive end. -/
theorem IsNondegenerate.intervalIntegral_le_integral_add_intervalIntegral_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |H t x| ≤ B) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {a b : ι → ℝ} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ t, Tendsto (fun i ↦ u (a i, t)) l (𝓝 (x₀ t)))
    (hx₁ : ∀ t, Tendsto (fun i ↦ u (b i, t)) l (𝓝 (x₁ t)))
    (hE : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (univ ×ˢ Icc 0 1))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) (univ ×ˢ Icc 0 1))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) :
    ∫ t in 0..1, H t (x₀ t) ≤
      (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ∫ t in 0..1, H t (x₁ t) := by
  have hpos := setIntegral_nonneg (μ := volume) (MeasurableSet.univ.prod measurableSet_Icc)
    fun z hz ↦ floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  rw [hω.integral_floerEnergyDensity_cylindrical_univ_prod hH hB hu ha hb hx₀ hx₁ hE hA]
    at hpos
  linarith

end WholeCylinder

end Energy

end TauCeti.SmoothTwoForm
