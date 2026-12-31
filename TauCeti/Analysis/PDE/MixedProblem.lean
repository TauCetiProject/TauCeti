/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Boundary.Part
import TauCeti.Analysis.InnerProductSpace.Variational.Lifting
import TauCeti.Analysis.PDE.EnergyForm.Symmetry
import TauCeti.Analysis.Variational.QuadraticEnergy
import TauCeti.MeasureTheory.Function.L2Space.Pairing
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# The mixed boundary value problem in the coercive case

Let `Ω` be an open set, `Γ` a set, typically a part of the boundary, and
`L u = -∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u` a divergence-form operator with energy form `B`
(`TauCeti.PDE.energyFormH1`). Throughout, the energy density is assumed to be essentially bounded,
so that `B` is a bounded bilinear form on `H¹(Ω)`. For `g ∈ H¹(Ω)` and `ℓ ∈ (H¹_Γ(Ω))*` the weak
form of the mixed problem asks for `u ∈ H¹(Ω)` with

`u - g ∈ H¹_Γ(Ω)` and `B(u, v) = ℓ v` for every `v ∈ H¹_Γ(Ω)`,

where `H¹_Γ(Ω)` is the space `TauCeti.W1pVanishingOn` of Sobolev functions vanishing on `Γ`. The
Dirichlet condition `u = g` on `Γ` is carried by membership of `u - g` in `H¹_Γ(Ω)`. Nothing is
imposed on the rest of the boundary: testing against all of `H¹_Γ(Ω)` makes the conormal
derivative there the natural boundary condition, and a prescribed conormal derivative `h` enters
through `ℓ`, as `v ↦ ∫ h v` over the boundary (see the section on interior and conormal data
below). For `Γ` the whole frontier this is the Dirichlet problem, and for `Γ = ∅` the Neumann
problem.

## Coercivity and Lax–Milgram

When `B` is coercive on `H¹_Γ(Ω)`, the problem has exactly one solution, for every `g` and `ℓ`
(`TauCeti.PDE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq`). It is
Lax–Milgram on the closed subspace `H¹_Γ(Ω)` applied to `u - g`, with forcing `ℓ - B(g, ·)`, and
the solution map `(g, ℓ) ↦ u` is a bounded linear operator `TauCeti.PDE.mixedSolutionL`, with
`‖u - g‖ ≤ (‖ℓ‖ + ‖B‖ ‖g‖) / C` for a coercivity constant `C`. Without drift, two hypotheses give
coercivity, for a measurable principal coefficient with ellipticity constant `λ` and an essentially
bounded mass coefficient `c`:

* a mass floor `c ≥ δ > 0` gives `min λ δ ‖u‖² ≤ B(u, u)`, for every `Γ`
  (`TauCeti.PDE.IsUniformlyEllipticAE.min_mul_norm_sq_le_energyFormH1_self_of_zero_drift`);
* `c ≥ 0` and a Poincaré–Friedrichs inequality `‖u‖_{L²} ≤ P ‖∇u‖_{L²}` on `H¹_Γ(Ω)` give
  `λ / (P² + 1) ‖u‖² ≤ B(u, u)` there
  (`TauCeti.PDE.IsUniformlyEllipticAE.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift`).

The second applies on a bounded connected Lipschitz domain `Ω ⊆ EuclideanSpace ℝ ι` when `Γ` meets
the frontier in a set of positive surface measure: this is the Poincaré–Friedrichs inequality
`W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain` for
the intrinsic predicate `Set.IsLipschitzDomain` and every additive Haar measure. This gives unique
solvability of the mixed problem for measurable inverse-coercive `a`, no drift and essentially
bounded `c ≥ 0`.

## Interior and conormal data

On a bounded Lipschitz domain `Ω ⊆ EuclideanSpace ℝ ι`, with `ι` nonempty, let
`σ = μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]` be codimension-one Hausdorff (surface) measure on the
frontier and `T` the trace (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`). The data of the mixed
problem are then a Dirichlet datum `g ∈ H¹(Ω)`, an interior datum `f ∈ L²(Ω)` and a conormal datum
`h ∈ L²(∂Ω \ Γ, σ)` on the rest of the frontier, and the weak form asks for `u - g ∈ H¹_Γ(Ω)` and

`B(u, v) = ∫_Ω f v + ∫_{∂Ω \ Γ} h · T v dσ` for every `v ∈ H¹_Γ(Ω)`.

The right side is the bounded functional `TauCeti.PDE.mixedForcingL`, of norm at most
`‖f‖ + ‖T‖ ‖h‖`, so the coercive theory above applies to it. Every element of `H¹_Γ(Ω)` has zero
trace on `Γ`, so the solution satisfies the Dirichlet condition `T u = T g` almost everywhere on
`Γ` (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_sub_mem_w1pVanishingOnSubmodule`).
When `Γ` is an admissible boundary part (`Set.IsAdmissibleBoundaryPart`), the converse holds by the
trace characterization of `H¹_Γ(Ω)`, so the problem may be posed with the Dirichlet condition
`T u = T g` on `Γ` in place of `u - g ∈ H¹_Γ(Ω)`, and it is still uniquely solvable.
For `Γ = ∅` this is the Neumann problem with conormal derivative `h`; for `Γ` the whole frontier
the boundary integral vanishes.

## Dirichlet's principle

For a symmetric form, nonnegative on `H¹_Γ(Ω)`, the solutions are the minimizers of the energy:
`w₀ ∈ H¹_Γ(Ω)` minimizes `J(w) = B(g + w, g + w) / 2 - ℓ w` exactly when `g + w₀` solves the
mixed problem. Since `J(w) = B(u, u) / 2 - ℓ (u - g)` for `u = g + w`, this is the minimization of
`B(u, u) / 2 - ℓ (u - g)` over the affine space `g + H¹_Γ(Ω)`. For a coercive symmetric form the
minimizer exists and is unique, and `g + w₀` is the solution `mixedSolutionL (g, ℓ)`. This holds on
a bounded connected Lipschitz domain with a Dirichlet part of positive surface measure, for a
measurable, almost everywhere symmetric inverse-coercive `a`, no drift and essentially bounded
`c ≥ 0`.

When `ℓ` is defined on all of `H¹(Ω)`, as for interior and conormal data `f` and `h`, the constant
`ℓ g` can be dropped, and the solution is the minimizer over `g + H¹_Γ(Ω)` of
`B(u, u) / 2 - (∫_Ω f u + ∫_{∂Ω \ Γ} h · T u dσ)`.

## Main declarations

In the declarations of the namespace `TauCeti.PDE.IsUniformlyEllipticAE`, `a` is measurable and
inverse-coercive, the drift vanishes almost everywhere, and `c ≥ 0` is essentially bounded.

* `TauCeti.PDE.energyFormH1LVanishingOn`: the energy form as a bounded bilinear form on
  `H¹_Γ(Ω)`.
* `TauCeti.PDE.mixedSolutionL`: the bounded linear solution map `(g, ℓ) ↦ u` of a coercive
  form, characterized by `TauCeti.PDE.mixedSolutionL_eq_iff`, with the bounds
  `TauCeti.PDE.norm_mixedSolutionL_sub_le` and `TauCeti.PDE.norm_mixedSolutionL_apply_le`.
* In the namespace `TauCeti.PDE`,
  `exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_exists_w1pVanishingOn` and
  `existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_existsUnique`: the
  problem with datum `g` as the problem `B(w, ·) = ℓ - B(g, ·)` for `w ∈ H¹_Γ(Ω)`, assuming
  only that the energy density is essentially bounded.
* `TauCeti.PDE.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq`: existence
  and uniqueness of the weak solution of the mixed problem for a coercive form.
* `TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1LVanishingOn_of_mass_lower_bound` and
  `TauCeti.PDE.UniformlyEllipticOn.isCoercive_energyFormH1LVanishingOn_of_poincare`: the two
  sources of coercivity, and their versions
  `TauCeti.PDE.IsUniformlyEllipticAE.isCoercive_energyFormH1LVanishingOn_of_mass_lower_bound` and
  `TauCeti.PDE.IsUniformlyEllipticAE.isCoercive_energyFormH1LVanishingOn_of_poincare` for an
  inverse-coercive principal coefficient, a drift vanishing almost everywhere and almost
  everywhere bounds on the mass coefficient, from which the pointwise versions follow.
* `existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomain` and
  `isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomain`, in the namespace
  `TauCeti.PDE.IsUniformlyEllipticAE`: the mixed problem on a bounded connected Lipschitz domain
  of `EuclideanSpace ℝ ι`, with a Dirichlet part of positive surface measure.
* `TauCeti.PDE.mixedForcingL`: the functional `v ↦ ∫_Ω f v + ∫_{∂Ω \ Γ} h · T v` of interior
  and conormal data, with `TauCeti.PDE.mixedForcingL_apply` and `TauCeti.PDE.norm_mixedForcingL_le`.
* `existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_setIntegral_add_setIntegral`
  in the namespace `TauCeti.PDE`: the mixed problem with interior and conormal data for a coercive
  form, with the energy estimate `TauCeti.PDE.norm_mixedSolutionL_mixedForcingL_sub_le`, and the
  theorem of the same name in the namespace `TauCeti.PDE.IsUniformlyEllipticAE`: the same on a
  bounded connected Lipschitz domain of `EuclideanSpace ℝ ι`, with a Dirichlet part of positive
  surface measure.
* `existsUnique_frontierTraceOfIsLipschitzDomain_ae_eq_forall_energyFormH1_eq`, in the
  namespace `TauCeti.PDE.IsUniformlyEllipticAE`: the same for an admissible Dirichlet part, with
  the Dirichlet condition `T u = T g` on `Γ`.
* `TauCeti.PDE.isMinOn_w1pVanishingOn_iff_forall_energyFormH1_eq`: Dirichlet's principle for the
  mixed problem, for a symmetric form nonnegative on `H¹_Γ(Ω)`.
* `TauCeti.PDE.isMinOn_iff_mixedSolutionL_eq` and
  `TauCeti.PDE.existsUnique_w1pVanishingOn_isMinOn_energyFormH1`: for a coercive symmetric form,
  the energy has exactly one minimizer, and it gives `mixedSolutionL`.
* `existsUnique_w1pVanishingOn_isMinOn_energyFormH1_of_isLipschitzDomain`, in the namespace
  `TauCeti.PDE.IsUniformlyEllipticAE`: the same on a bounded connected Lipschitz domain, for an
  almost everywhere symmetric principal coefficient.
* `TauCeti.PDE.isMinOn_setOf_sub_mem_w1pVanishingOnSubmodule_iff_forall_energyFormH1_eq`:
  Dirichlet's principle over the affine space `g + H¹_Γ(Ω)`, for a forcing defined on `H¹(Ω)`.
* `TauCeti.PDE.isMinOn_energyFormH1_sub_setIntegral_add_setIntegral_iff`: Dirichlet's principle
  over `g + H¹_Γ(Ω)` for interior and conormal data on a bounded Lipschitz domain.
* `existsUnique_sub_mem_isMinOn_energyFormH1_sub_setIntegral_add_setIntegral` in the namespace
  `TauCeti.PDE`: for a coercive symmetric form that energy has exactly one minimizer, and the
  theorem of the same name in the namespace `TauCeti.PDE.IsUniformlyEllipticAE`: the same on a
  bounded connected Lipschitz domain with a Dirichlet part of positive surface measure.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.24 (the Neumann problem for `-Δu + u = f`) and §8.4, Example 5 (a mixed problem
  in one dimension).
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, §1.5 (mixed boundary conditions).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.2.1–§6.2.2 (the lifting of the
  Dirichlet datum and Lax–Milgram) and §2.2.5, Theorem 17 (Dirichlet's principle).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open _root_.MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

section Domain

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {C : ℝ}

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
  W1pVanishingOn.instNormedAddCommGroup W1pVanishingOn.instInnerProductSpace

/-! ### The energy form on `H¹_Γ(Ω)` -/

/-- **The energy form on `H¹_Γ(Ω)`** as a continuous bilinear form, obtained by restricting
`TauCeti.PDE.energyFormH1L` along the closed-subspace inclusion. -/
def energyFormH1LVanishingOn
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (Γ : Set (EuclideanSpace ℝ ι)) :
    W1pVanishingOn mu Omega 2 Γ →L[ℝ] W1pVanishingOn mu Omega 2 Γ →L[ℝ] ℝ :=
  (energyFormH1L hcoeff).bilinearComp (W1pVanishingOn mu Omega 2 Γ).subtypeL
    (W1pVanishingOn mu Omega 2 Γ).subtypeL

-- Stated by `rfl` rather than by unfolding: the generated equation lemma of the definition is
-- expensive to type-check through the nested Sobolev subspace instances.
private theorem energyFormH1LVanishingOn_eq_bilinearComp
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    energyFormH1LVanishingOn hcoeff Γ = (energyFormH1L hcoeff).bilinearComp
      (W1pVanishingOn mu Omega 2 Γ).subtypeL (W1pVanishingOn mu Omega 2 Γ).subtypeL :=
  rfl

/-- The energy form on `H¹_Γ(Ω)` evaluates to `energyFormH1` on the underlying Sobolev
functions. -/
@[simp]
theorem energyFormH1LVanishingOn_apply
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (u v : W1pVanishingOn mu Omega 2 Γ) :
    energyFormH1LVanishingOn hcoeff Γ u v =
      energyFormH1 a b c (u : W1p mu Omega 2) (v : W1p mu Omega 2) := by
  rw [energyFormH1LVanishingOn_eq_bilinearComp, ContinuousLinearMap.bilinearComp_apply,
    energyFormH1L_apply]
  simp only [Submodule.subtypeL_apply]

/-- **A diagonal lower bound is coercivity.** A bound `C ‖w‖² ≤ B(w, w)` on `H¹_Γ(Ω)` with `0 < C`
makes the energy form coercive there, when the energy density is essentially bounded. -/
theorem isCoercive_energyFormH1LVanishingOn
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hC : 0 < C)
    (hlower : ∀ w : W1pVanishingOn mu Omega 2 Γ,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2)) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) := by
  refine ⟨C, hC, fun w => ?_⟩
  rw [energyFormH1LVanishingOn_apply]
  calc C * ‖w‖ * ‖w‖ = C * ‖w‖ ^ 2 := by ring
    _ ≤ _ := hlower w

/-! ### Reduction to `H¹_Γ(Ω)` -/

/-- If `u` solves the mixed problem `B(u, ·) = ℓ` with datum `g`, then `u - g ∈ H¹_Γ(Ω)` solves the
problem `B(w, ·) = ℓ - B(g, ·)`. -/
private theorem forall_energyFormH1LVanishingOn_mk_sub_eq_sub
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {g u : W1p mu Omega 2} {ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)}
    (hu : u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ)
    (hu' : ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v)
    (v : W1pVanishingOn mu Omega 2 Γ) :
    energyFormH1LVanishingOn hcoeff Γ ⟨u - g, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hu⟩ v =
      ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) := by
  rw [energyFormH1LVanishingOn_apply, Submodule.coe_mk, energyFormH1_sub_left hcoeff, hu' v]

/-- If `w ∈ H¹_Γ(Ω)` solves the problem `B(w, ·) = ℓ - B(g, ·)`, then `g + w` solves the mixed
problem `B(u, ·) = ℓ` with datum `g`. -/
private theorem add_coe_sub_mem_w1pVanishingOnSubmodule_and_forall_energyFormH1_eq
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {g : W1p mu Omega 2} {ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)}
    (w : W1pVanishingOn mu Omega 2 Γ)
    (hw : ∀ v : W1pVanishingOn mu Omega 2 Γ,
      energyFormH1LVanishingOn hcoeff Γ w v = ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2)) :
    g + (w : W1p mu Omega 2) - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1 a b c (g + (w : W1p mu Omega 2)) (v : W1p mu Omega 2) = ℓ v := by
  refine ⟨?_, fun v => ?_⟩
  · rw [add_sub_cancel_left, ← ClosedSubmodule.mem_toSubmodule_iff]
    exact w.property
  · rw [energyFormH1_add_left hcoeff, ← energyFormH1LVanishingOn_apply hcoeff, hw v,
      add_sub_cancel]

/-- **The mixed problem with datum `g` as a problem in `H¹_Γ(Ω)`.** Let the energy density be
essentially bounded. For `g ∈ H¹(Ω)` and `ℓ ∈ (H¹_Γ(Ω))*`, the problem `B(u, ·) = ℓ` on `H¹_Γ(Ω)`
with `u - g ∈ H¹_Γ(Ω)` has a solution `u` exactly when the problem `B(w, ·) = ℓ - B(g, ·)` has a
solution `w ∈ H¹_Γ(Ω)`; the two are related by `u = g + w`. -/
theorem exists_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_exists_w1pVanishingOn
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    (∃ u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) ↔
      ∃ w : W1pVanishingOn mu Omega 2 Γ, ∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1LVanishingOn hcoeff Γ w v =
          ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) :=
  ⟨fun ⟨_, hu, hu'⟩ => ⟨_, forall_energyFormH1LVanishingOn_mk_sub_eq_sub hcoeff hu hu'⟩,
    fun ⟨w, hw⟩ => ⟨g + w,
      add_coe_sub_mem_w1pVanishingOnSubmodule_and_forall_energyFormH1_eq hcoeff w hw⟩⟩

/-- **Unique solvability with datum `g`, reduced to `H¹_Γ(Ω)`.** Let the energy density be
essentially bounded. For `g ∈ H¹(Ω)` and `ℓ ∈ (H¹_Γ(Ω))*`, the problem `B(u, ·) = ℓ` on `H¹_Γ(Ω)`
with `u - g ∈ H¹_Γ(Ω)` has exactly one solution `u` exactly when the problem
`B(w, ·) = ℓ - B(g, ·)` has exactly one solution `w ∈ H¹_Γ(Ω)`. -/
theorem existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_iff_existsUnique
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    (∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u (v : W1p mu Omega 2) = ℓ v) ↔
      ∃! w : W1pVanishingOn mu Omega 2 Γ, ∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1LVanishingOn hcoeff Γ w v =
          ℓ v - energyFormH1 a b c g (v : W1p mu Omega 2) := by
  constructor
  · rintro ⟨u, ⟨hu, hu'⟩, huniq⟩
    refine ⟨_, forall_energyFormH1LVanishingOn_mk_sub_eq_sub hcoeff hu hu',
      fun w hw => Subtype.ext ?_⟩
    exact eq_sub_of_add_eq'
      (huniq _ (add_coe_sub_mem_w1pVanishingOnSubmodule_and_forall_energyFormH1_eq hcoeff w hw))
  · rintro ⟨w, hw, hwuniq⟩
    refine ⟨g + w, add_coe_sub_mem_w1pVanishingOnSubmodule_and_forall_energyFormH1_eq hcoeff w hw,
      fun u ⟨hu, hu'⟩ => ?_⟩
    rw [← hwuniq _ (forall_energyFormH1LVanishingOn_mk_sub_eq_sub hcoeff hu hu'), Submodule.coe_mk,
      add_sub_cancel]

/-! ### The solution operator -/

variable (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  (hcoercive : IsCoercive (energyFormH1LVanishingOn hcoeff Γ))

include hcoercive in
/-- The coercivity hypothesis, in the form of the abstract lifting construction. -/
private theorem isCoercive_bilinearComp :
    IsCoercive ((energyFormH1L hcoeff).bilinearComp (W1pVanishingOn mu Omega 2 Γ).subtypeL
      (W1pVanishingOn mu Omega 2 Γ).subtypeL) :=
  energyFormH1LVanishingOn_eq_bilinearComp hcoeff ▸ hcoercive

/-- **The solution map of the mixed problem.** For an essentially bounded energy density whose
energy form is coercive on `H¹_Γ(Ω)` it sends a Dirichlet datum `g ∈ H¹(Ω)` and a forcing
`ℓ ∈ (H¹_Γ(Ω))*` to the unique `u ∈ H¹(Ω)` with `u - g ∈ H¹_Γ(Ω)` and `B(u, v) = ℓ v` for every
`v ∈ H¹_Γ(Ω)`, and it is linear and bounded in the pair `(g, ℓ)`. It is characterized by
`TauCeti.PDE.mixedSolutionL_eq_iff`. -/
def mixedSolutionL :
    (W1p mu Omega 2 × StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) →L[ℝ] W1p mu Omega 2 :=
  (isCoercive_bilinearComp hcoeff hcoercive).solutionWithLifting

private theorem mixedSolutionL_eq :
    mixedSolutionL hcoeff hcoercive =
      (isCoercive_bilinearComp hcoeff hcoercive).solutionWithLifting :=
  rfl

/-- The solution of the mixed problem satisfies the weak equation against every test function
in `H¹_Γ(Ω)`. -/
@[simp]
theorem energyFormH1_mixedSolutionL (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) (v : W1pVanishingOn mu Omega 2 Γ) :
    energyFormH1 a b c (mixedSolutionL hcoeff hcoercive (g, ℓ)) v = ℓ v := by
  simpa only [mixedSolutionL_eq, energyFormH1L_apply, Submodule.subtypeL_apply] using
    (isCoercive_bilinearComp hcoeff hcoercive).apply_solutionWithLifting g ℓ v

/-- **Characterization of the solution of the mixed problem** by its Dirichlet datum and its weak
equation: `u` is the solution for `(g, ℓ)` exactly when `u - g ∈ H¹_Γ(Ω)` and `B(u, v) = ℓ v` for
every `v ∈ H¹_Γ(Ω)`. -/
theorem mixedSolutionL_eq_iff {g u : W1p mu Omega 2}
    {ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)} :
    mixedSolutionL hcoeff hcoercive (g, ℓ) = u ↔
      u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
        ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v := by
  rw [mixedSolutionL_eq, IsCoercive.solutionWithLifting_eq_iff]
  refine and_congr ⟨fun ⟨w, hw⟩ => ?_, fun h => ⟨⟨u - g, h⟩, rfl⟩⟩
    (forall_congr' fun v => by rw [energyFormH1L_apply, Submodule.subtypeL_apply])
  rw [← hw, Submodule.subtypeL_apply, ← ClosedSubmodule.mem_toSubmodule_iff]
  exact w.property

/-- The solution of the mixed problem has Dirichlet datum `g` on `Γ`: `u - g ∈ H¹_Γ(Ω)`. -/
theorem mixedSolutionL_sub_mem (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    mixedSolutionL hcoeff hcoercive (g, ℓ) - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ :=
  ((mixedSolutionL_eq_iff hcoeff hcoercive).1 rfl).1

include hcoercive in
/-- **The mixed problem with a coercive form.** For a divergence-form operator whose energy
density is essentially bounded and whose energy form is coercive on `H¹_Γ(Ω)`, every Dirichlet
datum `g ∈ H¹(Ω)` and every forcing `ℓ ∈ (H¹_Γ(Ω))*`, there is exactly one `u ∈ H¹(Ω)` with
`u - g ∈ H¹_Γ(Ω)` and

`B(u, v) = ℓ v` for every `v ∈ H¹_Γ(Ω)`.

This is the weak form of `L u = ℓ` in `Ω`, `u = g` on `Γ`, with the natural (conormal) boundary
condition on the rest of the boundary. -/
theorem existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v :=
  ⟨mixedSolutionL hcoeff hcoercive (g, ℓ), (mixedSolutionL_eq_iff hcoeff hcoercive).1 rfl,
    fun _ hu => ((mixedSolutionL_eq_iff hcoeff hcoercive).2 hu).symm⟩

/-! ### Dirichlet's principle -/

omit hcoercive in
include hcoeff in
/-- **Dirichlet's principle for the mixed problem.** Let the energy density be essentially bounded,
and let the energy form be symmetric on `H¹(Ω)` and nonnegative on `H¹_Γ(Ω)`. For a Dirichlet datum
`g ∈ H¹(Ω)` and a forcing `ℓ ∈ (H¹_Γ(Ω))*`, the energy `J(w) = B(g + w, g + w) / 2 - ℓ w` has a
minimum on `H¹_Γ(Ω)` at `w₀` exactly when `u = g + w₀` solves the mixed problem: `B(u, v) = ℓ v` for
every `v ∈ H¹_Γ(Ω)`.

The functions `g + w` run over the affine space `g + H¹_Γ(Ω)` of functions with Dirichlet datum
`g` on `Γ`, and `J(w) = B(g + w, g + w) / 2 - ℓ ((g + w) - g)`, so this says that the solutions are
the minimizers of `B(u, u) / 2 - ℓ (u - g)` over `g + H¹_Γ(Ω)`. With no drift and an almost
everywhere symmetric principal coefficient the symmetry hypothesis is
`TauCeti.PDE.energyFormH1_comm_of_isSymm_ae`. -/
theorem isMinOn_w1pVanishingOn_iff_forall_energyFormH1_eq
    (hsymm : ∀ v w : W1p mu Omega 2, energyFormH1 a b c v w = energyFormH1 a b c w v)
    (hnonneg : ∀ w : W1pVanishingOn mu Omega 2 Γ,
      0 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ))
    (w₀ : W1pVanishingOn mu Omega 2 Γ) :
    IsMinOn (fun w : W1pVanishingOn mu Omega 2 Γ =>
        energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
      univ w₀ ↔
      ∀ v : W1pVanishingOn mu Omega 2 Γ,
        energyFormH1 a b c (g + (w₀ : W1p mu Omega 2)) v = ℓ v := by
  simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using
    (energyFormH1L hcoeff).isMinOn_iff_forall_apply_eq (W1pVanishingOn mu Omega 2 Γ).subtypeL
      (fun v w => by simpa only [energyFormH1L_apply] using hsymm v w)
      (fun w => by simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using hnonneg w)
      g ℓ w₀

omit hcoercive in
include hcoeff in
open scoped Pointwise in
/-- **Dirichlet's principle for the mixed problem, over the affine space `g + H¹_Γ(Ω)`.** Let the
energy density be essentially bounded, let the energy form be symmetric on `H¹(Ω)` and nonnegative
on `H¹_Γ(Ω)`, and let `ℓ` be a bounded functional on all of `H¹(Ω)`. Among the functions `v ∈ H¹(Ω)`
with `v - g ∈ H¹_Γ(Ω)`, the energy `B(v, v) / 2 - ℓ v` has a minimum at `u` exactly when `u` solves
the mixed problem: `B(u, v) = ℓ v` for every `v ∈ H¹_Γ(Ω)`. -/
theorem isMinOn_setOf_sub_mem_w1pVanishingOnSubmodule_iff_forall_energyFormH1_eq
    (hsymm : ∀ v w : W1p mu Omega 2, energyFormH1 a b c v w = energyFormH1 a b c w v)
    (hnonneg : ∀ w : W1pVanishingOn mu Omega 2 Γ,
      0 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    (ℓ : StrongDual ℝ (W1p mu Omega 2)) {g u : W1p mu Omega 2}
    (hu : u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ) :
    IsMinOn (fun v : W1p mu Omega 2 => energyFormH1 a b c v v / 2 - ℓ v)
        {v | v - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ} u ↔
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v := by
  have hset : {v | v - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ} =
      g +ᵥ (W1pVanishingOn mu Omega 2 Γ : Set (W1p mu Omega 2)) := by
    ext v
    rw [Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
      SetLike.mem_coe, ClosedSubmodule.mem_toSubmodule_iff]
  -- The energy is half of `ContinuousLinearMap.quadraticEnergy`.
  have hJ : (fun v : W1p mu Omega 2 => energyFormH1 a b c v v / 2 - ℓ v) =
      fun v => (energyFormH1L hcoeff).quadraticEnergy ℓ v / 2 := by
    ext v
    rw [ContinuousLinearMap.quadraticEnergy_real_apply, energyFormH1L_apply]
    ring
  rw [hset, hJ]
  refine (isMinOn_iff.trans ?_).trans
    (((energyFormH1L hcoeff).isMinOn_quadraticEnergy_vadd_iff (ℓ := ℓ)
      (fun v w => (energyFormH1L_apply hcoeff v w).trans
        ((hsymm v w).trans (energyFormH1L_apply hcoeff w v).symm))
      (fun w hw => (energyFormH1L_apply hcoeff w w).symm ▸ hnonneg ⟨w, hw⟩)
      (hset.subst (motive := (u ∈ ·)) hu)).trans
    ⟨fun h v => (energyFormH1L_apply hcoeff u v).symm.trans (h v v.property),
      fun h w hw => (energyFormH1L_apply hcoeff u w).trans (h ⟨w, hw⟩)⟩)
  simp only [isMinOn_iff, div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2)]

/-- **Dirichlet's principle for a coercive symmetric form.** If the energy density is essentially
bounded and the energy form is symmetric on `H¹(Ω)` and coercive on `H¹_Γ(Ω)`, then `w₀ ∈ H¹_Γ(Ω)`
minimizes the energy `J(w) = B(g + w, g + w) / 2 - ℓ w` exactly when `g + w₀` is the solution of the
mixed problem for `(g, ℓ)`. -/
theorem isMinOn_iff_mixedSolutionL_eq
    (hsymm : ∀ v w : W1p mu Omega 2, energyFormH1 a b c v w = energyFormH1 a b c w v)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ))
    (w₀ : W1pVanishingOn mu Omega 2 Γ) :
    IsMinOn (fun w : W1pVanishingOn mu Omega 2 Γ =>
        energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
      univ w₀ ↔
      mixedSolutionL hcoeff hcoercive (g, ℓ) = g + (w₀ : W1p mu Omega 2) := by
  rw [mixedSolutionL_eq]
  simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using
    (isCoercive_bilinearComp hcoeff hcoercive).isMinOn_iff_solutionWithLifting_eq
      (fun v w => by simpa only [energyFormH1L_apply] using hsymm v w) g ℓ w₀

include hcoercive in
/-- **The energy of the mixed problem has exactly one minimizer.** If the energy density is
essentially bounded and the energy form is symmetric on `H¹(Ω)` and coercive on `H¹_Γ(Ω)`, then for
every Dirichlet datum `g ∈ H¹(Ω)` and every forcing `ℓ ∈ (H¹_Γ(Ω))*` the energy
`J(w) = B(g + w, g + w) / 2 - ℓ w` has exactly one minimizer `w₀` on `H¹_Γ(Ω)`, and `g + w₀` is the
solution of the mixed problem (`TauCeti.PDE.isMinOn_iff_mixedSolutionL_eq`). -/
theorem existsUnique_w1pVanishingOn_isMinOn_energyFormH1
    (hsymm : ∀ v w : W1p mu Omega 2, energyFormH1 a b c v w = energyFormH1 a b c w v)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ∃! w₀ : W1pVanishingOn mu Omega 2 Γ, IsMinOn (fun w : W1pVanishingOn mu Omega 2 Γ =>
      energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
        univ w₀ := by
  simp only [isMinOn_iff_mixedSolutionL_eq hcoeff hcoercive hsymm]
  refine ⟨⟨_, mixedSolutionL_sub_mem hcoeff hcoercive g ℓ⟩, (add_sub_cancel g _).symm,
    fun w hw => Subtype.ext (eq_sub_of_add_eq' hw.symm)⟩

variable (hC : 0 < C)
  (hlower : ∀ w : W1pVanishingOn mu Omega 2 Γ,
    C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))

include hC hlower

/-- **The energy estimate for the mixed problem.** Let the energy density be essentially bounded. If
`C ‖w‖² ≤ B(w, w)` on `H¹_Γ(Ω)` with `0 < C`, the solution `u` for `(g, ℓ)` satisfies
`‖u - g‖ ≤ (‖ℓ‖ + ‖B‖ ‖g‖) / C`, where `‖B‖` is the norm of the energy form as a bounded bilinear
form on `H¹(Ω)`. -/
theorem norm_mixedSolutionL_sub_le (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ‖mixedSolutionL hcoeff hcoercive (g, ℓ) - g‖ ≤ (‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖) / C := by
  have h := (isCoercive_bilinearComp hcoeff hcoercive).norm_solutionWithLifting_sub_le hC
    (fun w => by simpa only [energyFormH1L_apply, Submodule.subtypeL_apply] using hlower w) g ℓ
  rw [← mixedSolutionL_eq] at h
  refine h.trans ?_
  -- The inclusion `H¹_Γ(Ω) → H¹(Ω)` has norm at most one.
  calc ‖(W1pVanishingOn mu Omega 2 Γ).subtypeL‖ *
        ((‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖ * ‖(W1pVanishingOn mu Omega 2 Γ).subtypeL‖) / C)
      ≤ 1 * ((‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖ * 1) / C) := by
        gcongr <;> exact Submodule.norm_subtypeL_le _
    _ = (‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖) / C := by ring

/-- **The solution of the mixed problem depends boundedly on the data**:
`‖u‖ ≤ ‖g‖ + (‖ℓ‖ + ‖B‖ ‖g‖) / C` for a coercivity constant `C`. -/
theorem norm_mixedSolutionL_apply_le (g : W1p mu Omega 2)
    (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ‖mixedSolutionL hcoeff hcoercive (g, ℓ)‖ ≤
      ‖g‖ + (‖ℓ‖ + ‖energyFormH1L hcoeff‖ * ‖g‖) / C := by
  calc _ ≤ ‖mixedSolutionL hcoeff hcoercive (g, ℓ) - g‖ + ‖g‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith [norm_mixedSolutionL_sub_le hcoeff hcoercive hC hlower g ℓ]

omit hC hlower

/-! ### Sources of coercivity -/

namespace IsUniformlyEllipticAE

variable [DecidableEq ι] {lam Lam : ℝ}

/-- **Coercivity on `H¹_Γ(Ω)` from a mass floor, for an inverse-coercive principal coefficient.**
For a measurable inverse-coercive principal coefficient `a` with lower constant `λ`, a drift
vanishing almost everywhere on `Ω` and an essentially bounded mass coefficient with `c ≥ δ > 0`
almost everywhere on `Ω`, the energy form is coercive on `H¹_Γ(Ω)` for every `Γ`. The lower
bound with constant `min λ δ` is
`TauCeti.PDE.IsUniformlyEllipticAE.min_mul_norm_sq_le_energyFormH1_self_of_zero_drift`. -/
theorem isCoercive_energyFormH1LVanishingOn_of_mass_lower_bound {delta : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb : b =ᵐ[mu.restrict Omega] 0) (hdelta : 0 < delta)
    (hc_lower : ∀ᵐ x ∂mu.restrict Omega, delta ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) :=
  isCoercive_energyFormH1LVanishingOn hcoeff (lt_min h.pos hdelta) fun w =>
    h.min_mul_norm_sq_le_energyFormH1_self_of_zero_drift ha hcoeff hc hb hc_lower
      (w : W1p mu Omega 2)

/-- **Coercivity on `H¹_Γ(Ω)` from a Poincaré–Friedrichs inequality, for an inverse-coercive
principal coefficient.** For a measurable inverse-coercive principal coefficient `a` with lower
constant `λ`, a drift vanishing almost everywhere on `Ω` and an essentially bounded mass
coefficient `c ≥ 0` almost everywhere on `Ω`, if `‖u‖_{L²} ≤ P ‖∇u‖_{L²}` for every
`u ∈ H¹_Γ(Ω)`, the energy form is coercive on `H¹_Γ(Ω)`. The lower bound with
constant `λ / (P² + 1)` is
`TauCeti.PDE.IsUniformlyEllipticAE.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift`. -/
theorem isCoercive_energyFormH1LVanishingOn_of_poincare {P : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) :=
  isCoercive_energyFormH1LVanishingOn hcoeff (div_pos h.pos (by positivity)) fun w =>
    h.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift ha hcoeff hc hb hc_nonneg
      (hP _ w.property)

end IsUniformlyEllipticAE

namespace UniformlyEllipticOn

variable [DecidableEq ι] {lam Lam gamma : ℝ}

/-- **Coercivity on `H¹_Γ(Ω)` from a mass floor.** For a measurable uniformly elliptic principal
coefficient with constant `λ`, no drift and a bounded measurable mass coefficient with `0 < δ ≤ c`
on `Ω`, the energy form is coercive on `H¹_Γ(Ω)` for every `Γ`. The lower bound with
constant `min λ δ` is
`TauCeti.PDE.IsUniformlyEllipticAE.min_mul_norm_sq_le_energyFormH1_self_of_zero_drift`. -/
theorem isCoercive_energyFormH1LVanishingOn_of_mass_lower_bound {delta : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hdelta : 0 < delta) (hc_lower : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), delta ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) :=
  have hmem := ae_restrict_mem (μ := mu) Omega.isOpen.measurableSet
  (h.isUniformlyEllipticAE Omega.isOpen.measurableSet.nullMeasurableSet
    ).isCoercive_energyFormH1LVanishingOn_of_mass_lower_bound ha
    (memLp_top_of_bound hc gamma (hmem.mono hc_bound)) (hmem.mono hb_zero) hdelta
    (hmem.mono hc_lower) hcoeff

/-- **Coercivity on `H¹_Γ(Ω)` from a Poincaré–Friedrichs inequality.** For a measurable uniformly
elliptic principal coefficient with constant `λ`, no drift and a bounded measurable mass coefficient
`c ≥ 0`, if `‖u‖_{L²} ≤ P ‖∇u‖_{L²}` for every `u ∈ H¹_Γ(Ω)`, the energy form is coercive on
`H¹_Γ(Ω)`. The lower bound with constant `λ / (P² + 1)` is
`TauCeti.PDE.UniformlyEllipticOn.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift`. -/
theorem isCoercive_energyFormH1LVanishingOn_of_poincare {P : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_zero : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), b x = 0)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hc_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x)
    (hP : ∀ u ∈ w1pVanishingOnSubmodule mu Omega 2 Γ, ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega)) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) :=
  have hmem := ae_restrict_mem (μ := mu) Omega.isOpen.measurableSet
  (h.isUniformlyEllipticAE Omega.isOpen.measurableSet.nullMeasurableSet
    ).isCoercive_energyFormH1LVanishingOn_of_poincare ha
    (memLp_top_of_bound hc gamma (hmem.mono hc_bound)) (hmem.mono hb_zero)
    (hmem.mono hc_nonneg) hP hcoeff

end UniformlyEllipticOn

end Domain

/-! ### Connected Lipschitz domains of a Euclidean space -/

section IntrinsicLipschitz

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {Γ : Set (EuclideanSpace ℝ ι)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}

namespace IsUniformlyEllipticAE

/-- **Coercivity of the mixed problem on a connected Lipschitz domain.** Let `Ω` be a bounded
connected Lipschitz domain of `EuclideanSpace ℝ ι` and `μ` an additive Haar measure, and let `Γ`
meet the frontier of `Ω` in a set of positive `μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]`-measure. For
a measurable inverse-coercive principal coefficient `a` with lower constant `λ`, a drift vanishing
almost everywhere, and an essentially bounded mass coefficient `c ≥ 0`, the energy form is coercive
on `H¹_Γ(Ω)`. For a Poincaré–Friedrichs constant `P` of `(Ω, Γ)`, the lower bound with constant
`λ / (P² + 1)` is
`TauCeti.PDE.IsUniformlyEllipticAE.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift`. -/
theorem isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomain
    (hA : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb0 : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0) :
    IsCoercive (energyFormH1LVanishingOn hcoeff Γ) := by
  obtain ⟨P, -, hP⟩ :=
    W1p.exists_norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_isLipschitzDomain
      (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb hconn hΓ
  exact hA.isCoercive_energyFormH1LVanishingOn_of_poincare ha hc hb0 hc_nonneg hP hcoeff

/-- **The mixed problem on a connected Lipschitz domain.** Let `Ω` be a bounded connected Lipschitz
domain of `EuclideanSpace ℝ ι` and `μ` an additive Haar measure, and let `Γ` meet the frontier of
`Ω` in a set of positive `μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]`-measure. For a measurable
inverse-coercive principal coefficient `a`, a drift vanishing almost everywhere and an essentially
bounded mass coefficient `c ≥ 0`, every Dirichlet datum `g ∈ H¹(Ω)` and every forcing
`ℓ ∈ (H¹_Γ(Ω))*`, there is exactly one `u ∈ H¹(Ω)` with `u - g ∈ H¹_Γ(Ω)` and

`∫_Ω ⟨a ∇u, ∇v⟩ + c u v = ℓ v` for every `v ∈ H¹_Γ(Ω)`. -/
theorem existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomain
    (hA : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb0 : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v = ℓ v :=
  existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq hcoeff
    (hA.isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomain ha hc hb0 hc_nonneg hcoeff hΩ hb
      hconn hΓ) g ℓ

/-- **Dirichlet's principle for the mixed problem on a connected Lipschitz domain.** Let `Ω` be a
bounded connected Lipschitz domain of `EuclideanSpace ℝ ι` and `μ` an additive Haar measure, and let
`Γ` meet the frontier of `Ω` in a set of positive
`μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]`-measure. For a measurable inverse-coercive principal
coefficient `a`, symmetric almost everywhere, a drift vanishing almost everywhere and an
essentially bounded mass coefficient `c ≥ 0`, every Dirichlet datum `g ∈ H¹(Ω)` and every forcing
`ℓ ∈ (H¹_Γ(Ω))*`, the energy

`J(w) = (∫_Ω ⟨a ∇(g + w), ∇(g + w)⟩ + c (g + w)²) / 2 - ℓ w`

has exactly one minimizer `w₀` on `H¹_Γ(Ω)`, and `g + w₀` is the solution of the mixed problem
(`TauCeti.PDE.isMinOn_iff_mixedSolutionL_eq`). -/
theorem existsUnique_w1pVanishingOn_isMinOn_energyFormH1_of_isLipschitzDomain
    (hA : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_symm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm)
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb0 : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (g : W1p mu Omega 2) (ℓ : StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ)) :
    ∃! w₀ : W1pVanishingOn mu Omega 2 Γ, IsMinOn (fun w : W1pVanishingOn mu Omega 2 Γ =>
      energyFormH1 a b c (g + (w : W1p mu Omega 2)) (g + (w : W1p mu Omega 2)) / 2 - ℓ w)
        univ w₀ :=
  have hcoeff := hA.memLp_energyIntegrand_of_drift_ae_eq_zero ha hc hb0
  existsUnique_w1pVanishingOn_isMinOn_energyFormH1 hcoeff
    (hA.isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomain ha hc hb0 hc_nonneg hcoeff hΩ hb
      hconn hΓ) ((forall_energyFormH1_comm_iff hcoeff ha_symm).2 hb0) g ℓ

end IsUniformlyEllipticAE

end IntrinsicLipschitz

/-! ### Interior and conormal data

Throughout this section `ι` is nonempty, that is, the dimension is at least one. -/

section ConormalDatum

variable {ι : Type*} [Fintype ι] [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)} {Γ : Set (EuclideanSpace ℝ ι)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
  W1pVanishingOn.instNormedAddCommGroup W1pVanishingOn.instInnerProductSpace

/-- The functional `v ↦ ∫_Ω f v + ∫_{∂Ω \ Γ} h · T v dσ` on all of `H¹(Ω)`, whose restriction to
`H¹_Γ(Ω)` is the forcing `TauCeti.PDE.mixedForcingL` of the mixed problem. -/
private def dataForcingL (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    StrongDual ℝ (W1p mu Omega 2) :=
  Lp.pairingL f W1p.value + Lp.pairingL h ((Lp.restrictOfSubsetL sdiff_subset).comp
    (W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb))

private theorem dataForcingL_apply (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ)))
    (v : W1p mu Omega 2) :
    dataForcingL hΩ hb f h v = (∫ x in Omega, f x * W1p.value v x ∂mu) +
      ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
        W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb v y
          ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] := by
  simp only [dataForcingL, add_apply, Lp.pairingL_apply, ContinuousLinearMap.comp_apply]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_restrictOfSubsetL sdiff_subset
    (W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb v)]
    with y hy
  rw [hy]

/-- **The forcing of the mixed problem with interior and conormal data.** On a bounded Lipschitz
domain `Ω ⊆ EuclideanSpace ℝ ι`, with `σ = μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]` the
codimension-one Hausdorff (surface) measure on its frontier and `T` the trace
(`TauCeti.W1p.frontierTraceOfIsLipschitzDomain`), an interior datum `f ∈ L²(Ω)` and a conormal
datum `h ∈ L²(∂Ω \ Γ, σ)` give the bounded functional

`v ↦ ∫_Ω f v + ∫_{∂Ω \ Γ} h · T v dσ`

on `H¹_Γ(Ω)`, characterized by `TauCeti.PDE.mixedForcingL_apply` and bounded by
`TauCeti.PDE.norm_mixedForcingL_le`. -/
def mixedForcingL (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    StrongDual ℝ (W1pVanishingOn mu Omega 2 Γ) :=
  (dataForcingL hΩ hb f h).comp (W1pVanishingOn mu Omega 2 Γ).subtypeL

/-- The forcing of the mixed problem evaluates to `∫_Ω f v + ∫_{∂Ω \ Γ} h · T v dσ`. -/
@[simp]
theorem mixedForcingL_apply (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ)))
    (v : W1pVanishingOn mu Omega 2 Γ) :
    mixedForcingL hΩ hb f h v =
      (∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) +
        ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
          W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb
            (v : W1p mu Omega 2) y ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] := by
  rw [mixedForcingL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, dataForcingL_apply]

/-- **The forcing of the mixed problem is bounded by its data**, on a bounded Lipschitz domain:
`‖v ↦ ∫_Ω f v + ∫_{∂Ω \ Γ} h · T v‖ ≤ ‖f‖ + ‖T‖ ‖h‖`, for `T` the trace on `H¹(Ω)`. -/
theorem norm_mixedForcingL_le (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ‖mixedForcingL hΩ hb f h‖ ≤ ‖f‖ +
      ‖W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb‖ *
        ‖h‖ := by
  set T := W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb
  have hR : ‖(Lp.restrictOfSubsetL (sdiff_subset (t := Γ))).comp T‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      mul_le_of_le_one_left (norm_nonneg _) (Lp.norm_restrictOfSubsetL_le _)
  calc ‖mixedForcingL hΩ hb f h‖ ≤ ‖dataForcingL hΩ hb f h‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le _)
    _ ≤ ‖f‖ * 1 + ‖h‖ * ‖T‖ :=
        (norm_add_le _ _).trans <| add_le_add
          ((Lp.norm_pairingL_le _ _).trans (by gcongr; exact W1p.opNorm_value_le))
          ((Lp.norm_pairingL_le _ _).trans (by gcongr))
    _ = ‖f‖ + ‖T‖ * ‖h‖ := by ring

variable (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
  (hcoercive : IsCoercive (energyFormH1LVanishingOn hcoeff Γ))

include hcoercive in
/-- **The mixed problem with interior and conormal data.** Let `Ω ⊆ EuclideanSpace ℝ ι` be a
bounded Lipschitz domain, `σ = μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]` the codimension-one
Hausdorff (surface) measure on its frontier and `T` the trace. For a
divergence-form operator whose energy density is essentially bounded and whose energy form `B` is
coercive on `H¹_Γ(Ω)`, every Dirichlet datum `g ∈ H¹(Ω)`, interior datum `f ∈ L²(Ω)` and conormal
datum `h ∈ L²(∂Ω \ Γ, σ)`, there is exactly one `u ∈ H¹(Ω)` with `u - g ∈ H¹_Γ(Ω)` and

`B(u, v) = ∫_Ω f v + ∫_{∂Ω \ Γ} h · T v dσ` for every `v ∈ H¹_Γ(Ω)`.

This is the weak form of `L u = f` in `Ω`, `u = g` on `Γ` and conormal derivative `h` on the rest of
the boundary. -/
theorem
    existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_setIntegral_add_setIntegral
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (g : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v =
        (∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) +
          ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
            W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb
              (v : W1p mu Omega 2) y ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] := by
  simpa only [mixedForcingL_apply] using
    existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq hcoeff hcoercive g
      (mixedForcingL hΩ hb f h)

include hcoeff in
/-- **Dirichlet's principle for the mixed problem with interior and conormal data.** Let
`Ω ⊆ EuclideanSpace ℝ ι` be a bounded Lipschitz domain,
`σ = μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]` the codimension-one Hausdorff (surface) measure on its
frontier and `T` the trace. Let the energy density be essentially bounded, and let the energy form
`B` be symmetric on `H¹(Ω)` and nonnegative on `H¹_Γ(Ω)`. Among the functions `v ∈ H¹(Ω)` with
`v - g ∈ H¹_Γ(Ω)`, the energy

`B(v, v) / 2 - (∫_Ω f v + ∫_{∂Ω \ Γ} h · T v dσ)`

has a minimum at `u` exactly when `u` is a weak solution of the mixed problem with interior datum
`f ∈ L²(Ω)` and conormal datum `h ∈ L²(∂Ω \ Γ, σ)`. -/
theorem isMinOn_energyFormH1_sub_setIntegral_add_setIntegral_iff
    (hsymm : ∀ v w : W1p mu Omega 2, energyFormH1 a b c v w = energyFormH1 a b c w v)
    (hnonneg : ∀ w : W1pVanishingOn mu Omega 2 Γ,
      0 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ)))
    {g u : W1p mu Omega 2} (hu : u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ) :
    IsMinOn (fun v : W1p mu Omega 2 => energyFormH1 a b c v v / 2 -
        ((∫ x in Omega, f x * W1p.value v x ∂mu) +
          ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
            W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb v y
              ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]))
        {v | v - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ} u ↔
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v =
        (∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) +
          ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
            W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb
              (v : W1p mu Omega 2) y ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] := by
  simpa only [dataForcingL_apply] using
    isMinOn_setOf_sub_mem_w1pVanishingOnSubmodule_iff_forall_energyFormH1_eq hcoeff hsymm hnonneg
      (dataForcingL hΩ hb f h) hu

include hcoercive in
/-- **The energy of the mixed problem with interior and conormal data has exactly one minimizer, for
a coercive symmetric form.** Let `Ω ⊆ EuclideanSpace ℝ ι` be a bounded Lipschitz domain,
`σ = μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]` the codimension-one Hausdorff (surface) measure on its
frontier and `T` the trace. If the energy density is essentially bounded and the energy form `B` is
symmetric on `H¹(Ω)` and coercive on `H¹_Γ(Ω)`, then for every Dirichlet datum `g ∈ H¹(Ω)`, interior
datum `f ∈ L²(Ω)` and conormal datum `h ∈ L²(∂Ω \ Γ, σ)`, the energy

`B(v, v) / 2 - (∫_Ω f v + ∫_{∂Ω \ Γ} h · T v dσ)`

has exactly one minimizer among the `v ∈ H¹(Ω)` with `v - g ∈ H¹_Γ(Ω)`. By
`TauCeti.PDE.isMinOn_energyFormH1_sub_setIntegral_add_setIntegral_iff` it is the weak solution of
the mixed problem with these data. -/
theorem existsUnique_sub_mem_isMinOn_energyFormH1_sub_setIntegral_add_setIntegral
    (hsymm : ∀ v w : W1p mu Omega 2, energyFormH1 a b c v w = energyFormH1 a b c w v)
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (g : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      IsMinOn (fun v : W1p mu Omega 2 => energyFormH1 a b c v v / 2 -
        ((∫ x in Omega, f x * W1p.value v x ∂mu) +
          ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
            W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb v y
              ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]))
        {v | v - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ} u :=
  (existsUnique_congr fun _ => and_congr_right fun hu =>
    isMinOn_energyFormH1_sub_setIntegral_add_setIntegral_iff hcoeff hsymm
      (fun w => by simpa using hcoercive.apply_self_nonneg w) hΩ hb f h hu).2 <|
    existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_setIntegral_add_setIntegral
      hcoeff hcoercive hΩ hb g f h

/-- **The energy estimate for the mixed problem with interior and conormal data.** Let `Ω` be a
bounded Lipschitz domain and let the energy density be essentially bounded. If `C ‖w‖² ≤ B(w, w)` on
`H¹_Γ(Ω)` with `0 < C`, the solution `u` for the data `(g, f, h)` satisfies
`‖u - g‖ ≤ (‖f‖ + ‖T‖ ‖h‖ + ‖B‖ ‖g‖) / C`, where `T` is the trace on `H¹(Ω)` and `‖B‖` the norm of
the energy form as a bounded bilinear form on `H¹(Ω)`. -/
theorem norm_mixedSolutionL_mixedForcingL_sub_le {C : ℝ} (hC : 0 < C)
    (hlower : ∀ w : W1pVanishingOn mu Omega 2 Γ,
      C * ‖w‖ ^ 2 ≤ energyFormH1 a b c (w : W1p mu Omega 2) (w : W1p mu Omega 2))
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (g : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ‖mixedSolutionL hcoeff hcoercive (g, mixedForcingL hΩ hb f h) - g‖ ≤
      (‖f‖ + ‖W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ
        hb‖ * ‖h‖ + ‖energyFormH1L hcoeff‖ * ‖g‖) / C := by
  refine (norm_mixedSolutionL_sub_le hcoeff hcoercive hC hlower g _).trans ?_
  gcongr
  exact norm_mixedForcingL_le hΩ hb f h

namespace IsUniformlyEllipticAE

variable [DecidableEq ι] {lam Lam : ℝ}

/-- **The mixed problem with interior and conormal data on a connected Lipschitz domain.** Let `Ω`
be a bounded connected Lipschitz domain of `EuclideanSpace ℝ ι`, let `μ` be an additive Haar
measure, let `σ = μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]` be codimension-one Hausdorff (surface)
measure and `T` the trace, and let `Γ` meet the frontier of `Ω` in a set of positive `σ`-measure.
For a measurable inverse-coercive principal coefficient `a`, a drift vanishing almost everywhere and
an essentially bounded mass coefficient `c ≥ 0`, every Dirichlet datum `g ∈ H¹(Ω)`, interior datum
`f ∈ L²(Ω)` and conormal datum `h ∈ L²(∂Ω \ Γ, σ)`, there is exactly one `u ∈ H¹(Ω)` with
`u - g ∈ H¹_Γ(Ω)` and

`∫_Ω ⟨a ∇u, ∇v⟩ + c u v = ∫_Ω f v + ∫_{∂Ω \ Γ} h · T v dσ` for every `v ∈ H¹_Γ(Ω)`. -/
theorem
    existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_setIntegral_add_setIntegral
    (hA : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb0 : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (g : W1p mu Omega 2) (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v =
        (∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) +
          ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
            W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb
              (v : W1p mu Omega 2) y ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] := by
  simpa only [mixedForcingL_apply] using
    hA.existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_of_isLipschitzDomain
      ha hc hb0 hc_nonneg hcoeff hΩ hb hconn hΓ g (mixedForcingL hΩ hb f h)

/-- **The energy of the mixed problem with interior and conormal data has exactly one minimizer.**
Let `Ω` be a bounded connected Lipschitz domain of `EuclideanSpace ℝ ι`, let `μ` be an additive Haar
measure, let `σ = μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]` be codimension-one Hausdorff (surface)
measure and `T` the trace, and let `Γ` meet the frontier of `Ω` in a set of positive `σ`-measure.
For a measurable inverse-coercive principal coefficient `a`, symmetric almost everywhere, a drift
vanishing almost everywhere and an essentially bounded mass coefficient `c ≥ 0`, every Dirichlet
datum `g ∈ H¹(Ω)`, interior datum `f ∈ L²(Ω)` and conormal datum `h ∈ L²(∂Ω \ Γ, σ)`, the energy

`(∫_Ω ⟨a ∇v, ∇v⟩ + c v²) / 2 - (∫_Ω f v + ∫_{∂Ω \ Γ} h · T v dσ)`

has exactly one minimizer among the `v ∈ H¹(Ω)` with `v - g ∈ H¹_Γ(Ω)`. By
`TauCeti.PDE.isMinOn_energyFormH1_sub_setIntegral_add_setIntegral_iff` it is the weak solution of
the mixed problem with these data. -/
theorem existsUnique_sub_mem_isMinOn_energyFormH1_sub_setIntegral_add_setIntegral
    (hA : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (ha_symm : ∀ᵐ x ∂mu.restrict Omega, (a x).IsSymm)
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb0 : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hΩ : (Omega : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (g : W1p mu Omega 2) (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ∃! u : W1p mu Omega 2, u - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ ∧
      IsMinOn (fun v : W1p mu Omega 2 => energyFormH1 a b c v v / 2 -
        ((∫ x in Omega, f x * W1p.value v x ∂mu) +
          ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
            W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top hΩ hb v y
              ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]))
        {v | v - g ∈ w1pVanishingOnSubmodule mu Omega 2 Γ} u :=
  have hcoeff := hA.memLp_energyIntegrand_of_drift_ae_eq_zero ha hc hb0
  PDE.existsUnique_sub_mem_isMinOn_energyFormH1_sub_setIntegral_add_setIntegral hcoeff
    (hA.isCoercive_energyFormH1LVanishingOn_of_isLipschitzDomain ha hc hb0 hc_nonneg hcoeff hΩ hb
      hconn hΓ) ((forall_energyFormH1_comm_iff hcoeff ha_symm).2 hb0) hΩ hb g f h

/-- **The mixed problem with a Dirichlet condition on the trace.** Let `Ω` be a bounded connected
open subset of `EuclideanSpace ℝ ι`, let `μ` be an additive Haar measure, let
`σ = μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1]` be codimension-one Hausdorff (surface) measure and `T`
the trace, and let `Γ` be an admissible boundary part of `Ω` (`Set.IsAdmissibleBoundaryPart`), so
that `Ω` is a Lipschitz domain, of positive `σ`-measure. For a measurable inverse-coercive principal
coefficient `a`, a drift vanishing almost everywhere and an essentially bounded mass coefficient
`c ≥ 0`, every Dirichlet datum `g ∈ H¹(Ω)`, interior datum `f ∈ L²(Ω)` and conormal datum
`h ∈ L²(∂Ω \ Γ, σ)`, there is exactly one `u ∈ H¹(Ω)` with `T u = T g` `σ`-almost everywhere on `Γ`
and

`∫_Ω ⟨a ∇u, ∇v⟩ + c u v = ∫_Ω f v + ∫_{∂Ω \ Γ} h · T v dσ` for every `v ∈ H¹_Γ(Ω)`.

By the trace characterization of `H¹_Γ(Ω)` for admissible `Γ`, the Dirichlet condition on the
trace is the condition `u - g ∈ H¹_Γ(Ω)` of the weak formulation. -/
theorem existsUnique_frontierTraceOfIsLipschitzDomain_ae_eq_forall_energyFormH1_eq
    {E'' : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [MeasurableSpace E'']
    [BorelSpace E'']
    (hA : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb0 : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hΓadm : (Omega : Set (EuclideanSpace ℝ ι)).IsAdmissibleBoundaryPart Γ E E'')
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hΓ : (μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι))
      (Γ ∩ frontier (Omega : Set (EuclideanSpace ℝ ι))) ≠ 0)
    (g : W1p mu Omega 2) (f : Lp ℝ 2 (mu.restrict Omega))
    (h : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
      (frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ))) :
    ∃! u : W1p mu Omega 2,
      W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΓadm.isLipschitzDomain hb u =ᵐ[
        ((μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] : Measure (EuclideanSpace ℝ ι)).restrict
          (frontier (Omega : Set (EuclideanSpace ℝ ι)))).restrict Γ]
        W1p.frontierTraceOfIsLipschitzDomain ENNReal.ofNat_ne_top hΓadm.isLipschitzDomain hb g ∧
      ∀ v : W1pVanishingOn mu Omega 2 Γ, energyFormH1 a b c u v =
        (∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) +
          ∫ y in frontier (Omega : Set (EuclideanSpace ℝ ι)) \ Γ, h y *
            W1p.frontierTraceOfIsLipschitzDomain (mu := mu) (p := 2) ENNReal.ofNat_ne_top
              hΓadm.isLipschitzDomain hb (v : W1p mu Omega 2) y
                ∂μHE[finrank ℝ (EuclideanSpace ℝ ι) - 1] := by
  simpa only [hΓadm.sub_mem_w1pVanishingOnSubmodule_iff_frontierTraceOfIsLipschitzDomain_ae_eq
    (p := 2) ENNReal.ofNat_ne_top hb] using
    existsUnique_sub_mem_w1pVanishingOnSubmodule_forall_energyFormH1_eq_setIntegral_add_setIntegral
      hA ha hc hb0 hc_nonneg hcoeff hΓadm.isLipschitzDomain hb hconn hΓ g f h

end IsUniformlyEllipticAE

end ConormalDatum

end PDE

end TauCeti
