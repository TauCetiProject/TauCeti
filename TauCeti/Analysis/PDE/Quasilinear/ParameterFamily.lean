/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import TauCeti.Analysis.PDE.Quasilinear.ContinuousFrozenSolution
import TauCeti.Analysis.PDE.Quasilinear.Stability
import TauCeti.Topology.Semicontinuity.Hemicontinuity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Parameter families of quasilinear problems

Let `Ω ⊆ ℝⁿ⁺¹` be a bounded open set and let `η` range over a topological space `P` of
parameters. For each `η` consider the quasilinear Dirichlet problem

`-div (A_η(x, u) ∇u) = ℓ_η` in `Ω`, `u - g_η ∈ H¹₀(Ω)`,

with Carathéodory coefficients `A_η`, uniformly elliptic and bounded with constants `λ, Λ` common
to all the parameters, boundary values `g_η ∈ H¹(Ω)` and forcings `ℓ_η ∈ H⁻¹(Ω)`. Each problem has
a weak solution (`TauCeti.PDE.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq`),
but uniqueness is not assumed, so there need be no solution map `η ↦ u_η` to be continuous. What
depends continuously on the parameter is the set `S(η)` of the solutions of the `η`-th problem.
This file proves, for data depending continuously on the parameter:

* **Upper hemicontinuity** (in the `TauCeti.PDE` namespace,
  `upperHemicontinuousWithinAt_setOf_forall_energyFormH1_quasilinear_eq`). Suppose that `A_η → A_η₀`
  locally uniformly in the second variable for almost every `x ∈ Ω`, and that `g_η → g_η₀` in
  `H¹(Ω)` and `ℓ_η → ℓ_η₀` in `H⁻¹(Ω)`, as `η → η₀` within `s`. Then `S` is upper hemicontinuous at
  `η₀` within `s`: every open subset of `H¹(Ω)` containing `S(η₀)` contains `S(η)` for all `η ∈ s`
  near `η₀`.
* **Compactness** (`TauCeti.PDE.isCompact_biUnion_setOf_forall_energyFormH1_quasilinear_eq`). For a
  compact set `K` of parameters, the solutions of all the problems with parameters in `K`,
  `⋃ η ∈ K, S(η)`, form a compact subset of `H¹(Ω)`.

On a bounded Lipschitz domain, with forcings `ℓ_η φ = ∫_Ω f_η φ - ∫_Ω F_η · ∇φ` whose data
`f_η ∈ Lʳ(Ω)` and `F_η ∈ L^q(Ω; ℝⁿ⁺¹)` are bounded in norm by one constant, `r > (n + 1)/2`,
`q > n + 1`, and with boundary values bounded and Lipschitz with common constants, every solution
has a representative continuous on `closure Ω`. The same two statements hold for the sets of these
representatives in `C(closure Ω)`, with its uniform norm
(`upperHemicontinuousWithinAt_setOf_exists_forall_energyFormH1_quasilinear_eq` and
`isCompact_biUnion_setOf_exists_forall_energyFormH1_quasilinear_eq`, in the `TauCeti.PDE`
namespace). There the common bounds on the data give one Hölder bound for all the solutions, by
the global Hölder estimate, and with it convergence in the uniform norm.

When the coefficients are moreover Lipschitz in the second variable, each problem has exactly one
solution (`TauCeti.PDE.eq_of_forall_energyFormH1_quasilinear_eq_of_subset_ball`), and upper
hemicontinuity of `η ↦ {u_η}` is continuity of `η ↦ u_η`
(`upperHemicontinuousWithinAt_singleton_iff`).

## The argument

Upper hemicontinuity is checked along sequences of parameters: if some open `U ⊇ S(η₀)` missed
infinitely many `S(η)`, a sequence of parameters `ηₖ → η₀` in `s` would have `S(ηₖ) ⊄ U` for every
`k`, against the stability theorem for sequences of problems
(`TauCeti.PDE.eventually_setOf_forall_energyFormH1_quasilinear_eq_subset`, and
`TauCeti.PDE.eventually_setOf_exists_forall_energyFormH1_quasilinear_eq_subset` in
`C(closure Ω)`). The parameter space need not be metrizable: it suffices that the neighbourhood
filter of `η₀` within `s` is countably generated, as it is in a first-countable space.

Each `S(η)` is compact (`TauCeti.PDE.isCompact_setOf_forall_energyFormH1_quasilinear_eq`; in
`C(closure Ω)`, `TauCeti.PDE.isCompact_fixedPoints_continuousFrozenSolution` with
`TauCeti.PDE.isFixedPt_continuousFrozenSolution_iff`), and an upper hemicontinuous correspondence
with compact values maps compact sets to compact sets
(`IsCompact.biUnion_of_upperHemicontinuousOn`).

## References

* M. Chipot, *Elliptic Equations: An Introductory Course*, Birkhäuser, 2009, Section 11.2 (the
  compactness argument for quasilinear equations).
* C. D. Aliprantis, K. C. Border, *Infinite Dimensional Analysis*, 3rd ed., Springer, 2006,
  Lemma 17.8 (compact images under upper hemicontinuous correspondences).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal RealInnerProductSpace Topology

namespace TauCeti

namespace PDE

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {P : Type*} [TopologicalSpace P]
  {A : P → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {g : P → W1p volume Omega 2} {ℓ : P → StrongDual ℝ (W1p0 volume Omega 2)} {lam Lam : ℝ}
  {s K : Set P} {η₀ : P}

/-! ### Solution sets in `H¹(Ω)` -/

/-- **Upper hemicontinuity of the solution set in the parameter.** Let `Ω ⊆ ℝⁿ⁺¹` be a bounded
open set. Let `A_η`, `η ∈ s`, be Carathéodory coefficients on `Ω`, uniformly elliptic and bounded
with common constants `λ, Λ`, converging as `η → η₀` within `s`, for almost every `x ∈ Ω`, locally
uniformly in the second variable to a coefficient `A_η₀` with the same bounds. Let the boundary
values `g_η ∈ H¹(Ω)` and the forcings `ℓ_η ∈ H⁻¹(Ω)` be continuous at `η₀` within `s`. Then the
set of the weak solutions `u ∈ H¹(Ω)` of

`-div (A_η(x, u) ∇u) = ℓ_η` in `Ω`, `u - g_η ∈ H¹₀(Ω)`

is upper hemicontinuous in `η` at `η₀` within `s`: every open subset of `H¹(Ω)` containing the
solutions for `η₀` contains those for every `η ∈ s` near `η₀`. -/
theorem upperHemicontinuousWithinAt_setOf_forall_energyFormH1_quasilinear_eq
    [(𝓝[s] η₀).IsCountablyGenerated]
    (hA₀ : ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η₀ x t) lam Lam)
    (hA : ∀ η ∈ s, ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η x t) lam Lam)
    (hAm : ∀ η ∈ s, ∀ t, AEStronglyMeasurable (fun x => A η x t) (volume.restrict Omega))
    (hAc : ∀ η ∈ s, ∀ᵐ x ∂volume.restrict Omega, Continuous (A η x))
    (hAlim : ∀ᵐ x ∂volume.restrict Omega,
      TendstoLocallyUniformly (fun η => A η x) (A η₀ x) (𝓝[s] η₀))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hg : ContinuousWithinAt g s η₀) (hℓ : ContinuousWithinAt ℓ s η₀) :
    UpperHemicontinuousWithinAt (fun η => {u : W1p volume Omega 2 |
      u - g η ∈ w1p0Submodule volume Omega 2 ∧
        ∀ φ : W1p0 volume Omega 2,
          energyFormH1 (fun x => A η x (W1p.value u x)) 0 0 u φ = ℓ η φ}) s η₀ := by
  refine upperHemicontinuousWithinAt_iff_forall_isOpen.2 fun U hU hSU => ?_
  by_contra h
  -- Otherwise parameters `ηₖ ∈ s` tending to `η₀` have solutions outside `U`.
  obtain ⟨η, hη, hηU⟩ :=
    exists_seq_forall_of_frequently ((not_eventually.1 h).and_eventually self_mem_nhdsWithin)
  -- The stability theorem for the sequence of problems puts them in `U` eventually.
  obtain ⟨k, hk⟩ := (eventually_setOf_forall_energyFormH1_quasilinear_eq_subset
    (An := fun k => A (η k)) (gn := fun k => g (η k)) (ℓn := fun k => ℓ (η k)) hA₀
    (fun k => hA _ (hηU k).2) (fun k => hAm _ (hηU k).2) (fun k => hAc _ (hηU k).2)
    (hAlim.mono fun _ hx => hx.comp_tendsto hη) hΩ (hg.tendsto.comp hη) (hℓ.tendsto.comp hη) hU
    hSU).exists
  exact (hηU k).1 hk

/-- **Compactness of the solutions over a compact set of parameters.** Let `Ω ⊆ ℝⁿ⁺¹` be a
bounded open set, let `K` be a compact subset of a first-countable space of parameters, and let
`A_η`, `η ∈ K`, be Carathéodory coefficients on `Ω`, uniformly elliptic and bounded with common
constants `λ, Λ`, depending continuously on `η ∈ K` in the sense that `A_η → A_η₀` as `η → η₀`
within `K`, for almost every `x ∈ Ω`, locally uniformly in the second variable. Let the boundary
values `g_η ∈ H¹(Ω)` and the forcings `ℓ_η ∈ H⁻¹(Ω)` be continuous on `K`. Then the weak solutions
`u ∈ H¹(Ω)` of the problems

`-div (A_η(x, u) ∇u) = ℓ_η` in `Ω`, `u - g_η ∈ H¹₀(Ω)`,

with `η ∈ K` form a compact subset of `H¹(Ω)`. -/
theorem isCompact_biUnion_setOf_forall_energyFormH1_quasilinear_eq [FirstCountableTopology P]
    (hK : IsCompact K)
    (hA : ∀ η ∈ K, ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η x t) lam Lam)
    (hAm : ∀ η ∈ K, ∀ t, AEStronglyMeasurable (fun x => A η x t) (volume.restrict Omega))
    (hAc : ∀ η ∈ K, ∀ᵐ x ∂volume.restrict Omega, Continuous (A η x))
    (hAlim : ∀ η₀ ∈ K, ∀ᵐ x ∂volume.restrict Omega,
      TendstoLocallyUniformly (fun η => A η x) (A η₀ x) (𝓝[K] η₀))
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hg : ContinuousOn g K) (hℓ : ContinuousOn ℓ K) :
    IsCompact (⋃ η ∈ K, {u : W1p volume Omega 2 |
      u - g η ∈ w1p0Submodule volume Omega 2 ∧
        ∀ φ : W1p0 volume Omega 2,
          energyFormH1 (fun x => A η x (W1p.value u x)) 0 0 u φ = ℓ η φ}) :=
  hK.biUnion_of_upperHemicontinuousOn
    (fun η₀ hη₀ => upperHemicontinuousWithinAt_setOf_forall_energyFormH1_quasilinear_eq
      (hA η₀ hη₀) hA hAm hAc (hAlim η₀ hη₀) hΩ (hg η₀ hη₀) (hℓ η₀ hη₀))
    fun η hη => isCompact_setOf_forall_energyFormH1_quasilinear_eq (hA η hη) (hAm η hη) (hAc η hη)
      hΩ (g η) (ℓ η)

/-! ### Continuous solutions in `C(closure Ω)` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : P → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
  {F : P → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {G : P → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {r q M K₀ K₁ : ℝ≥0}

/-- **Upper hemicontinuity in `C(closure Ω)` of the continuous solutions.** Let `Ω ⊆ ℝⁿ⁺¹` be a
bounded Lipschitz domain, let `r > 1` with `r > (n + 1)/2`, and let `q > 2` with `q > n + 1`. Let
`A_η`, `η ∈ s`, be Carathéodory coefficients on `Ω`, uniformly elliptic and bounded with common
constants `λ, Λ`, converging as `η → η₀` within `s`, for almost every `x ∈ Ω`, locally uniformly in
the second variable to a coefficient `A_η₀` with the same bounds. Let the forcings
`ℓ_η φ = ∫_Ω f_η φ - ∫_Ω F_η · ∇φ` be continuous at `η₀` within `s` in `H⁻¹(Ω)`, with
`‖f_η‖_{Lʳ(Ω)}` and `‖F_η‖_{L^q(Ω)}` bounded by one constant `M`, and let the boundary values
`g_η` be continuous at `η₀` within `s` in `H¹(Ω)`, with values `G_η` bounded by one constant `K₀`
and Lipschitz on `Ω` with one constant `K₁`.

Then the set of the continuous representatives `v ∈ C(closure Ω)` of the weak solutions of

`-div (A_η(x, u) ∇u) = ℓ_η` in `Ω`, `u - g_η ∈ H¹₀(Ω)`

is upper hemicontinuous in `η` at `η₀` within `s`: every open subset of `C(closure Ω)` containing
those for `η₀` contains those for every `η ∈ s` near `η₀`. -/
theorem upperHemicontinuousWithinAt_setOf_exists_forall_energyFormH1_quasilinear_eq
    [(𝓝[s] η₀).IsCountablyGenerated]
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hr : 1 < r) (hrn : (n + 1 : ℝ) < 2 * r) (hq : 2 < (q : ℝ)) (hqn : (n + 1 : ℝ) < q)
    (hA₀ : ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η₀ x t) lam Lam)
    (hA : ∀ η ∈ s, ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η x t) lam Lam)
    (hAm : ∀ η ∈ s, ∀ t, AEStronglyMeasurable (fun x => A η x t) (volume.restrict Omega))
    (hAc : ∀ η ∈ s, ∀ᵐ x ∂volume.restrict Omega, Continuous (A η x))
    (hAlim : ∀ᵐ x ∂volume.restrict Omega,
      TendstoLocallyUniformly (fun η => A η x) (A η₀ x) (𝓝[s] η₀))
    (hf : ∀ η ∈ s, MemLp (f η) r (volume.restrict Omega))
    (hF : ∀ η ∈ s, MemLp (F η) q (volume.restrict Omega))
    (hfM : ∀ η ∈ s, eLpNorm (f η) r (volume.restrict Omega) ≤ M)
    (hFM : ∀ η ∈ s, eLpNorm (F η) q (volume.restrict Omega) ≤ M)
    (hℓf : ∀ η ∈ s, ∀ φ : W1p0 volume Omega 2,
      ℓ η φ = ∫ x in Omega, f η x * W1p.value (φ : W1p volume Omega 2) x ∂volume -
        ∫ x in Omega, ⟪F η x, W1p.gradient (φ : W1p volume Omega 2) x⟫ ∂volume)
    (hℓ : ContinuousWithinAt ℓ s η₀)
    (hgG : ∀ η ∈ s, W1p.value (g η) =ᵐ[volume.restrict Omega] G η)
    (hG : ∀ η ∈ s, LipschitzOnWith K₁ (G η) (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hG0 : ∀ η ∈ s, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |G η x| ≤ K₀)
    (hg : ContinuousWithinAt g s η₀) :
    UpperHemicontinuousWithinAt (fun η =>
      {v : closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →ᵇ ℝ | ∃ u : W1p volume Omega 2,
        (u - g η ∈ w1p0Submodule volume Omega 2 ∧
          ∀ φ : W1p0 volume Omega 2,
            energyFormH1 (fun x => A η x (W1p.value u x)) 0 0 u φ = ℓ η φ) ∧
        ∀ᵐ x ∂volume.restrict Omega,
          ∀ hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            v ⟨x, hx⟩ = W1p.value u x}) s η₀ := by
  refine upperHemicontinuousWithinAt_iff_forall_isOpen.2 fun U hU hSU => ?_
  by_contra h
  -- Otherwise parameters `ηₖ ∈ s` tending to `η₀` have continuous solutions outside `U`.
  obtain ⟨η, hη, hηU⟩ :=
    exists_seq_forall_of_frequently ((not_eventually.1 h).and_eventually self_mem_nhdsWithin)
  -- The stability theorem for the sequence of problems puts them in `U` eventually.
  obtain ⟨k, hk⟩ := (eventually_setOf_exists_forall_energyFormH1_quasilinear_eq_subset
    (An := fun k => A (η k)) (fn := fun k => f (η k)) (Fn := fun k => F (η k))
    (gn := fun k => g (η k)) (Gn := fun k => G (η k)) (ℓn := fun k => ℓ (η k)) hΩ hb hr hrn hq
    hqn hA₀ (fun k => hA _ (hηU k).2) (fun k => hAm _ (hηU k).2) (fun k => hAc _ (hηU k).2)
    (hAlim.mono fun _ hx => hx.comp_tendsto hη) (fun k => hf _ (hηU k).2)
    (fun k => hF _ (hηU k).2) (fun k => hfM _ (hηU k).2) (fun k => hFM _ (hηU k).2)
    (fun k => hℓf _ (hηU k).2) (hℓ.tendsto.comp hη) (fun k => hgG _ (hηU k).2)
    (fun k => hG _ (hηU k).2) (fun k => hG0 _ (hηU k).2) (hg.tendsto.comp hη) hU hSU).exists
  exact (hηU k).1 hk

/-- **Compactness in `C(closure Ω)` of the continuous solutions over a compact set of
parameters.** Let `Ω ⊆ ℝⁿ⁺¹` be a bounded Lipschitz domain, let `r > 1` with `r > (n + 1)/2`, let
`q > 2` with `q > n + 1`, and let `K` be a compact subset of a first-countable space of parameters.
Let `A_η`, `η ∈ K`, be Carathéodory coefficients on `Ω`, uniformly elliptic and bounded with common
constants `λ, Λ`, such that `A_η → A_η₀` as `η → η₀` within `K`, for almost every `x ∈ Ω`, locally
uniformly in the second variable. Let the forcings `ℓ_η φ = ∫_Ω f_η φ - ∫_Ω F_η · ∇φ` be continuous
on `K` in `H⁻¹(Ω)`, with `‖f_η‖_{Lʳ(Ω)}` and `‖F_η‖_{L^q(Ω)}` bounded by one constant `M`, and let
the boundary values `g_η` be continuous on `K` in `H¹(Ω)`, with values `G_η` bounded by one constant
`K₀` and Lipschitz on `Ω` with one constant `K₁`.

Then the continuous representatives `v ∈ C(closure Ω)` of the weak solutions of the problems

`-div (A_η(x, u) ∇u) = ℓ_η` in `Ω`, `u - g_η ∈ H¹₀(Ω)`,

with `η ∈ K` form a compact subset of `C(closure Ω)`. -/
theorem isCompact_biUnion_setOf_exists_forall_energyFormH1_quasilinear_eq
    [FirstCountableTopology P] (hK : IsCompact K)
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hr : 1 < r) (hrn : (n + 1 : ℝ) < 2 * r) (hq : 2 < (q : ℝ)) (hqn : (n + 1 : ℝ) < q)
    (hA : ∀ η ∈ K, ∀ t, UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (fun x => A η x t) lam Lam)
    (hAm : ∀ η ∈ K, ∀ t, AEStronglyMeasurable (fun x => A η x t) (volume.restrict Omega))
    (hAc : ∀ η ∈ K, ∀ᵐ x ∂volume.restrict Omega, Continuous (A η x))
    (hAlim : ∀ η₀ ∈ K, ∀ᵐ x ∂volume.restrict Omega,
      TendstoLocallyUniformly (fun η => A η x) (A η₀ x) (𝓝[K] η₀))
    (hf : ∀ η ∈ K, MemLp (f η) r (volume.restrict Omega))
    (hF : ∀ η ∈ K, MemLp (F η) q (volume.restrict Omega))
    (hfM : ∀ η ∈ K, eLpNorm (f η) r (volume.restrict Omega) ≤ M)
    (hFM : ∀ η ∈ K, eLpNorm (F η) q (volume.restrict Omega) ≤ M)
    (hℓf : ∀ η ∈ K, ∀ φ : W1p0 volume Omega 2,
      ℓ η φ = ∫ x in Omega, f η x * W1p.value (φ : W1p volume Omega 2) x ∂volume -
        ∫ x in Omega, ⟪F η x, W1p.gradient (φ : W1p volume Omega 2) x⟫ ∂volume)
    (hℓ : ContinuousOn ℓ K)
    (hgG : ∀ η ∈ K, W1p.value (g η) =ᵐ[volume.restrict Omega] G η)
    (hG : ∀ η ∈ K, LipschitzOnWith K₁ (G η) (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hG0 : ∀ η ∈ K, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |G η x| ≤ K₀)
    (hg : ContinuousOn g K) :
    IsCompact (⋃ η ∈ K,
      {v : closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) →ᵇ ℝ | ∃ u : W1p volume Omega 2,
        (u - g η ∈ w1p0Submodule volume Omega 2 ∧
          ∀ φ : W1p0 volume Omega 2,
            energyFormH1 (fun x => A η x (W1p.value u x)) 0 0 u φ = ℓ η φ) ∧
        ∀ᵐ x ∂volume.restrict Omega,
          ∀ hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            v ⟨x, hx⟩ = W1p.value u x}) := by
  refine hK.biUnion_of_upperHemicontinuousOn
    (fun η₀ hη₀ => upperHemicontinuousWithinAt_setOf_exists_forall_energyFormH1_quasilinear_eq hΩ
      hb hr hrn hq hqn (hA η₀ hη₀) hA hAm hAc (hAlim η₀ hη₀) hf hF hfM hFM hℓf (hℓ η₀ hη₀) hgG hG
      hG0 (hg η₀ hη₀)) fun η hη => ?_
  -- The continuous solutions of one problem are the fixed points of its frozen-coefficient map.
  convert isCompact_fixedPoints_continuousFrozenSolution hΩ hb hr hrn hq hqn (hA η hη) (hAm η hη)
    (hAc η hη) (hf η hη) (hF η hη) (hℓf η hη) (hgG η hη) (hG η hη) (hG0 η hη) using 1
  ext v
  rw [Function.mem_fixedPoints, isFixedPt_continuousFrozenSolution_iff hΩ hb hr hrn hq hqn
    (hA η hη) (hAm η hη) (hAc η hη) (hf η hη) (hF η hη) (hℓf η hη) (hgG η hη) (hG η hη) (hG0 η hη)]
  simp only [mem_ofPred_eq, and_assoc]

end PDE

end TauCeti
