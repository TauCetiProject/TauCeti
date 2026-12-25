/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Topology.MetricSpace.Bounded

/-!
# From continuously differentiable boundary graphs to Lipschitz charts

A boundary described in rigid coordinates by a `C¹` graph is locally Lipschitz. More precisely,
every constant strictly larger than the norm of the derivative at the chart centre is a
Lipschitz constant after shrinking the tangential radius. The normal radius and rigid
coordinates need not change. The locally defined graph is extended to the whole tangential
space, as required by `Set.IsLipschitzChartWith`, without changing its Lipschitz constant.

The domain comparison accepts local graph descriptions directly, rather than introducing
another boundary-regularity predicate. In coordinates tangent to a `C¹` boundary, the graph
has derivative zero at the centre. Such descriptions give `Set.IsLipschitzDomainWith` with
any prescribed positive Lipschitz constant. The chart radii may depend on the boundary point;
neither boundedness of the domain nor compactness of its boundary is needed for this comparison.
In arbitrary rigid coordinates, `C¹` graphs at every frontier point give `Set.IsLipschitzDomain`,
with constants depending on the point (`TauCeti.isLipschitzDomain_of_contDiffAt`).
When the frontier is compact, `C¹` graphs at every frontier point, with no bound on their
derivatives, already give a Lipschitz domain with some uniform constant
(`TauCeti.exists_isLipschitzDomainWith_of_contDiffAt`), since finitely many charts cover the
frontier; this applies to every bounded open set with `C¹` boundary when `E` is
finite-dimensional (`TauCeti.exists_isLipschitzDomainWith_of_isBounded_of_contDiff`).
A `Cⁿ` boundary with `n ≥ 2` is a `C^{1,1}` boundary, whose graphs are differentiable with locally
Lipschitz derivative (`TauCeti.locallyLipschitz_fderiv_graph_of_contDiff_graph`), and a bounded
open set with `C^{1,1}` boundary is a Lipschitz domain as well
(`TauCeti.exists_isLipschitzDomainWith_of_isBounded_of_locallyLipschitz_fderiv`).

The analytic inputs are Mathlib's
`ContDiffAt.exists_lipschitzOnWith_of_nnNorm_lt` and `LipschitzOnWith.extend_real`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5.
* W. McLean, *Strongly Elliptic Systems and Boundary Integral Equations*, §3.1.
-/

public section

noncomputable section

namespace TauCeti

open Metric Set Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ≥0}

section Chart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Omega : Set F}
  {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}

/-- A `C¹` boundary graph becomes a Lipschitz chart on a smaller tangential ball. Any constant
strictly exceeding the derivative norm at the centre is allowed. The extended graph agrees
with the original one throughout the smaller ball, and the normal radius stays unchanged. -/
theorem exists_isLipschitzChartWith_of_contDiffAt (ha : 0 < a) (hb : 0 < b)
    (hφ0 : φ 0 = 0) (hφ : ContDiffAt ℝ 1 φ 0) (hL : ‖fderiv ℝ φ 0‖₊ < L)
    (hgraph : ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ φ z.snd < z.fst)) :
    ∃ (ψ : E → ℝ) (b' : ℝ), 0 < b' ∧ b' ≤ b ∧ EqOn φ ψ (ball 0 b') ∧
      Omega.IsLipschitzChartWith L e ψ a b' := by
  obtain ⟨t, ht, hφt⟩ := hφ.exists_lipschitzOnWith_of_nnNorm_lt L hL
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
  let b' := min b r
  have hb' : 0 < b' := lt_min hb hr
  have hφb' : LipschitzOnWith L φ (ball 0 b') :=
    hφt.mono ((ball_subset_ball (min_le_right b r)).trans hrt)
  obtain ⟨ψ, heq, hchart⟩ := exists_isLipschitzChartWith_of_lipschitzOnWith ha hb' hφ0 hφb'
    (fun z hz ↦ hgraph z (normalCylinder_mono le_rfl (min_le_left b r) hz))
  exact ⟨ψ, b', hb', min_le_left b r, heq, hchart⟩

/-- **A `C¹` boundary is Lipschitz.** A set with a local `C¹` boundary graph centred at every
frontier point is a Lipschitz domain: near the centre of each chart the graph is Lipschitz, with
any constant above the norm of its derivative there. The constants may depend on the point; a
compact frontier makes them uniform (`TauCeti.exists_isLipschitzDomainWith_of_contDiffAt`). -/
theorem isLipschitzDomain_of_contDiffAt
    (h : ∀ x ∈ frontier Omega,
      ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ 1 φ 0 ∧
          ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ φ z.snd < z.fst)) :
    Omega.IsLipschitzDomain E := by
  refine Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.2 fun x hx ↦ ?_
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hgraph⟩ := h x hx
  obtain ⟨ψ, b', -, -, -, hchart⟩ :=
    exists_isLipschitzChartWith_of_contDiffAt (L := ‖fderiv ℝ φ 0‖₊ + 1) ha hb hφ0 hφ
      (lt_add_one _) hgraph
  exact ⟨_, (Set.isLipschitzDomainAtWith_iff ..).2 ⟨e, ψ, a, b', hex, hchart⟩⟩

end Chart

variable {Omega : Set (WithLp 2 (ℝ × E))}

/-- A set with `C¹` local boundary graphs is a Lipschitz domain whenever the derivative norm at
every chart centre is strictly below the same constant `L`. Openness of the set follows from the
graphs.

The graph functions need only be `C¹` at the centres, and need not be globally Lipschitz.
Both the coordinates and the positive radii are allowed to depend on the boundary point. -/
theorem isLipschitzDomainWith_of_contDiffAt
    (h : ∀ x ∈ frontier Omega,
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ 1 φ 0 ∧
          ‖fderiv ℝ φ 0‖₊ < L ∧
          ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ φ z.snd < z.fst)) :
    Omega.IsLipschitzDomainWith L := by
  have hOmega : IsOpen Omega := (isLipschitzDomain_of_contDiffAt fun x hx ↦ by
    obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, -, hgraph⟩ := h x hx
    exact ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hgraph⟩).isOpen
  refine (isLipschitzDomainWith_iff ..).mpr ⟨hOmega, fun x hx ↦ ?_⟩
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hL, hgraph⟩ := h x hx
  obtain ⟨ψ, b', _, _, _, hchart⟩ :=
    exists_isLipschitzChartWith_of_contDiffAt ha hb hφ0 hφ hL hgraph
  exact (isLipschitzDomainAtWith_iff ..).mpr ⟨e, ψ, a, b', hex, hchart⟩

/-- In rigid coordinates tangent to a `C¹` boundary the local graph has derivative zero at
the centre. Such boundary descriptions make the domain Lipschitz with any positive constant,
by choosing the chart radii sufficiently small at each point. -/
theorem isLipschitzDomainWith_of_contDiffAt_fderiv_eq_zero (hL : 0 < L)
    (h : ∀ x ∈ frontier Omega,
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ 1 φ 0 ∧
          fderiv ℝ φ 0 = 0 ∧
          ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ φ z.snd < z.fst)) :
    Omega.IsLipschitzDomainWith L := by
  apply isLipschitzDomainWith_of_contDiffAt
  intro x hx
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hdφ, hgraph⟩ := h x hx
  exact ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, by simpa only [hdφ, nnNorm_zero] using hL,
    hgraph⟩

/-- **A compact `C¹` boundary is Lipschitz with a uniform constant.** An open set whose frontier is
compact and has a `C¹` local graph description at every point is a Lipschitz domain with some
constant `L`. The graphs need only be `C¹` at the chart centres; no bound on their derivatives is
assumed, since finitely many charts cover the frontier. -/
theorem exists_isLipschitzDomainWith_of_contDiffAt (hc : IsCompact (frontier Omega))
    (h : ∀ x ∈ frontier Omega,
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ 1 φ 0 ∧
          ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ φ z.snd < z.fst)) :
    ∃ L, Omega.IsLipschitzDomainWith L :=
  (isLipschitzDomain_of_contDiffAt h).exists_isLipschitzDomainWith hc

/-- **A bounded open set with `Cⁿ` boundary, `n ≥ 1`, is a Lipschitz domain.** When `E` is
finite-dimensional, a bounded set whose frontier has a `Cⁿ` local graph description at every
point is a Lipschitz domain with some uniform constant `L`. This is
`TauCeti.exists_isLipschitzDomainWith_of_contDiffAt`, since the frontier of a bounded set is
compact. -/
theorem exists_isLipschitzDomainWith_of_isBounded_of_contDiff [FiniteDimensional ℝ E]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) (hΩ : Bornology.IsBounded Omega)
    (h : ∀ x ∈ frontier Omega,
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiff ℝ n φ ∧
          ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ φ z.snd < z.fst)) :
    ∃ L, Omega.IsLipschitzDomainWith L :=
  exists_isLipschitzDomainWith_of_contDiffAt hΩ.isCompact_frontier fun x hx ↦ by
    obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hgraph⟩ := h x hx
    exact ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ.contDiffAt.of_le hn, hgraph⟩

/-- **A bounded open set with `C^{1,1}` boundary is a Lipschitz domain.** When `E` is
finite-dimensional, a bounded set whose frontier has, at every point, a local graph description
by a differentiable function with locally Lipschitz derivative is a Lipschitz domain with some
uniform constant `L`. Such a derivative is continuous, so this is the `C¹` case of
`TauCeti.exists_isLipschitzDomainWith_of_isBounded_of_contDiff`. -/
theorem exists_isLipschitzDomainWith_of_isBounded_of_locallyLipschitz_fderiv
    [FiniteDimensional ℝ E] (hΩ : Bornology.IsBounded Omega)
    (h : ∀ x ∈ frontier Omega,
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ φ z.snd < z.fst)) :
    ∃ L, Omega.IsLipschitzDomainWith L :=
  exists_isLipschitzDomainWith_of_isBounded_of_contDiff le_rfl hΩ fun x hx ↦ by
    obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hDφ, hgraph⟩ := h x hx
    exact ⟨e, φ, a, b, hex, ha, hb, hφ0, contDiff_one_iff_fderiv.2 ⟨hφ, hDφ.continuous⟩, hgraph⟩

/-- **A `Cⁿ` boundary, `n ≥ 2`, is a `C^{1,1}` boundary.** If the frontier of `Omega` has a `Cⁿ`
local graph description at every point, then the same graphs are differentiable with locally
Lipschitz derivative. -/
theorem locallyLipschitz_fderiv_graph_of_contDiff_graph {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (h : ∀ x ∈ frontier Omega,
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiff ℝ n φ ∧
          ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ φ z.snd < z.fst)) :
    ∀ x ∈ frontier Omega,
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder a b, (e.symm z ∈ Omega ↔ φ z.snd < z.fst) := fun x hx ↦ by
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hgraph⟩ := h x hx
  obtain ⟨hd, -, hD⟩ := contDiff_succ_iff_fderiv.1 (hφ.of_le (by rwa [one_add_one_eq_two]) :
    ContDiff ℝ (1 + 1) φ)
  exact ⟨e, φ, a, b, hex, ha, hb, hφ0, hd, hD.locallyLipschitz, hgraph⟩

end TauCeti
