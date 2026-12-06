/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Model
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.TwistedKernel

/-!
# Curves over the covers of a torus in its normal line are graphs of twisted solutions

Let `C = ℂ / L` be an embedded square-zero pseudoholomorphic torus, with normal line the flat line
`N = TauCeti.FlatLine ψ` of a unitary character `ψ : L → S¹`, normal Cauchy–Riemann operator
`D v = ∂bar v + ν v + μ conj v` on the cover `ℂ`, and the almost complex structure `J_N` of the
normal model on `N` (`TauCeti.FlatLine.smoothNormalModelStructure`). In Taubes's analysis of a torus
that a limit of Seiberg–Witten solutions covers with multiplicity, a component of the limiting
`J_N`-cycle that is not vertical is an embedded torus covering `C` without branching
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.`
`isCoveringMap_and_genus_eq_one_and_singularity_eq_zero`).
Read on the universal cover `ℂ` of that torus, it is a `C¹` map `u : ℂ → N` lying over the
projection `ℂ → C`, `proj (u z) = [z]`, and periodic along the lattice `Λ' ⊆ L` of the cover. This
file shows that such a curve is the graph of a solution of `D v = 0` on the cover, so that the
nondegeneracy of the normal operator on the finite covers of `C` excludes it.

* **The fibre coordinate is a solution.** The fibre coordinate `v z` of `u z` over the lift `z` of
  its base point (`TauCeti.FlatLine.fiberCoord`) is as regular as `u`
  (`TauCeti.FlatLine.contDiff_fiberCoord_self`), and `u z = [(z, v z)]`. Since the orbit projection
  `ℂ × ℂ → N` is a pseudoholomorphic local diffeomorphism, the graph `[(z, v z)]` is
  `J_N`-holomorphic at `z` exactly when the graph `(z, v z)` is `J_N`-holomorphic in `ℂ × ℂ`, that
  is when `∂bar v + ν v + μ conj v = 0` at `z`
  (`TauCeti.FlatLine.isPseudoholomorphicAt_mk_graph_iff`). So `u` is `J_N`-holomorphic exactly
  when `v` lies in the space `TauCeti.contDiffCauchyRiemannKernel ν μ` of `C¹` solutions
  (`TauCeti.FlatLine.forall_isPseudoholomorphicAt_iff_fiberCoord_mem`).
* **Periodicity becomes twisted periodicity.** Moving the lift by a lattice vector `γ` multiplies
  the fibre coordinate by the holonomy `ψ γ`, so `u` is periodic along `Λ'` exactly when
  `v (z + γ) = ψ γ v z` for `γ ∈ Λ'` (`TauCeti.FlatLine.fiberCoord_self_add_of_apply_add_eq`,
  `TauCeti.FlatLine.mk_add_eq_mk_of_eq_mul`): `v` is a section of the normal line pulled back to
  the cover `ℂ / Λ'`, in the kernel of the normal operator of that cover.
* **The torus branch.** If the normal operator of the cover `ℂ / Λ'` is nondegenerate, that is if
  every `C¹` solution `v` with `v (z + γ) = ψ γ v z` for `γ ∈ Λ'` vanishes, then every such curve
  lies on the zero section: `u z = [(z, 0)]`
  (`TauCeti.FlatLine.apply_eq_mk_zero_of_isPseudoholomorphicAt`). Conversely, every nonzero
  twisted solution gives such a curve off the zero section
  (`TauCeti.FlatLine.isPseudoholomorphicAt_mk_graph_of_mem`), so the hypothesis is exactly the
  absence of these curves.

The nondegeneracy of the normal operators of the relevant finite covers is the cover condition of
count-admissibility; for the untwisted realizations `W^{1,p} → Lᵖ` on a torus, the kernel is the
space of `C¹` periodic solutions (`TauCeti.kerTorusCauchyRiemannSobolevLEquiv`). The reduction of
an arbitrary unbranched cover of `C` to the quotient `ℂ / Λ'` by a sublattice is not treated here.

## Main results

* `TauCeti.FlatLine.contDiff_fiberCoord_self`: the fibre coordinate of a `C^n` map lying over the
  projection `ℂ → ℂ / L` is `C^n`.
* `TauCeti.FlatLine.isPseudoholomorphicAt_mk_graph_iff`: the graph of `v` in the flat line is
  `J_N`-holomorphic at `z` exactly when `∂bar v + ν v + μ conj v = 0` at `z`.
* `TauCeti.FlatLine.forall_isPseudoholomorphicAt_iff_fiberCoord_mem`: a `C¹` map lying over the
  projection is `J_N`-holomorphic exactly when its fibre coordinate solves `D v = 0`.
* `TauCeti.FlatLine.apply_eq_mk_zero_of_isPseudoholomorphicAt`: if the normal operator of the cover
  `ℂ / Λ'` is nondegenerate, a `J_N`-curve over that cover lies on the zero section.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (the nondegeneracy of the normal operators of the covers of a torus).
-/

public section

noncomputable section

open Complex ComplexConjugate Function
open scoped Manifold ContDiff

namespace TauCeti

namespace FlatLine

open SmoothAlmostComplexStructure

variable {L : Submodule ℤ ℂ} {ψ : AddChar L Circle} {ν μ : ℂ → ℂ} [DiscreteTopology L]

/-! ### The fibre coordinate of a map over the projection -/

/-- **The fibre coordinate of a map over the projection is as regular as the map.** If
`u : ℂ → N` is `C^n` for the real manifold structures and lies over the projection `ℂ → ℂ / L`,
`proj (u z) = [z]`, then its fibre coordinate `z ↦ fiberCoord z (u z)` over the identity lift is
`C^n`. -/
theorem contDiff_fiberCoord_self {n : WithTop ℕ∞} {u : ℂ → FlatLine ψ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) n u)
    (hb : ∀ z, proj (u z) = Quotient.mk (AddAction.orbitRel L ℂ) z) :
    ContDiff ℝ n fun z ↦ fiberCoord z (u z) :=
  contMDiff_iff_contDiff.1 fun z ↦
    contMDiffAt_fiberCoord (z := id) (hu z) continuousAt_id (.of_forall hb)

omit [DiscreteTopology L] in
/-- Moving the lift by a lattice vector `γ` along which `u` is periodic multiplies the fibre
coordinate by the holonomy: `v (z + γ) = ψ γ v z` for `v z = fiberCoord z (u z)`. -/
theorem fiberCoord_self_add_of_apply_add_eq {u : ℂ → FlatLine ψ}
    (hb : ∀ z, proj (u z) = Quotient.mk (AddAction.orbitRel L ℂ) z) {γ : L}
    (hγ : ∀ z, u (z + γ) = u z) (z : ℂ) :
    fiberCoord (z + γ) (u (z + γ)) = ψ γ * fiberCoord z (u z) := by
  rw [hγ]
  exact fiberCoord_add (hb z) γ

omit [DiscreteTopology L] in
/-- Conversely, the graph of a map `v` with `v (z + γ) = ψ γ v z` is periodic along `γ`. -/
theorem mk_add_eq_mk_of_eq_mul {v : ℂ → ℂ} {γ : L} (hγ : ∀ z, v (z + γ) = ψ γ * v z) (z : ℂ) :
    (Quotient.mk _ (z + γ, v (z + γ)) : FlatLine ψ) = Quotient.mk _ (z, v z) := by
  rw [hγ, mk_add_mul]

/-! ### Graphs in the flat line -/

variable (hν : ContDiff ℝ ∞ ν) (hμ : ContDiff ℝ ∞ μ) (hνL : ∀ (γ : L) z, ν (z + γ) = ν z)
  (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z)

/-- **Graphs in the flat line are `J_N`-holomorphic exactly at the solutions.** For a map
`v : ℂ → ℂ` differentiable at `z`, the graph `w ↦ [(w, v w)]` in the flat line is pseudoholomorphic
at `z`, from the standard structure of `ℂ` to the normal model structure, exactly when
`∂bar v + ν v + μ conj v = 0` at `z`. -/
theorem isPseudoholomorphicAt_mk_graph_iff {v : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
        (smoothNormalModelStructure hν hμ hνL hμL)
        (fun w ↦ (Quotient.mk _ (w, v w) : FlatLine ψ)) z ↔
      conjWirtingerDeriv v z 1 + ν z * v z + μ z * conj (v z) = 0 := by
  have hmk : IsPseudoholomorphicAt (TauCeti.smoothNormalModelStructure hν hμ)
      (smoothNormalModelStructure hν hμ hνL hμL) (Quotient.mk _) ((fun w ↦ (w, v w)) z) :=
    (isPseudoholomorphic_mk_smoothNormalModelStructure hν hμ hνL hμL).isPseudoholomorphicAt _
  -- The graph in `ℂ × ℂ` is `J_N`-holomorphic exactly at the solutions.
  have hgraph : IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
      (TauCeti.smoothNormalModelStructure hν hμ) (fun w ↦ (w, v w)) z ↔
      conjWirtingerDeriv v z 1 + ν z * v z + μ z * conj (v z) = 0 := by
    rw [isPseudoholomorphicAt_iff_isJHolomorphicAt,
      funext (AlmostComplexStructure.constSmooth_almostComplexStructureAt _),
      funext (almostComplexStructureAt_smoothNormalModelStructure hν hμ),
      isJHolomorphicAt_graph_normalModelStructure_iff, and_iff_right hv]
  rw [← hgraph]
  refine ⟨fun h ↦ ?_, fun h ↦ hmk.comp (u := fun w ↦ (w, v w)) (x := z) h⟩
  -- The orbit projection is a pseudoholomorphic local diffeomorphism.
  exact IsPseudoholomorphicAt.of_comp (v := Quotient.mk _) h hmk
    ((isLocalDiffeomorph_addQuotientMk (G := FlatLineLattice ψ) (I := 𝓘(ℝ, ℂ × ℂ))
      (n := ∞)).isInvertible_mfderiv (by simp) _).injective
    (differentiableAt_id.prodMk hv).mdifferentiableAt

/-- **The graph of a solution is a `J_N`-curve.** For a `C¹` solution `v` of
`∂bar v + ν v + μ conj v = 0`, the graph `z ↦ [(z, v z)]` in the flat line is pseudoholomorphic
everywhere; it lies over the projection `ℂ → ℂ / L`, and is periodic along every lattice vector
`γ` with `v (z + γ) = ψ γ v z` (`TauCeti.FlatLine.mk_add_eq_mk_of_eq_mul`). -/
theorem isPseudoholomorphicAt_mk_graph_of_mem {v : ℂ → ℂ}
    (hv : v ∈ contDiffCauchyRiemannKernel ν μ) (z : ℂ) :
    IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
      (smoothNormalModelStructure hν hμ hνL hμL)
      (fun w ↦ (Quotient.mk _ (w, v w) : FlatLine ψ)) z := by
  rw [mem_contDiffCauchyRiemannKernel, mem_cauchyRiemannKernel] at hv
  exact (isPseudoholomorphicAt_mk_graph_iff hν hμ hνL hμL (hv.1.1 z)).2 (hv.1.2 z)

/-! ### Curves over the projection -/

/-- **A map over the projection is a `J_N`-curve exactly when its fibre coordinate is a solution.**
Let `u : ℂ → N` be `C¹` and lie over the projection `ℂ → ℂ / L`. Then `u` is pseudoholomorphic
everywhere, from the standard structure of `ℂ` to the normal model structure of the flat line,
exactly when its fibre coordinate `v z = fiberCoord z (u z)` is a `C¹` solution of
`∂bar v + ν v + μ conj v = 0`; and `u z = [(z, v z)]` (`TauCeti.FlatLine.mk_fiberCoord`). -/
theorem forall_isPseudoholomorphicAt_iff_fiberCoord_mem {u : ℂ → FlatLine ψ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) 1 u)
    (hb : ∀ z, proj (u z) = Quotient.mk (AddAction.orbitRel L ℂ) z) :
    (∀ z, IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
      (smoothNormalModelStructure hν hμ hνL hμL) u z) ↔
      (fun z ↦ fiberCoord z (u z)) ∈ contDiffCauchyRiemannKernel ν μ := by
  have hv := contDiff_fiberCoord_self hu hb
  have hd : Differentiable ℝ fun z ↦ fiberCoord z (u z) := hv.differentiable one_ne_zero
  -- `u` is the graph of its fibre coordinate.
  have hu' : u = fun z ↦ (Quotient.mk _ (z, fiberCoord z (u z)) : FlatLine ψ) :=
    funext fun z ↦ (mk_fiberCoord (hb z)).symm
  rw [mem_contDiffCauchyRiemannKernel, mem_cauchyRiemannKernel, and_iff_right hd,
    and_iff_left hv]
  conv_lhs => rw [hu']
  exact forall_congr' fun z ↦ isPseudoholomorphicAt_mk_graph_iff hν hμ hνL hμL (hd z)

/-- **`J_N`-curves over a nondegenerate cover lie on the zero section.** Let `Λ' ⊆ L` be a
sublattice, so that `ℂ / Λ'` covers the torus `ℂ / L`, and let `u : ℂ → N` be a `C¹`
`J_N`-holomorphic map lying over the projection `ℂ → ℂ / L` and periodic along `Λ'`: the lift to
the plane of a curve `ℂ / Λ' → N` lying over the covering map. Suppose that the normal operator of
the cover is nondegenerate: every `C¹` solution `v` of `∂bar v + ν v + μ conj v = 0` with
`v (z + γ) = ψ γ v z` for `γ ∈ Λ'`, a section of the normal line pulled back to `ℂ / Λ'`, vanishes.
Then `u` lies on the zero section, `u z = [(z, 0)]`: its fibre coordinate is such a solution. -/
theorem apply_eq_mk_zero_of_isPseudoholomorphicAt {Λ' : Submodule ℤ ℂ} (hΛ : Λ' ≤ L)
    {u : ℂ → FlatLine ψ} (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) 1 u)
    (hhol : ∀ z, IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
      (smoothNormalModelStructure hν hμ hνL hμL) u z)
    (hb : ∀ z, proj (u z) = Quotient.mk (AddAction.orbitRel L ℂ) z)
    (hper : ∀ γ ∈ Λ', ∀ z, u (z + γ) = u z)
    (hgap : ∀ v ∈ contDiffCauchyRiemannKernel ν μ,
      (∀ γ (hγ : γ ∈ Λ'), ∀ z, v (z + γ) = ψ ⟨γ, hΛ hγ⟩ * v z) → v = 0) (z : ℂ) :
    u z = Quotient.mk _ (z, 0) := by
  have h0 := hgap _ ((forall_isPseudoholomorphicAt_iff_fiberCoord_mem hν hμ hνL hμL hu hb).1 hhol)
    fun γ hγ ↦ fiberCoord_self_add_of_apply_add_eq hb (γ := ⟨γ, hΛ hγ⟩) (hper γ hγ)
  rw [← mk_fiberCoord (hb z), congrFun h0 z, Pi.zero_apply]

end FlatLine

end TauCeti
