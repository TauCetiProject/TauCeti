/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.OrientedGraphWithLegs.CompactlySupportedCohomology
public import TauCeti.Combinatorics.OrientedGraphWithLegs.OrdinaryCohomology
import TauCeti.Combinatorics.Graph.HarmonicCochain

/-!
# The monodromy operator of a metrized graph with legs

Give each relatively compact edge `a` of an `OrientedGraphWithLegs` a length `μ a`. The monodromy
operator `OrientedGraphWithLegs.monodromy` sends an edge cochain `φ` with zero divergence, that is
an element of the dual `H1cDual` of compactly supported first cohomology, to the class in the
ordinary first cohomology `H1` of the cochain `a ↦ μ a • φ a` on the relatively compact edges.

When the graph is compact, that is, has finitely many edges and no legs, and the lengths are
positive rationals, the monodromy operator with coefficients in any `ℚ`-module is an isomorphism
(`OrientedGraphWithLegs.monodromy_bijective`, `OrientedGraphWithLegs.monodromyEquiv`).

Each hypothesis is needed. On a segment with two legs at each end, `H1` vanishes but `H1cDual`
does not. On the line with vertices `ℤ` and an edge from each `n` to `n + 1`, `H1` vanishes but
the constant cochains have zero divergence. On two parallel edges with lengths `1` and `-1`,
`H1cDual` is spanned by `(1, -1)`, whose image `(1, 1)` is a coboundary.

## Implementation notes

With rational coefficients, bijectivity is the decomposition of the edge cochains of the multigraph
`OrientedGraphWithLegs.compactGraph` into harmonic and exact ones (`Graph.isCompl_harmonic_exact`):
multiplication by `μ` carries the cochains of zero divergence onto the cochains of zero
`μ`-weighted divergence, which are the harmonic cochains. Arbitrary coefficients reduce to the
rational case through the naturality of the monodromy operator in the coefficients
(`OrientedGraphWithLegs.monodromy_map`): injectivity by
applying the `ℚ`-linear functionals of the coefficient module, surjectivity by writing a cochain
as a sum of cochains supported on single edges.

## Main definitions

* `OrientedGraphWithLegs.monodromy`: the monodromy operator `N_μ : H1cDual → H1`.
* `OrientedGraphWithLegs.monodromyEquiv`: `N_μ` as a linear equivalence for a compact graph.

## Main results

* `OrientedGraphWithLegs.monodromy_smul`: scaling all lengths by `c` scales `N_μ` by `c`.
* `OrientedGraphWithLegs.monodromy_map`: `N_μ` commutes with linear maps of coefficients.
* `OrientedGraphWithLegs.monodromy_bijective`: `N_μ` is bijective for a compact graph with
  positive rational lengths and coefficients in a `ℚ`-module.

## References

* P. Colmez, G. Dospinescu and W. Nizioł, *Cohomologie des courbes analytiques p-adiques*,
  §1.2.4 and Remarque 1.5.
-/

public section

namespace TauCeti.OrientedGraphWithLegs

variable (G : OrientedGraphWithLegs)

section Monodromy

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (h : G.LocallyFiniteNonLoop)

/-- The monodromy operator `N_μ` attached to lengths `μ` of the relatively compact edges: it sends
an edge cochain `φ` with zero divergence to the class in `H1` of `a ↦ μ a • φ a`, the restriction
of `φ` to the relatively compact edges multiplied by the lengths. -/
noncomputable def monodromy (μ : G.compactEdges → R) : G.H1cDual R M h →ₗ[R] G.H1 R M :=
  (G.coboundary R M).range.mkQ ∘ₗ
    (LinearMap.pi fun a ↦ μ a • LinearMap.proj (a : G.Edge)) ∘ₗ (G.H1cDual R M h).subtype

/-- The monodromy operator sends `φ` to the class of `a ↦ μ a • φ a`. -/
@[simp]
theorem monodromy_apply (μ : G.compactEdges → R) (φ : G.H1cDual R M h) :
    G.monodromy R M h μ φ = Submodule.Quotient.mk fun a ↦ μ a • (φ : G.Edge → M) a := by
  simp only [monodromy, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    Submodule.mkQ_apply]
  refine congrArg Submodule.Quotient.mk (funext fun a ↦ ?_)
  simp

/-- Multiplying all lengths by `c` multiplies the monodromy operator by `c`. -/
theorem monodromy_smul (c : R) (μ : G.compactEdges → R) :
    G.monodromy R M h (c • μ) = c • G.monodromy R M h μ := by
  ext φ
  simp only [monodromy_apply, LinearMap.smul_apply, ← Submodule.Quotient.mk_smul]
  congr 1
  ext a
  simp [mul_smul]

/-- The monodromy operator commutes with linear maps of coefficients: if `N_μ φ` is the class of
`c`, then `N_μ (f ∘ φ)` is the class of `f ∘ c`. -/
theorem monodromy_map {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (μ : G.compactEdges → R) {φ : G.H1cDual R M h} {c : G.compactEdges → M}
    (hφ : G.monodromy R M h μ φ = Submodule.Quotient.mk c) :
    G.monodromy R N h μ ⟨f ∘ φ, G.comp_mem_H1cDual R M h f φ.property⟩ =
      Submodule.Quotient.mk (f ∘ c) := by
  rw [monodromy_apply, Submodule.Quotient.eq] at hφ ⊢
  convert G.comp_mem_range_coboundary R M f hφ using 1
  ext a
  simp

end Monodromy

section Compact

/-! ### Comparison with the harmonic cochains of `compactGraph` -/

/-- The edges of `compactGraph` are the relatively compact edges. -/
private def edgeEquiv : G.compactGraph.edgeSet ≃ G.compactEdges :=
  Set.equivOfEq G.edgeSet_compactGraph

/-- The vertices of `compactGraph` are all the vertices. -/
private def vertexEquiv : G.compactGraph.vertexSet ≃ G.Vertex :=
  (Set.equivOfEq G.vertexSet_compactGraph).trans (Equiv.Set.univ _)

/-- The end of a relatively compact edge, as a vertex of `compactGraph`. With this tail, the
tail-minus-head differential of `compactGraph` is the end-minus-origin coboundary. -/
private def tail (e : G.compactGraph.edgeSet) : G.compactGraph.vertexSet :=
  G.vertexEquiv.symm (G.tgt (G.edgeEquiv e))

/-- The origin of a relatively compact edge, as a vertex of `compactGraph`. -/
private def head (e : G.compactGraph.edgeSet) : G.compactGraph.vertexSet :=
  G.vertexEquiv.symm (G.src (G.edgeEquiv e))

/-- A cochain on the relatively compact edges is a coboundary exactly when it is an exact cochain
of `compactGraph`. -/
private theorem mem_range_coboundary_iff_mem_exactCochains (c : G.compactEdges → ℚ) :
    c ∈ (G.coboundary ℚ ℚ).range ↔
      c ∘ G.edgeEquiv ∈ Graph.exactCochains ℚ G.tail G.head := by
  simp only [mem_range_coboundary_iff, Graph.mem_exactCochains_iff, funext_iff,
    Graph.edgeDifferential_apply, Function.comp_apply, tail, head]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ ∘ G.vertexEquiv, fun e ↦ by simp [hφ]⟩
  · rintro ⟨f, hf⟩
    exact ⟨f ∘ G.vertexEquiv.symm, fun a ↦ by simpa using hf (G.edgeEquiv.symm a)⟩

/-- On a graph without legs, the `μ`-weighted divergence on `compactGraph` of the cochain
`μ • φ` is minus the dual coboundary of `φ`. -/
private theorem edgeDivergence_mul_eq_neg_dualCoboundary [Finite G.Edge]
    [Fintype G.compactGraph.edgeSet] (h : G.LocallyFiniteNonLoop)
    (hleg : ∀ e, e ∈ G.compactEdges) (μ : G.compactEdges → ℚ) (hμ : ∀ a, μ a ≠ 0)
    (φ : G.Edge → ℚ) (v : G.Vertex) :
    Graph.edgeDivergence ℚ G.tail G.head (μ ∘ G.edgeEquiv)
        (fun e ↦ μ (G.edgeEquiv e) * φ (G.edgeEquiv e)) (G.vertexEquiv.symm v) =
      -G.dualCoboundary ℚ ℚ h φ v := by
  classical
  have := Fintype.ofFinite G.Edge
  rw [Graph.edgeDivergence_apply, dualCoboundary_apply_eq_sum, ← Finset.sum_neg_distrib,
    ← (Equiv.subtypeUnivEquiv hleg).sum_comp, ← G.edgeEquiv.sum_comp]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [tail, head, Equiv.subtypeUnivEquiv, mul_div_cancel_left₀ _ (hμ _)]

/-- On a graph without legs, the cochain `μ • φ` on `compactGraph` is harmonic for the lengths `μ`
exactly when `φ` has zero divergence. -/
private theorem mul_mem_harmonicCochains_iff [Finite G.Edge] [Fintype G.compactGraph.edgeSet]
    (h : G.LocallyFiniteNonLoop) (hleg : ∀ e, e ∈ G.compactEdges) (μ : G.compactEdges → ℚ)
    (hμ : ∀ a, μ a ≠ 0) (φ : G.Edge → ℚ) :
    (fun e ↦ μ (G.edgeEquiv e) * φ (G.edgeEquiv e)) ∈
        Graph.harmonicCochains ℚ G.tail G.head (μ ∘ G.edgeEquiv) ↔
      φ ∈ G.H1cDual ℚ ℚ h := by
  simp only [Graph.mem_harmonicCochains_iff, LinearMap.mem_ker, funext_iff, Pi.zero_apply,
    G.vertexEquiv.symm.surjective.forall,
    edgeDivergence_mul_eq_neg_dualCoboundary G h hleg μ hμ, neg_eq_zero]

variable {G} {h : G.LocallyFiniteNonLoop}

/-- With rational coefficients, the monodromy operator of a compact graph with positive lengths
is injective. -/
private theorem monodromy_injective_rat [Finite G.Edge] (hleg : ∀ e, e ∈ G.compactEdges)
    (μ : G.compactEdges → ℚ) (hμ : ∀ a, 0 < μ a) :
    Function.Injective (G.monodromy ℚ ℚ h μ) := by
  have := Fintype.ofFinite G.Edge
  have := Fintype.ofFinite G.compactGraph.edgeSet
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  rw [monodromy_apply, Submodule.Quotient.mk_eq_zero,
    mem_range_coboundary_iff_mem_exactCochains] at hφ
  have hharm := (mul_mem_harmonicCochains_iff G h hleg μ (fun a ↦ (hμ a).ne') φ).mpr φ.property
  have hzero := Submodule.disjoint_def.mp
    (Graph.disjoint_harmonicCochains_exactCochains G.tail G.head (μ ∘ G.edgeEquiv)
      fun e ↦ hμ _) _ hharm hφ
  ext e
  have he := congrFun hzero (G.edgeEquiv.symm ⟨e, hleg e⟩)
  simpa [(hμ _).ne'] using he

/-- With rational coefficients, the monodromy operator of a compact graph with positive lengths
is surjective. -/
private theorem monodromy_surjective_rat [Finite G.Edge] (hleg : ∀ e, e ∈ G.compactEdges)
    (μ : G.compactEdges → ℚ) (hμ : ∀ a, 0 < μ a) :
    Function.Surjective (G.monodromy ℚ ℚ h μ) := by
  have := Fintype.ofFinite G.Edge
  have := Fintype.ofFinite G.compactGraph.edgeSet
  intro x
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hc : c ∘ G.edgeEquiv ∈ Graph.harmonicCochains ℚ G.tail G.head (μ ∘ G.edgeEquiv) ⊔
      Graph.exactCochains ℚ G.tail G.head := by
    rw [(Graph.isCompl_harmonic_exact ℚ G.tail G.head (μ ∘ G.edgeEquiv)
      fun e ↦ hμ _).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hc
  let φ : G.Edge → ℚ := fun e ↦ y (G.edgeEquiv.symm ⟨e, hleg e⟩) / μ ⟨e, hleg e⟩
  have hφy : (fun e ↦ μ (G.edgeEquiv e) * φ (G.edgeEquiv e)) = y := by
    ext e
    simp [φ, mul_div_cancel₀ _ (hμ _).ne']
  have hφ : φ ∈ G.H1cDual ℚ ℚ h := by
    rw [← mul_mem_harmonicCochains_iff G h hleg μ (fun a ↦ (hμ a).ne'), hφy]
    exact hy
  refine ⟨⟨φ, hφ⟩, ?_⟩
  rw [monodromy_apply, Submodule.Quotient.eq, mem_range_coboundary_iff_mem_exactCochains]
  convert neg_mem hz using 1
  ext e
  have he := congrFun hyz e
  have hy' := congrFun hφy e
  simp only [Function.comp_apply, Pi.add_apply] at he hy'
  simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, hy', ← he]
  ring

/-- The monodromy operator of a compact graph (finitely many edges and no legs) with positive
rational lengths is bijective, with coefficients in any `ℚ`-module. -/
theorem monodromy_bijective {L : Type*} [AddCommGroup L] [Module ℚ L] [Finite G.Edge]
    (hleg : ∀ e, e ∈ G.compactEdges) (μ : G.compactEdges → ℚ) (hμ : ∀ a, 0 < μ a) :
    Function.Bijective (G.monodromy ℚ L h μ) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).mpr fun φ hφ ↦ ?_, fun x ↦ ?_⟩
  · -- Each `ℚ`-linear functional carries `φ` to a rational cochain in the kernel.
    have hf (f : Module.Dual ℚ L) :
        (⟨f ∘ φ, G.comp_mem_H1cDual ℚ L h f φ.property⟩ : G.H1cDual ℚ ℚ h) = 0 := by
      refine monodromy_injective_rat hleg μ hμ ?_
      rw [map_zero, G.monodromy_map ℚ L h f μ (c := 0)
        (hφ.trans (Submodule.Quotient.mk_zero _).symm)]
      simp
    ext e
    exact (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun f ↦ congrFun (congrArg Subtype.val
      (hf f)) e
  · -- A cochain is the sum of its restrictions to single edges, each of which is the image of a
    -- rational cochain under `t ↦ t • m`.
    have := Fintype.ofFinite G.compactEdges
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hsingle (a : G.compactEdges) (m : L) :
        Submodule.Quotient.mk (Pi.single a m) ∈ (G.monodromy ℚ L h μ).range := by
      obtain ⟨φ, hφ⟩ := monodromy_surjective_rat (h := h) hleg μ hμ
        (Submodule.Quotient.mk (Pi.single a 1))
      let f := LinearMap.toSpanSingleton ℚ L m
      refine ⟨⟨f ∘ φ, G.comp_mem_H1cDual ℚ ℚ h f φ.property⟩, ?_⟩
      rw [G.monodromy_map ℚ ℚ h f μ hφ]
      congr 1
      ext b
      by_cases hb : b = a
      · subst hb
        simp [f]
      · simp [f, hb]
    have hc : Submodule.Quotient.mk c ∈ (G.monodromy ℚ L h μ).range := by
      rw [← Finset.univ_sum_single c, ← Submodule.mkQ_apply, map_sum]
      exact Submodule.sum_mem _ fun a _ ↦ hsingle a (c a)
    exact LinearMap.mem_range.mp hc

variable (G)

/-- The monodromy operator of a compact graph (finitely many edges and no legs) with positive
rational lengths, as an isomorphism from `H1cDual` onto `H1`, with coefficients in any
`ℚ`-module. -/
noncomputable def monodromyEquiv (L : Type*) [AddCommGroup L] [Module ℚ L]
    (h : G.LocallyFiniteNonLoop) [Finite G.Edge] (hleg : ∀ e, e ∈ G.compactEdges)
    (μ : G.compactEdges → ℚ) (hμ : ∀ a, 0 < μ a) :
    G.H1cDual ℚ L h ≃ₗ[ℚ] G.H1 ℚ L :=
  LinearEquiv.ofBijective (G.monodromy ℚ L h μ) (monodromy_bijective hleg μ hμ)

@[simp]
theorem monodromyEquiv_apply (L : Type*) [AddCommGroup L] [Module ℚ L]
    (h : G.LocallyFiniteNonLoop) [Finite G.Edge] (hleg : ∀ e, e ∈ G.compactEdges)
    (μ : G.compactEdges → ℚ) (hμ : ∀ a, 0 < μ a) (φ : G.H1cDual ℚ L h) :
    G.monodromyEquiv L h hleg μ hμ φ = G.monodromy ℚ L h μ φ := by
  simp [monodromyEquiv]

end Compact

end TauCeti.OrientedGraphWithLegs
