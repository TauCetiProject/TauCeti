/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Basic
public import TauCeti.LowDimTopology.Heegaard.CurveHomology
public import TauCeti.LowDimTopology.Heegaard.DehnFilling.Diagram
import Mathlib.Tactic.FinCases

/-!
# The curve homology of the diagram of `S¹ × S²` in the first homology of `S¹ × S²`

The incidence data `TauCeti.HeegaardRegionSystem.circleTimesSphere r` records the genus-one
diagram of `S¹ × S²` drawn on the torus `T² = ℝ² / ℤ²` in
`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.Torus.Basic`: the circle `α` is `y = 0`, the
circle `β` is the graph of `y = ε sin (2π x)`, both oriented by increasing `x`, and they meet in
the two points `p₀ = (0, 0)` and `p₁ = (1/2, 0)`. This file compares its group `CurveHomology` of
`1`-cycles of `α ∪ β` modulo boundaries of domains and whole curves with
`H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0)⟩` and with `H₁(S¹ × S²; ℤ) ≅ ℤ`. Unlike for the lens spaces
(`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv`), the comparison map is
injective but not onto.

**Cycles of `α ∪ β`.** Each of the four arcs of `α ∪ β` runs from one intersection point to the
other and lifts to the displacement `(1/2, 0)` in `ℝ²`. A `1`-chain is a cycle exactly when its
coefficients on the two arcs leaving `p₀` and on the two arcs leaving `p₁` have the same sum
(`TauCeti.HeegaardRegionSystem.mem_arcCycles_circleTimesSphere_iff`, with the diagram in
`TauCeti.LowDimTopology.Heegaard.CircleTimesSphere`), and then its total
displacement is that sum times `(1, 0)`, its class in `H₁(T²) = ℤ²`
(`TauCeti.HeegaardRegionSystem.circleTimesSphereArcClass`). Every cycle of `α ∪ β` is therefore
homologous in the torus to a multiple of `α`
(`TauCeti.HeegaardRegionSystem.circleTimesSphereArcClass_mem_span`). In fact every cycle is a
boundary of a domain plus whole curves, so `CurveHomology` is trivial
(`TauCeti.HeegaardRegionSystem.subsingleton_curveHomology_circleTimesSphere`).

**The comparison.** The class of a cycle descends to a homomorphism
`CurveHomology → ℤ² / ⟨(1, 0), (1, 0)⟩`
(`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologyStraightHom`), and, composed with
the Mayer–Vietoris identification of that quotient drawn on the Heegaard torus of `S¹ × S²`
(`TauCeti.circleTimesSphereDiagramQuotientEquiv`), to a homomorphism
`CurveHomology → H₁(S¹ × S²; ℤ)`
(`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom`). Since `CurveHomology`
is trivial, both are zero
(`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologyStraightHom_eq_zero`,
`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom_eq_zero`), hence
injective. Neither is onto: the class of the straight loop of direction `(0, 1)`, dual to `α`,
generates `ℤ² / ⟨(1, 0)⟩ ≅ ℤ` (`TauCeti.lensQuotientEquiv` for `p = 0`, `q = 1`), and it is not
the class of any cycle of `α ∪ β` (`TauCeti.HeegaardRegionSystem.`
`mk_zero_one_notMem_range_circleTimesSphereCurveHomologyStraightHom`,
`TauCeti.HeegaardRegionSystem.not_surjective_circleTimesSphereCurveHomologySingularHom`). So the
image of `CurveHomology` in the first homology of the represented manifold can be a proper
subgroup.

**The class `ε(p₀, p₁)`.** Under these maps the class `ε(p₀, p₁)` of the region system, built
from paths in the arcs of `α ∪ β`, is the class of the drawn loop from `p₀` to `p₁` along `α` and
back along `β` (`TauCeti.circleTimesSphereLoop`)
(`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologyStraightHom_epsilon`,
`TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom_epsilon`); both vanish.
Since `ε(x, y)` is the class of a cycle of `α ∪ β`, the classes `ε` lose nothing in the smaller
group.

## Main definitions

* `TauCeti.HeegaardRegionSystem.circleTimesSphereArcClass`: the class in `H₁(T²) = ℤ²` of a cycle
  of `α ∪ β`.
* `TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologyStraightHom`: the induced map
  `CurveHomology → ℤ² / ⟨(1, 0), (1, 0)⟩`.
* `TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom`: the induced map
  `CurveHomology → H₁(S¹ × S²; ℤ)`.

## Main results

* `TauCeti.HeegaardRegionSystem.circleTimesSphereArcClass_mem_span`: every cycle of `α ∪ β` is
  homologous in the torus to a multiple of `α`.
* `TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom_injective` and
  `TauCeti.HeegaardRegionSystem.not_surjective_circleTimesSphereCurveHomologySingularHom`: the map
  to `H₁(S¹ × S²; ℤ)` is injective and not onto.
* `TauCeti.HeegaardRegionSystem.circleTimesSphereCurveHomologySingularHom_epsilon`: the class
  `ε(p₀, p₁)` in the first homology of `S¹ × S²`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (the first homology of the
  manifold presented by a Heegaard diagram), §2.4 (Definition 2.11 of `ε(x, y)`) and §3.1 (the
  genus-one diagram of `S¹ × S²`).
-/

public section

noncomputable section

open ContinuousMap (singularHomologyMap)

namespace TauCeti

namespace HeegaardRegionSystem

variable {r : Fin 3}

/-! ### The class of a cycle in the torus -/

variable (r) in
/-- **The class of a cycle of `α ∪ β` in `H₁(T²) = ℤ²`.** In the diagram of `S¹ × S²` drawn on
the torus, the `α`-arc and the `β`-arc starting at either intersection point both lift to the
displacement `(1/2, 0)` in `ℝ²`. A cycle whose `α`- and `β`-coefficients have totals `A` and `B`
is a closed loop of total displacement `((A + B) / 2, 0)`, its class in `H₁(T²) = ℤ²`; by the
cycle condition `(A + B) / 2` is the sum of the coefficients of the two arcs leaving `p₀`
(`two_mul_circleTimesSphereArcClass_apply_zero`). -/
def circleTimesSphereArcClass : (circleTimesSphere r).arcCycles →+ (Fin 2 → ℤ) where
  toFun c := ![(c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).1 0 + (c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).2 0, 0]
  map_zero' := by
    ext i
    fin_cases i <;> simp
  map_add' c d := by
    ext i
    fin_cases i
    · simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, Fin.zero_eta,
        Matrix.cons_val_zero]
      ring
    · simp

/-- The first coordinate of the class of a cycle is the sum of its coefficients on the two arcs
leaving `p₀`. -/
@[simp]
theorem circleTimesSphereArcClass_apply_zero (c : (circleTimesSphere r).arcCycles) :
    circleTimesSphereArcClass r c 0 =
      (c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).1 0 + (c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).2 0 :=
  (rfl)

/-- The second coordinate of the class of a cycle vanishes: no cycle of `α ∪ β` winds around the
second circle factor of the torus. -/
@[simp]
theorem circleTimesSphereArcClass_apply_one (c : (circleTimesSphere r).arcCycles) :
    circleTimesSphereArcClass r c 1 = 0 :=
  (rfl)

/-- Twice the first coordinate of the class of a cycle is `A + B`, for `A` and `B` the totals of
its `α`- and `β`-coefficients: the class is the total displacement of the cycle, each arc
contributing `1/2`. -/
theorem two_mul_circleTimesSphereArcClass_apply_zero (c : (circleTimesSphere r).arcCycles) :
    2 * circleTimesSphereArcClass r c 0 =
      ∑ j, (c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).1 j + ∑ j, (c : (Fin 2 → ℤ) × (Fin 2 → ℤ)).2 j := by
  have h := mem_arcCycles_circleTimesSphere_iff.mp c.property
  rw [circleTimesSphereArcClass_apply_zero, Fin.sum_univ_two, Fin.sum_univ_two]
  omega

/-- **Boundaries of domains are null-homologous in the torus.** The boundary of every domain of
the diagram of `S¹ × S²` has class zero in `H₁(T²)`. -/
theorem circleTimesSphereArcClass_domainBoundary (D : Fin 3 → ℤ) :
    circleTimesSphereArcClass r ⟨_, (circleTimesSphere r).domainBoundary_mem_arcCycles D⟩ = 0 := by
  ext i
  fin_cases i <;> simp

/-- **The class of `α`.** The cycle running once around `α` has class `(1, 0)`. -/
@[simp]
theorem circleTimesSphereArcClass_alpha :
    circleTimesSphereArcClass r ⟨_, (circleTimesSphere r).one_zero_mem_arcCycles⟩ = ![1, 0] := by
  ext i
  fin_cases i <;> simp

/-- **The class of `β`.** The cycle running once around `β` has class `(1, 0)`, the class of `α`:
the two attaching circles are isotopic. -/
@[simp]
theorem circleTimesSphereArcClass_beta :
    circleTimesSphereArcClass r ⟨_, (circleTimesSphere r).zero_one_mem_arcCycles⟩ = ![1, 0] := by
  ext i
  fin_cases i <;> simp

/-- **Every cycle of `α ∪ β` is homologous in the torus to a multiple of `α`.** The class of every
cycle lies in `⟨(1, 0)⟩ = ⟨[α], [β]⟩`. -/
theorem circleTimesSphereArcClass_mem_span (c : (circleTimesSphere r).arcCycles) :
    circleTimesSphereArcClass r c ∈ Submodule.span ℤ {![1, 0], ![1, 0]} :=
  (mem_span_lens_iff 0 1).mpr (by simp)

/-! ### `CurveHomology` and `H₁(T²) / ⟨[α], [β]⟩` -/

variable (r) in
/-- **The class map `CurveHomology → H₁(T²) / ⟨[α], [β]⟩`.** The class of a cycle of `α ∪ β` in
`H₁(T²) = ℤ²` (`circleTimesSphereArcClass`) induces a homomorphism from the curve homology of the
diagram of `S¹ × S²` to `H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0), (1, 0)⟩`. Its domain is trivial, so
it is zero (`circleTimesSphereCurveHomologyStraightHom_eq_zero`) and injective
(`circleTimesSphereCurveHomologyStraightHom_injective`), but not onto
(`not_surjective_circleTimesSphereCurveHomologyStraightHom`). -/
def circleTimesSphereCurveHomologyStraightHom :
    (circleTimesSphere r).CurveHomology →+
      (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![1, 0]}).toAddSubgroup :=
  CurveHomology.lift _ ((QuotientAddGroup.mk' _).comp (circleTimesSphereArcClass r)) fun c _ ↦
    (QuotientAddGroup.eq_zero_iff _).mpr (circleTimesSphereArcClass_mem_span c)

/-- The class of a cycle of `α ∪ β` is the class of its displacement in `ℤ²`. -/
theorem circleTimesSphereCurveHomologyStraightHom_mk (c : (circleTimesSphere r).arcCycles) :
    circleTimesSphereCurveHomologyStraightHom r (CurveHomology.mk _ c) =
      QuotientAddGroup.mk (circleTimesSphereArcClass r c) :=
  CurveHomology.lift_mk _ _ _ c

/-- The class map `CurveHomology → H₁(T²) / ⟨[α], [β]⟩` is zero, since its domain is trivial
(`subsingleton_curveHomology_circleTimesSphere`). -/
@[simp]
theorem circleTimesSphereCurveHomologyStraightHom_eq_zero :
    circleTimesSphereCurveHomologyStraightHom r = 0 :=
  Subsingleton.elim _ _

/-- The class map `CurveHomology → H₁(T²) / ⟨[α], [β]⟩` is injective. -/
theorem circleTimesSphereCurveHomologyStraightHom_injective :
    Function.Injective (circleTimesSphereCurveHomologyStraightHom r) :=
  Function.injective_of_subsingleton _

/-- **The loop dual to `α` is not a cycle of `α ∪ β`.** The class of the straight loop of
direction `(0, 1)`, which generates `H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0)⟩ ≅ ℤ`, is not the class of
any cycle of `α ∪ β`. -/
theorem mk_zero_one_notMem_range_circleTimesSphereCurveHomologyStraightHom :
    (QuotientAddGroup.mk ![0, 1] :
        (Fin 2 → ℤ) ⧸ (Submodule.span ℤ {![1, 0], ![1, 0]}).toAddSubgroup) ∉
      (circleTimesSphereCurveHomologyStraightHom r).range := by
  rintro ⟨ξ, hξ⟩
  have h : (![0, 1] : Fin 2 → ℤ) ∈ Submodule.span ℤ {![1, 0], ![1, 0]} := by
    simpa [QuotientAddGroup.eq_zero_iff] using hξ.symm
  simpa using (mem_span_lens_iff 0 1).mp h

/-- **The image of `CurveHomology` is proper.** The class map
`CurveHomology → H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0)⟩ ≅ ℤ` is not onto. -/
theorem not_surjective_circleTimesSphereCurveHomologyStraightHom :
    ¬Function.Surjective (circleTimesSphereCurveHomologyStraightHom r) := fun h ↦
  mk_zero_one_notMem_range_circleTimesSphereCurveHomologyStraightHom (h _)

/-- **The class `ε(p₀, p₁)` is the class of the drawn loop.** Under the class map, the class
`ε(p₀, p₁)` of the region system, built from paths in the arcs of `α ∪ β`, is the class modulo
`⟨[α], [β]⟩` of the loop drawn on the torus from `p₀` to `p₁` along `α` and back along `β`, for
any height `ε` of the curve `β`. -/
theorem circleTimesSphereCurveHomologyStraightHom_epsilon (ε : ℝ) :
    circleTimesSphereCurveHomologyStraightHom r
        ((circleTimesSphere r).epsilon (circleTimesSphereGenerator r 0)
          (circleTimesSphereGenerator r 1)) =
      QuotientAddGroup.mk (torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ one_ne_zero)
        (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
          (X := TopCat.of (UnitAddTorus (Fin 2))) (circleTimesSphereLoop ε)))) := by
  rw [torusFirstHomologyEquiv_circleTimesSphereLoop]
  simp

/-! ### `CurveHomology` and `H₁(S¹ × S²)` -/

variable (r) in
/-- **The curve homology of the diagram of `S¹ × S²` in `H₁(S¹ × S²; ℤ)`.** The class map
`CurveHomology → H₁(T²) / ⟨[α], [β]⟩` (`circleTimesSphereCurveHomologyStraightHom`), followed by
the identification of `H₁(T²) / ⟨[α], [β]⟩` with the first singular homology of `S¹ × S²` by the
drawing of the torus on the Heegaard torus of `S¹ × S²`, the `0`-surgery on the unknot
(`TauCeti.circleTimesSphereDiagramQuotientEquiv`). Its domain is trivial, so it is zero
(`circleTimesSphereCurveHomologySingularHom_eq_zero`) and injective
(`circleTimesSphereCurveHomologySingularHom_injective`), but not onto
(`not_surjective_circleTimesSphereCurveHomologySingularHom`). -/
def circleTimesSphereCurveHomologySingularHom :
    (circleTimesSphere r).CurveHomology →+
      ((singularChains ℤ).obj
        (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 1 :=
  circleTimesSphereDiagramQuotientEquiv.toAddMonoidHom.comp
    (circleTimesSphereCurveHomologyStraightHom r)

/-- The map `CurveHomology → H₁(S¹ × S²; ℤ)` is the class map
`circleTimesSphereCurveHomologyStraightHom` followed by
`TauCeti.circleTimesSphereDiagramQuotientEquiv`. -/
theorem circleTimesSphereCurveHomologySingularHom_apply (x : (circleTimesSphere r).CurveHomology) :
    circleTimesSphereCurveHomologySingularHom r x =
      circleTimesSphereDiagramQuotientEquiv (circleTimesSphereCurveHomologyStraightHom r x) := by
  rw [circleTimesSphereCurveHomologySingularHom, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]

/-- **The image of a cycle is the image of its lattice class.** The map
`CurveHomology → H₁(S¹ × S²; ℤ)` sends the class of a cycle of `α ∪ β` to the image in `S¹ × S²`,
along the drawing of the diagram on its Heegaard torus, of its lattice class
`circleTimesSphereArcClass` in `H₁(ℝ² / ℤ²; ℤ) = ℤ²`. -/
theorem circleTimesSphereCurveHomologySingularHom_mk (c : (circleTimesSphere r).arcCycles) :
    circleTimesSphereCurveHomologySingularHom r (CurveHomology.mk _ c) =
      singularHomologyMap ℤ 1 unknotZeroDehnFilling.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm
          (circleTimesSphereArcClass r c)) := by
  rw [circleTimesSphereCurveHomologySingularHom_apply, circleTimesSphereCurveHomologyStraightHom_mk,
    circleTimesSphereDiagramQuotientEquiv_mk]

/-- The map `CurveHomology → H₁(S¹ × S²; ℤ)` is zero, since its domain is trivial
(`subsingleton_curveHomology_circleTimesSphere`). -/
@[simp]
theorem circleTimesSphereCurveHomologySingularHom_eq_zero :
    circleTimesSphereCurveHomologySingularHom r = 0 :=
  Subsingleton.elim _ _

/-- The map `CurveHomology → H₁(S¹ × S²; ℤ)` is injective. -/
theorem circleTimesSphereCurveHomologySingularHom_injective :
    Function.Injective (circleTimesSphereCurveHomologySingularHom r) :=
  Function.injective_of_subsingleton _

/-- **A generator of `H₁(S¹ × S²; ℤ)` is not in the image of `CurveHomology`.** The class in
`H₁(S¹ × S²; ℤ)` of the straight loop of direction `(0, 1)` drawn on the Heegaard torus, the image
of a generator of `ℤ² / ⟨(1, 0)⟩` under `TauCeti.circleTimesSphereDiagramQuotientEquiv`, is not
the image of any class of `CurveHomology`. -/
theorem singularHomologyMap_zero_one_notMem_range_circleTimesSphereCurveHomologySingularHom :
    singularHomologyMap ℤ 1 unknotZeroDehnFilling.unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm ![0, 1]) ∉
      (circleTimesSphereCurveHomologySingularHom r).range := by
  rintro ⟨ξ, hξ⟩
  refine mk_zero_one_notMem_range_circleTimesSphereCurveHomologyStraightHom (r := r)
    ⟨ξ, circleTimesSphereDiagramQuotientEquiv.injective ?_⟩
  rw [← circleTimesSphereCurveHomologySingularHom_apply, hξ,
    circleTimesSphereDiagramQuotientEquiv_mk]

/-- **The image of `CurveHomology` in `H₁(S¹ × S²; ℤ)` is proper.** The map
`CurveHomology → H₁(S¹ × S²; ℤ) ≅ ℤ` is not onto: the curve homology of this diagram, which is
trivial, does not exhaust `H₁(S¹ × S²; ℤ)`. -/
theorem not_surjective_circleTimesSphereCurveHomologySingularHom :
    ¬Function.Surjective (circleTimesSphereCurveHomologySingularHom r) := fun h ↦
  singularHomologyMap_zero_one_notMem_range_circleTimesSphereCurveHomologySingularHom (h _)

/-- **The class `ε(p₀, p₁)` in the first homology of `S¹ × S²`.** Under the map
`CurveHomology → H₁(S¹ × S²; ℤ)`, the class `ε(p₀, p₁)` of the region system is the class in
`S¹ × S²` of the loop drawn on its Heegaard torus from `p₀` to `p₁` along `α` and back along `β`,
for any height `ε` of the curve `β`. -/
theorem circleTimesSphereCurveHomologySingularHom_epsilon (ε : ℝ) :
    circleTimesSphereCurveHomologySingularHom r
        ((circleTimesSphere r).epsilon (circleTimesSphereGenerator r 0)
          (circleTimesSphereGenerator r 1)) =
      singularHomologyMap ℤ 1 unknotZeroDehnFilling.unknotDiagramTorusMap
        (HurewiczOne.H₁AddEquivHomology ℤ _ (HurewiczOne.loopClass ℤ
          (X := TopCat.of (UnitAddTorus (Fin 2))) (circleTimesSphereLoop ε))) := by
  rw [circleTimesSphereCurveHomologySingularHom_apply,
    circleTimesSphereCurveHomologyStraightHom_epsilon, circleTimesSphereDiagramQuotientEquiv_mk,
    LinearEquiv.symm_apply_apply]

end HeegaardRegionSystem

end TauCeti
