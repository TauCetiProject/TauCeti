/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AddBasepoint.Summand
public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Basic
public import TauCeti.LowDimTopology.Heegaard.MapRegion.CurveHomology
public import TauCeti.LowDimTopology.Heegaard.PointStabilization

/-!
# The connected sum with `S¹ × S²` does not change curve homology or the `ε`-classes

The connected sum of a pointed Heegaard diagram of `Y` with the genus-one diagram of `S¹ × S²`,
taken in a region `R₀` (`TauCeti.HeegaardRegionSystem.sumCircleTimesSphere`), draws a small
`α`-circle and a small `β`-circle in `R₀`, meeting in two new points, and joins the lens enclosed by
both circles to the rest of `R₀` by a tube. On the incidence data it is the diagram with a
basepoint added in `R₀` (`TauCeti.HeegaardRegionSystem.addBasepoint`), relabelled so that the lens
becomes part of `R₀`. Its generators are the pairs `(x, k)` of a generator `x` of the original
diagram and a new point `k`. This file shows that the classes `ε((x, i), (y, j))` of the connected
sum are the classes `ε(x, y)` of the original diagram, in the same group.

**Curve homology.** The only domain of the diagram with an added basepoint that is not a domain of
the connected sum, up to domains of the connected sum, is the lens `L`. The lens and the
`α`-crescent `C_α` together form the disc bounded by the new `α`-circle, so the boundary of `L` is
the new `α`-circle minus the boundary of the bigon `C_α`, a relation of the connected sum. Hence
every boundary of a domain of the diagram with an added basepoint is a relation of the connected
sum (`TauCeti.HeegaardRegionSystem.domainBoundary_mem_arcRelations_sumCircleTimesSphere`), and the
two systems have the same curve homology. Composing with the identification for adding a basepoint
(`TauCeti.HeegaardRegionSystem.addBasepointCurveHomologyEquiv`) gives
`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereCurveHomologyEquiv`. Geometrically, the
meridian of the tube is isotopic to the new `α`-circle, which bounds a compressing disc in
`Y # (S¹ × S²)`. The group is the image of `H₁(α ∪ β)` in `H₁(Y # (S¹ × S²); ℤ)`, which misses
the class of the `S¹`-factor, since that factor runs once through the tube.

**The classes `ε`.** The identification carries `ε((x, i), (y, j))` to `ε(x, y)`, whatever the new
points `i` and `j` (`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereCurveHomologyEquiv_epsilon`).
So the generators `(x, i)` and `(y, j)` of the connected sum lie in the same `ε`-class exactly when
`x` and `y` do (`TauCeti.HeegaardRegionSystem.epsilonClass_sumCircleTimesSphere_eq_iff`), and the
two diagrams have the same `ε`-classes, with the same differences
(`TauCeti.HeegaardRegionSystem.sumCircleTimesSphereEpsilonClassEquiv`). On actual diagrams the
`ε`-classes are the spin^c structures represented by generators, and this is the incidence-level
form of the fact that every generator of the connected sum represents a spin^c structure
`s # s₀`, with `s₀` the torsion spin^c structure of `S¹ × S²`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.sumCircleTimesSphereCurveHomologyEquiv`: the identification of the
  curve homology of the connected sum with that of the original diagram.
* `TauCeti.HeegaardRegionSystem.sumCircleTimesSphereEpsilonClassEquiv`: the identification of
  their `ε`-classes.

## Main results

* `TauCeti.HeegaardRegionSystem.domainBoundary_mem_arcRelations_sumCircleTimesSphere`: the
  boundary of every domain of the diagram with an added basepoint is a relation of the connected
  sum.
* `TauCeti.HeegaardRegionSystem.sumCircleTimesSphereCurveHomologyEquiv_epsilon`: the
  identification carries `ε((x, i), (y, j))` to `ε(x, y)`.
* `TauCeti.HeegaardRegionSystem.epsilonClass_sumCircleTimesSphere_eq_iff`: `(x, i)` and `(y, j)`
  lie in the same `ε`-class exactly when `x` and `y` do.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes `ε(x, y)`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: properties and
  applications*, Ann. of Math. **159** (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202), §6 (the connected sum formula).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint) (r₀ : Region)

/-- **Every boundary of a domain of the diagram with an added basepoint is a relation of the
connected sum with `S¹ × S²`.** A domain differs from the pullback of a domain of the connected sum
by a multiple of the lens, and the lens together with the `α`-crescent is the disc bounded by the
new `α`-circle, so the boundary of the lens is the new `α`-circle minus the boundary of the
`α`-crescent, which is a domain of the connected sum. -/
theorem domainBoundary_mem_arcRelations_sumCircleTimesSphere (D : Region ⊕ Fin 3 → ℤ) :
    (H.addBasepoint r₀).domainBoundary D ∈ (H.sumCircleTimesSphere r₀).arcRelations := by
  classical
  -- the domain of the connected sum agreeing with `D` away from the lens
  set D' : Region ⊕ Fin 2 → ℤ := Sum.elim (D ∘ Sum.inl) ![D (Sum.inr 0), D (Sum.inr 1)]
  -- the `α`-crescent and the lens: the disc bounded by the new `α`-circle
  set A := (H.addBasepoint r₀).alphaComponentDomain (Sum.inr 2)
  have hA : (H.addBasepoint r₀).domainBoundary A ∈ (H.addBasepoint r₀).curveCycles :=
    mem_curveCycles_iff.mpr ⟨by simp [A], by simp [A]⟩
  -- the `α`-crescent is a domain of the connected sum
  have hC : (Pi.single (Sum.inr 0) 1 : Region ⊕ Fin 3 → ℤ) =
      (Pi.single (Sum.inr 0) 1 : Region ⊕ Fin 2 → ℤ) ∘ sumCircleTimesSphereRegion r₀ := by
    funext r
    rcases r with r | k
    · simp
    · fin_cases k <;> simp
  have hD : D = D' ∘ sumCircleTimesSphereRegion r₀ + (D (Sum.inr 2) - D (Sum.inl r₀)) •
      (A - (Pi.single (Sum.inr 0) 1 : Region ⊕ Fin 2 → ℤ) ∘ sumCircleTimesSphereRegion r₀) := by
    rw [← hC]
    funext r
    rcases r with r | k
    · simp [D', A, alphaComponentDomain_addBasepoint_lens]
    · fin_cases k <;> simp [D', A, alphaComponentDomain_addBasepoint_lens]
  have hrel (E : Region ⊕ Fin 2 → ℤ) : (H.addBasepoint r₀).domainBoundary
      (E ∘ sumCircleTimesSphereRegion r₀) ∈ (H.sumCircleTimesSphere r₀).arcRelations := by
    simpa using (H.sumCircleTimesSphere r₀).domainBoundary_mem_arcRelations E
  have hArel : (H.addBasepoint r₀).domainBoundary A ∈ (H.sumCircleTimesSphere r₀).arcRelations :=
    (H.sumCircleTimesSphere r₀).curveCycles_le_arcRelations (by rwa [curveCycles_mapRegion])
  rw [hD, map_add, map_zsmul, map_sub]
  exact add_mem (hrel D') (zsmul_mem (sub_mem hArel (hrel _)) _)

/-- **The connected sum with `S¹ × S²` does not change curve homology.** The identity of
`1`-chains identifies the curve homology of the connected sum with that of the diagram with an
added basepoint, which restriction to the old arcs identifies with that of the original
diagram. -/
noncomputable def sumCircleTimesSphereCurveHomologyEquiv :
    (H.sumCircleTimesSphere r₀).CurveHomology ≃+ H.CurveHomology :=
  ((H.addBasepoint r₀).mapRegionCurveHomologyEquiv _ _
    (H.domainBoundary_mem_arcRelations_sumCircleTimesSphere r₀)).trans
    (H.addBasepointCurveHomologyEquiv r₀).symm

/-- The identification sends the class of a cycle of the connected sum to the class of its
restriction to the old arcs. -/
@[simp]
theorem sumCircleTimesSphereCurveHomologyEquiv_mk (e : (H.sumCircleTimesSphere r₀).arcCycles) :
    H.sumCircleTimesSphereCurveHomologyEquiv r₀ (CurveHomology.mk _ e) =
      CurveHomology.mk H
        ⟨(e.val.1 ∘ Sum.inl, e.val.2 ∘ Sum.inl),
          H.comp_inl_mem_arcCycles_of_mem_arcCycles_addBasepoint (r₀ := r₀)
            (by simpa using e.property)⟩ := by
  rw [sumCircleTimesSphereCurveHomologyEquiv, AddEquiv.trans_apply,
    coe_mapRegionCurveHomologyEquiv, mapRegionCurveHomologyHom_mk,
    addBasepointCurveHomologyEquiv_symm_mk]

/-- **The connected sum with `S¹ × S²` transports the classes `ε`**: the identification sends
`ε((x, i), (y, j))` to `ε(x, y)`, whatever the new points `i` and `j`. -/
@[simp]
theorem sumCircleTimesSphereCurveHomologyEquiv_epsilon (x y : H.Generator) (i j : Fin 2) :
    H.sumCircleTimesSphereCurveHomologyEquiv r₀
        ((H.sumCircleTimesSphere r₀).epsilon (H.addBasepointGenerator r₀ x i)
          (H.addBasepointGenerator r₀ y j)) =
      H.epsilon x y := by
  rw [sumCircleTimesSphereCurveHomologyEquiv, AddEquiv.trans_apply,
    mapRegionCurveHomologyEquiv_epsilon, epsilon_addBasepointGenerator, AddEquiv.symm_apply_apply]

/-- The inverse identification sends the class of a cycle of the original diagram to the class of
its extension by zero on the new circles. -/
@[simp]
theorem sumCircleTimesSphereCurveHomologyEquiv_symm_mk (c : H.arcCycles) :
    (H.sumCircleTimesSphereCurveHomologyEquiv r₀).symm (CurveHomology.mk H c) =
      CurveHomology.mk _ ⟨addBasepointChain c,
        by simpa using (H.addBasepointChain_mem_arcCycles_iff (r₀ := r₀)).mpr c.property⟩ := by
  rw [sumCircleTimesSphereCurveHomologyEquiv, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    addBasepointCurveHomologyEquiv_mk, mapRegionCurveHomologyEquiv_symm_mk]

/-- The inverse identification sends `ε(x, y)` to `ε((x, i), (y, j))`, for any new points `i` and
`j`. -/
theorem sumCircleTimesSphereCurveHomologyEquiv_symm_epsilon (x y : H.Generator) (i j : Fin 2) :
    (H.sumCircleTimesSphereCurveHomologyEquiv r₀).symm (H.epsilon x y) =
      (H.sumCircleTimesSphere r₀).epsilon (H.addBasepointGenerator r₀ x i)
        (H.addBasepointGenerator r₀ y j) := by
  rw [AddEquiv.symm_apply_eq, sumCircleTimesSphereCurveHomologyEquiv_epsilon]

/-- The inverse identification sends `ε(x, y)` to `ε((x, 0), (y, 0))`. This is the case
`i = j = 0` of `sumCircleTimesSphereCurveHomologyEquiv_symm_epsilon`, stated for `simp`. -/
@[simp]
theorem sumCircleTimesSphereCurveHomologyEquiv_symm_epsilon_zero (x y : H.Generator) :
    (H.sumCircleTimesSphereCurveHomologyEquiv r₀).symm (H.epsilon x y) =
      (H.sumCircleTimesSphere r₀).epsilon (H.addBasepointGenerator r₀ x 0)
        (H.addBasepointGenerator r₀ y 0) :=
  H.sumCircleTimesSphereCurveHomologyEquiv_symm_epsilon r₀ x y 0 0

/-- The generators `(x, i)` and `(y, j)` of the connected sum with `S¹ × S²` lie in the same
`ε`-class exactly when `x` and `y` lie in the same `ε`-class, whatever the new points `i` and
`j`. -/
@[simp]
theorem epsilonClass_sumCircleTimesSphere_eq_iff {x y : H.Generator} {i j : Fin 2} :
    (H.sumCircleTimesSphere r₀).epsilonClass (H.addBasepointGenerator r₀ x i) =
        (H.sumCircleTimesSphere r₀).epsilonClass (H.addBasepointGenerator r₀ y j) ↔
      H.epsilonClass x = H.epsilonClass y := by
  rw [epsilonClass_mapRegion_eq_iff (H.domainBoundary_mem_arcRelations_sumCircleTimesSphere r₀),
    epsilonClass_addBasepointGenerator_eq_iff]

/-- The identification of the `ε`-classes of the connected sum with `S¹ × S²` with those of the
original diagram, sending the class of `(x, k)` to the class of `x`. -/
noncomputable def sumCircleTimesSphereEpsilonClassEquiv :
    (H.sumCircleTimesSphere r₀).EpsilonClass ≃ H.EpsilonClass :=
  ((H.addBasepoint r₀).mapRegionEpsilonClassEquiv _ _
    (H.domainBoundary_mem_arcRelations_sumCircleTimesSphere r₀)).trans
    (H.addBasepointEpsilonClassEquiv r₀).symm

/-- The identification sends the class of `(x, k)` to the class of `x`, for either new point
`k`. -/
@[simp]
theorem sumCircleTimesSphereEpsilonClassEquiv_epsilonClass (x : H.Generator) (k : Fin 2) :
    H.sumCircleTimesSphereEpsilonClassEquiv r₀
        ((H.sumCircleTimesSphere r₀).epsilonClass (H.addBasepointGenerator r₀ x k)) =
      H.epsilonClass x := by
  rw [sumCircleTimesSphereEpsilonClassEquiv, Equiv.trans_apply,
    mapRegionEpsilonClassEquiv_epsilonClass, Equiv.symm_apply_eq,
    addBasepointEpsilonClassEquiv_epsilonClass]

/-- The inverse identification sends the class of `x` to the class of `(x, k)`, for either new
point `k`. -/
theorem sumCircleTimesSphereEpsilonClassEquiv_symm_epsilonClass (x : H.Generator) (k : Fin 2) :
    (H.sumCircleTimesSphereEpsilonClassEquiv r₀).symm (H.epsilonClass x) =
      (H.sumCircleTimesSphere r₀).epsilonClass (H.addBasepointGenerator r₀ x k) := by
  rw [Equiv.symm_apply_eq, sumCircleTimesSphereEpsilonClassEquiv_epsilonClass]

/-- The inverse identification sends the class of `x` to the class of `(x, 0)`. This is the case
`k = 0` of `sumCircleTimesSphereEpsilonClassEquiv_symm_epsilonClass`, stated for `simp`. -/
@[simp]
theorem sumCircleTimesSphereEpsilonClassEquiv_symm_epsilonClass_zero (x : H.Generator) :
    (H.sumCircleTimesSphereEpsilonClassEquiv r₀).symm (H.epsilonClass x) =
      (H.sumCircleTimesSphere r₀).epsilonClass (H.addBasepointGenerator r₀ x 0) :=
  H.sumCircleTimesSphereEpsilonClassEquiv_symm_epsilonClass r₀ x 0

/-- **The connected sum with `S¹ × S²` transports the differences of `ε`-classes**: the
difference of the images of two `ε`-classes is the image of their difference. -/
@[simp]
theorem EpsilonClass.epsilon_sumCircleTimesSphereEpsilonClassEquiv
    (c d : (H.sumCircleTimesSphere r₀).EpsilonClass) :
    EpsilonClass.epsilon H (H.sumCircleTimesSphereEpsilonClassEquiv r₀ c)
        (H.sumCircleTimesSphereEpsilonClassEquiv r₀ d) =
      H.sumCircleTimesSphereCurveHomologyEquiv r₀ (EpsilonClass.epsilon _ c d) := by
  induction c using EpsilonClass.ind with
  | h x =>
    induction d using EpsilonClass.ind with
    | h y =>
      obtain ⟨⟨x, i⟩, rfl⟩ := H.addBasepointGenerator_surjective r₀ x
      obtain ⟨⟨y, j⟩, rfl⟩ := H.addBasepointGenerator_surjective r₀ y
      simp

end HeegaardRegionSystem

end TauCeti
