/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AddBasepoint
public import TauCeti.LowDimTopology.Heegaard.Summand

/-!
# Adding a basepoint, curve homology and the `ε`-classes

Adding a basepoint (`TauCeti.HeegaardRegionSystem.addBasepoint`) draws a small `α`-circle and a
small `β`-circle inside a region `r₀`, meeting in two new points. Geometrically it does not
change the three-manifold `Y` presented by the diagram. This file shows that on the incidence data
it does not change the group `TauCeti.HeegaardRegionSystem.CurveHomology` in which the classes
`ε(x, y)` live (for an actual diagram, the image of `H₁(α ∪ β)` in `H₁(Y; ℤ)`), nor the classes
themselves.

**Curve homology.** Extending a `1`-chain on `α ∪ β` by zero on the four new arcs
(`TauCeti.HeegaardRegionSystem.inlChain`) keeps its boundary, so it carries cycles to cycles.
It carries relations to relations and reflects them: a domain of the new diagram restricts to a
domain of the old one with the old boundary on the old arcs, and a domain of the old diagram
extends to the new one by filling the disc enclosed by the new circles with the multiplicity of
`r₀` (`TauCeti.HeegaardRegionSystem.inlChain_mem_arcRelations_addBasepoint_iff`). Every cycle of
the new diagram is homologous to the extension of its restriction to the old arcs: the difference
lies on the new circles, and a multiple of the boundary of the `α`-crescent, the region inside
the new `α`-circle only, makes it constant on each of them, a combination of whole curves
(`TauCeti.HeegaardRegionSystem.sub_inlChain_mem_arcRelations_addBasepoint`). So extension by zero
identifies the two curve homology groups
(`TauCeti.HeegaardRegionSystem.addBasepointCurveHomologyEquiv`, an instance of
`TauCeti.HeegaardRegionSystem.CurveHomology.inlEquiv`).

**The classes `ε`.** A chain connecting `x` to `y` extends to a chain connecting `(x, k)` to
`(y, k)`, and `(y, i)` and `(y, j)` are joined by a domain, so `ε((x, i), (y, j))` is the image of
`ε(x, y)` whatever the new points `i` and `j`
(`TauCeti.HeegaardRegionSystem.epsilon_addBasepointGenerator`). In particular `(x, 0)` and `(x, 1)`
lie in the same `ε`-class
(`TauCeti.HeegaardRegionSystem.epsilonClass_addBasepointGenerator_eq_iff`), so adding a basepoint
identifies the `ε`-classes (`TauCeti.HeegaardRegionSystem.EpsilonClass`) of the two diagrams
(`TauCeti.HeegaardRegionSystem.addBasepointEpsilonClassEquiv`), and this identification carries
the difference `ε(c, d)` of two classes to the image of their difference
(`TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_addBasepointEpsilonClassEquiv`). On an actual
diagram `ε(x, y)` is the Poincaré dual of `s_z(y) - s_z(x)`, so the `ε`-classes are the spin^c
structures represented by generators, and these statements are their incidence-level form.

## Main definitions

* `TauCeti.HeegaardRegionSystem.addBasepointCurveHomologyEquiv`: the identification of the curve
  homology groups of a diagram and of the diagram with an added basepoint.
* `TauCeti.HeegaardRegionSystem.addBasepointEpsilonClassEquiv`: the identification of the
  `ε`-classes of a diagram with those of the diagram with an added basepoint.

## Main results

* `TauCeti.HeegaardRegionSystem.inlChain_mem_arcRelations_addBasepoint_iff`: an old chain is a
  relation of the new diagram exactly when it is one of the old diagram.
* `TauCeti.HeegaardRegionSystem.sub_inlChain_mem_arcRelations_addBasepoint`: every cycle of the new
  diagram is homologous to an old one.
* `TauCeti.HeegaardRegionSystem.epsilon_addBasepointGenerator`: `ε((x, i), (y, j))` is the image
  of `ε(x, y)`.
* `TauCeti.HeegaardRegionSystem.epsilonClass_addBasepointGenerator_eq_iff`: adding a basepoint
  preserves and reflects lying in the same `ε`-class, whatever the new points.
* `TauCeti.HeegaardRegionSystem.EpsilonClass.epsilon_addBasepointEpsilonClassEquiv`: the
  identification of `ε`-classes carries differences to differences.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (the classes `ε(x, y)`).
* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830)
  (multipointed diagrams and the addition of basepoints).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint)

section Chain

variable (r₀ : Region)

/-- The boundary of an old chain in the diagram with an added basepoint is its old boundary, with
no coefficient at the new points. -/
theorem arcBoundary_addBasepoint_inlChain (c : (Point → ℤ) × (Point → ℤ)) :
    (H.addBasepoint r₀).arcBoundary (inlChain c) =
      Sum.elim (H.arcBoundary c) 0 := by
  ext (q | k) <;> simp

variable {r₀} in
/-- An old chain is a cycle of the diagram with an added basepoint exactly when it is a cycle of
the old diagram. -/
theorem inlChain_mem_arcCycles_addBasepoint_iff {c : (Point → ℤ) × (Point → ℤ)} :
    inlChain c ∈ (H.addBasepoint r₀).arcCycles ↔ c ∈ H.arcCycles := by
  simp [funext_iff, Sum.forall]

variable {r₀} in
/-- A `1`-chain of the diagram with an added basepoint that is a combination of whole curves
restricts on the old arcs to a combination of whole old curves. -/
theorem comp_inl_mem_curveCycles_of_mem_curveCycles_addBasepoint
    {e : (Point ⊕ Fin 2 → ℤ) × (Point ⊕ Fin 2 → ℤ)} (he : e ∈ (H.addBasepoint r₀).curveCycles) :
    (e.1 ∘ Sum.inl, e.2 ∘ Sum.inl) ∈ H.curveCycles := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_curveCycles_iff_exists.mp he
  exact mem_curveCycles_iff_exists.mpr ⟨⟨a ∘ Fin.castSucc, fun p => by simpa using ha (.inl p)⟩,
    ⟨b ∘ Fin.castSucc, fun p => by simpa using hb (.inl p)⟩⟩

variable {r₀} in
/-- An old chain is a combination of whole curves of the diagram with an added basepoint exactly
when it is a combination of whole old curves, the new circles being taken with coefficient
zero. -/
theorem inlChain_mem_curveCycles_addBasepoint_iff {c : (Point → ℤ) × (Point → ℤ)} :
    inlChain c ∈ (H.addBasepoint r₀).curveCycles ↔ c ∈ H.curveCycles := by
  refine ⟨fun h => by simpa using H.comp_inl_mem_curveCycles_of_mem_curveCycles_addBasepoint h,
    fun h => ?_⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_curveCycles_iff_exists.mp h
  refine mem_curveCycles_iff_exists.mpr ⟨⟨Fin.lastCases 0 a, ?_⟩, ⟨Fin.lastCases 0 b, ?_⟩⟩ <;>
    rintro (p | k) <;> simp [ha, hb]

/-- Filling the disc enclosed by the two new circles with the multiplicity of `r₀` extends a
domain `D` of the old diagram to one of the diagram with an added basepoint, whose boundary is
the old boundary of `D`. -/
theorem domainBoundary_addBasepoint_sumElim (D : Region → ℤ) :
    (H.addBasepoint r₀).domainBoundary (Sum.elim D fun _ => D r₀) =
      inlChain (H.domainBoundary D) := by
  refine Prod.ext ?_ ?_ <;> ext (q | k)
  · simp
  · fin_cases k <;> simp
  · simp
  · fin_cases k <;> simp

variable {r₀} in
/-- An old chain is a relation of the diagram with an added basepoint exactly when it is a
relation of the old diagram. A domain of the new diagram restricts to a domain of the old one,
and a domain of the old diagram extends to the new one by filling the enclosed disc with the
multiplicity of `r₀`. -/
@[simp]
theorem inlChain_mem_arcRelations_addBasepoint_iff {c : (Point → ℤ) × (Point → ℤ)} :
    inlChain c ∈ (H.addBasepoint r₀).arcRelations ↔ c ∈ H.arcRelations := by
  simp only [mem_arcRelations_iff]
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D ∘ Sum.inl, ?_⟩
    -- The restriction to the old arcs of the boundary of `D` is the boundary of its restriction.
    have hres : ((inlChain c - (H.addBasepoint r₀).domainBoundary D).1 ∘ Sum.inl,
        (inlChain c - (H.addBasepoint r₀).domainBoundary D).2 ∘ Sum.inl) =
        c - H.domainBoundary (D ∘ Sum.inl) :=
      Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
    exact hres ▸ H.comp_inl_mem_curveCycles_of_mem_curveCycles_addBasepoint hD
  · rintro ⟨D, hD⟩
    refine ⟨Sum.elim D fun _ => D r₀, ?_⟩
    rwa [domainBoundary_addBasepoint_sumElim, ← map_sub, inlChain_mem_curveCycles_addBasepoint_iff]

variable {r₀} in
/-- A cycle of the diagram with an added basepoint restricts on the old arcs to a cycle of the old
diagram. -/
theorem comp_inl_mem_arcCycles_of_mem_arcCycles_addBasepoint
    {e : (Point ⊕ Fin 2 → ℤ) × (Point ⊕ Fin 2 → ℤ)} (he : e ∈ (H.addBasepoint r₀).arcCycles) :
    (e.1 ∘ Sum.inl, e.2 ∘ Sum.inl) ∈ H.arcCycles := by
  rw [mem_arcCycles_iff] at he ⊢
  funext q
  simpa using congrFun he (Sum.inl q)

variable {r₀} in
/-- **Every cycle of the diagram with an added basepoint is homologous to an old one**: it differs
from the old chain of its restriction to the old arcs by a relation. That difference lies on the
two new circles; removing a multiple of the boundary of the `α`-crescent leaves it constant on
each new circle, a combination of whole curves. -/
theorem sub_inlChain_mem_arcRelations_addBasepoint
    {e : (Point ⊕ Fin 2 → ℤ) × (Point ⊕ Fin 2 → ℤ)} (he : e ∈ (H.addBasepoint r₀).arcCycles) :
    e - inlChain (e.1 ∘ Sum.inl, e.2 ∘ Sum.inl) ∈
      (H.addBasepoint r₀).arcRelations := by
  rw [mem_arcCycles_iff] at he
  -- The cycle condition at the new point `Sum.inr 0`.
  have h0 : e.1 (Sum.inr 1) - e.1 (Sum.inr 0) + (e.2 (Sum.inr 1) - e.2 (Sum.inr 0)) = 0 := by
    simpa using congrFun he (Sum.inr 0)
  rw [mem_arcRelations_iff]
  refine ⟨Sum.elim 0 (Pi.single 0 (e.1 (Sum.inr 0) - e.1 (Sum.inr 1))), ?_⟩
  refine mem_curveCycles_iff_exists.mpr
    ⟨⟨Fin.lastCases (e.1 (Sum.inr 1)) 0, ?_⟩, ⟨Fin.lastCases (e.2 (Sum.inr 1)) 0, ?_⟩⟩ <;>
    rintro (p | k)
  · simp
  · fin_cases k <;> simp
  · simp
  · fin_cases k <;> simp
    omega

end Chain

section CurveHomology

variable (r₀ : Region)

/-- **Adding a basepoint does not change curve homology.** Extending old cycles by zero on the two
new circles (`TauCeti.HeegaardRegionSystem.inlChain`) identifies the group of the old
diagram in which the classes `ε` live with that of the diagram with an added basepoint. -/
noncomputable def addBasepointCurveHomologyEquiv :
    H.CurveHomology ≃+ (H.addBasepoint r₀).CurveHomology :=
  CurveHomology.inlEquiv H (H.addBasepoint r₀)
    (fun _ hc => (H.inlChain_mem_arcCycles_addBasepoint_iff).mpr hc)
    (fun _ => H.inlChain_mem_arcRelations_addBasepoint_iff)
    (fun _ he => H.comp_inl_mem_arcCycles_of_mem_arcCycles_addBasepoint he)
    (fun _ he => H.sub_inlChain_mem_arcRelations_addBasepoint he)

/-- The identification sends the class of a cycle to the class of its extension by zero. -/
@[simp]
theorem addBasepointCurveHomologyEquiv_mk (c : H.arcCycles) :
    H.addBasepointCurveHomologyEquiv r₀ (CurveHomology.mk H c) =
      CurveHomology.mk (H.addBasepoint r₀)
        ⟨inlChain c, (H.inlChain_mem_arcCycles_addBasepoint_iff).mpr c.property⟩ :=
  CurveHomology.inlEquiv_mk _ _ _ _ _ _ c

/-- The inverse identification sends the class of a cycle of the diagram with an added basepoint
to the class of its restriction to the old arcs. -/
@[simp]
theorem addBasepointCurveHomologyEquiv_symm_mk (e : (H.addBasepoint r₀).arcCycles) :
    (H.addBasepointCurveHomologyEquiv r₀).symm (CurveHomology.mk _ e) =
      CurveHomology.mk H
        ⟨(e.val.1 ∘ Sum.inl, e.val.2 ∘ Sum.inl),
          H.comp_inl_mem_arcCycles_of_mem_arcCycles_addBasepoint e.property⟩ :=
  CurveHomology.inlEquiv_symm_mk _ _ _ _ _ _ e

variable {H r₀} in
/-- A chain connecting two old generators, extended by zero on the new circles, connects them in
the diagram with an added basepoint, with the same new point. -/
theorem IsConnectingChain.addBasepoint {x y : H.Generator} {c : (Point → ℤ) × (Point → ℤ)}
    (hc : H.IsConnectingChain x y c) (k : Fin 2) :
    (H.addBasepoint r₀).IsConnectingChain (H.addBasepointGenerator r₀ x k)
      (H.addBasepointGenerator r₀ y k) (inlChain c) := by
  obtain ⟨hα, hβ⟩ := isConnectingChain_iff.mp hc
  rw [isConnectingChain_iff]
  constructor <;> ext (q | m)
  · simpa using congrFun hα q
  · simp
  · simpa using congrFun hβ q
  · simp

/-- **Adding a basepoint transports the classes `ε`**: the class `ε((x, i), (y, j))` in the
diagram with an added basepoint is the image of `ε(x, y)`, whatever the new points `i` and `j`. -/
@[simp]
theorem epsilon_addBasepointGenerator (x y : H.Generator) (i j : Fin 2) :
    (H.addBasepoint r₀).epsilon (H.addBasepointGenerator r₀ x i)
        (H.addBasepointGenerator r₀ y j) =
      H.addBasepointCurveHomologyEquiv r₀ (H.epsilon x y) := by
  -- Change the generator first and then the new point, along a domain.
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  obtain ⟨D, hD⟩ := H.epsilon_eq_zero_iff.mp (H.epsilon_self y)
  rw [← (H.addBasepoint r₀).epsilon_add_epsilon _ (H.addBasepointGenerator r₀ y i),
    (hD.addBasepoint i j).epsilon_eq_zero, add_zero, (hc.addBasepoint i).epsilon_eq,
    hc.epsilon_eq, addBasepointCurveHomologyEquiv_mk]

end CurveHomology

section AddBasepoint

variable (r₀ : Region)

/-- Adding a basepoint does not change the `ε`-classes: the generators `(x, i)` and `(y, j)` of
the diagram with an added basepoint lie in the same class exactly when `x` and `y` lie in the same
class, whatever the new points `i` and `j`. -/
@[simp]
theorem epsilonClass_addBasepointGenerator_eq_iff {x y : H.Generator} {i j : Fin 2} :
    (H.addBasepoint r₀).epsilonClass (H.addBasepointGenerator r₀ x i) =
        (H.addBasepoint r₀).epsilonClass (H.addBasepointGenerator r₀ y j) ↔
      H.epsilonClass x = H.epsilonClass y := by
  simp only [epsilonClass_eq_epsilonClass_iff_exists_isDomainBetween]
  exact ⟨fun ⟨D, hD⟩ => ⟨_, ((H.isDomainBetween_addBasepoint_iff r₀).mp hD).1⟩,
    fun ⟨D, hD⟩ => ⟨_, hD.addBasepoint i j⟩⟩

/-- The identification of the `ε`-classes of a diagram with those of the diagram with an added
basepoint, sending the class of `x` to the common class of `(x, 0)` and `(x, 1)`. -/
noncomputable def addBasepointEpsilonClassEquiv :
    H.EpsilonClass ≃ (H.addBasepoint r₀).EpsilonClass :=
  EpsilonClass.equivOfSurjective (H.addBasepointGenerator r₀ · 0)
    (fun _ _ => H.epsilonClass_addBasepointGenerator_eq_iff r₀) fun c => by
      obtain ⟨g, rfl⟩ := epsilonClass_surjective _ c
      obtain ⟨⟨x, k⟩, rfl⟩ := H.addBasepointGenerator_surjective r₀ g
      exact ⟨x, (H.epsilonClass_addBasepointGenerator_eq_iff r₀).mpr rfl⟩

/-- The identification sends the class of `x` to the class of `(x, k)`, for either new point
`k`. -/
theorem addBasepointEpsilonClassEquiv_epsilonClass (x : H.Generator) (k : Fin 2) :
    H.addBasepointEpsilonClassEquiv r₀ (H.epsilonClass x) =
      (H.addBasepoint r₀).epsilonClass (H.addBasepointGenerator r₀ x k) :=
  (EpsilonClass.equivOfSurjective_epsilonClass _ _ _ x).trans
    ((H.epsilonClass_addBasepointGenerator_eq_iff r₀).mpr rfl)

/-- The identification sends the class of `x` to the class of `(x, 0)`. This is the case `k = 0`
of `addBasepointEpsilonClassEquiv_epsilonClass`, stated for `simp`. -/
@[simp]
theorem addBasepointEpsilonClassEquiv_epsilonClass_zero (x : H.Generator) :
    H.addBasepointEpsilonClassEquiv r₀ (H.epsilonClass x) =
      (H.addBasepoint r₀).epsilonClass (H.addBasepointGenerator r₀ x 0) :=
  H.addBasepointEpsilonClassEquiv_epsilonClass r₀ x 0

/-- The generator `(x, k)` of the diagram with an added basepoint lies in the class corresponding
to `c` exactly when `x` lies in `c`. -/
@[simp]
theorem epsilonClass_addBasepointGenerator_eq_addBasepointEpsilonClassEquiv_iff {x : H.Generator}
    {k : Fin 2} {c : H.EpsilonClass} :
    (H.addBasepoint r₀).epsilonClass (H.addBasepointGenerator r₀ x k) =
        H.addBasepointEpsilonClassEquiv r₀ c ↔ H.epsilonClass x = c := by
  rw [← H.addBasepointEpsilonClassEquiv_epsilonClass r₀ x k, Equiv.apply_eq_iff_eq]

/-- **Adding a basepoint transports the differences of `ε`-classes**: the difference of the
images of two `ε`-classes is the image of their difference under the identification of curve
homology groups. -/
@[simp]
theorem EpsilonClass.epsilon_addBasepointEpsilonClassEquiv (c d : H.EpsilonClass) :
    EpsilonClass.epsilon (H.addBasepoint r₀) (H.addBasepointEpsilonClassEquiv r₀ c)
        (H.addBasepointEpsilonClassEquiv r₀ d) =
      H.addBasepointCurveHomologyEquiv r₀ (EpsilonClass.epsilon H c d) :=
  EpsilonClass.epsilon_equivOfSurjective _ _
    (fun x y => H.epsilon_addBasepointGenerator r₀ x y 0 0) c d

end AddBasepoint

end HeegaardRegionSystem

end TauCeti
