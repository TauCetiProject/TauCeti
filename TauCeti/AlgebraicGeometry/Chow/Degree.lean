/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.PointCycle
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.Degree

/-!
# Degree on the Chow group of zero-cycles

For a scheme `X` proper over a field `k`, the degree of zero-cycles vanishes on rational
equivalences. Thus `ChowGroup.degree k X : ChowGroup X 0 →+ ℤ` sends the class of
`Σ n_x [x]` to `Σ n_x [κ(x) : k]`. No smoothness, reducedness, irreducibility or rational
point is required.

The supporting integral curves of a rational equivalence on `X` are proper. Each principal
cycle has degree zero by `AlgebraicCycle.degree_div`, and only finitely many supporting
curves occur, since their supports are locally finite and `X` is quasi-compact.

The degree agrees with `Chow.cyclesDegree` on representatives (`ChowGroup.degree_cycleClass`),
so a closed point `x` has degree `[κ(x) : k]` by `Chow.cyclesDegree_single`. It evaluates `n`
times a rational point to `n` (`ChowGroup.degree_cycleClass_single_of_section`), and is preserved
by the closed-immersion pushforward on Chow groups (`ChowGroup.degree_pushforward`).
On the spectrum of a field, every zero-cycle class is its degree times the class
`ChowGroup.pointClass` of the point (`ChowGroup.eq_degree_smul_pointClass`).
Properness is needed: on the affine line the degree does not descend to the Chow group
(`TauCeti.AlgebraicGeometry.Chow.AffineLinePushforwardExample.not_exists_degree_affineLine`).

## References

* W. Fulton, *Intersection Theory*, 2nd ed. (1998), §1.4.
* The Stacks Project, Section 42.41, [Tag 0AZ0](https://stacks.math.columbia.edu/tag/0AZ0).
-/

public section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsLocallyNoetherian X] [IsProper (X ↘ Spec (.of k))]

omit [IsLocallyNoetherian X] [IsProper (X ↘ Spec (.of k))] in
variable (X) in
/-- The generic point of a curve over a field is a point of dimension one. -/
theorem genericPoint_mem_pointsOfDimension_of_isCurveOver [X.IsCurveOver k] :
    genericPoint X ∈ pointsOfDimension X 1 := by
  have h := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k
  rw [← (genericPoint_spec X).height_eq_topologicalKrullDim] at h
  exact mem_pointsOfDimension.mpr ⟨1, by exact_mod_cast h, by norm_num⟩

/-- The cycle of a rational equivalence between zero-cycles on a proper scheme has degree zero.
The supporting curves may be singular. -/
lemma RatEquivFamily.degree_cycle (F : RatEquivFamily X 0) :
    haveI := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
    AlgebraicCycle.degree (X ↘ Spec (.of k)) F.cycle = 0 := by
  have := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  classical
  let : Fintype F.ι := F.locallyFinite.fintypeOfCompact fun j ↦ Set.range_nonempty (F.i j)
  rw [F.cycle_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let _ : (F.W j).Over (Spec (.of k)) := ⟨F.i j ≫ X ↘ Spec (.of k)⟩
  have : (F.i j).IsOver (Spec (.of k)) := ⟨rfl⟩
  have := (F.i j).isProper_over (Spec (.of k))
  have : (F.W j).IsCurveOver k := by
    refine ⟨?_⟩
    obtain ⟨n, hn, hn'⟩ := mem_pointsOfDimension.mp (F.genericPoint_mem j)
    have : n = 1 := by omega
    subst n
    rw [← (genericPoint_spec (F.W j)).height_eq_topologicalKrullDim, hn]
    norm_cast
  have : CompactSpace (F.W j) := QuasiCompact.compactSpace_of_compactSpace (F.i j)
  rw [RatEquivFamily.component_def, AlgebraicCycle.degree_map_height k (F.i j),
    AlgebraicCycle.degree_div k]

/-- On a proper scheme over a field, every zero-cycle rationally equivalent to zero has
degree zero. -/
lemma cyclesDegree_eq_zero_of_mem_ratEquiv {α : cyclesOfDimension X 0}
    (hα : α ∈ RatEquiv X 0) :
    haveI := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
    cyclesDegree k X α = 0 := by
  have := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  rw [cyclesDegree_eq_degree, ← hF]
  exact F.degree_cycle k

namespace ChowGroup

/-- The degree of a zero-cycle class on a proper scheme over a field:
`Σ n_x [x] ↦ Σ n_x [κ(x) : k]`. -/
noncomputable def degree (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsLocallyNoetherian X] [IsProper (X ↘ Spec (.of k))] : ChowGroup X 0 →+ ℤ :=
  haveI := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  lift (cyclesDegree k X) fun _ hα ↦ cyclesDegree_eq_zero_of_mem_ratEquiv k hα

/-- The degree of a cycle class is the degree of its representative. -/
@[simp]
lemma degree_cycleClass (α : cyclesOfDimension X 0) :
    haveI := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
    degree k X (cycleClass α) = cyclesDegree k X α :=
  lift_cycleClass _ _ _

/-- At a rational point of a proper scheme, the class of `n` times the point has degree `n`. -/
lemma degree_cycleClass_single_of_section [DecidableEq X] {s : Spec (.of k) ⟶ X}
    (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) (n : ℤ) :
    degree k X (cycleClass ⟨_, single_mem_cyclesOfDimension_zero
      (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hs) n⟩) = n := by
  have := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  rw [degree_cycleClass, cyclesDegree_single_of_section k hs]

omit [IsProper (X ↘ Spec (.of k))] in
/-- Closed-immersion pushforward into a proper scheme over `k` preserves degree. -/
@[simp]
lemma degree_pushforward {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsLocallyNoetherian Y] [IsProper (Y ↘ Spec (.of k))] (i : X ⟶ Y) [i.IsOver (Spec (.of k))]
    [IsClosedImmersion i] (α : ChowGroup X 0) :
    haveI := i.isProper_over (Spec (.of k))
    degree k Y (pushforward i α) = degree k X α := by
  have := i.isProper_over (Spec (.of k))
  have := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  have := QuasiCompact.compactSpace_of_compactSpace i
  obtain ⟨α, rfl⟩ := cycleClass_surjective α
  rw [pushforward_cycleClass, degree_cycleClass, degree_cycleClass,
    ← cyclesMap_eq_cyclesPushforward k i, cyclesDegree_cyclesMap]

section Point

/-- The class `[pt] ∈ CH_0(Spec k)` of the point of the spectrum of a field, a rational point. -/
noncomputable def pointClass : ChowGroup (Spec (.of k)) 0 :=
  cycleClass ⟨_, single_mem_cyclesOfDimension_zero
    (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (f := 𝟙 (Spec (.of k)))
      (s := 𝟙 _) (Category.comp_id (𝟙 (Spec (.of k))))) 1⟩

/-- The point class is the class of the zero-cycle `1 · [pt]`. -/
theorem pointClass_def :
    pointClass k = cycleClass ⟨_, single_mem_cyclesOfDimension_zero
      (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (f := 𝟙 (Spec (.of k)))
        (s := 𝟙 _) (Category.comp_id (𝟙 (Spec (.of k))))) 1⟩ :=
  (rfl)

/-- The point of `Spec k` has degree one. -/
@[simp]
theorem degree_pointClass : degree k (Spec (.of k)) (pointClass k) = 1 :=
  degree_cycleClass_single_of_section k
    (by rw [specOverSpec_over, Spec.map_algebraMap_self, Category.comp_id]) 1

/-- Every zero-cycle class on the spectrum of a field is its degree times the class of the point,
so `CH_0(Spec k)` is generated by `[pt]`. -/
theorem eq_degree_smul_pointClass (α : ChowGroup (Spec (.of k)) 0) :
    α = degree k (Spec (.of k)) α • pointClass k := by
  have h (β : ChowGroup (Spec (.of k)) 0) :
      β = equivIntOfUnique (Spec (.of k)) β • pointClass k := by
    refine (equivIntOfUnique (Spec (.of k))).injective ?_
    rw [map_zsmul, pointClass_def, equivIntOfUnique_cycleClass]
    simp [Function.locallyFinsuppWithin.single_apply, Subsingleton.elim _ (default : Spec (.of k))]
  conv_rhs => rw [h α, map_zsmul, degree_pointClass, smul_eq_mul, mul_one]
  exact h α

end Point

end ChowGroup

end TauCeti.AlgebraicGeometry.Chow
