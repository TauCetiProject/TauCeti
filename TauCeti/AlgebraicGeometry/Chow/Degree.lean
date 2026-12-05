/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.PointCycle
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.Degree
import TauCeti.AlgebraicGeometry.Chow.AffineSpace

/-!
# Degree on the Chow group of zero-cycles

For a scheme `X` proper over a field `k`, the degree of zero-cycles vanishes on rational
equivalences. Thus `ChowGroup.degree k X : ChowGroup X 0 →+ ℤ` sends the class of
`Σ n_x [x]` to `Σ n_x [κ(x) : k]`. No smoothness, reducedness, irreducibility or rational
point is required.

The supporting integral curves of a rational equivalence on `X` are proper. Each principal
cycle has degree zero by `AlgebraicCycle.degree_div`, and only finitely many supporting
curves occur, since their supports are locally finite and `X` is quasi-compact.

The degree agrees with `Chow.cyclesDegree` on representatives, evaluates a closed point
with its residue degree, and is preserved by the closed-immersion pushforward on Chow groups.
On the affine line no function on the Chow group recovers cycle degrees: the origin has
zero class and degree one (`not_exists_degree_affineLine`).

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

/-- The cycle of a rational equivalence between zero-cycles on a proper scheme has degree zero.
The supporting curves may be singular. -/
lemma RatEquivFamily.degree_cycle (F : RatEquivFamily X 0) :
    let := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
    AlgebraicCycle.degree (X ↘ Spec (.of k)) F.cycle = 0 := by
  dsimp only
  let := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  classical
  let : Fintype F.ι := F.locallyFinite.fintypeOfCompact fun j ↦ Set.range_nonempty (F.i j)
  have hcycle : F.cycle = ∑ j, F.component j := by
    ext x
    simp only [RatEquivFamily.cycle_apply, finsum_eq_sum_of_fintype,
      Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
  rw [hcycle, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let _ : (F.W j).Over (Spec (.of k)) := ⟨F.i j ≫ X ↘ Spec (.of k)⟩
  have : (F.i j).IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsProper (F.W j ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (F.i j ≫ X ↘ Spec (.of k)))
  have : (F.W j).IsCurveOver k := by
    refine ⟨?_⟩
    obtain ⟨n, hn, hn'⟩ := mem_pointsOfDimension.mp (F.genericPoint_mem j)
    have : n = 1 := by omega
    subst n
    rw [← (genericPoint_spec (F.W j)).height_eq_topologicalKrullDim, hn]
    rfl
  have : CompactSpace (F.W j) := QuasiCompact.compactSpace_of_compactSpace (F.i j)
  rw [RatEquivFamily.component_def, AlgebraicCycle.degree_map_height k (F.i j),
    AlgebraicCycle.degree_div k]

/-- On a proper scheme over a field, every zero-cycle rationally equivalent to zero has
degree zero. -/
lemma cyclesDegree_eq_zero_of_mem_ratEquiv {α : cyclesOfDimension X 0}
    (hα : α ∈ RatEquiv X 0) :
    let := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
    cyclesDegree k X α = 0 := by
  dsimp only
  let := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  rw [cyclesDegree_eq_degree, ← hF]
  exact F.degree_cycle k

namespace ChowGroup

/-- The degree of a zero-cycle class on a proper scheme over a field:
`Σ n_x [x] ↦ Σ n_x [κ(x) : k]`. -/
noncomputable def degree (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsLocallyNoetherian X] [IsProper (X ↘ Spec (.of k))] : ChowGroup X 0 →+ ℤ :=
  letI := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  lift (cyclesDegree k X) fun _ hα ↦ cyclesDegree_eq_zero_of_mem_ratEquiv k hα

/-- The degree of a cycle class is the degree of its representative. -/
@[simp]
lemma degree_cycleClass (α : cyclesOfDimension X 0) :
    let := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
    degree k X (cycleClass α) = cyclesDegree k X α := by
  dsimp only
  let := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  exact lift_cycleClass _ _ _

/-- At a rational point of a proper scheme, the class of `n` times the point has degree `n`. -/
lemma degree_cycleClass_single_of_section [DecidableEq X] {s : Spec (.of k) ⟶ X}
    (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 _) (n : ℤ) :
    degree k X (cycleClass ⟨_, single_mem_cyclesOfDimension_zero
      (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hs) n⟩) = n := by
  let := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  rw [degree_cycleClass, cyclesDegree_single_of_section k hs]

omit [IsProper (X ↘ Spec (.of k))] in
/-- Closed-immersion pushforward into a proper scheme over `k` preserves degree. -/
@[simp]
lemma degree_pushforward {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsLocallyNoetherian Y] [IsProper (Y ↘ Spec (.of k))] (i : X ⟶ Y) [i.IsOver (Spec (.of k))]
    [IsClosedImmersion i] (α : ChowGroup X 0) :
    letI : IsProper (X ↘ Spec (.of k)) := by
      rw [← comp_over i]
      infer_instance
    degree k Y (pushforward i α) = degree k X α := by
  let : IsProper (X ↘ Spec (.of k)) := by
    rw [← comp_over i]
    infer_instance
  let := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  let := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  obtain ⟨α, rfl⟩ := cycleClass_surjective α
  rw [pushforward_cycleClass, degree_cycleClass, degree_cycleClass,
    ← cyclesMap_eq_cyclesPushforward k i, cyclesDegree_cyclesMap]

end ChowGroup

open Polynomial in
/-- The degree of cycles on the affine line does not descend to its Chow group:
the origin has zero class and degree one. -/
theorem not_exists_degree_affineLine :
    ¬ ∃ d : ChowGroup (Spec (.of k[X])) 0 → ℤ,
      ∀ α : cyclesOfDimension (Spec (.of k[X])) 0,
        d (cycleClass α) = cyclesDegree k (Spec (.of k[X])) α := by
  classical
  have := subsingleton_chowGroup_zero_affineLine k
  rintro ⟨d, hd⟩
  let α : cyclesOfDimension (Spec (.of k[X])) 0 :=
    ⟨_, single_mem_cyclesOfDimension_zero
      (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section
        (SpecMap_constantCoeff_comp_SpecMap_algebraMap k)) 1⟩
  have hα : cycleClass α = 0 := Subsingleton.elim _ _
  have hzero : d 0 = 0 := by simpa using hd 0
  have h := hd α
  rw [hα, hzero] at h
  exact zero_ne_one (h.trans (cyclesDegree_single_affineLine_origin k))

end TauCeti.AlgebraicGeometry.Chow
