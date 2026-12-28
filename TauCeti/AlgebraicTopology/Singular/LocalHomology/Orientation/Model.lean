/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Local

/-!
# Homological orientations from local classes, and change of the model

A homological orientation of a manifold `M` (`TauCeti.HomologicalOrientation`) is a family of local
orientations preserved by transport along paths, and the transport is defined through charts of `M`
on a model space `E`. This file gives the description without charts: a family of local orientations
is an orientation as soon as near every point its members are the restrictions of one local homology
class (`TauCeti.HomologicalOrientation.ofLocalClass`), the local consistency condition in the usual
definition of an orientation. Conversely the local orientations of an orientation are the
restrictions of its fundamental classes on compact sets
(`TauCeti.HomologicalOrientation.localHomologyRestriction_fundamentalClassOn`). So an orientation of
`M` for the model `E` is one for every other model on which `M` is charted
(`TauCeti.HomologicalOrientation.changeModel`).

## Main definitions

* `TauCeti.HomologicalOrientation.ofLocalClass`: the orientation given by local orientations that
  are locally the restrictions of one class.
* `TauCeti.HomologicalOrientation.changeModel`: an orientation, read for another model space.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3, the local
  consistency condition of an orientation.
-/

public section

noncomputable section

open CategoryTheory Module Metric Set Topology

namespace TauCeti

namespace HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {d : ℕ}

/-- **Orientations from local classes.** A family `z` of local orientations of `M` in degree `d`
such that every point has a neighbourhood `K` with a class of `H_d(M, M ∖ K; ℤ)` restricting to
`z y` at every `y ∈ K` is a homological orientation of `M`. -/
def ofLocalClass (z : ∀ x : M, LocalOrientation M x d)
    (hz : ∀ x : M, ∃ K ∈ 𝓝 x, ∃ β : localHomology (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) K d, ∀ y (hy : y ∈ K),
        localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hy) d β =
          (z y).val) :
    HomologicalOrientation M E d :=
  .ofLocal z fun x ↦ by
    obtain ⟨K, hK, β, hβ⟩ := hz x
    let φ := chartAt E x
    -- A closed ball in the chart at `x` whose image lies in `K`.
    obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
      (φ.open_target.mem_nhds (φ.map_source (mem_chart_source E x)))
      ((φ.continuousAt_symm (φ.map_source (mem_chart_source E x))).preimage_mem_nhds
        (by rwa [φ.left_inv (mem_chart_source E x)])))
    have hL : φ.symm '' closedBall (φ x) r ⊆ K := image_subset_iff.2 fun y hy ↦ (hrsub hy).2
    refine ⟨φ.symm '' ball (φ x) r, ?_, fun {a b} γ hγ ↦ Subtype.ext ?_⟩
    · simpa [φ] using φ.symm.image_mem_nhds (φ.map_source (mem_chart_source E x))
        (ball_mem_nhds _ hr)
    have hγ' (t) : γ t ∈ φ.symm '' closedBall (φ x) r := image_mono ball_subset_closedBall (hγ t)
    have hres {e : M} (he : e ∈ φ.symm '' closedBall (φ x) r) :
        (z e).val = localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (singleton_subset_iff.2 he) d
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) hL d β) := by
      rw [localHomologyRestriction_comp_apply, hβ e (hL he)]
    rw [coe_localOrientationTransport, hres (γ.source ▸ hγ' 0), hres (γ.target ▸ hγ' 1),
      ← ConcreteCategory.comp_apply, localHomologyRestriction_comp_localHomologyTransport
        (ModuleCat.of ℤ (ULift.{0} ℤ)) φ (convex_closedBall _ _) (isCompact_closedBall _ _)
        (fun y hy ↦ (hrsub hy).1) γ hγ' d]

/-- The local orientations of `TauCeti.HomologicalOrientation.ofLocalClass z hz` are those of
`z`. -/
@[simp]
theorem ofLocalClass_apply (z : ∀ x : M, LocalOrientation M x d)
    (hz : ∀ x : M, ∃ K ∈ 𝓝 x, ∃ β : localHomology (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) K d, ∀ y (hy : y ∈ K),
        localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hy) d β =
          (z y).val) (x : M) :
    ofLocalClass (E := E) z hz x = z x :=
  ofLocal_apply _ _ x

/-- **Independence of the model.** A homological orientation of a manifold `M` of dimension `d`,
read for another model `E'` with charts on `M`, with the same local orientations. -/
def changeModel (hE : finrank ℝ E = d) (o : HomologicalOrientation M E d) (E' : Type)
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' M] :
    HomologicalOrientation M E' d :=
  .ofLocalClass (fun x ↦ o x) fun x ↦ by
    have := ChartedSpace.locallyCompactSpace E M
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    exact ⟨K, hxK, o.fundamentalClassOn hE hK, fun y hy ↦
      o.localHomologyRestriction_fundamentalClassOn hE hK hy⟩

/-- Changing the model does not change the local orientations. -/
@[simp]
theorem changeModel_apply (hE : finrank ℝ E = d) (o : HomologicalOrientation M E d) (E' : Type)
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' M]
    (x : M) : o.changeModel hE E' x = o x :=
  ofLocalClass_apply _ _ x

end HomologicalOrientation

end TauCeti
