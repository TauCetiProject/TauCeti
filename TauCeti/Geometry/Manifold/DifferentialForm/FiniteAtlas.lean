/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Topology.Sets.Compacts
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# Forms bounded by their coordinate expressions in a finite atlas

Let `M` be modelled on a finite-dimensional space. Fix a continuous Riemannian metric on `M` and a
finite chart atlas with compact coordinate pieces `K i` in the extended chart targets at points
`c i`, such that every point of `M` has coordinates in some piece. Over the compact set of points
with coordinates in a piece, the coordinates of a tangent vector in the chart are bounded by a
fixed multiple of its Riemannian norm
(`Bundle.Trivialization.exists_norm_symm_le_and_norm_le_of_isCompact`). Reading a form in the chart
through its bundle coordinates (`TauCeti.RoughForm.inCoordinates_eq_inChartAt`), there is one
constant `A` such that every `k`-form whose coordinate expressions are bounded by `r` on the pieces
satisfies

`‖φ_x(v₁, …, v_k)‖ ≤ r A^k ‖v₁‖ ⋯ ‖v_k‖`

for the Riemannian norms of the tangent vectors
(`TauCeti.RoughForm.exists_forall_norm_apply_le_of_norm_inChartAt_le`). This compares the atlas
`C⁰` size of a form with its uniform Riemannian norm, as needed to measure forms and their
primitives by the finite-atlas `C^k` norms alone.

## Main results

* `TauCeti.RoughForm.exists_forall_norm_apply_le_of_norm_inChartAt_le`: forms are bounded in a
  continuous Riemannian metric by their coordinate expressions on the pieces of a covering finite
  atlas.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1, for norms of sections defined by
  finitely many charts.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold NNReal

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [IsManifold I 1 M]

namespace RoughForm

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Finite ι] (c : ι → M)
  (K : ∀ i, TopologicalSpace.Compacts (extChartAt I (c i)).target)

/-- **Forms are bounded by their coordinate expressions in a covering finite atlas.** Let `M`,
modelled on a finite-dimensional space, carry a continuous Riemannian metric, and let the compact
pieces `K i` of the extended chart targets at the points `c i` cover `M`. Then there is a
constant `A` such that every `k`-form whose coordinate expressions `φ.inChartAt (c i)` are bounded
by `r` on the pieces satisfies `‖φ_x(v)‖ ≤ r A^k ∏ ‖v j‖` for all tangent vectors `v j`, measured
in the Riemannian norm. -/
theorem exists_forall_norm_apply_le_of_norm_inChartAt_le
    (hK : ∀ y : M, ∃ i, ∃ hy : y ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) y, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ K i) :
    ∃ A : ℝ≥0, ∀ {k : ℕ} (φ : RoughForm I M F k) (r : ℝ),
      (∀ i, ∀ z ∈ K i, ‖φ.inChartAt (c i) z‖ ≤ r) →
      ∀ x (v : Fin k → TangentSpace I x), ‖φ x v‖ ≤ r * A ^ k * ∏ j, ‖v j‖ := by
  -- Each tangent trivialization is bounded over the points with coordinates in its piece.
  have hA (i : ι) : ∃ A : ℝ, ∀ y ∈ (extChartAt I (c i)).source,
      extChartAt I (c i) y ∈ Subtype.val '' (K i : Set (extChartAt I (c i)).target) →
      ∀ u : TangentSpace I y,
        ‖(trivializationAt E (TangentSpace I) (c i)).continuousLinearMapAt ℝ y u‖ ≤ A * ‖u‖ := by
    set e := trivializationAt E (TangentSpace I) (c i)
    set L := Subtype.val '' (K i : Set (extChartAt I (c i)).target)
    have hLt : L ⊆ (extChartAt I (c i)).target := image_subset_iff.mpr fun z _ ↦ z.property
    have hS : IsCompact ((extChartAt I (c i)).symm '' L) :=
      ((K i).isCompact.image continuous_subtypeVal).image_of_continuousOn
        ((continuousOn_extChartAt_symm (c i)).mono hLt)
    have hSe : (extChartAt I (c i)).symm '' L ⊆ e.baseSet := by
      rintro _ ⟨z, hz, rfl⟩
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
      exact (extChartAt I (c i)).map_target (hLt hz)
    obtain ⟨_, A, hA⟩ := e.exists_norm_symm_le_and_norm_le_of_isCompact ℝ hS hSe
    refine ⟨A, fun y hy hyL u ↦ ?_⟩
    have hyS : y ∈ (extChartAt I (c i)).symm '' L := ⟨_, hyL, (extChartAt I (c i)).left_inv hy⟩
    have h := (hA y hyS (e.continuousLinearMapAt ℝ y u)).2
    rwa [← e.symmL_apply (R := ℝ) (hSe hyS), e.symmL_continuousLinearMapAt (hSe hyS)] at h
  choose A hA using hA
  have := Fintype.ofFinite ι
  set A₀ : ℝ≥0 := Finset.univ.sup fun i ↦ (A i).toNNReal
  refine ⟨A₀, fun {k} φ r hr x v ↦ ?_⟩
  obtain ⟨i, hx, hxK⟩ := hK x
  set w := fun j ↦ (trivializationAt E (TangentSpace I) (c i)).continuousLinearMapAt ℝ x (v j)
  have hw (j : Fin k) : ‖w j‖ ≤ A₀ * ‖v j‖ :=
    (hA i x hx ⟨_, hxK, rfl⟩ (v j)).trans <| mul_le_mul_of_nonneg_right
      ((Real.le_coe_toNNReal _).trans <| NNReal.coe_le_coe.mpr <|
        Finset.le_sup (f := fun i ↦ (A i).toNNReal) (Finset.mem_univ i)) (norm_nonneg _)
  have hr₀ : 0 ≤ r := (norm_nonneg _).trans (hr i _ hxK)
  -- Read `φ x` in the chart at `c i` through its bundle coordinates.
  have hxb : x ∈ (trivializationAt E (TangentSpace I) (c i)).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  have hv := congr($(inCoordinates_eq_inChartAt φ hx) w)
  simp only [ContinuousAlternatingMap.inCoordinates, Trivial.eq_trivialization M F
    (trivializationAt F (Trivial M F) (c i)), Trivial.continuousLinearMapAt_trivialization,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, ContinuousLinearMap.id_apply, w,
    Trivialization.symmL_continuousLinearMapAt _ hxb] at hv
  rw [hv]
  calc ‖φ.inChartAt (c i) (extChartAt I (c i) x) w‖
      ≤ ‖φ.inChartAt (c i) (extChartAt I (c i) x)‖ * ∏ j, ‖w j‖ :=
        ContinuousAlternatingMap.le_opNorm _ _
    _ ≤ r * ∏ j, ((A₀ : ℝ) * ‖v j‖) :=
        mul_le_mul (hr i _ hxK) (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hw j)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hr₀
    _ = r * A₀ ^ k * ∏ j, ‖v j‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_assoc]

end RoughForm

end TauCeti
