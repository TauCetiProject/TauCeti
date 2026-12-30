/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Algebra.Equicontinuity
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.LocallyConvex.IsWeak
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Polars of absolutely convex hulls and zero-neighborhoods

The absolute polar for a bilinear pairing is unchanged by taking an absolutely
convex hull. For the continuous dual pairing, taking the closed absolutely convex
hull also leaves the polar unchanged. This second identity holds for any module
carrying a topology, with no continuity assumed for addition or scalar
multiplication. These identities let separation arguments pass between a
generating set and its closed disked hull.

The annihilator `S.orthogonalBilin (topDualPairing 𝕜 E).flip` of the kernel `S` of a continuous
functional `α` is the line `𝕜 ∙ α` (`StrongDual.polarSubmodule_ker_eq_span_singleton`). In a
finite-dimensional topological vector space the annihilator of a subspace `S` is the continuous
dual of the quotient `E ⧸ S` (`StrongDual.polarSubmoduleEquivDualQuotient`): a functional vanishing
on `S` descends to the quotient. This is the norm-free analogue of
`Submodule.quotientDualEquivAnnihilator`, so it applies to spaces such as tangent spaces that carry
a topology but no norm.

In addition, the polar of any neighborhood of zero in a topological module over a
normed field is von Neumann bounded in the strong dual
(`StrongDual.isVonNBounded_polar`), extending `NormedSpace.isBounded_polar_of_mem_nhds_zero`
beyond normed spaces: every bounded subset of the primal space is absorbed by the
neighborhood, so functionals in the polar are uniformly bounded on it. Dually, the polar of an
absorbent set is von Neumann bounded for any weak topology
(`LinearMap.IsWeak.isVonNBounded_flip_polar`), in particular in the weak-star dual
(`Absorbent.isVonNBounded_weakDual_polar`).

The polars of neighborhoods of zero are exactly the equicontinuous sets of continuous linear
functionals, up to taking subsets (`StrongDual.equicontinuous_iff_exists_range_subset_polar`). The
two directions are `StrongDual.exists_mem_nhds_range_subset_polar`, which needs only equicontinuity
at `0` and no compatibility of the topology with the linear structure, and
`StrongDual.equicontinuous_of_range_subset_polar`. Consequently an equicontinuous family is bounded
in the strong dual (`StrongDual.isVonNBounded_range_of_equicontinuousAt`).

## References

* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Chapter III, §4 (equicontinuous sets).
-/

public section

open Topology
open scoped ComplexOrder Pointwise

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- Taking the absolutely convex hull does not change the absolute polar of a
bilinear pairing. -/
@[simp]
theorem polar_absConvexHull (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (s : Set E) :
    B.polar (absConvexHull 𝕜 s) = B.polar s :=
  (B.polar_antitone subset_absConvexHull).antisymm <|
    (B.tripolar_eq_polar s).symm.trans_subset <|
      B.polar_antitone <| absConvexHull_min (B.subset_bipolar s) (absConvex_polar _)

end LinearMap

namespace StrongDual

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- Taking the closed absolutely convex hull does not change the absolute polar. -/
@[simp]
theorem polar_closedAbsConvexHull (s : Set E) :
    polar 𝕜 (closedAbsConvexHull 𝕜 s) = polar 𝕜 s := by
  rw [polar]
  set B := (topDualPairing 𝕜 E).flip
  have hclosed : IsClosed (B.flip.polar (B.polar s)) := by
    simp only [B, LinearMap.polar_eq_iInter, LinearMap.flip_apply, topDualPairing_apply]
    exact isClosed_biInter fun f _ ↦ isClosed_le f.continuous.norm continuous_const
  exact (B.polar_antitone subset_closedAbsConvexHull).antisymm <|
    (B.tripolar_eq_polar s).symm.trans_subset <| B.polar_antitone <|
      closedAbsConvexHull_min (B.subset_bipolar s) (LinearMap.absConvex_polar _) hclosed

end RCLike

section Bounded

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The polar of a neighborhood of zero is von Neumann bounded in the strong dual. -/
theorem isVonNBounded_polar {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    Bornology.IsVonNBounded 𝕜 (polar 𝕜 U) := by
  refine ContinuousLinearMap.isVonNBounded_iff.2 fun s hs ↦ ?_
  by_cases hne : (Bornology.cobounded 𝕜).NeBot
  · obtain ⟨c, hc⟩ := (hs hU).eventually.exists
    refine (NormedSpace.isVonNBounded_closedBall 𝕜 𝕜 ‖c‖).subset ?_
    rintro _ ⟨f, hf, x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hc hx
    simp only [Metric.mem_closedBall, dist_zero_right, map_smul, smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg c) (hf u hu)
  · intro V _
    rw [Absorbs, Filter.not_neBot.1 hne]
    exact Filter.eventually_bot

end Bounded

section Equicontinuous

open Set

variable {𝕜 E ι : Type*}

/-- A family of continuous linear functionals that is equicontinuous at zero lies in the polar of
some neighbourhood of zero. -/
theorem exists_mem_nhds_range_subset_polar [NormedField 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] {f : ι → StrongDual 𝕜 E} (hf : EquicontinuousAt ((↑) ∘ f) 0) :
    ∃ U ∈ 𝓝 (0 : E), range f ⊆ polar 𝕜 U := by
  refine ⟨_, Metric.equicontinuousAt_iff_right.1 hf 1 one_pos, ?_⟩
  rintro _ ⟨i, rfl⟩
  -- `StrongDual.mem_polar_iff` needs a nontrivially normed field; over a normed field use the
  -- pairing form of `StrongDual.polar`.
  refine ((topDualPairing 𝕜 E).flip.polar_mem_iff _ _).2 fun x hx ↦ ?_
  simpa only [LinearMap.flip_apply, topDualPairing_apply, Function.comp_apply, map_zero,
    dist_zero_left] using (hx i).le

/-- A family of continuous linear functionals lying in the polar of a neighbourhood of zero is
equicontinuous. -/
theorem equicontinuous_of_range_subset_polar [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    {f : ι → StrongDual 𝕜 E} {U : Set E} (hU : U ∈ 𝓝 (0 : E)) (hf : range f ⊆ polar 𝕜 U) :
    Equicontinuous ((↑) ∘ f) := by
  refine equicontinuous_of_equicontinuousAt_zero f <| Metric.equicontinuousAt_iff_right.2
    fun ε hε ↦ ?_
  -- On `c • U` with `‖c‖ < ε`, every `f i` has norm at most `‖c‖ < ε`.
  obtain ⟨c, hc0, hcε⟩ := NormedField.exists_norm_lt 𝕜 hε
  filter_upwards [(set_smul_mem_nhds_zero_iff (norm_pos_iff.1 hc0)).2 hU]
  rintro _ ⟨u, hu, rfl⟩ i
  have hfu : ‖f i u‖ ≤ 1 := (mem_polar_iff 𝕜 U).1 (hf ⟨i, rfl⟩) u hu
  rw [Function.comp_apply, map_zero, dist_zero_left, map_smul, smul_eq_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg c) hfu).trans_lt hcε

/-- A family of continuous linear functionals on a topological vector space is equicontinuous if
and only if it lies in the polar of some neighbourhood of zero. -/
theorem equicontinuous_iff_exists_range_subset_polar [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    {f : ι → StrongDual 𝕜 E} :
    Equicontinuous ((↑) ∘ f) ↔ ∃ U ∈ 𝓝 (0 : E), range f ⊆ polar 𝕜 U :=
  ⟨fun hf ↦ exists_mem_nhds_range_subset_polar (hf 0), fun ⟨_, hU, hf⟩ ↦
    equicontinuous_of_range_subset_polar hU hf⟩

/-- A subset of the continuous dual is equicontinuous exactly when its polar in the
original space is a neighbourhood of zero. -/
theorem equicontinuous_iff_polar_mem_nhds_zero [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
    {S : Set (StrongDual 𝕜 E)} :
    Equicontinuous (fun f : S ↦ (f.val : E → 𝕜)) ↔ (topDualPairing 𝕜 E).polar S ∈ 𝓝 (0 : E) := by
  have h := equicontinuous_iff_exists_range_subset_polar (f := fun f : S ↦ f.val)
  simp only [Function.comp_def, Subtype.range_coe, StrongDual.polar] at h
  rw [h]
  constructor
  · rintro ⟨U, hU, hS⟩
    exact Filter.mem_of_superset hU (((topDualPairing 𝕜 E).polar_gc S _).mpr hS)
  · exact fun h ↦ ⟨_, h, (topDualPairing 𝕜 E).subset_bipolar S⟩

/-- A family of continuous linear functionals that is equicontinuous at zero, in particular an
equicontinuous family, is bounded in the strong dual. -/
theorem isVonNBounded_range_of_equicontinuousAt [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {f : ι → StrongDual 𝕜 E} (hf : EquicontinuousAt ((↑) ∘ f) 0) :
    Bornology.IsVonNBounded 𝕜 (range f) :=
  let ⟨_, hU, hfU⟩ := exists_mem_nhds_range_subset_polar hf
  (isVonNBounded_polar hU).subset hfU

end Equicontinuous

end StrongDual

namespace LinearMap.IsWeak

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) [hB : B.IsWeak]

include hB in
/-- For a weak topology `σ(E, F)`, the polar in `E` of an absorbent subset `s` of `F` is von
Neumann bounded: if `y ∈ c • s`, then `‖B x y‖ ≤ ‖c‖` for every `x` in the polar. -/
theorem isVonNBounded_flip_polar {s : Set F} (hs : Absorbent 𝕜 s) :
    Bornology.IsVonNBounded 𝕜 (B.flip.polar s) := by
  rw [isVonNBounded_iff B]
  intro y
  obtain ⟨c, hc⟩ := (hs y).eventually.exists
  obtain ⟨t, ht, rfl⟩ := hc (Set.mem_singleton y)
  refine ⟨‖c‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [LinearMap.polar_mem_iff] at hx
  have hxt := hx t ht
  rw [LinearMap.flip_apply] at hxt
  simp only [map_smul, smul_eq_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg c) hxt

end LinearMap.IsWeak

section WeakDual

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- The weak-star polar of an absorbent set is von Neumann bounded
(`LinearMap.IsWeak.isVonNBounded_flip_polar` for the pairing `WeakDual.pairing 𝕜 E`). -/
theorem Absorbent.isVonNBounded_weakDual_polar {s : Set E} (hs : Absorbent 𝕜 s) :
    Bornology.IsVonNBounded 𝕜 (WeakDual.polar 𝕜 s) := by
  have h : WeakDual.polar 𝕜 s = (WeakDual.pairing 𝕜 E).flip.polar s := by
    ext f
    simp only [WeakDual.polar_def, Set.mem_ofPred_eq, LinearMap.polar_mem_iff,
      LinearMap.flip_apply, WeakDual.pairing_apply_apply]
  rw [h]
  exact LinearMap.IsWeak.isVonNBounded_flip_polar (WeakDual.pairing 𝕜 E) hs

end WeakDual

namespace StrongDual

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [TopologicalSpace E]
  [Module 𝕜 E]

/-- The annihilator in the continuous dual of the kernel of a functional `α` is the line spanned
by `α`. -/
theorem polarSubmodule_ker_eq_span_singleton (α : StrongDual 𝕜 E) :
    (LinearMap.ker α.toLinearMap).orthogonalBilin (topDualPairing 𝕜 E).flip = 𝕜 ∙ α := by
  refine le_antisymm (fun p hp ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.mem_orthogonalBilin.mpr fun v hv ↦ hv))
  -- A functional vanishing on `ker α` is a multiple of `α` as a linear functional.
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (Module.Dual.mem_span_singleton_of_ker_le_ker (f := α.toLinearMap) (g := p.toLinearMap)
      fun v hv ↦ LinearMap.mem_ker.mpr (Submodule.mem_orthogonalBilin.mp hp v hv))
  exact Submodule.mem_span_singleton.mpr ⟨c, ContinuousLinearMap.coe_injective hc⟩

section FiniteDimensional

variable [CompleteSpace 𝕜] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]

/-- The **annihilator of a subspace is the dual of the quotient**: in a finite-dimensional
topological vector space, a functional `α` vanishing on `S` descends to the functional
`[v] ↦ α v` on `E ⧸ S`, and every functional on the quotient is obtained from its composite with
the quotient map. Both spaces are finite-dimensional, so this linear equivalence is continuous.
It is the norm-free analogue of `Submodule.quotientDualEquivAnnihilator`. -/
def polarSubmoduleEquivDualQuotient (S : Submodule 𝕜 E) :
    S.orthogonalBilin (topDualPairing 𝕜 E).flip ≃L[𝕜] StrongDual 𝕜 (E ⧸ S) :=
  let e : S.orthogonalBilin (topDualPairing 𝕜 E).flip ≃ₗ[𝕜] StrongDual 𝕜 (E ⧸ S) :=
  { toFun α := S.liftQL (α : StrongDual 𝕜 E) fun v hv ↦
      Submodule.mem_orthogonalBilin.1 α.property v hv
    invFun ℓ := ⟨ℓ.comp S.mkQL, Submodule.mem_orthogonalBilin.2 fun v hv ↦ by
      simp [(Submodule.Quotient.mk_eq_zero S).2 hv]⟩
    left_inv α := Subtype.ext (ContinuousLinearMap.ext fun v ↦ (rfl))
    right_inv ℓ := ContinuousLinearMap.ext fun q ↦
      Submodule.Quotient.induction_on S q fun v ↦ (rfl)
    map_add' α β := ContinuousLinearMap.ext fun q ↦
      Submodule.Quotient.induction_on S q fun v ↦ (rfl)
    map_smul' c α := ContinuousLinearMap.ext fun q ↦
      Submodule.Quotient.induction_on S q fun v ↦ (rfl) }
  -- Naming the spaces lets the instance arguments be synthesized before the result type is
  -- unified with the expected one.
  LinearEquiv.toContinuousLinearEquiv (E := S.orthogonalBilin (topDualPairing 𝕜 E).flip)
    (F := StrongDual 𝕜 (E ⧸ S)) e

/-- The functional on `E ⧸ S` induced by `α` in the annihilator of `S` takes the value `α v` on
the class of `v`. -/
@[simp]
theorem polarSubmoduleEquivDualQuotient_apply_mk (S : Submodule 𝕜 E)
    (α : S.orthogonalBilin (topDualPairing 𝕜 E).flip) (v : E) :
    polarSubmoduleEquivDualQuotient S α (Submodule.Quotient.mk v) = (α : StrongDual 𝕜 E) v :=
  (rfl)

/-- The functional in the annihilator of `S` corresponding to a functional `ℓ` on `E ⧸ S` takes
the value `ℓ [v]` on `v`. -/
@[simp]
theorem polarSubmoduleEquivDualQuotient_symm_apply (S : Submodule 𝕜 E)
    (ℓ : StrongDual 𝕜 (E ⧸ S)) (v : E) :
    ((polarSubmoduleEquivDualQuotient S).symm ℓ : StrongDual 𝕜 E) v =
      ℓ (Submodule.Quotient.mk v) :=
  (rfl)

end FiniteDimensional

end StrongDual
