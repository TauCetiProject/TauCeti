/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import TauCeti.Topology.Algebra.Module.IsWeak

/-!
# Polar topologies

Let `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` be a pairing and `𝔖` a family of subsets of `F`. The polar topology
`LinearMap.polarTopology B 𝔖` is the topology on `E` of uniform convergence on the members of `𝔖`:
the topology induced by `x ↦ (y ↦ B x y)` from Mathlib's `F →ᵤ[𝔖] 𝕜`. A neighbourhood basis of
zero is given by the polars `B.flip.polar S'`, where `S'` is a scalar multiple of a finite union of
members of `𝔖`. The classical topologies of a dual pair are of this form: the weak topology
`σ(E, F)` comes from the finite subsets of `F`, the topology of the strong dual from the bounded
subsets of a topological vector space, and the Mackey topology `τ(E, F)` from the absolutely convex
weakly compact subsets of `F`.

## Main definitions

* `LinearMap.polarTopology B 𝔖`: the topology on `E` of uniform convergence on the members of `𝔖`.
* `LinearMap.polarSeminormFamily B 𝔖`: the seminorms `x ↦ ⨆ y ∈ S, ‖B x y‖` for `S ∈ 𝔖`.

## Main statements

* `LinearMap.isTopologicalAddGroup_polarTopology`: a polar topology is a group topology.
* `LinearMap.continuousSMul_polarTopology_iff`: it is a vector topology if and only if every
  member of `𝔖` is weakly bounded, that is, for each `x` the function `y ↦ ‖B x y‖` is bounded on
  it.
* `LinearMap.withSeminorms_polarSeminormFamily`: in that case it is the topology of the seminorms
  `x ↦ ⨆ y ∈ S, ‖B x y‖`, so it is locally convex (`LinearMap.polynormableSpace_polarTopology`).
* `LinearMap.hasBasis_nhds_zero_polarTopology`: the polars of scalar multiples of finite unions of
  members of `𝔖` form a basis of neighbourhoods of zero.
* `LinearMap.t2Space_polarTopology_iff`: a polar topology is Hausdorff if and only if the members
  of `𝔖` separate the points of `E`.
* `LinearMap.le_polarTopology_iff`: comparison by testing the polars of individual members.
* `LinearMap.polarTopology_antitone`: a larger family gives a finer topology.
* `LinearMap.polarTopology_setOf_finite`: the finite subsets of `F` give the weak topology
  `LinearMap.weakTopology B`.
* `LinearMap.polarTopology_topDualPairing`: on the dual of a topological vector space, the polar
  topology of a family `𝔖` of subsets of `E` is the topology of `E →Lᵤ[𝕜, 𝔖] 𝕜`, and for the
  bounded sets it is the topology of `StrongDual 𝕜 E`
  (`LinearMap.polarTopology_topDualPairing_setOf_isVonNBounded`).

## References

* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, Ch. III §3 and Ch. IV §1.
* G. Köthe, *Topological Vector Spaces I*, §21.
* H. Jarchow, *Locally Convex Spaces*, Ch. 8.
-/

public section

open Filter Topology Set
open scoped UniformConvergence UniformConvergenceCLM Pointwise

namespace LinearMap

section CommSemiring

variable {𝕜 E F : Type*} [CommSemiring 𝕜] [UniformSpace 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- The polar topology of a pairing `B` and a family `𝔖` of subsets of `F`: the topology on `E` of
uniform convergence on the members of `𝔖`, induced by `x ↦ (y ↦ B x y)` from `F →ᵤ[𝔖] 𝕜`.
It is a vector topology exactly when the members of `𝔖` are weakly bounded
(`LinearMap.continuousSMul_polarTopology_iff`). -/
@[instance_reducible]
def polarTopology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set F)) : TopologicalSpace E :=
  .induced (fun x ↦ UniformOnFun.ofFun 𝔖 fun y ↦ B x y) inferInstance

variable (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set F))

/-- The defining property of `LinearMap.polarTopology`. -/
theorem polarTopology_eq_induced :
    polarTopology B 𝔖 =
      .induced (fun x ↦ UniformOnFun.ofFun 𝔖 fun y ↦ B x y) (UniformOnFun.topologicalSpace F 𝕜 𝔖) :=
  (rfl)

/-- A polar topology is the infimum of the topologies of uniform convergence on the single members
of the family. -/
theorem polarTopology_eq_iInf_singleton :
    polarTopology B 𝔖 = ⨅ S ∈ 𝔖, polarTopology B {S} := by
  simp only [polarTopology_eq_induced, UniformOnFun.topologicalSpace_eq, induced_iInf,
    induced_compose, mem_singleton_iff, iInf_iInf_eq_left, Function.comp_def,
    UniformOnFun.toFun_ofFun]

/-- A larger family of sets gives a finer polar topology. -/
theorem polarTopology_antitone : Antitone (polarTopology B) := fun 𝔖 𝔗 h ↦ by
  rw [polarTopology_eq_iInf_singleton B 𝔖, polarTopology_eq_iInf_singleton B 𝔗]
  exact iInf_le_iInf_of_subset h

/-- The polar topology of the finite subsets of `F` is the weak topology `σ(E, F)`. -/
theorem polarTopology_setOf_finite :
    polarTopology B {S | S.Finite} = weakTopology B := by
  rw [polarTopology_eq_induced, weakTopology_eq_induced,
    (UniformOnFun.isEmbedding_toFun_finite F 𝕜).eq_induced, induced_compose, Function.comp_def]
  simp only [UniformOnFun.toFun_ofFun]

/-- If multiplication by each fixed scalar is uniformly continuous on `𝕜`, it is continuous
for the polar topology, even when the members of the family are unbounded. -/
theorem continuousConstSMul_polarTopology [UniformContinuousConstSMul 𝕜 𝕜] :
    @ContinuousConstSMul 𝕜 E (polarTopology B 𝔖) _ := by
  let _ := polarTopology B 𝔖
  have h : IsInducing (fun x ↦ UniformOnFun.ofFun 𝔖 fun y ↦ B x y) :=
    ⟨polarTopology_eq_induced B 𝔖⟩
  refine h.continuousConstSMul (fun c : 𝕜 ↦ c) fun {c x} ↦ ?_
  rw [← UniformOnFun.ofFun_smul]
  congr 1
  ext y
  simp

end CommSemiring

section CommRing

variable {𝕜 E F : Type*} [CommRing 𝕜] [UniformSpace 𝕜] [IsUniformAddGroup 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set F))

/-- A polar topology makes `E` a topological additive group. -/
theorem isTopologicalAddGroup_polarTopology :
    @IsTopologicalAddGroup E (polarTopology B 𝔖) _ :=
  isTopologicalAddGroup_induced
    (AddMonoidHom.mk' (fun x ↦ UniformOnFun.ofFun 𝔖 fun y ↦ B x y) fun x x' ↦ by
      rw [← UniformOnFun.ofFun_add]; congr 1; ext y; simp : E →+ (F →ᵤ[𝔖] 𝕜))

end CommRing

section NormedCommRing

variable {𝕜 E F : Type*} [NormedCommRing 𝕜]

section AddCommMonoid

variable [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set F))

/-- The neighbourhoods of zero for a polar topology: the filter generated by the sets
`{x | ∀ y ∈ S, ‖B x y‖ ≤ ε}` for `S ∈ 𝔖` and `ε > 0`. -/
theorem nhds_zero_polarTopology :
    @nhds E (polarTopology B 𝔖) 0 =
      ⨅ S ∈ 𝔖, ⨅ (ε : ℝ) (_ : 0 < ε), 𝓟 {x | ∀ y ∈ S, ‖B x y‖ ≤ ε} := by
  rw [polarTopology_eq_induced, nhds_induced,
    UniformOnFun.nhds_eq_of_basis _ _ Metric.uniformity_basis_dist_le]
  simp [comap_iInf, dist_eq_norm]

variable {B 𝔖} in
/-- For `S ∈ 𝔖` and `ε > 0`, the set `{x | ∀ y ∈ S, ‖B x y‖ ≤ ε}` is a neighbourhood of zero for the
polar topology. -/
theorem setOf_forall_norm_le_mem_nhds_zero_polarTopology {S : Set F} (hS : S ∈ 𝔖) {ε : ℝ}
    (hε : 0 < ε) : {x | ∀ y ∈ S, ‖B x y‖ ≤ ε} ∈ @nhds E (polarTopology B 𝔖) 0 := by
  rw [nhds_zero_polarTopology]
  exact mem_iInf_of_mem S <| mem_iInf_of_mem hS <| mem_iInf_of_mem ε <|
    mem_iInf_of_mem hε <| mem_principal_self _

end AddCommMonoid

variable [AddCommGroup E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
  (𝔖 : Set (Set F))

/-- A polar topology is Hausdorff if and only if the members of `𝔖` separate the points of `E`:
for every `x ≠ 0` there is `y` in a member of `𝔖` with `B x y ≠ 0`. -/
theorem t2Space_polarTopology_iff :
    @T2Space E (polarTopology B 𝔖) ↔ ∀ x ≠ 0, ∃ S ∈ 𝔖, ∃ y ∈ S, B x y ≠ 0 := by
  let _ : TopologicalSpace E := polarTopology B 𝔖
  have := isTopologicalAddGroup_polarTopology B 𝔖
  constructor
  · intro _ x hx
    by_contra! h
    have hx0 : pure x ≤ 𝓝 (0 : E) := by
      simp only [nhds_zero_polarTopology, le_iInf_iff, le_principal_iff, mem_pure, mem_ofPred_eq]
      intro S hS ε hε y hy
      simpa [h S hS y hy] using hε.le
    exact (mem_pure.mp (hx0 (compl_singleton_mem_nhds (Ne.symm hx)))) rfl
  · intro h
    refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
    obtain ⟨S, hS, y, hy, hxy⟩ := h x hx
    have hε : 0 < ‖B x y‖ / 2 := by positivity
    refine ⟨_, setOf_forall_norm_le_mem_nhds_zero_polarTopology hS hε, fun hx' ↦ ?_⟩
    linarith [hx' y hy, norm_pos_iff.2 hxy]

end NormedCommRing

section NormedField

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set F))

/-- If every member of `𝔖` is weakly bounded, the polar topology makes `E` a topological vector
space. The converse holds over a nontrivially normed field
(`LinearMap.continuousSMul_polarTopology_iff`). -/
theorem continuousSMul_polarTopology
    (h : ∀ S ∈ 𝔖, ∀ x, BddAbove ((fun y ↦ ‖B x y‖) '' S)) :
    @ContinuousSMul 𝕜 E _ _ (polarTopology B 𝔖) := by
  let _ : TopologicalSpace E := polarTopology B 𝔖
  refine UniformOnFun.continuousSMul_induced_of_image_bounded 𝕜 F 𝕜 E
    (LinearMap.ltoFun 𝕜 F 𝕜 𝕜 ∘ₗ B) ⟨rfl⟩ fun x S hS ↦ ?_
  refine NormedSpace.isVonNBounded_of_isBounded 𝕜 (isBounded_iff_forall_norm_le.2 ?_)
  obtain ⟨C, hC⟩ := h S hS x
  exact ⟨C, forall_mem_image.2 fun y hy ↦ hC (mem_image_of_mem _ hy)⟩

end NormedField

section Seminorms

variable {𝕜 E F : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set F))

/-- The seminorms `x ↦ ⨆ y ∈ S, ‖B x y‖` for `S ∈ 𝔖`, the supremum of the seminorms
`x ↦ ‖B x y‖` for `y ∈ S` (`LinearMap.polarSeminormFamily_def`). The formula holds when `S` is
weakly bounded (`LinearMap.polarSeminormFamily_apply`); otherwise the supremum of seminorms is `0`
(`LinearMap.polarSeminormFamily_of_not_bddAbove`). When every
member of `𝔖` is weakly bounded these seminorms define the polar topology
(`LinearMap.withSeminorms_polarSeminormFamily`). -/
noncomputable def polarSeminormFamily : SeminormFamily 𝕜 E 𝔖 :=
  fun S ↦ ⨆ y : (S : Set F), B.toSeminormFamily y

/-- The defining property of `LinearMap.polarSeminormFamily`. -/
theorem polarSeminormFamily_def (S : 𝔖) :
    B.polarSeminormFamily 𝔖 S = ⨆ y : (S : Set F), B.toSeminormFamily y :=
  (rfl)

variable {B 𝔖}

/-- At a member of `𝔖` that is not weakly bounded, `LinearMap.polarSeminormFamily` is zero. -/
theorem polarSeminormFamily_of_not_bddAbove {S : 𝔖}
    (hS : ¬∀ x, BddAbove ((fun y ↦ ‖B x y‖) '' S)) : B.polarSeminormFamily 𝔖 S = 0 := by
  have hS' : ¬BddAbove (Set.range fun y : (S : Set F) ↦ B.toSeminormFamily y) := by
    rw [Seminorm.bddAbove_range_iff]
    simpa [image_eq_range, toSeminormFamily_apply] using hS
  -- Mathlib states no value for an unbounded supremum of seminorms (`ciSup_of_not_bddAbove`
  -- needs a linear order), so use the `else ⊥` branch of `Seminorm.instSupSet` directly.
  rw [polarSeminormFamily_def, ← Seminorm.bot_eq_zero]
  exact dite_eq_right (mt Seminorm.bddAbove_iff.2 hS')

/-- For `y` in a weakly bounded `S ∈ 𝔖`, the seminorm `x ↦ ‖B x y‖` is at most
`LinearMap.polarSeminormFamily B 𝔖 S`. -/
theorem toSeminormFamily_le_polarSeminormFamily {S : 𝔖}
    (hS : ∀ x, BddAbove ((fun y ↦ ‖B x y‖) '' S)) {y : F} (hy : y ∈ (S : Set F)) :
    B.toSeminormFamily y ≤ B.polarSeminormFamily 𝔖 S := by
  refine le_ciSup (f := fun y : (S : Set F) ↦ B.toSeminormFamily y)
    (Seminorm.bddAbove_range_iff.2 fun x ↦ ?_) ⟨y, hy⟩
  simpa [image_eq_range, toSeminormFamily_apply] using hS x

/-- The value of `LinearMap.polarSeminormFamily` at a weakly bounded member of `𝔖`. -/
theorem polarSeminormFamily_apply {S : 𝔖} (hS : ∀ x, BddAbove ((fun y ↦ ‖B x y‖) '' S)) (x : E) :
    B.polarSeminormFamily 𝔖 S x = ⨆ y : (S : Set F), ‖B x y‖ := by
  refine Seminorm.iSup_apply (Seminorm.bddAbove_range_iff.2 fun x ↦ ?_)
  simpa [image_eq_range, toSeminormFamily_apply] using hS x

/-- At a weakly bounded `S ∈ 𝔖`, the seminorm of `x` is at most `r ≥ 0` exactly when
`‖B x y‖ ≤ r` for every `y ∈ S`. -/
theorem polarSeminormFamily_le_iff {S : 𝔖} (hS : ∀ x, BddAbove ((fun y ↦ ‖B x y‖) '' S))
    {x : E} {r : ℝ} (hr : 0 ≤ r) :
    B.polarSeminormFamily 𝔖 S x ≤ r ↔ ∀ y ∈ (S : Set F), ‖B x y‖ ≤ r := by
  rw [polarSeminormFamily_apply hS]
  refine ⟨fun h y hy ↦ ?_, fun h ↦ Real.iSup_le (fun y ↦ h y y.property) hr⟩
  have hbdd : BddAbove (Set.range fun y : (S : Set F) ↦ ‖B x y‖) := by
    simpa [image_eq_range] using hS x
  exact (le_ciSup hbdd ⟨y, hy⟩).trans h

variable (B 𝔖)

/-- If every member of `𝔖` is weakly bounded, the polar topology is the topology of the seminorms
`x ↦ ⨆ y ∈ S, ‖B x y‖`, `S ∈ 𝔖`. -/
theorem withSeminorms_polarSeminormFamily
    (h : ∀ S ∈ 𝔖, ∀ x, BddAbove ((fun y ↦ ‖B x y‖) '' S)) :
    WithSeminorms (topology := polarTopology B 𝔖) (B.polarSeminormFamily 𝔖) := by
  let _ : TopologicalSpace E := polarTopology B 𝔖
  have := isTopologicalAddGroup_polarTopology B 𝔖
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, nhds_zero_polarTopology, iInf_subtype']
  refine iInf_congr fun S ↦ ?_
  rw [(Metric.nhds_basis_closedBall.comap _).eq_biInf]
  refine iInf_congr fun ε ↦ iInf_congr fun hε ↦ ?_
  congr 1
  ext x
  simp [abs_of_nonneg (apply_nonneg _ _), polarSeminormFamily_le_iff (h S S.property) hε.le]

/-- If every member of `𝔖` is weakly bounded, the polar topology is locally convex. -/
theorem polynormableSpace_polarTopology
    (h : ∀ S ∈ 𝔖, ∀ x, BddAbove ((fun y ↦ ‖B x y‖) '' S)) :
    PolynormableSpace 𝕜 E (topology := polarTopology B 𝔖) :=
  let _ : TopologicalSpace E := polarTopology B 𝔖
  (withSeminorms_polarSeminormFamily B 𝔖 h).toPolynormableSpace

end Seminorms

section NontriviallyNormedField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]

section AddCommGroup

variable [AddCommGroup E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
  (𝔖 : Set (Set F))

/-- A polar topology makes `E` a topological vector space if and only if every member of `𝔖` is
weakly bounded: for each `x : E`, the function `y ↦ ‖B x y‖` is bounded on it. -/
theorem continuousSMul_polarTopology_iff :
    @ContinuousSMul 𝕜 E _ _ (polarTopology B 𝔖) ↔
      ∀ S ∈ 𝔖, ∀ x, BddAbove ((fun y ↦ ‖B x y‖) '' S) := by
  refine ⟨fun _ S hS x ↦ ?_, continuousSMul_polarTopology B 𝔖⟩
  let _ : TopologicalSpace E := polarTopology B 𝔖
  have hmem := setOf_forall_norm_le_mem_nhds_zero_polarTopology (B := B) hS one_pos
  have ht : Tendsto (fun t : 𝕜 ↦ t • x) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : 𝕜) 0 (zero_smul _ _)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, htS, ht0⟩ := ((ht.eventually_mem hmem).and self_mem_nhdsWithin).exists
  refine ⟨‖t‖⁻¹, forall_mem_image.2 fun y hy ↦ ?_⟩
  have h1 : ‖t‖ * ‖B x y‖ ≤ 1 := by simpa [norm_mul] using htS y hy
  exact ((le_inv_mul_iff₀ (norm_pos_iff.2 ht0)).2 (by simpa using h1)).trans_eq (mul_one _)

end AddCommGroup

section AddCommMonoid

variable [AddCommMonoid E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
  (𝔖 : Set (Set F))

/-- The polars `B.flip.polar (c • ⋃₀ T)`, for `c : 𝕜` and a finite subfamily `T ⊆ 𝔖`, form a basis
of neighbourhoods of zero for the polar topology. No boundedness of the members of `𝔖` is
needed. -/
theorem hasBasis_nhds_zero_polarTopology :
    (@nhds E (polarTopology B 𝔖) 0).HasBasis (fun p : Set (Set F) × 𝕜 ↦ p.1.Finite ∧ p.1 ⊆ 𝔖)
      fun p ↦ B.flip.polar (p.2 • ⋃₀ p.1) := by
  let _ : TopologicalSpace E := polarTopology B 𝔖
  have hpolar (T : Set (Set F)) (c : 𝕜) :
      B.flip.polar (c • ⋃₀ T) = {x | ∀ y ∈ ⋃₀ T, ‖c‖ * ‖B x y‖ ≤ 1} := by
    ext x
    simp only [polar, flip_apply, mem_ofPred_eq, forall_mem_smul_set, map_smul, smul_eq_mul,
      norm_mul]
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨⟨T, c⟩, ⟨hT, hT𝔖⟩, hsub⟩ ↦ mem_of_superset ?_ hsub⟩⟩
  · have hnhds : 𝓝 (0 : E) =
        ⨅ q : 𝔖 × {ε : ℝ // 0 < ε}, 𝓟 {x | ∀ y ∈ (q.1 : Set F), ‖B x y‖ ≤ q.2} := by
      rw [nhds_zero_polarTopology, iInf_prod]
      simp only [iInf_subtype']
    obtain ⟨t, ht, htU⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 (hnhds ▸ hU)
    obtain ⟨R, hR⟩ := (ht.image fun q ↦ (q.2 : ℝ)⁻¹).bddAbove
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 R
    refine ⟨((fun q ↦ (q.1 : Set F)) '' t, c),
      ⟨ht.image _, by rintro _ ⟨q, -, rfl⟩; exact q.1.property⟩, ?_⟩
    refine subset_trans ?_ htU
    rw [hpolar]
    intro x hx
    refine mem_iInter₂.2 fun q hq y hy ↦ ?_
    have h1 := hx y (mem_sUnion_of_mem hy (mem_image_of_mem _ hq))
    have h2 : (q.2 : ℝ)⁻¹ ≤ R := hR (mem_image_of_mem _ hq)
    have : (q.2 : ℝ)⁻¹ * ‖B x y‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (h2.trans hc.le) (norm_nonneg _)).trans h1
    rwa [inv_mul_le_iff₀ q.2.property, mul_one] at this
  · rw [hpolar]
    have hε : 0 < (‖c‖ + 1)⁻¹ := by positivity
    refine mem_of_superset ((biInter_mem hT).2 fun S hS ↦
      setOf_forall_norm_le_mem_nhds_zero_polarTopology (hT𝔖 hS) hε) ?_
    rintro x hx y ⟨S, hS, hy⟩
    calc ‖c‖ * ‖B x y‖ ≤ ‖c‖ * (‖c‖ + 1)⁻¹ := by gcongr; exact mem_iInter₂.1 hx S hS y hy
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith

variable {B 𝔖} in
/-- The polar of any scalar multiple of a family member is a neighbourhood of zero
for the polar topology, even for unbounded families. -/
theorem flip_polar_smul_mem_nhds_zero_polarTopology {S : Set F} (hS : S ∈ 𝔖) (c : 𝕜) :
    B.flip.polar (c • S) ∈ @nhds E (B.polarTopology 𝔖) 0 := by
  simpa only [sUnion_singleton] using (B.hasBasis_nhds_zero_polarTopology 𝔖).mem_of_mem
    (i := ({S}, c)) ⟨finite_singleton _, singleton_subset_iff.mpr hS⟩

end AddCommMonoid

variable [AddCommGroup E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
  (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (𝔖 : Set (Set F))

/-- An additive group topology with continuous scalar multiplications is finer than the
polar topology exactly when the polar of each member is a neighbourhood of zero. -/
theorem le_polarTopology_iff [t : TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] :
    t ≤ polarTopology B 𝔖 ↔ ∀ S ∈ 𝔖, B.flip.polar S ∈ 𝓝 (0 : E) := by
  constructor
  · intro h S hS
    simpa only [one_smul] using
      nhds_mono h (flip_polar_smul_mem_nhds_zero_polarTopology (B := B) hS 1)
  intro h
  have hzero : 𝓝 (0 : E) ≤ @nhds E (polarTopology B 𝔖) 0 := by
    refine (B.hasBasis_nhds_zero_polarTopology 𝔖).ge_iff.2 ?_
    rintro ⟨T, c⟩ ⟨hT, hsub⟩
    have hU : B.flip.polar (⋃₀ T) ∈ 𝓝 (0 : E) := by
      simp only [sUnion_eq_biUnion, polar_iUnion, biInter_mem hT]
      exact fun S hS ↦ h S (hsub hS)
    filter_upwards [((continuous_const_smul c).tendsto' (0 : E) 0 (smul_zero c)).eventually_mem
      hU] with x hx
    exact B.flip.smul_mem_polar_iff.mp hx
  have := B.isTopologicalAddGroup_polarTopology 𝔖
  exact continuous_id_iff_le.mp
    (@continuous_of_tendsto_nhds_zero E t _ _ E (E →+ E) _ (B.polarTopology 𝔖) _ _ _
      (AddMonoidHom.id E) (tendsto_id'.2 hzero))

end NontriviallyNormedField

section Dual

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- On the dual of a topological vector space, the polar topology of a family `𝔖` of subsets of
`E` is the topology of uniform convergence on `𝔖` of `E →Lᵤ[𝕜, 𝔖] 𝕜`. -/
theorem polarTopology_topDualPairing (𝔖 : Set (Set E)) :
    polarTopology (topDualPairing 𝕜 E) 𝔖 =
      (UniformConvergenceCLM.instTopologicalSpace (RingHom.id 𝕜) 𝕜 𝔖 :
        TopologicalSpace (E →Lᵤ[𝕜, 𝔖] 𝕜)) := by
  simp only [UniformConvergenceCLM.topologicalSpace_eq, polarTopology_eq_induced,
    topDualPairing_apply, Function.comp_def]
  -- The coercion of `E →Lᵤ[𝕜, 𝔖] 𝕜` to functions is, by definition, that of `E →L[𝕜] 𝕜`.
  rfl

/-- The topology of the strong dual is the polar topology of the bounded subsets of `E`. -/
theorem polarTopology_topDualPairing_setOf_isVonNBounded :
    polarTopology (topDualPairing 𝕜 E) {s | Bornology.IsVonNBounded 𝕜 s} =
      (inferInstance : TopologicalSpace (StrongDual 𝕜 E)) :=
  polarTopology_topDualPairing _

end Dual

end LinearMap
