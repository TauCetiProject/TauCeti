/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Bipolar
public import TauCeti.Analysis.LocallyConvex.Polar.Topology
public import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
public import TauCeti.Analysis.LocallyConvex.WeakSpace.Bounded
public import TauCeti.Topology.Algebra.Module.IsCompatibleDual
public import TauCeti.Topology.Algebra.Module.IsWeak
import TauCeti.Analysis.LocallyConvex.Polynormable
import TauCeti.Analysis.LocallyConvex.WeakDual.BanachAlaoglu

/-!
# The Mackey topology and the Mackey–Arens theorem

Let `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` be a pairing over `ℝ` or `ℂ`. The Mackey topology `τ(E, F)` is the
topology on `E` of uniform convergence on the absolutely convex `σ(F, E)`-compact subsets of `F`.
The Mackey–Arens theorem says that a locally convex topology on `E` has the functionals `x ↦ B x y`
as its continuous linear functionals if and only if it lies between `σ(E, F)` and `τ(E, F)`. The
pairing is not assumed to be separating on either side.

With `t₁ ≤ t₂` meaning that `t₁` is finer than `t₂`, the condition reads
`mackeyTopology B ≤ t ∧ t ≤ weakTopology B`.

The proof has two halves. If `f` is continuous for `τ(E, F)`, it is bounded by one on the polar of
some absolutely convex `σ(F, E)`-compact set `K`, and then the bipolar theorem in the algebraic dual
of `E` gives `f = B.flip y` with `y ∈ K` (`LinearMap.exists_mem_flip_eq_of_isCompact`). Conversely,
if `t` is a locally convex topology compatible with `B` and `U` is a closed absolutely convex
neighbourhood of zero, then `B.polar U` is `σ(F, E)`-compact by the Banach–Alaoglu theorem, and `U`
is the polar of `B.polar U` by the bipolar theorem, so `U` is a neighbourhood of zero for `τ(E, F)`.

## Main definitions

* `LinearMap.mackeyFamily B`: the absolutely convex `σ(F, E)`-compact subsets of `F`.
* `LinearMap.mackeyTopology B`: the Mackey topology `τ(E, F)`, the polar topology of that family.

## Main statements

* `LinearMap.hasBasis_nhds_zero_mackeyTopology`: the polars of the members of the Mackey family
  form a basis of neighbourhoods of zero, with no scalar multiples or finite unions needed.
* `LinearMap.mackey_arens`: the **Mackey–Arens theorem**.
* `LinearMap.mackeyTopology_topDualPairing_flip_le`: the topology of a locally convex space `E` is
  coarser than `τ(E, E′)`.
* `LinearMap.t2Space_mackeyTopology_iff`: the Mackey topology is Hausdorff if and only if the
  pairing separates the points of `E`.
* Two locally convex topologies between `τ(E, F)` and `σ(E, F)` have the same continuous linear
  functionals (`LinearMap.continuous_iff_of_mem_Icc_mackeyTopology`), closures of convex sets
  (`Convex.closure_eq_of_mem_Icc_mackeyTopology`), closed convex sets
  (`Convex.isClosed_iff_of_mem_Icc_mackeyTopology`), closed submodules
  (`Submodule.isClosed_iff_of_mem_Icc_mackeyTopology`) and bounded sets
  (`LinearMap.isVonNBounded_iff_of_mem_Icc_mackeyTopology`).

## References

* H. H. Schaefer, M. P. Wolff, *Topological Vector Spaces*, 2nd ed., Springer, 1999, Ch. IV, §3.
* N. Bourbaki, *Topological Vector Spaces*, Ch. IV, §1.
* G. W. Mackey, *On convex topological linear spaces*, Trans. Amer. Math. Soc. 60 (1946), 519–537.
* R. Arens, *Duality in linear spaces*, Duke Math. J. 14 (1947), 787–794.
-/

public section

open Bornology Filter Set Topology
open scoped ComplexOrder Pointwise

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-! ### The Mackey family -/

/-- The absolutely convex subsets of `F` that are compact for the weak topology `σ(F, E)` of the
pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`. The empty set belongs to it. -/
def mackeyFamily (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : Set (Set F) :=
  {K | AbsConvex 𝕜 K ∧ @IsCompact F (weakTopology B.flip) K}

variable {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {K L : Set F}

/-- Membership in `LinearMap.mackeyFamily`, for the unbundled weak topology. -/
theorem mem_mackeyFamily_iff :
    K ∈ mackeyFamily B ↔ AbsConvex 𝕜 K ∧ @IsCompact F (weakTopology B.flip) K :=
  Iff.rfl

/-- Membership in `LinearMap.mackeyFamily` when `F` carries the weak topology `σ(F, E)`. -/
theorem mem_mackeyFamily_iff_of_isWeak [t : TopologicalSpace F] [hB : B.flip.IsWeak] :
    K ∈ mackeyFamily B ↔ AbsConvex 𝕜 K ∧ IsCompact K := by
  rw [mem_mackeyFamily_iff, ← (isWeak_iff_eq_weakTopology B.flip).1 hB]

/-- For each `x : E`, the function `y ↦ ‖B x y‖` is bounded above on every member of the Mackey
family. -/
theorem bddAbove_image_norm_of_mem_mackeyFamily (hK : K ∈ mackeyFamily B) (x : E) :
    BddAbove ((fun y ↦ ‖B x y‖) '' K) := by
  let _ : TopologicalSpace F := weakTopology B.flip
  have := isWeak_weakTopology B.flip
  exact hK.2.bddAbove_image (IsWeak.continuous_eval B.flip x).norm.continuousOn

/-- The Mackey family is stable under scalar multiplication. -/
theorem smul_mem_mackeyFamily (c : 𝕜) (hK : K ∈ mackeyFamily B) : c • K ∈ mackeyFamily B := by
  let _ : TopologicalSpace F := weakTopology B.flip
  have := isWeak_weakTopology B.flip
  have := IsWeak.continuousSMul B.flip
  exact ⟨⟨hK.1.1.smul c, hK.1.2.smul c⟩, hK.2.smul c⟩

/-- The Mackey family is stable under addition of sets. -/
theorem add_mem_mackeyFamily (hK : K ∈ mackeyFamily B) (hL : L ∈ mackeyFamily B) :
    K + L ∈ mackeyFamily B := by
  let _ : TopologicalSpace F := weakTopology B.flip
  have := isWeak_weakTopology B.flip
  have := IsWeak.isTopologicalAddGroup B.flip
  exact ⟨⟨hK.1.1.add hL.1.1, hK.1.2.add hL.1.2⟩, hK.2.add hL.2⟩

/-- The set `{0}` belongs to the Mackey family. -/
theorem singleton_zero_mem_mackeyFamily : {0} ∈ mackeyFamily B :=
  ⟨⟨balanced_zero, convex_singleton 0⟩, @isCompact_singleton F (weakTopology B.flip) 0⟩

/-- Every point of `F` lies in a member of the Mackey family. -/
theorem exists_mem_mackeyFamily_mem (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (y : F) :
    ∃ K ∈ mackeyFamily B, y ∈ K := by
  let _ : TopologicalSpace F := weakTopology B.flip
  have := isWeak_weakTopology B.flip
  have := IsWeak.continuousSMul B.flip
  let g : 𝕜 →ₗ[𝕜] F := LinearMap.toSpanSingleton 𝕜 F y
  have hg : Continuous g := continuous_id.smul continuous_const
  have hb : Balanced 𝕜 (Metric.closedBall (0 : 𝕜) 1) := balanced_closedBall_zero
  have hc : Convex 𝕜 (Metric.closedBall (0 : 𝕜) 1) :=
    convex_RCLike_iff_convex_real.2 (convex_closedBall 0 1)
  exact ⟨g '' Metric.closedBall 0 1, ⟨⟨hb.image g, hc.linear_image g⟩,
    (isCompact_closedBall 0 1).image hg⟩, 1, by simp, by simp [g]⟩

/-- A finite union of members of the Mackey family is contained in a member containing zero. -/
theorem exists_mem_mackeyFamily_sUnion_subset {T : Set (Set F)} (hT : T.Finite)
    (hTB : T ⊆ mackeyFamily B) : ∃ K ∈ mackeyFamily B, 0 ∈ K ∧ ⋃₀ T ⊆ K := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨{0}, singleton_zero_mem_mackeyFamily, rfl, by simp⟩
  | @insert S T _ _ ih =>
    obtain ⟨K, hK, h0, hTK⟩ := ih ((subset_insert S T).trans hTB)
    have hS := hTB (mem_insert S T)
    rw [sUnion_insert]
    obtain rfl | hne := S.eq_empty_or_nonempty
    · exact ⟨K, hK, h0, by simpa using hTK⟩
    · have h0S := hS.1.1.zero_mem hne
      exact ⟨S + K, add_mem_mackeyFamily hS hK, ⟨0, h0S, 0, h0, add_zero 0⟩,
        union_subset (subset_add_left S h0) (hTK.trans (subset_add_right K h0S))⟩

/-! ### The Mackey topology -/

/-- The Mackey topology `τ(E, F)` of a pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`: the topology on `E` of
uniform convergence on the absolutely convex `σ(F, E)`-compact subsets of `F`. -/
@[instance_reducible]
def mackeyTopology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : TopologicalSpace E :=
  polarTopology B (mackeyFamily B)

variable (B)

/-- The defining property of `LinearMap.mackeyTopology`. -/
theorem mackeyTopology_eq_polarTopology : mackeyTopology B = polarTopology B (mackeyFamily B) :=
  (rfl)

/-- The Mackey topology is a group topology. -/
theorem isTopologicalAddGroup_mackeyTopology : @IsTopologicalAddGroup E (mackeyTopology B) _ :=
  isTopologicalAddGroup_polarTopology B _

/-- The Mackey topology is a vector topology. -/
theorem continuousSMul_mackeyTopology : @ContinuousSMul 𝕜 E _ _ (mackeyTopology B) :=
  continuousSMul_polarTopology B _ fun _ ↦ bddAbove_image_norm_of_mem_mackeyFamily

/-- The Mackey topology is locally convex. -/
theorem polynormableSpace_mackeyTopology :
    PolynormableSpace 𝕜 E (topology := mackeyTopology B) :=
  polynormableSpace_polarTopology B _ fun _ ↦ bddAbove_image_norm_of_mem_mackeyFamily

/-- The polars of the absolutely convex `σ(F, E)`-compact subsets of `F` form a basis of
neighbourhoods of zero for the Mackey topology. -/
theorem hasBasis_nhds_zero_mackeyTopology :
    (@nhds E (mackeyTopology B) 0).HasBasis (· ∈ mackeyFamily B) B.flip.polar := by
  refine (hasBasis_nhds_zero_polarTopology B (mackeyFamily B)).to_hasBasis ?_ fun K hK ↦ ?_
  · rintro ⟨T, c⟩ ⟨hT, hTB⟩
    obtain ⟨K, hK, -, hTK⟩ := exists_mem_mackeyFamily_sUnion_subset hT hTB
    exact ⟨c • K, smul_mem_mackeyFamily c hK, B.flip.polar_antitone (smul_set_mono hTK)⟩
  · exact ⟨({K}, 1), ⟨finite_singleton K, singleton_subset_iff.2 hK⟩, by simp⟩

/-- The Mackey topology is finer than the weak topology. -/
theorem mackeyTopology_le_weakTopology : mackeyTopology B ≤ weakTopology B := by
  refine (le_weakTopology_iff B).2 fun y ↦ ?_
  obtain ⟨K, hK, hyK⟩ := exists_mem_mackeyFamily_mem B y
  let _ : TopologicalSpace E := mackeyTopology B
  have := isTopologicalAddGroup_mackeyTopology B
  refine continuous_of_continuousAt_zero (B.flip y) ?_
  rw [ContinuousAt, map_zero, Metric.nhds_basis_closedBall.tendsto_right_iff]
  intro ε hε
  filter_upwards [setOf_forall_norm_le_mem_nhds_zero_polarTopology hK hε] with x hx
  simpa using hx y hyK

/-- The Mackey topology is Hausdorff if and only if the pairing separates the points of `E`. -/
theorem t2Space_mackeyTopology_iff : @T2Space E (mackeyTopology B) ↔ B.SeparatingLeft := by
  rw [mackeyTopology_eq_polarTopology, t2Space_polarTopology_iff]
  refine ⟨fun h x hx ↦ by_contra fun hne ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨-, -, y, -, hy⟩ := h x hne
    exact hy (hx y)
  · obtain ⟨y, hy⟩ := not_forall.1 (mt (h x) hx)
    obtain ⟨K, hK, hyK⟩ := exists_mem_mackeyFamily_mem B y
    exact ⟨K, hK, y, hyK, hy⟩

/-! ### The Mackey–Arens theorem -/

/-- The Mackey topology is compatible with the pairing: its continuous linear functionals are
exactly the `x ↦ B x y`. -/
theorem isCompatibleDual_mackeyTopology :
    @IsCompatibleDual 𝕜 E F _ _ _ _ _ _ (mackeyTopology B) _ _ B := by
  let _ : TopologicalSpace E := mackeyTopology B
  refine isCompatibleDual_iff_forall_continuous_iff.2 fun f ↦ ⟨fun hf ↦ ?_, ?_⟩
  · have hmem : {x | ‖f x‖ ≤ 1} ∈ 𝓝 (0 : E) :=
      hf.norm.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by simp))
    obtain ⟨K, hK, hKf⟩ := (hasBasis_nhds_zero_mackeyTopology B).mem_iff.1 hmem
    -- Enlarge `K` to a member of the family that contains zero, so that it is not empty.
    obtain ⟨L, hL, h0, hKL⟩ :=
      exists_mem_mackeyFamily_sUnion_subset (finite_singleton K) (singleton_subset_iff.2 hK)
    rw [sUnion_singleton] at hKL
    let _ : TopologicalSpace F := weakTopology B.flip
    have := isWeak_weakTopology B.flip
    obtain ⟨y, -, hy⟩ := B.exists_mem_flip_eq_of_isCompact (IsWeak.continuous_eval B.flip)
      hL.2 hL.1 ⟨0, h0⟩ fun x hx ↦ hKf (B.flip.polar_antitone hKL hx)
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    exact (le_weakTopology_iff B).1 (mackeyTopology_le_weakTopology B) y

/-- A locally convex topology on `E` that is compatible with the pairing `B` is coarser than the
Mackey topology `τ(E, F)`. -/
theorem mackeyTopology_le [t : TopologicalSpace E] [PolynormableSpace 𝕜 E] [B.IsCompatibleDual] :
    mackeyTopology B ≤ t := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have : LocallyConvexSpace 𝕜 E :=
    (TauCeti.polynormableSpace_iff_locallyConvexSpace 𝕜 E).1 inferInstance
  let _ : TopologicalSpace F := weakTopology B.flip
  have := isWeak_weakTopology B.flip
  have hnhds : @nhds E (mackeyTopology B) 0 ≤ 𝓝 0 := by
    refine (nhds_hasBasis_absConvex_closed 𝕜 E).ge_iff.2 fun U ⟨hU, hUc, hUa⟩ ↦ ?_
    refine (hasBasis_nhds_zero_mackeyTopology B).mem_iff.2
      ⟨B.polar U, ⟨absConvex_polar U, isCompact_polar_of_mem_nhds B hU⟩, ?_⟩
    rw [flip_polar_polar_eq_closedAbsConvexHull_insert_zero_of_polynormableSpace]
    exact closedAbsConvexHull_min (insert_subset (mem_of_mem_nhds hU) subset_rfl) hUa hUc
  -- The identity is continuous, since it is a group homomorphism continuous at zero.
  -- `-synthAssignedInstances`: the topologies come from the goal, not from instance search.
  have := isTopologicalAddGroup_mackeyTopology B
  rw [← continuous_id_iff_le, ← AddMonoidHom.coe_id]
  apply -synthAssignedInstances continuous_of_tendsto_nhds_zero
  rw [AddMonoidHom.coe_id]
  exact tendsto_id'.2 hnhds

variable {B} in
/-- A topology between `τ(E, F)` and `σ(E, F)` is compatible with the pairing. This half of the
Mackey–Arens theorem does not need the topology to be locally convex. -/
theorem isCompatibleDual_of_mem_Icc_mackeyTopology {t : TopologicalSpace E}
    (ht : t ∈ Icc (mackeyTopology B) (weakTopology B)) : B.IsCompatibleDual := by
  refine isCompatibleDual_iff_forall_continuous_iff.2 fun f ↦ ⟨fun hf ↦ ?_, ?_⟩
  · exact ((isCompatibleDual_iff_forall_continuous_iff (t := mackeyTopology B)).1
      (isCompatibleDual_mackeyTopology B) f).1 (continuous_le_dom ht.1 hf)
  · rintro ⟨y, rfl⟩
    exact (le_weakTopology_iff B).1 ht.2 y

/-- **The Mackey–Arens theorem.** Let `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` be a pairing over `ℝ` or `ℂ`, not
assumed to be separating. The continuous linear functionals of a locally convex topology on `E` are
exactly the `x ↦ B x y` if and only if the topology lies between the Mackey topology `τ(E, F)` and
the weak topology `σ(E, F)`. For the condition on functionals written out, see
`LinearMap.isCompatibleDual_iff_forall_continuous_iff`. -/
theorem mackey_arens [t : TopologicalSpace E] [PolynormableSpace 𝕜 E] :
    B.IsCompatibleDual ↔ mackeyTopology B ≤ t ∧ t ≤ weakTopology B :=
  ⟨fun _ ↦ ⟨mackeyTopology_le B, (le_weakTopology_iff B).2 (IsCompatibleDual.continuous_eval B)⟩,
    isCompatibleDual_of_mem_Icc_mackeyTopology⟩

/-- The topology of a locally convex space `E` is coarser than the Mackey topology `τ(E, E′)`. -/
theorem mackeyTopology_topDualPairing_flip_le [t : TopologicalSpace E] [PolynormableSpace 𝕜 E] :
    mackeyTopology (topDualPairing 𝕜 E).flip ≤ t :=
  mackeyTopology_le _

/-! ### Topologies between the Mackey and the weak topology -/

variable {B} {t₁ t₂ : TopologicalSpace E}

/-- Two topologies between `τ(E, F)` and `σ(E, F)` have the same continuous linear functionals. -/
theorem continuous_iff_of_mem_Icc_mackeyTopology
    (h₁ : t₁ ∈ Icc (mackeyTopology B) (weakTopology B))
    (h₂ : t₂ ∈ Icc (mackeyTopology B) (weakTopology B)) (f : E →ₗ[𝕜] 𝕜) :
    Continuous[t₁, _] f ↔ Continuous[t₂, _] f := by
  have key {t : TopologicalSpace E} (ht : t ∈ Icc (mackeyTopology B) (weakTopology B)) :
      Continuous[t, _] f ↔ f ∈ B.flip.range :=
    isCompatibleDual_iff_forall_continuous_iff.1 (isCompatibleDual_of_mem_Icc_mackeyTopology ht) f
  exact (key h₁).trans (key h₂).symm

/-- Two locally convex topologies between `τ(E, F)` and `σ(E, F)` have the same von Neumann bounded
sets. -/
theorem isVonNBounded_iff_of_mem_Icc_mackeyTopology
    [@PolynormableSpace 𝕜 E _ _ _ t₁] [@PolynormableSpace 𝕜 E _ _ _ t₂]
    (h₁ : t₁ ∈ Icc (mackeyTopology B) (weakTopology B))
    (h₂ : t₂ ∈ Icc (mackeyTopology B) (weakTopology B)) {s : Set E} :
    @IsVonNBounded 𝕜 E _ _ _ t₁ s ↔ @IsVonNBounded 𝕜 E _ _ _ t₂ s :=
  TauCeti.isVonNBounded_iff_of_forall_continuous_iff
    (continuous_iff_of_mem_Icc_mackeyTopology h₁ h₂)

end LinearMap

section Closed

open LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
  {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {t₁ t₂ : TopologicalSpace E}
  [@PolynormableSpace 𝕜 E _ _ _ t₁] [@PolynormableSpace 𝕜 E _ _ _ t₂]

/-- Two locally convex topologies between `τ(E, F)` and `σ(E, F)` give the same closure of a convex
set. -/
theorem Convex.closure_eq_of_mem_Icc_mackeyTopology [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {s : Set E}
    (hs : Convex ℝ s) (h₁ : t₁ ∈ Icc (mackeyTopology B) (weakTopology B))
    (h₂ : t₂ ∈ Icc (mackeyTopology B) (weakTopology B)) : closure[t₁] s = closure[t₂] s :=
  hs.closure_eq_of_forall_continuous_iff (continuous_iff_of_mem_Icc_mackeyTopology h₁ h₂)

/-- Two locally convex topologies between `τ(E, F)` and `σ(E, F)` have the same closed convex
sets. -/
theorem Convex.isClosed_iff_of_mem_Icc_mackeyTopology [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {s : Set E} (hs : Convex ℝ s) (h₁ : t₁ ∈ Icc (mackeyTopology B) (weakTopology B))
    (h₂ : t₂ ∈ Icc (mackeyTopology B) (weakTopology B)) : IsClosed[t₁] s ↔ IsClosed[t₂] s :=
  hs.isClosed_iff_of_forall_continuous_iff (continuous_iff_of_mem_Icc_mackeyTopology h₁ h₂)

/-- Two locally convex topologies between `τ(E, F)` and `σ(E, F)` have the same closed
submodules. -/
theorem Submodule.isClosed_iff_of_mem_Icc_mackeyTopology (S : Submodule 𝕜 E)
    (h₁ : t₁ ∈ Icc (mackeyTopology B) (weakTopology B))
    (h₂ : t₂ ∈ Icc (mackeyTopology B) (weakTopology B)) :
    IsClosed[t₁] (S : Set E) ↔ IsClosed[t₂] (S : Set E) :=
  S.isClosed_iff_of_forall_continuous_iff (continuous_iff_of_mem_Icc_mackeyTopology h₁ h₂)

end Closed
