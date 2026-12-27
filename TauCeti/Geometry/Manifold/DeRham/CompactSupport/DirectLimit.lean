/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport.FinestTopology
public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
public import Mathlib.Algebra.Colimit.Module
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.FiniteDimensional
import TauCeti.Geometry.Manifold.SmoothGoodCover.DeRham

/-!
# Compactly supported cohomology as an inductive limit over open subsets

Let `U i` be a directed family of open subsets covering a Hausdorff manifold `M`. A compactly
supported form on `M` is supported in some `U i`, and so is a compactly supported primitive of it,
so `H^k_c(M)` is the direct limit of the `H^k_c(U i)` along the maps of extension by zero
(`TauCeti.compactlySupportedDeRhamCohomology.directLimitEquiv`). The maps `H^k_c(U i) → H^k_c(M)`
need not be injective: extending an annulus to the plane kills its class in degree one. What holds
is that a class which dies in `M` already dies in a later `U j`, and when `H^k_c(U i)` is
finite-dimensional one `j` serves for the whole kernel
(`TauCeti.compactlySupportedDeRhamCohomology.exists_ker_extendByZeroTop_le_ker_extendByZero`).

In degree one, `H¹_c(M)` carries the quotient of the LF topology of the compactly supported closed
one-forms, `TauCeti.compactlySupportedDeRhamCohomology.quotientTopology`. On an oriented
boundaryless `σ`-compact manifold this is the locally convex inductive limit topology of the
topologies of the `H¹_c(U i)`, and `directLimitEquiv` is a homeomorphism
(`TauCeti.compactlySupportedDeRhamCohomology.isHomeomorph_directLimitEquiv`). The family can be
chosen to be an increasing sequence of relatively compact open sets whose compactly supported
cohomology is finite-dimensional
(`TauCeti.compactlySupportedDeRhamCohomology.exists_monotone_opens_finiteDimensional`), so `H¹_c(M)`
is an inductive limit of a sequence of finite-dimensional spaces.

## Main definitions and results

All declarations are in the namespace `TauCeti.compactlySupportedDeRhamCohomology`.

* `exists_mem_range_extendByZeroTop`, `exists_extendByZero_eq_zero`: every class on `M` comes from
  some `U i`, and a class on `U i` which vanishes on `M` vanishes on some later `U j`.
* `exists_le_range_extendByZeroTop`, `exists_ker_extendByZeroTop_le_ker_extendByZero`: the same with
  one index for a finite-dimensional space of classes.
* `directLimitEquiv`: the isomorphism of the direct limit of the `H^k_c(U i)` with `H^k_c(M)`.
* `quotientTopology_eq_finalLocallyConvexTopology_extendByZeroTop`, `isHomeomorph_directLimitEquiv`:
  the comparison of topologies in degree one.
* `exists_monotone_opens_finiteDimensional`: an exhaustion with finite-dimensional compactly
  supported cohomology.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, Springer, 1982, §§2, 5.
* L. Schwartz, *Théorie des distributions*, Hermann, 1966, Chapter III (inductive limit topologies).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.compactlySupportedDeRhamCohomology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

section Algebraic

variable [IsManifold I 2 M] {ι : Type*} [Preorder ι] {U : ι → Opens M} (hU : Monotone U) (k : ℕ)

/-- Extension by zero makes the compactly supported cohomology of a monotone family of open subsets
a directed system. -/
instance directedSystem_extendByZero :
    DirectedSystem (fun i ↦ compactlySupportedDeRhamCohomology I (U i) k)
      (fun _ _ h ↦ extendByZero (I := I) (hU h) k) where
  map_self i x := by rw [extendByZero_self, LinearMap.id_apply]
  map_map _ _ _ _ _ x := extendByZero_extendByZero _ _ k x

variable {k} [Nonempty ι] [IsDirectedOrder ι]

include hU in
/-- **Every class comes from a stage.** If the open subsets `U i` form a directed cover of `M`,
every class of `H^k_c(M)` is the extension by zero of a class of some `H^k_c(U i)`. -/
theorem exists_mem_range_extendByZeroTop (hcover : ⨆ i, U i = ⊤)
    (c : compactlySupportedDeRhamCohomology I M k) :
    ∃ i, c ∈ LinearMap.range (extendByZeroTop (U i) k) := by
  obtain ⟨φ, rfl⟩ := mk_surjective I k c
  have hφ := (mem_compactlySupportedForms I).1
    (compactlySupportedClosedForms_le_compactlySupportedForms I k φ.property)
  obtain ⟨i, hi⟩ := Compacts.exists_subset_of_iSup_eq_top hU.directed_le hcover ⟨_, hφ⟩
  exact ⟨i, mk_mem_range_extendByZeroTop (U i) φ hi⟩

include hU in
/-- **A finite-dimensional space of classes comes from one stage.** If the open subsets `U i` form a
directed cover of `M`, every finite-dimensional subspace of `H^k_c(M)` consists of extensions by
zero of classes of one `H^k_c(U i)`. -/
theorem exists_le_range_extendByZeroTop (hcover : ⨆ i, U i = ⊤)
    (V : Submodule ℝ (compactlySupportedDeRhamCohomology I M k)) [FiniteDimensional ℝ V] :
    ∃ i, V ≤ LinearMap.range (extendByZeroTop (U i) k) := by
  have hmono : Monotone fun i ↦ LinearMap.range (extendByZeroTop (I := I) (U i) k) := by
    rintro i j hij _ ⟨x, rfl⟩
    exact ⟨extendByZero (hU hij) k x, extendByZeroTop_extendByZero _ _ _⟩
  obtain ⟨S, rfl⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional ℝ V›
  choose i hi using fun c ↦ exists_mem_range_extendByZeroTop (I := I) (k := k) hU hcover c
  classical
  obtain ⟨j, hj⟩ := (S.image i).exists_le
  exact ⟨j, Submodule.span_le.2 fun c hc ↦ hmono (hj _ (Finset.mem_image_of_mem i hc)) (hi c)⟩

/-- **A class that dies in `M` dies at a later stage.** If the open subsets `U i` form a directed
cover of `M` and a class of `H^k_c(U i)` extends by zero to the zero class on `M`, then it already
extends by zero to the zero class on some later `U j`. -/
theorem exists_extendByZero_eq_zero (hcover : ⨆ i, U i = ⊤) {i : ι}
    {c : compactlySupportedDeRhamCohomology I (U i) k} (hc : extendByZeroTop (U i) k c = 0) :
    ∃ j, ∃ h : i ≤ j, extendByZero (hU h) k c = 0 := by
  obtain ⟨K, hK, hKc⟩ := exists_isCompact_forall_extendByZero_eq_zero_of_extendByZeroTop_eq_zero hc
  obtain ⟨j, hj⟩ := Compacts.exists_subset_of_iSup_eq_top hU.directed_le hcover ⟨K, hK⟩
  obtain ⟨l, hil, hjl⟩ := exists_ge_ge i j
  exact ⟨l, hil, hKc _ (hU hil) (hj.trans (hU hjl))⟩

/-- **One later stage kills the whole kernel.** Let the open subsets `U i` form a directed cover of
`M`. If `H^k_c(U i)` is finite-dimensional, there is a later `U j` such that every class of
`H^k_c(U i)` which extends by zero to the zero class on `M` already does so on `U j`. -/
theorem exists_ker_extendByZeroTop_le_ker_extendByZero (hcover : ⨆ i, U i = ⊤) (i : ι)
    [FiniteDimensional ℝ (compactlySupportedDeRhamCohomology I (U i) k)] :
    ∃ j, ∃ h : i ≤ j, LinearMap.ker (extendByZeroTop (I := I) (U i) k) ≤
      LinearMap.ker (extendByZero (hU h) k) := by
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (LinearMap.ker (extendByZeroTop (I := I) (U i) k))
  choose j hij hj using fun c : S ↦ exists_extendByZero_eq_zero hU hcover
    (LinearMap.mem_ker.1 (hS.le (Submodule.subset_span c.property)))
  classical
  obtain ⟨l, hl⟩ := (insert i (Finset.univ.image j)).exists_le
  have hil := hl i (Finset.mem_insert_self _ _)
  refine ⟨l, hil, hS.ge.trans (Submodule.span_le.2 fun c hc ↦ ?_)⟩
  have hjl := hl (j ⟨c, hc⟩)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem j (Finset.mem_univ _)))
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← extendByZero_extendByZero (hU (hij ⟨c, hc⟩)) (hU hjl),
    hj ⟨c, hc⟩, map_zero]

variable [DecidableEq ι]

variable (I k) in
/-- **Compactly supported cohomology is a direct limit.** If the open subsets `U i` form a directed
cover of `M`, extension by zero identifies the direct limit of the `H^k_c(U i)` with `H^k_c(M)`. -/
def directLimitEquiv (hcover : ⨆ i, U i = ⊤) :
    Module.DirectLimit (fun i ↦ compactlySupportedDeRhamCohomology I (U i) k)
      (fun _ _ h ↦ extendByZero (hU h) k) ≃ₗ[ℝ] compactlySupportedDeRhamCohomology I M k :=
  LinearEquiv.ofBijective
    (Module.DirectLimit.lift ℝ ι _ _ (fun i ↦ extendByZeroTop (U i) k)
      fun _ _ h c ↦ extendByZeroTop_extendByZero (hU h) k c) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨i, c, rfl⟩ := Module.DirectLimit.exists_of z
      rw [Module.DirectLimit.lift_of] at hz
      obtain ⟨j, hij, hj⟩ := exists_extendByZero_eq_zero hU hcover hz
      rw [← Module.DirectLimit.of_f (hij := hij), hj, map_zero]
    · obtain ⟨i, x, rfl⟩ := exists_mem_range_extendByZeroTop hU hcover c
      exact ⟨Module.DirectLimit.of ℝ ι _ _ i x, Module.DirectLimit.lift_of _ _ _⟩

/-- On a class of `H^k_c(U i)`, the isomorphism of the direct limit with `H^k_c(M)` is extension by
zero. -/
@[simp]
theorem directLimitEquiv_of (hcover : ⨆ i, U i = ⊤) (i : ι)
    (c : compactlySupportedDeRhamCohomology I (U i) k) :
    directLimitEquiv I hU k hcover (Module.DirectLimit.of ℝ ι _ _ i c) =
      extendByZeroTop (U i) k c :=
  Module.DirectLimit.lift_of _ (fun _ _ h c ↦ extendByZeroTop_extendByZero (hU h) k c) c

/-- The inverse of the isomorphism of the direct limit with `H^k_c(M)` sends the extension by zero
of a class of `H^k_c(U i)` to its class in the direct limit. -/
@[simp]
theorem directLimitEquiv_symm_extendByZeroTop (hcover : ⨆ i, U i = ⊤) (i : ι)
    (c : compactlySupportedDeRhamCohomology I (U i) k) :
    (directLimitEquiv I hU k hcover).symm (extendByZeroTop (U i) k c) =
      Module.DirectLimit.of ℝ ι _ _ i c := by
  rw [LinearEquiv.symm_apply_eq, directLimitEquiv_of]

end Algebraic

/-! ### The topology in degree one -/

section Topological

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [SigmaCompactSpace M] {k : ℕ}

/-- On an oriented boundaryless Hausdorff `σ`-compact manifold, extension by zero
`H¹_c(U) → H¹_c(M)` from an open subset is continuous for the quotient topologies. -/
theorem continuous_extendByZeroTop (o : Manifold.Orientation I M (Fin (k + 1))) (U : Opens M) :
    letI := quotientTopology I U
    letI := quotientTopology I M
    Continuous (extendByZeroTop (I := I) U 1) := by
  let := quotientTopology I M
  have := isTopologicalAddGroup_quotientTopology (I := I) (M := M)
  have := continuousSMul_quotientTopology (I := I) (M := M)
  have := locallyConvexSpace_quotientTopology (I := I) (M := M)
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace H U
  exact continuous_linearMap_of_locallyConvexSpace (o.restrict U) _

/-- **The quotient topology on `H¹_c(M)` is the locally convex inductive limit topology.** On an
oriented boundaryless Hausdorff `σ`-compact manifold, the quotient topology of `H¹_c(M)` is the
finest locally convex topology for which the maps `H¹_c(U i) → H¹_c(M)` of extension by zero are
continuous. The `U i` need not cover `M`, because the quotient topology is the finest of all locally
convex topologies on `H¹_c(M)`; for a directed cover the underlying vector space is moreover the
direct limit of the `H¹_c(U i)`, by `directLimitEquiv`. -/
theorem quotientTopology_eq_finalLocallyConvexTopology_extendByZeroTop
    (o : Manifold.Orientation I M (Fin (k + 1))) {ι : Type*} (U : ι → Opens M) :
    letI (i : ι) := quotientTopology I (U i)
    quotientTopology I M = finalLocallyConvexTopology fun i ↦ extendByZeroTop (I := I) (U i) 1 := by
  let (i : ι) := quotientTopology I (U i)
  exact quotientTopology_eq_finalLocallyConvexTopology o _ fun i ↦
    continuous_extendByZeroTop o (U i)

/-- **`H¹_c(M)` is the locally convex inductive limit of the `H¹_c(U i)`.** Let the open subsets
`U i` form a directed cover of an oriented boundaryless Hausdorff `σ`-compact manifold. Give the
direct limit of the `H¹_c(U i)` the finest locally convex topology for which the canonical maps from
the `H¹_c(U i)` are continuous. Then its isomorphism with `H¹_c(M)` is a homeomorphism. -/
theorem isHomeomorph_directLimitEquiv (o : Manifold.Orientation I M (Fin (k + 1)))
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] [DecidableEq ι] {U : ι → Opens M}
    (hU : Monotone U) (hcover : ⨆ i, U i = ⊤) :
    letI (i : ι) := quotientTopology I (U i)
    letI := finalLocallyConvexTopology (Module.DirectLimit.of ℝ ι
      (fun i ↦ compactlySupportedDeRhamCohomology I (U i) 1) fun _ _ h ↦ extendByZero (hU h) 1)
    letI := quotientTopology I M
    IsHomeomorph (directLimitEquiv I hU 1 hcover) := by
  let (i : ι) := quotientTopology I (U i)
  let := finalLocallyConvexTopology (Module.DirectLimit.of ℝ ι
    (fun i ↦ compactlySupportedDeRhamCohomology I (U i) 1) fun _ _ h ↦ extendByZero (hU h) 1)
  let := quotientTopology I M
  have := isTopologicalAddGroup_quotientTopology (I := I) (M := M)
  have := continuousSMul_quotientTopology (I := I) (M := M)
  have := locallyConvexSpace_quotientTopology (I := I) (M := M)
  refine (Homeomorph.mk (directLimitEquiv I hU 1 hcover).toEquiv ?_ ?_).isHomeomorph
  · refine (FinalLocallyConvexTopology.continuous_iff_continuous_comp _
      (directLimitEquiv I hU 1 hcover).toLinearMap).2 fun i ↦ ?_
    exact (continuous_extendByZeroTop o (U i)).congr fun c ↦
      (directLimitEquiv_of hU hcover i c).symm
  · exact continuous_linearMap_of_locallyConvexSpace o
      (directLimitEquiv I hU 1 hcover).symm.toLinearMap

end Topological

/-! ### Exhaustions with finite-dimensional cohomology -/

/-- **An exhaustion with finite-dimensional compactly supported cohomology.** An oriented
boundaryless Hausdorff `σ`-compact manifold is the union of an increasing sequence of relatively
compact open subsets whose compactly supported cohomology is finite-dimensional in every degree.
With `directLimitEquiv`, this presents `H^l_c(M)`, which need not be finite-dimensional, as the
direct limit of a sequence of finite-dimensional spaces. -/
theorem exists_monotone_opens_finiteDimensional [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [I.Boundaryless] [SigmaCompactSpace M] {n : ℕ} (o : Manifold.Orientation I M (Fin n)) :
    ∃ W : ℕ → Opens M, Monotone W ∧ (∀ i, IsCompact (closure (W i : Set M))) ∧
      ⨆ i, W i = ⊤ ∧
      ∀ i l, FiniteDimensional ℝ (compactlySupportedDeRhamCohomology I (W i) l) := by
  obtain ⟨W, hmono, hcompact, hW, hfin⟩ :=
    exists_monotone_opens_finiteDimensional_deRhamCohomology (I := I) (M := M)
  refine ⟨W, hmono, hcompact, eq_top_iff.2 fun x _ ↦ ?_, fun i l ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hW {x} isCompact_singleton
    exact Opens.mem_iSup.2 ⟨i, hi rfl⟩
  have hn : n = Module.finrank ℝ E := (Fintype.card_fin n).symm.trans o.card_eq
  rcases le_or_gt l n with hl | hl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
    have : SecondCountableTopology H := I.secondCountableTopology
    have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace (W i) := ChartedSpace.locallyCompactSpace H (W i)
    have := hfin i m
    exact finiteDimensional_compactlySupportedDeRhamCohomology_of_orientation (o.restrict (W i))
  · have := subsingleton_compactlySupportedDeRhamCohomology_of_finrank_lt (I := I) (W i)
      (hn ▸ hl)
    infer_instance

end TauCeti.compactlySupportedDeRhamCohomology
