/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
public import TauCeti.Geometry.Manifold.DeRham.OrientationCover
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Geometry.Manifold.SmoothGoodCover.DeRham

/-!
# Compactly supported classes with support in a compact set

Let `M` be a boundaryless Hausdorff finite-dimensional smooth manifold, possibly noncompact,
nonorientable and not second countable. Its compactly supported de Rham cohomology `H^l_c(M)` can
be infinite-dimensional, for instance in degree one for a surface of infinite genus. This file
shows that the classes of the compactly supported closed `l`-forms supported in a fixed compact set
`K` nevertheless span a finite-dimensional subspace of `H^l_c(M)`
(`TauCeti.compactlySupportedDeRhamCohomology.finiteDimensional_spanSupportedIn`).

* **Duality.** On an oriented `σ`-compact manifold of dimension `k + l`, Poincaré duality
  identifies `H^k_dR(M)` with the dual of `H^l_c(M)` (`TauCeti.bijective_poincarePairing`), so
  `H^l_c(M)` is finite-dimensional as soon as `H^k_dR(M)` is
  (`TauCeti.finiteDimensional_compactlySupportedDeRhamCohomology_of_orientation`).
* **A neighbourhood of `K`.** The compact set `K` has a second countable open neighbourhood `W`
  whose de Rham cohomology is finite-dimensional, from a finite good cover
  (`TauCeti.exists_opens_finiteDimensional_deRhamCohomology`). On an oriented manifold,
  `H^l_c(W)` is then finite-dimensional, and a form supported in `K` is the extension by zero of a
  form on `W` (`TauCeti.compactlySupportedDeRhamCohomology.mk_mem_range_extendByZeroTop`). So its
  class lies in the finite-dimensional image of `H^l_c(W)` in `H^l_c(M)`.
* **The orientation cover.** Without an orientation, pull back to the orientation double cover
  `π : M' → M`, which carries a canonical orientation. Pullback along `π` is injective on compactly
  supported cohomology
  (`TauCeti.Manifold.OrientationCover.compactlySupportedDeRhamCohomology_map_proj_injective`), and
  `π` is proper, so a form supported in `K` pulls back to a form supported in the compact set
  `π⁻¹ K`.

The finite-dimensional subspace depends on `K`, and it can grow without bound with `K`. This is
what makes finitely many compactly supported closed forms enough to express the classes of a
family of forms with a common compact support, for instance the velocity forms of a compactly
supported symplectic isotopy.

## Main results

* `TauCeti.finiteDimensional_compactlySupportedDeRhamCohomology_of_orientation`: on an oriented
  manifold, `H^l_c(M)` is finite-dimensional when `H^k_dR(M)` is, for `k + l = dim M`.
* `TauCeti.compactlySupportedDeRhamCohomology.exists_monotone_opens_finiteDimensional`: an oriented
  `σ`-compact manifold is exhausted by an increasing sequence of relatively compact open subsets
  with finite-dimensional compactly supported cohomology.
* `TauCeti.compactlySupportedDeRhamCohomology.spanSupportedIn`: the span of the classes of the
  compactly supported closed forms supported in a set `K`, the smallest subspace containing them
  (`TauCeti.compactlySupportedDeRhamCohomology.spanSupportedIn_le_iff`).
* `TauCeti.compactlySupportedDeRhamCohomology.finiteDimensional_spanSupportedIn`: this span is
  finite-dimensional for compact `K`.
* `TauCeti.compactlySupportedDeRhamCohomology.iSup_spanSupportedIn`: these spans exhaust
  `H^l_c(M)` along a compact exhaustion.
* `TauCeti.compactlySupportedDeRhamCohomology.rank_le_aleph0`: on a `σ`-compact manifold, the
  dimension of `H^l_c(M)` is countable.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, Springer, 1982,
  §5 (Poincaré duality and finite good covers).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {k l : ℕ}

/-- **Finite-dimensional compactly supported cohomology by Poincaré duality.** On an oriented
boundaryless Hausdorff `σ`-compact manifold of dimension `k + l` whose de Rham cohomology in degree
`k` is finite-dimensional, the compactly supported de Rham cohomology in degree `l` is
finite-dimensional: Poincaré duality identifies its dual with `H^k_dR(M)`. -/
theorem finiteDimensional_compactlySupportedDeRhamCohomology_of_orientation
    [BoundarylessManifold I M] [SigmaCompactSpace M] (o : Manifold.Orientation I M (Fin (k + l)))
    [FiniteDimensional ℝ (deRhamCohomology I M k)] :
    FiniteDimensional ℝ (compactlySupportedDeRhamCohomology I M l) := by
  have : FiniteDimensional ℝ (Module.Dual ℝ (compactlySupportedDeRhamCohomology I M l)) :=
    Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_poincarePairing o))
  exact (Module.finite_dual_iff ℝ).mp this

namespace compactlySupportedDeRhamCohomology

variable [I.Boundaryless]

/-- **An exhaustion with finite-dimensional compactly supported cohomology.** An oriented
boundaryless Hausdorff `σ`-compact manifold is the union of an increasing sequence of relatively
compact open subsets whose compactly supported cohomology is finite-dimensional in every degree.
With `TauCeti.compactlySupportedDeRhamCohomology.directLimitEquiv`, this presents `H^l_c(M)`, which
need not be finite-dimensional, as the direct limit of a sequence of finite-dimensional spaces. -/
theorem exists_monotone_opens_finiteDimensional [SigmaCompactSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) :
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

/-- On an oriented boundaryless Hausdorff manifold of dimension `k + l`, the classes of the
compactly supported closed `l`-forms supported in a compact set `K` lie in the image of `H^l_c(W)`
for an open neighbourhood `W` of `K` with finite-dimensional de Rham cohomology, which is
finite-dimensional by Poincaré duality on `W`. -/
private theorem exists_finiteDimensional_mk_mem_of_orientation
    (o : Manifold.Orientation I M (Fin (k + l))) {K : Set M} (hK : IsCompact K) :
    ∃ V : Submodule ℝ (compactlySupportedDeRhamCohomology I M l), FiniteDimensional ℝ V ∧
      ∀ φ : compactlySupportedClosedForms I M l,
        _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ.val.val ⊆ K → mk I l φ ∈ V := by
  obtain ⟨W, hKW, -, hW, hWfin⟩ := exists_opens_finiteDimensional_deRhamCohomology (I := I) hK
    (V := ⊤) (subset_univ K)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace H W
  have := hWfin k
  have := finiteDimensional_compactlySupportedDeRhamCohomology_of_orientation (o.restrict W)
  exact ⟨LinearMap.range (extendByZeroTop W l), LinearMap.finiteDimensional_range _,
    fun φ hφ ↦ mk_mem_range_extendByZeroTop W φ (hφ.trans hKW)⟩

/-- On a boundaryless Hausdorff manifold, orientable or not, the classes in `H^l_c(M)` of the
compactly supported closed `l`-forms supported in a compact set `K` lie in a finite-dimensional
subspace. This is the main step of `finiteDimensional_spanSupportedIn`. -/
private theorem exists_finiteDimensional_mk_mem {K : Set M} (hK : IsCompact K) (l : ℕ) :
    ∃ V : Submodule ℝ (compactlySupportedDeRhamCohomology I M l), FiniteDimensional ℝ V ∧
      ∀ φ : compactlySupportedClosedForms I M l,
        _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ.val.val ⊆ K → mk I l φ ∈ V := by
  -- Above the dimension, `H^l_c(M)` vanishes.
  by_cases hl : l ≤ Module.finrank ℝ E
  swap
  · have := subsingleton_compactlySupportedDeRhamCohomology_of_finrank_lt (I := I) M
      (not_le.mp hl)
    exact ⟨⊤, inferInstance, fun _ _ ↦ Submodule.mem_top⟩
  -- Otherwise pull back to the canonically oriented orientation cover `π : M' → M`.
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℝ E = k + l := ⟨_, (Nat.sub_add_cancel hl).symm⟩
  let π : Manifold.OrientationCover I M → M := VectorBundleOrientationCover.proj
  have hπ := Manifold.OrientationCover.contMDiff_proj (I := I) (M := M) (n := ∞)
  have hπp := Manifold.OrientationCover.isProperMap_proj I M
  obtain ⟨V', hV', hV'K⟩ := exists_finiteDimensional_mk_mem_of_orientation
    (Manifold.OrientationCover.canonicalOrientation.reindex (finCongr hk))
    (hπp.isCompact_preimage hK)
  let p := map π hπ hπp l
  have hp : Function.Injective p :=
    Manifold.OrientationCover.compactlySupportedDeRhamCohomology_map_proj_injective l
  refine ⟨V'.comap p, Module.Finite.of_injective (p.restrict fun _ h ↦ h) fun x y hxy ↦
    Subtype.ext (hp (congrArg Subtype.val hxy)), fun φ hφ ↦ ?_⟩
  rw [Submodule.mem_comap, map_mk]
  refine hV'K _ ?_
  rw [compactlySupportedClosedForms.coe_coe_mpullback]
  exact (RoughForm.tsupport_mpullback_subset_preimage hπ.continuous _).trans (preimage_mono hφ)

variable (I) in
/-- The subspace of `H^l_c(M)` spanned by the classes of the compactly supported closed `l`-forms
supported in `K`. For a compact exhaustion `K n` of `M`, these subspaces form an exhaustive
increasing filtration of `H^l_c(M)` by finite-dimensional subspaces. -/
def spanSupportedIn (l : ℕ) (K : Set M) :
    Submodule ℝ (compactlySupportedDeRhamCohomology I M l) :=
  Submodule.span ℝ (mk I l '' {φ | _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ.val.val ⊆ K})

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] in
/-- `spanSupportedIn I l K` is the span of the classes of the compactly supported closed `l`-forms
supported in `K`. -/
theorem spanSupportedIn_def (K : Set M) :
    spanSupportedIn I l K = Submodule.span ℝ
      (mk I l '' {φ | _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ.val.val ⊆ K}) :=
  (rfl)

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] in
/-- **Universal property of `spanSupportedIn`.** A subspace of `H^l_c(M)` contains
`spanSupportedIn I l K` exactly when it contains the class of every compactly supported closed
`l`-form supported in `K`. -/
theorem spanSupportedIn_le_iff {K : Set M}
    {V : Submodule ℝ (compactlySupportedDeRhamCohomology I M l)} :
    spanSupportedIn I l K ≤ V ↔ ∀ φ : compactlySupportedClosedForms I M l,
      _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ.val.val ⊆ K → mk I l φ ∈ V := by
  rw [spanSupportedIn_def, Submodule.span_le, image_subset_iff]
  exact Iff.rfl

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] in
/-- The class of a compactly supported closed form supported in `K` lies in
`spanSupportedIn I l K`. -/
theorem mk_mem_spanSupportedIn {K : Set M} {φ : compactlySupportedClosedForms I M l}
    (hφ : _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ.val.val ⊆ K) :
    mk I l φ ∈ spanSupportedIn I l K :=
  Submodule.subset_span ⟨φ, hφ, rfl⟩

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] in
/-- The span of the classes supported in `K` grows with `K`. -/
theorem spanSupportedIn_mono : Monotone (spanSupportedIn I l : Set M → _) := fun _ _ hKK' ↦
  Submodule.span_mono (image_mono fun _ hφ ↦ hφ.trans hKK')

/-- **The classes supported in a compact set span a finite-dimensional subspace.** On a boundaryless
Hausdorff manifold, orientable or not, the classes in `H^l_c(M)` of the compactly supported closed
`l`-forms supported in a compact set `K` span a finite-dimensional subspace, although `H^l_c(M)`
itself need not be finite-dimensional. -/
theorem finiteDimensional_spanSupportedIn {K : Set M} (hK : IsCompact K) :
    FiniteDimensional ℝ (spanSupportedIn I l K) := by
  obtain ⟨V, hV, hVK⟩ := exists_finiteDimensional_mk_mem (I := I) hK l
  exact Submodule.finiteDimensional_of_le (spanSupportedIn_le_iff.2 hVK)

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] in
/-- Every class of `H^l_c(M)` is supported in some member of a compact exhaustion. -/
theorem iSup_spanSupportedIn (K : CompactExhaustion M) :
    ⨆ n, spanSupportedIn I l (K n) = ⊤ := top_unique fun c _ ↦ by
  obtain ⟨φ, rfl⟩ := mk_surjective I l c
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact
    ((mem_compactlySupportedForms I).1 ((mem_compactlySupportedClosedForms I).1 φ.property).1)
  exact Submodule.mem_iSup_of_mem n (mk_mem_spanSupportedIn hn)

variable (I M) in
/-- **Compactly supported cohomology has countable dimension.** On a boundaryless Hausdorff
`σ`-compact manifold, orientable or not, `H^l_c(M)` is the union of the finite-dimensional subspaces
of the classes supported in the members of a compact exhaustion. -/
theorem rank_le_aleph0 [SigmaCompactSpace M] (l : ℕ) :
    Module.rank ℝ (compactlySupportedDeRhamCohomology I M l) ≤ Cardinal.aleph0 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  choose S hS using fun n ↦
    Module.Finite.iff_fg.1 (finiteDimensional_spanSupportedIn (I := I) (l := l) (K.isCompact n))
  -- The union of finite spanning sets of the `spanSupportedIn I l (K n)` is countable and spans
  -- `H^l_c(M)`.
  have htop : Submodule.span ℝ (⋃ n, (S n : Set (compactlySupportedDeRhamCohomology I M l))) =
      ⊤ := by
    rw [Submodule.span_iUnion, ← iSup_spanSupportedIn K]
    exact iSup_congr hS
  rw [← rank_top, ← htop]
  exact (rank_span_le _).trans
    (Cardinal.mk_le_aleph0_iff.2 (countable_iUnion fun n ↦ (S n).countable_toSet).to_subtype)

end compactlySupportedDeRhamCohomology

end TauCeti
