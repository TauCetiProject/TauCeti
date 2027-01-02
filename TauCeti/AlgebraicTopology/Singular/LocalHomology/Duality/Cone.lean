/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cone
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
public import TauCeti.Topology.Compactification.OnePoint.Compacts
public import TauCeti.Topology.Sheaves.KSheaf.OpenCoverCech.OnePoint
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Cech

/-!
# Closed-subset duality relative to a submanifold of the boundary

Let `M` be a topological `n`-manifold with boundary, `N ⊆ ∂M` a codimension-zero submanifold of
the boundary, with or without boundary itself, with inclusion `j`, and `Z ⊆ M` a closed set, compact
or not. This file proves the duality of Pardon's Lemma A.6.4,

`H^q[C_(n - 1 - •)(N, N ∖ Z) ⟶ C_(n - •)(M, M ∖ Z)] ≅ H^q_c(Z; 𝓗|_Z)`,

between the cohomology of the cone of local chains (`TauCeti.localChainCone`) and Čech cohomology
with compact supports of `Z`
(`TauCeti.homologyLocalChainConeIsoCompactSupportCechCohomology`). The coefficients `𝓗` are the
K-sheaf `K ↦ H^0[C_(n - 1 - •)(N, N ∖ K) ⟶ C_(n - •)(M, M ∖ K)]` on `M`. The case `N = ∅` is the
duality for local homology of `M` along `Z`
(`TauCeti.localHomologyIsoCompactSupportCechCohomology`).

The proof is the same: along the traces `K ∩ Z` of the compact subsets of the one-point
compactification `Z⁺`, the cones form a homotopy K-sheaf on `Z⁺`; it is pure, so its cohomology on
`Z⁺` is Čech cohomology of its cohomology sheaf in degree `0` (Pardon, Proposition A.5.4); and this
sheaf vanishes at `∞`, so that its Čech cohomology is that of `Z` with compact supports. Purity
holds since the local homology of `M` at its points is concentrated in degree `n` and that of `N` in
degree `n - 1`. Only the injectivity of `j : N → M` is used, not that its image lies in `∂M`.

That `N` lies in `∂M` determines the coefficients. The stalks of `𝓗` are

* `Hₙ(M, M ∖ x)` at an interior point `x` of `M`, or more generally at `x ∉ N`
  (`TauCeti.isIso_localHomologyToCone_of_disjoint`);
* `Hₙ₋₁(N, N ∖ x)` at a point `x ∈ N` of `∂M`
  (`TauCeti.isIso_coneToLocalHomology_singleton_of_mem_source_halfSpace_of_eq_zero`);
* zero at the points of `∂M ∖ N`
  (`TauCeti.acyclic_localChainCone_singleton_of_mem_source_halfSpace_of_eq_zero_of_notMem_range`)
  and of `∂N` (`TauCeti.acyclic_localChainCone_singleton_apply_of_mem_source_halfSpace_of_eq_zero`).

These are the stalks of the extension by zero of the orientation sheaf of `M` from the open subset
`(M ∖ ∂M) ∪ (N ∖ ∂N)`, the coefficients in Pardon's statement; the identification of `𝓗` with
that sheaf is not proved here.

## Main definitions

* `TauCeti.homologyLocalChainConeIsoCompactSupportCechCohomology`: the duality isomorphism, for
  any `j`, `Z` and `n` for which the cones of local chains along `Z` are pure.

## Main results

* `TauCeti.isHomotopyKSheaf_localChainConeKPresheaf_coe`,
  `TauCeti.isHomotopyKSheaf_localChainConeKPresheaf_onePointPreimage`: cones of local chains form a
  homotopy K-sheaf on `M` and, along `Z`, on `Z⁺`.
* `TauCeti.isPure_localChainConeKPresheaf_coe`,
  `TauCeti.isPure_localChainConeKPresheaf_coe_halfSpace`: on a manifold with boundary it is pure on
  `M`, relative to a submanifold `N` without or with boundary.
* `TauCeti.isPure_localChainConeKPresheaf_onePointPreimage`,
  `TauCeti.isPure_localChainConeKPresheaf_onePointPreimage_halfSpace`: likewise on `Z⁺`, the
  hypothesis of the duality.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A: Definition A.5.1,
  Proposition A.5.4, Lemmas A.6.3 and A.6.4.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TopologicalSpace HomologicalComplex Module

universe w v u

namespace TauCeti

variable {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] (j : C(N, M)) {Z : Set M}

/-! ### Cones of local chains form homotopy K-sheaves -/

section HomotopyKSheaf

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  [HasFilteredColimitsOfSize.{w, w} A] [AB5OfSize.{w, w} A] (R : A) [T2Space M]

/-- For a continuous map `j : N → M` to a locally compact Hausdorff space, the cones of local
chains `K ↦ [C_(p - 1 - •)(N, N ∖ j⁻¹K) ⟶ C_(p - •)(M, M ∖ K)]` along the compact subsets `K` of
`M` form a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_localChainConeKPresheaf_coe [WeaklyLocallyCompactSpace M] (p : ℤ) :
    (localChainConeKPresheaf R j (Compacts.coeOrderHom (TopCat.of M)) p).IsHomotopyKSheaf :=
  isHomotopyKSheaf_localChainConeKPresheaf R j _ p rfl (fun _ _ ↦ subset_rfl)
    (fun _ _ ↦ subset_rfl) (fun K ↦ K.isCompact.isClosed) fun K _ hT hTK ↦
      let ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT.isClosed hTK.symm
      ⟨L, hL, hLT.symm⟩

/-- For a continuous map `j : N → M` to a Hausdorff space and a closed, locally compact set
`Z ⊆ M`, the cones of local chains
`K ↦ [C_(p - 1 - •)(N, N ∖ j⁻¹(K ∩ Z)) ⟶ C_(p - •)(M, M ∖ (K ∩ Z))]` along the compact subsets
`K` of the one-point compactification `Z⁺` form a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_localChainConeKPresheaf_onePointPreimage [WeaklyLocallyCompactSpace Z]
    (hZ : IsClosed Z) (p : ℤ) :
    (localChainConeKPresheaf R j (X := TopCat.of (OnePoint Z)) (onePointPreimage Z)
      p).IsHomotopyKSheaf :=
  isHomotopyKSheaf_localChainConeKPresheaf R j _ p onePointPreimage_bot
    (fun K L ↦ (onePointPreimage_sup K L).subset) (fun K L ↦ (onePointPreimage_inf K L).superset)
    (isClosed_onePointPreimage hZ) fun K _ hT hTK ↦
      exists_mem_compactNhds_disjoint_onePointPreimage hZ K hT hTK

end HomotopyKSheaf

/-! ### Purity -/

section Pure

variable {Λ : Type*} [Ring Λ] (P : ModuleCat.{w} Λ) [T2Space M] [WeaklyLocallyCompactSpace M]
  [T2Space N] [WeaklyLocallyCompactSpace N] {n m m' : ℕ}

/-- **Purity of the cones of local chains along the compact subsets of `M`.** Let `j : N → M` be a
continuous map of locally compact Hausdorff spaces such that `Hₖ(M, M ∖ {x})` vanishes for `k ≠ n`
and `Hₗ(N, N ∖ j⁻¹{x})` vanishes for `l ≠ n - 1`, at every point `x` of `M`, and such that the local
homology of `M` and of `N` along compact sets vanishes above some degree. Then the cones
`K ↦ [C_(n - 1 - •)(N, N ∖ j⁻¹K) ⟶ C_(n - •)(M, M ∖ K)]` form a pure homotopy K-sheaf on `M`. -/
theorem isPure_localChainConeKPresheaf_coe_of_isZero
    (hM : ∀ (x : M) {k : ℕ}, k ≠ n → IsZero (localHomology P {x} k))
    (hN : ∀ (x : M) {l : ℕ}, l + 1 ≠ n → IsZero (localHomology P (j ⁻¹' {x}) l))
    (hKM : ∀ K : Set M, IsCompact K → ∀ k, m < k → IsZero (localHomology P K k))
    (hKN : ∀ K : Set N, IsCompact K → ∀ l, m' < l → IsZero (localHomology P K l)) :
    (localChainConeKPresheaf P j (Compacts.coeOrderHom (TopCat.of M)) n).IsPure :=
  isPure_localChainConeKPresheaf_of_isZero j _ P
    (isHomotopyKSheaf_localChainConeKPresheaf_coe j P n) (fun K ↦ K.isCompact.isClosed)
    hM hN hKM hKN

/-- **Purity of the cones of local chains along a closed set.** Let `j : N → M` be a continuous map
of locally compact Hausdorff spaces and `Z ⊆ M` a closed set, such that `Hₖ(M, M ∖ {x})` vanishes
for `k ≠ n` and `Hₗ(N, N ∖ j⁻¹{x})` vanishes for `l ≠ n - 1`, at every point `x` of `Z`, and such
that the local homology of `M` and of `N` along compact sets vanishes above some degree. Then the
cones `K ↦ [C_(n - 1 - •)(N, N ∖ j⁻¹(K ∩ Z)) ⟶ C_(n - •)(M, M ∖ (K ∩ Z))]` form a pure homotopy
K-sheaf on the one-point compactification `Z⁺`. -/
theorem isPure_localChainConeKPresheaf_onePointPreimage_of_isZero [WeaklyLocallyCompactSpace Z]
    (hZ : IsClosed Z)
    (hM : ∀ x ∈ Z, ∀ {k : ℕ}, k ≠ n → IsZero (localHomology P {x} k))
    (hN : ∀ x ∈ Z, ∀ {l : ℕ}, l + 1 ≠ n → IsZero (localHomology P (j ⁻¹' {x}) l))
    (hKM : ∀ K : Set M, IsCompact K → ∀ k, m < k → IsZero (localHomology P K k))
    (hKN : ∀ K : Set N, IsCompact K → ∀ l, m' < l → IsZero (localHomology P K l)) :
    (localChainConeKPresheaf P j (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n).IsPure := by
  refine isPure_localChainConeKPresheaf_of_isZero j _ P
    (isHomotopyKSheaf_localChainConeKPresheaf_onePointPreimage j P hZ n)
    (isClosed_onePointPreimage hZ) (fun x k hk ↦ ?_) (fun x l hl ↦ ?_) hKM hKN
  · induction x using OnePoint.rec with
    | infty => exact onePointPreimage_singleton_infty (Z := Z) ▸ isZero_localHomology_empty P k
    | coe z => exact onePointPreimage_singleton_coe z ▸ hM z z.property hk
  · induction x using OnePoint.rec with
    | infty => exact onePointPreimage_singleton_infty (Z := Z) ▸ isZero_localHomology_empty P l
    | coe z => exact onePointPreimage_singleton_coe z ▸ hN z z.property hl

end Pure

/-! ### Manifolds with boundary -/

section Manifold

variable {Λ : Type w} [Ring Λ] (P : ModuleCat.{w} Λ)

variable {j} in
/-- If the local homology of `N` at every point vanishes in degree `l`, so does that along the
preimage of a point under an injective map, which is a point or empty. -/
private lemma isZero_localHomology_preimage_singleton (hj : Function.Injective j) {l : ℕ}
    (h : ∀ y : N, IsZero (localHomology P {y} l)) (x : M) :
    IsZero (localHomology P (j ⁻¹' {x}) l) := by
  obtain h' | ⟨y, h'⟩ := (subsingleton_singleton.preimage hj).eq_empty_or_singleton (s := j ⁻¹' {x})
  · exact h' ▸ isZero_localHomology_empty P l
  · exact h' ▸ h y

variable {E E' : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {f : StrongDual ℝ E}
  {f' : StrongDual ℝ E'} [T2Space M] {n : ℕ} [ChartedSpace ↥{x : E | 0 ≤ f x} M]

/-- On an `n`-manifold with boundary, the local homology at a point vanishes outside degree `n`. -/
private lemma isZero_localHomology_singleton_of_chartedSpace_halfSpace (hf : f ≠ 0)
    (hn : finrank ℝ E = n) (x : M) {k : ℕ} (hk : k ≠ n) : IsZero (localHomology P {x} k) :=
  isZero_localHomology_singleton_of_mem_source_halfSpace P _ hf hn (mem_chart_source _ x) hk

omit [T2Space M] in
variable {j} in
/-- On an `(n - 1)`-manifold `N` charted on `E'`, the local homology along the preimage of a point
under an injective map vanishes outside degree `n - 1`. -/
private lemma isZero_localHomology_preimage_singleton_of_chartedSpace [T2Space N]
    [ChartedSpace E' N] (hj : Function.Injective j) (hn' : finrank ℝ E' + 1 = n) (x : M) {l : ℕ}
    (hl : l + 1 ≠ n) :
    IsZero (localHomology P (j ⁻¹' {x}) l) :=
  isZero_localHomology_preimage_singleton P hj
    (fun y ↦ isZero_singularHomology_complSingleton_of_ne P (chartAt E' y)
      (mem_chart_source E' y) rfl (by omega)) x

omit [T2Space M] in
variable {j} in
/-- On an `(n - 1)`-manifold `N` with boundary, charted on a half-space of `E'`, the local homology
along the preimage of a point under an injective map vanishes outside degree `n - 1`. -/
private lemma isZero_localHomology_preimage_singleton_of_chartedSpace_halfSpace [T2Space N]
    [ChartedSpace ↥{x : E' | 0 ≤ f' x} N] (hj : Function.Injective j) (hf' : f' ≠ 0)
    (hn' : finrank ℝ E' + 1 = n) (x : M) {l : ℕ} (hl : l + 1 ≠ n) :
    IsZero (localHomology P (j ⁻¹' {x}) l) :=
  isZero_localHomology_preimage_singleton P hj
    (fun y ↦ isZero_localHomology_singleton_of_mem_source_halfSpace P _ hf' rfl
      (mem_chart_source _ y) (by omega)) x

variable {j} in
/-- **Purity on a manifold with boundary, relative to a submanifold without boundary.** Let `M` be
an `n`-manifold with boundary, charted on the half-space `{x | 0 ≤ f x}` of a real normed space `E`
of dimension `n` with `f ≠ 0`, let `N` be an `(n - 1)`-manifold, charted on a real normed space
`E'`, and let `j : N → M` be continuous and injective, for instance the inclusion of `∂M`. Then the
cones `K ↦ [C_(n - 1 - •)(N, N ∖ j⁻¹K) ⟶ C_(n - •)(M, M ∖ K)]` along the compact subsets `K` of `M`
form a pure homotopy K-sheaf. -/
theorem isPure_localChainConeKPresheaf_coe [ChartedSpace E' N] (hj : Function.Injective j)
    (hf : f ≠ 0) (hn : finrank ℝ E = n) (hn' : finrank ℝ E' + 1 = n) :
    (localChainConeKPresheaf P j (Compacts.coeOrderHom (TopCat.of M)) n).IsPure :=
  have := T2Space.of_injective_continuous hj j.continuous
  have := ChartedSpace.locallyCompactSpace ↥{x : E | 0 ≤ f x} M
  have := ChartedSpace.locallyCompactSpace E' N
  isPure_localChainConeKPresheaf_coe_of_isZero j P
    (isZero_localHomology_singleton_of_chartedSpace_halfSpace P hf hn)
    (isZero_localHomology_preimage_singleton_of_chartedSpace P hj hn')
    (fun _ hK _ hk ↦ isZero_localHomology_of_isCompact_halfSpace P hf hn hK hk)
    fun _ hK _ hl ↦ isZero_localHomology_of_isCompact P (rfl : finrank ℝ E' = _) hK hl

variable {j} in
/-- **Purity on a manifold with boundary, relative to a submanifold with boundary.** Let `M` be an
`n`-manifold with boundary, charted on the half-space `{x | 0 ≤ f x}` of a real normed space `E` of
dimension `n` with `f ≠ 0`, let `N` be an `(n - 1)`-manifold with boundary, charted on a half-space
`{x | 0 ≤ f' x}` of `E'` with `f' ≠ 0`, and let `j : N → M` be continuous and injective, for
instance the inclusion of a codimension-zero submanifold of `∂M`. Then the cones
`K ↦ [C_(n - 1 - •)(N, N ∖ j⁻¹K) ⟶ C_(n - •)(M, M ∖ K)]` along the compact subsets `K` of `M` form a
pure homotopy K-sheaf. -/
theorem isPure_localChainConeKPresheaf_coe_halfSpace [ChartedSpace ↥{x : E' | 0 ≤ f' x} N]
    (hj : Function.Injective j) (hf : f ≠ 0) (hf' : f' ≠ 0) (hn : finrank ℝ E = n)
    (hn' : finrank ℝ E' + 1 = n) :
    (localChainConeKPresheaf P j (Compacts.coeOrderHom (TopCat.of M)) n).IsPure :=
  have := T2Space.of_injective_continuous hj j.continuous
  have := ChartedSpace.locallyCompactSpace ↥{x : E | 0 ≤ f x} M
  have := ChartedSpace.locallyCompactSpace ↥{x : E' | 0 ≤ f' x} N
  isPure_localChainConeKPresheaf_coe_of_isZero j P
    (isZero_localHomology_singleton_of_chartedSpace_halfSpace P hf hn)
    (isZero_localHomology_preimage_singleton_of_chartedSpace_halfSpace P hj hf' hn')
    (fun _ hK _ hk ↦ isZero_localHomology_of_isCompact_halfSpace P hf hn hK hk)
    fun _ hK _ hl ↦ isZero_localHomology_of_isCompact_halfSpace P hf' rfl hK hl

variable {j} in
/-- **Purity along a closed subset of a manifold with boundary, relative to a submanifold without
boundary.** For `j : N → M` as in `TauCeti.isPure_localChainConeKPresheaf_coe` and a closed set
`Z ⊆ M`, the cones `K ↦ [C_(n - 1 - •)(N, N ∖ j⁻¹(K ∩ Z)) ⟶ C_(n - •)(M, M ∖ (K ∩ Z))]` along the
compact subsets `K` of the one-point compactification `Z⁺` form a pure homotopy K-sheaf. -/
theorem isPure_localChainConeKPresheaf_onePointPreimage [WeaklyLocallyCompactSpace Z]
    [ChartedSpace E' N] (hZ : IsClosed Z) (hj : Function.Injective j) (hf : f ≠ 0)
    (hn : finrank ℝ E = n) (hn' : finrank ℝ E' + 1 = n) :
    (localChainConeKPresheaf P j (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n).IsPure :=
  have := T2Space.of_injective_continuous hj j.continuous
  have := ChartedSpace.locallyCompactSpace ↥{x : E | 0 ≤ f x} M
  have := ChartedSpace.locallyCompactSpace E' N
  isPure_localChainConeKPresheaf_onePointPreimage_of_isZero j P hZ
    (fun x _ ↦ isZero_localHomology_singleton_of_chartedSpace_halfSpace P hf hn x)
    (fun x _ ↦ isZero_localHomology_preimage_singleton_of_chartedSpace P hj hn' x)
    (fun _ hK _ hk ↦ isZero_localHomology_of_isCompact_halfSpace P hf hn hK hk)
    fun _ hK _ hl ↦ isZero_localHomology_of_isCompact P (rfl : finrank ℝ E' = _) hK hl

variable {j} in
/-- **Purity along a closed subset of a manifold with boundary, relative to a submanifold with
boundary.** For `j : N → M` as in `TauCeti.isPure_localChainConeKPresheaf_coe_halfSpace` and a
closed set `Z ⊆ M`, the cones
`K ↦ [C_(n - 1 - •)(N, N ∖ j⁻¹(K ∩ Z)) ⟶ C_(n - •)(M, M ∖ (K ∩ Z))]` along the compact subsets `K`
of the one-point compactification `Z⁺` form a pure homotopy K-sheaf. -/
theorem isPure_localChainConeKPresheaf_onePointPreimage_halfSpace [WeaklyLocallyCompactSpace Z]
    [ChartedSpace ↥{x : E' | 0 ≤ f' x} N] (hZ : IsClosed Z) (hj : Function.Injective j)
    (hf : f ≠ 0) (hf' : f' ≠ 0) (hn : finrank ℝ E = n) (hn' : finrank ℝ E' + 1 = n) :
    (localChainConeKPresheaf P j (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n).IsPure :=
  have := T2Space.of_injective_continuous hj j.continuous
  have := ChartedSpace.locallyCompactSpace ↥{x : E | 0 ≤ f x} M
  have := ChartedSpace.locallyCompactSpace ↥{x : E' | 0 ≤ f' x} N
  isPure_localChainConeKPresheaf_onePointPreimage_of_isZero j P hZ
    (fun x _ ↦ isZero_localHomology_singleton_of_chartedSpace_halfSpace P hf hn x)
    (fun x _ ↦ isZero_localHomology_preimage_singleton_of_chartedSpace_halfSpace P hj hf' hn' x)
    (fun _ hK _ hk ↦ isZero_localHomology_of_isCompact_halfSpace P hf hn hK hk)
    fun _ hK _ hl ↦ isZero_localHomology_of_isCompact_halfSpace P hf' rfl hK hl

end Manifold

/-! ### Stalks at boundary points -/

section Stalk

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {E E' : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {f : StrongDual ℝ E} {f' : StrongDual ℝ E'} [T2Space M]
  (φ : OpenPartialHomeomorph M ↥{x : E | 0 ≤ f x})

/-- At a boundary point `x` of `M`, the cohomology of the cone of local chains is the local homology
of `N` along the preimage of `x`. -/
theorem isIso_coneToLocalHomology_singleton_of_mem_source_halfSpace_of_eq_zero (hf : f ≠ 0)
    {x : M} (hx : x ∈ φ.source) (hfx : f (φ x) = 0) {p i : ℤ} {l : ℕ} (hl : p - l = i + 1) :
    IsIso (coneToLocalHomology R j {x} p hl) :=
  isIso_coneToLocalHomology R j hl
    (isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero R φ hf hx hfx (l + 1))
    (isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero R φ hf hx hfx l)

/-- The cone of local chains at a boundary point of `M` outside the image of `N` is acyclic. -/
theorem acyclic_localChainCone_singleton_of_mem_source_halfSpace_of_eq_zero_of_notMem_range
    (hf : f ≠ 0) {x : M}
    (hx : x ∈ φ.source) (hfx : f (φ x) = 0) (hxj : x ∉ range j) (p : ℤ) :
    (localChainCone R j {x} p).Acyclic := fun _ ↦ by
  have h : j ⁻¹' {x} = ∅ := preimage_singleton_eq_empty.2 hxj
  exact exactAt_localChainCone R j
    (fun k _ ↦ isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero R φ hf hx hfx k)
    fun l _ ↦ h ▸ isZero_localHomology_empty R l

variable {j} in
/-- The cone of local chains at the image in `∂M` of a boundary point of `N` is acyclic, for an
injective map `j : N → M`. -/
theorem acyclic_localChainCone_singleton_apply_of_mem_source_halfSpace_of_eq_zero
    (hj : Function.Injective j) (hf : f ≠ 0) (hf' : f' ≠ 0)
    (ψ : OpenPartialHomeomorph N ↥{x : E' | 0 ≤ f' x}) {y : N}
    (hx : j y ∈ φ.source) (hfx : f (φ (j y)) = 0) (hy : y ∈ ψ.source) (hfy : f' (ψ y) = 0)
    (p : ℤ) : (localChainCone R j {j y} p).Acyclic := fun _ ↦ by
  have := T2Space.of_injective_continuous hj j.continuous
  have h : j ⁻¹' {j y} = {y} := by rw [← image_singleton, hj.preimage_image]
  exact exactAt_localChainCone R j
    (fun k _ ↦ isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero R φ hf hx hfx k)
    fun l _ ↦ h ▸ isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero R ψ hf' hy hfy l

end Stalk

/-! ### Duality -/

section Duality

variable {Λ : Type w} [Ring Λ] (P : ModuleCat.{w} Λ)

/-- The cones of local chains on `Z⁺`, along the traces `K ∩ Z`, and on `M` have the same pullback
to `Z`. -/
private lemma pullback_onePointCoe_localChainConeKPresheaf (Z : Set M) (p : ℤ) :
    (TopCat.KPresheaf.pullback (onePointCoe Z)).obj
        (localChainConeKPresheaf P j (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) p) =
      (TopCat.KPresheaf.pullback (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
        TopCat.of Z ⟶ TopCat.of M)).obj
          (localChainConeKPresheaf P j (Compacts.coeOrderHom _) p) := by
  rw [pullback_localChainConeKPresheaf, pullback_localChainConeKPresheaf]
  congr 1
  ext K : 2
  exact onePointPreimage_map_coe K

/-- The pullback to `Z` of the K-presheaf `K ↦ H^0` of the cones of local chains along the traces
`K ∩ Z` on `Z⁺` is the pullback to `Z` of the K-presheaf
`𝓗 : K ↦ H^0[C_(n - 1 - •)(N, N ∖ j⁻¹K) ⟶ C_(n - •)(M, M ∖ K)]` on `M`. -/
private def pullbackOnePointCoeConeHomologyIso (Z : Set M) (n : ℕ) :
    (TopCat.KPresheaf.pullback (onePointCoe Z)).obj
        (localChainConeKPresheaf P j (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n ⋙
          homologyFunctor _ _ 0) ≅
      (TopCat.KPresheaf.pullback (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
        TopCat.of Z ⟶ TopCat.of M)).obj
          (localChainConeKPresheaf P j (Compacts.coeOrderHom (TopCat.of M)) n ⋙
            homologyFunctor _ _ 0) :=
  -- the pullback of a composite with `H⁰` is by definition the composite of the pullback with `H⁰`
  eqToIso (congrArg (· ⋙ homologyFunctor _ _ 0)
    (pullback_onePointCoe_localChainConeKPresheaf j P Z n))

/-- **Closed-subset duality relative to a submanifold of the boundary** (Pardon, Lemma A.6.4). Let
`j : N → M` be a continuous map and `Z ⊆ M` a locally compact Hausdorff subset such that the cones
of local chains `K ↦ [C_(n - 1 - •)(N, N ∖ j⁻¹(K ∩ Z)) ⟶ C_(n - •)(M, M ∖ (K ∩ Z))]` form a pure
homotopy K-sheaf on the one-point compactification `Z⁺`. This holds for `Z` closed in an
`n`-manifold `M` with boundary and `j` the inclusion of a codimension-zero submanifold `N` of `∂M`
(`TauCeti.isPure_localChainConeKPresheaf_onePointPreimage` and
`TauCeti.isPure_localChainConeKPresheaf_onePointPreimage_halfSpace`). Then

`H^q[C_(n - 1 - •)(N, N ∖ j⁻¹Z) ⟶ C_(n - •)(M, M ∖ Z)] ≅ H^q_c(Z; 𝓗|_Z)`,

Čech cohomology with compact supports of `Z` with coefficients in the sheaf of the pullback to `Z`
of the K-presheaf `𝓗 : K ↦ H^0[C_(n - 1 - •)(N, N ∖ j⁻¹K) ⟶ C_(n - •)(M, M ∖ K)]` on `M`. -/
def homologyLocalChainConeIsoCompactSupportCechCohomology [T2Space Z] [WeaklyLocallyCompactSpace Z]
    {n : ℕ} (hF : (localChainConeKPresheaf P j (X := TopCat.of (OnePoint Z)) (onePointPreimage Z)
      n).IsPure) (q : ℕ) :
    (localChainCone P j Z n).homology q ≅
      (Topology.compactSupportCechCohomology (TopCat.of Z) (ModuleCat.{w} Λ) q).obj
        ((TopCat.KPresheaf.pullback (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of Z ⟶ TopCat.of M)).obj
            (localChainConeKPresheaf P j (Compacts.coeOrderHom (TopCat.of M)) n ⋙
              homologyFunctor _ _ 0)).toPresheaf :=
  eqToIso (congrArg (fun S ↦ (localChainCone P j S n).homology q) onePointPreimage_top).symm ≪≫
    hF.homologyIsoCompactCoverCechCohomology q ≪≫
    hF.isKSheaf_homology_zero.compactCoverCechCohomologyIsoCompactSupport
      -- the cone vanishes at the point `∞`, whose trace in `M` is empty
      ((exactAt_iff_isZero_homology _ _).1 (exactAt_localChainCone P j
        (fun k _ ↦ onePointPreimage_singleton_infty (Z := Z) ▸ isZero_localHomology_empty P k)
        (fun l _ ↦ onePointPreimage_singleton_infty (Z := Z) ▸ isZero_localHomology_empty P l)))
      q ≪≫
    (Topology.compactSupportCechCohomology _ _ q).mapIso
      (TopCat.KPresheaf.toPresheafFunctor.mapIso (pullbackOnePointCoeConeHomologyIso j P Z n))

end Duality

end TauCeti
