/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Closed
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Cech

/-!
# Local homology along a closed set as Čech cohomology on its one-point compactification

Let `M` be a locally compact Hausdorff space and `Z ⊆ M` a closed set, compact or not, with
one-point compactification `Z⁺ = Z ∪ {∞}` (`OnePoint Z`). A compact set `K ⊆ Z⁺` meets `Z` in a
closed subset of `M` (`TauCeti.onePointPreimage`), and the relative singular chains

`F(K) = C_(n - •)(M, M ∖ (K ∩ Z))`

form a K-presheaf of cochain complexes on `Z⁺`. Its value on all of `Z⁺` computes the local
homology `H_(n - •)(M, M ∖ Z)` along `Z`, and its value at `∞` is `C(M, M) = 0`.

This file proves that `F` is a homotopy K-sheaf on `Z⁺`
(`TauCeti.isHomotopyKSheaf_localChainKPresheaf_onePointPreimage`, Pardon's Lemma A.6.3 for the
assignment `K ↦ K ∩ Z`), and that it is *pure* (Pardon, Definition A.5.1) when the local homology
of `M` at the points of `Z` is concentrated in degree `n` and the local homology of `M` along
compact sets vanishes above some fixed degree
(`TauCeti.isPure_localChainKPresheaf_onePointPreimage_of_isZero`); the stalk at `∞` is zero, and
the local lower bound on the noncompact sets `K ∩ Z` comes from the vanishing of local homology
along closed sets (`TauCeti.isZero_localHomology_of_isClosed`). This holds on topological
manifolds, with or without boundary (`TauCeti.isPure_localChainKPresheaf_onePointPreimage` and
`TauCeti.isPure_localChainKPresheaf_onePointPreimage_halfSpace`).

Since `Z⁺` is compact, Pardon's purity formula (Proposition A.5.4,
`TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology`) then identifies local homology
along `Z` with the compact-cover Čech cohomology of the K-sheaf `H^0 F` on `Z⁺`, which sends `K` to
`Hₙ(M, M ∖ (K ∩ Z))`:

`H_k(M, M ∖ Z) ≅ H^q_Čech(Z⁺; H^0 F)` for `k + q = n`

(`TauCeti.localHomologyIsoCompactCoverCechCohomology`). On a manifold without boundary `H^0 F`
restricts on `Z` to the orientation sheaf `o_M` of `M`, and on a manifold with boundary to the
orientation sheaf relative to the boundary, `o_(M rel ∂)`, while its stalk at `∞` vanishes, so it is
the extension by zero from `Z` to `Z⁺` of the restriction of the orientation sheaf to `Z`. That
identification, which is not proved here, and the comparison of Čech cohomology of an extension by
zero on `Z⁺` with compactly supported Čech cohomology on `Z` (Pardon, Lemma A.4.7) turn this into
Pardon's duality `H_(n - •)(M, M ∖ Z) ≅ H^•_c(Z; o_(M rel ∂)|_Z)` (Lemma A.6.4).

## Main definitions

* `TauCeti.onePointPreimage`: the trace `K ↦ K ∩ Z` in `M` of the compact subsets of `Z⁺`.
* `TauCeti.localHomologyIsoCompactCoverCechCohomology`: local homology along a closed set is
  compact-cover Čech cohomology on its one-point compactification.

## Main results

* `TauCeti.isHomotopyKSheaf_localChainKPresheaf_onePointPreimage`: local chains along `K ∩ Z`
  form a homotopy K-sheaf on `Z⁺`.
* `TauCeti.isPure_localChainKPresheaf_onePointPreimage_of_isZero`,
  `TauCeti.isPure_localChainKPresheaf_onePointPreimage`,
  `TauCeti.isPure_localChainKPresheaf_onePointPreimage_halfSpace`: it is pure.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A: Lemma A.4.7,
  Definition A.5.1, Proposition A.5.4, Lemmas A.6.3 and A.6.4.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TopologicalSpace HomologicalComplex Module

universe w v u

namespace TauCeti

variable {M : Type w} [TopologicalSpace M]

/-- The trace `K ∩ Z` in `M` of a compact subset `K` of the one-point compactification `Z⁺` of a
subset `Z ⊆ M`: the points of `Z` that lie in `K`. -/
def onePointPreimage (Z : Set M) : Compacts (OnePoint Z) →o Set M where
  toFun K := {x | ∃ h : x ∈ Z, ((⟨x, h⟩ : Z) : OnePoint Z) ∈ K}
  monotone' _ _ h _ := fun ⟨hx, hK⟩ ↦ ⟨hx, h hK⟩

variable {Z : Set M}

@[simp]
lemma mem_onePointPreimage {K : Compacts (OnePoint Z)} {x : M} :
    x ∈ onePointPreimage Z K ↔ ∃ h : x ∈ Z, ((⟨x, h⟩ : Z) : OnePoint Z) ∈ K :=
  Iff.rfl

/-- The trace `K ∩ Z` is the image in `M` of the preimage of `K` in `Z`. -/
lemma onePointPreimage_eq_image (K : Compacts (OnePoint Z)) :
    onePointPreimage Z K = Subtype.val '' (((↑) : Z → OnePoint Z) ⁻¹' (K : Set (OnePoint Z))) := by
  ext; simp

@[simp]
lemma onePointPreimage_bot : onePointPreimage Z ⊥ = ∅ := by
  ext; simp [← SetLike.mem_coe]

@[simp]
lemma onePointPreimage_top : onePointPreimage Z ⊤ = Z := by
  ext; simp [← SetLike.mem_coe]

@[simp]
lemma onePointPreimage_sup (K L : Compacts (OnePoint Z)) :
    onePointPreimage Z (K ⊔ L) = onePointPreimage Z K ∪ onePointPreimage Z L := by
  ext; simp [← SetLike.mem_coe, exists_or]

@[simp]
lemma onePointPreimage_inf [T2Space (OnePoint Z)] (K L : Compacts (OnePoint Z)) :
    onePointPreimage Z (K ⊓ L) = onePointPreimage Z K ∩ onePointPreimage Z L := by
  ext
  simp only [mem_onePointPreimage, ← SetLike.mem_coe, Compacts.coe_inf, mem_inter_iff]
  exact ⟨fun ⟨h, hK, hL⟩ ↦ ⟨⟨h, hK⟩, h, hL⟩, fun ⟨⟨h, hK⟩, _, hL⟩ ↦ ⟨h, hK, hL⟩⟩

@[simp]
lemma onePointPreimage_singleton_coe (z : Z) :
    onePointPreimage Z {(z : OnePoint Z)} = {(z : M)} := by
  ext; simp [← SetLike.mem_coe]

@[simp]
lemma onePointPreimage_singleton_infty :
    onePointPreimage Z {(OnePoint.infty : OnePoint Z)} = ∅ := by
  ext; simp [← SetLike.mem_coe]

/-- The trace `K ∩ Z` of a compact subset of `Z⁺` is closed in `M` when `Z` is. -/
lemma isClosed_onePointPreimage [T2Space (OnePoint Z)] (hZ : IsClosed Z)
    (K : Compacts (OnePoint Z)) : IsClosed (onePointPreimage Z K) :=
  onePointPreimage_eq_image K ▸ hZ.isClosedEmbedding_subtypeVal.isClosedMap _
    (K.isCompact.isClosed.preimage OnePoint.continuous_coe)

section HomotopyKSheaf

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- **Local chains along a closed set form a homotopy K-sheaf on its one-point compactification.**
Let `M` be a Hausdorff space and `Z ⊆ M` a closed, locally compact set, with one-point
compactification `Z⁺`. Then the relative singular chains
`K ↦ C_(p - •)(M, M ∖ (K ∩ Z))` along the compact subsets `K` of `Z⁺` form a homotopy K-sheaf
(Pardon, Lemma A.6.3). -/
theorem isHomotopyKSheaf_localChainKPresheaf_onePointPreimage [T2Space M]
    [WeaklyLocallyCompactSpace Z] (hZ : IsClosed Z) (p : ℤ) :
    (localChainKPresheaf R (X := TopCat.of (OnePoint Z)) (onePointPreimage Z)
      p).IsHomotopyKSheaf := by
  refine isHomotopyKSheaf_localChainKPresheaf R _ p onePointPreimage_bot
    (fun K L ↦ (onePointPreimage_sup K L).subset) (fun K L ↦ (onePointPreimage_inf K L).superset)
    (isClosed_onePointPreimage hZ) fun K T hT hTK ↦ ?_
  -- The points of `Z⁺` coming from `T ∩ Z` form a compact set disjoint from `K`, so some compact
  -- neighbourhood of `K` misses it.
  have hT' : IsCompact (((↑) : Z → OnePoint Z) '' (Subtype.val ⁻¹' T)) :=
    (hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hT).image OnePoint.continuous_coe
  obtain ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT'.isClosed <| by
    rw [Set.disjoint_left]
    rintro _ hzK ⟨z, hzT, rfl⟩
    exact Set.disjoint_left.1 hTK hzT (mem_onePointPreimage.2 ⟨z.property, hzK⟩)
  refine ⟨L, hL, Set.disjoint_left.2 fun x hxT hxL ↦ ?_⟩
  obtain ⟨hxZ, hxL⟩ := mem_onePointPreimage.1 hxL
  exact Set.disjoint_left.1 hLT hxL ⟨⟨x, hxZ⟩, hxT, rfl⟩

end HomotopyKSheaf

section Pure

variable {Λ : Type*} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- **A criterion for the purity of local chains along a closed set.** Let `M` be a locally compact
Hausdorff space, `Z ⊆ M` a closed set, with one-point compactification `Z⁺`, and `n` and `m`
natural numbers. Suppose that the local homology `Hₖ(M, M ∖ {x})` at every point of `Z` vanishes
for `k ≠ n`, and that `Hₖ(M, M ∖ K)` vanishes for every compact `K ⊆ M` and every `k > m`. Then
the relative singular chains `K ↦ C_(n - •)(M, M ∖ (K ∩ Z))` along the compact subsets of `Z⁺` form
a pure homotopy K-sheaf. -/
theorem isPure_localChainKPresheaf_onePointPreimage_of_isZero [T2Space M]
    [WeaklyLocallyCompactSpace M] [WeaklyLocallyCompactSpace Z] (hZ : IsClosed Z) {n m : ℕ}
    (hx : ∀ x ∈ Z, ∀ {k : ℕ}, k ≠ n → IsZero (localHomology N {x} k))
    (hK : ∀ K : Set M, IsCompact K → ∀ k, m < k → IsZero (localHomology N K k)) :
    (localChainKPresheaf N (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n).IsPure where
  toIsHomotopyKSheaf := isHomotopyKSheaf_localChainKPresheaf_onePointPreimage N hZ n
  exactAt_singleton x i hi := (localChainComplex_extend_exactAt_iff N _ _ _).2 fun k hk ↦ by
    induction x using OnePoint.rec with
    | infty =>
      rw [onePointPreimage_singleton_infty]
      exact isZero_localHomology_empty N k
    | coe z =>
      rw [onePointPreimage_singleton_coe]
      exact hx z z.property fun h ↦ hi (by omega)
  locallyBoundedBelow := TopCat.KPresheaf.locallyBoundedBelow_iff.2 fun _ ↦
    -- the traces `K ∩ Z` are closed, and local homology along closed sets vanishes above `m + 1`
    ⟨univ, Filter.univ_mem, (n : ℤ) - m - 2, fun K _ i hi ↦
      (localChainComplex_extend_exactAt_iff N _ _ _).2 fun k hk ↦
        isZero_localHomology_of_isClosed N hK (isClosed_onePointPreimage hZ K) (by omega)⟩

end Pure

section Manifold

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  [T2Space M]

/-- **Local chains along a closed subset of a manifold are pure on its one-point
compactification.** Let `M` be a Hausdorff space modelled on a real normed space `E` of dimension
`n`, and `Z ⊆ M` a closed set, with one-point compactification `Z⁺`. Then the
relative singular chains `K ↦ C_(n - •)(M, M ∖ (K ∩ Z))` along the compact subsets of `Z⁺` form a
pure homotopy K-sheaf. -/
theorem isPure_localChainKPresheaf_onePointPreimage [ChartedSpace E M]
    [WeaklyLocallyCompactSpace Z] (hZ : IsClosed Z) (hn : finrank ℝ E = n) :
    (localChainKPresheaf N (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n).IsPure :=
  have := ChartedSpace.locallyCompactSpace E M
  isPure_localChainKPresheaf_onePointPreimage_of_isZero N hZ (m := n)
    (fun x _ _ hk ↦ isZero_singularHomology_complSingleton_of_ne N (chartAt E x)
      (mem_chart_source E x) hn hk)
    fun _ hK _ hk ↦ isZero_localHomology_of_isCompact N hn hK hk

variable {f : StrongDual ℝ E}

/-- **Local chains along a closed subset of a manifold with boundary are pure on its one-point
compactification.** Let `f ≠ 0` be a continuous linear functional on a real normed space `E` of
dimension `n`, let `M` be a Hausdorff space charted on the half-space `{x | 0 ≤ f x}`, and let
`Z ⊆ M` be a closed set, with one-point compactification `Z⁺`. Then the relative
singular chains `K ↦ C_(n - •)(M, M ∖ (K ∩ Z))` along the compact subsets of `Z⁺` form a pure
homotopy K-sheaf. -/
theorem isPure_localChainKPresheaf_onePointPreimage_halfSpace
    [ChartedSpace ↥{x : E | 0 ≤ f x} M] [WeaklyLocallyCompactSpace Z] (hZ : IsClosed Z)
    (hf : f ≠ 0) (hn : finrank ℝ E = n) :
    (localChainKPresheaf N (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n).IsPure :=
  have := ChartedSpace.locallyCompactSpace ↥{x : E | 0 ≤ f x} M
  isPure_localChainKPresheaf_onePointPreimage_of_isZero N hZ (m := n)
    (fun x _ _ hk ↦ isZero_localHomology_singleton_of_mem_source_halfSpace N _ hf hn
      (mem_chart_source _ x) hk)
    fun _ hK _ hk ↦ isZero_localHomology_of_isCompact_halfSpace N hf hn hK hk

end Manifold

section Duality

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- **Local homology along a closed set is Čech cohomology on its one-point compactification.**
Let `M` be a locally compact Hausdorff space, `Z ⊆ M` a closed set, with one-point
compactification `Z⁺`, and `n`, `m` natural numbers such that the local homology
`Hₖ(M, M ∖ {x})` at every point of `Z` vanishes for `k ≠ n` and `Hₖ(M, M ∖ K)` vanishes for every
compact `K ⊆ M` and every `k > m`, as on a topological `n`-manifold with or without boundary
(with `m = n`). Then for `k + q = n` the local homology `Hₖ(M, M ∖ Z)` is the degree `q`
compact-cover Čech cohomology on `Z⁺` of the K-sheaf `K ↦ H^0(C_(n - •)(M, M ∖ (K ∩ Z)))`, that is
`K ↦ Hₙ(M, M ∖ (K ∩ Z))`. -/
def localHomologyIsoCompactCoverCechCohomology [T2Space M] [WeaklyLocallyCompactSpace M]
    [WeaklyLocallyCompactSpace Z] (hZ : IsClosed Z) {n m : ℕ}
    (hx : ∀ x ∈ Z, ∀ {k : ℕ}, k ≠ n → IsZero (localHomology N {x} k))
    (hK : ∀ K : Set M, IsCompact K → ∀ k, m < k → IsZero (localHomology N K k))
    {k q : ℕ} (h : k + q = n) :
    localHomology N Z k ≅
      (Topology.compactCoverCechCohomology (TopCat.of (OnePoint Z)) (ModuleCat.{w} Λ) q).obj
        (localChainKPresheaf N (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n ⋙
          homologyFunctor _ _ 0) :=
  eqToIso (congrArg (localHomology N · k) onePointPreimage_top).symm ≪≫
    ((localChainComplex N (onePointPreimage Z ⊤)).extendHomologyIso
      (ComplexShape.embeddingUpIntLE n) (j := k) (j' := q) (by omega : (n : ℤ) - k = q)).symm ≪≫
    (isPure_localChainKPresheaf_onePointPreimage_of_isZero N hZ hx hK
      ).homologyIsoCompactCoverCechCohomology q

end Duality

end TauCeti
