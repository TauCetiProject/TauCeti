/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Closed
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
public import TauCeti.Topology.Compactification.OnePoint.Compacts
public import TauCeti.Topology.Sheaves.Cech.ExtensionByZero
public import TauCeti.Topology.Sheaves.Cech.Supports.Pullback
public import TauCeti.Topology.Sheaves.KSheaf.OpenCoverCech.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Pullback
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Cech
import TauCeti.Topology.Sheaves.KSheaf.Equivalence

/-!
# Local homology along a closed set as Čech cohomology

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

(`TauCeti.localHomologyIsoCompactCoverCechCohomology`).

The K-sheaf `H^0 F` vanishes at the point `∞`, and its pullback to `Z` is the restriction to `Z` of
the K-sheaf `K ↦ Hₙ(M, M ∖ K)` of `M`, which on a manifold without boundary is the orientation
sheaf `o_M`, and on a manifold with boundary the orientation sheaf relative to the boundary,
`o_(M rel ∂)`. Compact-cover Čech cohomology on the compact space `Z⁺` is open-cover Čech
cohomology of the sheaf of `H^0 F` (Pardon, Lemma A.4.11), which, as this sheaf vanishes at `∞`, is
Čech cohomology with compact supports on `Z` (Pardon, Lemma A.4.7). This gives Pardon's
closed-subset duality

`H_k(M, M ∖ Z) ≅ H^q_c(Z; o_M|_Z)` for `k + q = n`

(`TauCeti.localHomologyIsoCompactSupportCechCohomology`, Pardon's Lemma A.6.4 without the boundary
part `N`), where `o_M|_Z` is the sheaf on `Z` of the pullback to `Z` of the local homology K-sheaf
`K ↦ Hₙ(M, M ∖ K)`.

## Main definitions

* `TauCeti.localHomologyIsoCompactCoverCechCohomology`: local homology along a closed set is
  compact-cover Čech cohomology on its one-point compactification.
* `TauCeti.localHomologyIsoCompactSupportCechCohomology`: local homology along a closed set is Čech
  cohomology with compact supports of the set, with coefficients in the restriction of the
  orientation sheaf.

## Main results

* `TauCeti.isHomotopyKSheaf_localChainKPresheaf_onePointPreimage`: local chains along `K ∩ Z`
  form a homotopy K-sheaf on `Z⁺`.
* `TauCeti.isPure_localChainKPresheaf_onePointPreimage_of_isZero`,
  `TauCeti.isPure_localChainKPresheaf_onePointPreimage`,
  `TauCeti.isPure_localChainKPresheaf_onePointPreimage_halfSpace`: it is pure.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Appendix A: Lemmas A.4.7 and
  A.4.11, Definition A.5.1, Proposition A.5.4, Lemmas A.6.3 and A.6.4.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Topology TopologicalSpace HomologicalComplex Module

universe w v u

namespace TauCeti

variable {M : Type w} [TopologicalSpace M] {Z : Set M}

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
    exact Set.disjoint_left.1 hTK hzT (coe_mem_onePointPreimage.2 hzK)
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

section CompactSupport

variable (Z)

/-- The open copy of `Z` in its one-point compactification `Z⁺`, the range of `Z → Z⁺`. -/
private def onePointRange : Opens (TopCat.of (OnePoint Z)) :=
  ⟨range ((↑) : Z → OnePoint Z), OnePoint.isOpen_range_coe⟩

/-- The inclusion `Z → Z⁺` of a space into its one-point compactification. -/
private def onePointCoe : TopCat.of Z ⟶ TopCat.of (OnePoint Z) :=
  TopCat.ofHom ⟨(↑), OnePoint.continuous_coe⟩

/-- `Z` onto its open copy in `Z⁺`. -/
private def onePointRangeHom : TopCat.of Z ⟶ (Opens.toTopCat _).obj (onePointRange Z) :=
  TopCat.ofHom ⟨codRestrict ((↑) : Z → OnePoint Z) (onePointRange Z) mem_range_self,
    OnePoint.continuous_coe.codRestrict _⟩

/-- `Z` is homeomorphic to its open copy in `Z⁺`. -/
private theorem isHomeomorph_onePointRangeHom : IsHomeomorph (onePointRangeHom Z) :=
  isHomeomorph_iff_isEmbedding_surjective.2
    ⟨OnePoint.isOpenEmbedding_coe.isEmbedding.codRestrict _ _,
      fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩

/-- The restriction to the open copy of `Z` of the presheaf of a K-presheaf `G` on `Z⁺`, read on
`Z`, is the presheaf of the pullback of `G` along `Z → Z⁺`: a section over `V` is sent to the
section whose component on a compact `K ⊆ Z` is its component on the image of `K`. -/
private noncomputable def onePointRangeRestrictHom {C : Type*} [Category* C]
    [HasLimitsOfSize.{w, w} C] (G : TopCat.KPresheaf C (TopCat.of (OnePoint Z))) :
    (onePointRange Z).isOpenEmbedding.isOpenMap.functor.op ⋙ G.toPresheaf ⟶
      (TopCat.Presheaf.pushforward C (onePointRangeHom Z)).obj
        ((TopCat.KPresheaf.pullback (onePointCoe Z)).obj G).toPresheaf where
  app V := G.toPresheafPullbackMap (onePointCoe Z)
    (V := (Opens.map (onePointRangeHom Z)).obj V.unop)
    (W := (onePointRange Z).isOpenEmbedding.isOpenMap.functor.obj V.unop)
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hz, rfl⟩)
  naturality _ _ i := G.toPresheaf_map_toPresheafPullbackMap (onePointCoe Z)
    ((onePointRange Z).isOpenEmbedding.isOpenMap.functor.map i.unop)
    ((Opens.map (onePointRangeHom Z)).map i.unop) _ _

/-- The restriction map `onePointRangeRestrictHom` is an isomorphism: the compact subsets of `Z`
are those of `Z⁺` inside the open copy of `Z`. -/
private theorem isIso_onePointRangeRestrictHom {C : Type*} [Category* C]
    [HasLimitsOfSize.{w, w} C] (G : TopCat.KPresheaf C (TopCat.of (OnePoint Z))) :
    IsIso (onePointRangeRestrictHom Z G) := by
  have (V : (Opens _)ᵒᵖ) : IsIso ((onePointRangeRestrictHom Z G).app V) :=
    G.isIso_toPresheafPullbackMap (onePointCoe Z) OnePoint.isOpenEmbedding_coe.isEmbedding _
      (by rintro _ ⟨v, -, rfl⟩; exact v.property)
      (by
        rintro z ⟨v, hv, hvz⟩
        have hv' : v = onePointRangeHom Z z := Subtype.ext hvz
        have : onePointRangeHom Z z ∈ V.unop := hv' ▸ hv
        exact this)
  exact NatIso.isIso_of_isIso_app _

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- Local chains along the traces in `M` of the images of the compact subsets of `Z` in `Z⁺` are
local chains along their images in `M`: both traces are the image of the compact set in `M`. -/
private theorem comp_localChainKPresheaf_onePointPreimage (p : ℤ) :
    (TopCat.KPresheaf.pullback (onePointCoe Z)).obj
        (localChainKPresheaf N (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) p) =
      (TopCat.KPresheaf.pullback (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
        TopCat.of Z ⟶ TopCat.of M)).obj (localChainKPresheaf N (Compacts.coeOrderHom _) p) := by
  -- both pullbacks are by definition local chains along a composite assignment of sets
  change localChainKPresheaf N ((onePointPreimage Z).comp
      ⟨Compacts.map _ (onePointCoe Z).hom.continuous, Compacts.map_mono _ _⟩) p =
    localChainKPresheaf N ((Compacts.coeOrderHom _).comp
      ⟨Compacts.map _ continuous_subtypeVal, Compacts.map_mono _ _⟩) p
  congr 1
  ext K x
  rw [OrderHom.comp_coe, Function.comp_apply, onePointPreimage_eq_image]
  constructor
  · rintro ⟨z, ⟨z', hz', hz'z⟩, rfl⟩
    exact ⟨z', hz', congrArg Subtype.val (OnePoint.coe_injective hz'z)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, ⟨z, hz, rfl⟩, rfl⟩

/-- The pullback to `Z` of the K-sheaf `K ↦ Hₙ(M, M ∖ (K ∩ Z))` on `Z⁺` is the restriction to
`Z` of the local homology K-sheaf `K ↦ Hₙ(M, M ∖ K)` of `M`. -/
private noncomputable def pullbackOnePointCoeHomologyIso (n : ℕ) :
    (TopCat.KPresheaf.pullback (onePointCoe Z)).obj
        (localChainKPresheaf N (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n ⋙
          homologyFunctor _ _ 0) ≅
      (TopCat.KPresheaf.pullback (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
        TopCat.of Z ⟶ TopCat.of M)).obj (localHomologyKPresheaf N M n) :=
  -- the pullback of a composite with `H⁰` is the composite of the pullback with `H⁰`
  eqToIso (congrArg (· ⋙ homologyFunctor _ _ 0) (comp_localChainKPresheaf_onePointPreimage Z N n) :
      (TopCat.KPresheaf.pullback (onePointCoe Z)).obj
          (localChainKPresheaf N (X := TopCat.of (OnePoint Z)) (onePointPreimage Z) n ⋙
            homologyFunctor _ _ 0) =
        (TopCat.KPresheaf.pullback (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of Z ⟶ TopCat.of M)).obj
            (localChainKPresheaf N (Compacts.coeOrderHom _) n ⋙ homologyFunctor _ _ 0)) ≪≫
    (TopCat.KPresheaf.pullback _).mapIso (localChainKPresheafHomologyIso N M n n (sub_self _))

variable {Z}

/-- **Closed-subset duality** (Pardon, Lemma A.6.4). Let `M` be a locally compact Hausdorff space,
`Z ⊆ M` a closed set, and `n`, `m` natural numbers such that the local homology
`Hₖ(M, M ∖ {x})` at every point of `Z` vanishes for `k ≠ n` and `Hₖ(M, M ∖ K)` vanishes for every
compact `K ⊆ M` and every `k > m`, as on a topological `n`-manifold with or without boundary
(with `m = n`). Then for `k + q = n` the local homology `Hₖ(M, M ∖ Z)` is the degree `q` Čech
cohomology with compact supports of `Z` with coefficients in the restriction to `Z` of the sheaf of
`K ↦ Hₙ(M, M ∖ K)`, the orientation sheaf of `M` (relative to the boundary, if `M` has one):

`Hₖ(M, M ∖ Z) ≅ H^q_c(Z; o_M|_Z)`. -/
noncomputable def localHomologyIsoCompactSupportCechCohomology [T2Space M]
    [WeaklyLocallyCompactSpace M] (hZ : IsClosed Z) {n m : ℕ}
    (hx : ∀ x ∈ Z, ∀ {k : ℕ}, k ≠ n → IsZero (localHomology N {x} k))
    (hK : ∀ K : Set M, IsCompact K → ∀ k, m < k → IsZero (localHomology N K k))
    {k q : ℕ} (h : k + q = n) :
    localHomology N Z k ≅
      (Topology.compactSupportCechCohomology (TopCat.of Z) (ModuleCat.{w} Λ) q).obj
        ((TopCat.KPresheaf.pullback (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
          TopCat.of Z ⟶ TopCat.of M)).obj (localHomologyKPresheaf N M n)).toPresheaf := by
  have := hZ.weaklyLocallyCompactSpace
  let G : TopCat.KPresheaf _ (TopCat.of (OnePoint Z)) :=
    localChainKPresheaf N (onePointPreimage Z) n ⋙ homologyFunctor _ _ 0
  have hG : G.IsKSheaf :=
    (isPure_localChainKPresheaf_onePointPreimage_of_isZero N hZ hx hK).isKSheaf_homology_zero
  have := hG.isIso_toPresheafCounit
  have hGs : G.toPresheaf.IsSheaf := hG.isSheaf_toPresheaf
  -- the stalk at `∞` of the sheaf of `G` vanishes, as `G` vanishes at the point `∞`
  have hstalk (x : OnePoint Z) (hx : x ∉ onePointRange Z) : IsZero (G.toPresheaf.stalk x) := by
    induction x using OnePoint.rec with
    | infty =>
      refine G.toPresheaf.isZero_stalk_of_isZero_toKPresheaf_obj
        (IsZero.of_iso ?_ (asIso (G.toPresheafCounit.app (op {OnePoint.infty}))))
      exact (homologyFunctor _ _ 0).map_isZero
        (((ComplexShape.embeddingUpIntLE n).extendFunctor _).map_isZero
          (onePointPreimage_singleton_infty (Z := Z) ▸ isZero_localChainComplex_empty N))
    | coe z => exact (hx ⟨z, rfl⟩).elim
  have := isIso_onePointRangeRestrictHom Z G
  have := (onePointRange Z).isIso_compactSupportCechCohomologyExtend q G.toPresheaf hGs hstalk
  have := Topology.isIso_compactSupportCechCohomologyToCech_app_sheaf q ⟨G.toPresheaf, hGs⟩
  have hprop := (isHomeomorph_onePointRangeHom Z).isProperMap
  have := TopCat.Hom.isIso_compactSupportCechCohomologyPullback_of_finite_fibers
    (onePointRangeHom Z) q (onePointRangeRestrictHom Z G)
    ((hG.pullback (f := onePointCoe Z) OnePoint.coe_injective).isSheaf_toPresheaf) hprop
    fun _ ↦ (subsingleton_singleton.preimage (isHomeomorph_onePointRangeHom Z).injective).finite
  exact localHomologyIsoCompactCoverCechCohomology N hZ hx hK h ≪≫
    (Topology.compactCoverCechCohomology _ _ q).mapIso (asIso G.toPresheafCounit).symm ≪≫
    G.toPresheaf.compactCoverCechCohomologyIso q ≪≫
    (asIso ((Topology.compactSupportCechCohomologyToCech _ _ q).app G.toPresheaf)).symm ≪≫
    (asIso ((onePointRange Z).compactSupportCechCohomologyExtend q G.toPresheaf)).symm ≪≫
    asIso (TopCat.Hom.compactSupportCechCohomologyPullback (onePointRangeHom Z) q
      (onePointRangeRestrictHom Z G) hprop) ≪≫
    (Topology.compactSupportCechCohomology _ _ q).mapIso
      (TopCat.KPresheaf.toPresheafFunctor.mapIso (pullbackOnePointCoeHomologyIso Z N n))

end CompactSupport

end TauCeti
