/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Chains
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Supported
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# The degree of a singular chain at a point off its boundary

Let `X` be an oriented manifold of dimension `n + 1`, and `b` an integral singular `(n + 1)`-chain
of `X` whose boundary is supported in a subset `A`. At a point `x ∉ A` the chain `b` is a cycle
relative to `X ∖ {x}`, so it has a class in the local homology `Hₙ₊₁(X, X ∖ {x}; ℤ) ≅ ℤ`. Written in
terms of the local orientation, this class is an integer, the **degree** of `b` at `x`: the number
of times `b` covers `x`, counted with signs. For a cycle and the whole of a closed manifold it is
the usual coefficient of the fundamental class.

The degree is additive in `b`, vanishes on chains that miss `x`, and is unchanged by oriented open
embeddings. If `A` is closed, it is constant on every preconnected set disjoint from `A`: a point
off `A` has a neighbourhood which is a closed ball `K` in a chart and misses `A`, and the class of
`b` in `Hₙ₊₁(X, X ∖ K; ℤ)` restricts to its classes at all points of `K`. So a `2`-chain of a
surface bounded by a graph has one degree on each complementary region of the graph.

The chains with boundary supported in a set are `TauCeti.singularRelativeCycles`. Local homology is
taken here with coefficients `ULift ℤ`, as in `TauCeti.HomologicalOrientation`, while the chains
have coefficients in `ℤ` itself.

## Main definitions

* `TauCeti.toLocalChains S`: the quotient map from the integral chains of `X` to the relative chains
  `C(X, X ∖ S)`.
* `TauCeti.chainLocalClass S n`: the class in `Hₙ₊₁(X, X ∖ S; ℤ)` of a chain whose boundary misses
  `S`.
* `TauCeti.HomologicalOrientation.chainDegree`: the degree of a chain at a point off its boundary.

## Main results

* `TauCeti.toLocalChains_surjective` and `TauCeti.toLocalChains_apply_eq_zero_iff`: the relative
  chains are the chains of `X` modulo those supported off `S`.
* `TauCeti.chainLocalClass_apply`: the class of a chain is the homology class of its image in the
  relative chains.
* `TauCeti.chainLocalClass_eq_zero_iff` and `TauCeti.chainLocalClass_surjective`: local homology in
  terms of absolute chains.
* `TauCeti.HomologicalOrientation.chainDegree_eq_of_isPreconnected`: the degree is constant on
  preconnected sets disjoint from a closed set supporting the boundary.
* `TauCeti.HomologicalOrientation.exists_forall_chainDegree_eq`: chains with prescribed degrees
  along a compact set.
* `TauCeti.HomologicalOrientation.chainDegree_map`: the degree under oriented open embeddings.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.3.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TauCeti

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The local homology class of a chain -/

/-- The quotient map from the integral chains of `X` to the relative chains `C(X, X ∖ S)`, with
the coefficients read in `ULift ℤ`. -/
def toLocalChains (S : Set X) : (singularChains ℤ).obj (TopCat.of X) ⟶
    localChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) S :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).map uliftIntIso.inv).app _ ≫
    (TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).singularChainComplexπ _

/-- The quotient map to the relative chains is the change of coefficients from `ℤ` to `ULift ℤ`
followed by the projection to the chains of the pair `(X, X ∖ S)`. -/
theorem toLocalChains_def (S : Set X) : toLocalChains S =
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).map uliftIntIso.inv).app _ ≫
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).singularChainComplexπ _ :=
  (rfl)

/-- On elements, the quotient map to the relative chains changes the coefficients and then projects
to the chains of the pair `(X, X ∖ S)`. This holds by `rfl`: it unfolds the composite in
`toLocalChains_def` and the underlying space of the pair, which is `X`. -/
private theorem toLocalChains_f_apply (S : Set X) {n : ℕ}
    (c : ((singularChains ℤ).obj (TopCat.of X)).X n) :
    (toLocalChains S).f n c =
      ((TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).singularChainComplexπ
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f n
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).map
          uliftIntIso.inv).app (TopCat.of X)).f n c) :=
  rfl

/-- Every relative chain of `(X, X ∖ S)` comes from a chain of `X`. -/
theorem toLocalChains_surjective (S : Set X) (n : ℕ) :
    Function.Surjective ((toLocalChains S).f n) := by
  have h₁ := ((TopPair.ofSubset
    (Sᶜ : Set (TopCat.of X))).shortExact_singularChainComplexShortComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).moduleCat_surjective_g_f n
  intro y
  obtain ⟨z, rfl⟩ := h₁ y
  obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).map
      uliftIntIso.inv).app (TopCat.of X)).f n)).surjective z
  exact ⟨c, toLocalChains_f_apply S c⟩

/-- A chain of `X` is zero in the relative chains of `(X, X ∖ S)` exactly when it is supported in
`X ∖ S`. -/
theorem toLocalChains_apply_eq_zero_iff (S : Set X) {n : ℕ}
    (c : ((singularChains ℤ).obj (TopCat.of X)).X n) :
    (toLocalChains S).f n c = 0 ↔ c ∈ singularChainsIn ℤ Sᶜ n := by
  let P := TopPair.ofSubset (Sᶜ : Set (TopCat.of X))
  let ψ := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).map uliftIntIso.inv
  -- The coefficient change is natural in the space.
  have hnat (a : ((singularChains ℤ).obj P.snd).X n) :
      (ψ.app P.fst).f n (((singularChains ℤ).map P.map).f n a) =
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map P.map).f n ((ψ.app P.snd).f n a) :=
    congr(($(ψ.naturality P.map).f n).hom a)
  have hex := (P.shortExact_singularChainComplexShortComplex
    (ModuleCat.of ℤ (ULift.{0} ℤ))).moduleCat_exact_f_f n ((ψ.app P.fst).f n c)
  rw [toLocalChains_f_apply]
  refine hex.trans (Iff.trans ⟨?_, ?_⟩ mem_singularChainsIn_iff.symm)
  · rintro ⟨a, ha⟩
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso ((ψ.app P.snd).f n)).surjective a
    exact ⟨a, (ConcreteCategory.bijective_of_isIso ((ψ.app P.fst).f n)).injective
      ((hnat a).trans ha)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(ψ.app P.snd).f n a, (hnat a).symm⟩

/-- The quotient maps to the relative chains are natural in maps of pairs
`(Y, Y ∖ T) → (X, X ∖ S)`. -/
theorem map_comp_toLocalChains {S : Set X} {T : Set Y} (f : C(Y, X)) (h : f ⁻¹' S ⊆ T) :
    (singularChains ℤ).map (TopCat.ofHom f) ≫ toLocalChains S =
      toLocalChains T ≫ TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (X := TopCat.of Y) (Y := TopCat.of X) (B := Tᶜ) (B' := Sᶜ)
          (TopCat.ofHom f) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h)))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) := by
  have h₁ := ((AlgebraicTopology.singularChainComplexFunctor
    (ModuleCat.{0} ℤ)).map uliftIntIso.inv).naturality (TopCat.ofHom f)
  have h₂ := TopPair.singularChainComplexπ_ofSubsetMap_naturality (X := TopCat.of Y)
    (Y := TopCat.of X) (B := Tᶜ) (B' := Sᶜ) (TopCat.ofHom f)
    ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h)) (ModuleCat.of ℤ (ULift.{0} ℤ))
  -- Both sides unfold to composites through `toLocalChains_def`; paste the squares `h₁` and `h₂`.
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- A chain with boundary supported in `X ∖ S` is a cycle in the relative chains of
`(X, X ∖ S)`. -/
theorem d_toLocalChains {S : Set X} {n : ℕ} (b : singularRelativeCycles ℤ Sᶜ (n + 1)) :
    (localChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) S).d (n + 1) n
      ((toLocalChains S).f (n + 1) b) = 0 := by
  rw [HomologicalComplex.Hom.comm_apply]
  exact (toLocalChains_apply_eq_zero_iff S _).2 (mem_singularRelativeCycles_iff.1 b.property)

/-- **The local homology class of a chain.** An integral singular `(n + 1)`-chain of `X` whose
boundary misses `S` is a cycle relative to `X ∖ S`; this is its class in `Hₙ₊₁(X, X ∖ S; ℤ)`. -/
def chainLocalClass (S : Set X) (n : ℕ) : singularRelativeCycles ℤ Sᶜ (n + 1) →+
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S (n + 1) where
  toFun b := (localChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) S).moduleCatKerHomologyClass
    (m := n) (by simp) ⟨(toLocalChains S).f (n + 1) b, d_toLocalChains b⟩
  map_zero' := by
    rw [← map_zero (HomologicalComplex.moduleCatKerHomologyClass _ _)]
    exact congrArg _ (Subtype.ext (map_zero _))
  map_add' b b' := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (map_add _ _ _))

/-- The class of a chain is the homology class of its image in the relative chains
`C(X, X ∖ S)`. -/
theorem chainLocalClass_apply {S : Set X} {n : ℕ}
    (b : singularRelativeCycles ℤ Sᶜ (n + 1)) :
    chainLocalClass S n b =
      (localChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) S).moduleCatKerHomologyClass
        (m := n) (by simp) ⟨(toLocalChains S).f (n + 1) b, d_toLocalChains b⟩ :=
  (rfl)

/-- The class of a chain vanishes exactly when the chain is a boundary up to a chain off `S`. -/
theorem chainLocalClass_eq_zero_iff {S : Set X} {n : ℕ} (b : singularRelativeCycles ℤ Sᶜ (n + 1)) :
    chainLocalClass S n b = 0 ↔
      ∃ w, b.val - ((singularChains ℤ).obj (TopCat.of X)).d (n + 2) (n + 1) w ∈
        singularChainsIn ℤ Sᶜ (n + 1) := by
  rw [chainLocalClass_apply, HomologicalComplex.moduleCatKerHomologyClass_apply,
    HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ (m := n + 2) (by simp),
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := toLocalChains_surjective S _ y
    refine ⟨w, (toLocalChains_apply_eq_zero_iff S _).1 ?_⟩
    rw [map_sub, ← HomologicalComplex.Hom.comm_apply, hy, sub_self]
  · rintro ⟨w, hw⟩
    refine ⟨(toLocalChains S).f _ w, ?_⟩
    have := (toLocalChains_apply_eq_zero_iff S _).2 hw
    rw [map_sub, ← HomologicalComplex.Hom.comm_apply, sub_eq_zero] at this
    exact this.symm

/-- Every local homology class is the class of a chain. -/
theorem chainLocalClass_surjective (S : Set X) (n : ℕ) :
    Function.Surjective (chainLocalClass S n) := by
  intro z
  obtain ⟨⟨y, hy⟩, rfl⟩ := HomologicalComplex.moduleCatKerHomologyClass_surjective
    (localChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) S) (n := n + 1) (m := n) (by simp) z
  obtain ⟨b, rfl⟩ := toLocalChains_surjective S _ y
  have hy' := LinearMap.mem_ker.1 hy
  exact ⟨⟨b, mem_singularRelativeCycles_iff.2 ((toLocalChains_apply_eq_zero_iff S _).1
    ((HomologicalComplex.Hom.comm_apply (toLocalChains S) (n + 1) n b).symm.trans hy'))⟩, rfl⟩

/-- **The class of a chain is natural.** If `f ⁻¹' S ⊆ T`, the map of local homology induced by `f`
sends the class of a chain along `T` to the class of the pushed-forward chain along `S`. -/
theorem localHomologyMap_chainLocalClass {S : Set X} {T : Set Y} (f : C(Y, X)) (h : f ⁻¹' S ⊆ T)
    {n : ℕ} (b : singularRelativeCycles ℤ Tᶜ (n + 1)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f h (n + 1) (chainLocalClass T n b) =
      chainLocalClass S n ⟨((singularChains ℤ).map (TopCat.ofHom f)).f (n + 1) b,
        map_f_mem_singularRelativeCycles f
          ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h)) b.property⟩ := by
  rw [localHomologyMap_def, chainLocalClass_apply, chainLocalClass_apply]
  refine (HomologicalComplex.homologyMap_moduleCatKerHomologyClass _ _ _).trans
    (congrArg _ (Subtype.ext ?_))
  exact congr(($(map_comp_toLocalChains f h).f (n + 1)).hom b).symm

/-- The class of a chain along `T` restricts to its class along every `S ⊆ T`. -/
theorem localHomologyRestriction_chainLocalClass {S T : Set X} (h : S ⊆ T) {n : ℕ}
    (b : singularRelativeCycles ℤ Tᶜ (n + 1)) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) h (n + 1) (chainLocalClass T n b) =
      chainLocalClass S n
        ⟨b, singularRelativeCycles_mono (compl_subset_compl.2 h) (n + 1) b.property⟩ := by
  have h' := localHomologyMap_chainLocalClass (S := S) (T := T) (ContinuousMap.id X) h b
  refine congr(($(localHomologyMap_id (ModuleCat.of ℤ (ULift.{0} ℤ)) h (n + 1))).hom
    (chainLocalClass T n b)).symm.trans (h'.trans (congrArg _ (Subtype.ext ?_)))
  exact congr(($((singularChains ℤ).map_id (TopCat.of X)).f (n + 1)).hom b)

/-! ### The degree of a chain at a point off its boundary -/

namespace HomologicalOrientation

open Module

variable [T2Space X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] {n : ℕ} (o : HomologicalOrientation X E (n + 1)) (hd : finrank ℝ E = n + 1)

/-- **The degree of a chain at a point.** On an oriented manifold `X` of dimension `n + 1`, an
integral singular `(n + 1)`-chain whose boundary misses `x` has a class in the local homology
`Hₙ₊₁(X, X ∖ {x}; ℤ)`, and its degree at `x` is the integer `m` for which this class is
`m • o x`: the number of times the chain covers `x`, counted with signs. -/
def chainDegree (x : X) : singularRelativeCycles ℤ ({x}ᶜ : Set X) (n + 1) →+ ℤ :=
  (o.localOrientationEquiv hd x).symm.toLinearMap.toAddMonoidHom.comp (chainLocalClass {x} n)

/-- The degree of a chain at `x` is the multiple of the local orientation given by its class. -/
theorem chainDegree_eq_iff {x : X} (b : singularRelativeCycles ℤ ({x}ᶜ : Set X) (n + 1)) (m : ℤ) :
    o.chainDegree hd x b = m ↔ chainLocalClass {x} n b = m • (o x).val := by
  rw [← localOrientationEquiv_apply o hd]
  exact LinearEquiv.symm_apply_eq _

/-- The class of a chain at `x` is its degree times the local orientation. -/
theorem chainDegree_smul_eq_chainLocalClass {x : X}
    (b : singularRelativeCycles ℤ ({x}ᶜ : Set X) (n + 1)) :
    o.chainDegree hd x b • (o x).val = chainLocalClass {x} n b :=
  ((o.chainDegree_eq_iff hd b _).1 rfl).symm

/-- A chain has degree zero at `x` exactly when it is a boundary up to a chain off `x`. -/
theorem chainDegree_eq_zero_iff {x : X} (b : singularRelativeCycles ℤ ({x}ᶜ : Set X) (n + 1)) :
    o.chainDegree hd x b = 0 ↔
      ∃ w, b.val - ((singularChains ℤ).obj (TopCat.of X)).d (n + 2) (n + 1) w ∈
        singularChainsIn ℤ ({x}ᶜ : Set X) (n + 1) := by
  rw [chainDegree_eq_iff, zero_smul, chainLocalClass_eq_zero_iff]

/-- A chain that misses `x` has degree zero at `x`. -/
theorem chainDegree_eq_zero_of_mem_singularChainsIn {x : X}
    (b : singularRelativeCycles ℤ ({x}ᶜ : Set X) (n + 1))
    (hb : b.val ∈ singularChainsIn ℤ ({x}ᶜ : Set X) (n + 1)) : o.chainDegree hd x b = 0 :=
  (o.chainDegree_eq_zero_iff hd b).2 ⟨0, by simpa using hb⟩

/-- **The degree is linear on underlying chains.** The degree of `b - c • b'` at `x` is the degree
of `b` minus `c` times the degree of `b'`. -/
theorem chainDegree_sub_zsmul {x : X} {b b' : ((singularChains ℤ).obj (TopCat.of X)).X (n + 1)}
    {c : ℤ} (h : b ∈ singularRelativeCycles ℤ ({x}ᶜ : Set X) (n + 1))
    (h' : b' ∈ singularRelativeCycles ℤ ({x}ᶜ : Set X) (n + 1)) :
    o.chainDegree hd x ⟨b - c • b', sub_mem h (zsmul_mem h' c)⟩ =
      o.chainDegree hd x ⟨b, h⟩ - c * o.chainDegree hd x ⟨b', h'⟩ := by
  have hsub : (⟨b - c • b', sub_mem h (zsmul_mem h' c)⟩ :
      singularRelativeCycles ℤ ({x}ᶜ : Set X) (n + 1)) =
      ⟨b, h⟩ - c • ⟨b', h'⟩ :=
    Subtype.ext (by rw [Submodule.coe_sub, Submodule.coe_smul_of_tower])
  rw [hsub, map_sub, map_zsmul, smul_eq_mul]

/-- Some chain has degree one at `x`. -/
theorem chainDegree_surjective (x : X) : Function.Surjective (o.chainDegree hd x) :=
  (o.localOrientationEquiv hd x).symm.surjective.comp (chainLocalClass_surjective _ _)

/-- **The degree of a chain is constant off its boundary.** If the boundary of a chain is supported
in a closed set `A`, then the chain has the same degree at all points of a preconnected set
disjoint from `A`. -/
theorem chainDegree_eq_of_isPreconnected {A S : Set X} (hA : IsClosed A) (hS : IsPreconnected S)
    (hSA : Disjoint S A) {b : ((singularChains ℤ).obj (TopCat.of X)).X (n + 1)}
    (hb : b ∈ singularRelativeCycles ℤ A (n + 1)) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    o.chainDegree hd x ⟨b, singularRelativeCycles_mono
        (subset_compl_singleton_iff.2 (disjoint_left.1 hSA hx)) (n + 1) hb⟩ =
      o.chainDegree hd y ⟨b, singularRelativeCycles_mono
        (subset_compl_singleton_iff.2 (disjoint_left.1 hSA hy)) (n + 1) hb⟩ := by
  classical
  -- The degree as a function on `X`, with the value zero on `A`.
  let f (z : X) : ℤ := if h : z ∈ A then 0 else o.chainDegree hd z ⟨b, singularRelativeCycles_mono
    (subset_compl_singleton_iff.2 h) (n + 1) hb⟩
  have hf {z : X} (h : z ∉ A) : f z = o.chainDegree hd z ⟨b, singularRelativeCycles_mono
    (subset_compl_singleton_iff.2 h) (n + 1) hb⟩ := dite_eq_right h
  rw [← hf (disjoint_left.1 hSA hx), ← hf (disjoint_left.1 hSA hy)]
  refine hS.constant (fun z hz ↦ ContinuousAt.continuousWithinAt ?_) hx hy
  have hzA : z ∉ A := disjoint_left.1 hSA hz
  -- A compact neighbourhood `B` of `z` missing `A` along which local homology is constant.
  obtain ⟨B, hBz, hBc, hBA, hiso⟩ :=
    exists_isCompact_subset_mem_nhds_isIso_localHomologyRestriction (E := E)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (hA.isOpen_compl.mem_nhds hzA) (n + 1)
  have hbB : b ∈ singularRelativeCycles ℤ Bᶜ (n + 1) :=
    singularRelativeCycles_mono (subset_compl_comm.1 hBA) (n + 1) hb
  -- The class of `b` along `B` is its degree at `z` times the fundamental class along `B`.
  have hclass : chainLocalClass B n ⟨b, hbB⟩ = f z • o.fundamentalClassOn hd hBc := by
    have hzB := mem_of_mem_nhds hBz
    have := hiso z hzB
    refine (ConcreteCategory.bijective_of_isIso (localHomologyRestriction
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (singleton_subset_iff.2 hzB) (n + 1))).injective ?_
    rw [localHomologyRestriction_chainLocalClass, map_zsmul,
      o.localHomologyRestriction_fundamentalClassOn hd hBc hzB, hf hzA,
      chainDegree_smul_eq_chainLocalClass]
  refine continuousAt_const.congr (f := fun _ ↦ f z) ?_
  filter_upwards [hBz] with w hw
  rw [hf fun h ↦ hBA hw h, eq_comm, chainDegree_eq_iff,
    ← localHomologyRestriction_chainLocalClass (singleton_subset_iff.2 hw) ⟨b, hbB⟩, hclass,
    map_zsmul, o.localHomologyRestriction_fundamentalClassOn hd hBc hw]

/-- **Chains of prescribed degree.** For an integer-valued function `f` continuous on a compact set
`A`, some chain with boundary off `A` has degree `f x` at every point `x` of `A`. -/
theorem exists_forall_chainDegree_eq {A : Set X} (hA : IsCompact A) {f : X → ℤ}
    (hf : ContinuousOn f A) :
    ∃ (b : ((singularChains ℤ).obj (TopCat.of X)).X (n + 1))
      (hb : b ∈ singularRelativeCycles ℤ Aᶜ (n + 1)), ∀ x (hx : x ∈ A),
        o.chainDegree hd x ⟨b, singularRelativeCycles_mono
          (compl_subset_compl.2 (singleton_subset_iff.2 hx)) (n + 1) hb⟩ = f x := by
  -- Where `f` has the constant value `f x`, take `f x` times the fundamental class.
  obtain ⟨β, hβ⟩ := exists_localHomologyRestriction_eq_of_isCompact (E := E)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) hd hA (fun x ↦ f x • (o x).val) fun x hx ↦ by
      have hU : IsCompact (A ∩ f ⁻¹' {f x}) :=
        hA.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hA.isClosed isClosed_singleton)
          inter_subset_left
      refine ⟨A ∩ f ⁻¹' {f x}, Filter.inter_mem self_mem_nhdsWithin
        ((hf x hx).preimage_mem_nhdsWithin ((isOpen_discrete _).mem_nhds rfl)),
        f x • o.fundamentalClassOn hd hU, fun y hy _ ↦ ?_⟩
      have hfy : f y = f x := hy.2
      rw [map_zsmul, o.localHomologyRestriction_fundamentalClassOn hd hU hy, hfy]
  obtain ⟨b, rfl⟩ := chainLocalClass_surjective A n β
  refine ⟨b, b.property, fun x hx ↦ (o.chainDegree_eq_iff hd _ _).2 ?_⟩
  rw [← hβ x hx, localHomologyRestriction_chainLocalClass]

/-- **The degree of a chain under an oriented open embedding.** If the open embedding `j` carries
the local orientation of `o'` at `y` to the local orientation of `o` at `j y`, then the degree of
the image of a chain at `j y` is the degree of the chain at `y`. -/
theorem chainDegree_map [T2Space Y] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [ChartedSpace E' Y] (o' : HomologicalOrientation Y E' (n + 1))
    (hd' : finrank ℝ E' = n + 1) (j : C(Y, X)) (hj : IsOpenEmbedding j) {y : Y}
    (ho : hj.localOrientationEquiv y (n + 1) (o' y) = o (j y))
    (b : singularRelativeCycles ℤ ({y}ᶜ : Set Y) (n + 1)) :
    o.chainDegree hd (j y) ⟨((singularChains ℤ).map (TopCat.ofHom j)).f (n + 1) b,
        map_f_mem_singularRelativeCycles j (V := {y}ᶜ) (U := {j y}ᶜ)
          (fun _ hz h ↦ hz (hj.injective h)) b.property⟩ =
      o'.chainDegree hd' y b := by
  rw [chainDegree_eq_iff]
  have hpre : j ⁻¹' {j y} ⊆ {y} := fun _ h ↦ hj.injective h
  refine (localHomologyMap_chainLocalClass j hpre b).symm.trans ?_
  rw [← o'.chainDegree_smul_eq_chainLocalClass hd' b, map_zsmul, ← ho,
    IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom]
  -- The two sides differ only in that the isomorphism bundles `j` again as `⟨⇑j, hj.continuous⟩`,
  -- which is `j` by structure eta.
  rfl

end HomologicalOrientation

end TauCeti
