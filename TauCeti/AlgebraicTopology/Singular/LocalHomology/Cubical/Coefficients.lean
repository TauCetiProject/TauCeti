/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Cube.Pair
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton

/-!
# Fundamental classes under change of coefficients

Let `X` be a space and `B ⊆ X` a subspace whose complement is an `n`-manifold. A class `ν` of the
relative cubical homology `Hₙ(X, B; k)` is a fundamental class relative to `B`
(`TauCeti.IsFundamentalClassRel`) when it generates the local homology `Hₙ(X, X ∖ {r}; k)` at
every point `r ∉ B`. This file shows that a ring homomorphism `φ : k →+* k'` carries fundamental
classes to fundamental classes (`TauCeti.IsFundamentalClassRel.cubicalHomologyMapRingHom`). With
`φ = ℤ →+* R` this turns the integral fundamental classes of oriented manifolds, for instance of
compactified trajectory spaces, into fundamental classes over every ring.

The local homology `Hₙ(X, X ∖ {r}; k)` is free of rank one, but a generator over `k'` is not in
general known to be the image of a generator over `k` without a description of both by the same
chain. Such a chain is a singular cube: near `r`, a chart of the manifold `X ∖ B` and a linear
identification of the model space with `ℝⁿ` give a cube `c : Iⁿ → X`, the affine cube
`y ↦ 2y - 1` of `ℝⁿ` scaled into the chart, whose centre is `r` and which sends the boundary of
the cube off `r`. Its class generates the local homology at `r` over every ring
(`TauCeti.exists_isCubicalRepresentative_ofCube_span_eq_top`): the chart identifies the local
homology of `X` at `r` with that of `ℝⁿ` at `0`, where the affine cube represents a unit multiple
of the generator selected by the standard orientation
(`TauCeti.singularHomologyMap_cubeBoundaryPairToComplZero_cubeBoundaryPairCycle`). In dimension
zero the cube is the point `r`, which is open and closed.

Since change of coefficients sends the class of the cube over `k` to its class over `k'`, and a
fundamental class over `k` has the class of the cube among its multiples at `r`, the image of the
fundamental class has the generator over `k'` among its multiples at `r`.

## Main results

* `TauCeti.isFundamentalClassRel_iff_span_homologyMap_eq_top`: fundamental classes relative to a
  subspace, read in local cubical homology.
* `TauCeti.exists_isCubicalRepresentative_ofCube_span_eq_top`: at a point of an open `n`-manifold,
  some singular `n`-cube generates the local cubical homology over every ring.
* `TauCeti.IsFundamentalClassRel.cubicalHomologyMapRingHom`: change of coefficients carries
  fundamental classes relative to a subspace to fundamental classes.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (local
  orientations and fundamental classes with coefficients in a ring).
* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology
open scoped unitInterval

universe u

namespace TauCeti

variable {k k' : Type u} [Ring k] [Ring k']

/-- **Fundamental classes in local cubical homology.** A class `ν` of `Hₙ(X, B; k)` is a
fundamental class relative to `B` exactly when its image in the local cubical homology
`Hₙ(X, X ∖ {r}; k)` generates it at every point `r ∉ B`. -/
theorem isFundamentalClassRel_iff_span_homologyMap_eq_top {X : TopCat.{u}} {B : Set X} {n : ℕ}
    (ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology n) :
    IsFundamentalClassRel ν ↔ ∀ r (hr : r ∉ B), (k ∙ (HomologicalComplex.homologyMap
      (TopPair.cubicalChainComplexMap k
        (TopPair.ofSubsetMap (𝟙 X) (subset_compl_singleton_iff.2 hr))) n).hom ν) = ⊤ := by
  rw [isFundamentalClassRel_iff]
  refine forall₂_congr fun r hr ↦ ?_
  -- The comparison isomorphism carries the cubical restriction to the singular one.
  have e := congr(($(TopPair.singularCubicalHomologyIso_inv_naturality k
    (TopPair.ofSubsetMap (𝟙 X) (subset_compl_singleton_iff.2 hr)) n)).hom ν)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [← ModuleCat.span_singleton_apply_eq_top_iff
    (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset ({r}ᶜ : Set X)) n).inv, e]

/-! ### A cube generating the local homology -/

/-- The affine map `y ↦ 2y - 1` of the cube sends the boundary of the cube off `0`. -/
private theorem cubeBoundaryPairToComplZero_ne_zero (n : ℕ) {y : ULift.{u} (I^(Fin n))}
    (hy : y.down ∈ Cube.boundary (Fin n)) :
    (0 : EuclideanSpace ℝ (ULift.{u} (Fin n))) ≠
      TopPair.Hom.fst (cubeBoundaryPairToComplZero.{u} n) y := by
  have := TopPair.mapsTo_range_map_of_hom (cubeBoundaryPairToComplZero.{u} n)
  rw [TopPair.range_ofSubset_map] at this
  exact fun h ↦ this hy h.symm

/-- The affine cube `y ↦ 2y - 1` of `ℝᵐ⁺¹`, the image of the identity cube of `Iᵐ⁺¹`, generates
the local homology `Hₘ₊₁(ℝᵐ⁺¹, ℝᵐ⁺¹ ∖ {0}; k)`: it is a unit multiple of the generator selected by
the standard orientation. -/
private theorem span_singularHomologyMap_cubeBoundaryPairToComplZero_eq_top (m : ℕ) :
    (k ∙ TopPair.singularHomologyMap (cubeBoundaryPairToComplZero.{u} (m + 1)) (ModuleCat.of k k)
      (m + 1) ((TopPair.singularCubicalHomologyIso k (cubeBoundaryPair.{u} (m + 1)) (m + 1)).inv
        (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex k).homologyπ (m + 1)
          (cubeBoundaryPairCycle k m)))) = ⊤ := by
  rw [singularHomologyMap_cubeBoundaryPairToComplZero_cubeBoundaryPairCycle,
    Submodule.span_singleton_smul_eq (isUnit_neg_one.pow _), stdULiftGenerator,
    ModuleCat.span_singleton_apply_eq_top_iff]
  exact Ideal.span_singleton_one

/-- **A cube through an open embedding of a neighbourhood of `0` in `ℝᵐ⁺¹` generates the local
homology at the image of `0`.** Let `W ⊆ ℝᵐ⁺¹` be open, containing the image of the affine cube
`y ↦ 2y - 1`, and `g : W → X` an open embedding with `g 0 = r`. Then the cube `g ∘ (2 · - 1)`
generates `Hₘ₊₁(X, X ∖ {r}; k)`, for every ring `k`. -/
private theorem span_homologyπ_cubicalCycleOfCube_eq_top {X : TopCat.{u}} [T1Space X] {m : ℕ}
    {W : Set (EuclideanSpace ℝ (ULift.{u} (Fin (m + 1))))} (hW : IsOpen W) (h0 : 0 ∈ W)
    (A : C(ULift.{u} (I^(Fin (m + 1))), W))
    (hA : ∀ y, (A y : EuclideanSpace ℝ (ULift.{u} (Fin (m + 1)))) =
      TopPair.Hom.fst (cubeBoundaryPairToComplZero.{u} (m + 1)) y)
    (g : C(W, X)) (hg : IsOpenEmbedding g) {r : X} (hr : g ⟨0, h0⟩ = r)
    (hc : MapsTo ((g.comp A).comp ⟨ULift.up, continuous_uliftUp⟩) (Cube.boundary (Fin (m + 1)))
      (range (TopPair.ofSubset ({r}ᶜ : Set X)).map)) :
    (k ∙ ((TopPair.ofSubset ({r}ᶜ : Set X)).cubicalChainComplex k).homologyπ (m + 1)
      (TopPair.cubicalCycleOfCube k ((g.comp A).comp ⟨ULift.up, continuous_uliftUp⟩) hc)) = ⊤ := by
  subst hr
  set x₀ : W := ⟨0, h0⟩
  -- The three maps of pairs: the cube into `(W, W ∖ {0})`, and its inclusion into `ℝᵐ⁺¹` and its
  -- open embedding into `X`.
  have hAb : MapsTo A (ULift.down ⁻¹' Cube.boundary (Fin (m + 1))) ({x₀}ᶜ : Set W) :=
    fun y hy hyx ↦ cubeBoundaryPairToComplZero_ne_zero (m + 1) hy
      ((congrArg Subtype.val (mem_singleton_iff.1 hyx)).symm.trans (hA y))
  let α : cubeBoundaryPair.{u} (m + 1) ⟶ TopPair.ofSubset ({x₀}ᶜ : Set (TopCat.of W)) :=
    TopPair.ofSubsetMap (TopCat.ofHom A) hAb
  have hι : MapsTo (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(W, _)))
      ({x₀}ᶜ : Set (TopCat.of W))
      ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (ULift.{u} (Fin (m + 1)))))) :=
    fun w hw hw0 ↦ hw (mem_singleton_iff.2 (Subtype.ext (mem_singleton_iff.1 hw0)))
  let ι := TopPair.ofSubsetMap _ hι
  have hη : MapsTo (TopCat.ofHom g) ({x₀}ᶜ : Set (TopCat.of W)) ({g x₀}ᶜ : Set X) :=
    fun w hw hwx ↦ hw (mem_singleton_iff.2 (hg.injective (mem_singleton_iff.1 hwx)))
  let η := TopPair.ofSubsetMap _ hη
  have hαι : α ≫ ι = cubeBoundaryPairToComplZero (m + 1) := TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    ext y
    exact hA y)
  have hαη : α ≫ η = cubeBoundaryPairHom _ hc := TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    ext y
    exact (cubeBoundaryPairHom_fst_apply _ hc y).symm)
  -- Both open embeddings induce isomorphisms of local homology, by excision.
  have : IsIso (TopPair.singularHomologyMap ι (ModuleCat.of k k) (m + 1)) :=
    TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding _
      hW.isOpenEmbedding_subtypeVal hι
      (fun w hw hwx ↦ hw (mem_singleton_iff.2 (congrArg Subtype.val (mem_singleton_iff.1 hwx))))
      isClosed_singleton.isOpen_compl
      (by rw [compl_compl, singleton_subset_iff]; exact ⟨x₀, rfl⟩) (m + 1)
  have : IsIso (TopPair.singularHomologyMap η (ModuleCat.of k k) (m + 1)) :=
    TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding _ hg hη
      (fun w hw hwx ↦ hw (mem_singleton_iff.2 (congrArg g (mem_singleton_iff.1 hwx))))
      isClosed_singleton.isOpen_compl
      (by rw [compl_compl, singleton_subset_iff]; exact ⟨x₀, rfl⟩) (m + 1)
  have hV := span_singularHomologyMap_cubeBoundaryPairToComplZero_eq_top (k := k) m
  rw [← hαι] at hV
  rw [TopPair.singularHomologyMap_comp, ModuleCat.comp_apply,
    ModuleCat.span_singleton_apply_eq_top_iff] at hV
  rw [← ModuleCat.span_singleton_apply_eq_top_iff
    (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset ({g x₀}ᶜ : Set X)) (m + 1)).inv,
    ← homologyMap_cubeBoundaryPairHom_cubeBoundaryPairCycle, ← ModuleCat.comp_apply,
    TopPair.singularCubicalHomologyIso_inv_naturality, ModuleCat.comp_apply, ← hαη,
    TopPair.singularHomologyMap_comp, ModuleCat.comp_apply,
    ModuleCat.span_singleton_apply_eq_top_iff]
  exact hV

/-- A point of a space charted on a space of dimension zero is open. -/
private theorem isOpen_singleton_of_finrank_eq_zero {M : Type u} [TopologicalSpace M]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] (hn : finrank ℝ E = 0) (q : M) : IsOpen ({q} : Set M) := by
  have : Subsingleton E := Module.finrank_zero_iff.1 hn
  convert (chartAt E q).open_source
  refine Subset.antisymm (singleton_subset_iff.2 (mem_chart_source E q)) fun y hy ↦ ?_
  exact (chartAt E q).injOn hy (mem_chart_source E q) (Subsingleton.elim _ _)

/-- A chart at `q`, read through a linear identification of the model space with `ℝᵐ⁺¹` and
scaled, is an open embedding `g` of an open neighbourhood `W` of `0` in `ℝᵐ⁺¹` into `X`, with
`g 0 = ι q`, whose domain contains the affine cube `y ↦ 2y - 1`. -/
private theorem exists_isOpenEmbedding_of_finrank_eq_succ {X : TopCat.{u}} {M : Type u}
    [TopologicalSpace M] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {m : ℕ} (hn : finrank ℝ E = m + 1) {ι : M → X}
    (hι : IsOpenEmbedding ι) (q : M) :
    ∃ (W : Set (EuclideanSpace ℝ (ULift.{u} (Fin (m + 1))))) (_ : IsOpen W) (h0 : 0 ∈ W)
      (g : C(W, X)), IsOpenEmbedding g ∧ g ⟨0, h0⟩ = ι q ∧
        ∀ y, ((TopPair.Hom.fst (cubeBoundaryPairToComplZero.{u} (m + 1))).hom :
          C(ULift.{u} (I^(Fin (m + 1))), EuclideanSpace ℝ (ULift.{u} (Fin (m + 1))))) y ∈ W := by
  let Z : C(ULift.{u} (I^(Fin (m + 1))), EuclideanSpace ℝ (ULift.{u} (Fin (m + 1)))) :=
    (TopPair.Hom.fst (cubeBoundaryPairToComplZero.{u} (m + 1))).hom
  let e := chartAt E q
  -- A linear identification of `ℝᵐ⁺¹` with the model space.
  let L : EuclideanSpace ℝ (ULift.{u} (Fin (m + 1))) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_ulift_fin, hn])
  -- A ball about `e q` in the chart, and a bound for the affine cube.
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e q) (mem_chart_target E q)
  obtain ⟨R, hR, hZR⟩ := (isCompact_range Z.continuous).isBounded.exists_pos_norm_le
  set K := ‖(L : EuclideanSpace ℝ (ULift.{u} (Fin (m + 1))) →L[ℝ] E)‖ * R
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) hR.le
  set δ := ε / (K + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  -- The map `v ↦ e q + L (δ • v)` scales the affine cube into the ball.
  let F : EuclideanSpace ℝ (ULift.{u} (Fin (m + 1))) ≃ₜ E :=
    (Homeomorph.smulOfNeZero δ hδ.ne').trans (L.toHomeomorph.trans (Homeomorph.addLeft (e q)))
  have hF (v : EuclideanSpace ℝ (ULift.{u} (Fin (m + 1)))) : F v = e q + L (δ • v) := rfl
  have hZW (y) : Z y ∈ F ⁻¹' e.target := by
    refine hball (mem_ball_iff_norm.2 ?_)
    rw [hF, add_sub_cancel_left]
    have hy : ‖δ • Z y‖ ≤ δ * R := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      exact mul_le_mul_of_nonneg_left (hZR _ ⟨y, rfl⟩) hδ.le
    calc ‖L (δ • Z y)‖ ≤ ‖(L : EuclideanSpace ℝ (ULift.{u} (Fin (m + 1))) →L[ℝ] E)‖ * (δ * R) :=
          (L.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      _ = δ * K := by ring
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
  have h0 : (0 : EuclideanSpace ℝ (ULift.{u} (Fin (m + 1)))) ∈ F ⁻¹' e.target := by
    rw [mem_preimage, hF, smul_zero, map_zero, add_zero]
    exact mem_chart_target E q
  -- The open embedding `w ↦ ι (e⁻¹ (F w))`.
  refine ⟨F ⁻¹' e.target, e.open_target.preimage F.continuous, h0,
    ⟨fun w ↦ ι (e.symm (F w)), hι.continuous.comp (e.continuousOn_symm.comp_continuous
      (F.continuous.comp continuous_subtypeVal) fun w ↦ w.property)⟩,
    hι.comp (e.symm.isOpenEmbedding_restrict.comp
      (e.target.restrictPreimage_isOpenEmbedding F.isOpenEmbedding)), ?_, hZW⟩
  simp [hF, e, (chartAt E q).left_inv (mem_chart_source E q)]

/-- In positive dimension, the cube of `TauCeti.exists_isCubicalRepresentative_ofCube_span_eq_top`:
the affine cube `y ↦ 2y - 1` of `ℝᵐ⁺¹`, scaled into a ball of the chart at `q` around its centre. -/
private theorem exists_isCubicalRepresentative_ofCube_span_eq_top_succ {X : TopCat.{u}}
    [T1Space X] {M : Type u} [TopologicalSpace M] {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {m : ℕ}
    (hn : finrank ℝ E = m + 1) {ι : M → X} (hι : IsOpenEmbedding ι) (q : M) :
    ∃ c : SingularCube X (m + 1), ∀ (k : Type u) [Ring k],
      ∃ γ : ((TopPair.ofSubset ({ι q}ᶜ : Set X)).cubicalChainComplex k).homology (m + 1),
        (TopPair.ofSubset ({ι q}ᶜ : Set X)).IsCubicalRepresentative k
          (NormalizedCubicalChain.ofCube _ k c) γ ∧ (k ∙ γ) = ⊤ := by
  obtain ⟨W, hW, h0, g, hg, hg0, hZW⟩ := exists_isOpenEmbedding_of_finrank_eq_succ hn hι q
  let A : C(ULift.{u} (I^(Fin (m + 1))), W) :=
    ⟨fun y ↦ ⟨_, hZW y⟩, (TopPair.Hom.fst (cubeBoundaryPairToComplZero.{u} (m + 1))).hom.continuous
      |>.subtype_mk _⟩
  have hc : MapsTo ((g.comp A).comp ⟨ULift.up, continuous_uliftUp⟩) (Cube.boundary (Fin (m + 1)))
      (range (TopPair.ofSubset ({ι q}ᶜ : Set X)).map) := by
    rw [TopPair.range_ofSubset_map]
    intro y hy hyq
    have := hg.injective ((mem_singleton_iff.1 hyq).trans hg0.symm)
    exact cubeBoundaryPairToComplZero_ne_zero (m + 1) (y := ULift.up y) hy
      (congrArg Subtype.val this).symm
  refine ⟨_, fun k _ ↦ ⟨_, (TopPair.isCubicalRepresentative_iff _ _).2
    ⟨TopPair.cubicalCycleOfCube k _ hc, by
      rw [TopPair.iCycles_cubicalCycleOfCube, TopPair.cokernel_π_f_ofCube], rfl⟩,
    span_homologyπ_cubicalCycleOfCube_eq_top hW h0 A (fun _ ↦ rfl) g hg hg0 hc⟩⟩

/-- **A cube generating the local homology at a point of an open manifold.** Let `ι : M → X` be an
open embedding into a `T₁` space of a space `M` charted on a normed space of dimension `n`, and let
`q ∈ M`. Then some singular `n`-cube of `X`, sending the boundary of the cube off `ι q`, represents
a generator of the local cubical homology `Hₙ(X, X ∖ {ι q}; k)` over every ring `k`. -/
theorem exists_isCubicalRepresentative_ofCube_span_eq_top {X : TopCat.{u}} [T1Space X]
    {M : Type u} [TopologicalSpace M] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n) {ι : M → X}
    (hι : IsOpenEmbedding ι) (q : M) :
    ∃ c : SingularCube X n, ∀ (k : Type u) [Ring k],
      ∃ γ : ((TopPair.ofSubset ({ι q}ᶜ : Set X)).cubicalChainComplex k).homology n,
        (TopPair.ofSubset ({ι q}ᶜ : Set X)).IsCubicalRepresentative k
          (NormalizedCubicalChain.ofCube _ k c) γ ∧ (k ∙ γ) = ⊤ := by
  cases n with
  | zero =>
    -- In dimension zero the point `ι q` is open and closed, and the point cube generates.
    have hclopen : IsClopen ({ι q} : Set X) :=
      ⟨isClosed_singleton, by
        simpa using hι.isOpenMap _ (isOpen_singleton_of_finrank_eq_zero hn q)⟩
    refine ⟨SingularCube.point (ι q), fun k _ ↦ ⟨_, isCubicalRepresentative_ofCube_point k _ _, ?_⟩⟩
    have := isIso_localHomologyPointClass_of_isClopen (ModuleCat.of k k) hclopen
    rw [ModuleCat.span_singleton_apply_eq_top_iff, ModuleCat.span_singleton_apply_eq_top_iff]
    exact Ideal.span_singleton_one
  | succ m => exact exists_isCubicalRepresentative_ofCube_span_eq_top_succ hn hι q

/-! ### Change of coefficients -/

/-- **Change of coefficients carries fundamental classes to fundamental classes.** Let `X` be a
`T₁` space and `B ⊆ X` a subspace whose complement is the image of an open embedding `ι : M → X`
of a space charted on a normed space of dimension `n`. If `ν` is a fundamental class of
`Hₙ(X, B; k)` relative to `B`, then for every ring homomorphism `φ : k →+* k'` its image
`φ_* ν` in `Hₙ(X, B; k')` is a fundamental class relative to `B`. For `φ = ℤ →+* R`, the
integral fundamental class of an oriented manifold relative to its boundary gives its
fundamental class with coefficients in `R`. -/
theorem IsFundamentalClassRel.cubicalHomologyMapRingHom {X : TopCat.{u}} [T1Space X]
    {M : Type u} [TopologicalSpace M] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n) {ι : M → X}
    (hι : IsOpenEmbedding ι) {B : Set X} (hιB : range ι = Bᶜ) (φ : k →+* k')
    {ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology n} (hν : IsFundamentalClassRel ν) :
    IsFundamentalClassRel ((TopPair.ofSubset B).cubicalHomologyMapRingHom φ n ν) := by
  rw [isFundamentalClassRel_iff_span_homologyMap_eq_top] at hν ⊢
  intro r hr
  obtain ⟨q, rfl⟩ : r ∈ range ι := hιB ▸ hr
  obtain ⟨c, hc⟩ := exists_isCubicalRepresentative_ofCube_span_eq_top hn hι q
  obtain ⟨γ, hγ, -⟩ := hc k
  obtain ⟨γ', hγ', hspan⟩ := hc k'
  -- Over `k`, the class of the cube is a multiple of the local image of `ν`.
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((hν _ hr).symm ▸ Submodule.mem_top :
    γ ∈ k ∙ (HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap k
      (TopPair.ofSubsetMap (𝟙 X) (subset_compl_singleton_iff.2 hr))) n).hom ν)
  -- Change of coefficients carries the class of the cube over `k` to its class over `k'`.
  have hφγ := TopPair.cubicalHomologyMapRingHom_eq_of_isCubicalRepresentative φ hγ
    (by rwa [NormalizedCubicalChain.mapRingHom_ofCube])
  rw [← ha, map_smulₛₗ,
    TopPair.cubicalHomologyMapRingHom_homologyMap] at hφγ
  rw [eq_top_iff, ← hspan, ← hφγ]
  exact Submodule.span_singleton_smul_le _ _ _

end TauCeti
