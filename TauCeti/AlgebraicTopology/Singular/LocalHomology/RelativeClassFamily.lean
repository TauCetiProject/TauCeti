/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
public import Mathlib.Topology.Sets.Compacts

import TauCeti.Topology.Sets.Compacts

/-!
# Compatible families of relative homology classes along compact sets

Let `M` be a space and `N` a module over a ring `Λ`. A *compatible family of relative classes* of
degree `n` (`TauCeti.RelativeClassFamily N M n`) consists of a class `μ_K ∈ Hₙ(M, M ∖ K; N)` for
every compact `K ⊆ M`, such that `μ_L` restricts to `μ_K` whenever `K ⊆ L`. It is what is needed to
define the duality map `Hᵖ_c(M) ⟶ H_{n-p}(M)` by capping with `μ_K` on the classes supported in
`K`. There are two sources of such families.

* An absolute class `μ ∈ Hₙ(M; N)` has an image in `Hₙ(M, M ∖ K; N)` for every compact `K`
  (`TauCeti.RelativeClassFamily.ofHomology`). For a noncompact `n`-manifold and nonzero
  coefficients, no class of `Hₙ(M; N)` is a fundamental class, but for a compact manifold the family
  recovers `μ`, as its value along all of `M`.
* An orientation of a manifold has a fundamental class along every compact set
  (`TauCeti.HomologicalOrientation.relativeClassFamily`).

A family on a Hausdorff space is pulled back along an open embedding `j : U → M` by excision
(`TauCeti.RelativeClassFamily.comap`): `j_*` is an isomorphism
`Hₙ(U, U ∖ K; N) ≅ Hₙ(M, M ∖ j(K); N)`, and the class of the pullback along `K` is the one carried
to `μ_{j(K)}`. This is the restriction of the family when `U` is an open subset of `M`. For the
family of an orientation it is the family of the pulled-back orientation
(`TauCeti.HomologicalOrientation.relativeClassFamily_comap`).

The family is *generating* (`TauCeti.RelativeClassFamily.IsGenerating`) if its class along every
point `x` generates the local homology `Hₙ(M, M ∖ {x}; N)`. The family of an absolute class is
generating exactly when the class is a fundamental class
(`TauCeti.RelativeClassFamily.isGenerating_ofHomology_iff`), the family of an orientation always is
(`TauCeti.HomologicalOrientation.isGenerating_relativeClassFamily`), and the property passes to
pullbacks along open embeddings (`TauCeti.RelativeClassFamily.IsGenerating.comap`). Under an open
embedding `j : U → F` into a T₁ space, the class of a generating family along a compact `K ⊆ U`
goes to a class that restricts to a generator of the local homology at every point of `j(K)`
(`TauCeti.RelativeClassFamily.IsGenerating.span_localHomologyRestriction_localHomologyMap_eq_top`).
Negating a family commutes with `ofHomology` and `comap`, and does not change whether it is
generating (`TauCeti.RelativeClassFamily.isGenerating_neg_iff`).

## Main definitions

* `TauCeti.RelativeClassFamily`: a compatible family of classes in `Hₙ(M, M ∖ K; N)`, for `K`
  compact.
* `TauCeti.RelativeClassFamily.ofHomology`: the family of images of an absolute class.
* `TauCeti.RelativeClassFamily.comap`: the pullback along an open embedding.
* `TauCeti.RelativeClassFamily.IsGenerating`: the class along every point generates the local
  homology there.
* `TauCeti.HomologicalOrientation.relativeClassFamily`: the fundamental classes of an orientation
  along compact sets.

## Main results

* `TauCeti.RelativeClassFamily.eq_comap_iff`: the pullback along `j` is characterized by
  `j_* ν_K = μ_{j(K)}`.
* `TauCeti.RelativeClassFamily.comap_comap_of_comp_eq`, `TauCeti.RelativeClassFamily.comap_id`:
  pulling back is functorial.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Lemma 3.27 and the definition of the duality map before Theorem 3.35.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Topology Set

universe w

namespace TauCeti

variable {Λ : Type w} [Ring Λ]

/-- **A compatible family of relative classes** of degree `n` on a space `M`, with coefficients in
a module `N`: a class in `Hₙ(M, M ∖ K; N)` for every compact `K ⊆ M`, such that the class along `L`
restricts to the class along every compact `K ⊆ L`. -/
structure RelativeClassFamily (N : ModuleCat.{w} Λ) (M : Type w) [TopologicalSpace M]
    (n : ℕ) where
  /-- The class along a compact set. -/
  toFun (K : Compacts M) : (localHomology N (K : Set M) n : ModuleCat.{w} Λ)
  /-- The classes are compatible with restriction. -/
  localHomologyRestriction_toFun' {K L : Compacts M} (h : K ≤ L) :
    localHomologyRestriction N (SetLike.coe_subset_coe.2 h) n (toFun L) = toFun K

namespace RelativeClassFamily

variable {N : ModuleCat.{w} Λ} {M U V : Type w} [TopologicalSpace M] [TopologicalSpace U]
  [TopologicalSpace V] {n : ℕ}

instance : DFunLike (RelativeClassFamily N M n) (Compacts M)
    (fun K ↦ (localHomology N (K : Set M) n : ModuleCat.{w} Λ)) where
  coe := toFun
  coe_injective μ ν h := by
    cases μ
    cases ν
    congr

/-- The coercion of a family built from its classes is the function giving those classes. -/
@[simp]
theorem coe_mk (f : (K : Compacts M) → (localHomology N (K : Set M) n : ModuleCat.{w} Λ))
    (h : ∀ {K L : Compacts M} (h : K ≤ L),
      localHomologyRestriction N (SetLike.coe_subset_coe.2 h) n (f L) = f K) :
    ⇑(⟨f, h⟩ : RelativeClassFamily N M n) = f :=
  (rfl)

/-- Two families with the same class along every compact set are equal. -/
@[ext]
theorem ext {μ ν : RelativeClassFamily N M n} (h : ∀ K, μ K = ν K) : μ = ν :=
  DFunLike.ext _ _ h

/-- The class along `L` restricts to the class along every compact `K ⊆ L`. -/
@[simp]
theorem localHomologyRestriction_apply (μ : RelativeClassFamily N M n) {K L : Compacts M}
    (h : K ≤ L) :
    localHomologyRestriction N (SetLike.coe_subset_coe.2 h) n (μ L) = μ K :=
  μ.localHomologyRestriction_toFun' h

/-- The family of the negatives of the classes of a family. -/
instance : Neg (RelativeClassFamily N M n) where
  neg μ :=
    { toFun K := -μ K
      localHomologyRestriction_toFun' h := by
        rw [map_neg, μ.localHomologyRestriction_apply h] }

/-- The class of `-μ` along `K` is the negative of that of `μ`. -/
@[simp]
theorem neg_apply (μ : RelativeClassFamily N M n) (K : Compacts M) : (-μ) K = -μ K :=
  (rfl)

/-! ### The family of an absolute class -/

/-- **The family of an absolute class** `μ ∈ Hₙ(M; N)`: its images in `Hₙ(M, M ∖ K; N)`. -/
def ofHomology (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} Λ)) :
    RelativeClassFamily N M n where
  toFun K := localHomologyRestriction N (subset_univ (K : Set M)) n
    (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
      (C := ModuleCat.{w} Λ) N n).hom μ)
  localHomologyRestriction_toFun' h := by
    rw [localHomologyRestriction_comp_apply]

/-- The class along `K` of the family of `μ` is the restriction to `K` of the image of `μ` in
`Hₙ(M, M ∖ M; N)`. -/
theorem ofHomology_apply (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} Λ))
    (K : Compacts M) :
    ofHomology μ K = localHomologyRestriction N (subset_univ (K : Set M)) n
      (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
        (C := ModuleCat.{w} Λ) N n).hom μ) :=
  (rfl)

/-- On a compact space, the class along `M` of the family of `μ` is the image of `μ` in
`Hₙ(M, M ∖ M; N)`. -/
theorem ofHomology_top [CompactSpace M]
    (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} Λ)) :
    ofHomology μ ⊤ = ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
      (C := ModuleCat.{w} Λ) N n).hom μ := by
  rw [ofHomology_apply]
  exact (ConcreteCategory.congr_hom (localHomologyRestriction_refl N (univ : Set M) n) _).trans
    (ConcreteCategory.id_apply _)

/-- The family of `-μ` is the negative of the family of `μ`. -/
@[simp]
theorem ofHomology_neg (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} Λ)) :
    ofHomology (-μ) = -ofHomology μ :=
  ext fun K ↦ by
    rw [neg_apply, ofHomology_apply, ofHomology_apply, ← map_neg]
    -- The quotient map starts at the homology of the pair's total space, which is the homology of
    -- `M` only by definition, so `map_neg` cannot rewrite it.
    exact congrArg _ (map_neg _ μ)

/-! ### Pulling back along open embeddings -/

section Comap

variable [T2Space M]

private theorem isIso_localHomologyMap_map (N : ModuleCat.{w} Λ) (n : ℕ) {j : C(U, M)}
    (hj : IsOpenEmbedding j) (K : Compacts U) :
    IsIso (localHomologyMap (A := ModuleCat.{w} Λ) N j
      (Compacts.preimage_map j.continuous hj.injective K).subset n) :=
  isIso_localHomologyMap N j hj (Compacts.preimage_map j.continuous hj.injective K)
    (K.map j j.continuous).isCompact.isClosed
    ((Compacts.coe_map _ K).subset.trans (image_subset_range j K)) n

/-- **The pullback of a family along an open embedding** `j : U → M`: its class along a compact
`K ⊆ U` is the one carried by the excision isomorphism `Hₙ(U, U ∖ K; N) ≅ Hₙ(M, M ∖ j(K); N)` to
the class along `j(K)`. -/
def comap (μ : RelativeClassFamily N M n) {j : U → M} (hj : IsOpenEmbedding j) :
    RelativeClassFamily N U n where
  toFun K :=
    haveI := isIso_localHomologyMap_map N n (j := ⟨j, hj.continuous⟩) hj K
    inv (localHomologyMap (A := ModuleCat.{w} Λ) N ⟨j, hj.continuous⟩
      (Compacts.preimage_map hj.continuous hj.injective K).subset n) (μ (K.map j hj.continuous))
  localHomologyRestriction_toFun' {K L} h := by
    have := isIso_localHomologyMap_map N n (j := ⟨j, hj.continuous⟩) hj K
    have := isIso_localHomologyMap_map N n (j := ⟨j, hj.continuous⟩) hj L
    have hKL : K.map j hj.continuous ≤ L.map j hj.continuous := image_mono h
    apply (ConcreteCategory.bijective_of_isIso (localHomologyMap (A := ModuleCat.{w} Λ) N
      ⟨j, hj.continuous⟩ (Compacts.preimage_map hj.continuous hj.injective K).subset n)).1
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply,
      localHomologyRestriction_comp_localHomologyMap,
      ← localHomologyMap_comp_localHomologyRestriction N ⟨j, hj.continuous⟩
        (SetLike.coe_subset_coe.2 hKL)
        (Compacts.preimage_map hj.continuous hj.injective L).subset,
      IsIso.inv_hom_id_assoc]
    exact μ.localHomologyRestriction_apply hKL

/-- An open embedding `j` carries the class along `K` of the pullback of `μ` to the class of `μ`
along every compact `L` with `j ⁻¹' L ⊆ K` that is contained in `j(K)`. -/
theorem localHomologyMap_comap_of_le (μ : RelativeClassFamily N M n) {j : C(U, M)}
    (hj : IsOpenEmbedding j) {K : Compacts U} {L : Compacts M} (hL : L ≤ K.map j j.continuous)
    (h : j ⁻¹' (L : Set M) ⊆ K) :
    localHomologyMap N j h n (μ.comap hj K) = μ L := by
  have := isIso_localHomologyMap_map N n hj K
  rw [← localHomologyMap_comp_localHomologyRestriction N j (SetLike.coe_subset_coe.2 hL)
    (Compacts.preimage_map hj.continuous hj.injective K).subset, ConcreteCategory.comp_apply]
  refine (congrArg _ ?_).trans (μ.localHomologyRestriction_apply hL)
  exact IsIso.inv_hom_id_apply (localHomologyMap (A := ModuleCat.{w} Λ) N j
    (Compacts.preimage_map hj.continuous hj.injective K).subset n) _

/-- An open embedding `j` carries the class along `K` of the pullback of `μ` to the class of `μ`
along `j(K)`. -/
theorem localHomologyMap_comap (μ : RelativeClassFamily N M n) {j : C(U, M)}
    (hj : IsOpenEmbedding j) (K : Compacts U) :
    localHomologyMap N j (T := (K.map j j.continuous : Set M))
      (hj.injective.preimage_image K).subset n (μ.comap hj K) = μ (K.map j j.continuous) :=
  μ.localHomologyMap_comap_of_le hj le_rfl _

/-- **Characterization of the pullback**: a family `ν` on `U` is the pullback of `μ` along the open
embedding `j` exactly when `j` carries its class along every compact `K` to the class of `μ`
along `j(K)`. -/
theorem eq_comap_iff {μ : RelativeClassFamily N M n} {j : C(U, M)} (hj : IsOpenEmbedding j)
    {ν : RelativeClassFamily N U n} :
    ν = μ.comap hj ↔ ∀ K : Compacts U,
      localHomologyMap N j (T := (K.map j j.continuous : Set M))
        (hj.injective.preimage_image K).subset n (ν K) = μ (K.map j j.continuous) := by
  refine ⟨by rintro rfl; exact μ.localHomologyMap_comap hj, fun h ↦ ext fun K ↦ ?_⟩
  have := isIso_localHomologyMap_map N n hj K
  exact (ConcreteCategory.bijective_of_isIso (localHomologyMap (A := ModuleCat.{w} Λ) N j
    (Compacts.preimage_map hj.continuous hj.injective K).subset n)).1
      ((h K).trans (μ.localHomologyMap_comap hj K).symm)

/-- Pulling back along `j'` and then along `j` is pulling back along their composite `k`. -/
theorem comap_comap_of_comp_eq [T2Space U] (μ : RelativeClassFamily N M n) {j' : U → M}
    {j : V → U} {k : V → M} (hj' : IsOpenEmbedding j') (hj : IsOpenEmbedding j)
    (hk : IsOpenEmbedding k) (h : j' ∘ j = k) :
    (μ.comap hj').comap hj = μ.comap hk := by
  subst h
  let f : C(V, U) := ⟨j, hj.continuous⟩
  let g : C(U, M) := ⟨j', hj'.continuous⟩
  refine (eq_comap_iff (j := g.comp f) hk).2 fun K ↦ ?_
  have hK : K.map (g.comp f) (g.comp f).continuous = (K.map f f.continuous).map g g.continuous :=
    Compacts.map_comp g f g.continuous f.continuous K
  have hg : g ⁻¹' (K.map (g.comp f) (g.comp f).continuous : Set M) ⊆ K.map f f.continuous := by
    rw [hK]
    exact (Compacts.preimage_map hj'.continuous hj'.injective _).subset
  rw [← localHomologyMap_comp N f g (Compacts.preimage_map hj.continuous hj.injective K).subset hg,
    ConcreteCategory.comp_apply]
  exact (congrArg _ ((μ.comap hj').localHomologyMap_comap (j := f) hj K)).trans
    (μ.localHomologyMap_comap_of_le (j := g) hj' hK.le hg)

/-- Pulling back along `j'` and then along `j` is pulling back along `j' ∘ j`. -/
@[simp]
theorem comap_comap [T2Space U] (μ : RelativeClassFamily N M n) {j' : U → M} {j : V → U}
    (hj' : IsOpenEmbedding j') (hj : IsOpenEmbedding j) :
    (μ.comap hj').comap hj = μ.comap (hj'.comp hj) :=
  μ.comap_comap_of_comp_eq hj' hj _ rfl

/-- Restricting a family to an open `W` and then to an open `V ⊆ W`, along the inclusion `V ⟶ W` in
`Opens (TopCat.of M)`, is restricting it to `V`. -/
theorem comap_comap_toTopCat_map (μ : RelativeClassFamily N M n) {V W : Opens (TopCat.of M)}
    (f : V ⟶ W) :
    (μ.comap W.isOpenEmbedding).comap (Opens.isOpenEmbedding_toTopCat_map f) =
      μ.comap V.isOpenEmbedding :=
  μ.comap_comap_of_comp_eq _ _ _ (funext fun _ ↦ rfl)

/-- Pulling back along the identity changes nothing. -/
@[simp]
theorem comap_id (μ : RelativeClassFamily N M n) : μ.comap IsOpenEmbedding.id = μ := by
  refine ((eq_comap_iff (j := ContinuousMap.id M) IsOpenEmbedding.id).2 fun K ↦ ?_).symm
  have hK : K.map (ContinuousMap.id M) (ContinuousMap.id M).continuous ≤ K := (Compacts.map_id K).le
  exact (ConcreteCategory.congr_hom (localHomologyMap_id N (SetLike.coe_subset_coe.2 hK) n)
    (μ K)).trans (μ.localHomologyRestriction_apply hK)

/-- Pulling back commutes with negation. -/
@[simp]
theorem comap_neg (μ : RelativeClassFamily N M n) {j : U → M} (hj : IsOpenEmbedding j) :
    (-μ).comap hj = -μ.comap hj :=
  ((eq_comap_iff (j := ⟨j, hj.continuous⟩) hj).2 fun K ↦ by
    rw [neg_apply, map_neg, localHomologyMap_comap, neg_apply]).symm

end Comap

/-! ### Generating families -/

/-- A family is **generating** if, for every point `x`, its class along `{x}` generates the local
homology `Hₙ(M, M ∖ {x}; N)`. -/
def IsGenerating (μ : RelativeClassFamily N M n) : Prop :=
  ∀ x : M, Submodule.span Λ {μ {x}} = ⊤

theorem isGenerating_iff {μ : RelativeClassFamily N M n} :
    μ.IsGenerating ↔ ∀ x : M, Submodule.span Λ {μ {x}} = ⊤ :=
  Iff.rfl

/-- The family of an absolute class is generating exactly when the class is a fundamental class. -/
@[simp]
theorem isGenerating_ofHomology_iff
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology N n : ModuleCat.{w} Λ)} :
    (ofHomology μ).IsGenerating ↔ IsFundamentalClass μ := by
  rw [isGenerating_iff, isFundamentalClass_iff]
  refine forall_congr' fun x ↦ ?_
  rw [singularHomologyToLocalHomology_apply, ofHomology_apply]

/-- Negating a family does not change whether it is generating. -/
@[simp]
theorem isGenerating_neg_iff {μ : RelativeClassFamily N M n} :
    (-μ).IsGenerating ↔ μ.IsGenerating := by
  simp only [isGenerating_iff, neg_apply, ← Set.neg_singleton, Submodule.span_neg]

/-- The pullback of a generating family along an open embedding is generating. -/
theorem IsGenerating.comap [T2Space M] {μ : RelativeClassFamily N M n} (hμ : μ.IsGenerating)
    {j : U → M} (hj : IsOpenEmbedding j) : (μ.comap hj).IsGenerating := fun x ↦ by
  let f : C(U, M) := ⟨j, hj.continuous⟩
  have hx : f ⁻¹' (({f x} : Compacts M) : Set M) ⊆ ({x} : Compacts U) := fun y hy ↦
    hj.injective hy
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding N f hj (a := x) rfl hx n
  let e := (asIso (localHomologyMap (A := ModuleCat.{w} Λ) N f hx n)).toLinearEquiv
  refine (e.span_singleton_apply_eq_top_iff (x := μ.comap hj {x})).1 ?_
  have he : e (μ.comap hj {x}) = μ {f x} :=
    μ.localHomologyMap_comap_of_le (j := f) hj (Compacts.map_singleton _ x).ge hx
  rw [he]
  exact hμ (f x)

/-- An open embedding `j : U → F` carries the class of a generating family along a compact `K` to a
class that restricts to a generator of the local homology at every point `j u` of a set `T` with
`j ⁻¹' T ⊆ K`. -/
theorem IsGenerating.span_localHomologyRestriction_localHomologyMap_eq_top {F : Type w}
    [TopologicalSpace F] [T1Space F] {μ : RelativeClassFamily N U n} (hμ : μ.IsGenerating)
    {j : C(U, F)} (hj : IsOpenEmbedding j) {K : Compacts U} {T : Set F} {u : U}
    (hT : j ⁻¹' T ⊆ K) (huT : j u ∈ T) :
    Submodule.span Λ {(localHomologyRestriction N (singleton_subset_iff.2 huT) n
      (localHomologyMap N j hT n (μ K)))} = ⊤ := by
  have hu : u ∈ K := hT huT
  have hx : j ⁻¹' {j u} ⊆ {u} := fun v hv ↦ hj.injective hv
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding N j hj (a := u) rfl hx n
  let E := (asIso (localHomologyMap (A := ModuleCat.{w} Λ) N j hx n)).toLinearEquiv
  -- The restriction to `j u` is the image of the class of `μ` at `u`.
  have hc := ConcreteCategory.congr_hom
    ((localHomologyMap_comp_localHomologyRestriction N j (singleton_subset_iff.2 huT)
      hT n).trans (localHomologyRestriction_comp_localHomologyMap N j
        (singleton_subset_iff.2 hu) hx n).symm) (μ K)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    μ.localHomologyRestriction_apply (K := {u}) (singleton_subset_iff.2 hu)] at hc
  rw [hc]
  exact E.span_singleton_apply_eq_top_iff.2 (isGenerating_iff.1 hμ u)

end RelativeClassFamily

/-! ### The family of an orientation -/

namespace HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} (o : HomologicalOrientation M E n)
  (hn : Module.finrank ℝ E = n)

/-- **The family of an orientation**: the fundamental classes of `M` along its compact subsets. -/
def relativeClassFamily : RelativeClassFamily (ModuleCat.of ℤ (ULift.{0} ℤ)) M n where
  toFun K := o.fundamentalClassOn hn K.isCompact
  localHomologyRestriction_toFun' {K L} h :=
    o.localHomologyRestriction_fundamentalClassOn_of_subset hn L.isCompact K.isCompact
      (SetLike.coe_subset_coe.2 h)

/-- The class of the family of `o` along `K` is the fundamental class along `K`. -/
@[simp]
theorem relativeClassFamily_apply (K : Compacts M) :
    o.relativeClassFamily hn K = o.fundamentalClassOn hn K.isCompact :=
  (rfl)

/-- Reversing the orientation negates the family. -/
@[simp]
theorem relativeClassFamily_neg : (-o).relativeClassFamily hn = -o.relativeClassFamily hn :=
  RelativeClassFamily.ext fun K ↦ by simp

/-- The family of the pulled-back orientation is the pullback of the family. -/
@[simp]
theorem relativeClassFamily_comap {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace E U]
    {j : U → M} (hj : IsOpenEmbedding j) :
    (o.comap hj).relativeClassFamily hn = (o.relativeClassFamily hn).comap hj :=
  (RelativeClassFamily.eq_comap_iff (j := ⟨j, hj.continuous⟩) hj).2 fun K ↦
    o.localHomologyMap_fundamentalClassOn_comap hn (j := ⟨j, hj.continuous⟩) hj K.isCompact

/-- The family of an orientation is generating. -/
theorem isGenerating_relativeClassFamily : (o.relativeClassFamily hn).IsGenerating := fun x ↦ by
  rw [relativeClassFamily_apply]
  exact (congrArg (fun y ↦ Submodule.span ℤ {y} = ⊤)
    (o.fundamentalClassOn_singleton hn x isCompact_singleton)).mpr
      ((isLocalOrientation_iff_span_eq_top x n _).1 (o x).property)

/-- On a compact manifold the family of an orientation is that of its fundamental class. -/
theorem ofHomology_fundamentalClass [CompactSpace M] :
    RelativeClassFamily.ofHomology (o.fundamentalClass hn) = o.relativeClassFamily hn :=
  RelativeClassFamily.ext fun K ↦ by
    rw [RelativeClassFamily.ofHomology_apply,
      o.singularHomologyπ_fundamentalClass hn isCompact_univ, relativeClassFamily_apply]
    exact o.localHomologyRestriction_fundamentalClassOn_of_subset hn isCompact_univ K.isCompact _

end HomologicalOrientation

end TauCeti
