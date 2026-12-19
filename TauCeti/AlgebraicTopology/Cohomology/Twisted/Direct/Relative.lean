/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback
public import TauCeti.AlgebraicTopology.Singular.Twisted.Relative

/-!
# Relative singular cochains with values in a local system

Let `(X, A)` be a topological pair and `L` a local coefficient system of `R`-modules on `X`. A
singular cochain of `X` with values in `L` (`TauCeti.LocalCoefficientSystem.cochainComplex`)
assigns to every singular simplex `σ` of `X` an element of the fibre of `L` at the initial vertex
of `σ`. Restricting it to the simplices of `A` gives a cochain of `A` with values in the
restriction `L|A` (`TopPair.subspaceSystem`). The **relative cochains** of `(X, A)` with values in
`L` are the kernel of this restriction (`TopPair.directCochainComplex`): the cochains of `X` that
vanish on every simplex of `A` (`TopPair.exists_directCochainComplexι_f_apply_eq_iff`).

Since `A ⊆ X` is an embedding, the simplices of `A` are among those of `X`, and every cochain of `A`
extends to `X` by zero on the other simplices; restriction is therefore surjective in every degree
(`TauCeti.LocalCoefficientSystem.cochainComplexPullback_f_surjective`). So the sequence

`0 ⟶ C*(X, A; L) ⟶ C*(X; L) ⟶ C*(A; L|A) ⟶ 0`

is short exact (`TopPair.shortExact_directCochainComplexShortComplex`), with no hypothesis on the
fibres of `L`, and its long exact cohomology sequence is the long exact sequence of the pair
`⋯ ⟶ Hⁿ(X, A; L) ⟶ Hⁿ(X; L) ⟶ Hⁿ(A; L|A) ⟶ Hⁿ⁺¹(X, A; L) ⟶ ⋯`
(`TopPair.directCohomologyδ`, `TopPair.directCohomology_exact_relative`,
`TopPair.directCohomology_exact_space` and `TopPair.directCohomology_exact_subspace`). All of it
is natural in the local coefficient system (`TopPair.directCohomologyδ_naturality_coefficient`).

Unlike `TopPair.twistedCochainComplex`, which applies `Hom(-, M)` to the relative twisted chains
and so has coefficients in the dual of `L`, the cochains here take values in `L` itself. These are
the cochains whose cohomology is the cohomology `H^p(B; ℋ)` of a base with values in a local system
`ℋ`, such as the fibre cohomology of a fibration; relative cohomology of skeletal pairs gives the
cellular cochains with values in a local system
(`TauCeti.directCellularCochainComplex`).

## Main declarations

* `TopPair.directCochainComplex`: the relative singular cochain complex of a pair with values in
  `L`.
* `TopPair.directCochainComplexι`: its inclusion into the cochains of the ambient space.
* `TopPair.directCochainComplexCoefficientMap`: change of local coefficient system.
* `TopPair.shortExact_directCochainComplexShortComplex`: the cochain sequence of the pair is short
  exact.
* `TopPair.directCohomology`, `TopPair.directCohomologyπ` and `TopPair.directCohomologyδ`: relative
  cohomology, the map to absolute cohomology and the connecting morphism of the pair.
* `TopPair.directCochainComplexι_ofSubset_univ` and `TopPair.directCohomologyπ_ofSubset_univ`: the
  relative cochains of `(X, X)` vanish, and so does the map `Hⁿ(X, X; L) ⟶ Hⁿ(X; L)`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.H, for cohomology with local coefficients and its
  long exact sequence of a pair.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem
open scoped Simplicial

universe u v w

namespace TopPair

variable {R : Type u} [Ring R] (P : TopPair.{v})
  (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)

/-- The relative singular cochain complex of a topological pair `(X, A)` with values in a local
coefficient system `L` on `X`: the kernel of the restriction of cochains from `X` to `A`. -/
def directCochainComplex : CochainComplex (ModuleCat.{max v w} R) ℕ :=
  kernel (cochainComplexPullback P.map L)

/-- The inclusion of the relative cochains of a pair into the cochains of its ambient space. -/
def directCochainComplexι : P.directCochainComplex L ⟶ L.cochainComplex :=
  kernel.ι _

instance mono_directCochainComplexι : Mono (P.directCochainComplexι L) :=
  inferInstanceAs (Mono (kernel.ι _))

/-- Relative cochains restrict to zero on the subspace. -/
@[reassoc (attr := simp)]
lemma directCochainComplexι_comp_cochainComplexPullback :
    P.directCochainComplexι L ≫ cochainComplexPullback P.map L = 0 :=
  kernel.condition _

/-- The relative cochains are the kernel of the restriction to the subspace. -/
def isLimitKernelForkDirectCochainComplexι :
    IsLimit (KernelFork.ofι _ (P.directCochainComplexι_comp_cochainComplexPullback L)) :=
  kernelIsKernel _

/-- The cochain sequence `C*(X, A; L) ⟶ C*(X; L) ⟶ C*(A; L|A)` of a topological pair. -/
abbrev directCochainComplexShortComplex : ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk _ _ (P.directCochainComplexι_comp_cochainComplexPullback L)

/-- The cochain sequence `0 ⟶ C*(X, A; L) ⟶ C*(X; L) ⟶ C*(A; L|A) ⟶ 0` of a topological pair is
short exact. -/
lemma shortExact_directCochainComplexShortComplex :
    (P.directCochainComplexShortComplex L).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (P.isLimitKernelForkDirectCochainComplexι L)

/-- The inclusion of the relative cochains into the cochains of the ambient space is injective in
every degree. -/
theorem directCochainComplexι_f_injective (n : ℕ) :
    Function.Injective ((P.directCochainComplexι L).f n).hom :=
  (ModuleCat.mono_iff_injective _).1
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (P.shortExact_directCochainComplexShortComplex L) n).mono_f

/-- **Relative cochains are the cochains restricting to zero on the subspace**: a cochain of `X`
with values in `L` comes from a relative cochain of `(X, A)` exactly when its restriction to `A` is
zero. -/
theorem exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback (n : ℕ)
    (c : L.cochainComplex.X n) :
    (∃ c', (P.directCochainComplexι L).f n c' = c) ↔
      (cochainComplexPullback P.map L).f n c = 0 := by
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨c', rfl⟩
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
      directCochainComplexι_comp_cochainComplexPullback]
    simp
  · have h := (ShortComplex.moduleCat_exact_iff _).1
      (((HomologicalComplex.exact_iff_degreewise_exact _).1
        (P.shortExact_directCochainComplexShortComplex L).exact) n)
    simp only [ShortComplex.map_f, ShortComplex.map_g, HomologicalComplex.eval_map] at h
    exact h c hc

/-- **Relative cochains are the cochains vanishing on the subspace**: a cochain of `X` with values
in `L` comes from a relative cochain of `(X, A)` exactly when it vanishes on every simplex of
`A`. -/
theorem exists_directCochainComplexι_f_apply_eq_iff (n : ℕ) (c : L.cochainComplex.X n) :
    (∃ c', (P.directCochainComplexι L).f n c' = c) ↔
      ∀ σ : (TopCat.toSSet.obj P.snd) _⦋n⦌,
        cochainComplexEval L n ((TopCat.toSSet.map P.map).app _ σ) c = 0 := by
  rw [P.exists_directCochainComplexι_f_apply_eq_iff_cochainComplexPullback]
  refine ⟨fun h σ ↦ ?_, fun hc ↦ cochainComplex_ext _ fun σ ↦ ?_⟩
  · rw [← cochainComplexPullback_eval, h]
    exact map_zero _
  · rw [cochainComplexPullback_eval, hc σ]
    exact (map_zero _).symm

/-- The relative singular cohomology of a topological pair `(X, A)` in degree `n`, with values in
a local coefficient system on `X`. -/
abbrev directCohomology (n : ℕ) : ModuleCat.{max v w} R :=
  (P.directCochainComplex L).homology n

/-- The map `Hⁿ(X, A; L) ⟶ Hⁿ(X; L)` from relative to absolute cohomology with values in `L`. -/
abbrev directCohomologyπ (n : ℕ) : P.directCohomology L n ⟶ L.cohomology n :=
  HomologicalComplex.homologyMap (P.directCochainComplexι L) n

/-- The connecting morphism `Hⁿ(A; L|A) ⟶ Hᵐ(X, A; L)` of the long exact sequence of a topological
pair, where `n + 1 = m`. -/
abbrev directCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    (P.subspaceSystem L).cohomology n ⟶ P.directCohomology L m :=
  (P.shortExact_directCochainComplexShortComplex L).δ n m (by simpa)

@[reassoc (attr := simp)]
lemma directCohomologyπ_comp_cohomologyPullback (n : ℕ) :
    P.directCohomologyπ L n ≫ cohomologyPullback P.map L n = 0 := by
  rw [cohomologyPullback_eq, ← HomologicalComplex.homologyMap_comp,
    directCochainComplexι_comp_cochainComplexPullback, HomologicalComplex.homologyMap_zero]

@[reassoc (attr := simp)]
lemma cohomologyPullback_comp_directCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    cohomologyPullback P.map L n ≫ P.directCohomologyδ L n m h = 0 := by
  rw [cohomologyPullback_eq]
  exact (P.shortExact_directCochainComplexShortComplex L).comp_δ n m (by simpa)

@[reassoc (attr := simp)]
lemma directCohomologyδ_comp_directCohomologyπ (n m : ℕ) (h : n + 1 = m := by lia) :
    P.directCohomologyδ L n m h ≫ P.directCohomologyπ L m = 0 :=
  (P.shortExact_directCochainComplexShortComplex L).δ_comp n m (by simpa)

/-- Exactness at relative cohomology: `Hⁿ(A; L|A) ⟶ Hᵐ(X, A; L) ⟶ Hᵐ(X; L)` is exact for
`n + 1 = m`. -/
lemma directCohomology_exact_relative (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (P.directCohomologyδ_comp_directCohomologyπ L n m h)).Exact :=
  (P.shortExact_directCochainComplexShortComplex L).homology_exact₁ n m (by simpa)

/-- Exactness at absolute cohomology: `Hⁿ(X, A; L) ⟶ Hⁿ(X; L) ⟶ Hⁿ(A; L|A)` is exact. -/
lemma directCohomology_exact_space (n : ℕ) :
    (ShortComplex.mk _ _ (P.directCohomologyπ_comp_cohomologyPullback L n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((P.shortExact_directCochainComplexShortComplex L).homology_exact₂ n)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
    (by simp [cohomologyPullback_eq])

/-- Exactness at the cohomology of the subspace: `Hⁿ(X; L) ⟶ Hⁿ(A; L|A) ⟶ Hᵐ(X, A; L)` is exact
for `n + 1 = m`. -/
lemma directCohomology_exact_subspace (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (P.cohomologyPullback_comp_directCohomologyδ L n m h)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((P.shortExact_directCochainComplexShortComplex L).homology_exact₃ n m (by simpa))
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [cohomologyPullback_eq]) (by simp)

/-- **The relative cochains of `(X, X)` vanish**: a cochain vanishing on every simplex of a subset
`S = X` is zero, so the inclusion of the relative cochains of `(X, S)` is zero. -/
theorem directCochainComplexι_ofSubset_eq_zero_of_eq_univ {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X) {S : Set X} (hS : S = Set.univ) :
    (ofSubset S).directCochainComplexι L = 0 := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  obtain ⟨τ, rfl⟩ := ((ofSubset S).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ σ).2
    (by rw [range_ofSubset_map, hS]; exact Set.subset_univ _)
  rw [HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  exact ((ofSubset S).exists_directCochainComplexι_f_apply_eq_iff L n _).1 ⟨c, rfl⟩ τ

/-- **The map from the relative cohomology of `(X, X)` to absolute cohomology is zero**, for a
subset `S = X`. -/
theorem directCohomologyπ_ofSubset_eq_zero_of_eq_univ {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X) {S : Set X} (hS : S = Set.univ) (n : ℕ) :
    (ofSubset S).directCohomologyπ L n = 0 := by
  rw [directCohomologyπ, directCochainComplexι_ofSubset_eq_zero_of_eq_univ L hS,
    HomologicalComplex.homologyMap_zero]

/-- A cochain of `X` restricting to zero on `W` restricts to zero on the points of `S` lying in `W`,
read as a subset of `S`. -/
theorem cochainComplexPullback_f_cochainComplexPullback_f_eq_zero {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (S W : Set X) {n : ℕ}
    (c : L.cochainComplex.X n) (hc : (cochainComplexPullback (ofSubset W).map L).f n c = 0) :
    (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal ((↑) ⁻¹' W : Set ↥S)))
        ((ofSubset S).subspaceSystem L)).f n
      ((cochainComplexPullback (ofSubset S).map L).f n c) = 0 := by
  -- The inclusion of the points of `S` lying in `W` into `X` factors through `W`.
  rw [← cochainComplexPullback_comp_f_apply, cochainComplexPullback_comp_f_eq_zero
    (f := TopCat.ofHom (Y := TopCat.of ↥W)
      ⟨fun x : (Subtype.val ⁻¹' W : Set ↥S) ↦ ⟨x.val.val, x.property⟩, by fun_prop⟩)
    (by ext; rfl) L hc, map_zero]

/-- The map from relative to absolute cohomology is a monomorphism in degree zero. -/
instance mono_directCohomologyπ_zero : Mono (P.directCohomologyπ L 0) := by
  let _ : Mono ((P.directCochainComplexι L).f 0) :=
    Functor.map_mono (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) 0) _
  exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 fun i h ↦ by
    rw [ComplexShape.up_Rel] at h
    omega

/-- **The relative cochains of `(X, X)` vanish**: a relative cochain of the pair of `X` and its
subset `X` vanishes on every simplex of the subspace, which are all the simplices of `X`. -/
@[simp]
theorem directCochainComplexι_ofSubset_univ {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X) :
    (ofSubset (Set.univ : Set X)).directCochainComplexι L = 0 := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  obtain ⟨τ, hτ⟩ :=
    ((ofSubset (Set.univ : Set X)).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ σ).2
      (by rw [range_ofSubset_map]; exact Set.subset_univ _)
  rw [← hτ, ((ofSubset (Set.univ : Set X)).exists_directCochainComplexι_f_apply_eq_iff L n _).1
    ⟨c, rfl⟩ τ]
  simp

/-- The map `Hⁿ(X, X; L) ⟶ Hⁿ(X; L)` vanishes. -/
@[simp]
lemma directCohomologyπ_ofSubset_univ {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (n : ℕ) :
    (ofSubset (Set.univ : Set X)).directCohomologyπ L n = 0 := by
  rw [directCohomologyπ, directCochainComplexι_ofSubset_univ, HomologicalComplex.homologyMap_zero]

/-- A class of `Hⁿ(X; L)` coming from `Hⁿ(X, S; L)` with `S = X` vanishes. -/
lemma eq_zero_of_mem_range_directCohomologyπ_ofSubset_univ {X : TopCat.{v}}
    {L : LocalCoefficientSystem.{u, v, max v w} R X} {S : Set X} (hS : S = Set.univ) {n : ℕ}
    {x : L.cohomology n} (hx : x ∈ Set.range ((ofSubset S).directCohomologyπ L n).hom) : x = 0 := by
  subst hS
  obtain ⟨a, rfl⟩ := hx
  simp

section Coefficients

variable {L} {K J : LocalCoefficientSystem.{u, v, max v w} R P.fst}

/-- The cochain map on relative cochains induced by a morphism of local coefficient systems. -/
def directCochainComplexCoefficientMap (η : L ⟶ K) :
    P.directCochainComplex L ⟶ P.directCochainComplex K :=
  kernel.map _ _ (LocalCoefficientSystem.cochainComplexCoefficientMap η)
    (LocalCoefficientSystem.cochainComplexCoefficientMap
      ((LocalCoefficientSystem.pullback P.map.hom).map η))
    (cochainComplexPullback_coefficient_naturality P.map L η).symm

/-- Change of coefficients on relative cochains is change of coefficients on the cochains of the
ambient space. -/
@[reassoc (attr := simp)]
lemma directCochainComplexCoefficientMap_comp_directCochainComplexι (η : L ⟶ K) :
    P.directCochainComplexCoefficientMap η ≫ P.directCochainComplexι K =
      P.directCochainComplexι L ≫ LocalCoefficientSystem.cochainComplexCoefficientMap η :=
  kernel.lift_ι _ _ _

/-- In each degree, inclusion into ambient cochains commutes with change of coefficients. -/
@[reassoc, elementwise (attr := simp)]
lemma directCochainComplexCoefficientMap_f_comp_directCochainComplexι_f (η : L ⟶ K) (n : ℕ) :
    (P.directCochainComplexCoefficientMap η).f n ≫ (P.directCochainComplexι K).f n =
      (P.directCochainComplexι L).f n ≫
        (LocalCoefficientSystem.cochainComplexCoefficientMap η).f n :=
  HomologicalComplex.congr_hom (P.directCochainComplexCoefficientMap_comp_directCochainComplexι η) n

@[simp]
lemma directCochainComplexCoefficientMap_id (L : LocalCoefficientSystem.{u, v, max v w} R P.fst) :
    P.directCochainComplexCoefficientMap (𝟙 L) = 𝟙 _ := by
  rw [← cancel_mono (P.directCochainComplexι L),
    directCochainComplexCoefficientMap_comp_directCochainComplexι,
    LocalCoefficientSystem.cochainComplexCoefficientMap_id, Category.comp_id, Category.id_comp]

@[reassoc]
lemma directCochainComplexCoefficientMap_comp (η : L ⟶ K) (θ : K ⟶ J) :
    P.directCochainComplexCoefficientMap (η ≫ θ) =
      P.directCochainComplexCoefficientMap η ≫ P.directCochainComplexCoefficientMap θ := by
  rw [← cancel_mono (P.directCochainComplexι J),
    directCochainComplexCoefficientMap_comp_directCochainComplexι,
    Category.assoc, directCochainComplexCoefficientMap_comp_directCochainComplexι,
    directCochainComplexCoefficientMap_comp_directCochainComplexι_assoc,
    LocalCoefficientSystem.cochainComplexCoefficientMap_comp]

/-- An isomorphism of local coefficient systems induces an isomorphism of relative cochains. -/
instance isIso_directCochainComplexCoefficientMap (η : L ⟶ K) [IsIso η] :
    IsIso (P.directCochainComplexCoefficientMap η) :=
  ⟨P.directCochainComplexCoefficientMap (inv η), by
    rw [← directCochainComplexCoefficientMap_comp, IsIso.hom_inv_id,
      directCochainComplexCoefficientMap_id], by
    rw [← directCochainComplexCoefficientMap_comp, IsIso.inv_hom_id,
      directCochainComplexCoefficientMap_id]⟩

/-- The morphism between the cochain sequences of a pair induced by a morphism of local coefficient
systems. -/
def directCochainComplexShortComplexCoefficientMap (η : L ⟶ K) :
    P.directCochainComplexShortComplex L ⟶ P.directCochainComplexShortComplex K where
  τ₁ := P.directCochainComplexCoefficientMap η
  τ₂ := LocalCoefficientSystem.cochainComplexCoefficientMap η
  τ₃ := LocalCoefficientSystem.cochainComplexCoefficientMap
    ((LocalCoefficientSystem.pullback P.map.hom).map η)
  comm₁₂ := P.directCochainComplexCoefficientMap_comp_directCochainComplexι η
  comm₂₃ := cochainComplexPullback_coefficient_naturality P.map L η

/-- The first component of the morphism of cochain sequences induced by a morphism of local
coefficient systems is the coefficient map on relative cochains. -/
@[simp]
lemma directCochainComplexShortComplexCoefficientMap_τ₁ (η : L ⟶ K) :
    (P.directCochainComplexShortComplexCoefficientMap η).τ₁ =
      P.directCochainComplexCoefficientMap η := (rfl)

/-- The second component of the morphism of cochain sequences induced by a morphism of local
coefficient systems is the coefficient map on the cochains of the ambient space. -/
@[simp]
lemma directCochainComplexShortComplexCoefficientMap_τ₂ (η : L ⟶ K) :
    (P.directCochainComplexShortComplexCoefficientMap η).τ₂ =
      LocalCoefficientSystem.cochainComplexCoefficientMap η := (rfl)

/-- The third component of the morphism of cochain sequences induced by a morphism of local
coefficient systems is the coefficient map, for the restricted systems, on the cochains of the
subspace. -/
@[simp]
lemma directCochainComplexShortComplexCoefficientMap_τ₃ (η : L ⟶ K) :
    (P.directCochainComplexShortComplexCoefficientMap η).τ₃ =
      LocalCoefficientSystem.cochainComplexCoefficientMap
        ((LocalCoefficientSystem.pullback P.map.hom).map η) := (rfl)

/-- The map on relative cohomology with values in a local system induced by a morphism of local
coefficient systems. -/
abbrev directCohomologyCoefficientMap (η : L ⟶ K) (n : ℕ) :
    P.directCohomology L n ⟶ P.directCohomology K n :=
  HomologicalComplex.homologyMap (P.directCochainComplexCoefficientMap η) n

/-- The identity of a local coefficient system induces the identity on relative cohomology. -/
@[simp]
lemma directCohomologyCoefficientMap_id (L : LocalCoefficientSystem.{u, v, max v w} R P.fst)
    (n : ℕ) : P.directCohomologyCoefficientMap (𝟙 L) n = 𝟙 _ := by
  rw [directCohomologyCoefficientMap, directCochainComplexCoefficientMap_id,
    HomologicalComplex.homologyMap_id]

/-- A composite of morphisms of local coefficient systems induces the composite on relative
cohomology. -/
@[reassoc]
lemma directCohomologyCoefficientMap_comp (η : L ⟶ K) (θ : K ⟶ J) (n : ℕ) :
    P.directCohomologyCoefficientMap (η ≫ θ) n =
      P.directCohomologyCoefficientMap η n ≫ P.directCohomologyCoefficientMap θ n := by
  rw [directCohomologyCoefficientMap, directCochainComplexCoefficientMap_comp,
    HomologicalComplex.homologyMap_comp]

/-- The relative cohomology maps of an isomorphism of local coefficient systems and of its inverse
compose to the identity. -/
@[reassoc (attr := simp)]
lemma directCohomologyCoefficientMap_hom_inv_id (e : L ≅ K) (n : ℕ) :
    P.directCohomologyCoefficientMap e.hom n ≫ P.directCohomologyCoefficientMap e.inv n = 𝟙 _ := by
  rw [← directCohomologyCoefficientMap_comp, e.hom_inv_id, directCohomologyCoefficientMap_id]

/-- The relative cohomology maps of the inverse of an isomorphism of local coefficient systems and
of the isomorphism compose to the identity. -/
@[reassoc (attr := simp)]
lemma directCohomologyCoefficientMap_inv_hom_id (e : L ≅ K) (n : ℕ) :
    P.directCohomologyCoefficientMap e.inv n ≫ P.directCohomologyCoefficientMap e.hom n = 𝟙 _ := by
  rw [← directCohomologyCoefficientMap_comp, e.inv_hom_id, directCohomologyCoefficientMap_id]

/-- The map from relative to absolute cohomology is natural in the local coefficient system. -/
@[reassoc]
lemma directCohomologyπ_naturality_coefficient (η : L ⟶ K) (n : ℕ) :
    P.directCohomologyCoefficientMap η n ≫ P.directCohomologyπ K n =
      P.directCohomologyπ L n ≫ LocalCoefficientSystem.cohomologyCoefficientMap η n := by
  rw [LocalCoefficientSystem.cohomologyCoefficientMap_eq, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp,
    directCochainComplexCoefficientMap_comp_directCochainComplexι]

/-- The connecting morphism of a pair is natural in the local coefficient system. -/
@[reassoc]
lemma directCohomologyδ_naturality_coefficient (η : L ⟶ K) (n m : ℕ) (h : n + 1 = m := by lia) :
    P.directCohomologyδ L n m h ≫ P.directCohomologyCoefficientMap η m =
      LocalCoefficientSystem.cohomologyCoefficientMap
          ((LocalCoefficientSystem.pullback P.map.hom).map η) n ≫ P.directCohomologyδ K n m h := by
  rw [LocalCoefficientSystem.cohomologyCoefficientMap_eq]
  exact HomologicalComplex.HomologySequence.δ_naturality
    (P.directCochainComplexShortComplexCoefficientMap η)
    (P.shortExact_directCochainComplexShortComplex L)
    (P.shortExact_directCochainComplexShortComplex K) n m (by simpa)

end Coefficients

end TopPair
