/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.RingTheory.CompositionSeries.Multiplicity.Preserving
import TauCeti.LinearAlgebra.Pi.Range
import TauCeti.RingTheory.Noetherian.LinearMap
import TauCeti.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.SimpleModule.Essential

/-!
# Diamond modules of finite families of simple modules

Let `T i` be a finite family of pairwise nonisomorphic simple modules over a ring `R`, and let
`e : (∀ i, T i) →ₗ[R] E` be an injective envelope of their direct sum, of finite length.  The
**Diamond module** of the family is the largest submodule `LinearMap.diamondSubmodule e` of `E`
which contains the image of `e` and in which each `T i` occurs with multiplicity one.  Its socle is
`⨁ i, T i`, no `T i` occurs in it again above the socle, and every module of finite length with
these two properties embeds into it.  It is the direct sum of the submodules
`LinearMap.diamondComponent e i`, whose socles are the individual `T i`.  The socles and this
decomposition do not need the `T i` to be pairwise nonisomorphic.

For `R = k[GL₂(𝔽_q)]`, with `k` a finite field of characteristic `p` and `q` a power of `p`, this is
the module `D₀` which Breuil and Paškūnas attach to a finite set of weights.  Over a
finite-dimensional algebra an envelope of finite length exists by
`TauCeti.exists_isInjectiveEnvelope_of_finite`.

## The condition on the socle

The submodule is required to contain the image of `e`.  Without this requirement there need not be a
largest submodule in which each `T i` occurs once: if `E` contains a nonsplit extension of `T j` by
`T i` with `i ≠ j`, then for the family `T i, T j` that extension and the socle each contain both
modules once, but their sum contains `T j` twice.  This is
`TauCeti.not_isGreatest_jordanHolderMultiplicity_eq_one`.

## Main definitions

* `LinearMap.diamondSubmodule`: the Diamond module, as a submodule of the envelope.
* `LinearMap.diamondComponent`: its summand with socle `T i`.

## Main results

* `TauCeti.jordanHolderMultiplicity_diamondSubmodule` and
  `TauCeti.socle_diamondSubmodule`: each `T i` occurs once, and the socle is the image of `e`.
* `TauCeti.exists_injective_range_le_diamondSubmodule`: the universal property, for a family in
  which isomorphic modules may be repeated, and
  `TauCeti.exists_injective_range_le_diamondSubmodule_of_le_one`: its form for modules in which each
  `T i` occurs at most once.
* `TauCeti.iSup_diamondComponent` and `TauCeti.iSupIndep_diamondComponent`: the decomposition of the
  Diamond module, with `TauCeti.socle_diamondComponent` computing the socles of the summands.
* `TauCeti.IsInjectiveEnvelope.exists_linearEquiv_map_diamondSubmodule`: independence of the
  envelope.

## References

* C. Breuil, V. Paškūnas, *Towards a modulo `p` Langlands correspondence for `GL₂`*,
  Mem. Amer. Math. Soc. 216 (2012), no. 1016, Proposition 13.1 and Corollary 13.2.
* C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and mod `p`
  cohomology for `GL₂`*, Invent. Math. 234 (2023), 1–128, §6.3–6.4.
-/

public section

namespace TauCeti

universe v w

variable {R : Type*} [Ring R] {ι : Type*} {T : ι → Type*} [∀ i, AddCommGroup (T i)]
  [∀ i, Module R (T i)] {E : Type v} [AddCommGroup E] [Module R E]
  [IsNoetherian R E] [IsArtinian R E]

/-- The **Diamond module** of a finite family of simple modules `T i`, for an embedding `e` of their
direct sum into its injective envelope `E`: the largest submodule of `E` containing the image of `e`
in which every `T i` occurs as often as in that image, that is, exactly once if the `T i` are
pairwise nonisomorphic (`TauCeti.jordanHolderMultiplicity_diamondSubmodule`). -/
noncomputable def _root_.LinearMap.diamondSubmodule (e : (∀ i, T i) →ₗ[R] E) : Submodule R E :=
  multiplicityPreservingExtension T (LinearMap.range e)

/-- The summand of the Diamond module with socle `T i`: the largest submodule of `E` containing the
image of `T i` in which every `T j` occurs as often as in that image, that is, once for `j = i` and
not at all for `j ≠ i` if the `T j` are pairwise nonisomorphic
(`TauCeti.jordanHolderMultiplicity_diamondComponent`). -/
noncomputable def _root_.LinearMap.diamondComponent [DecidableEq ι] (e : (∀ i, T i) →ₗ[R] E)
    (i : ι) : Submodule R E :=
  multiplicityPreservingExtension T (LinearMap.range (e ∘ₗ LinearMap.single R T i))

variable {e : (∀ i, T i) →ₗ[R] E}

/-- The Diamond module is the multiplicity-preserving extension of the image of `e`. -/
theorem _root_.LinearMap.diamondSubmodule_def (e : (∀ i, T i) →ₗ[R] E) :
    e.diamondSubmodule = multiplicityPreservingExtension T (LinearMap.range e) :=
  (rfl)

/-- The Diamond module contains the image of the direct sum of the family. -/
theorem _root_.LinearMap.range_le_diamondSubmodule (e : (∀ i, T i) →ₗ[R] E) :
    LinearMap.range e ≤ e.diamondSubmodule :=
  e.diamondSubmodule_def ▸ le_multiplicityPreservingExtension

/-- An element `x` lies in the Diamond module exactly when adjoining it to the image of `e` does not
change the multiplicity of any `T i`. -/
theorem _root_.LinearMap.mem_diamondSubmodule_iff (e : (∀ i, T i) →ₗ[R] E) {x : E} :
    x ∈ e.diamondSubmodule ↔
      ∀ i, jordanHolderMultiplicity R (LinearMap.range e ⊔ R ∙ x : Submodule R E) (T i) =
        jordanHolderMultiplicity R (LinearMap.range e) (T i) := by
  rw [e.diamondSubmodule_def, mem_multiplicityPreservingExtension_iff]

section Component

variable [DecidableEq ι]

/-- The summand of the Diamond module belonging to `T i` is the multiplicity-preserving extension of
the image of `T i`. -/
theorem _root_.LinearMap.diamondComponent_def (e : (∀ i, T i) →ₗ[R] E) (i : ι) :
    e.diamondComponent i =
      multiplicityPreservingExtension T (LinearMap.range (e ∘ₗ LinearMap.single R T i)) :=
  (rfl)

/-- The summand of the Diamond module belonging to `T i` contains the image of `T i`. -/
theorem _root_.LinearMap.range_le_diamondComponent (e : (∀ i, T i) →ₗ[R] E) (i : ι) :
    LinearMap.range (e ∘ₗ LinearMap.single R T i) ≤ e.diamondComponent i :=
  e.diamondComponent_def i ▸ le_multiplicityPreservingExtension

/-- An element `x` lies in the summand belonging to `T i` exactly when adjoining it to the image of
`T i` does not change the multiplicity of any `T j`. -/
theorem _root_.LinearMap.mem_diamondComponent_iff (e : (∀ i, T i) →ₗ[R] E) {i : ι} {x : E} :
    x ∈ e.diamondComponent i ↔
      ∀ j, jordanHolderMultiplicity R
          (LinearMap.range (e ∘ₗ LinearMap.single R T i) ⊔ R ∙ x : Submodule R E) (T j) =
        jordanHolderMultiplicity R (LinearMap.range (e ∘ₗ LinearMap.single R T i)) (T j) := by
  rw [e.diamondComponent_def, mem_multiplicityPreservingExtension_iff]

end Component

/-- Each simple module of the family occurs exactly once in the Diamond module. -/
theorem jordanHolderMultiplicity_diamondSubmodule [∀ i, IsSimpleModule R (T i)]
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[R] T j)) (he : Function.Injective e) (i : ι) :
    jordanHolderMultiplicity R e.diamondSubmodule (T i) = 1 := by
  classical
  have (i : ι) := IsSimpleModule.nontrivial R (T i)
  have := e.finite_of_injective_pi he
  have := Fintype.ofFinite ι
  rw [e.diamondSubmodule_def, jordanHolderMultiplicity_multiplicityPreservingExtension,
    ← jordanHolderMultiplicity_eq_of_linearEquiv (LinearEquiv.ofInjective e he) (T i),
    jordanHolderMultiplicity_pi, Finset.sum_eq_single i _ (by simp)]
  · exact jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (.refl R _)
  · exact fun j _ hj ↦ jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
      (hT hj)

/-- The socle of the Diamond module is the image of the direct sum of the family. -/
theorem socle_diamondSubmodule [Finite ι] [∀ i, IsSimpleModule R (T i)]
    (he : IsEssential (LinearMap.range e)) :
    socle R e.diamondSubmodule = (LinearMap.range e).submoduleOf e.diamondSubmodule := by
  have := IsSemisimpleModule.range e
  rw [e.diamondSubmodule_def]
  exact socle_multiplicityPreservingExtension T he

/-- **The universal property of the Diamond module.** Let `M` be a module of finite length
containing the direct sum of the family as an essential submodule, in which each `T i` occurs at
most as often as in that direct sum.  Then `M` embeds into the Diamond module, compatibly with the
embeddings of the direct sum.  The `T i` may be isomorphic to each other. -/
theorem exists_injective_range_le_diamondSubmodule
    [Small.{v} R] [Module.Injective R E] (he : Function.Injective e)
    {M : Type*} [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
    {j : (∀ i, T i) →ₗ[R] M} (hj : Function.Injective j) (hess : IsEssential (LinearMap.range j))
    (hM : ∀ i, jordanHolderMultiplicity R M (T i) ≤
      jordanHolderMultiplicity R (LinearMap.range e) (T i)) :
    ∃ h : M →ₗ[R] E, h ∘ₗ j = e ∧ Function.Injective h ∧
      LinearMap.range h ≤ e.diamondSubmodule := by
  obtain ⟨h, hcomp, hinj⟩ := hess.exists_injective hj he
  have hle : LinearMap.range e ≤ LinearMap.range h := hcomp ▸ LinearMap.range_comp_le_range j h
  rw [e.diamondSubmodule_def]
  refine ⟨h, hcomp, hinj, (le_multiplicityPreservingExtension_iff_of_le hle).2 fun i ↦
    le_antisymm ?_ (jordanHolderMultiplicity_mono hle)⟩
  rw [← jordanHolderMultiplicity_eq_of_linearEquiv (LinearEquiv.ofInjective h hinj) (T i)]
  exact hM i

/-- The universal property of the Diamond module for modules in which each `T i` occurs at most
once: such a module of finite length embeds into the Diamond module if it contains the direct sum of
the family as an essential submodule. -/
theorem exists_injective_range_le_diamondSubmodule_of_le_one
    [Small.{v} R] [Module.Injective R E] (he : Function.Injective e)
    {M : Type*} [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
    {j : (∀ i, T i) →ₗ[R] M} (hj : Function.Injective j) (hess : IsEssential (LinearMap.range j))
    (hM : ∀ i, jordanHolderMultiplicity R M (T i) ≤ 1) :
    ∃ h : M →ₗ[R] E, h ∘ₗ j = e ∧ Function.Injective h ∧
      LinearMap.range h ≤ e.diamondSubmodule := by
  classical
  refine exists_injective_range_le_diamondSubmodule he hj hess fun i ↦ ?_
  by_cases hi : IsSimpleModule R (T i)
  · refine (hM i).trans ?_
    rw [← e.jordanHolderMultiplicity_range_comp_single he i]
    exact jordanHolderMultiplicity_mono (LinearMap.range_comp_le_range _ e)
  · simp [jordanHolderMultiplicity_eq_zero_of_not_isSimpleModule _ hi]

/-- **The Diamond module does not depend on the envelope.** Two injective envelopes of the direct
sum of the family are related by an isomorphism under that direct sum, and it carries one Diamond
module onto the other. -/
theorem IsInjectiveEnvelope.exists_linearEquiv_map_diamondSubmodule [Small.{v} R]
    {E' : Type w} [AddCommGroup E'] [Module R E'] [IsNoetherian R E'] [IsArtinian R E']
    [Small.{w} R] {e' : (∀ i, T i) →ₗ[R] E'}
    (he : IsInjectiveEnvelope e) (he' : IsInjectiveEnvelope e') :
    ∃ a : E ≃ₗ[R] E', a.toLinearMap ∘ₗ e = e' ∧
      e.diamondSubmodule.map a.toLinearMap = e'.diamondSubmodule := by
  obtain ⟨a, ha⟩ := he.exists_linearEquiv he'
  refine ⟨a, ha, ?_⟩
  rw [e.diamondSubmodule_def, e'.diamondSubmodule_def,
    map_multiplicityPreservingExtension_equiv, ← LinearMap.range_comp, ha]

/-- The Diamond module of the empty family is zero. -/
theorem diamondSubmodule_eq_bot [IsEmpty ι] (he : IsEssential (LinearMap.range e)) :
    e.diamondSubmodule = ⊥ := by
  have h : LinearMap.range e = ⊥ := LinearMap.range_eq_bot.2 (Subsingleton.elim _ _)
  rw [h, isEssential_bot_iff] at he
  exact Subsingleton.elim _ _

/-- If the family contains every simple module up to isomorphism, the Diamond module is just the
image of the direct sum of the family. -/
theorem diamondSubmodule_eq_range
    (h : ∀ L : Submodule R (E ⧸ LinearMap.range e), IsSimpleModule R L →
      ∃ i, Nonempty (L ≃ₗ[R] T i)) :
    e.diamondSubmodule = LinearMap.range e :=
  e.diamondSubmodule_def.trans (multiplicityPreservingExtension_eq_self h)

section Component

variable [DecidableEq ι]

/-- In the summand of the Diamond module belonging to `T i`, the module `T i` occurs once and the
other modules of the family do not occur. -/
theorem jordanHolderMultiplicity_diamondComponent [∀ i, IsSimpleModule R (T i)]
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[R] T j)) (he : Function.Injective e) (i j : ι) :
    jordanHolderMultiplicity R (e.diamondComponent i) (T j) = if i = j then 1 else 0 := by
  rw [e.diamondComponent_def, jordanHolderMultiplicity_multiplicityPreservingExtension,
    ← jordanHolderMultiplicity_eq_of_linearEquiv (e.equivRangeCompSingle he i) (T j)]
  split_ifs with h
  · subst h
    exact jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (.refl R _)
  · exact jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _ (hT h)

/-- Each summand is contained in the Diamond module. -/
theorem diamondComponent_le_diamondSubmodule (i : ι) :
    e.diamondComponent i ≤ e.diamondSubmodule := by
  rw [e.diamondComponent_def, e.diamondSubmodule_def]
  exact multiplicityPreservingExtension_mono T (LinearMap.range_comp_le_range _ _)

/-- **The Diamond module is the sum of its summands.** -/
theorem iSup_diamondComponent [Finite ι] (he : IsInjectiveEnvelope e) :
    ⨆ i, e.diamondComponent i = e.diamondSubmodule := by
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty, diamondSubmodule_eq_bot he.isEssential_range]
  · have := he.moduleInjective
    simp_rw [e.diamondComponent_def, e.diamondSubmodule_def]
    rw [← multiplicityPreservingExtension_iSup T (e.iSupIndep_range_comp_single he.injective),
      e.iSup_range_comp_single]

variable [∀ i, IsSimpleModule R (T i)]

/-- The image of `T i` is the only simple submodule of the summand belonging to `T i`. -/
private theorem eq_range_of_isSimpleModule_of_le_diamondComponent (he : Function.Injective e)
    (hess : IsEssential (LinearMap.range e)) {i : ι} {m : Submodule R E} (hm : IsSimpleModule R m)
    (hle : m ≤ e.diamondComponent i) :
    m = LinearMap.range (e ∘ₗ LinearMap.single R T i) := by
  have hs := e.isSimpleModule_range_comp_single he i
  -- The simple module `m` lies in the image of `e`, so it is isomorphic to some `T j`.
  obtain ⟨g, hg⟩ := hess.exists_comp_eq_of_isSemisimpleModule he m.subtype
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := IsSimpleModule.nontrivial R m
    exact LinearMap.ne_zero_of_injective m.injective_subtype (hg ▸ LinearMap.comp_zero e)
  obtain ⟨j, hj⟩ : ∃ j, LinearMap.proj j ∘ₗ g ≠ 0 := by
    by_contra! h
    exact hg0 (LinearMap.ext fun x ↦ funext fun j ↦ LinearMap.congr_fun (h j) x)
  let a := LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hj)
  have hm₁ := jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv (T j) a
  -- Hence `m` is contained in the image of `T i`, which is simple too.
  rw [e.diamondComponent_def] at hle
  exact (hs.isAtom.le_iff_eq hm.isAtom.ne_bot).1
    (le_of_isAtom_of_le_multiplicityPreservingExtension hm.isAtom hle (hm₁ ▸ one_ne_zero))

/-- The image of `T i` lies in every nonzero submodule of the summand belonging to `T i`. -/
theorem range_le_of_le_diamondComponent (he : Function.Injective e)
    (hess : IsEssential (LinearMap.range e)) {i : ι} {p : Submodule R E} (hp : p ≠ ⊥)
    (hle : p ≤ e.diamondComponent i) :
    LinearMap.range (e ∘ₗ LinearMap.single R T i) ≤ p := by
  obtain ⟨m, hm, hmp⟩ := (eq_bot_or_exists_atom_le p).resolve_left hp
  exact eq_range_of_isSimpleModule_of_le_diamondComponent he hess
    (isSimpleModule_iff_isAtom.2 hm) (hmp.trans hle) ▸ hmp

/-- The socle of the summand belonging to `T i` is the image of `T i`. -/
theorem socle_diamondComponent (he : Function.Injective e)
    (hess : IsEssential (LinearMap.range e)) (i : ι) :
    socle R (e.diamondComponent i) =
      (LinearMap.range (e ∘ₗ LinearMap.single R T i)).submoduleOf (e.diamondComponent i) := by
  have hs := e.isSimpleModule_range_comp_single he i
  have hs' := IsSimpleModule.congr (Submodule.submoduleOfEquivOfLe (e.range_le_diamondComponent i))
  refine (IsEssential.eq_socle_of_isSemisimpleModule (isEssential_iff.2 fun p hp ↦ ?_)
    inferInstance).symm
  by_contra hne
  have hle := range_le_of_le_diamondComponent he hess (i := i)
    (fun h ↦ hne (Submodule.map_injective_of_injective (Submodule.injective_subtype _)
      (h.trans (Submodule.map_bot _).symm)))
    (Submodule.map_subtype_le _ p)
  rw [← Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _) p] at hp
  rw [Submodule.submoduleOf, inf_of_le_left (Submodule.comap_mono hle)] at hp
  exact hs'.isAtom.ne_bot hp

/-- **The summands of the Diamond module are independent.** Together with
`TauCeti.iSup_diamondComponent`, this decomposes the Diamond module as their direct sum.  The `T i`
may be isomorphic to each other. -/
theorem iSupIndep_diamondComponent (he : Function.Injective e)
    (hess : IsEssential (LinearMap.range e)) :
    iSupIndep fun i ↦ e.diamondComponent i := by
  refine iSupIndep_def.2 fun i ↦ ?_
  have hle : ⨆ (j) (_ : j ≠ i), e.diamondComponent j ≤ multiplicityPreservingExtension T
      (⨆ (j) (_ : j ≠ i), LinearMap.range (e ∘ₗ LinearMap.single R T j)) :=
    iSup₂_le fun j hj ↦ e.diamondComponent_def j ▸
      multiplicityPreservingExtension_mono T (le_iSup₂_of_le j hj le_rfl)
  refine Disjoint.mono_right hle (disjoint_iff.2 (by_contra fun hne ↦ ?_))
  -- Otherwise the image of `T i` lies in the extension of the sum of the images of the other `T j`,
  -- hence in that sum, although it is disjoint from it.
  have hi := (range_le_of_le_diamondComponent he hess hne inf_le_left).trans inf_le_right
  have hs := (e.isSimpleModule_range_comp_single he i).isAtom
  have h₁ := e.jordanHolderMultiplicity_range_comp_single he i
  exact hs.not_le_iff_disjoint.2 (iSupIndep_def.1 (e.iSupIndep_range_comp_single he) i)
    (le_of_isAtom_of_le_multiplicityPreservingExtension hs hi (h₁ ▸ one_ne_zero))

end Component

/-- The image of each `T i` lies in a submodule in which every module of the family occurs exactly
once.  The `T i` may be isomorphic to each other. -/
private theorem exists_range_le_forall_jordanHolderMultiplicity_eq_one [DecidableEq ι]
    [∀ i, IsSimpleModule R (T i)] (he : Function.Injective e) (i : ι) :
    ∃ q : Submodule R E, LinearMap.range (e ∘ₗ LinearMap.single R T i) ≤ q ∧
      ∀ j, jordanHolderMultiplicity R q (T j) = 1 := by
  have hs (j k : ι) :
      jordanHolderMultiplicity R (LinearMap.range (e ∘ₗ LinearMap.single R T j)) (T k) =
        jordanHolderMultiplicity R (T j) (T k) :=
    (jordanHolderMultiplicity_eq_of_linearEquiv (e.equivRangeCompSingle he j) (T k)).symm
  have hT (j k : ι) : jordanHolderMultiplicity R (T j) (T k) ≤ 1 := by
    by_cases h : Nonempty (T j ≃ₗ[R] T k)
    · exact (jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ h.some).le
    · simp [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        (not_nonempty_iff.1 h)]
  -- Take a maximal submodule containing the image of `T i` in which each `T j` occurs at most once.
  obtain ⟨q, hiq, hq⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun q : Submodule R E ↦ ∀ j, jordanHolderMultiplicity R q (T j) ≤ 1) _
    fun j ↦ (hs i j).trans_le (hT i j)
  refine ⟨q, hiq, fun j ↦ (hq.prop j).antisymm (Nat.one_le_iff_ne_zero.2 fun hj ↦ ?_)⟩
  -- If `T j` did not occur in it, the image of `T j` could be added.
  have hjj := e.jordanHolderMultiplicity_range_comp_single he j
  have hnle : ¬ LinearMap.range (e ∘ₗ LinearMap.single R T j) ≤ q := fun h ↦ by
    have := jordanHolderMultiplicity_mono (S := T j) h
    lia
  refine hnle (le_sup_right.trans (hq.le_of_ge (fun k ↦ ?_) le_sup_left))
  rw [jordanHolderMultiplicity_sup_of_disjoint
    ((e.isSimpleModule_range_comp_single he j).isAtom.not_le_iff_disjoint.1 hnle).symm, hs]
  by_cases h : Nonempty (T j ≃ₗ[R] T k)
  · simpa [← jordanHolderMultiplicity_congr h.some, hj] using hT j j
  · simpa [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
      (not_nonempty_iff.1 h)] using hq.prop k

/-- **The condition on the socle cannot be dropped.** If `E` has a submodule in which each `T i`
occurs exactly once and which does not contain the image of `e`, then there is no largest submodule
of `E` in which each `T i` occurs exactly once. -/
theorem not_isGreatest_jordanHolderMultiplicity_eq_one (he : Function.Injective e)
    {p : Submodule R E} (hp : ∀ i, jordanHolderMultiplicity R p (T i) = 1)
    (hle : ¬ LinearMap.range e ≤ p) (q : Submodule R E) :
    ¬ IsGreatest {q : Submodule R E | ∀ i, jordanHolderMultiplicity R q (T i) = 1} q := by
  classical
  intro hq
  have hT (i : ι) : IsSimpleModule R (T i) := by
    by_contra h
    simpa [jordanHolderMultiplicity_eq_zero_of_not_isSimpleModule _ h] using hp i
  have (i : ι) := IsSimpleModule.nontrivial R (T i)
  have := e.finite_of_injective_pi he
  -- Some `T i` has image outside `p`.
  obtain ⟨i, hi⟩ : ∃ i, ¬ LinearMap.range (e ∘ₗ LinearMap.single R T i) ≤ p := by
    by_contra! h
    exact hle (e.iSup_range_comp_single ▸ iSup_le h)
  have h₁ := e.jordanHolderMultiplicity_range_comp_single he i
  -- The largest submodule `q` would contain both `p` and the image of `T i`, and it would lie in
  -- the extension of `p`.
  obtain ⟨q', hiq', hq'⟩ := exists_range_le_forall_jordanHolderMultiplicity_eq_one he i
  have hqp : q ≤ multiplicityPreservingExtension T p :=
    (le_multiplicityPreservingExtension_iff_of_le (hq.2 hp)).2 fun j ↦ (hq.1 j).trans (hp j).symm
  exact hi <| le_of_isAtom_of_le_multiplicityPreservingExtension
    (e.isSimpleModule_range_comp_single he i).isAtom
    ((hiq'.trans (hq.2 hq')).trans hqp) (h₁ ▸ one_ne_zero)

end TauCeti
