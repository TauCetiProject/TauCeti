/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.RingTheory.CompositionSeries.MultiplicityPreserving
import TauCeti.RingTheory.SimpleModule.Essential

/-!
# Diamond modules of finite families of simple modules

Let `T i` be a finite family of pairwise nonisomorphic simple modules over a ring `R`, and let
`e : (∀ i, T i) →ₗ[R] E` be an injective envelope of their direct sum, of finite length.  The
**Diamond module** of the family is the largest submodule `TauCeti.diamondSubmodule e` of `E` which
contains the image of `e` and in which each `T i` occurs with multiplicity one.  Its socle is
`⨁ i, T i`, no `T i` occurs in it again above the socle, and every module of finite length with
these two properties embeds into it.  It is the direct sum of the submodules
`TauCeti.diamondComponent e i`, whose socles are the individual `T i`.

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

* `TauCeti.diamondSubmodule`: the Diamond module, as a submodule of the envelope.
* `TauCeti.diamondComponent`: its summand with socle `T i`.

## Main results

* `TauCeti.jordanHolderMultiplicity_diamondSubmodule` and
  `TauCeti.socle_diamondSubmodule`: each `T i` occurs once, and the socle is the image of `e`.
* `TauCeti.exists_injective_range_le_diamondSubmodule`: the universal property.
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
noncomputable abbrev diamondSubmodule (e : (∀ i, T i) →ₗ[R] E) : Submodule R E :=
  multiplicityPreservingExtension T (LinearMap.range e)

/-- The summand of the Diamond module with socle `T i`: the largest submodule of `E` containing the
image of `T i` in which every `T j` occurs as often as in that image, that is, once for `j = i` and
not at all for `j ≠ i` if the `T j` are pairwise nonisomorphic
(`TauCeti.jordanHolderMultiplicity_diamondComponent`). -/
noncomputable abbrev diamondComponent [DecidableEq ι] (e : (∀ i, T i) →ₗ[R] E) (i : ι) :
    Submodule R E :=
  multiplicityPreservingExtension T (LinearMap.range (e ∘ₗ LinearMap.single R T i))

variable {e : (∀ i, T i) →ₗ[R] E}

section Range

variable [DecidableEq ι]

omit [IsNoetherian R E] [IsArtinian R E] in
/-- The images of the individual modules under an embedding of their direct sum are independent. -/
private theorem iSupIndep_range_comp_single (he : Function.Injective e) :
    iSupIndep fun i ↦ LinearMap.range (e ∘ₗ LinearMap.single R T i) := by
  refine iSupIndep_def.2 fun i ↦ ?_
  have h := LinearMap.disjoint_single_single R T {i} {i}ᶜ disjoint_compl_right
  simpa [Submodule.map_iSup, LinearMap.range_comp] using Submodule.disjoint_map he h

omit [IsNoetherian R E] [IsArtinian R E] in
/-- The images of the individual modules span the image of their direct sum. -/
private theorem iSup_range_comp_single [Finite ι] :
    ⨆ i, LinearMap.range (e ∘ₗ LinearMap.single R T i) = LinearMap.range e := by
  simp_rw [LinearMap.range_comp, ← Submodule.map_iSup, LinearMap.iSup_range_single,
    Submodule.map_top]

omit [IsNoetherian R E] [IsArtinian R E] in
/-- An embedding of the direct sum identifies each summand with its image. -/
private noncomputable def equivRangeCompSingle (he : Function.Injective e) (i : ι) :
    T i ≃ₗ[R] LinearMap.range (e ∘ₗ LinearMap.single R T i) :=
  LinearEquiv.ofInjective _ (he.comp (Pi.single_injective i))

omit [IsNoetherian R E] [IsArtinian R E] in
/-- The image of a simple module of the family is simple. -/
private theorem isSimpleModule_range_comp_single [∀ i, IsSimpleModule R (T i)]
    (he : Function.Injective e) (i : ι) :
    IsSimpleModule R (LinearMap.range (e ∘ₗ LinearMap.single R T i)) :=
  .congr (equivRangeCompSingle he i).symm

omit [IsNoetherian R E] [IsArtinian R E] in
/-- A simple module of the family occurs once in its image. -/
private theorem jordanHolderMultiplicity_range_comp_single [∀ i, IsSimpleModule R (T i)]
    (he : Function.Injective e) (i : ι)
    [IsNoetherian R (LinearMap.range (e ∘ₗ LinearMap.single R T i))]
    [IsArtinian R (LinearMap.range (e ∘ₗ LinearMap.single R T i))] :
    jordanHolderMultiplicity R (LinearMap.range (e ∘ₗ LinearMap.single R T i)) (T i) = 1 := by
  have := isSimpleModule_range_comp_single he i
  exact jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _
    (equivRangeCompSingle he i).symm

end Range

/-- Each simple module of the family occurs exactly once in the Diamond module. -/
theorem jordanHolderMultiplicity_diamondSubmodule [Finite ι] [∀ i, IsSimpleModule R (T i)]
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[R] T j)) (he : Function.Injective e) (i : ι) :
    jordanHolderMultiplicity R (diamondSubmodule e) (T i) = 1 := by
  classical
  have := Fintype.ofFinite ι
  rw [jordanHolderMultiplicity_multiplicityPreservingExtension,
    ← jordanHolderMultiplicity_eq_of_linearEquiv (LinearEquiv.ofInjective e he) (T i),
    jordanHolderMultiplicity_pi, Finset.sum_eq_single i _ (by simp)]
  · exact jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (.refl R _)
  · exact fun j _ hj ↦ jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
      (hT hj)

/-- The socle of the Diamond module is the image of the direct sum of the family. -/
theorem socle_diamondSubmodule [Finite ι] [∀ i, IsSimpleModule R (T i)]
    (he : IsEssential (LinearMap.range e)) :
    socle R (diamondSubmodule e) = (LinearMap.range e).submoduleOf (diamondSubmodule e) := by
  have := IsSemisimpleModule.range e
  exact socle_multiplicityPreservingExtension T he

/-- **The universal property of the Diamond module.** Let `M` be a module of finite length
containing the direct sum of the family as an essential submodule, in which each `T i` occurs at
most once.  Then `M` embeds into the Diamond module, compatibly with the embeddings of the direct
sum. -/
theorem exists_injective_range_le_diamondSubmodule [∀ i, IsSimpleModule R (T i)]
    [Small.{v} R] [Module.Injective R E] (he : Function.Injective e)
    {M : Type*} [AddCommGroup M] [Module R M] [IsNoetherian R M] [IsArtinian R M]
    {j : (∀ i, T i) →ₗ[R] M} (hj : Function.Injective j) (hess : IsEssential (LinearMap.range j))
    (hM : ∀ i, jordanHolderMultiplicity R M (T i) ≤ 1) :
    ∃ h : M →ₗ[R] E, h ∘ₗ j = e ∧ Function.Injective h ∧
      LinearMap.range h ≤ diamondSubmodule e := by
  classical
  obtain ⟨h, hcomp, hinj⟩ := hess.exists_injective hj he
  refine ⟨h, hcomp, hinj, (le_multiplicityPreservingExtension_iff_of_le ?_).2 fun i ↦
    le_antisymm ?_ (jordanHolderMultiplicity_mono ?_)⟩
  rotate_right
  iterate 2 exact hcomp ▸ LinearMap.range_comp_le_range j h
  have hle := jordanHolderMultiplicity_mono (S := T i)
    (LinearMap.range_comp_le_range (LinearMap.single R T i) e)
  rw [jordanHolderMultiplicity_range_comp_single he i] at hle
  rw [← jordanHolderMultiplicity_eq_of_linearEquiv (LinearEquiv.ofInjective h hinj) (T i)]
  exact (hM i).trans hle

/-- **The Diamond module does not depend on the envelope.** Two injective envelopes of the direct
sum of the family are related by an isomorphism under that direct sum, and it carries one Diamond
module onto the other. -/
theorem IsInjectiveEnvelope.exists_linearEquiv_map_diamondSubmodule [Small.{v} R]
    {E' : Type w} [AddCommGroup E'] [Module R E'] [IsNoetherian R E'] [IsArtinian R E']
    [Small.{w} R] {e' : (∀ i, T i) →ₗ[R] E'}
    (he : IsInjectiveEnvelope e) (he' : IsInjectiveEnvelope e') :
    ∃ a : E ≃ₗ[R] E', a.toLinearMap ∘ₗ e = e' ∧
      (diamondSubmodule e).map a.toLinearMap = diamondSubmodule e' := by
  obtain ⟨a, ha⟩ := he.exists_linearEquiv he'
  refine ⟨a, ha, ?_⟩
  rw [map_multiplicityPreservingExtension_equiv, ← LinearMap.range_comp, ha]

/-- The Diamond module of the empty family is zero. -/
theorem diamondSubmodule_eq_bot [IsEmpty ι] (he : IsEssential (LinearMap.range e)) :
    diamondSubmodule e = ⊥ := by
  have h : LinearMap.range e = ⊥ := LinearMap.range_eq_bot.2 (Subsingleton.elim _ _)
  rw [h, isEssential_bot_iff] at he
  exact Subsingleton.elim _ _

/-- If the family contains every simple module up to isomorphism, the Diamond module is just the
image of the direct sum of the family. -/
theorem diamondSubmodule_eq_range
    (h : ∀ L : Submodule R (E ⧸ LinearMap.range e), IsSimpleModule R L →
      ∃ i, Nonempty (L ≃ₗ[R] T i)) :
    diamondSubmodule e = LinearMap.range e :=
  multiplicityPreservingExtension_eq_self h

section Component

variable [DecidableEq ι]

/-- In the summand of the Diamond module belonging to `T i`, the module `T i` occurs once and the
other modules of the family do not occur. -/
theorem jordanHolderMultiplicity_diamondComponent [∀ i, IsSimpleModule R (T i)]
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[R] T j)) (he : Function.Injective e) (i j : ι) :
    jordanHolderMultiplicity R (diamondComponent e i) (T j) = if i = j then 1 else 0 := by
  rw [jordanHolderMultiplicity_multiplicityPreservingExtension,
    ← jordanHolderMultiplicity_eq_of_linearEquiv (equivRangeCompSingle he i) (T j)]
  split_ifs with h
  · subst h
    exact jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ (.refl R _)
  · exact jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _ (hT h)

/-- Each summand is contained in the Diamond module. -/
theorem diamondComponent_le_diamondSubmodule (i : ι) :
    diamondComponent e i ≤ diamondSubmodule e :=
  multiplicityPreservingExtension_mono T (LinearMap.range_comp_le_range _ _)

/-- **The Diamond module is the sum of its summands.** -/
theorem iSup_diamondComponent [Finite ι] (he : IsInjectiveEnvelope e) :
    ⨆ i, diamondComponent e i = diamondSubmodule e := by
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty, diamondSubmodule_eq_bot he.isEssential_range]
  · have := he.moduleInjective
    rw [← multiplicityPreservingExtension_iSup T (iSupIndep_range_comp_single he.injective),
      iSup_range_comp_single]

variable [∀ i, IsSimpleModule R (T i)]

/-- The image of `T i` is the only simple submodule of the summand belonging to `T i`. -/
private theorem eq_range_of_isSimpleModule_of_le_diamondComponent
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[R] T j)) (he : Function.Injective e)
    (hess : IsEssential (LinearMap.range e)) {i : ι} {m : Submodule R E} (hm : IsSimpleModule R m)
    (hle : m ≤ diamondComponent e i) :
    m = LinearMap.range (e ∘ₗ LinearMap.single R T i) := by
  have hs := isSimpleModule_range_comp_single he i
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
  -- Only `T i` occurs in the summand, so `j = i`.
  have hcomp := jordanHolderMultiplicity_diamondComponent hT he i
  have hm₁ := jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv (T j) a
  obtain rfl : i = j := by
    by_contra hij
    have := jordanHolderMultiplicity_mono (S := T j) hle
    simp only [hcomp, hij, ite_false] at this
    lia
  -- If `m` were not the image of `T i`, then `T i` would occur twice.
  by_contra hne
  have hsum := jordanHolderMultiplicity_sup_of_disjoint (S := T i)
    (hm.isAtom.disjoint_of_ne hs.isAtom hne)
  have hs₁ := jordanHolderMultiplicity_range_comp_single he i
  have hsup := jordanHolderMultiplicity_mono (S := T i)
    (sup_le hle le_multiplicityPreservingExtension)
  simp only [hcomp, ite_true] at hsup
  lia

/-- The image of `T i` lies in every nonzero submodule of the summand belonging to `T i`. -/
theorem range_le_of_le_diamondComponent
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[R] T j)) (he : Function.Injective e)
    (hess : IsEssential (LinearMap.range e)) {i : ι} {p : Submodule R E} (hp : p ≠ ⊥)
    (hle : p ≤ diamondComponent e i) :
    LinearMap.range (e ∘ₗ LinearMap.single R T i) ≤ p := by
  obtain ⟨m, hm, hmp⟩ := (eq_bot_or_exists_atom_le p).resolve_left hp
  exact eq_range_of_isSimpleModule_of_le_diamondComponent hT he hess
    (isSimpleModule_iff_isAtom.2 hm) (hmp.trans hle) ▸ hmp

/-- The socle of the summand belonging to `T i` is the image of `T i`. -/
theorem socle_diamondComponent
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[R] T j)) (he : Function.Injective e)
    (hess : IsEssential (LinearMap.range e)) (i : ι) :
    socle R (diamondComponent e i) =
      (LinearMap.range (e ∘ₗ LinearMap.single R T i)).submoduleOf (diamondComponent e i) := by
  have hs := isSimpleModule_range_comp_single he i
  have hs' := IsSimpleModule.congr (Submodule.submoduleOfEquivOfLe
    (le_multiplicityPreservingExtension (T := T)
      (p := LinearMap.range (e ∘ₗ LinearMap.single R T i))))
  refine (IsEssential.eq_socle_of_isSemisimpleModule (isEssential_iff.2 fun p hp ↦ ?_)
    inferInstance).symm
  by_contra hne
  have hle := range_le_of_le_diamondComponent hT he hess (i := i)
    (fun h ↦ hne (Submodule.map_injective_of_injective (Submodule.injective_subtype _)
      (h.trans (Submodule.map_bot _).symm)))
    (Submodule.map_subtype_le _ p)
  rw [← Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _) p] at hp
  rw [Submodule.submoduleOf, inf_of_le_left (Submodule.comap_mono hle)] at hp
  exact hs'.isAtom.ne_bot hp

/-- **The summands of the Diamond module are independent.** Together with
`TauCeti.iSup_diamondComponent`, this decomposes the Diamond module as their direct sum. -/
theorem iSupIndep_diamondComponent
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[R] T j)) (he : Function.Injective e)
    (hess : IsEssential (LinearMap.range e)) :
    iSupIndep fun i ↦ diamondComponent e i := by
  refine iSupIndep_def.2 fun i ↦ ?_
  have hle : ⨆ (j) (_ : j ≠ i), diamondComponent e j ≤ multiplicityPreservingExtension T
      (⨆ (j) (_ : j ≠ i), LinearMap.range (e ∘ₗ LinearMap.single R T j)) :=
    iSup₂_le fun j hj ↦ multiplicityPreservingExtension_mono T (le_iSup₂_of_le j hj le_rfl)
  refine Disjoint.mono_right hle (disjoint_iff.2 (by_contra fun hne ↦ ?_))
  -- Otherwise the image of `T i` lies in the extension of the sum of the images of the other `T j`,
  -- although it is disjoint from that sum.
  have hi := (range_le_of_le_diamondComponent hT he hess hne inf_le_left).trans inf_le_right
  have hmul := le_multiplicityPreservingExtension_iff.1 hi i
  rw [(iSupIndep_def.1 (iSupIndep_range_comp_single he) i).eq_bot,
    jordanHolderMultiplicity_range_comp_single he i,
    jordanHolderMultiplicity_eq_zero_of_subsingleton] at hmul
  exact one_ne_zero hmul

end Component

/-- **The condition on the socle cannot be dropped.** If `E` has a submodule in which each `T i`
occurs exactly once and which does not contain the image of `e`, then there is no largest submodule
of `E` in which each `T i` occurs exactly once. -/
theorem not_isGreatest_jordanHolderMultiplicity_eq_one [Finite ι] [∀ i, IsSimpleModule R (T i)]
    (hT : Pairwise fun i j ↦ IsEmpty (T i ≃ₗ[R] T j)) (he : Function.Injective e)
    {p : Submodule R E} (hp : ∀ i, jordanHolderMultiplicity R p (T i) = 1)
    (hle : ¬ LinearMap.range e ≤ p) (q : Submodule R E) :
    ¬ IsGreatest {q : Submodule R E | ∀ i, jordanHolderMultiplicity R q (T i) = 1} q := by
  classical
  intro hq
  -- Some `T i` has image outside `p`, hence disjoint from `p`.
  obtain ⟨i, hi⟩ : ∃ i, ¬ LinearMap.range (e ∘ₗ LinearMap.single R T i) ≤ p := by
    by_contra! h
    exact hle (iSup_range_comp_single (e := e) ▸ iSup_le h)
  have hs := isSimpleModule_range_comp_single he i
  -- The largest submodule would contain both `p` and the image of `T i`, hence `T i` twice.
  have hrange : LinearMap.range e ≤ q := hq.2 fun j ↦ by
    simpa using jordanHolderMultiplicity_diamondSubmodule hT he j
  have hsum := jordanHolderMultiplicity_sup_of_disjoint (S := T i)
    (hs.isAtom.not_le_iff_disjoint.1 hi)
  have hs₁ := jordanHolderMultiplicity_range_comp_single he i
  have hsup := jordanHolderMultiplicity_mono (S := T i)
    (sup_le ((LinearMap.range_comp_le_range (LinearMap.single R T i) e).trans hrange) (hq.2 hp))
  have := hp i
  have := hq.1 i
  lia

end TauCeti
