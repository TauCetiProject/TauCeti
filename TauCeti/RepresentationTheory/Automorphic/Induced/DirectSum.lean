/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.Induced.Basic
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Constituent
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.RepresentationTheory.FunLeft

/-!
# Induction of direct sums, and constituents of induced modules

Let `P × D' → G × D` be a pair of homomorphisms, such as the inclusion of the archimedean and the
finite adelic points of a parabolic subgroup, and let `κ : K → G` be a homomorphism, such as the
inclusion of a maximal compact subgroup. This file shows that the induced module
`TauCeti.adelicSmoothFunctions.induced κ φ ψ W` is additive in the space `W` of functions on
`P × D'`: if `W` is the direct sum of spaces `W i`, each stable under the Lie algebra of `P`, under
the elements of `P` that map into the image of `K` and under `D'`, then the module induced from `W`
is the sum of the modules induced from the `W i` (`induced_iSup`).

Together with the behaviour of irreducible subquotients in sums, this gives a step in Langlands's
proof that every automorphic representation is a constituent of a module induced from a cuspidal
one: if a joint intertwiner `T` sends a joint module `A` to functions whose restrictions lie in the
direct sum of the `W i`, then an irreducible subquotient of `A` occurs in the kernel of `T` or in
the module induced from a single `W i` (`isSubquotientOf_ker_or_exists_induced`). In the
application `T` is a constant term, and the `W i` are summands of a space of cusp forms.

These results have the following hypotheses. The last three are the consequences of the Iwasawa
decomposition that the proofs use.

* `hind`: the family `W i` is independent. That `W i` is stable under the Lie algebra of `P` is part
  of its type.
* `hW`: each `W i` is stable under right translation by the elements of `P × D'` whose archimedean
  component maps into the image of `K`.
* `h𝔤`: the Lie algebra of `G` is spanned by the image of that of `P` and by the directions whose
  one-parameter subgroups lie in the image of `K`.
* `hG`: locally on `G`, every `g` is a product `φ p * κ k` with `p` depending smoothly on `g`.
* `hD`: the finite adelic points are the product of the image of `D'` and a compact set. This is
  only needed for infinite direct sums.

## Main results

* `TauCeti.adelicSmoothFunctions.exists_mem_induced_of_map`: let `q` be a linear map that sends `W`
  to `W'` and commutes on `W` with right translation by the elements of `P × D'` whose archimedean
  component maps into the image of `K`. Then each member of the module induced from `W` has a
  counterpart in the module induced from `W'`, with restrictions transformed by `q`.
* `TauCeti.adelicSmoothFunctions.exists_finset_mem_induced_biSup`: a member of the module induced
  from a sum is induced from a finite partial sum. This does not use `hind` and `hG`, and of `hW`
  only the stability under `D'`.
* `TauCeti.adelicSmoothFunctions.induced_iSup`,
  `TauCeti.adelicSmoothFunctions.induced_iSup_of_finite`: the module induced from the direct sum of
  the `W i` is the sum of the modules induced from the `W i`.
* `TauCeti.adelicSmoothFunctions.isSubquotientOf_ker_or_exists_induced`: constituents through a
  restriction map.

## Implementation notes

The direct sum decomposition is not immediate because the projections `W → W i` only commute with
the translations by elements of `P` that map into the image of `K`, not with all of `P`. A member
`f` of the module induced from `W` is therefore decomposed through its restrictions
`p ↦ f (φ p * κ k, t)`. The components are again smooth on `G` because the restrictions, for `k` in
`K`, span a finite-dimensional space, on which every linear functional is a combination of point
evaluations.

## References

* R. P. Langlands, *On the notion of an automorphic representation*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), pp. 203–207.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct Topology
open Manifold Module

namespace TauCeti.adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {K : Type*} [Group K] {κ : K →* G}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [Group P]
  {D' : Type*} [Group D'] [TopologicalSpace D']
  {φ : ContMDiffMonoidMorphism I' I ∞ P G} {ψ : D' →ₜ* D}
  {W : Submodule ℂ (adelicSmoothFunctions I' P D')}

section Map

variable (κ φ ψ) in
/-- The restriction of the translate by `(κ k, t)`. -/
private def restr (k : K) (t : D) :
    adelicSmoothFunctions I G D →ₗ[ℂ] adelicSmoothFunctions I' P D' :=
  (comap φ ψ).toLinearMap ∘ₗ rightTranslate I G D (κ k, t)

private theorem restr_eq (k : K) (t : D) (f : adelicSmoothFunctions I G D) :
    restr κ φ ψ k t f = comap φ ψ (rightTranslate I G D (κ k, t) f) := by
  simp [restr]

private theorem restr_apply (k : K) (t : D) (f : adelicSmoothFunctions I G D) (x : P × D') :
    (restr κ φ ψ k t f).val x = f.val (φ x.1 * κ k, ψ x.2 * t) := by
  rw [restr_eq, comap_rightTranslate_apply]

private theorem restr_rightTranslate (k a : K) (t u : D) (f : adelicSmoothFunctions I G D) :
    restr κ φ ψ k t (rightTranslate I G D (κ a, u) f) = restr κ φ ψ (k * a) (t * u) f := by
  rw [restr_eq, restr_eq, rightTranslate_rightTranslate, Prod.mk_mul_mk, map_mul]

/-- The restriction of the translate by `(κ k, t)` only depends on `t` up to the level. -/
private theorem restr_mul_of_mem_level {J : Subgroup D} {f : adelicSmoothFunctions I G D}
    (hf : f.val ∈ level I G J) (k : K) (t : D) {u : D} (hu : u ∈ J) :
    restr κ φ ψ k (t * u) f = restr κ φ ψ k t f :=
  Subtype.ext (funext fun x ↦ by
    rw [restr_apply, restr_apply, ← mul_assoc]
    exact mem_rightTranslationStabilizer.1 ((mem_level_iff.1 hf).2 _ hu) _)

variable (κ φ ψ) in
/-- The function `φ p * κ k ↦ q (restriction of the translate by k) p`, for a choice `s` of the
factors `p` and `k`. -/
private def mapFun (q : Module.End ℂ (adelicSmoothFunctions I' P D')) (s : G → P × K) :
    adelicSmoothFunctions I G D →ₗ[ℂ] (G × D → ℂ) where
  toFun f x := (q (restr κ φ ψ (s x.1).2 x.2 f)).val ((s x.1).1, 1)
  map_add' f f' := funext fun x ↦ by simp
  map_smul' c f := funext fun x ↦ by simp

variable {q : Module.End ℂ (adelicSmoothFunctions I' P D')} {s : G → P × K}
  {f : adelicSmoothFunctions I G D}

/-- The definition of `mapFun`. -/
private theorem mapFun_def (g : G) (t : D) :
    mapFun κ φ ψ q s f (g, t) = (q (restr κ φ ψ (s g).2 t f)).val ((s g).1, 1) :=
  rfl

variable [LieGroup I' ∞ P] [ContinuousConstSMul (ConjAct D') D']

private theorem mapFun_apply (hq : ∀ y : P × D', φ y.1 ∈ Set.range κ → ∀ w ∈ W,
      q (rightTranslate I' P D' y w) = rightTranslate I' P D' y (q w))
    (hs : ∀ g, φ (s g).1 * κ (s g).2 = g) (hf : ∀ k t, restr κ φ ψ k t f ∈ W)
    (x : P × D') (k : K) (t : D) :
    mapFun κ φ ψ q s f (φ x.1 * κ k, ψ x.2 * t) = (q (restr κ φ ψ k t f)).val x := by
  -- Write `x.1 * k = p' * k'` for the chosen factors `p'` and `k'`.
  obtain ⟨p', k', hs'⟩ : ∃ p' k', s (φ x.1 * κ k) = (p', k') := ⟨_, _, rfl⟩
  have h : φ p' * κ k' = φ x.1 * κ k := by simpa [hs'] using hs (φ x.1 * κ k)
  have h' : φ (p'⁻¹ * x.1) * κ k = κ k' := by
    rw [map_mul, map_inv, mul_assoc, ← h, inv_mul_cancel_left]
  have h1 : restr κ φ ψ k' (ψ x.2 * t) f =
      rightTranslate I' P D' (p'⁻¹ * x.1, x.2) (restr κ φ ψ k t f) :=
    Subtype.ext (funext fun z ↦ by
      rw [restr_apply, rightTranslate_apply, restr_apply, ← h']
      simp [mul_assoc])
  have h2 : φ (p'⁻¹ * x.1) ∈ Set.range κ :=
    ⟨k' * k⁻¹, by rw [map_mul, ← h', map_inv, mul_inv_cancel_right]⟩
  simp only [mapFun_def, hs']
  rw [h1, hq _ h2 _ (hf k t), rightTranslate_apply]
  simp

omit [LieGroup I' ∞ P] [ContinuousConstSMul (ConjAct D') D'] in
/-- The restrictions of the translates of a function by `K` span a finite-dimensional space. -/
private theorem finiteDimensional_span_restr [FiniteDimensional ℝ E] [CompleteSpace E]
    (hf : f ∈ kFiniteFunctions I D κ) (t : D) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k ↦ restr κ φ ψ k t f)) := by
  have h : (fun k ↦ restr κ φ ψ k t f) =
      restr κ φ ψ 1 t ∘ fun k ↦ rightTranslate I G D (κ k, 1) f :=
    funext fun k ↦ by simp [restr_rightTranslate]
  have := mem_kFiniteFunctions_iff_finiteDimensional_span.1 hf
  rw [h, Set.range_comp, ← Submodule.map_span]
  exact Module.Finite.map _ _

omit [LieGroup I' ∞ P] [ContinuousConstSMul (ConjAct D') D'] in
/-- If the restrictions of the translates of a `K`-finite function lie in a sum of spaces `U i`,
then finitely many of the `U i` suffice for the translates by `K` and by a compact set of finite
adelic points. -/
private theorem exists_finset_forall_restr_mem [FiniteDimensional ℝ E] [CompleteSpace E]
    [ContinuousConstSMul D D] {ι : Type*} {U : ι → Submodule ℂ (adelicSmoothFunctions I' P D')}
    {C : Set D} (hC : IsCompact C) (hf : f ∈ kFiniteFunctions I D κ)
    (hfU : ∀ k t, restr κ φ ψ k t f ∈ ⨆ i, U i) :
    ∃ S : Finset ι, ∀ t ∈ C, ∀ k, restr κ φ ψ k t f ∈ ⨆ i ∈ S, U i := by
  classical
  refine hC.induction_on (p := fun C ↦ ∃ S : Finset ι, ∀ t ∈ C, ∀ k,
    restr κ φ ψ k t f ∈ ⨆ i ∈ S, U i) ⟨∅, by simp⟩
    (fun _ _ h ⟨S, hS⟩ ↦ ⟨S, fun t ht ↦ hS t (h ht)⟩) ?_ fun t _ ↦ ?_
  · rintro C C' ⟨S, hS⟩ ⟨S', hS'⟩
    refine ⟨S ∪ S', fun t ht k ↦ ht.elim (fun ht ↦ ?_) fun ht ↦ ?_⟩
    · exact (biSup_mono fun i hi ↦ Finset.mem_union_left S' hi :
        (⨆ i ∈ S, U i) ≤ _) (hS t ht k)
    · exact (biSup_mono fun i hi ↦ Finset.mem_union_right S hi :
        (⨆ i ∈ S', U i) ≤ _) (hS' t ht k)
  · -- At one point `t` the restrictions span a finite-dimensional space, and `f` has a level.
    have := finiteDimensional_span_restr (φ := φ) (ψ := ψ) hf t
    obtain ⟨S, hS⟩ := ((Submodule.fg_iff_compact _).1
      (Module.Finite.iff_fg.1 this)).exists_finset_of_le_iSup _
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun k ↦ hfU k t))
    obtain ⟨J, hJ⟩ := mem_iff.1 f.property
    refine ⟨(t⁻¹ • ·) ⁻¹' (J : Set D), mem_nhdsWithin_of_mem_nhds
      ((J.isOpen.preimage (continuous_const_smul t⁻¹)).mem_nhds (by simp)), S, fun t' ht' k ↦ ?_⟩
    have hu : t⁻¹ * t' ∈ J.toSubgroup := by
      simpa only [Set.mem_preimage, smul_eq_mul, SetLike.mem_coe, OpenSubgroup.mem_toSubgroup]
        using ht'
    rw [← mul_inv_cancel_left t t', restr_mul_of_mem_level hJ k t hu]
    exact hS (Submodule.subset_span ⟨k, rfl⟩)

/-- The values of `mapFun` depend smoothly on the archimedean variable. -/
private theorem contMDiff_mapFun [FiniteDimensional ℝ E] [CompleteSpace E]
    (hq : ∀ y : P × D', φ y.1 ∈ Set.range κ → ∀ w ∈ W,
      q (rightTranslate I' P D' y w) = rightTranslate I' P D' y (q w))
    (hs : ∀ g, φ (s g).1 * κ (s g).2 = g)
    (hG : ∀ g₀ : G, ∃ p : G → P, ContMDiffAt I I' ∞ p g₀ ∧
      ∀ᶠ g in 𝓝 g₀, ∃ k, φ (p g) * κ k = g)
    (hf : f ∈ kFiniteFunctions I D κ) (hfW : ∀ k t, restr κ φ ψ k t f ∈ W) (t : D) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun g ↦ mapFun κ φ ψ q s f (g, t) := by
  intro g₀
  obtain ⟨p, hp, hk⟩ := hG g₀
  obtain ⟨k, hk⟩ := hk.choice
  let ev (x : P × D') : Dual ℂ (adelicSmoothFunctions I' P D') :=
    LinearMap.proj x ∘ₗ (adelicSmoothFunctions I' P D').val.toLinearMap
  have hev (x) (v : adelicSmoothFunctions I' P D') : ev x v = v.val x := by simp [ev]
  have hfin : FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun g ↦ restr κ φ ψ (k g) t f)) :=
    have := finiteDimensional_span_restr (φ := φ) (ψ := ψ) hf t
    Submodule.finiteDimensional_of_le (Submodule.span_mono
      (Set.range_comp_subset_range k fun k ↦ restr κ φ ψ k t f))
  have hsep (v : adelicSmoothFunctions I' P D') (hv : v ≠ 0) : ∃ ℓ ∈ Set.range ev, ℓ v ≠ 0 := by
    by_contra! h
    exact hv (Subtype.ext (funext fun x ↦ by simpa [hev] using h (ev x) ⟨x, rfl⟩))
  refine (contMDiffAt_dual_apply_apply_of_forall_mem (S := Set.range ev)
    (g := fun g ↦ restr κ φ ψ (k g) t f) (L := fun g ↦ ev (p g, 1) ∘ₗ q) hsep
    ?_ fun v ↦ ?_).congr_of_eventuallyEq (hk.mono fun g hg ↦ ?_)
  · rintro _ ⟨x, rfl⟩
    have h1 : ContMDiffAt I I ∞ (fun g ↦ φ x.1 * (φ (p g))⁻¹ * g) g₀ :=
      (contMDiffAt_const.mul (φ.contMDiff_toFun.contMDiffAt.comp g₀ hp).inv).mul contMDiffAt_id
    refine ((contMDiff_slice f (ψ x.2 * t)).contMDiffAt.comp g₀ h1).congr_of_eventuallyEq
      (hk.mono fun g hg ↦ ?_)
    simp only [Function.comp_apply]
    rw [hev, restr_apply, mul_assoc, ← eq_inv_mul_iff_mul_eq.2 hg]
  · simp only [LinearMap.comp_apply, hev]
    simpa [Function.comp_def] using (contMDiff_slice (q v) 1).contMDiffAt.comp g₀ hp
  · have h := mapFun_apply hq hs hfW (p g, 1) (k g) t
    rwa [hg, map_one, one_mul, ← hev, ← LinearMap.comp_apply] at h

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- `mapFun` gives smooth functions, of the same level as the original function. -/
private theorem mapFun_mem (hq : ∀ y : P × D', φ y.1 ∈ Set.range κ → ∀ w ∈ W,
      q (rightTranslate I' P D' y w) = rightTranslate I' P D' y (q w))
    (hs : ∀ g, φ (s g).1 * κ (s g).2 = g)
    (hG : ∀ g₀ : G, ∃ p : G → P, ContMDiffAt I I' ∞ p g₀ ∧
      ∀ᶠ g in 𝓝 g₀, ∃ k, φ (p g) * κ k = g)
    (hf : f ∈ kFiniteFunctions I D κ) (hfW : ∀ k t, restr κ φ ψ k t f ∈ W) :
    mapFun κ φ ψ q s f ∈ adelicSmoothFunctions I G D := by
  obtain ⟨J, hJ⟩ := mem_iff.1 f.property
  refine level_le J (mem_level_iff.2 ⟨contMDiff_mapFun hq hs hG hf hfW,
    fun g u hu ↦ mem_rightTranslationStabilizer.2 fun t ↦ ?_⟩)
  rw [mapFun_def, mapFun_def, restr_mul_of_mem_level hJ _ t hu]

/-- `mapFun` gives `K`-finite functions: the orbit under `K` is the image of the orbit of the
original function. -/
private theorem mapFun_mem_kFiniteFunctions (hq : ∀ y : P × D', φ y.1 ∈ Set.range κ → ∀ w ∈ W,
      q (rightTranslate I' P D' y w) = rightTranslate I' P D' y (q w))
    (hs : ∀ g, φ (s g).1 * κ (s g).2 = g)
    (hG : ∀ g₀ : G, ∃ p : G → P, ContMDiffAt I I' ∞ p g₀ ∧
      ∀ᶠ g in 𝓝 g₀, ∃ k, φ (p g) * κ k = g)
    (hf : f ∈ kFiniteFunctions I D κ) (hfW : ∀ k t, restr κ φ ψ k t f ∈ W) :
    (⟨_, mapFun_mem hq hs hG hf hfW⟩ : adelicSmoothFunctions I G D) ∈
      kFiniteFunctions I D κ := by
  let ρ : Representation ℂ K (adelicSmoothFunctions I G D) :=
    (rightTranslate I G D).comp ((MonoidHom.inl G D).comp κ)
  let σ : Representation ℂ K (G × D → ℂ) :=
    (Representation.rightRegular ℂ (G × D) ℂ).comp ((MonoidHom.inl G D).comp κ)
  have := mem_kFiniteFunctions_iff_finiteDimensional_span.1 hf
  refine mem_kFiniteFunctions.2 (Representation.IsGFinite.of_injective (ρ := ρ) (σ := σ)
    (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (adelicSmoothFunctions I G D).val.toLinearMap fun k f ↦ funext fun x ↦ ?_)
    Subtype.val_injective
    (Representation.IsGFinite.of_apply_eq (mapFun κ φ ψ q s)
      (u := fun k ↦ rightTranslate I G D (κ k, 1) f)
      fun a ↦ funext fun x ↦ ?_))
  · simp [ρ, σ, Prod.mul_def]
  · obtain ⟨g, t⟩ := x
    obtain ⟨⟨p, k⟩, rfl⟩ : ∃ s : P × K, φ s.1 * κ s.2 = g := ⟨s g, hs g⟩
    have hρ (k t) : restr κ φ ψ k t (rightTranslate I G D (κ a, 1) f) =
        restr κ φ ψ (k * a) t f := by
      simp [restr_rightTranslate]
    have h1 := mapFun_apply hq hs hfW (p, 1) (k * a) t
    have h2 := mapFun_apply hq hs (fun k t ↦ (hρ k t).symm ▸ hfW _ _) (p, 1) k t
    simp only [map_one, one_mul, hρ] at h1 h2
    refine Eq.trans ?_ (h1.trans h2.symm)
    simp [σ, mul_assoc]

variable [CompleteSpace E'] [T2Space G]

/-- **Induction of maps.** Let `q` be a linear map that sends `W` to `W'` and commutes on `W` with
right translation by the elements of `P × D'` whose archimedean component maps into the image of
`K`. Then for every `f` in the module induced from `W` there is a member `f'` of the module induced
from `W'` such that the restrictions of the translates of `f'` are the images under `q` of those
of `f`. By `ext_of_comap_rightTranslate_eq` it is unique.

Here `W'` is stable under the Lie algebra of `P`. The archimedean hypothesis `hG` says that
`G = φ(P) κ(K)` and that locally on `G` the factor from `P` can be chosen smoothly. The hypothesis
`h𝔤` says that the Lie algebra of `G` is spanned by the image of that of `P` and by the directions
whose one-parameter subgroups lie in the image of `K`. -/
theorem exists_mem_induced_of_map
    {W' : LieSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I' P) (adelicSmoothFunctions I' P D')}
    (hqW : ∀ w ∈ W, q w ∈ W')
    (hq : ∀ y : P × D', φ y.1 ∈ Set.range κ → ∀ w ∈ W,
      q (rightTranslate I' P D' y w) = rightTranslate I' P D' y (q w))
    (hG : ∀ g₀ : G, ∃ p : G → P, ContMDiffAt I I' ∞ p g₀ ∧
      ∀ᶠ g in 𝓝 g₀, ∃ k, φ (p g) * κ k = g)
    (h𝔤 : (φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.range ⊔
      Submodule.span ℝ {Y | ∀ s : ℝ, mulInvariantExp (I := I) (G := G) (s • Y) ∈ Set.range κ} = ⊤)
    {f : kFiniteFunctions I D κ} (hf : f ∈ induced κ φ ψ W) :
    ∃ f' ∈ induced κ φ ψ W'.toSubmodule, ∀ k t,
      comap φ ψ (rightTranslate I G D (κ k, t) f'.val) =
        q (comap φ ψ (rightTranslate I G D (κ k, t) f.val)) := by
  have hfW (k t) : restr κ φ ψ k t f.val ∈ W := by
    rw [restr_eq]
    exact comap_rightTranslate_mem_of_mem_induced hf k t
  choose s hs using fun g ↦ show ∃ s : P × K, φ s.1 * κ s.2 = g by
    obtain ⟨p, -, hp⟩ := hG g
    obtain ⟨k, hk⟩ := hp.self_of_nhds
    exact ⟨(p g, k), hk⟩
  have hF := mapFun_mem hq hs hG f.property hfW
  have hFK := mapFun_mem_kFiniteFunctions hq hs hG f.property hfW
  have key (k t) : comap φ ψ (rightTranslate I G D (κ k, t) ⟨_, hF⟩) = q (restr κ φ ψ k t f.val) :=
    Subtype.ext (funext fun x ↦ (comap_rightTranslate_apply _ (κ k) t x).trans
      (mapFun_apply hq hs hfW x k t))
  exact ⟨⟨_, hFK⟩, (mem_induced_iff h𝔤).2 fun k t ↦ (key k t).symm ▸ hqW _ (hfW k t),
    fun k t ↦ (key k t).trans (by rw [restr_eq])⟩

end Map

section DirectSum

variable [LieGroup I' ∞ P] [ContinuousConstSMul (ConjAct D') D'] [FiniteDimensional ℝ E]
  [CompleteSpace E] [CompleteSpace E'] [T2Space G]
  {ι : Type*}
  {W : ι → LieSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I' P) (adelicSmoothFunctions I' P D')}

/-- **A member of the module induced from a sum is induced from a finite partial sum.** The
hypotheses are that each `W i` is stable under the Lie algebra of `P` and under `D'`, that the Lie
algebra of `G` is spanned by the image of that of `P` and by the directions whose one-parameter
subgroups lie in the image of `K` (`h𝔤`), and that the finite adelic points are the product of the
image of `D'` and a compact set (`hD`). For a parabolic subgroup the last condition is the Iwasawa
decomposition at the finite places. -/
theorem exists_finset_mem_induced_biSup [ContinuousConstSMul D D]
    (hW : ∀ i d, ∀ w ∈ W i, finiteRightTranslate I' P D' d w ∈ W i)
    (h𝔤 : (φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.range ⊔
      Submodule.span ℝ {Y | ∀ s : ℝ, mulInvariantExp (I := I) (G := G) (s • Y) ∈ Set.range κ} = ⊤)
    {C : Set D} (hC : IsCompact C) (hD : ∀ t, ∃ d, ∃ c ∈ C, ψ d * c = t)
    {f : kFiniteFunctions I D κ} (hf : f ∈ induced κ φ ψ (⨆ i, (W i).toSubmodule)) :
    ∃ S : Finset ι, f ∈ induced κ φ ψ (⨆ i ∈ S, (W i).toSubmodule) := by
  have hfW (k t) : restr κ φ ψ k t f.val ∈ ⨆ i, (W i).toSubmodule := by
    rw [restr_eq]
    exact comap_rightTranslate_mem_of_mem_induced hf k t
  obtain ⟨S, hS⟩ := exists_finset_forall_restr_mem hC f.property hfW
  refine ⟨S, ?_⟩
  simp only [← LieSubmodule.iSup_toSubmodule] at hS ⊢
  refine (mem_induced_iff h𝔤).2 fun k t ↦ ?_
  obtain ⟨d, c, hc, rfl⟩ := hD t
  have h : restr κ φ ψ k (ψ d * c) f.val =
      finiteRightTranslate I' P D' d (restr κ φ ψ k c f.val) := by
    rw [restr_eq, restr_eq, ← comap_finiteRightTranslate, ← rightTranslate_one_mk,
      rightTranslate_rightTranslate, Prod.mk_mul_mk, one_mul]
  have hle : (⨆ i ∈ S, W i).toSubmodule ≤
      (⨆ i ∈ S, W i).toSubmodule.comap (finiteRightTranslate I' P D' d) := by
    simp only [LieSubmodule.iSup_toSubmodule]
    exact iSup₂_le fun i hi w hw ↦ Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem hi (hW i d w hw)))
  rw [← restr_eq, h]
  exact Submodule.mem_comap.1 (hle (hS c hc k))

/-- The module induced from a finite partial sum of the `W i` lies in the sum of the modules induced
from the `W i`, under the hypotheses of `induced_iSup_of_finite`. -/
private theorem induced_biSup_le (S : Finset ι) (hind : iSupIndep fun i ↦ (W i).toSubmodule)
    (hW : ∀ i, ∀ y : P × D', φ y.1 ∈ Set.range κ → ∀ w ∈ W i, rightTranslate I' P D' y w ∈ W i)
    (hG : ∀ g₀ : G, ∃ p : G → P, ContMDiffAt I I' ∞ p g₀ ∧
      ∀ᶠ g in 𝓝 g₀, ∃ k, φ (p g) * κ k = g)
    (h𝔤 : (φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.range ⊔
      Submodule.span ℝ {Y | ∀ s : ℝ, mulInvariantExp (I := I) (G := G) (s • Y) ∈ Set.range κ} = ⊤) :
    induced κ φ ψ (⨆ i ∈ S, (W i).toSubmodule) ≤ ⨆ i, induced κ φ ψ (W i).toSubmodule := by
  classical
  intro f hf
  -- The projection `π i` onto `W i` along a complement that contains the other summands.
  choose Z hZ hWZ using fun i ↦ (hind i).symm.exists_isCompl
  let π (i : ι) := (W i).toSubmodule.projection (Z i) (hWZ i).symm
  have hπ (i : ι) {w} (hw : w ∈ W i) : π i w = w := Submodule.projection_apply_of_mem_left _ hw
  have hπ' {i j : ι} (hij : j ≠ i) {w} (hw : w ∈ W j) : π i w = 0 :=
    (Submodule.projection_apply_eq_zero_iff _).2
      (hZ i (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hij hw)))
  have hsum {w} (hw : w ∈ ⨆ i ∈ S, (W i).toSubmodule) : (∑ i ∈ S, π i) w = w := by
    refine (iSup₂_le fun i hi w hw ↦ ?_ :
      _ ≤ LinearMap.eqLocus (∑ i ∈ S, π i) LinearMap.id) hw
    rw [LinearMap.mem_eqLocus, LinearMap.sum_apply,
      Finset.sum_eq_single_of_mem i hi fun j _ hj ↦ hπ' hj.symm hw, hπ i hw, LinearMap.id_apply]
  have hcomm (i : ι) (y : P × D') (hy : φ y.1 ∈ Set.range κ) {w}
      (hw : w ∈ ⨆ i ∈ S, (W i).toSubmodule) :
      π i (rightTranslate I' P D' y w) = rightTranslate I' P D' y (π i w) := by
    refine (iSup₂_le fun j hj w hw ↦ ?_ : _ ≤ LinearMap.eqLocus
      (π i ∘ₗ rightTranslate I' P D' y) (rightTranslate I' P D' y ∘ₗ π i)) hw
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply]
    obtain rfl | hij := eq_or_ne j i
    · rw [hπ j hw, hπ j (hW j y hy w hw)]
    · rw [hπ' hij hw, hπ' hij (hW j y hy w hw), map_zero]
  choose f' hf' hff' using fun i ↦ exists_mem_induced_of_map (W' := W i) (q := π i)
    (fun w _ ↦ Submodule.projection_apply_mem _ w) (fun y hy w hw ↦ hcomm i y hy hw) hG h𝔤 hf
  -- `f` is the sum of the functions with the projected restrictions.
  have hf_eq : f = ∑ i ∈ S, f' i := by
    refine Subtype.ext (ext_of_comap_rightTranslate_eq (φ := φ) (ψ := ψ) (κ := κ) (fun g ↦ ?_)
      fun k t ↦ ?_)
    · obtain ⟨p, -, hp⟩ := hG g
      exact ⟨p g, hp.self_of_nhds⟩
    · rw [← hsum (comap_rightTranslate_mem_of_mem_induced hf k t)]
      simp [hff']
  rw [hf_eq, ← GKSubmodule.mem_toLieSubmodule]
  exact sum_mem fun i _ ↦ le_iSup (fun i ↦ induced κ φ ψ (W i).toSubmodule) i (hf' i)

/-- **The module induced from a direct sum is the sum of the induced modules.** Let `W i` be an
independent family of spaces, each stable under the Lie algebra of `P` and under right translation
by the elements of `P × D'` whose archimedean component maps into the image of `K`. Assume
the Iwasawa conditions:

* locally on `G`, every `g` is a product `φ p * κ k` with `p` depending smoothly on `g` (`hG`);
* the Lie algebra of `G` is spanned by the image of that of `P` and by the directions whose
  one-parameter subgroups lie in the image of `K` (`h𝔤`);
* the finite adelic points are the product of the image of `D'` and a compact set (`hD`).

Then the module induced from the sum of the `W i` is the sum of the modules induced from the `W i`.
The statement does not include that the latter sum is direct. -/
theorem induced_iSup [ContinuousConstSMul D D] (hind : iSupIndep fun i ↦ (W i).toSubmodule)
    (hW : ∀ i, ∀ y : P × D', φ y.1 ∈ Set.range κ → ∀ w ∈ W i, rightTranslate I' P D' y w ∈ W i)
    (hG : ∀ g₀ : G, ∃ p : G → P, ContMDiffAt I I' ∞ p g₀ ∧
      ∀ᶠ g in 𝓝 g₀, ∃ k, φ (p g) * κ k = g)
    (h𝔤 : (φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.range ⊔
      Submodule.span ℝ {Y | ∀ s : ℝ, mulInvariantExp (I := I) (G := G) (s • Y) ∈ Set.range κ} = ⊤)
    {C : Set D} (hC : IsCompact C) (hD : ∀ t, ∃ d, ∃ c ∈ C, ψ d * c = t) :
    induced κ φ ψ (⨆ i, (W i).toSubmodule) = ⨆ i, induced κ φ ψ (W i).toSubmodule := by
  refine le_antisymm (fun f hf ↦ ?_) (iSup_le fun i ↦ induced_mono
    (le_iSup (fun i ↦ (W i).toSubmodule) i))
  obtain ⟨S, hS⟩ := exists_finset_mem_induced_biSup (fun i d w hw ↦ by
    simpa using hW i (1, d) ⟨1, by simp⟩ w hw) h𝔤 hC hD hf
  exact induced_biSup_le S hind hW hG h𝔤 hS

/-- **The module induced from a finite direct sum is the sum of the induced modules.** The
hypotheses are those of `induced_iSup` (independence, stability of each `W i`, and the archimedean
Iwasawa conditions `hG` and `h𝔤`), except that the condition `hD` on the finite adelic points is not
needed for a finite family. -/
theorem induced_iSup_of_finite [Finite ι] (hind : iSupIndep fun i ↦ (W i).toSubmodule)
    (hW : ∀ i, ∀ y : P × D', φ y.1 ∈ Set.range κ → ∀ w ∈ W i, rightTranslate I' P D' y w ∈ W i)
    (hG : ∀ g₀ : G, ∃ p : G → P, ContMDiffAt I I' ∞ p g₀ ∧
      ∀ᶠ g in 𝓝 g₀, ∃ k, φ (p g) * κ k = g)
    (h𝔤 : (φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.range ⊔
      Submodule.span ℝ {Y | ∀ s : ℝ, mulInvariantExp (I := I) (G := G) (s • Y) ∈ Set.range κ} = ⊤) :
    induced κ φ ψ (⨆ i, (W i).toSubmodule) = ⨆ i, induced κ φ ψ (W i).toSubmodule := by
  have := Fintype.ofFinite ι
  refine le_antisymm ?_ (iSup_le fun i ↦ induced_mono
    (le_iSup (fun i ↦ (W i).toSubmodule) i))
  simpa using induced_biSup_le Finset.univ hind hW hG h𝔤

end DirectSum

section Constituent

open GKModule GKModule.CommutingAction

variable [LieGroup I' ∞ P] [ContinuousConstSMul (ConjAct D') D'] [FiniteDimensional ℝ E]
  [CompleteSpace E] [CompleteSpace E'] [T2Space G]
  {ι : Type*}
  {W : ι → LieSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I' P) (adelicSmoothFunctions I' P D')}
  {V V' : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V] [AddCommGroup V'] [Module ℂ V']
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) V'] [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) V']
  {M : GKModule ((Lie.complexAd I G).comp κ) V} {A : M.CommutingAction D}
  {N : GKModule ((Lie.complexAd I G).comp κ) V'} {B : N.CommutingAction D}

/-- **Constituents through a restriction map.** Let `T` be a joint intertwiner from a joint module
`A` to the `K`-finite functions, such as a constant term along a parabolic subgroup, and let the
restrictions of its values lie in the direct sum of the spaces `W i`. Assume the hypotheses of
`induced_iSup`: the family `W i` is independent, each `W i` is stable under the Lie algebra of `P`
and under the elements of `P × D'` whose archimedean component maps into the image of `K`, and the
Iwasawa conditions `hG`, `h𝔤` and `hD` hold. Then an irreducible subquotient of `A` occurs in the
kernel of `T` or in the module induced from one of the `W i`. -/
theorem isSubquotientOf_ker_or_exists_induced [ContinuousConstSMul D D] (hB : B.IsIrreducible)
    (h : B.IsSubquotientOf A) {T : M.Hom (kFiniteModule I D κ)}
    (hT : A.ρ.IsIntertwiningMap (kFiniteAction I D κ).ρ T.toLieModuleHom.toLinearMap)
    (hTW : ∀ v, comap φ ψ (T v).val ∈ ⨆ i, (W i).toSubmodule)
    (hind : iSupIndep fun i ↦ (W i).toSubmodule)
    (hW : ∀ i, ∀ y : P × D', φ y.1 ∈ Set.range κ → ∀ w ∈ W i, rightTranslate I' P D' y w ∈ W i)
    (hG : ∀ g₀ : G, ∃ p : G → P, ContMDiffAt I I' ∞ p g₀ ∧
      ∀ᶠ g in 𝓝 g₀, ∃ k, φ (p g) * κ k = g)
    (h𝔤 : (φ.toMonoidHom.groupLieAlgebraMap I' I).toLinearMap.range ⊔
      Submodule.span ℝ {Y | ∀ s : ℝ, mulInvariantExp (I := I) (G := G) (s • Y) ∈ Set.range κ} = ⊤)
    {C : Set D} (hC : IsCompact C) (hD : ∀ t, ∃ d, ∃ c ∈ C, ψ d * c = t) :
    B.IsSubquotientOf (A.submodule T.ker hT.isStable_ker) ∨
      ∃ i, B.IsSubquotientOf ((kFiniteAction I D κ).submodule (induced κ φ ψ (W i).toSubmodule)
        (isStable_induced κ φ ψ _)) := by
  have hle := (range_le_induced_iff hT).2 hTW
  rw [induced_iSup hind hW hG h𝔤 hC hD] at hle
  refine (h.submodule_top.inf_ker_or hB hT
    (isStable_iSup fun i ↦ isStable_induced κ φ ψ (W i).toSubmodule)
    fun v _ ↦ hle (Hom.mem_range.2 ⟨v, rfl⟩)).imp (fun h ↦ h.of_le _ inf_le_right) fun h ↦ ?_
  exact h.exists_of_iSup hB _

end Constituent

end TauCeti.adelicSmoothFunctions
