/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.ElementaryEtale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ElementaryEtale.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Splitting off quasi-finite points étale locally

Let `f : X ⟶ S` be separated and locally of finite type, and let `x₁, …, xₙ` be distinct points of
the fibre over `s` at which `f` is quasi-finite. After base change to an elementary étale
neighbourhood `(U, u)` of `s`, the scheme `X ×[S] U` is the disjoint union of open and closed
subschemes `V₁, …, Vₙ` and `W`, where `Vᵢ` is finite over `U`, its fibre over `u` is a single point
`vᵢ`, which lies over `xᵢ` and has the residue field of `xᵢ`, and no point of `W` over `u` lies over
any `xᵢ` (Stacks, Lemma 37.41.4 (02LN)).

Without separatedness there is still an open `Vᵢ`, finite over `U`
(`AlgebraicGeometry.Scheme.Hom.exists_elementaryEtale_finite_of_isolated`), but it need not be
closed.

## Main results

* `AlgebraicGeometry.Scheme.exists_elementaryEtale_refinement`: finitely many elementary étale
  neighbourhoods of a point have a common refinement.
* `AlgebraicGeometry.Scheme.Hom.exists_elementaryEtale_isCompl_of_forall_quasiFiniteAt`: the
  decomposition for finitely many points.
* `AlgebraicGeometry.Scheme.Hom.exists_elementaryEtale_isCompl_of_finite`: the same for a finite
  set of points, with the finite components collected into one.
* `AlgebraicGeometry.Scheme.Hom.exists_elementaryEtale_isCompl_of_quasiFiniteAt`: the
  decomposition for one point. It refines Mathlib's
  `AlgebraicGeometry.exists_etale_isCompl_of_quasiFiniteAt` by the statements on residue fields and
  fibres.

## References

* [Stacks Project, Lemma 37.41.4](https://stacks.math.columbia.edu/tag/02LN)
-/

public section

open CategoryTheory Limits TopologicalSpace
open scoped Function

namespace AlgebraicGeometry

universe u

/-- **Common refinements of elementary étale neighbourhoods.** For finitely many elementary étale
neighbourhoods `(U i, u i)` of a point `s` of `S`, there is an elementary étale neighbourhood
`(U', u')` of `s` with a morphism to each of them over `S` which sends `u'` to `u i`. -/
theorem Scheme.exists_elementaryEtale_refinement {S : Scheme.{u}} {s : S} {ι : Type*} [Finite ι]
    {U : ι → Scheme.{u}} (φ : ∀ i, U i ⟶ S) [∀ i, Etale (φ i)] {u : ∀ i, U i}
    (hu : ∀ i, φ i (u i) = s) [∀ i, IsIso ((φ i).residueFieldMap (u i))] :
    ∃ (U' : Scheme.{u}) (φ' : U' ⟶ S) (u' : U'), Etale φ' ∧ φ' u' = s ∧
      IsIso (φ'.residueFieldMap u') ∧ ∀ i, ∃ ψ : U' ⟶ U i, ψ ≫ φ i = φ' ∧ ψ u' = u i := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨U', φ', u', h₁, h₂, h₃, h⟩ := ih (fun i ↦ φ (e i)) (fun i ↦ hu (e i))
    exact ⟨U', φ', u', h₁, h₂, h₃, e.surjective.forall.mpr h⟩
  | h_empty => exact ⟨S, 𝟙 S, s, inferInstance, rfl, inferInstance, fun i ↦ i.elim⟩
  | h_option ih =>
    obtain ⟨U₁, φ₁, u₁, _, h₁, hκ₁, h⟩ := ih (fun i ↦ φ (some i)) (fun i ↦ hu (some i))
    -- Add the last neighbourhood by a fibre product over `S`.
    obtain ⟨z, rfl, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := φ₁) (g := φ none)
      u₁ (u none) (h₁.trans (hu none).symm)
    have : IsIso ((φ none).residueFieldMap (pullback.snd φ₁ (φ none) z)) := hz ▸ inferInstance
    have hκ₂ := Scheme.Pullback.isIso_residueFieldMap_fst (f := φ₁) (g := φ none) z
    refine ⟨pullback φ₁ (φ none), pullback.fst φ₁ (φ none) ≫ φ₁, z, inferInstance, h₁, ?_, ?_⟩
    · rw [Scheme.residueFieldMap_comp]
      exact IsIso.comp_isIso' hκ₁ hκ₂
    · rintro (_ | i)
      · exact ⟨pullback.snd φ₁ (φ none), pullback.condition.symm, hz⟩
      · obtain ⟨ψ, rfl, hψ⟩ := h i
        exact ⟨pullback.fst _ (φ none) ≫ ψ, Category.assoc _ _ _, hψ⟩

/-- A closed open subscheme of an open subscheme which is finite over the target is finite over the
target. -/
private theorem isFinite_ι_comp_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {V V' : X.Opens}
    (h : V' ≤ V) (hV' : IsClosed (V' : Set X)) [IsFinite (V.ι ≫ f)] : IsFinite (V'.ι ≫ f) := by
  have : IsClosedImmersion V'.ι := .of_isPreimmersion _ (by rwa [Scheme.Opens.range_ι])
  rw [← X.homOfLE_ι h] at this
  have := IsClosedImmersion.of_comp (X.homOfLE h) V.ι
  rw [← X.homOfLE_ι h, Category.assoc]
  infer_instance

/-- An open `V` of `X ×[S] U`, finite over `U`, with a single point over `u`, and with unchanged
residue field there, gives such an open in `X ×[S] U'` for any morphism `ψ : U' ⟶ U` of
elementary étale neighbourhoods. This is `Scheme.Hom.exists_finite_open_baseChange` with the
structure morphism of `U'` a variable. -/
private theorem Scheme.Hom.exists_finite_open_of_refinement {X S U U' : Scheme.{u}} (f : X ⟶ S)
    (φ : U ⟶ S) (V : (pullback f φ).Opens) (v : V) {x : X} {u : U}
    [IsFinite (V.ι ≫ pullback.snd f φ)] (hvx : pullback.fst f φ v = x)
    (hvu : pullback.snd f φ v = u) (huniq : ∀ w : V, pullback.snd f φ w = u → w = v)
    [IsIso (φ.residueFieldMap u)] [IsIso ((pullback.fst f φ).residueFieldMap v)]
    {φ' : U' ⟶ S} (ψ : U' ⟶ U) (hψ : ψ ≫ φ = φ') {u' : U'} (hψu : ψ u' = u)
    [hκ : IsIso (φ'.residueFieldMap u')] :
    ∃ (V' : (pullback f φ').Opens) (v' : V'), IsFinite (V'.ι ≫ pullback.snd f φ') ∧
      pullback.fst f φ' v' = x ∧ pullback.snd f φ' v' = u' ∧
      ∀ w : V', pullback.snd f φ' w = u' → w = v' := by
  subst hψ
  have : IsIso (ψ.residueFieldMap u') := by
    have : IsIso (φ.residueFieldMap (ψ u')) := hψu ▸ inferInstance
    have hκ' : IsIso (φ.residueFieldMap (ψ u') ≫ ψ.residueFieldMap u') := by
      have h := hκ
      rw [Scheme.residueFieldMap_comp] at h
      exact h
    exact IsIso.of_isIso_comp_left (φ.residueFieldMap (ψ u')) _
  have : IsIso ((pullback.fst f φ).residueFieldMap (V.ι v)) := by
    rwa [Scheme.Opens.ι_apply]
  obtain ⟨V', v', h₁, h₂, h₃, -, h₄⟩ :=
    f.exists_finite_open_baseChange φ V v u hvu huniq ψ u' hψu
  exact ⟨V', v', h₁, h₂.trans hvx, h₃, h₄⟩

/-- **Étale localization at finitely many quasi-finite points** (Stacks, Lemma 37.41.4 (02LN)).
Let `f : X ⟶ S` be separated and locally of finite type, and let `x i` be finitely many distinct
points over `s` at which `f` is quasi-finite. Then there are an étale `φ : U ⟶ S` and `u : U` with
`φ u = s` and `κ(s) ≅ κ(u)`, and a decomposition of `X ×[S] U` into pairwise disjoint open (hence
closed) subschemes `V i` and `W`, such that `V i` is finite over `U`, the fibre of `V i` over `u` is
a single point `v i`, which lies over `x i` with `κ(x i) ≅ κ(v i)`, and no point of the fibre of `W`
over `u` lies over any of the `x i`. -/
@[stacks 02LN]
theorem Scheme.Hom.exists_elementaryEtale_isCompl_of_forall_quasiFiniteAt {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFiniteType f] [IsSeparated f] {ι : Type*} [Finite ι] {x : ι → X}
    (hx : Function.Injective x) {s : S} (hs : ∀ i, f (x i) = s)
    (hqf : ∀ i, f.QuasiFiniteAt (x i)) :
    ∃ (U : Scheme.{u}) (φ : U ⟶ S) (u : U), Etale φ ∧ φ u = s ∧ IsIso (φ.residueFieldMap u) ∧
      ∃ (V : ι → (pullback f φ).Opens) (W : (pullback f φ).Opens) (v : ∀ i, V i),
        Pairwise (Disjoint on V) ∧ IsCompl (⨆ i, V i) W ∧
        (∀ i, IsFinite ((V i).ι ≫ pullback.snd f φ) ∧ pullback.fst f φ (v i) = x i ∧
          pullback.snd f φ (v i) = u ∧ IsIso ((pullback.fst f φ).residueFieldMap (v i)) ∧
          ∀ w : V i, pullback.snd f φ w = u → w = v i) ∧
        ∀ w : W, pullback.snd f φ w = u → ∀ i, pullback.fst f φ w ≠ x i := by
  -- Split off each point separately, and pass to a common refinement of the neighbourhoods.
  choose U₀ φ₀ u₀ _ hu₀ _ V₀ v₀ hfin₀ hx₀ hv₀ _ huniq₀ using
    fun i ↦ f.exists_elementaryEtale_finite_of_isolated (hqf i)
  obtain ⟨U, φ, u, hφ, hu, hκ, hψ⟩ :=
    Scheme.exists_elementaryEtale_refinement φ₀ fun i ↦ (hu₀ i).trans (hs i)
  have key (i : ι) := (hψ i).elim fun ψ hψ ↦ f.exists_finite_open_of_refinement (φ₀ i) (V₀ i) (v₀ i)
    (hx₀ i) (hv₀ i) (huniq₀ i) ψ hψ.1 hψ.2
  choose V v hfin hvx hvu huniq using key
  have hclosed (i : ι) : IsClosed (V i : Set ↑(pullback f φ)) := by
    have : IsFinite (V i).ι := .of_comp _ (pullback.snd f φ)
    simpa using (V i).ι.isClosedMap.isClosed_range
  -- Make the `V i` disjoint by removing from each of them the others, which do not contain `v i`.
  let V' (i : ι) : (pullback f φ).Opens :=
    ⟨V i ∩ ⋂ j : {j // j ≠ i}, (V j)ᶜ,
      (V i).isOpen.inter (isOpen_iInter_of_finite fun j ↦ (hclosed j).isOpen_compl)⟩
  have hV' (i : ι) : V' i ≤ V i := fun _ h ↦ h.1
  have hclosed' (i : ι) : IsClosed (V' i : Set ↑(pullback f φ)) :=
    (hclosed i).inter (isClosed_iInter fun j ↦ (V j).isOpen.isClosed_compl)
  have hv (i : ι) : (v i : ↑(pullback f φ)) ∈ V' i := by
    refine ⟨(v i).property, Set.mem_iInter.mpr fun ⟨j, hj⟩ hij ↦ hj (hx ?_)⟩
    rw [← hvx i, ← hvx j, ← huniq j ⟨v i, hij⟩ (hvu i)]
  let W : (pullback f φ).Opens :=
    ⟨(⋃ i, (V' i : Set ↑(pullback f φ)))ᶜ, (isClosed_iUnion_of_finite hclosed').isOpen_compl⟩
  refine ⟨U, φ, u, hφ, hu, hκ, V', W, fun i ↦ ⟨v i, hv i⟩, fun i j hij ↦ ?_, ?_, fun i ↦
    ⟨isFinite_ι_comp_of_le _ (hV' i) (hclosed' i), hvx i, hvu i, ?_, fun w hw ↦ ?_⟩,
    fun w hw i hwi ↦ ?_⟩
  · refine Opens.coe_disjoint.mp (Set.disjoint_left.mpr fun z hi hj ↦ ?_)
    exact Set.mem_iInter.mp hj.2 ⟨i, hij⟩ hi.1
  · rw [isCompl_iff, ← Opens.coe_disjoint, codisjoint_iff, ← Opens.coe_inj, Opens.coe_sup,
      Opens.coe_iSup]
    exact ⟨disjoint_compl_right, Set.union_compl_self _⟩
  · have : IsIso (φ.residueFieldMap (pullback.snd f φ (v i))) := (hvu i).symm ▸ hκ
    exact Scheme.Pullback.isIso_residueFieldMap_fst (v i : ↑(pullback f φ))
  · exact Subtype.ext congr(($(huniq i ⟨w, hV' i w.property⟩ hw)).val)
  · -- A point over `u` and `x i` is `v i`, since `κ(s) ≅ κ(u)`.
    have : IsIso (φ.residueFieldMap (pullback.snd f φ (v i))) := (hvu i).symm ▸ hκ
    have h := Scheme.Pullback.eq_of_fst_eq_snd_eq_of_isIso (hwi.trans (hvx i).symm)
      (hw.trans (hvu i).symm)
    exact w.property (Set.mem_iUnion.mpr ⟨i, h ▸ hv i⟩)

/-- **Étale localization at a finite set of quasi-finite points.** Let `f : X ⟶ S` be separated and
locally of finite type, and let `F` be a finite set of points over `s` at which `f` is quasi-finite.
Then there are an étale `φ : U ⟶ S` and `u : U` with `φ u = s` and `κ(s) ≅ κ(u)`, and complementary
open (hence closed) `V` and `W` in `X ×[S] U`, such that `V` is finite over `U` and its points over
`u` are the points over `u` and `F`. This is
`Scheme.Hom.exists_elementaryEtale_isCompl_of_forall_quasiFiniteAt` with the finite components
collected into one. -/
theorem Scheme.Hom.exists_elementaryEtale_isCompl_of_finite {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [IsSeparated f] {F : Set X} (hF : F.Finite) {s : S}
    (hs : ∀ x ∈ F, f x = s) (hqf : ∀ x ∈ F, f.QuasiFiniteAt x) :
    ∃ (U : Scheme.{u}) (φ : U ⟶ S) (u : U), Etale φ ∧ φ u = s ∧ IsIso (φ.residueFieldMap u) ∧
      ∃ V W : (pullback f φ).Opens, IsCompl V W ∧ IsFinite (V.ι ≫ pullback.snd f φ) ∧
        ∀ z, pullback.snd f φ z = u → (z ∈ V ↔ pullback.fst f φ z ∈ F) := by
  have := hF.to_subtype
  obtain ⟨U, φ, u, hφ, hu, hκ, V, W, v, -, hVW, hV, hW⟩ :=
    f.exists_elementaryEtale_isCompl_of_forall_quasiFiniteAt (x := ((↑) : F → X))
      Subtype.val_injective (fun x ↦ hs x x.property) fun x ↦ hqf x x.property
  refine ⟨U, φ, u, hφ, hu, hκ, ⨆ x, V x, W, hVW,
    TauCeti.IsFinite.iSup_ι_comp _ fun x ↦ (hV x).1, fun z hz ↦ ⟨fun hzV ↦ ?_, fun hzF ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := Opens.mem_iSup.mp hzV
    obtain ⟨-, hvx, -, -, huniq⟩ := hV x
    rw [show z = v x from congrArg Subtype.val (huniq ⟨z, hx⟩ hz), hvx]
    exact x.property
  · by_contra hzV
    have hzW := (Opens.mem_sup.mp (hVW.sup_eq_top.ge (Opens.mem_top z))).resolve_left hzV
    exact hW ⟨z, hzW⟩ hz ⟨_, hzF⟩ rfl

/-- **Étale localization at a quasi-finite point**: the case of one point of Stacks, Lemma 37.41.4
(02LN). Let `f : X ⟶ S` be separated and locally of finite type, and quasi-finite at `x`. Then there
are an étale `φ : U ⟶ S` and `u : U` with `φ u = f x` and `κ(f x) ≅ κ(u)`, and complementary open
(hence closed) `V` and `W` in `X ×[S] U`, such that `V` is finite over `U`, the fibre of `V` over
`u` is a single point `v`, which lies over `x` with `κ(x) ≅ κ(v)`, and no point of the fibre of `W`
over `u` lies over `x`. -/
theorem Scheme.Hom.exists_elementaryEtale_isCompl_of_quasiFiniteAt {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFiniteType f] [IsSeparated f] {x : X} (hx : f.QuasiFiniteAt x) :
    ∃ (U : Scheme.{u}) (φ : U ⟶ S) (u : U), Etale φ ∧ φ u = f x ∧ IsIso (φ.residueFieldMap u) ∧
      ∃ (V W : (pullback f φ).Opens) (v : V), IsCompl V W ∧
        IsFinite (V.ι ≫ pullback.snd f φ) ∧ pullback.fst f φ v = x ∧ pullback.snd f φ v = u ∧
        IsIso ((pullback.fst f φ).residueFieldMap v) ∧
        (∀ w : V, pullback.snd f φ w = u → w = v) ∧
        ∀ w : W, pullback.snd f φ w = u → pullback.fst f φ w ≠ x := by
  obtain ⟨U, φ, u, hφ, hu, hκ, V, W, v, -, hVW, hV, hW⟩ :=
    f.exists_elementaryEtale_isCompl_of_forall_quasiFiniteAt (ι := Unit) (x := fun _ ↦ x)
      (Function.injective_of_subsingleton _) (fun _ ↦ rfl) fun _ ↦ hx
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hV ()
  exact ⟨U, φ, u, hφ, hu, hκ, V (), W, v (), by rwa [iSup_unique] at hVW, h₁, h₂, h₃, h₄, h₅,
    fun w hw ↦ hW w hw ()⟩

end AlgebraicGeometry
