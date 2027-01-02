/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.Morphisms.ElementaryEtale.Splitting
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Splitting an étale equivalence relation étale locally

Let `s, t : R ⟶ U` be an étale equivalence relation over a scheme `T`, and let `u` be a point of `U`
at which `U ⟶ T` is quasi-finite and whose orbit is finite. After base change to an elementary étale
neighbourhood `(T', p')` of the image of `u`, an open and closed subscheme `U'` of `U ×[T] T'`
containing a point `u'` over `u` is finite over `T'`, and the restriction `R'` of the relation to
`U'` is an equivalence relation with finite étale projections (Stacks, Lemmas 40.13.1 (03FL) and
40.13.2 (03X5)). A quotient of `U` by `R` is thereby reduced, near the image of `u`, to a quotient
by a finite étale equivalence relation.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.EtaleEquivRel.exists_elementaryEtale_splitting`: the splitting.

## Implementation notes

The Stacks Project treats groupoids with `s` and `t` flat and locally of finite presentation, and
assumes that `R ⟶ T` is separated. For an equivalence relation this follows from the separatedness
of `U ⟶ T`, since `(t, s) : R ⟶ U ×[T] U` is a monomorphism.

`U'` is the open and closed subscheme given by étale localization of `U ⟶ T` at the points of the
orbit of `u`. Since `(t, s)` is a closed immersion, the restriction of the relation to `U'` is
automatically finite over `T'`, so no further shrinking of `T'` is needed.

## References

* [Stacks Project, Lemma 40.13.1](https://stacks.math.columbia.edu/tag/03FL)
* [Stacks Project, Lemma 40.13.2](https://stacks.math.columbia.edu/tag/03X5)
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry TauCeti.CategoryTheory

universe u

variable {R U T : Scheme.{u}} {s t : R ⟶ U}

/-- The relation on the points of `U` given by an equivalence relation is transitive: if `r` relates
`t r` to `s r = t r₀` and `r₀` relates `t r₀` to `s r₀`, then some point relates `t r` to `s r₀`. -/
theorem EtaleEquivRel.exists_apply_eq (hR : EtaleEquivRel s t) {r r₀ : R} (hr : s r = t r₀) :
    ∃ r', t r' = t r ∧ s r' = s r₀ := by
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback r r₀ hr
  refine ⟨hR.trans z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hR.trans_t, Scheme.Hom.comp_apply, hz]
  · rw [← Scheme.Hom.comp_apply, hR.trans_s, Scheme.Hom.comp_apply, hz']

/-- Let `s, t : R ⟶ U` be an étale equivalence relation over `T`. If `h : U ⟶ T` is locally of
finite type and quasi-finite at a point, it is quasi-finite at every related point. -/
theorem EtaleEquivRel.quasiFiniteAt_iff (hR : EtaleEquivRel s t) (h : U ⟶ T)
    [LocallyOfFiniteType h] (w : s ≫ h = t ≫ h) (r : R) :
    h.QuasiFiniteAt (s r) ↔ h.QuasiFiniteAt (t r) := by
  have := hR.etale_s
  have := hR.etale_t
  rw [← Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenMap t.isOpenMap, ← w,
    Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenMap s.isOpenMap]

/-- Let `s', t'` be the base changes of `s, t : R ⟶ U` along `φ : T' ⟶ T`, and `p'` a point of `T'`
with unchanged residue field. The points over `p'` that are related by `s', t'` to a point `x'` over
`p'` are those whose image in `U` is related by `s, t` to the image of `x'`. -/
private theorem exists_map_apply_eq_iff {T' : Scheme.{u}} (h : U ⟶ T) (w : s ≫ h = t ≫ h)
    (φ : T' ⟶ T) {p' : T'} [hκ : IsIso (φ.residueFieldMap p')] {x' z : ↑(pullback h φ)}
    (hx' : pullback.snd h φ x' = p') (hz : pullback.snd h φ z = p') :
    (∃ r, pullback.map (s ≫ h) φ h φ s (𝟙 T') (𝟙 T) (by simp) (by simp) r = x' ∧
      pullback.map (s ≫ h) φ h φ t (𝟙 T') (𝟙 T) (by simp [w]) (by simp) r = z) ↔
      pullback.fst h φ z ∈ t '' (s ⁻¹' {pullback.fst h φ x'}) := by
  constructor
  · rintro ⟨r, rfl, rfl⟩
    refine ⟨pullback.fst (s ≫ h) φ r, ?_, ?_⟩
    · rw [Set.mem_preimage, Set.mem_singleton_iff, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        pullback.lift_fst]
    · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst]
  · rintro ⟨r, hr, hrz⟩
    obtain ⟨q, hq, hq'⟩ := Scheme.Pullback.exists_preimage_pullback (f := s ≫ h) (g := φ) r p' <| by
      rw [Scheme.Hom.comp_apply, show s r = _ from hr, ← Scheme.Hom.comp_apply, pullback.condition,
        Scheme.Hom.comp_apply, hx']
    have hκ₁ : IsIso (φ.residueFieldMap (pullback.snd h φ x')) := hx'.symm ▸ hκ
    have hκ₂ : IsIso (φ.residueFieldMap (pullback.snd h φ z)) := hz.symm ▸ hκ
    refine ⟨q, Scheme.Pullback.eq_of_fst_eq_snd_eq_of_isIso ?_ ?_,
      Scheme.Pullback.eq_of_fst_eq_snd_eq_of_isIso ?_ ?_⟩
    · rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply, hq]
      exact hr
    · rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Category.comp_id, hq', hx']
    · rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply, hq, hrz]
    · rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Category.comp_id, hq', hz]

/-- **Étale localization of an étale equivalence relation** (Stacks, Lemmas 40.13.1 (03FL) and
40.13.2 (03X5), for étale equivalence relations). Let `s, t : R ⟶ U` be an étale equivalence
relation of schemes over `T`, with `h : U ⟶ T` separated and locally of finite type and
`(t, s) : R ⟶ U ×[T] U` universally closed. Let `x` be a point of `U` at which `h` is quasi-finite
and such that `s⁻¹(x)` is finite. Then there are an étale `φ : T' ⟶ T` and a point `p'` over `h x`
with `κ(h x) ≅ κ(p')` and, writing `s', t' : R ×[T] T' ⟶ U ×[T] T'` for the base changes of `s` and
`t`, decompositions of `U ×[T] T'` into open and closed subschemes `U'` and `W` and of `R ×[T] T'`
into `R'` and `W'`, and a point `x'` of `U'` over `x` and `p'`, such that

* `R' = s'⁻¹ U' ⊓ t'⁻¹ U'` is the restriction of `R ×[T] T'` to `U'`;
* `U'` and `R'` are finite over `T'`;
* `R' ⇉ U'` is an étale equivalence relation, and its projections are finite;
* the fibre of `U'` over `p'` is the orbit `t' (s'⁻¹ {x'})` of `x'`, and the fibre of `R'` over `p'`
  is the inverse image of the fibre of `U'` under `s'`. -/
@[stacks 03X5 "for étale equivalence relations"]
theorem EtaleEquivRel.exists_elementaryEtale_splitting (hR : EtaleEquivRel s t) (h : U ⟶ T)
    [LocallyOfFiniteType h] [IsSeparated h] (w : s ≫ h = t ≫ h)
    [UniversallyClosed (pullback.lift t s w.symm)] {x : U} (hx : h.QuasiFiniteAt x)
    (hfin : (s ⁻¹' {x}).Finite) :
    ∃ (T' : Scheme.{u}) (φ : T' ⟶ T) (p' : T'), Etale φ ∧ φ p' = h x ∧
      IsIso (φ.residueFieldMap p') ∧
      let s' : pullback (s ≫ h) φ ⟶ pullback h φ :=
        pullback.map (s ≫ h) φ h φ s (𝟙 T') (𝟙 T) (by simp) (by simp)
      let t' : pullback (s ≫ h) φ ⟶ pullback h φ :=
        pullback.map (s ≫ h) φ h φ t (𝟙 T') (𝟙 T) (by simp [w]) (by simp)
      ∃ (U' W : (pullback h φ).Opens) (W' : (pullback (s ≫ h) φ).Opens) (x' : U'),
        IsCompl U' W ∧ IsCompl (s' ⁻¹ᵁ U' ⊓ t' ⁻¹ᵁ U') W' ∧
        pullback.fst h φ x' = x ∧ pullback.snd h φ x' = p' ∧
        IsFinite (U'.ι ≫ pullback.snd h φ) ∧
        IsFinite ((s' ⁻¹ᵁ U' ⊓ t' ⁻¹ᵁ U').ι ≫ pullback.snd (s ≫ h) φ) ∧
        EtaleEquivRel (s'.resLE U' (s' ⁻¹ᵁ U' ⊓ t' ⁻¹ᵁ U') inf_le_left)
          (t'.resLE U' (s' ⁻¹ᵁ U' ⊓ t' ⁻¹ᵁ U') inf_le_right) ∧
        IsFinite (s'.resLE U' (s' ⁻¹ᵁ U' ⊓ t' ⁻¹ᵁ U') inf_le_left) ∧
        IsFinite (t'.resLE U' (s' ⁻¹ᵁ U' ⊓ t' ⁻¹ᵁ U') inf_le_right) ∧
        (∀ z, pullback.snd h φ z = p' → (z ∈ U' ↔ ∃ r, s' r = x' ∧ t' r = z)) ∧
        ∀ r, pullback.snd (s ≫ h) φ r = p' → (r ∈ s' ⁻¹ᵁ U' ⊓ t' ⁻¹ᵁ U' ↔ s' r ∈ U') := by
  -- Split off the points of the orbit `F` of `x`. It is finite and lies in one fibre of `h`, and
  -- `h` is quasi-finite at its points.
  let F : Set U := t '' (s ⁻¹' {x})
  have hxF : x ∈ F := ⟨hR.refl x, by
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, hR.refl_s]; rfl, by
    rw [← Scheme.Hom.comp_apply, hR.refl_t]; rfl⟩
  obtain ⟨T', φ, p', hφ, hp', hκ, U', W, hVW, hU', hfib⟩ :=
    h.exists_elementaryEtale_isCompl_of_finite (hfin.image t) (s := h x)
      (by rintro _ ⟨r, rfl, rfl⟩; exact congr($w r).symm)
      (by rintro _ ⟨r, rfl, rfl⟩; exact (hR.quasiFiniteAt_iff h w r).mp hx)
  obtain ⟨x', hx'x, hx'p⟩ := Scheme.Pullback.exists_preimage_pullback x p' hp'.symm
  refine ⟨T', φ, p', hφ, hp', hκ, ?_⟩
  intro s' t'
  -- The base change of the relation is an étale equivalence relation with closed `(t', s')`.
  have hR' : EtaleEquivRel s' t' := hR.baseChange h w φ
  have w' : s' ≫ pullback.snd h φ = t' ≫ pullback.snd h φ := by simp [s', t']
  have : UniversallyClosed (pullback.lift t' s' w'.symm) :=
    MorphismProperty.of_isPullback (isPullback_lift_baseChange h w φ) ‹_›
  have := hR'.isClosedImmersion_lift (pullback.snd h φ) w'
  obtain ⟨hs, ht⟩ := isFinite_resLE U' (pullback.snd h φ) w'
  refine ⟨U', W, s' ⁻¹ᵁ W ⊔ t' ⁻¹ᵁ W, ⟨x', (hfib x' hx'p).mpr (by rw [hx'x]; exact hxF)⟩, hVW,
    (hVW.map (Opens.comap s'.base.hom)).inf_sup (hVW.map (Opens.comap t'.base.hom)), hx'x, hx'p,
    hU', ?_, hR'.resLE U', hs, ht, fun z hz ↦ ?_, fun r hr ↦ ⟨fun hr' ↦ hr'.1, fun hr' ↦
      ⟨hr', ?_⟩⟩⟩
  · have : (s' ⁻¹ᵁ U' ⊓ t' ⁻¹ᵁ U').ι ≫ pullback.snd (s ≫ h) φ =
        s'.resLE U' (s' ⁻¹ᵁ U' ⊓ t' ⁻¹ᵁ U') inf_le_left ≫ U'.ι ≫ pullback.snd h φ := by
      rw [Scheme.Hom.resLE_comp_ι_assoc]
      simp [s']
    rw [this]
    infer_instance
  · rw [hfib z hz, exists_map_apply_eq_iff h w φ hx'p hz, hx'x]
  · -- The orbit is stable under the relation.
    have hs₂ : pullback.snd h φ (s' r) = p' := by
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Category.comp_id, hr]
    have ht₂ : pullback.snd h φ (t' r) = p' := by
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Category.comp_id, hr]
    obtain ⟨r₀, hr₀, hr₁⟩ := (hfib _ hs₂).mp hr'
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply] at hr₁
    obtain ⟨r₁, h₁, h₂⟩ := hR.exists_apply_eq hr₁.symm
    refine (hfib _ ht₂).mpr ⟨r₁, h₂.trans hr₀, ?_⟩
    rw [h₁, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst]

end TauCeti.AlgebraicGeometry.Spaces
