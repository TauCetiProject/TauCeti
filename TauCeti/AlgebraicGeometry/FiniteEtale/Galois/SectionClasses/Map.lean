/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Functoriality.Path
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Clopen
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.GroupTheory.GroupExtension.ActionOnSplittings

/-!
# Functoriality of classes of Galois sections

Let `f : X ⟶ Y` be a morphism of schemes over a field `k`, where `X` and `Y` are quasi-compact,
quasi-separated and geometrically connected, and let `x` and `w` be geometric points of `X_K` and
`Y_K`. An étale path `γ` in `Y` from the image of `x` to `w` gives a homomorphism
`γ f_* : π₁(X, x) → π₁(Y, w)`, which covers the isomorphism `π₁(Spec k, x) ≃ π₁(Spec k, w)` given by
the image of `γ`. Transporting Galois sections along both gives a map of classes of Galois sections

`TauCeti.FiniteEtaleScheme.SectionClasses.map f : Sect(X/k) → Sect(Y/k)`.

It does not depend on `γ`: another path conjugates the homomorphism by an element of `π₁(Y, w)`, and
classes of Galois sections are also the orbits of the whole group `π₁(Y, w)` acting by conjugation
on both sides. The path may in particular be the image of a path in `Y_K`. A path in `Y`
may act nontrivially on constant covers; its action on `π₁(Spec k)` is then accounted for by the
isomorphism of quotient groups, so the transported homomorphism is still a section.

As `x` and `w` are arbitrary, with values in different separably closed fields and even over
different separably closed algebraic extensions of `k`, the case of the identity of `X` is the
canonical bijection between the sets `Sect(X/k)` for two geometric base points
(`TauCeti.FiniteEtaleScheme.SectionClasses.basePointEquiv`).

## Main definitions

* `TauCeti.FiniteEtaleScheme.pathSplitting`: the Galois section of a rational point `a` for an
  étale path in `X` starting at any geometric point over `a`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.map`: the map of classes of Galois sections induced by
  a morphism over `k`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.basePointEquiv`: independence of the base point.

## Main results

* `TauCeti.FiniteEtaleScheme.sectionClass_eq_mk_pathSplitting`: the class of a rational point is
  the class of its Galois section for any étale path in `X`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.map_eq_mapOfEquiv`: independence of the path.
* `TauCeti.FiniteEtaleScheme.SectionClasses.map_id`,
  `TauCeti.FiniteEtaleScheme.SectionClasses.map_map`: functoriality.
* `TauCeti.FiniteEtaleScheme.SectionClasses.map_sectionClass`: `κ_Y (f a) = f_* (κ_X a)`.
* `TauCeti.FiniteEtaleScheme.SectionClasses.eq_sectionClass_of_isIso`: `Sect(Spec k/k)` has exactly
  one element.

## References

* J. Stix, *Rational points and arithmetic of fundamental groups*, Lecture Notes in Math.
  **2054**, Springer, 2013.
-/

public section

open CategoryTheory AlgebraicGeometry GroupExtension

universe u

namespace TauCeti.FiniteEtaleScheme

variable {Ω Ω' Ω'' Ω₀ : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω'] [Field Ω'']
  [IsSepClosed Ω''] [Field Ω₀] [IsSepClosed Ω₀] {k K K' K'' : Type u} [Field k] [Field K]
  [IsSepClosed K] [Algebra k K] [Algebra.IsAlgebraic k K] [Field K'] [IsSepClosed K']
  [Algebra k K'] [Algebra.IsAlgebraic k K'] [Field K''] [IsSepClosed K''] [Algebra k K'']
  [Algebra.IsAlgebraic k K''] {X Y Z : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace Z] [QuasiSeparatedSpace Z]

section PathSplitting

variable (p : X ⟶ Spec (.of k)) [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]
  {x : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {x' : Spec (.of Ω) ⟶ X}
  {y : Spec (.of Ω) ⟶ Spec (.of k)}
  (hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x') (hy : x' ≫ p = y)
  (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _) {y₀ : Spec (.of Ω₀) ⟶ Spec (.of k)}
  {x₀ : Spec (.of Ω₀) ⟶ X} (hs : y₀ ≫ a = x₀) (hf : x₀ ≫ p = y₀)

/-- **The Galois section of a rational point** `a`, given an étale path `γ` in `X` from any
geometric point over `a` to the base point. In `TauCeti.FiniteEtaleScheme.rationalPointSplitting`
the path is the image of a path in `X_K`. -/
noncomputable def pathSplitting (γ : fiber x₀ ≅ fiber x') :
    (arithmeticExtension p hx hy).Splitting where
  toMonoidHom := (mapAutFiberSection p a hs hf hy γ).toMonoidHom
  rightInverse_rightHom σ := by simp [ha]

@[simp]
theorem coe_pathSplitting (γ : fiber x₀ ≅ fiber x') :
    ⇑(pathSplitting p hx hy a ha hs hf γ) = mapAutFiberSection p a hs hf hy γ :=
  (rfl)

theorem continuous_pathSplitting (γ : fiber x₀ ≅ fiber x') :
    Continuous (pathSplitting p hx hy a ha hs hf γ) := by
  rw [coe_pathSplitting]
  exact (mapAutFiberSection p a hs hf hy γ).continuous

/-- **The class of a rational point is the class of its Galois section for any étale path in `X`**
from any geometric point over `a` to the base point. -/
theorem sectionClass_eq_mk_pathSplitting (γ : fiber x₀ ≅ fiber x') :
    sectionClass p hx hy a ha =
      ContinuousConjClasses.mk (pathSplitting p hx hy a ha hs hf γ)
        (continuous_pathSplitting p hx hy a ha hs hf γ) := by
  obtain ⟨α⟩ := nonempty_fiber_iso (Limits.pullbackSection p (Spec.algebraMap k K)
    (Spec.algebraMap k K ≫ a) (by rw [Category.assoc, ha, Category.comp_id])) x
  obtain ⟨β⟩ := nonempty_fiber_iso y₀ (Spec.algebraMap k K)
  rw [sectionClass_eq_mk p hx hy a ha α, ContinuousConjClasses.mk_eq_mk_iff,
    ← Splitting.mem_orbit_iff_isConj]
  -- Move the image `α'` of `α` in `X` to the point `y₀` along `β`, and compare with `γ`.
  let α' := mapFiberIso (Limits.pullback.fst p (Spec.algebraMap k K))
    (Limits.pullbackSection_fst p _ _ _) hx α
  let γ' := mapFiberIso a hs rfl β ≪≫ α'
  refine ⟨.of (γ.symm ≪≫ γ'), DFunLike.ext _ _ fun σ ↦ ?_⟩
  have h := mapAutFiberSection_trans p a rfl
    (by rw [Category.assoc, ha, Category.comp_id]) hy ha hs hf β α'
  calc _ = mapAutFiberSection p a hs hf hy γ' σ := by
        rw [mapAutFiberSection_eq_conj_conj p a hs hf hy γ γ']
        simp [Splitting.smul_apply, -mapAutFiber_apply_asIso]
    _ = _ := by rw [h, coe_rationalPointSplitting, rationalPointSection_def]

end PathSplitting

namespace SectionClasses

variable {p : X ⟶ Spec (.of k)} [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]
  {x : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {x' : Spec (.of Ω) ⟶ X}
  {y : Spec (.of Ω) ⟶ Spec (.of k)}
  {hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x'} {hy : x' ≫ p = y}
  {q : Y ⟶ Spec (.of k)} [ConnectedSpace ↥(Limits.pullback q (Spec.algebraMap k K'))]
  {w : Spec (.of Ω') ⟶ Limits.pullback q (Spec.algebraMap k K')} {w' : Spec (.of Ω') ⟶ Y}
  {z : Spec (.of Ω') ⟶ Spec (.of k)}
  (hw : w ≫ Limits.pullback.fst q (Spec.algebraMap k K') = w') (hz : w' ≫ q = z)
  (f : X ⟶ Y) (hf : f ≫ q = p)

include hf in
/-- For a morphism `f` over `k` and an étale path `γ` in `Y`, the homomorphism `mapAutFiberPath` of
arithmetic fundamental groups covers conjugation by the image of `γ` in `Spec k`. -/
theorem rightHom_mapAutFiberPath {v : Spec (.of Ω) ⟶ Y} (hv : x' ≫ f = v) (hvq : v ≫ q = y)
    (γ : fiber v ≅ fiber w') (σ : Aut (fiber x')) :
    (arithmeticExtension q hw hz).rightHom (mapAutFiberPath f hv γ σ) =
      (mapFiberIso q hvq hz γ).continuousConjAut ((arithmeticExtension p hx hy).rightHom σ) := by
  simpa [-mapAutFiber_apply_asIso] using mapAutFiber_mapAutFiberPath f hv hf hvq hz hy γ σ

/-- **The map of classes of Galois sections induced by a morphism** `f : X ⟶ Y` over `k`, for
arbitrary geometric base points `x` of `X_K` and `w` of `Y_K'`: the class of `s` goes to the class
of `s` transported along `f` and along any étale path in `Y` from the image of `x` to `w`
(`TauCeti.FiniteEtaleScheme.SectionClasses.map_eq_mapOfEquiv`). -/
noncomputable def map : SectionClasses p hx hy → SectionClasses q hw hz :=
  have : ConnectedSpace Y := connectedSpace_of_connectedSpace_pullback q (Spec.algebraMap k K')
  let γ := (nonempty_fiber_iso (x' ≫ f) w').some
  ContinuousConjClasses.mapOfEquiv (mapAutFiberPath f rfl γ)
    (mapFiberIso q (by rw [Category.assoc, hf, hy]) hz γ).continuousConjAut
    (rightHom_mapAutFiberPath hw hz f hf rfl _ γ)

/-- **Independence of the path.** The map of classes of Galois sections induced by `f` can be
computed with any étale path `γ` in `Y` from the image `v` of the base point `x` to the base point
`w`. -/
theorem map_eq_mapOfEquiv {v : Spec (.of Ω) ⟶ Y} (hv : x' ≫ f = v) (hvq : v ≫ q = y)
    (γ : fiber v ≅ fiber w') :
    map (hx := hx) (hy := hy) hw hz f hf =
      ContinuousConjClasses.mapOfEquiv (mapAutFiberPath f hv γ)
        (mapFiberIso q hvq hz γ).continuousConjAut
        (rightHom_mapAutFiberPath hw hz f hf hv hvq γ) := by
  subst hv
  exact ContinuousConjClasses.mapOfEquiv_eq_of_conj _ _ _ _ _ (mapAutFiberPath_eq_conj f rfl γ _)

/-- The identity of `X` induces the identity on classes of Galois sections. -/
@[simp]
theorem map_id (h : 𝟙 X ≫ p = p) (c : SectionClasses p hx hy) : map hx hy (𝟙 X) h c = c := by
  rw [map_eq_mapOfEquiv hx hy (𝟙 X) h (Category.comp_id x') hy (Iso.refl _),
    ContinuousConjClasses.mapOfEquiv_eq_of_conj (.id _) (.refl _) (fun _ ↦ rfl) _ 1 fun σ ↦ by
      rw [mapAutFiberPath_refl, mapAutFiber_id]
      simp]
  exact (ContinuousConjClasses.mapOfEquiv_refl _ (fun _ ↦ rfl) c).trans
    (ContinuousConjClasses.map_id c)

variable {r : Z ⟶ Spec (.of k)} [ConnectedSpace ↥(Limits.pullback r (Spec.algebraMap k K''))]
  {t : Spec (.of Ω'') ⟶ Limits.pullback r (Spec.algebraMap k K'')} {t' : Spec (.of Ω'') ⟶ Z}
  {b : Spec (.of Ω'') ⟶ Spec (.of k)}
  (ht : t ≫ Limits.pullback.fst r (Spec.algebraMap k K'') = t') (hb : t' ≫ r = b)

/-- **Functoriality of classes of Galois sections**: the maps induced by `f` and `g` compose to the
map induced by `f ≫ g`, for any three base points. -/
theorem map_map (g : Y ⟶ Z) (hg : g ≫ r = q) (c : SectionClasses p hx hy) :
    map ht hb g hg (map hw hz f hf c) =
      map ht hb (f ≫ g) (by rw [Category.assoc, hg, hf]) c := by
  have := connectedSpace_of_connectedSpace_pullback q (Spec.algebraMap k K')
  have := connectedSpace_of_connectedSpace_pullback r (Spec.algebraMap k K'')
  obtain ⟨γ⟩ := nonempty_fiber_iso (x' ≫ f) w'
  obtain ⟨δ⟩ := nonempty_fiber_iso (w' ≫ g) t'
  rw [map_eq_mapOfEquiv hw hz f hf rfl (by rw [Category.assoc, hf, hy]) γ,
    map_eq_mapOfEquiv ht hb g hg rfl (by rw [Category.assoc, hg, hz]) δ,
    map_eq_mapOfEquiv ht hb (f ≫ g) _ (Category.assoc _ _ _).symm
      (by simp only [Category.assoc, hg, hf, hy]) (mapFiberIso g rfl rfl γ ≪≫ δ),
    ContinuousConjClasses.mapOfEquiv_mapOfEquiv]
  refine congrFun (ContinuousConjClasses.mapOfEquiv_eq_of_conj _ _ _ _ 1 fun σ ↦ ?_) c
  simpa using mapAutFiberPath_mapAutFiberPath f rfl rfl rfl rfl (Category.assoc _ _ _).symm γ δ σ

/-- **The section map is natural**: the map of classes of Galois sections induced by `f` sends the
class `κ_X(a)` of a rational point `a` of `X` to the class `κ_Y(b)` of its image `b`. -/
@[simp]
theorem map_sectionClass (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _) :
    map hw hz f hf (sectionClass p hx hy a ha) =
      sectionClass q hw hz (a ≫ f) (by rw [Category.assoc, hf, ha]) := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  have := connectedSpace_of_connectedSpace_pullback q (Spec.algebraMap k K')
  have ha' : (Spec.algebraMap k K ≫ a) ≫ p = Spec.algebraMap k K := by
    rw [Category.assoc, ha, Category.comp_id]
  have haf : ((Spec.algebraMap k K ≫ a) ≫ f) ≫ q = Spec.algebraMap k K := by
    rw [Category.assoc, hf, ha']
  obtain ⟨α⟩ := nonempty_fiber_iso (Spec.algebraMap k K ≫ a) x'
  obtain ⟨γ⟩ := nonempty_fiber_iso (x' ≫ f) w'
  have hvq : (x' ≫ f) ≫ q = y := by rw [Category.assoc, hf, hy]
  rw [map_eq_mapOfEquiv hw hz f hf rfl hvq γ,
    sectionClass_eq_mk_pathSplitting p hx hy a ha rfl ha' α, ContinuousConjClasses.mapOfEquiv_mk,
    sectionClass_eq_mk_pathSplitting q hw hz (a ≫ f) _ (Category.assoc _ _ _).symm haf
      (mapFiberIso f rfl rfl α ≪≫ γ)]
  congr 1
  refine DFunLike.ext _ _ fun σ ↦ ?_
  obtain ⟨σ, rfl⟩ := (mapFiberIso q hvq hz γ).continuousConjAut.surjective σ
  have h := mapAutFiberPath_mapAutFiberSection (f := q) (s := a ≫ f) (f' := p) (s' := a) (g := f)
    (r := 𝟙 _) (by rw [hf, Category.comp_id]) (Category.id_comp _).symm rfl ha'
    (Category.comp_id _) rfl (Category.assoc _ _ _).symm haf hy rfl (Category.comp_id _) hvq hz
    α γ σ
  rw [mapAutFiberPath_id] at h
  rw [Splitting.mapOfMulEquiv_apply, coe_pathSplitting q]
  refine Eq.trans ?_ h
  exact congrArg (fun τ ↦ mapAutFiberPath f rfl γ (mapAutFiberSection p a rfl ha' hy α τ))
    ((mapFiberIso q hvq hz γ).continuousConjAut.toMulEquiv.symm_apply_apply σ)

/-- **`Sect(Spec k/k)` has exactly one element**: if the structure morphism `p` is an isomorphism,
every class of Galois sections is the class of the rational point `inv p`. -/
theorem eq_sectionClass_of_isIso [IsIso p] (c : SectionClasses p hx hy) :
    c = sectionClass p hx hy (inv p) (IsIso.inv_hom_id p) := by
  have h (s t : (arithmeticExtension p hx hy).Splitting) : s = t :=
    DFunLike.ext _ _ fun σ ↦ (mapAutFiber_bijective_of_mono p hy).1 <| by
      simpa [-mapAutFiber_apply_asIso] using
        (s.rightHom_splitting σ).trans (t.rightHom_splitting σ).symm
  obtain ⟨γ⟩ := nonempty_fiber_iso (Limits.pullbackSection p (Spec.algebraMap k K)
    (Spec.algebraMap k K ≫ inv p)
    (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])) x
  rw [sectionClass_eq_mk p hx hy _ _ γ]
  induction c using ContinuousConjClasses.induction_on with
  | mk s hs =>
    congr 1
    exact h _ _

section BasePoint

variable [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K'))]
  {x₂ : Spec (.of Ω') ⟶ Limits.pullback p (Spec.algebraMap k K')} {x₂' : Spec (.of Ω') ⟶ X}
  {y₂ : Spec (.of Ω') ⟶ Spec (.of k)}
  (hx₂ : x₂ ≫ Limits.pullback.fst p (Spec.algebraMap k K') = x₂') (hy₂ : x₂' ≫ p = y₂)

variable (hx hy) in
/-- **`Sect(X/k)` does not depend on the geometric base point**: the canonical bijection between the
classes of Galois sections for two base points, the map induced by the identity of `X`. The base
points may also lie over different separably closed algebraic extensions of `k`. -/
noncomputable def basePointEquiv : SectionClasses p hx hy ≃ SectionClasses p hx₂ hy₂ where
  toFun := map hx₂ hy₂ (𝟙 X) (Category.id_comp p)
  invFun := map hx hy (𝟙 X) (Category.id_comp p)
  left_inv c := by simp [map_map]
  right_inv c := by simp [map_map]

theorem basePointEquiv_apply (c : SectionClasses p hx hy) :
    basePointEquiv hx hy hx₂ hy₂ c = map hx₂ hy₂ (𝟙 X) (Category.id_comp p) c :=
  (rfl)

@[simp]
theorem basePointEquiv_symm :
    (basePointEquiv hx hy hx₂ hy₂).symm = basePointEquiv hx₂ hy₂ hx hy :=
  (rfl)

@[simp]
theorem basePointEquiv_self (c : SectionClasses p hx hy) : basePointEquiv hx hy hx hy c = c :=
  map_id (Category.id_comp p) c

/-- The bijections between the sets of classes for different base points are compatible with the
section map. -/
@[simp]
theorem basePointEquiv_sectionClass (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _) :
    basePointEquiv hx hy hx₂ hy₂ (sectionClass p hx hy a ha) = sectionClass p hx₂ hy₂ a ha := by
  simp [basePointEquiv_apply]

end BasePoint

end SectionClasses

end TauCeti.FiniteEtaleScheme
