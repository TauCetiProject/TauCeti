/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.SectionClasses
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.PullbackIso
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.CategoryTheory.Aut.Basic

/-!
# Rational points with the same class of Galois sections

Let `X` be quasi-compact, quasi-separated and geometrically connected over a field `k`, and let
`κ_X : X(k) → Sect(X/k)` be the section map
(`TauCeti.FiniteEtaleScheme.sectionClass`). For rational points `a` and `b` of `X`, the following
are equivalent:

* `κ_X(a) = κ_X(b)`;
* some étale path from a geometric point over `a` to one over `b` is invariant under the absolute
  Galois group of `k`: it intertwines the homomorphisms from `π₁(Spec k)` given by `a` and `b`
  (`TauCeti.FiniteEtaleScheme.sectionClass_eq_sectionClass_iff_exists_path`);
* the functors `a^*` and `b^*` from finite étale `X`-schemes to finite étale `k`-schemes are
  isomorphic (`TauCeti.FiniteEtaleScheme.sectionClass_eq_sectionClass_iff_nonempty_pullback_iso`).

In particular, if `κ_X(a) = κ_X(b)`, then a finite étale cover of `X` has a rational point over `a`
exactly when it has one over `b`
(`TauCeti.FiniteEtaleScheme.exists_comp_eq_iff_of_sectionClass_eq`). This is how the section map
is shown to separate rational points: `a` and `b` have different classes as soon as some finite
étale cover has a rational point over one of them and not over the other.

## References

* J. Stix, *Rational points and arithmetic of fundamental groups*, Lecture Notes in Math.
  **2054**, Springer, 2013.
-/

public section

open CategoryTheory AlgebraicGeometry GroupExtension

universe u

namespace TauCeti.FiniteEtaleScheme

variable {Ω Ω₀ : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω₀] [IsSepClosed Ω₀] {k K : Type u}
  [Field k] [Field K] [IsSepClosed K] [Algebra k K] [Algebra.IsAlgebraic k K] {X : Scheme.{u}}
  [CompactSpace X] [QuasiSeparatedSpace X]
  (p : X ⟶ Spec (.of k)) [ConnectedSpace ↥(Limits.pullback p (Spec.algebraMap k K))]
  {x : Spec (.of Ω) ⟶ Limits.pullback p (Spec.algebraMap k K)} {x' : Spec (.of Ω) ⟶ X}
  {y : Spec (.of Ω) ⟶ Spec (.of k)}
  (hx : x ≫ Limits.pullback.fst p (Spec.algebraMap k K) = x') (hy : x' ≫ p = y)
  (a : Spec (.of k) ⟶ X) (ha : a ≫ p = 𝟙 _) (b : Spec (.of k) ⟶ X) (hb : b ≫ p = 𝟙 _)

/-- Conjugating by an isomorphism and then by its inverse does nothing. -/
private theorem symm_conjAut_conjAut {C : Type*} [Category* C] {Y Z : C} (γ : Y ≅ Z) (σ : Aut Y) :
    γ.symm.conjAut (γ.conjAut σ) = σ := by
  rw [← Iso.conjAut_symm_apply, MulEquiv.symm_apply_apply]

/-- One direction of `sectionClass_eq_sectionClass_iff_exists_path`. -/
private theorem exists_path_of_sectionClass_eq {y₀ : Spec (.of Ω₀) ⟶ Spec (.of k)}
    {x₀ x₁ : Spec (.of Ω₀) ⟶ X} (h₀ : y₀ ≫ a = x₀) (h₁ : y₀ ≫ b = x₁)
    (h : sectionClass p hx hy a ha = sectionClass p hx hy b hb) :
    ∃ ε : fiber x₀ ≅ fiber x₁, ∀ σ : Aut (fiber y₀),
      ε.conjAut (mapAutFiber a h₀ σ) = mapAutFiber b h₁ σ := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  have hf₀ : x₀ ≫ p = y₀ := by rw [← h₀, Category.assoc, ha, Category.comp_id]
  have hf₁ : x₁ ≫ p = y₀ := by rw [← h₁, Category.assoc, hb, Category.comp_id]
  obtain ⟨δ⟩ := nonempty_fiber_iso x₁ x'
  obtain ⟨γ⟩ := nonempty_fiber_iso x₀ x'
  rw [sectionClass_eq_mk_rationalPointPathSplitting p hx hy a ha h₀ hf₀ γ,
    sectionClass_eq_mk_rationalPointPathSplitting p hx hy b hb h₁ hf₁ δ,
    ContinuousConjClasses.mk_eq_mk_iff, ← Splitting.mem_orbit_iff_isConj] at h
  obtain ⟨g, hg⟩ := h
  -- After changing `δ` by the loop `g`, the two Galois sections are equal.
  let δ' : fiber x₁ ≅ fiber x' := δ ≪≫ g.asIso
  have hδ' (σ : Aut (fiber y)) :
      mapAutFiberSection p a h₀ hf₀ hy γ σ = mapAutFiberSection p b h₁ hf₁ hy δ' σ := by
    have hgδ : (.of (δ.symm ≪≫ δ') : Aut (fiber x')) = g := by
      ext1
      simp [δ']
    rw [mapAutFiberSection_eq_conj_conj p b h₁ hf₁ hy δ δ', hgδ]
    simpa [Splitting.smul_apply] using (DFunLike.congr_fun hg σ).symm
  -- Follow the path `γ δ'⁻¹` after a loop at `x₀` coming from `Spec k`, so that the image in
  -- `Spec k` of the composite is the constant path.
  refine ⟨mapFiberIso a h₀ h₀ (mapFiberIso p hf₁ hy δ' ≪≫ (mapFiberIso p hf₀ hy γ).symm) ≪≫
    γ ≪≫ δ'.symm, fun σ ↦ ?_⟩
  have hσ := hδ' ((mapFiberIso p hf₁ hy δ').conjAut σ)
  rw [mapAutFiberSection_apply, mapAutFiberSection_apply, ← Iso.trans_conjAut] at hσ
  rw [Iso.trans_conjAut, Iso.trans_conjAut, ← mapAutFiber_conjAut a h₀ h₀, hσ,
    symm_conjAut_conjAut, symm_conjAut_conjAut]

/-- **Equal section classes and invariant paths.** Two rational points `a` and `b` have the same
class in `Sect(X/k)` exactly when there is an étale path `ε` from the geometric point `x₀` over `a`
to the geometric point `x₁` over `b`, both given by the geometric point `y₀` of `Spec k`, which is
invariant under `π₁(Spec k, y₀)`: conjugation by `ε` carries the homomorphism
`π₁(Spec k, y₀) → π₁(X, x₀)` given by `a` to the homomorphism `π₁(Spec k, y₀) → π₁(X, x₁)` given
by `b`. -/
theorem sectionClass_eq_sectionClass_iff_exists_path {y₀ : Spec (.of Ω₀) ⟶ Spec (.of k)}
    {x₀ x₁ : Spec (.of Ω₀) ⟶ X} (h₀ : y₀ ≫ a = x₀) (h₁ : y₀ ≫ b = x₁) :
    sectionClass p hx hy a ha = sectionClass p hx hy b hb ↔
      ∃ ε : fiber x₀ ≅ fiber x₁, ∀ σ : Aut (fiber y₀),
        ε.conjAut (mapAutFiber a h₀ σ) = mapAutFiber b h₁ σ := by
  have := connectedSpace_of_connectedSpace_pullback p (Spec.algebraMap k K)
  have hf₀ : x₀ ≫ p = y₀ := by rw [← h₀, Category.assoc, ha, Category.comp_id]
  have hf₁ : x₁ ≫ p = y₀ := by rw [← h₁, Category.assoc, hb, Category.comp_id]
  obtain ⟨δ⟩ := nonempty_fiber_iso x₁ x'
  refine ⟨exists_path_of_sectionClass_eq p hx hy a ha b hb h₀ h₁, ?_⟩
  rintro ⟨ε, hε⟩
  -- The image of `ε` in `Spec k` acts trivially on `π₁(Spec k, y₀)`.
  have hp (σ : Aut (fiber y₀)) : (mapFiberIso p hf₀ hf₁ ε).conjAut σ = σ := by
    have h := congrArg (mapAutFiber p hf₁) (hε σ)
    rwa [mapAutFiber_conjAut p hf₀ hf₁, mapAutFiber_mapAutFiber_of_comp_eq_id ha h₀ hf₀,
      mapAutFiber_mapAutFiber_of_comp_eq_id hb h₁ hf₁] at h
  rw [sectionClass_eq_mk_rationalPointPathSplitting p hx hy a ha h₀ hf₀ (ε ≪≫ δ),
    sectionClass_eq_mk_rationalPointPathSplitting p hx hy b hb h₁ hf₁ δ]
  congr 1
  refine DFunLike.ext _ _ fun σ ↦ ?_
  obtain ⟨σ, rfl⟩ := (mapFiberIso p hf₀ hy (ε ≪≫ δ)).conjAut.surjective σ
  have hσ : (mapFiberIso p hf₀ hy (ε ≪≫ δ)).conjAut σ =
      (mapFiberIso p hf₁ hy δ).conjAut σ := by
    rw [mapFiberIso_trans p hf₀ hf₁ hy, Iso.trans_conjAut, hp]
  rw [coe_rationalPointPathSplitting, coe_rationalPointPathSplitting, mapAutFiberSection_apply,
    mapAutFiberSection_apply, symm_conjAut_conjAut, hσ, symm_conjAut_conjAut,
    Iso.trans_conjAut, hε]

/-- **Equal section classes and base change functors.** Two rational points `a` and `b` have the
same class in `Sect(X/k)` exactly when base change along `a` and along `b` are isomorphic functors
from finite étale `X`-schemes to finite étale `k`-schemes. -/
theorem sectionClass_eq_sectionClass_iff_nonempty_pullback_iso :
    sectionClass p hx hy a ha = sectionClass p hx hy b hb ↔
      Nonempty (pullback a ≅ pullback b) :=
  (sectionClass_eq_sectionClass_iff_exists_path p hx hy a ha b hb rfl rfl).trans
    (nonempty_pullback_iso_iff (y := Spec.algebraMap k K) rfl rfl).symm

variable {a ha b hb} in
/-- **Section classes detect rational points of finite étale covers.** If the rational points `a`
and `b` of `X` have the same class in `Sect(X/k)`, then a finite étale cover `f : Y ⟶ X` has a
rational point over `a` exactly when it has one over `b`. -/
theorem exists_comp_eq_iff_of_sectionClass_eq
    (h : sectionClass p hx hy a ha = sectionClass p hx hy b hb) {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsFinite f] [Etale f] :
    (∃ l : Spec (.of k) ⟶ Y, l ≫ f = a) ↔ ∃ l : Spec (.of k) ⟶ Y, l ≫ f = b :=
  let ⟨θ⟩ := (sectionClass_eq_sectionClass_iff_nonempty_pullback_iso p hx hy a ha b hb).1 h
  exists_comp_eq_iff_of_pullback_iso θ f

end TauCeti.FiniteEtaleScheme
