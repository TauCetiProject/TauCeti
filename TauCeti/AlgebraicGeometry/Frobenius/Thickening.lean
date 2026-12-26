/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.CategoryTheory.Comma.Over

/-!
# Frobenius through a square-zero quotient

Positive iterates of the absolute Frobenius of an affine scheme factor through any
square-zero closed subscheme. This lets one evaluate Frobenius on a lifted point
using just its reduction.

Over a finite field with `q` elements the same holds after base change: for the `q`-power Frobenius
of a scheme `X` over the field, the value of its base change to `S` at a point of `X` with values
in an affine `S`-scheme depends only on the restriction of the point to a square-zero closed
subscheme.

## Main results

* `AlgebraicGeometry.Scheme.exists_comp_SpecMap_quotient_mk_eq_iterateFrobenius`: positive iterates
  of the absolute Frobenius factor through a square-zero closed subscheme.
* `AlgebraicGeometry.Scheme.exists_comp_pullback_map_qPowerFrobeniusOver_comp_eq`: the base change
  of the `q`-power Frobenius, on points of a square-zero thickening, factors through the restriction
  to the closed subscheme.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime]

/-- Absolute Frobenius, iterated a positive number of times, factors through the inclusion
of the spectrum of a square-zero quotient. -/
theorem exists_comp_SpecMap_quotient_mk_eq_iterateFrobenius {B : CommRingCat.{u}}
    (hB : (p : Γ(Spec B, ⊤)) = 0) (I : Ideal B) (hI : I ^ 2 = ⊥) {n : ℕ} (hn : 0 < n) :
    ∃ v : Spec B ⟶ Spec (.of (B ⧸ I)),
      v ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
        (Spec B).iterateFrobenius p hB n := by
  have hBp : (p : B) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (ΓSpecIso B).hom hB
  have hpow (b : B) (hb : b ∈ I) : TauCeti.powRingHom B p hBp b = 0 := by
    rw [TauCeti.powRingHom_apply]
    exact Ideal.pow_eq_zero_of_mem hI (Fact.out : p.Prime).two_le hb
  let φ := Ideal.Quotient.lift I (TauCeti.powRingHom B p hBp) hpow
  have hφ : Spec.map (CommRingCat.ofHom φ) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = (Spec B).frobenius p hB := by
    rw [← Spec_map_powRingHom B hBp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      Ideal.Quotient.lift_comp_mk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨_ ≫ Spec.map (CommRingCat.ofHom φ), by
    rw [Category.assoc, hφ, iterateFrobenius_succ]⟩

/-- Let `k` be a finite field with `q = p ^ a` elements, `S` a scheme over `k` and `φ : X ⟶ Y` a
morphism of `k`-schemes. Let `j : T ⟶ T'` be the inclusion of the closed subscheme of an affine
`S`-scheme `T'` defined by an ideal of square zero, and let `σ` be the base change to `S` of the
composite of the `q`-power Frobenius of `X` with `φ`. For a `T'`-point `z` of the base change of
`X`, the point `z ≫ σ` depends only on the restriction `j ≫ z` of `z` to `T`, through a map `r` from
`T`-points to `T'`-points. The restriction of `r z` to `T` is `z ≫ σ`, for every `T`-point `z`. -/
theorem exists_comp_pullback_map_qPowerFrobeniusOver_comp_eq (k : Type u) [Field k] [CharP k p]
    (a : ℕ) (ha : Nat.card k = p ^ a) {X Y : Over (Spec (CommRingCat.of k))} (φ : X ⟶ Y)
    {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of k)) {B : CommRingCat.{u}} (I : Ideal B)
    (hI : I ^ 2 = ⊥) (h : Spec B ⟶ S) :
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let j : Over.mk (i ≫ h) ⟶ Over.mk h := Over.homMk i
    let σ := (Over.pullback s).map (qPowerFrobeniusOver k a ha X ≫ φ)
    ∃ r : (Over.mk (i ≫ h) ⟶ (Over.pullback s).obj X) → (Over.mk h ⟶ (Over.pullback s).obj Y),
      (∀ z, r (j ≫ z) = z ≫ σ) ∧ ∀ z, j ≫ r z = z ≫ σ := by
  intro i j σ
  let adj := Over.mapPullbackAdj s
  let j' := (Over.map s).map j
  have hB : (p : Γ(Spec B, ⊤)) = 0 :=
    natCast_eq_zero_of_hom ((Over.map s).obj (Over.mk h)).hom
      (natCast_spec_eq_zero (p := p) (.of k))
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h0 ↦
    not_subsingleton k (Nat.card_eq_one_iff_unique.1 (by rw [ha, h0, pow_zero])).1
  obtain ⟨v, hv⟩ := exists_comp_SpecMap_quotient_mk_eq_iterateFrobenius hB I hI ha0
  have hv' : v ≫ j'.left = (qPowerFrobeniusOver k a ha ((Over.map s).obj (Over.mk h))).left := by
    rw [Over.map_map_left, qPowerFrobeniusOver_left, qPowerFrobenius_eq_iterated]
    exact hv
  let t : (Over.map s).obj (Over.mk h) ⟶ (Over.map s).obj (Over.mk (i ≫ h)) :=
    Over.homMk v ((j'.comp_hom_eq_of_comp_left_eq hv').trans (Over.w _))
  have ht : t ≫ j' = qPowerFrobeniusOver k a ha ((Over.map s).obj (Over.mk h)) :=
    Over.OverMorphism.ext hv'
  have : Mono j' := by
    have : Mono j'.left := by
      rw [Over.map_map_left]
      exact inferInstanceAs (Mono i)
    exact Over.mono_of_mono_left j'
  have htj : j' ≫ t = qPowerFrobeniusOver k a ha ((Over.map s).obj (Over.mk (i ≫ h))) := by
    apply (cancel_mono j').mp
    rw [Category.assoc, ht, comp_qPowerFrobeniusOver]
  refine ⟨fun z ↦ adj.homEquiv _ Y (t ≫ (adj.homEquiv _ X).symm z ≫ φ), fun z ↦ ?_, fun z ↦ ?_⟩
  · simp only [adj.homEquiv_naturality_left_symm]
    rw [Category.assoc, reassoc_of% ht, ← comp_qPowerFrobeniusOver_assoc,
      adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  · simp only [← adj.homEquiv_naturality_left]
    rw [reassoc_of% htj, ← comp_qPowerFrobeniusOver_assoc, adj.homEquiv_naturality_right,
      Equiv.apply_symm_apply]

end AlgebraicGeometry.Scheme
