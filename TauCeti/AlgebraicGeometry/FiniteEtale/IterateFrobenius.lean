/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Etale

/-!
# Finite étale covers descend along factors of an iterated Frobenius

Let `φ : T ⟶ S` and `ψ : S ⟶ T` be morphisms of schemes of characteristic `p` whose composites in
both orders are the `n`-fold absolute Frobenii of `T` and `S`. The absolute Frobenius of an étale
scheme over a base is the base change of the absolute Frobenius of the base
(`AlgebraicGeometry.Scheme.Hom.isPullback_iterateFrobenius_of_etale`), so a finite étale cover `A`
of `T` is the base change along `φ` of its base change along `ψ`. A morphism over `S` from `A` to
an étale `S`-scheme descends as well
(`TauCeti.FiniteEtaleScheme.exists_isPullback_of_comp_eq_iterateFrobenius`).

For a finite purely inseparable extension `L/K` of fields of characteristic `p`, a high power of
the Frobenius of `L` has values in `K`, so base change along `Spec L ⟶ Spec K` gives such a pair
for every scheme over `K` (`TauCeti.FiniteEtaleScheme.exists_isPullback_of_isPurelyInseparable`).
This is the case of a finite purely inseparable extension of the topological invariance of finite
étale covers.

## References

* A. Grothendieck, *SGA 1*, Exposé IX, 4.10, topological invariance of finite étale covers.
* The Stacks Project, Proposition 58.8.4 (tag 0BQN), finite étale covers and universal
  homeomorphisms.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T : Scheme.{u}} (p : ℕ) [Fact p.Prime]

/-- **Finite étale covers descend along a factor of an iterated Frobenius.** Let `φ : T ⟶ S` and
`ψ : S ⟶ T` be such that `φ ≫ ψ` and `ψ ≫ φ` are the `n`-fold absolute Frobenii of `T` and `S`.
Every finite étale cover `A` of `T` is the base change along `φ` of a finite étale cover `B` of
`S`, and every morphism over `S` from `A` to an étale `S`-scheme `Y` factors through `B`. -/
theorem exists_isPullback_of_comp_eq_iterateFrobenius (n : ℕ) (hT : (p : Γ(T, ⊤)) = 0)
    (hS : (p : Γ(S, ⊤)) = 0) {φ : T ⟶ S} {ψ : S ⟶ T} (hφ : φ ≫ ψ = T.iterateFrobenius p hT n)
    (hψ : ψ ≫ φ = S.iterateFrobenius p hS n) {A Y : Scheme.{u}}
    (α : A ⟶ T) [IsFinite α] [Etale α]
    (q : Y ⟶ S) [Etale q] (i : A ⟶ Y) (hi : i ≫ q = α ≫ φ) :
    ∃ (B : Scheme.{u}) (β : B ⟶ S) (_ : IsFinite β) (_ : Etale β) (a : A ⟶ B) (v : B ⟶ Y),
      IsPullback a α β φ ∧ a ≫ v = i ∧ v ≫ q = β := by
  have hA := Scheme.Hom.isPullback_iterateFrobenius_of_etale α p hT n
  have hY := Scheme.Hom.isPullback_iterateFrobenius_of_etale q p hS n
  have hF := Scheme.iterateFrobenius_naturality (Scheme.natCast_eq_zero_of_hom α hT)
    (Scheme.natCast_eq_zero_of_hom q hS) i n
  let a : A ⟶ pullback α ψ :=
    pullback.lift (A.iterateFrobenius p _ n) (α ≫ φ)
      (by rw [Category.assoc, hφ]; exact hA.w)
  let v : pullback α ψ ⟶ Y := hY.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _)
    (by rw [Category.assoc, hi, pullback.condition_assoc, hψ])
  refine ⟨_, pullback.snd α ψ, inferInstance, inferInstance, a, v, ?_, ?_, hY.lift_snd _ _ _⟩
  · refine .of_right (h₁₂ := pullback.fst α ψ) (h₂₂ := ψ) (v₁₃ := α) ?_ ?_
      (IsPullback.of_hasPullback α ψ)
    · simpa [a, hφ] using hA
    · simp [a]
  · apply hY.hom_ext
    · rw [Category.assoc, hY.lift_fst, pullback.lift_fst_assoc]
      exact hF
    · rw [Category.assoc, hY.lift_snd, pullback.lift_snd, hi]

/-- **Finite étale covers descend along purely inseparable field extensions of finite exponent.**
Let `L/K` be a purely inseparable extension of fields of finite exponent, for instance a finite one,
and `T = S ×_K L` for a `K`-scheme `S`. Every finite étale cover `A` of `T` is the base change of a
finite étale cover `B` of `S`, and every morphism over `S` from `A` to an étale `S`-scheme `Y`
factors through `B`. -/
theorem exists_isPullback_of_isPurelyInseparable {K L : Type u} [Field K] [Field L] [Algebra K L]
    [IsPurelyInseparable.HasExponent K L] {φ : T ⟶ S} {r : T ⟶ Spec (.of L)} {s : S ⟶ Spec (.of K)}
    (sq : IsPullback φ r s (Spec.algebraMap K L))
    {A Y : Scheme.{u}} (α : A ⟶ T) [IsFinite α] [Etale α] (q : Y ⟶ S) [Etale q] (i : A ⟶ Y)
    (hi : i ≫ q = α ≫ φ) :
    ∃ (B : Scheme.{u}) (β : B ⟶ S) (_ : IsFinite β) (_ : Etale β) (a : A ⟶ B) (v : B ⟶ Y),
      IsPullback a α β φ ∧ a ≫ v = i ∧ v ≫ q = β := by
  obtain ⟨p, hp⟩ := ExpChar.exists K
  obtain ⟨n, hn⟩ : ∃ n, IsPurelyInseparable.exponent K L ≤ n := ⟨_, le_rfl⟩
  rcases hp with _ | hprime
  · -- In characteristic zero `L = K`, so `φ` is an isomorphism.
    have hbij : Function.Bijective (algebraMap K L) := ⟨(algebraMap K L).injective, fun a ↦ by
      simpa using IsPurelyInseparable.exponent_def' K 1 a⟩
    have : IsIso (CommRingCat.ofHom (algebraMap K L)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hbij
    have : IsIso φ := sq.isIso_fst_of_isIso
    exact ⟨A, α ≫ φ, inferInstance, inferInstance, 𝟙 _, i, .of_horiz_isIso ⟨by simp⟩, by simp, hi⟩
  · -- In characteristic `p` the `n`-fold Frobenius of `L` has values in `K` for some `n`.
    have : Fact p.Prime := ⟨hprime⟩
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have hK := Scheme.natCast_spec_eq_zero (p := p) (.of K)
    have hL := Scheme.natCast_spec_eq_zero (p := p) (.of L)
    have hS := Scheme.natCast_eq_zero_of_hom s hK
    have hT := Scheme.natCast_eq_zero_of_hom r hL
    let θ : Spec (.of K) ⟶ Spec (.of L) :=
      Spec.map (CommRingCat.ofHom (IsPurelyInseparable.iterateFrobenius K L p hn))
    have hθ₁ : θ ≫ Spec.algebraMap K L =
        (Spec (.of K)).iterateFrobenius p hK n := by
      rw [← Scheme.Spec_map_iterateFrobenius, ← Spec.map_comp]
      congr 1
      ext a
      simp [IsPurelyInseparable.iterateFrobenius_algebraMap, iterateFrobenius_def]
    have hθ₂ : Spec.algebraMap K L ≫ θ =
        (Spec (.of L)).iterateFrobenius p hL n := by
      rw [← Scheme.Spec_map_iterateFrobenius, ← Spec.map_comp]
      congr 1
      ext a
      simp [IsPurelyInseparable.algebraMap_iterateFrobenius, iterateFrobenius_def]
    let ψ : S ⟶ T := sq.lift (S.iterateFrobenius p hS n) (s ≫ θ)
      (by rw [Category.assoc, hθ₁, Scheme.iterateFrobenius_naturality hS hK])
    refine exists_isPullback_of_comp_eq_iterateFrobenius p n hT hS (ψ := ψ) ?_
      (sq.lift_fst _ _ _) α q i hi
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, Scheme.iterateFrobenius_naturality hT hS]
    · rw [Category.assoc, sq.lift_snd, ← Category.assoc, sq.w, Category.assoc, hθ₂,
        Scheme.iterateFrobenius_naturality hT hL]

end TauCeti.FiniteEtaleScheme
