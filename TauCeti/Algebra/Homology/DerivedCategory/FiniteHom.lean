/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Linear
import TauCeti.CategoryTheory.Triangulated.Linear
import TauCeti.CategoryTheory.Triangulated.TStructure.Linear

/-!
# Finiteness of derived Hom modules over Noetherian rings

Over a commutative Noetherian ring `A` that is small in the module universe (`[Small.{v} A]`),
derived Hom modules `M ⟶ N`, derived endomorphism algebras `End M`, and images of `A`-algebra
actions `H →ₐ[A] End M` in `DerivedCategory (ModuleCat.{v} A)` are finitely generated
`A`-modules under cohomological boundedness and degreewise finite cohomology alone, without
requiring perfection or finite projective dimension:

* `DerivedCategory.moduleFinite_homology_truncLE_obj` and
  `DerivedCategory.moduleFinite_homology_truncGE_obj`: over any ring `A` (with no smallness or
  Noetherian hypothesis), canonical truncations preserve finite cohomology.
* `ModuleCat.moduleFinite_hom_singleFunctor`: for finitely generated modules
  `X, Y : ModuleCat.{v} A` over a commutative Noetherian ring `A` with `[Small.{v} A]`,
  `((singleFunctor _ a).obj X ⟶ (singleFunctor _ b).obj Y)` is a finite `A`-module for all
  integers `a, b`.
* `DerivedCategory.moduleFinite_hom_of_isLE_of_isGE`: when `[Small.{v} A]`, if `M.IsLE b`,
  `N.IsGE c`, and `H^i(M)` and `H^i(N)` are finite `A`-modules for all `c ≤ i ≤ b`, then
  `M ⟶ N` is a finite `A`-module.
* `DerivedCategory.moduleFinite_end_of_isGE_of_isLE` and
  `DerivedCategory.moduleFinite_algHom_range_of_isGE_of_isLE`: when `[Small.{v} A]`, if `M` has
  `M.IsGE a`, `M.IsLE b`, and finite cohomology on `[a, b]`, then `End M` and the range of any
  `A`-algebra homomorphism `H →ₐ[A] End M` are finite `A`-modules.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, Invent. Math. 244
  (2026), 45–141, proof of Lemma 2.4.3.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

universe t w v u

namespace DerivedCategory

section TruncFinite

variable {A : Type u} [Ring A]

private theorem moduleFinite_of_isZero {M : ModuleCat.{v} A} (hM : IsZero M) :
    Module.Finite A M :=
  have := ModuleCat.isZero_iff_subsingleton.mp hM
  inferInstance

variable [HasDerivedCategory.{w} (ModuleCat.{v} A)]

/-- If `H^i(X)` is a finite `A`-module, then so is `H^i(τ_{≤ n} X)` (for `i > n` it is zero). -/
theorem moduleFinite_homology_truncLE_obj (X : DerivedCategory (ModuleCat.{v} A)) (n i : ℤ)
    [Module.Finite A ((homologyFunctor (ModuleCat.{v} A) i).obj X)] :
    Module.Finite A
      ((homologyFunctor (ModuleCat.{v} A) i).obj ((TStructure.t.truncLE n).obj X)) := by
  by_cases hi : i ≤ n
  · have : IsIso ((homologyFunctor (ModuleCat.{v} A) i).map ((TStructure.t.truncLEι n).app X)) :=
      isIso_homologyFunctor_map_truncLEι_app X hi
    let e : (homologyFunctor (ModuleCat.{v} A) i).obj ((TStructure.t.truncLE n).obj X) ≅
        (homologyFunctor (ModuleCat.{v} A) i).obj X :=
      asIso ((homologyFunctor (ModuleCat.{v} A) i).map ((TStructure.t.truncLEι n).app X))
    exact Module.Finite.equiv e.symm.toLinearEquiv
  · exact moduleFinite_of_isZero (isZero_of_isLE ((TStructure.t.truncLE n).obj X) n i (by omega))

/-- If `H^i(X)` is a finite `A`-module, then so is `H^i(τ_{≥ n} X)` (for `i < n` it is zero). -/
theorem moduleFinite_homology_truncGE_obj (X : DerivedCategory (ModuleCat.{v} A)) (n i : ℤ)
    [Module.Finite A ((homologyFunctor (ModuleCat.{v} A) i).obj X)] :
    Module.Finite A
      ((homologyFunctor (ModuleCat.{v} A) i).obj ((TStructure.t.truncGE n).obj X)) := by
  by_cases hi : n ≤ i
  · have : IsIso ((homologyFunctor (ModuleCat.{v} A) i).map ((TStructure.t.truncGEπ n).app X)) :=
      isIso_homologyFunctor_map_truncGEπ_app X hi
    let e : (homologyFunctor (ModuleCat.{v} A) i).obj X ≅
        (homologyFunctor (ModuleCat.{v} A) i).obj ((TStructure.t.truncGE n).obj X) :=
      asIso ((homologyFunctor (ModuleCat.{v} A) i).map ((TStructure.t.truncGEπ n).app X))
    exact Module.Finite.equiv e.toLinearEquiv
  · exact moduleFinite_of_isZero (isZero_of_isGE ((TStructure.t.truncGE n).obj X) n i (by omega))

end TruncFinite

end DerivedCategory

namespace ModuleCat

open _root_.DerivedCategory

variable {A : Type u} [CommRing A] [Small.{v} A] [IsNoetherianRing A]
  [HasDerivedCategory.{w} (ModuleCat.{v} A)]

/-- Over a commutative Noetherian ring `A` with `[Small.{v} A]`, morphisms between finitely
generated modules in `ModuleCat.{v} A` placed in any degrees `a, b : ℤ` form a finite
`A`-module. -/
theorem moduleFinite_hom_singleFunctor (X Y : ModuleCat.{v} A) [Module.Finite A X]
    [Module.Finite A Y] (a b : ℤ) :
    Module.Finite A ((singleFunctor (ModuleCat.{v} A) a).obj X ⟶
      (singleFunctor (ModuleCat.{v} A) b).obj Y) := by
  by_cases hba : b ≤ a
  · let n : ℕ := (a - b).toNat
    have hn : a - b = n := by omega
    exact Module.Finite.equiv
      (DerivedCategory.singleFunctorHomLinearEquivExt A X Y a b n hn).symm
  · have : Subsingleton ((singleFunctor (ModuleCat.{v} A) a).obj X ⟶
        (singleFunctor (ModuleCat.{v} A) b).obj Y) :=
      ⟨fun f g ↦ (TStructure.t.zero f a b (by omega)).trans
        (TStructure.t.zero g a b (by omega)).symm⟩
    infer_instance

end ModuleCat

namespace DerivedCategory

section FiniteHom

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{v} A)]

private theorem moduleFinite_hom_of_isZero
    {X Y : DerivedCategory (ModuleCat.{v} A)} (h : IsZero X ∨ IsZero Y) :
    Module.Finite A (X ⟶ Y) := by
  have : Subsingleton (X ⟶ Y) := by
    rcases h with hX | hY
    · exact ⟨fun f g ↦ (hX.eq_of_src f 0).trans (hX.eq_of_src g 0).symm⟩
    · exact ⟨fun f g ↦ (hY.eq_of_tgt f 0).trans (hY.eq_of_tgt g 0).symm⟩
  infer_instance

private theorem moduleFinite_of_isGE_of_isLE_induction
    (P : DerivedCategory (ModuleCat.{v} A) → Prop)
    (hsingle : ∀ (X : DerivedCategory (ModuleCat.{v} A)) (n : ℤ) [X.IsGE n] [X.IsLE n],
      Module.Finite A ((homologyFunctor (ModuleCat.{v} A) n).obj X) → P X)
    (hzero : ∀ X, IsZero X → P X)
    (htri : ∀ (X : DerivedCategory (ModuleCat.{v} A)) (b₀ b₁ : ℤ), b₀ + 1 = b₁ →
      P ((TStructure.t.truncLE b₀).obj X) → P ((TStructure.t.truncGE b₁).obj X) → P X) :
    ∀ (k : ℕ) (X : DerivedCategory (ModuleCat.{v} A)) (a b : ℤ) (_ : b - a ≤ k)
      [X.IsGE a] [X.IsLE b],
      (∀ i, a ≤ i → i ≤ b → Module.Finite A ((homologyFunctor (ModuleCat.{v} A) i).obj X)) →
      P X
  | 0, X, a, b, hk, _, _, hX => by
    by_cases hab : a = b
    · subst hab
      exact hsingle X a (hX a le_rfl le_rfl)
    · exact hzero X (TStructure.t.isZero X b a (by omega))
  | k + 1, X, a, b, hk, _, _, hX => by
    by_cases hk' : b - a ≤ k
    · exact moduleFinite_of_isGE_of_isLE_induction P hsingle hzero htri k X a b hk' hX
    · refine htri X (b - 1) b (by omega) ?_ ?_
      · exact moduleFinite_of_isGE_of_isLE_induction P hsingle hzero htri k _ a (b - 1)
          (by omega) fun i hia hib ↦
            have := hX i hia (by omega)
            moduleFinite_homology_truncLE_obj X (b - 1) i
      · exact moduleFinite_of_isGE_of_isLE_induction P hsingle hzero htri k _ b b
          (by omega) fun i hib₁ hib₂ ↦
            have := hX i (by omega) hib₂
            moduleFinite_homology_truncGE_obj X b i

variable [Small.{v} A] [IsNoetherianRing A]

private theorem moduleFinite_hom_of_isGE_of_isLE_single_single
    (M N : DerivedCategory (ModuleCat.{v} A)) (a c : ℤ)
    [M.IsGE a] [M.IsLE a] [N.IsGE c] [N.IsLE c]
    (hM : Module.Finite A ((homologyFunctor (ModuleCat.{v} A) a).obj M))
    (hN : Module.Finite A ((homologyFunctor (ModuleCat.{v} A) c).obj N)) :
    Module.Finite A (M ⟶ N) := by
  have : Module.Finite A
      ((singleFunctor (ModuleCat.{v} A) a).obj ((homologyFunctor (ModuleCat.{v} A) a).obj M) ⟶
        (singleFunctor (ModuleCat.{v} A) c).obj ((homologyFunctor (ModuleCat.{v} A) c).obj N)) :=
    ModuleCat.moduleFinite_hom_singleFunctor _ _ a c
  exact Module.Finite.equiv
    (Linear.homCongr A (isoSingleFunctorHomology M a) (isoSingleFunctorHomology N c)).symm

private theorem moduleFinite_hom_of_isGE_of_isLE
    (M N : DerivedCategory (ModuleCat.{v} A)) (a b c e : ℤ)
    [M.IsGE a] [M.IsLE b] [N.IsGE c] [N.IsLE e]
    (hM : ∀ i, a ≤ i → i ≤ b → Module.Finite A ((homologyFunctor (ModuleCat.{v} A) i).obj M))
    (hN : ∀ i, c ≤ i → i ≤ e → Module.Finite A ((homologyFunctor (ModuleCat.{v} A) i).obj N)) :
    Module.Finite A (M ⟶ N) := by
  have hleft_single : ∀ (M' : DerivedCategory (ModuleCat.{v} A)) (a' : ℤ)
      [M'.IsGE a'] [M'.IsLE a'],
      Module.Finite A ((homologyFunctor (ModuleCat.{v} A) a').obj M') →
      Module.Finite A (M' ⟶ N) := fun M' a' _ _ hM' ↦
    moduleFinite_of_isGE_of_isLE_induction (fun Y ↦ Module.Finite A (M' ⟶ Y))
      (fun Y d _ _ hY ↦ moduleFinite_hom_of_isGE_of_isLE_single_single M' Y a' d hM' hY)
      (fun Y hY ↦ moduleFinite_hom_of_isZero (Or.inr hY))
      (fun Y b₀ b₁ hb h₁ h₃ ↦ by
        let T := (TStructure.t.triangleLEGE b₀ b₁ hb).obj Y
        have hT : T ∈ distTriang (DerivedCategory (ModuleCat.{v} A)) :=
          TStructure.t.triangleLEGE_distinguished b₀ b₁ hb Y
        rw [← TStructure.t.triangleLEGE_obj_obj₁ b₀ b₁ hb Y] at h₁
        rw [← TStructure.t.triangleLEGE_obj_obj₃ b₀ b₁ hb Y] at h₃
        have : IsNoetherian A (M' ⟶ T.obj₃) := isNoetherian_of_isNoetherianRing_of_finite A _
        exact T.moduleFinite_hom_of_distTriang_right hT M')
      (e - c).toNat N c e (by omega) hN
  exact moduleFinite_of_isGE_of_isLE_induction (fun X ↦ Module.Finite A (X ⟶ N))
    (fun X d _ _ hX ↦ hleft_single X d hX)
    (fun X hX ↦ moduleFinite_hom_of_isZero (Or.inl hX))
    (fun X b₀ b₁ hb h₁ h₃ ↦ by
      let T := (TStructure.t.triangleLEGE b₀ b₁ hb).obj X
      have hT : T ∈ distTriang (DerivedCategory (ModuleCat.{v} A)) :=
        TStructure.t.triangleLEGE_distinguished b₀ b₁ hb X
      rw [← TStructure.t.triangleLEGE_obj_obj₁ b₀ b₁ hb X] at h₁
      rw [← TStructure.t.triangleLEGE_obj_obj₃ b₀ b₁ hb X] at h₃
      have : IsNoetherian A (T.obj₁ ⟶ N) := isNoetherian_of_isNoetherianRing_of_finite A _
      exact T.moduleFinite_hom_of_distTriang_left hT N)
    (b - a).toNat M a b (by omega) hM

/-- Over a commutative Noetherian ring `A` with `[Small.{v} A]`, if `M` is concentrated in
degrees `≤ b`, `N` is concentrated in degrees `≥ c`, and `H^i(M)` and `H^i(N)` are finite
`A`-modules for all `c ≤ i ≤ b`, then `M ⟶ N` is a finite `A`-module.

This sharpens the endomorphism-finiteness step in the proof of Boxer–Pilloni, Lemma 2.4.3: no lower
bound on `M` or upper bound on `N` is needed, because `M ⟶ N` is linearly equivalent to
`(τ_{≥ c} M) ⟶ (τ_{≤ b} N)`. -/
theorem moduleFinite_hom_of_isLE_of_isGE (M N : DerivedCategory (ModuleCat.{v} A)) (b c : ℤ)
    [M.IsLE b] [N.IsGE c]
    (hM : ∀ i, c ≤ i → i ≤ b → Module.Finite A ((homologyFunctor (ModuleCat.{v} A) i).obj M))
    (hN : ∀ i, c ≤ i → i ≤ b → Module.Finite A ((homologyFunctor (ModuleCat.{v} A) i).obj N)) :
    Module.Finite A (M ⟶ N) := by
  have hM' : ∀ i, c ≤ i → i ≤ b →
      Module.Finite A
        ((homologyFunctor (ModuleCat.{v} A) i).obj ((TStructure.t.truncGE c).obj M)) :=
    fun i hic hib ↦ have := hM i hic hib; moduleFinite_homology_truncGE_obj M c i
  have hN' : ∀ i, c ≤ i → i ≤ b →
      Module.Finite A
        ((homologyFunctor (ModuleCat.{v} A) i).obj ((TStructure.t.truncLE b).obj N)) :=
    fun i hic hib ↦ have := hN i hic hib; moduleFinite_homology_truncLE_obj N b i
  have : Module.Finite A ((TStructure.t.truncGE c).obj M ⟶ (TStructure.t.truncLE b).obj N) :=
    moduleFinite_hom_of_isGE_of_isLE _ _ c b c b hM' hN'
  exact Module.Finite.equiv <|
    (TStructure.t.homTruncLELinearEquiv A ((TStructure.t.truncGE c).obj M) N b).trans
      (TStructure.t.homTruncGELinearEquiv A M N c)

/-- Over a commutative Noetherian ring `A` with `[Small.{v} A]`, if `M` is concentrated in `[a, b]`
with finite cohomology on `[a, b]`, then `End M` is a finite `A`-module. -/
theorem moduleFinite_end_of_isGE_of_isLE (M : DerivedCategory (ModuleCat.{v} A)) (a b : ℤ)
    [M.IsGE a] [M.IsLE b]
    (hM : ∀ i, a ≤ i → i ≤ b → Module.Finite A ((homologyFunctor (ModuleCat.{v} A) i).obj M)) :
    Module.Finite A (End M) := by
  have : Module.Finite A (M ⟶ M) := moduleFinite_hom_of_isLE_of_isGE M M b a hM hM
  exact Module.Finite.equiv End.linearEquiv.symm

/-- Over a commutative Noetherian ring `A` with `[Small.{v} A]`, if `M` is concentrated in `[a, b]`
with finite cohomology on `[a, b]`, then the image of any `A`-algebra homomorphism
`α : H →ₐ[A] End M` is a finite `A`-module. -/
theorem moduleFinite_algHom_range_of_isGE_of_isLE {H : Type t} [Semiring H] [Algebra A H]
    (M : DerivedCategory (ModuleCat.{v} A)) (a b : ℤ) [M.IsGE a] [M.IsLE b]
    (hM : ∀ i, a ≤ i → i ≤ b → Module.Finite A ((homologyFunctor (ModuleCat.{v} A) i).obj M))
    (α : H →ₐ[A] End M) :
    Module.Finite A α.range := by
  have : Module.Finite A (End M) := moduleFinite_end_of_isGE_of_isLE M a b hM
  exact Module.Finite.of_injective α.range.val.toLinearMap Subtype.val_injective

end FiniteHom

end DerivedCategory
