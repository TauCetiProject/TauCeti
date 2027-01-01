/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import TauCeti.Analysis.CStarAlgebra.Category.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Order, congruence, and operator-order bounds

In a C*-category `C`, each endomorphism algebra `CategoryTheory.End X` carries the spectral
partial order `CStarAlgebra.spectralOrder (End X)`. This file proves:

* congruence positivity and monotonicity across arbitrary objects
  `a ↦ End.of (f ≫ a.asHom ≫ dagger f)` and `a ↦ End.of (dagger g ≫ a.asHom ≫ g)`;
* operator-order composition bounds `CategoryTheory.End.self_comp_dagger_comp_le` and
  `CategoryTheory.End.dagger_comp_self_comp_le` in `End X` (whose specializations
  `self_comp_dagger_comp_le f (dagger g)` and `dagger_comp_self_comp_le (dagger f) g` give the
  categorical Cauchy–Schwarz inequalities);
* `CategoryTheory.End.sqrt_asHom_comp_eq_comp_sqrt_asHom`: an arrow which intertwines two positive
  endomorphisms intertwines their square roots;
* `TauCeti.CStarCategory.self_comp_dagger_eq_norm_sq_smul_id` and
  `TauCeti.CStarCategory.dagger_comp_self_eq_norm_sq_smul_id`: when the source (respectively
  target) of `f` has scalar endomorphisms, `f ≫ dagger f` (respectively `dagger f ≫ f`) is
  `‖f‖ ^ 2` times the identity; the versions with suffix `_of_eq_smul` assume only that this
  endomorphism is a scalar;
* `TauCeti.CStarCategory.ofSpectrumNonneg`: constructing a `TauCeti.CStarCategory` instance from
  spectral nonnegativity of `End.of (f ≫ dagger f)` over `ℂ` instead of explicit square-root
  witnesses `exists_self_comp_dagger_eq`.

## References

* P. Ghez, R. Lima, J. E. Roberts, *W\*-categories*, Pacific J. Math. 120 (1985), 79–109.
* P. D. Mitchener, *C\*-categories*, Proc. London Math. Soc. (3) 84 (2002), 375–404.
-/

public section

noncomputable section

open CategoryTheory TauCeti

universe v u

namespace CategoryTheory.End

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
variable {X Y Z : C}

/-- Congruence `a ↦ End.of (f ≫ a.asHom ≫ dagger f)` sends positive elements of `End Y` to
positive elements of `End X` for any `f : X ⟶ Y`. -/
theorem comp_comp_dagger_nonneg (f : X ⟶ Y) {a : End Y} (ha : 0 ≤ a) :
    0 ≤ End.of (f ≫ a.asHom ≫ dagger f) := by
  simpa using comp_comp_dagger_mono f ha

/-- Dual congruence `a ↦ End.of (dagger g ≫ a.asHom ≫ g)` sends positive elements of `End X` to
positive elements of `End Y` for any `g : X ⟶ Y`. -/
theorem dagger_comp_comp_nonneg (g : X ⟶ Y) {a : End X} (ha : 0 ≤ a) :
    0 ≤ End.of (dagger g ≫ a.asHom ≫ g) := by
  simpa only [dagger_dagger] using comp_comp_dagger_nonneg (dagger g) ha

/-- Dual congruence `a ↦ End.of (dagger g ≫ a.asHom ≫ g)` is monotone from `End X` to `End Y`. -/
theorem dagger_comp_comp_mono (g : X ⟶ Y) {a b : End X} (hab : a ≤ b) :
    End.of (dagger g ≫ a.asHom ≫ g) ≤ End.of (dagger g ≫ b.asHom ≫ g) := by
  simpa only [dagger_dagger] using comp_comp_dagger_mono (dagger g) hab

/-- Categorical operator-order bound: `End.of ((f ≫ g) ≫ dagger (f ≫ g))` is bounded in `End X` by
`(‖g‖ ^ 2) • End.of (f ≫ dagger f)`. Specializing `g` to `dagger h` gives the operator-order
Cauchy–Schwarz inequality for `f ≫ dagger h`. -/
theorem self_comp_dagger_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    End.of ((f ≫ g) ≫ dagger (f ≫ g)) ≤ (‖g‖ ^ 2) • End.of (f ≫ dagger f) := by
  simpa only [Category.assoc, dagger_comp, End.norm_of,
    CStarCategory.norm_self_comp_dagger] using
    End.comp_comp_dagger_le_norm_smul f (End.of (g ≫ dagger g))
      (End.self_comp_dagger_nonneg g).isSelfAdjoint

/-- Dual operator-order bound: `End.of (dagger (f ≫ g) ≫ (f ≫ g))` is bounded in `End Z` by
`(‖f‖ ^ 2) • End.of (dagger g ≫ g)`. Specializing `f` to `dagger h` gives the operator-order
Cauchy–Schwarz inequality for `dagger h ≫ g`. -/
theorem dagger_comp_self_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    End.of (dagger (f ≫ g) ≫ (f ≫ g)) ≤ (‖f‖ ^ 2) • End.of (dagger g ≫ g) := by
  simpa only [dagger_comp, dagger_dagger, CStarCategory.norm_dagger] using
    self_comp_dagger_comp_le (dagger g) (dagger f)

/-- The arrow underlying a positive endomorphism is self-adjoint. -/
theorem dagger_asHom_of_nonneg {a : End X} (ha : 0 ≤ a) : dagger a.asHom = a.asHom :=
  congrArg End.asHom ha.isSelfAdjoint.star_eq

/-- **Square roots of intertwined positive endomorphisms are intertwined.** If `f : X ⟶ Y`
intertwines the positive endomorphisms `a` of `X` and `b` of `Y`, then it intertwines their square
roots. -/
theorem sqrt_asHom_comp_eq_comp_sqrt_asHom {a : End X} {b : End Y} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : X ⟶ Y} (h : a.asHom ≫ f = f ≫ b.asHom) :
    (CFC.sqrt a).asHom ≫ f = f ≫ (CFC.sqrt b).asHom := by
  have hs : (CFC.sqrt a).asHom ≫ (CFC.sqrt a).asHom = a.asHom :=
    congrArg End.asHom (CFC.sqrt_mul_sqrt_self a ha)
  have ht : (CFC.sqrt b).asHom ≫ (CFC.sqrt b).asHom = b.asHom :=
    congrArg End.asHom (CFC.sqrt_mul_sqrt_self b hb)
  have hs' : dagger (CFC.sqrt a).asHom = (CFC.sqrt a).asHom :=
    dagger_asHom_of_nonneg (CFC.sqrt_nonneg a)
  have ht' : dagger (CFC.sqrt b).asHom = (CFC.sqrt b).asHom :=
    dagger_asHom_of_nonneg (CFC.sqrt_nonneg b)
  rw [← sub_eq_zero]
  set s := (CFC.sqrt a).asHom with hsdef
  set t := (CFC.sqrt b).asHom
  set g := s ≫ f - f ≫ t with hg
  -- The defect `g` satisfies `s ≫ g = -(g ≫ t)`, so `s ≫ g ≫ dagger g` is both positive, as a
  -- product of commuting positive elements, and negative.
  have hsg : s ≫ g = -(g ≫ t) := by
    rw [hg, Preadditive.comp_sub, Preadditive.sub_comp, reassoc_of% hs, h, Category.assoc,
      Category.assoc, ht, neg_sub]
  have hneg : End.of (g ≫ dagger g) * CFC.sqrt a =
      -End.of (g ≫ (CFC.sqrt b).asHom ≫ dagger g) := by
    ext
    simp only [End.mul_asHom, End.neg_asHom]
    rw [← hsdef, ← Category.assoc, hsg, Preadditive.neg_comp, Category.assoc]
  have hpos := comp_comp_dagger_nonneg g (CFC.sqrt_nonneg b)
  have hG := self_comp_dagger_nonneg g
  have hcomm : Commute (End.of (g ≫ dagger g)) (CFC.sqrt a) :=
    (hG.isSelfAdjoint.commute_iff (CFC.sqrt_nonneg a).isSelfAdjoint).2
      (hneg ▸ hpos.isSelfAdjoint.neg)
  have hzero : s ≫ g ≫ dagger g = 0 := by
    have h₀ := le_antisymm (hneg.trans_le (neg_nonpos.2 hpos))
      (hcomm.mul_nonneg hG (CFC.sqrt_nonneg a))
    exact congrArg End.asHom h₀
  have hsg₀ : s ≫ g = 0 := by
    rw [← CStarCategory.self_comp_dagger_eq_zero, dagger_comp, Category.assoc,
      reassoc_of% hzero, Limits.zero_comp]
  have hgt₀ : g ≫ t = 0 := by rwa [hsg, neg_eq_zero] at hsg₀
  -- Hence `g ≫ dagger g = g ≫ dagger f ≫ s`, whose square vanishes.
  have hgg : g ≫ dagger g = g ≫ dagger f ≫ s := by
    conv_lhs => rw [hg, dagger_sub, dagger_comp, dagger_comp, hs', ht', ← hg]
    rw [Preadditive.comp_sub, reassoc_of% hgt₀, Limits.zero_comp, sub_zero]
  rw [← CStarCategory.self_comp_dagger_eq_zero, ← CStarCategory.self_comp_dagger_eq_zero]
  conv_lhs => rw [dagger_comp, dagger_dagger]; enter [1]; rw [hgg]
  rw [Category.assoc, Category.assoc, reassoc_of% hsg₀, Limits.zero_comp, Limits.comp_zero,
    Limits.comp_zero]

end CategoryTheory.End

namespace TauCeti.CStarCategory

section ScalarEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
variable {X Y : C}

/-- If `f ≫ dagger f` is a scalar, then that scalar is `‖f‖ ^ 2`. -/
theorem self_comp_dagger_eq_norm_sq_smul_id_of_eq_smul {f : X ⟶ Y} {c : ℂ}
    (h : f ≫ dagger f = c • 𝟙 X) : f ≫ dagger f = (‖f‖ : ℂ) ^ 2 • 𝟙 X := by
  have h := congrArg End.asHom
    (eq_algebraMap_norm_of_nonneg (End.self_comp_dagger_nonneg f) ⟨c, by ext; simp [h]⟩)
  simpa only [End.algebraMap_asHom, End.norm_of, CStarCategory.norm_self_comp_dagger,
    Complex.ofReal_pow] using h

/-- If `dagger f ≫ f` is a scalar, then that scalar is `‖f‖ ^ 2`. -/
theorem dagger_comp_self_eq_norm_sq_smul_id_of_eq_smul {f : X ⟶ Y} {c : ℂ}
    (h : dagger f ≫ f = c • 𝟙 Y) : dagger f ≫ f = (‖f‖ : ℂ) ^ 2 • 𝟙 Y := by
  simpa only [dagger_dagger, CStarCategory.norm_dagger] using
    self_comp_dagger_eq_norm_sq_smul_id_of_eq_smul (f := dagger f) (by rwa [dagger_dagger])

/-- If `X` has scalar endomorphisms, then `f ≫ dagger f = ‖f‖ ^ 2 • 𝟙 X` for every
`f : X ⟶ Y`. -/
theorem self_comp_dagger_eq_norm_sq_smul_id (f : X ⟶ Y)
    (hX : Function.Surjective (algebraMap ℂ (End X))) :
    f ≫ dagger f = (‖f‖ : ℂ) ^ 2 • 𝟙 X := by
  obtain ⟨c, hc⟩ := hX (End.of (f ≫ dagger f))
  exact self_comp_dagger_eq_norm_sq_smul_id_of_eq_smul (c := c)
    (by simpa using (congrArg End.asHom hc).symm)

/-- If `Y` has scalar endomorphisms, then `dagger f ≫ f = ‖f‖ ^ 2 • 𝟙 Y` for every
`f : X ⟶ Y`. -/
theorem dagger_comp_self_eq_norm_sq_smul_id (f : X ⟶ Y)
    (hY : Function.Surjective (algebraMap ℂ (End Y))) :
    dagger f ≫ f = (‖f‖ : ℂ) ^ 2 • 𝟙 Y := by
  simpa only [dagger_dagger, CStarCategory.norm_dagger] using
    self_comp_dagger_eq_norm_sq_smul_id (dagger f) hY

end ScalarEnd

/-- Construct a `CStarCategory` from spectral nonnegativity of `End.of (f ≫ dagger f)` over `ℂ`
instead of providing explicit square-root witnesses `exists_self_comp_dagger_eq`. -/
theorem ofSpectrumNonneg {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
    [∀ X Y : C, Norm (X ⟶ Y)]
    (normedSpaceCore : ∀ X Y : C, NormedSpace.Core ℂ (X ⟶ Y))
    (completeSpace : ∀ X Y : C,
      letI := NormedAddCommGroup.ofCore (normedSpaceCore X Y)
      CompleteSpace (X ⟶ Y))
    (norm_comp_le : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), ‖f ≫ g‖ ≤ ‖f‖ * ‖g‖)
    (norm_mul_self_le : ∀ {X Y : C} (f : X ⟶ Y), ‖f‖ * ‖f‖ ≤ ‖f ≫ dagger f‖)
    (spectrum_nonneg : ∀ {X Y : C} (f : X ⟶ Y) ⦃z : ℂ⦄,
      z ∈ spectrum ℂ (End.of (f ≫ dagger f)) → 0 ≤ z.re) :
    CStarCategory C where
  normedSpaceCore := normedSpaceCore
  completeSpace := completeSpace
  norm_comp_le := norm_comp_le
  norm_mul_self_le := norm_mul_self_le
  exists_self_comp_dagger_eq {X Y} f := by
    let _ : CStarAlgebra (End X) :=
      End.cstarAlgebraOf (normedSpaceCore X X) (completeSpace X X)
        (fun g h => norm_comp_le g h) (fun g => norm_mul_self_le g)
    let _ : PartialOrder (End X) := CStarAlgebra.spectralOrder (End X)
    have _ : StarOrderedRing (End X) := CStarAlgebra.spectralOrderedRing (End X)
    have hsa : IsSelfAdjoint (End.of (f ≫ dagger f)) := by
      rw [isSelfAdjoint_iff]
      ext
      simp
    have hpos : 0 ≤ End.of (f ≫ dagger f) := by
      rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) _ hsa]
      intro x hx
      simpa using spectrum_nonneg f (spectrum.algebraMap_mem ℂ hx)
    obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpos
    have hmem := congrArg End.asHom hb
    simp only [End.mul_asHom, End.star_asHom] at hmem
    exact ⟨b.asHom, hmem⟩

end TauCeti.CStarCategory
