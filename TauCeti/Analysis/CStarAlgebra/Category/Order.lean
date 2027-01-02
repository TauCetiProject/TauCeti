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
* `TauCeti.CStarCategory.self_comp_dagger_eq_norm_sq_smul_id` and
  `TauCeti.CStarCategory.dagger_comp_self_eq_norm_sq_smul_id`: when the source (respectively
  target) of `f` has scalar endomorphisms, `f ≫ dagger f` (respectively `dagger f ≫ f`) is
  `‖f‖ ^ 2` times the identity; the versions with suffix `_of_eq_smul` assume only that this
  endomorphism is a scalar;
* `TauCeti.CStarCategory.dagger_eq_of_comp_eq_id`: a contractive one-sided inverse of a contraction
  is its adjoint;
* `TauCeti.CStarCategory.ofSpectrumNonneg`: constructing a `TauCeti.CStarCategory` instance from
  spectral nonnegativity of `End.of (f ≫ dagger f)` over `ℂ` instead of explicit square-root
  witnesses `exists_self_comp_dagger_eq`.

## References

* P. Ghez, R. Lima, J. E. Roberts, *W\*-categories*, Pacific J. Math. 120 (1985), 79–109.
* P. D. Mitchener, *C\*-categories*, Proc. London Math. Soc. (3) 84 (2002), 375–404.
* T. Fritz, B. Westerbaan, *The universal property of infinite direct sums in C⋆-categories and
  W⋆-categories*, arXiv:1907.04714, Lemma 3.2 (contractive one-sided inverses).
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

section Contraction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
variable {X Y : C}

/-- A contractive one-sided inverse of a contraction is its adjoint: if `f ≫ g = 𝟙 X` and both
`f : X ⟶ Y` and `g : Y ⟶ X` have norm at most `1`, then `g = dagger f`. In particular `f` is an
isometry. -/
theorem dagger_eq_of_comp_eq_id {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) (hf : ‖f‖ ≤ 1)
    (hg : ‖g‖ ≤ 1) : dagger f = g := by
  have hle {Z : C} (k : X ⟶ Z) (hk : ‖k‖ ≤ 1) : End.of (k ≫ dagger k) ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (End.self_comp_dagger_nonneg k), End.norm_of,
      norm_self_comp_dagger]
    exact pow_le_one₀ (norm_nonneg k) hk
  have h' : dagger g ≫ dagger f = 𝟙 X := by rw [← dagger_comp, h, dagger_id]
  -- The square of the difference is `f f† + g† g - 2`, up to the order of composition.
  have hd : End.of ((f - dagger g) ≫ dagger (f - dagger g)) =
      (End.of (f ≫ dagger f) - 1) + (End.of (dagger g ≫ dagger (dagger g)) - 1) := by
    ext
    simp [Preadditive.sub_comp, Preadditive.comp_sub, h, h']
    abel
  have h0 := (End.self_comp_dagger_nonneg (f - dagger g)).antisymm' <| hd.trans_le <|
    add_nonpos (sub_nonpos.2 (hle f hf)) (sub_nonpos.2 (hle _ ((norm_dagger g).trans_le hg)))
  rw [sub_eq_zero.1 (self_comp_dagger_eq_zero.1 (congrArg End.asHom h0)), dagger_dagger]

end Contraction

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
