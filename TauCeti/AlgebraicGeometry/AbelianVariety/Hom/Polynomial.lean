/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsionless
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Ample
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.ProjectionFormula
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Pullback
import TauCeti.LinearAlgebra.Multilinear.MvPolynomial

/-!
# The degree of a homomorphism of abelian varieties is a homogeneous polynomial function

Let `A` and `B` be abelian varieties over a field `K`, with `A` of dimension `g`. This file proves
that the degree `deg : Hom(A, B) → ℕ` is a homogeneous polynomial function of degree `2g`: for every
finite family `e₁, …, eₙ` of homomorphisms `A ⟶ B` there is a homogeneous polynomial `P` of degree
`2g` with rational coefficients such that `deg (n₁ e₁ + ⋯ + nₙ eₙ) = P(n₁, …, nₙ)` for all integers
`nᵢ` (`AbelianVariety.exists_isHomogeneous_eval_eq_deg`). The group `Hom(A, B)` is written
multiplicatively, so `n₁ e₁ + ⋯ + nₙ eₙ` is `∏ᵢ eᵢ ^ nᵢ`. If `B` does not have dimension `g`, there
is no isogeny `A ⟶ B` and the degree is identically zero.

Two inputs are combined.

* **The projection formula for every homomorphism.** For `f : A ⟶ B` and line-bundle classes
  `a₁, …, a_g` on `B`, `deg f · (a₁ ⋯ a_g)_B = (f^* a₁ ⋯ f^* a_g)_A`
  (`AbelianVariety.deg_mul_eulerIntersectionNumber`). For an isogeny this is the projection formula
  for the finite flat morphism `f`, whose rank is `deg f`. Otherwise `deg f = 0`, and the image of
  `f` is an abelian subvariety of dimension less than `g`, through which the classes `f^* aᵢ` are
  pulled back, so their intersection number vanishes as well.
* **The theorem of the cube.** For a class `c` on `B`, the classes
  `⟨x, y⟩_c = (x + y)^* c ⊗ x^* c⁻¹ ⊗ y^* c⁻¹` on `A` (`AbelianVariety.homPairing`) are
  bimultiplicative in the homomorphisms `x, y : A ⟶ B`, and `⟨x, x⟩_c = x^* (c ⊗ [-1]^* c)`
  (`AbelianVariety.pairing_toOverHom_self`). Hence the pullback of `d = c ⊗ [-1]^* c` along
  `x = ∑ᵢ nᵢ eᵢ` is `∑_{i,j} nᵢ nⱼ ⟨eᵢ, eⱼ⟩_c`, written additively.

Taking `c` ample, `d` is ample, so `(d^g)_B > 0`. By multilinearity of intersection numbers,
`deg x · (d^g)_B = ((x^* d)^g)_A` is a homogeneous polynomial of degree `2g` in the `nᵢ` with
integer coefficients, and dividing by `(d^g)_B` gives `P`. It is not claimed here that `P` itself
has integer coefficients.

## Main results

* `AbelianVariety.deg_mul_eulerIntersectionNumber`: `deg f · (∏ᵢ aᵢ)_B = (∏ᵢ f^* aᵢ)_A`.
* `AbelianVariety.exists_isHomogeneous_eval_eq_deg`: `deg (∑ᵢ nᵢ eᵢ)` is a homogeneous polynomial of
  degree `2 dim A` in the `nᵢ`.

## References

* J. S. Milne, [*Abelian Varieties*, course notes, §10](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52),
  Lemma 10.12 and Proposition 10.13.
* D. Mumford, *Abelian Varieties*, §19, for the degree as a polynomial function on `End⁰(A)`.
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass
open scoped CategoryTheory.MonObj Hom

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- The image of a homomorphism between abelian varieties of the same dimension which is not an
isogeny has smaller dimension than the target. -/
private theorem dim_image_lt {f : A ⟶ B} (hdim : A.dim = B.dim) (hf : ¬ IsIsogeny f) :
    (image f).dim < B.dim := by
  refine lt_of_not_ge fun h ↦ hf ?_
  have := (isIsogeny_of_isFinite (imageι f) h).surjective
  have : Surjective (Hom.toSchemeHom f) := by
    rw [← toImage_imageι f, Hom.toSchemeHom_comp]
    infer_instance
  exact isIsogeny_of_surjective_of_dim_eq f hdim

/-- **The projection formula for homomorphisms of abelian varieties.** Let `f : A ⟶ B` be a
homomorphism of abelian varieties of dimension `|J|`. For every family `(aᵢ)_{i ∈ J}` of
line-bundle classes on `B`, `deg f · (∏ᵢ aᵢ)_B = (∏ᵢ f^* aᵢ)_A`. If `f` is not an isogeny, both
sides vanish. -/
theorem deg_mul_eulerIntersectionNumber {J : Type*} [Fintype J] (hA : A.dim = Fintype.card J)
    (hB : B.dim = Fintype.card J) (f : A ⟶ B) (a : J → LineBundleClass B.toScheme) :
    let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
    deg f * eulerIntersectionNumber K a =
      eulerIntersectionNumber K fun i ↦ pullback (Hom.toSchemeHom f) (a i) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : IsProper (B.toScheme ↘ Spec (.of K)) := B.isProper
  dsimp only
  by_cases hf : IsIsogeny f
  · -- An isogeny is finite and flat of rank `deg f`.
    have : IsFinite (Hom.toSchemeHom f) := hf.isFinite
    have : Flat (Hom.toSchemeHom f) := hf.flat
    have : (Hom.toSchemeHom f).IsOver (Spec (.of K)) := ⟨(Hom.toOverHom f).w⟩
    rw [eulerIntersectionNumber_pullback_eq_finrank_mul K (by rw [← dim_def, hB])
      (Hom.toSchemeHom f) a B.zeroPoint, ← deg_eq_finrank hf]
  · -- Otherwise the classes `f^* aᵢ` come from the image of `f`, of dimension less than `|J|`.
    let _ : (image f).toScheme.Over (Spec (.of K)) := ⟨(image f).toOver.hom⟩
    have : IsProper ((image f).toScheme ↘ Spec (.of K)) := (image f).isProper
    have : (Hom.toSchemeHom (toImage f)).IsOver (Spec (.of K)) := ⟨(Hom.toOverHom (toImage f)).w⟩
    have hlt : topologicalKrullDim (Set.range (Hom.toSchemeHom (toImage f))) < Fintype.card J :=
      (topologicalKrullDim_subspace_le _ _).trans_lt
        ((dim_image_lt (hA.trans hB.symm) hf).trans_eq hB)
    rw [(deg_eq_zero_iff f).2 hf, Nat.cast_zero, zero_mul, ← toImage_imageι f]
    simp only [Hom.toSchemeHom_comp, ← pullback_comp]
    exact (eulerIntersectionNumber_pullback_eq_zero_of_lt K _ hlt _).symm

/-- **The degree is a homogeneous polynomial function.** Let `A` be an abelian variety of
dimension `g` and `e₁, …, eₙ` homomorphisms `A ⟶ B`. There is a homogeneous polynomial `P` of
degree `2g` with rational coefficients such that `deg (n₁ e₁ + ⋯ + nₙ eₙ) = P(n₁, …, nₙ)` for all
integers `nᵢ`; in the multiplicatively written group `Hom(A, B)`, `n₁ e₁ + ⋯ + nₙ eₙ` is
`∏ᵢ eᵢ ^ nᵢ`. -/
theorem exists_isHomogeneous_eval_eq_deg {g : ℕ} (hA : A.dim = g) {J : Type*} [Fintype J]
    (e : J → (A ⟶ B)) :
    ∃ P : MvPolynomial J ℚ, P.IsHomogeneous (2 * g) ∧
      ∀ n : J → ℤ, P.eval (fun i ↦ (n i : ℚ)) = deg (∏ i, e i ^ n i) := by
  -- If the dimensions differ, there is no isogeny `A ⟶ B` and the degree is zero.
  by_cases hB : B.dim ≠ g
  · refine ⟨0, isHomogeneous_zero _ _ _, fun n ↦ ?_⟩
    rw [map_zero, eq_comm, Nat.cast_eq_zero, deg_eq_zero_iff]
    exact fun h ↦ hB (h.dim_eq ▸ hA)
  push Not at hB
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over (Spec (.of K)) := ⟨B.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of K)) := A.isProper
  have : IsProper (B.toScheme ↘ Spec (.of K)) := B.isProper
  have hA' : A.dim = Fintype.card (Fin g) := by rw [Fintype.card_fin, hA]
  have hB' : B.dim = Fintype.card (Fin g) := by rw [Fintype.card_fin, hB]
  -- The class `d = c ⊗ [-1]^* c` of an ample `c` is ample, so `(d^g)_B > 0`.
  obtain ⟨c, hc⟩ := B.exists_isAmple
  set d := c * pullback ι[B.toOver].left c
  have hd : 0 < eulerIntersectionNumber K fun _ : Fin g ↦ d :=
    (hc.mul_pullback hc).eulerIntersectionNumber_pos K (by rw [← dim_def, hB'])
  -- Additively, `x^* d = ∑_{i,j} nᵢ nⱼ ⟨eᵢ, eⱼ⟩_c` for `x = ∑ᵢ nᵢ eᵢ`.
  let v : J × J → Additive (LineBundleClass A.toScheme) := fun p ↦
    .ofMul (homPairing c (e p.1) (e p.2))
  have hpull (n : J → ℤ) : Additive.ofMul (pullback (Hom.toSchemeHom (∏ i, e i ^ n i)) d) =
      ∑ p : J × J, (n p.1 * n p.2) • v p := by
    rw [← pairing_toOverHom_self, ← homPairing_apply, Fintype.sum_prod_type]
    simp only [v, map_prod, map_zpow, _root_.prod_apply, pow_apply, ofMul_prod, ofMul_zpow,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm])
  -- By multilinearity, `((x^* d)^g)_A` is a homogeneous polynomial `Q` of degree `2g` in the `nᵢ`.
  have hXA : topologicalKrullDim A.toScheme ≤ Fintype.card (Fin g) := by rw [← dim_def, hA']
  obtain ⟨Q, hQ, hQn⟩ := (eulerIntersectionForm K hXA).exists_isHomogeneous_eval_eq
    (fun p : J × J ↦ X p.1 * X p.2) (fun p ↦ (isHomogeneous_X ℤ p.1).mul (isHomogeneous_X ℤ p.2)) v
  refine ⟨C (eulerIntersectionNumber K (fun _ : Fin g ↦ d) : ℚ)⁻¹ * map (Int.castRingHom ℚ) Q,
    by simpa [Fintype.card_fin, mul_comm 2] using (hQ.map _).C_mul _, fun n ↦ ?_⟩
  have hQn' := hQn n
  simp only [eval_mul, eval_X, ← hpull, eulerIntersectionForm_apply, toMul_ofMul] at hQn'
  have hdeg := deg_mul_eulerIntersectionNumber hA' hB' (∏ i, e i ^ n i) fun _ : Fin g ↦ d
  dsimp only at hdeg
  rw [eval_mul, eval_C, inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast hd.ne'), eval_map]
  refine (eval₂_comp (Int.castRingHom ℚ) n Q).symm.trans ?_
  rw [eq_intCast, hQn', ← hdeg]
  push_cast
  ring

end TauCeti.AlgebraicGeometry.AbelianVariety
