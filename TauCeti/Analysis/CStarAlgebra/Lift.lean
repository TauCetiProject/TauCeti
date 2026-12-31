/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
public import TauCeti.Analysis.CStarAlgebra.Quotient
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Cutdown

/-!
# Norm-preserving lifts through `⋆`-homomorphisms

Let `φ : A → B` be a `⋆`-homomorphism between (possibly nonunital) complex C⋆-algebras, for
instance the quotient map `A → A ⧸ I` by a closed two-sided ideal. A `⋆`-homomorphism is
contractive, so every preimage `a` of `b` has `‖b‖ ≤ ‖a‖`. This file shows that for `b` in the
range of `φ` the bound is attained, and that order-theoretic properties of `b` can be lifted along
with its norm:

* `NonUnitalStarAlgHom.exists_apply_eq_zero_norm_compress_le`: for `s ≥ 0`, a self-adjoint `u` in
  the kernel of `φ` such that the compression of `s` by `1 - u` has norm at most any given
  `r > 0` with `‖φ s‖ ≤ r`;
* `NonUnitalStarAlgHom.exists_apply_eq_norm_eq`: every `b` in the range of `φ` has a preimage of
  the same norm;
* `NonUnitalStarAlgHom.exists_isSelfAdjoint_apply_eq_norm_eq`: every self-adjoint `b` in the
  range has a self-adjoint preimage of the same norm;
* `NonUnitalStarAlgHom.exists_nonneg_apply_eq_norm_eq`: every positive `b` in the range has a
  positive preimage of the same norm. In particular positive contractions lift to positive
  contractions through a surjective `φ`.
* `TwoSidedIdeal.Quotient.exists_norm_mk_eq`: every class in a C⋆-quotient `A ⧸ I` has a
  representative whose norm is the quotient norm `inf_{y ∈ I} ‖a + y‖`.

## Implementation notes

The self-adjoint lift comes from the real part `s` of an arbitrary preimage of `b` by applying
the non-unital continuous functional calculus with the function clamping the spectrum to
`[-‖b‖, ‖b‖]`, and the positive lift is the positive part of the self-adjoint lift. Both functions
are the identity on the quasispectrum of `b`, and `⋆`-homomorphisms commute with the functional
calculus (`NonUnitalStarAlgHomClass.map_cfcₙ`). For an arbitrary `b = φ c` with `r = ‖b‖ > 0`, the
preimage is `c - c * g(c⋆c)` for the norm cutoff `g` of
`TauCeti.exists_continuous_norm_sub_mul_cfcₙ_star_mul_self_le`: the function `g` vanishes on
`(-∞, r ^ 2] ⊇ σₙ(b⋆b)`, while `‖c - c * g(c⋆c)‖ ≤ r`.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences 122, Springer, 2006, §II.5.1 (quotients of
  C⋆-algebras).
-/

public section

open scoped CStarAlgebra ComplexStarModule

namespace NonUnitalStarAlgHom

variable {F A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- If `f` is the identity on the quasispectrum of `b = φ s` for a self-adjoint `s`, then
`cfcₙ f s` is another preimage of `b`. -/
private theorem apply_cfcₙ_eq (φ : F) {s : A} (hs : IsSelfAdjoint s) {b : B} (hsb : φ s = b)
    {f : ℝ → ℝ} (hf : Continuous f) (hfb : ∀ x ∈ quasispectrum ℝ b, f x = x) :
    φ (cfcₙ f s) = b := by
  subst hsb
  have hf₀ : f 0 = 0 := hfb 0 (quasispectrum.zero_mem ℝ _)
  rw [NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) φ f s (hf₀ := hf₀) (hφ := map_continuous φ)
    (hφa := hs.map φ), cfcₙ_congr (g := id) hfb, cfcₙ_id ℝ (φ s) (hs.map φ)]

/-- A `⋆`-homomorphism of C⋆-algebras is contractive, so every preimage of `b` has norm at
least `‖b‖`. -/
private theorem norm_le_of_apply_eq (φ : F) {a : A} {b : B} (h : φ a = b) : ‖b‖ ≤ ‖a‖ :=
  h ▸ norm_apply_le φ a

/-- A `⋆`-homomorphism of C⋆-algebras maps some self-adjoint element of the same norm onto any
given self-adjoint element of its range. -/
theorem exists_isSelfAdjoint_apply_eq_norm_eq (φ : F) {b : B} (hbφ : b ∈ Set.range φ)
    (hb : IsSelfAdjoint b) : ∃ a, IsSelfAdjoint a ∧ φ a = b ∧ ‖a‖ = ‖b‖ := by
  obtain ⟨c, rfl⟩ := hbφ
  -- The real part of `c` is a self-adjoint preimage of `φ c`, which we then clamp.
  obtain ⟨s, hs, hsc⟩ : ∃ s : A, IsSelfAdjoint s ∧ φ s = φ c :=
    ⟨ℜ c, (ℜ c).property, by rw [map_realPart, hb.coe_realPart]⟩
  set r := ‖φ c‖
  have hr : 0 ≤ r := norm_nonneg _
  let f : ℝ → ℝ := fun t ↦ max (-r) (min t r)
  have hf : Continuous f := by fun_prop
  have hfa : φ (cfcₙ f s) = φ c := apply_cfcₙ_eq φ hs hsc hf fun x hx ↦ by
    obtain ⟨h₀, h₁⟩ : -r ≤ x ∧ x ≤ r :=
      abs_le.1 (Real.norm_eq_abs x ▸ quasispectrum.norm_le_norm_of_mem hx)
    simp only [f, min_eq_left h₁, max_eq_right h₀]
  refine ⟨cfcₙ f s, cfcₙ_predicate f s, hfa, le_antisymm (norm_cfcₙ_le fun x _ ↦ ?_) ?_⟩
  · simp only [Real.norm_eq_abs, abs_le, f]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  · exact norm_le_of_apply_eq φ hfa

/-- If `g` vanishes on `(-∞, r]` and `‖φ s‖ ≤ r`, then `φ` kills `cfcₙ g s`. -/
private theorem apply_cfcₙ_eq_zero (φ : F) (s : A) {g : ℝ → ℝ} {r : ℝ} (hg₀ : ∀ t ≤ r, g t = 0)
    (h : ‖φ s‖ ≤ r) : φ (cfcₙ g s) = 0 := by
  -- Otherwise `cfcₙ g s` is the junk value `0`.
  by_cases hs : ¬IsSelfAdjoint s
  · rw [cfcₙ_apply_of_not_predicate s hs, map_zero]
  by_cases hg : ¬ContinuousOn g (quasispectrum ℝ s)
  · rw [cfcₙ_apply_of_not_continuousOn s hg, map_zero]
  rw [not_not] at hs hg
  rw [NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) φ g s hg (hg₀ 0 ((norm_nonneg _).trans h))
    (map_continuous φ) hs (hs.map φ), cfcₙ_congr (g := 0) fun t ht ↦ hg₀ t ?_, cfcₙ_zero]
  exact (Real.le_norm_self t).trans <| (quasispectrum.norm_le_norm_of_mem ht).trans h

/-- If `s ≥ 0` and `‖φ s‖ ≤ r` with `r > 0`, there is a self-adjoint `u` in the kernel of `φ` such
that `(1 - u) s (1 - u)`, computed in the unitization, has norm at most `r`. -/
theorem exists_apply_eq_zero_norm_compress_le [PartialOrder A] [StarOrderedRing A] (φ : F) {s : A}
    (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r) (h : ‖φ s‖ ≤ r) :
    ∃ u, IsSelfAdjoint u ∧ φ u = 0 ∧ ‖s - u * s - s * u + u * s * u‖ ≤ r := by
  obtain ⟨g, -, hg₀, hnorm⟩ := TauCeti.exists_continuous_norm_compress_cfcₙ_le hs hr
  exact ⟨cfcₙ g s, cfcₙ_predicate _ s, apply_cfcₙ_eq_zero φ s hg₀ h, hnorm⟩

/-- Every element of the range of a `⋆`-homomorphism of C⋆-algebras has a preimage of the same
norm. For a quotient map this says that the quotient norm is attained. -/
theorem exists_apply_eq_norm_eq (φ : F) {b : B} (hbφ : b ∈ Set.range φ) :
    ∃ a, φ a = b ∧ ‖a‖ = ‖b‖ := by
  obtain ⟨c, rfl⟩ := hbφ
  rcases (norm_nonneg (φ c)).eq_or_lt with hr | hr
  · exact ⟨0, by simp [norm_eq_zero.1 hr.symm], by simp [← hr]⟩
  -- Cut `c` down to norm `‖φ c‖`; the cutoff vanishes on `σₙ(φ (c⋆c)) ⊆ (-∞, ‖φ c‖ ^ 2]`.
  obtain ⟨g, -, hg₀, hnorm⟩ := TauCeti.exists_continuous_norm_sub_mul_cfcₙ_star_mul_self_le c hr
  have hφu : φ (cfcₙ g (star c * c)) = 0 :=
    apply_cfcₙ_eq_zero φ _ hg₀ (by rw [map_mul, map_star, CStarRing.norm_star_mul_self, sq])
  have hφa : φ (c - c * cfcₙ g (star c * c)) = φ c := by simp [hφu]
  exact ⟨_, hφa, le_antisymm hnorm (norm_le_of_apply_eq φ hφa)⟩

variable [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

/-- A `⋆`-homomorphism of C⋆-algebras maps some positive element of the same norm onto any given
positive element of its range. In particular, positive contractions lift to positive contractions
through a surjective `φ`. -/
theorem exists_nonneg_apply_eq_norm_eq (φ : F) {b : B} (hbφ : b ∈ Set.range φ) (hb : 0 ≤ b) :
    ∃ a, 0 ≤ a ∧ φ a = b ∧ ‖a‖ = ‖b‖ := by
  obtain ⟨s, hs, hsb, hsn⟩ := exists_isSelfAdjoint_apply_eq_norm_eq φ hbφ hb.isSelfAdjoint
  -- The positive part of `s` is still a preimage: `(·⁺)` is the identity on `σₙ(b) ⊆ [0, ∞)`.
  have hφs : φ s⁺ = b := apply_cfcₙ_eq φ hs hsb (by fun_prop) fun x hx ↦
    posPart_eq_self.2 (quasispectrum_nonneg_of_nonneg _ hb x hx)
  exact ⟨s⁺, CFC.posPart_nonneg s, hφs,
    ((CStarAlgebra.norm_posPart_le s).trans hsn.le).antisymm (norm_le_of_apply_eq φ hφs)⟩

end NonUnitalStarAlgHom

namespace TwoSidedIdeal.Quotient

variable {A : Type*} [NonUnitalCStarAlgebra A] {I : TwoSidedIdeal A} [IsClosed (I : Set A)]

/-- In the quotient of a C⋆-algebra by a closed two-sided ideal, every class has a representative
whose norm equals the quotient norm: the infimum in `TwoSidedIdeal.Quotient.norm_mk_eq` is
attained. -/
theorem exists_norm_mk_eq (x : A ⧸ I) : ∃ a : A, mk I a = x ∧ ‖a‖ = ‖x‖ := by
  simpa only [mkStarAlgHom_apply] using
    NonUnitalStarAlgHom.exists_apply_eq_norm_eq (mkStarAlgHom I) (mkStarAlgHom_surjective I x)

end TwoSidedIdeal.Quotient
