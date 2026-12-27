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
* `TauCeti.exists_continuous_norm_sub_mul_cfcₙ_star_mul_self_le`: the norm cutoff behind these
  lifts, `‖c - c * g(c⋆c)‖ ≤ r` for a continuous `g` vanishing on `(-∞, r ^ 2]`.

## Implementation notes

The self-adjoint lift comes from the real part `s` of an arbitrary preimage of `b` by applying
the non-unital continuous functional calculus with the function clamping the spectrum to
`[-‖b‖, ‖b‖]`, and the positive lift is the positive part of the self-adjoint lift. Both functions
are the identity on the quasispectrum of `b`, and `⋆`-homomorphisms commute with the functional
calculus (`NonUnitalStarAlgHomClass.map_cfcₙ`). For an arbitrary `b = φ c` with `r = ‖b‖ > 0`, the
preimage is `c - c * u` with `u = h(c⋆c)`, where `h t = 1 - √(r ^ 2 / max (r ^ 2) t)`: the function
`h` vanishes on `[0, r ^ 2] ⊇ σₙ(b⋆b)`, while `t * (1 - h t) ^ 2 = min t (r ^ 2)` bounds the norm.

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

/-- The cutoff `t ↦ 1 - √(r / max r t)` vanishes on `(-∞, r]`. -/
private noncomputable def cutoff (r t : ℝ) : ℝ := 1 - √(r / max r t)

private theorem continuous_cutoff {r : ℝ} (hr : 0 < r) : Continuous (cutoff r) := by
  refine continuous_const.sub (Continuous.sqrt (continuous_const.div (by fun_prop) fun t ↦ ?_))
  exact (lt_max_of_lt_left hr).ne'

private theorem cutoff_of_le {r t : ℝ} (hr : 0 < r) (ht : t ≤ r) : cutoff r t = 0 := by
  simp [cutoff, max_eq_left ht, hr.ne']

/-- For `t ≥ 0` and `r > 0`, damping `t` by the cutoff gives `(1 - h t) * t * (1 - h t) = min t r`,
which is at most `r`. -/
private theorem norm_one_sub_cutoff_mul_le {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ‖(1 - cutoff r t) * t * (1 - cutoff r t)‖ ≤ r := by
  have hm : 0 < max r t := lt_max_of_lt_left hr
  have h : (1 - cutoff r t) * t * (1 - cutoff r t) = r * (t / max r t) := by
    have := Real.mul_self_sqrt (div_nonneg hr.le hm.le)
    rw [cutoff, sub_sub_cancel, mul_right_comm, this]
    ring
  rw [h, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hr.le (div_le_one_of_le₀ (le_max_right r t) hm.le)

/-- For `s ≥ 0` and `r > 0`, the compression of `s` by `1 - u` with `u = cfcₙ (cutoff r) s`,
computed in the unitization, has norm at most `r`. -/
private theorem norm_compress_cfcₙ_cutoff_le [PartialOrder A] [StarOrderedRing A] {s : A}
    (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r) :
    ‖s - cfcₙ (cutoff r) s * s - s * cfcₙ (cutoff r) s +
      cfcₙ (cutoff r) s * s * cfcₙ (cutoff r) s‖ ≤ r := by
  have hc : ContinuousOn (cutoff r) (quasispectrum ℝ s) := (continuous_cutoff hr).continuousOn
  have h0 : cutoff r 0 = 0 := cutoff_of_le hr hr.le
  have key : cfcₙ (fun t ↦ t - cutoff r t * t - t * cutoff r t + cutoff r t * t * cutoff r t) s =
      s - cfcₙ (cutoff r) s * s - s * cfcₙ (cutoff r) s +
        cfcₙ (cutoff r) s * s * cfcₙ (cutoff r) s := by
    rw [cfcₙ_add _ _ s, cfcₙ_sub _ _ s, cfcₙ_sub _ _ s, TauCeti.cfcₙ_mul_id_mul (cutoff r) s,
      cfcₙ_mul _ _ s, cfcₙ_mul _ _ s, cfcₙ_id' ℝ s]
  rw [← key]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  convert norm_one_sub_cutoff_mul_le hr (quasispectrum_nonneg_of_nonneg s hs t ht) using 2
  ring

/-- If `s ≥ 0` and `‖φ s‖ ≤ r` with `r > 0`, there is a self-adjoint `u` in the kernel of `φ` such
that `(1 - u) s (1 - u)`, computed in the unitization, has norm at most `r`. -/
theorem exists_apply_eq_zero_norm_compress_le [PartialOrder A] [StarOrderedRing A] (φ : F) {s : A}
    (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r) (h : ‖φ s‖ ≤ r) :
    ∃ u, IsSelfAdjoint u ∧ φ u = 0 ∧ ‖s - u * s - s * u + u * s * u‖ ≤ r := by
  have hsa : IsSelfAdjoint s := hs.isSelfAdjoint
  have hc : ContinuousOn (cutoff r) (quasispectrum ℝ s) := (continuous_cutoff hr).continuousOn
  have h0 : cutoff r 0 = 0 := cutoff_of_le hr hr.le
  refine ⟨cfcₙ (cutoff r) s, cfcₙ_predicate _ s, ?_, ?_⟩
  · rw [NonUnitalStarAlgHomClass.map_cfcₙ (S := ℂ) φ (cutoff r) s hc h0 (map_continuous φ) hsa
      (hsa.map φ), cfcₙ_congr (g := 0) fun t ht ↦ cutoff_of_le hr ?_, cfcₙ_zero]
    exact (Real.le_norm_self t).trans <| (quasispectrum.norm_le_norm_of_mem ht).trans h
  · exact norm_compress_cfcₙ_cutoff_le hs hr

/-- Every element of the range of a `⋆`-homomorphism of C⋆-algebras has a preimage of the same
norm. For a quotient map this says that the quotient norm is attained. -/
theorem exists_apply_eq_norm_eq (φ : F) {b : B} (hbφ : b ∈ Set.range φ) :
    ∃ a, φ a = b ∧ ‖a‖ = ‖b‖ := by
  obtain ⟨c, rfl⟩ := hbφ
  rcases (norm_nonneg (φ c)).eq_or_lt with hr | hr
  · exact ⟨0, by simp [norm_eq_zero.1 hr.symm], by simp [← hr]⟩
  -- `A` carries no order here; the spectral order provides the `StarOrderedRing` structure
  -- needed for the cutoff of `c⋆c`.
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  obtain ⟨u, hu, hφu, hu1⟩ := exists_apply_eq_zero_norm_compress_le φ (star_mul_self_nonneg c)
    (pow_pos hr 2) (by rw [map_mul, map_star, CStarRing.norm_star_mul_self, sq])
  have hφa : φ (c - c * u) = φ c := by simp [hφu]
  refine ⟨c - c * u, hφa, le_antisymm ?_ (norm_le_of_apply_eq φ hφa)⟩
  rw [← sq_le_sq₀ (norm_nonneg _) hr.le, sq, ← CStarRing.norm_star_mul_self]
  convert hu1 using 2
  simp only [star_sub, star_mul, hu.star_eq]
  noncomm_ring

/-- **Norm cutoff.** For an element `c` of a C⋆-algebra and `r > 0`, there is a continuous
function `g` vanishing on `(-∞, r ^ 2]` such that `c - c * g(c⋆c)` has norm at most `r`. Since
`g` vanishes on the part of the spectrum of `c⋆c` below `r ^ 2`, the element `c - c * g(c⋆c)`
still acts as `c` wherever `c⋆c` is at most `r ^ 2`, for instance on the image of `c` under a
`⋆`-homomorphism of norm at most `r`. -/
theorem _root_.TauCeti.exists_continuous_norm_sub_mul_cfcₙ_star_mul_self_le (c : A) {r : ℝ}
    (hr : 0 < r) : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t ≤ r ^ 2, g t = 0) ∧
      ‖c - c * cfcₙ g (star c * c)‖ ≤ r := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  refine ⟨cutoff (r ^ 2), continuous_cutoff hr2, fun t ht ↦ cutoff_of_le hr2 ht, ?_⟩
  have hu : IsSelfAdjoint (cfcₙ (cutoff (r ^ 2)) (star c * c)) := cfcₙ_predicate _ _
  rw [← sq_le_sq₀ (norm_nonneg _) hr.le, sq, ← CStarRing.norm_star_mul_self]
  convert norm_compress_cfcₙ_cutoff_le (star_mul_self_nonneg c) hr2 using 2
  simp only [star_sub, star_mul, hu.star_eq]
  noncomm_ring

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
