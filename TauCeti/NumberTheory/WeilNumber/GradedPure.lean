/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Basic
public import TauCeti.NumberTheory.WeilNumber.Pure

/-!
# Endomorphisms pure on the graded pieces of a filtration

Let `F` be a `ℤ`-indexed family of submodules of a finite-dimensional vector space `V` over a
field `K` of characteristic zero, and `φ` an endomorphism of `V` preserving every step `F a`. Then
`φ` induces an endomorphism `TauCeti.GradedPiece.map φ _ a` of each graded piece
`gr_a = F a ⧸ F (a - 1)` (`TauCeti.GradedPiece F a`). Following Deligne, `φ`
is *pure of weight `w` on the graded pieces of `F`*, relative to `q`, if for every `a` the
endomorphism induced on `gr_a` is pure of weight `w + a` in the sense of `TauCeti.IsPure`: its
characteristic roots are Weil `q`-numbers of weight `w + a`.

For the monodromy filtration `M(N)` of a nilpotent monodromy operator `N` and a geometric Frobenius
`φ`, this is the weight condition of the weight–monodromy conjecture: the eigenvalues of Frobenius
on `gr_a^{M(N)}` have weight `w + a`. When `N = 0` the monodromy filtration jumps from `0` to `V`
at the step `0`, and purity on the graded pieces is ordinary purity of weight `w`
(`TauCeti.isGradedPure_iff_isPure_of_eq_bot_of_eq_top`).

## Main definitions

* `TauCeti.IsGradedPure q w F φ`: `φ` preserves every step of `F` and is pure of weight `w + a`
  on `F a ⧸ F (a - 1)` for every `a`.

## Main results

* `TauCeti.isGradedPure_of_subsingleton`: every endomorphism of the zero space is pure of every
  weight on the graded pieces of every filtration.
* `TauCeti.isGradedPure_iff_isPure_of_eq_bot_of_eq_top`: for a filtration concentrated in
  degree `0`, purity on the graded pieces is purity.
* `TauCeti.isGradedPure_conj_iff`: purity on the graded pieces is invariant under conjugation by a
  linear equivalence carrying the filtration along.
* `TauCeti.isGradedPure_prodMap_iff`: a product of endomorphisms is pure on the graded pieces of
  the product filtration exactly when both factors are.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.6, (1.6.1) and §1.8.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §9, Conjecture 9.3.
-/

public section

open Module

namespace TauCeti

variable {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {q : ℝ} {w : ℤ} {F : ℤ → Submodule K V} {φ : End K V}

/-- An endomorphism `φ` is *pure of weight `w` on the graded pieces of `F`*, relative to `q`, if
it preserves every step `F a` and the endomorphism it induces on `F a ⧸ F (a - 1)` is pure of
weight `w + a` relative to `q`: every characteristic root there is a Weil `q`-number of weight
`w + a`. For the monodromy filtration of a nilpotent `N` and a geometric Frobenius `φ`, this is
the weight condition of the weight–monodromy conjecture. -/
structure IsGradedPure (q : ℝ) (w : ℤ) (F : ℤ → Submodule K V) (φ : End K V) : Prop where
  /-- `φ` preserves every step of the filtration. -/
  le_comap : ∀ a, F a ≤ (F a).comap φ
  /-- The endomorphism induced on `F a ⧸ F (a - 1)` is pure of weight `w + a`. -/
  isPure (a : ℤ) : IsPure q (w + a) (GradedPiece.map φ le_comap a)

/-- Every endomorphism of the zero space is pure of every weight on the graded pieces of every
filtration. -/
@[simp]
theorem isGradedPure_of_subsingleton [Subsingleton V] : IsGradedPure q w F φ where
  le_comap a x _ := by rw [Submodule.mem_comap, Subsingleton.elim x 0, map_zero]; exact zero_mem _
  isPure _ := isPure_of_subsingleton

/-- For a filtration that vanishes in negative degrees and is everything in nonnegative degrees,
such as the monodromy filtration of `N = 0`, purity of weight `w` on the graded pieces is purity
of weight `w`: the only nonzero graded piece is `F 0 ⧸ F (-1) ≅ V`. -/
theorem isGradedPure_iff_isPure_of_eq_bot_of_eq_top (hneg : ∀ a < 0, F a = ⊥)
    (hnonneg : ∀ a, 0 ≤ a → F a = ⊤) : IsGradedPure q w F φ ↔ IsPure q w φ := by
  have hF : ∀ a, F a ≤ (F a).comap φ := fun a x hx ↦ by
    rcases lt_or_ge a 0 with ha | ha
    · rw [hneg a ha, Submodule.mem_bot] at hx
      rw [hneg a ha, Submodule.mem_comap, hx, map_zero, Submodule.mem_bot]
    · rw [hnonneg a ha, Submodule.comap_top]
      exact Submodule.mem_top
  -- The graded piece of degree `0` is identified with `V`, compatibly with `φ`.
  have hbot : (F (0 - 1)).comap (F 0).subtype = ⊥ := by
    rw [hneg (0 - 1) (by norm_num), Submodule.comap_bot, Submodule.ker_subtype]
  let e := (Submodule.quotEquivOfEqBot _ hbot).trans (LinearEquiv.ofTop _ (hnonneg 0 le_rfl))
  have hconj : e.conj (GradedPiece.map φ hF 0) = φ := by
    ext v
    obtain ⟨x, rfl⟩ := e.surjective v
    simp [LinearEquiv.conj_apply, e]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hF, fun a ↦ ?_⟩⟩
  · have h0 := h.isPure 0
    rwa [add_zero, ← isPure_conj_iff e, hconj] at h0
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · -- In negative degrees the graded piece is a quotient of `F a = 0`.
      have : Subsingleton (F a) := by
        rw [hneg a ha]
        infer_instance
      exact isPure_of_subsingleton
    · rwa [add_zero, ← isPure_conj_iff e, hconj]
    · -- In positive degrees `F (a - 1) = F a = V`, so the graded piece is zero.
      have htop : (F (a - 1)).comap (F a).subtype = ⊤ := by
        rw [hnonneg (a - 1) (by omega), Submodule.comap_top]
      have : Subsingleton (GradedPiece F a) := Submodule.Quotient.subsingleton_iff.2 htop
      exact isPure_of_subsingleton

section Conj

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Purity on the graded pieces is transported along a linear equivalence `e`: the conjugate
`e φ e⁻¹` is pure on the graded pieces of the image filtration. -/
theorem IsGradedPure.conj (h : IsGradedPure q w F φ) (e : V ≃ₗ[K] W) :
    IsGradedPure q w (fun a ↦ (F a).map (e : V →ₗ[K] W)) (e.conj φ) := by
  have hu : ∀ a, F a ≤ ((F a).map (e : V →ₗ[K] W)).comap (e : V →ₗ[K] W) :=
    fun _ ↦ Submodule.le_comap_map _ _
  refine ⟨fun a ↦ ?_, fun a ↦ (h.isPure a).of_surjective (π := GradedPiece.map _ hu a)
    (fun z ↦ ?_) ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨φ x, h.le_comap a hx, by simp [LinearEquiv.conj_apply_apply]⟩
  · induction z using Submodule.Quotient.induction_on with | _ y
    obtain ⟨x, hx, hxy⟩ := y.property
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, by
      rw [GradedPiece.map_mk]
      exact congrArg _ (Subtype.ext hxy)⟩
  · refine LinearMap.ext fun z ↦ ?_
    induction z using Submodule.Quotient.induction_on with | _ x
    simp [LinearEquiv.conj_apply_apply]

/-- Purity on the graded pieces is invariant under conjugation by a linear equivalence, carrying
the filtration along. -/
@[simp]
theorem isGradedPure_conj_iff (e : V ≃ₗ[K] W) :
    IsGradedPure q w (fun a ↦ (F a).map (e : V →ₗ[K] W)) (e.conj φ) ↔ IsGradedPure q w F φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj e⟩
  have hF : (fun a ↦ ((F a).map (e : V →ₗ[K] W)).map (e.symm : W →ₗ[K] V)) = F :=
    funext fun _ ↦ (Submodule.map_symm_eq_iff e).2 rfl
  simpa [hF] using h.conj e.symm

end Conj

section Prod

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] {F₁ : ℤ → Submodule K V₁}
  {F₂ : ℤ → Submodule K V₂} {φ₁ : End K V₁} {φ₂ : End K V₂}

/-- On each graded piece, `0 → gr F₁ → gr (F₁ × F₂) → gr F₂ → 0` is exact and compatible with the
endomorphisms induced by `φ₁`, `φ₁ × φ₂` and `φ₂`, so the middle one is pure exactly when the outer
two are. -/
private theorem isPure_gradedPiece_map_prodMap_iff {n : ℤ} (h₁ : ∀ a, F₁ a ≤ (F₁ a).comap φ₁)
    (h₂ : ∀ a, F₂ a ≤ (F₂ a).comap φ₂)
    (h : ∀ a, (F₁ a).prod (F₂ a) ≤ ((F₁ a).prod (F₂ a)).comap (φ₁.prodMap φ₂)) (a : ℤ) :
    IsPure q n (GradedPiece.map _ h a) ↔
      IsPure q n (GradedPiece.map _ h₁ a) ∧ IsPure q n (GradedPiece.map _ h₂ a) := by
  have hinl : ∀ a, F₁ a ≤ ((F₁ a).prod (F₂ a)).comap (LinearMap.inl K V₁ V₂) :=
    fun _ _ hx ↦ Submodule.mem_prod.2 ⟨hx, zero_mem _⟩
  have hsnd : ∀ a, (F₁ a).prod (F₂ a) ≤ (F₂ a).comap (LinearMap.snd K V₁ V₂) :=
    fun _ _ hx ↦ hx.2
  refine isPure_iff_of_exact (i := GradedPiece.map _ hinl a) (π := GradedPiece.map _ hsnd a)
    ((injective_iff_map_eq_zero _).2 fun z hz ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_) ?_ ?_
  · induction z using Submodule.Quotient.induction_on with | _ x
    rw [GradedPiece.map_mk, GradedPiece.mk_eq_zero_iff (F := fun a ↦ (F₁ a).prod (F₂ a))] at hz
    exact (GradedPiece.mk_eq_zero_iff x).2 (Submodule.mem_prod.1 hz).1
  · induction z using Submodule.Quotient.induction_on with | _ y
    exact ⟨Submodule.Quotient.mk ⟨(0, y), Submodule.mem_prod.2 ⟨zero_mem _, y.property⟩⟩, by
      rw [GradedPiece.map_mk]; simp⟩
  · refine ⟨fun hz ↦ ?_, ?_⟩
    · induction z using Submodule.Quotient.induction_on with | _ x
      rw [GradedPiece.map_mk, GradedPiece.mk_eq_zero_iff] at hz
      refine ⟨Submodule.Quotient.mk ⟨(x : V₁ × V₂).1, (Submodule.mem_prod.1 x.property).1⟩, ?_⟩
      rw [GradedPiece.map_mk, GradedPiece.mk_eq_mk_iff (F := fun a ↦ (F₁ a).prod (F₂ a))]
      exact Submodule.mem_prod.2 ⟨by simp, by simpa using neg_mem hz⟩
    · rintro ⟨y, rfl⟩
      induction y using Submodule.Quotient.induction_on with | _ y
      rw [GradedPiece.map_mk, GradedPiece.map_mk, GradedPiece.mk_eq_zero_iff]
      exact zero_mem _
  all_goals
    refine LinearMap.ext fun z ↦ ?_
    induction z using Submodule.Quotient.induction_on with | _ x
    simp

/-- A componentwise product of endomorphisms is pure of weight `w` on the graded pieces of the
product filtration exactly when both factors are pure of weight `w` on the graded pieces of their
filtrations: each graded piece of the product is an extension of the graded piece of the second
factor by that of the first. -/
theorem isGradedPure_prodMap_iff :
    IsGradedPure q w (fun a ↦ (F₁ a).prod (F₂ a)) (φ₁.prodMap φ₂) ↔
      IsGradedPure q w F₁ φ₁ ∧ IsGradedPure q w F₂ φ₂ := by
  have hle (a : ℤ) : (F₁ a).prod (F₂ a) ≤ ((F₁ a).prod (F₂ a)).comap (φ₁.prodMap φ₂) ↔
      F₁ a ≤ (F₁ a).comap φ₁ ∧ F₂ a ≤ (F₂ a).comap φ₂ := by
    rw [LinearMap.prodMap_comap_prod]
    exact ⟨fun h ↦ ⟨fun x hx ↦ (Submodule.mem_prod.1
        (h (show (x, (0 : V₂)) ∈ _ from Submodule.mem_prod.2 ⟨hx, zero_mem _⟩))).1,
      fun y hy ↦ (Submodule.mem_prod.1
        (h (show ((0 : V₁), y) ∈ _ from Submodule.mem_prod.2 ⟨zero_mem _, hy⟩))).2⟩,
      fun h ↦ Submodule.prod_mono h.1 h.2⟩
  constructor
  · rintro ⟨hF, hp⟩
    have h₁ a := ((hle a).1 (hF a)).1
    have h₂ a := ((hle a).1 (hF a)).2
    exact ⟨⟨h₁, fun a ↦ ((isPure_gradedPiece_map_prodMap_iff h₁ h₂ hF a).1 (hp a)).1⟩,
      ⟨h₂, fun a ↦ ((isPure_gradedPiece_map_prodMap_iff h₁ h₂ hF a).1 (hp a)).2⟩⟩
  · rintro ⟨⟨h₁, p₁⟩, ⟨h₂, p₂⟩⟩
    have hF a := (hle a).2 ⟨h₁ a, h₂ a⟩
    exact ⟨hF, fun a ↦ (isPure_gradedPiece_map_prodMap_iff h₁ h₂ hF a).2 ⟨p₁ a, p₂ a⟩⟩

end Prod

end TauCeti
