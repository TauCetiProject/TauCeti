/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Basic
public import TauCeti.NumberTheory.WeilNumber.Mixed
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Primitive
import TauCeti.LinearAlgebra.Prod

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

Purity on the graded pieces is usually checked through a grading by weights. If `φ` preserves the
pieces `Vₖ` of a decomposition `V = ⨁ₖ Vₖ` and is pure of weight `k` on `Vₖ`, then `φ` is pure of
weight `w` on the filtration `a ↦ ⨆_{k ≤ w + a} Vₖ`. When moreover the `Vₖ` span `V`, `N` lowers
the grading by two
and `N ^ j` maps `V_{w + j}` isomorphically onto `V_{w - j}`, this filtration is the monodromy
filtration of `N` (`Module.End.monodromyFiltration_eq_biSup_le`), so `φ` is pure of weight `w` on
the graded pieces of the monodromy filtration.

## Main definitions

* `TauCeti.IsGradedPure q w F φ`: `φ` preserves every step of `F` and is pure of weight `w + a`
  on `F a ⧸ F (a - 1)` for every `a`.

## Main results

* `TauCeti.isGradedPure_of_subsingleton`: every endomorphism of the zero space is pure of every
  weight on the graded pieces of every filtration.
* `TauCeti.isGradedPure_iff_isPure_of_eq_bot_of_eq_top`: for a filtration concentrated in
  degree `0`, purity on the graded pieces is purity.
* `TauCeti.IsGradedPure.unique`: on a nonzero space, for a filtration running from `0` to
  everything, the weight is unique.
* `TauCeti.IsGradedPure.count_weightMultiset_add`: for an increasing filtration running from `0` to
  everything, the multiplicity of the weight `w + p` is the dimension of the graded piece of
  degree `p`.
* `TauCeti.IsGradedPure.count_weightMultiset_add_eq_sub`: for a monodromy filtration centred at `c`,
  the weights `w + c + j` and `w + c - j` have the same multiplicity.
* `TauCeti.IsGradedPure.isPure_iff_eq_zero`: an endomorphism pure of weight `w` on the graded pieces
  of a monodromy filtration of `N` centred at `c` is pure of weight `w + c` exactly when `N = 0`.
* `TauCeti.isGradedPure_conj_iff`: purity on the graded pieces is invariant under conjugation by a
  linear equivalence carrying the filtration along.
* `TauCeti.isGradedPure_prodMap_iff`: a product of endomorphisms is pure on the graded pieces of
  the product filtration exactly when both factors are.
* `TauCeti.isGradedPure_biSup_le`: an endomorphism pure of weight `k` on each piece `Vₖ` of a
  grading is pure of weight `w` on the graded pieces of `a ↦ ⨆_{k ≤ w + a} Vₖ`.
* `TauCeti.isGradedPure_monodromyFiltration_of_iSup_eq_top`: purity on the graded pieces of the
  monodromy filtration from a decomposition by weights on which `N ^ j : V_{w + j} → V_{w - j}` is
  an isomorphism.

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
      have : Subsingleton (GradedPiece F a) :=
        Submodule.Subquotient.subsingleton_iff.2 (le_top.trans_eq (hnonneg _ (by omega)).symm)
      exact isPure_of_subsingleton

/-- **The weight of a graded-pure endomorphism is unique** on a nonzero space, for a filtration
that vanishes at some step `a` and is everything at a later step `b`: some graded piece is
nonzero, and on it the weight `w + c` is determined. -/
theorem IsGradedPure.unique [Nontrivial V] {w' : ℤ} (h : IsGradedPure q w F φ)
    (h' : IsGradedPure q w' F φ) {a b : ℤ} (hab : a ≤ b) (ha : F a = ⊥) (hb : F b = ⊤) :
    w = w' := by
  obtain ⟨c, hc⟩ : ∃ c, Nontrivial (GradedPiece F c) := by
    by_contra! hsub
    simp only [Submodule.Subquotient.subsingleton_iff] at hsub
    -- Every step is contained in the previous one, so `⊤ = F b ≤ F a = ⊥`.
    have hanti : Antitone F := antitone_of_le_sub_one fun i _ ↦ hsub i
    exact top_ne_bot (eq_bot_iff.2 (hb ▸ ha ▸ hanti hab))
  have := (h.isPure c).unique (h'.isPure c)
  omega

/-! ### The weights of a graded-pure endomorphism -/

section Weights

/-- An endomorphism pure on the graded pieces of an increasing filtration that runs from `F a = 0`
to `F b = V` is mixed. -/
theorem IsGradedPure.isMixed (h : IsGradedPure q w F φ) (hF : Monotone F) {a b : ℤ}
    (ha : F a = ⊥) (hb : F b = ⊤) : IsMixed q φ :=
  (isMixed_iff_forall_isMixed_gradedPiece_map hF h.le_comap ha hb).2 fun p ↦ (h.isPure p).isMixed

/-- **The weights of a graded-pure endomorphism.** If `φ` is pure of weight `w` on the graded pieces
of an increasing filtration that runs from `F a = 0` to `F b = V`, the multiplicity of `w + p` among
the weights of `φ` is the dimension of the graded piece `F p ⧸ F (p - 1)`. -/
theorem IsGradedPure.count_weightMultiset_add (h : IsGradedPure q w F φ) (hF : Monotone F)
    {a b : ℤ} (ha : F a = ⊥) (hb : F b = ⊤) (p : ℤ) :
    (weightMultiset q φ).count (w + p) = finrank K (GradedPiece F p) := by
  rw [weightMultiset_eq_sum_weightMultiset_gradedPiece_map hF h.le_comap ha hb,
    Multiset.count_sum', Finset.sum_congr rfl fun r _ ↦ by
      rw [(h.isPure r).weightMultiset_eq, Multiset.count_replicate]]
  simp only [add_right_inj, Finset.sum_ite_eq', ite_eq_left_iff]
  intro hp
  have := subsingleton_gradedPiece_of_notMem_Ioc hF ha hb hp
  exact finrank_zero_of_subsingleton.symm

variable {N : End K V} {c : ℤ}

/-- An endomorphism pure on the graded pieces of a monodromy filtration is mixed. -/
theorem IsGradedPure.isMixed_of_isMonodromyFiltration (h : IsGradedPure q w F φ)
    (hF : N.IsMonodromyFiltration c F) : IsMixed q φ :=
  h.isMixed hF.monotone hF.exists_eq_bot.choose_spec hF.exists_eq_top.choose_spec

/-- If `φ` is pure of weight `w` on the graded pieces `gr_p` of a monodromy filtration, the
multiplicity of `w + p` among the weights of `φ` is the dimension of `gr_p`. -/
theorem IsGradedPure.count_weightMultiset_add_of_isMonodromyFiltration (h : IsGradedPure q w F φ)
    (hF : N.IsMonodromyFiltration c F) (p : ℤ) :
    (weightMultiset q φ).count (w + p) = finrank K (GradedPiece F p) :=
  h.count_weightMultiset_add hF.monotone hF.exists_eq_bot.choose_spec
    hF.exists_eq_top.choose_spec p

/-- **Symmetry of the weights.** If `φ` is pure of weight `w` on the graded pieces of a monodromy
filtration of `N` centred at `c`, the weights `w + c + j` and `w + c - j` of `φ` have the same
multiplicity: for `j ≥ 0`, `N ^ j` induces an isomorphism from the graded piece of degree `c + j`
to that of degree `c - j`. -/
theorem IsGradedPure.count_weightMultiset_add_eq_sub (h : IsGradedPure q w F φ)
    (hF : N.IsMonodromyFiltration c F) (j : ℤ) :
    (weightMultiset q φ).count (w + c + j) = (weightMultiset q φ).count (w + c - j) := by
  rw [add_assoc, add_sub_assoc, h.count_weightMultiset_add_of_isMonodromyFiltration hF,
    h.count_weightMultiset_add_of_isMonodromyFiltration hF,
    hF.finrank_gradedPiece_eq_of_add_eq (b := c - j) (by ring)]

/-- **Purity detects vanishing monodromy.** If `φ` is pure of weight `w` on the graded pieces of a
monodromy filtration of `N` centred at `c`, then `φ` itself is pure of weight `w + c` exactly when
`N = 0`. -/
theorem IsGradedPure.isPure_iff_eq_zero (h : IsGradedPure q w F φ)
    (hF : N.IsMonodromyFiltration c F) : IsPure q (w + c) φ ↔ N = 0 := by
  have hgr (p : ℤ) := h.count_weightMultiset_add_of_isMonodromyFiltration hF p
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · -- Only `gr_c` is nonzero, so the filtration jumps from `⊥` to `⊤` at `c`; and `N` lowers it.
    obtain ⟨hbot, htop⟩ := hF.eq_bot_and_eq_top_of_le fun p hp ↦
      Submodule.Subquotient.subsingleton_iff.1 <| finrank_zero_iff.1 <| by
        rw [← hgr, hφ.weightMultiset_eq, Multiset.count_replicate, ite_eq_right (by simpa using hp.symm)]
    rw [← LinearMap.range_eq_bot, LinearMap.range_eq_map, ← htop, eq_bot_iff, ← hbot]
    exact (hF.map_le c).trans (hF.monotone (by omega))
  · rintro rfl
    -- The filtration jumps from `⊥` to `⊤` at `c`, so `w + c` is the only weight of `φ`.
    obtain rfl := (Module.End.isMonodromyFiltration_iff .zero).1 hF
    refine isPure_iff_isMixed_and_weightMultiset_eq.2
      ⟨h.isMixed_of_isMonodromyFiltration hF, Multiset.eq_replicate.2
        ⟨card_weightMultiset, fun k hk ↦ ?_⟩⟩
    by_contra hne
    refine (Multiset.count_pos.2 hk).ne' ?_
    rw [← add_sub_cancel w k, hgr, finrank_zero_iff, Submodule.Subquotient.subsingleton_iff]
    rcases lt_or_gt_of_ne (show k - w ≠ c by omega) with hlt | hlt
    · exact (Module.End.monodromyFiltration_zero_eq_bot_of_neg (by omega)).trans_le bot_le
    · exact le_top.trans_eq (Module.End.monodromyFiltration_zero_eq_top_of_nonneg (by omega)).symm

end Weights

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
    rw [GradedPiece.map_mk, Submodule.Subquotient.mk_eq_zero_iff] at hz
    exact (Submodule.Subquotient.mk_eq_zero_iff x).2 (Submodule.mem_prod.1 hz).1
  · induction z using Submodule.Quotient.induction_on with | _ y
    exact ⟨Submodule.Quotient.mk ⟨(0, y), Submodule.mem_prod.2 ⟨zero_mem _, y.property⟩⟩, by
      rw [GradedPiece.map_mk]; simp⟩
  · refine ⟨fun hz ↦ ?_, ?_⟩
    · induction z using Submodule.Quotient.induction_on with | _ x
      rw [GradedPiece.map_mk, Submodule.Subquotient.mk_eq_zero_iff] at hz
      refine ⟨Submodule.Quotient.mk ⟨(x : V₁ × V₂).1, (Submodule.mem_prod.1 x.property).1⟩, ?_⟩
      rw [GradedPiece.map_mk, Submodule.Subquotient.mk_eq_mk_iff]
      exact Submodule.mem_prod.2 ⟨by simp, by simpa using neg_mem hz⟩
    · rintro ⟨y, rfl⟩
      induction y using Submodule.Quotient.induction_on with | _ y
      rw [GradedPiece.map_mk, GradedPiece.map_mk, Submodule.Subquotient.mk_eq_zero_iff]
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
    rw [LinearMap.prodMap_comap_prod, Submodule.prod_le_prod_iff]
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

/-! ### Purity from a grading by weights -/

section Grading

variable {G : ℤ → Submodule K V}

/-- **Purity of the filtration of a grading.** Let `φ` preserve every piece of a family
`G : ℤ → Submodule K V` and be pure of weight `k` on `G k`. Then `φ` is pure of weight `w` on the
graded pieces of the filtration `a ↦ ⨆_{k ≤ w + a} G k`: the piece `G (w + a)` maps onto the
graded piece of degree `a`. -/
theorem isGradedPure_biSup_le (hφ : ∀ k, G k ≤ (G k).comap φ)
    (hpure : ∀ k, IsPure q k (φ.restrict (hφ k))) :
    IsGradedPure q w (fun a ↦ ⨆ k ≤ w + a, G k) φ := by
  have hle : ∀ a, ⨆ k ≤ w + a, G k ≤ (⨆ k ≤ w + a, G k).comap φ := fun a ↦
    iSup₂_le fun k hk ↦ (hφ k).trans
      (Submodule.comap_mono (le_iSup₂ (f := fun k (_ : k ≤ w + a) ↦ G k) k hk))
  refine ⟨hle, fun a ↦ ?_⟩
  have hmem : G (w + a) ≤ ⨆ k ≤ w + a, G k :=
    le_iSup₂ (f := fun k (_ : k ≤ w + a) ↦ G k) (w + a) le_rfl
  -- The piece of weight `w + a` maps onto the graded piece of degree `a`, compatibly with `φ`.
  let ι := Submodule.Subquotient.map (q := ⊥) (p' := ⨆ k ≤ w + a, G k)
    (q' := ⨆ k ≤ w + (a - 1), G k) LinearMap.id hmem bot_le
  have hι : Function.Surjective ι := by
    refine (Submodule.Subquotient.map_surjective_iff _ _ _).2 ?_
    rw [Submodule.map_id, biSup_le_eq_sup (i := w + a)]
    exact sup_le (le_sup_of_le_right (iSup₂_mono' fun k (hk : k < w + a) ↦ ⟨k, by omega, le_rfl⟩ :
      ⨆ k < w + a, G k ≤ ⨆ k ≤ w + (a - 1), G k)) le_sup_left
  refine (hpure (w + a)).of_surjective (π := ι ∘ₗ Submodule.mkQ _)
    (hι.comp (Submodule.mkQ_surjective _)) (LinearMap.ext fun x ↦ ?_)
  simp only [ι, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    Submodule.Subquotient.map_mk, GradedPiece.map_mk, LinearMap.restrict_apply, LinearMap.id_coe,
    id_eq]

/-- **Purity from a grading by weights.** Let `N` be an endomorphism and `(Vₖ)_{k ∈ ℤ}` subspaces
spanning `V`, such that `N (Vₖ) ⊆ Vₖ₋₂` and, for every `j ≥ 0`, `N ^ j` maps `V_{w + j}`
isomorphically onto `V_{w - j}`. If `φ` preserves every `Vₖ` and is pure of weight `k` on `Vₖ`,
then `φ` is pure of weight `w` on the graded pieces of the monodromy filtration of `N`. This is
the weight condition of the weight–monodromy conjecture in eigenweight form. The sum of the `Vₖ`
is direct because they are pure of different weights. -/
theorem isGradedPure_monodromyFiltration_of_iSup_eq_top {N : End K V}
    (hG : ⨆ k, G k = ⊤) (hmap : ∀ k, (G k).map N ≤ G (k - 2))
    (hsurj : ∀ j : ℕ, G (w - j) ≤ (G (w + j)).map (N ^ j))
    (hinj : ∀ j : ℕ, Disjoint (G (w + j)) (LinearMap.ker (N ^ j)))
    (hφ : ∀ k, G k ≤ (G k).comap φ) (hpure : ∀ k, IsPure q k (φ.restrict (hφ k))) :
    IsGradedPure q w N.monodromyFiltration φ := by
  -- Each `Vₖ` lies in the weight-`k` part of `φ`, and the weight parts are independent.
  have hint : DirectSum.IsInternal G := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_weightPart (q := q) (F := φ)).mono fun k ↦
      le_weightPart_of_isPure (hφ k) (hpure k)) hG
  have : N.monodromyFiltration = fun a ↦ ⨆ k ≤ w + a, G k :=
    funext (N.monodromyFiltration_eq_biSup_le hint hmap hsurj hinj)
  rw [this]
  exact isGradedPure_biSup_le hφ hpure

end Grading

end TauCeti
