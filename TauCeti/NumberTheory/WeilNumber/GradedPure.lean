/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Basic
public import TauCeti.NumberTheory.WeilNumber.Mixed
public import TauCeti.NumberTheory.WeilNumber.Pure
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading
public import TauCeti.LinearAlgebra.Eigenspace.Weight.Filtration
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Prod
import TauCeti.NumberTheory.WeilNumber.WeightDecomposition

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
* `TauCeti.IsGradedPure.isMixed`: for such a filtration, an endomorphism that is pure on the graded
  pieces is mixed.
* `TauCeti.IsGradedPure.eq_weightFiltration`: if the generalized eigenspaces span, for instance over
  an algebraically closed field, then an increasing filtration running from `0` to everything with
  pure graded pieces is the filtration by the weights of the generalized eigenspaces.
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
      have htop : (F (a - 1)).comap (F a).subtype = ⊤ := by
        rw [hnonneg (a - 1) (by omega), Submodule.comap_top]
      have : Subsingleton (GradedPiece F a) := Submodule.Quotient.subsingleton_iff.2 htop
      exact isPure_of_subsingleton

/-- **The weight of a graded-pure endomorphism is unique** on a nonzero space, for a filtration
that vanishes at some step `a` and is everything at a later step `b`: some graded piece is
nonzero, and on it the weight `w + c` is determined. -/
theorem IsGradedPure.unique [Nontrivial V] {w' : ℤ} (h : IsGradedPure q w F φ)
    (h' : IsGradedPure q w' F φ) {a b : ℤ} (hab : a ≤ b) (ha : F a = ⊥) (hb : F b = ⊤) :
    w = w' := by
  obtain ⟨c, hc⟩ : ∃ c, Nontrivial (GradedPiece F c) := by
    by_contra! hsub
    simp only [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top] at hsub
    -- Every step is contained in the previous one, so `⊤ = F b ≤ F a = ⊥`.
    have hanti : Antitone F := antitone_of_le_sub_one fun i _ ↦ hsub i
    exact top_ne_bot (eq_bot_iff.2 (hb ▸ ha ▸ hanti hab))
  have := (h.isPure c).unique (h'.isPure c)
  omega

/-- An endomorphism that is pure on the graded pieces of a filtration running from `0` to everything
is mixed. -/
theorem IsGradedPure.isMixed (h : IsGradedPure q w F φ) {a b : ℤ} (hab : a ≤ b) (ha : F a = ⊥)
    (hb : F b = ⊤) : IsMixed q φ := by
  have key : IsMixed q (φ.restrict (h.le_comap b)) := by
    clear hb
    induction b, hab using Int.leInduction with
    | base =>
      have : Subsingleton (F a) := by
        rw [ha]
        infer_instance
      exact isMixed_of_subsingleton
    | succ b _ ih =>
      -- `F (b + 1)` is an extension of its graded piece by a subspace of `F b`.
      let N := (F (b + 1 - 1)).comap (F (b + 1)).subtype
      have hNb (x : N) : (x : V) ∈ F b := by simpa [N] using x.property
      have hN : N ≤ N.comap (φ.restrict (h.le_comap (b + 1))) := fun x hx ↦ h.le_comap _ hx
      let i : N →ₗ[K] F b := LinearMap.codRestrict (F b) ((F (b + 1)).subtype ∘ₗ N.subtype) hNb
      have hi : Function.Injective i := (LinearMap.injective_codRestrict_iff _).mpr
        ((F (b + 1)).injective_subtype.comp N.injective_subtype)
      exact (isMixed_iff_of_exact N.injective_subtype N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N) (F₁ := (φ.restrict (h.le_comap (b + 1))).restrict hN)
        (LinearMap.ext fun _ ↦ rfl)
        (LinearMap.ext fun x ↦ (GradedPiece.map_mk φ h.le_comap (b + 1) x).symm)).mpr
        ⟨ih.of_injective hi (LinearMap.ext fun _ ↦ rfl), (h.isPure (b + 1)).isMixed⟩
  exact key.of_surjective (π := (F b).subtype)
    (LinearMap.range_eq_top.mp ((F b).range_subtype.trans hb)) (LinearMap.ext fun _ ↦ rfl)

section WeightFiltration

/-- On `F a`, the generalized eigenvectors of a graded-pure endomorphism whose eigenvalue is not a
Weil number of weight `w + a` lie in `F (a - 1)`. -/
private theorem IsGradedPure.maxGenEigenspace_inf_le (h : IsGradedPure q w F φ) {a : ℤ} {μ : K}
    (hμ : ¬IsWeilNumber q (w + a) μ) : φ.maxGenEigenspace μ ⊓ F a ≤ F (a - 1) := by
  rintro x ⟨hx, hxa⟩
  have hbot : Module.End.maxGenEigenspace (GradedPiece.map φ h.le_comap a) μ = ⊥ := by
    by_contra hne
    exact hμ ((h.isPure a).isWeilNumber_of_hasEigenvalue
      (Module.End.maxGenEigenspace_ne_bot_iff.mp hne))
  have hx' : (⟨x, hxa⟩ : F a) ∈ Module.End.maxGenEigenspace (φ.restrict (h.le_comap a)) μ := by
    rw [Module.End.maxGenEigenspace, Module.End.genEigenspace_restrict]
    exact hx
  have hmk := Module.End.map_genEigenspace_le (g := GradedPiece.map φ h.le_comap a)
    (f := φ.restrict (h.le_comap a)) ((F (a - 1)).comap (F a).subtype).mkQ
    (LinearMap.ext fun y ↦ GradedPiece.map_mk φ h.le_comap a y) μ ⊤ (Submodule.mem_map_of_mem hx')
  exact (Submodule.Subquotient.mk_eq_zero_iff _).mp (hbot.le hmk)

/-- On `F b`, the generalized eigenvectors of a graded-pure endomorphism whose eigenvalue is not a
Weil number of any weight `w + d` with `a < d ≤ b` lie in `F a`. -/
theorem IsGradedPure.maxGenEigenspace_inf_le_of_le (h : IsGradedPure q w F φ) {μ : K} {a b : ℤ}
    (hab : a ≤ b) (hμ : ∀ d, a < d → d ≤ b → ¬IsWeilNumber q (w + d) μ) :
    φ.maxGenEigenspace μ ⊓ F b ≤ F a := by
  induction b, hab using Int.leInduction with
  | base => exact inf_le_right
  | succ b hb ih =>
    refine le_trans (le_inf inf_le_left ?_) (ih fun d hd hdb ↦ hμ d hd (by omega))
    simpa using h.maxGenEigenspace_inf_le (hμ (b + 1) (by omega) le_rfl)

/-- **A filtration with pure graded pieces is the weight filtration.** Let the generalized
eigenspaces of `φ` span, as they do over an algebraically closed field, and let `φ` be pure of
weight `w` on the graded pieces of an increasing filtration `F` running from `0` to everything.
Then `F a` is the sum of the generalized eigenspaces of `φ` for the eigenvalues of weight at most
`w + a`. In particular `F` is determined by `φ` and `w`. -/
theorem IsGradedPure.eq_weightFiltration (h : IsGradedPure q w F φ)
    (hφ : ⨆ μ, φ.maxGenEigenspace μ = ⊤) (hF : Monotone F) {a₀ b₀ : ℤ} (ha₀ : F a₀ = ⊥)
    (hb₀ : F b₀ = ⊤) (a : ℤ) :
    F a = φ.weightFiltration (weilWeight q) (w + a) := by
  refine le_antisymm ?_ (Module.End.weightFiltration_le_iff.mpr fun μ hμ x hx ↦ ?_)
  · rw [Submodule.eq_iSup_inf_genEigenspace ⊤ (h.le_comap a) hφ]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : weilWeight q μ ≤ w + a
    · exact inf_le_right.trans (Module.End.maxGenEigenspace_le_weightFiltration hμ)
    · -- The weight of `μ` exceeds `w + a`, so generalized eigenvectors in `F a` descend to `0`.
      have hle := h.maxGenEigenspace_inf_le_of_le (min_le_left a a₀) fun d _ hd hW ↦
        hμ (by rw [hW.weilWeight_eq]; omega)
      rw [inf_comm]
      exact hle.trans ((hF (min_le_right a a₀)).trans (ha₀.le.trans bot_le))
  · refine h.maxGenEigenspace_inf_le_of_le (le_max_left a b₀) (fun d hd _ hW ↦ ?_)
      ⟨hx, hF (le_max_right a b₀) (hb₀ ▸ Submodule.mem_top)⟩
    rw [hW.weilWeight_eq] at hμ
    omega

end WeightFiltration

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
