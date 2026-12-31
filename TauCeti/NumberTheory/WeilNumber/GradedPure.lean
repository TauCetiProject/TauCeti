/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
public import TauCeti.Algebra.Module.Filtration.Basic
public import TauCeti.NumberTheory.WeilNumber.Mixed
public import TauCeti.LinearAlgebra.Eigenspace.Weight.Filtration
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading
import TauCeti.Algebra.Module.Filtration.Bilinear
import TauCeti.LinearAlgebra.Charpoly.Dual
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.End.Invariant
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Primitive
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Sl2
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.NumberTheory.WeilNumber.Power
import TauCeti.NumberTheory.WeilNumber.Twist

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
the grading by two and `N ^ j` maps `V_{w + j}` isomorphically onto `V_{w - j}`, this filtration is
the monodromy filtration of `N`
(`Module.End.IsMonodromyGrading.monodromyFiltration_eq_biSup_le`), so `φ` is pure of weight `w` on
the graded pieces of the monodromy filtration. Conversely, an increasing filtration running from `0`
to `V` on which `φ` is graded-pure is the filtration by the weights of `φ`, and if `N` is nilpotent
and lowers the weights of `φ` by two, purity on the graded pieces of its monodromy filtration forces
the weight parts of `φ` to be such a grading.

## Main definitions

* `TauCeti.IsGradedPure q w F φ`: `φ` preserves every step of `F` and is pure of weight `w + a`
  on `F a ⧸ F (a - 1)` for every `a`.

## Main results

* `TauCeti.isGradedPure_of_subsingleton`: every endomorphism of the zero space is pure of every
  weight on the graded pieces of every filtration.
* `TauCeti.isGradedPure_iff_isPure_of_eq_bot_of_eq_top`: for a filtration concentrated in
  degree `c`, purity of weight `w` on the graded pieces is purity of weight `w + c`.
* `TauCeti.isGradedPure_smul_iff`, `TauCeti.isGradedPure_pow_iff`: twisting by a Weil number adds
  weights, and a power `φ ^ r` is pure relative to `q ^ r` of the weight of `φ` relative to `q`.
* `TauCeti.IsGradedPure.unique`: on a nonzero space, for a filtration running from `0` to
  everything, the weight is unique.
* `TauCeti.IsGradedPure.isMixed`: for such a filtration, an endomorphism that is pure on the graded
  pieces is mixed.
* `TauCeti.IsGradedPure.count_weightMultiset_add`: for an increasing filtration running from `0` to
  everything, the multiplicity of the weight `w + p` is the dimension of the graded piece of
  degree `p`.
* `TauCeti.IsGradedPure.count_weightMultiset_add_eq_sub`: for a monodromy filtration centred at `c`,
  the weights `w + c + j` and `w + c - j` have the same multiplicity.
* `TauCeti.IsGradedPure.isPure_iff_eq_zero`: an endomorphism pure of weight `w` on the graded pieces
  of a monodromy filtration of `N` centred at `c` is pure of weight `w + c` exactly when `N = 0`.
* `TauCeti.IsGradedPure.eq_biSup_weightPart`: an increasing filtration running from `0` to
  everything on whose graded pieces `φ` is pure of weight `w` is
  `a ↦ ⨆_{k ≤ w + a} weightPart q k φ`.
* `TauCeti.IsGradedPure.eq_bot_and_eq_top_of_isPure`: if in this situation `φ` is itself pure, then
  the filtration has only one step.
* `TauCeti.IsGradedPure.eq_weightFiltration`: if the generalized eigenspaces span, for instance over
  an algebraically closed field, then an increasing filtration running from `0` to everything with
  pure graded pieces is the filtration by the weights of the generalized eigenspaces.
* `TauCeti.isGradedPure_conj_iff`: purity on the graded pieces is invariant under conjugation by a
  linear equivalence carrying the filtration along.
* `TauCeti.IsGradedPure.comap`, `TauCeti.IsGradedPure.map`: purity on the graded pieces of the
  preimage and of the image of a filtration under an equivariant map.
* `TauCeti.isGradedPure_baseChange_iff`: purity on the graded pieces is preserved and reflected by
  extension of the coefficient field.
* `TauCeti.isGradedPure_prodMap_iff`: a product of endomorphisms is pure on the graded pieces of
  the product filtration exactly when both factors are.
* `TauCeti.IsGradedPure.tensorProduct`, `TauCeti.IsGradedPure.dualMap`: graded purity of tensor
  products and of contragredients, for the tensor product and the dual filtrations.
* `TauCeti.IsGradedPure.of_sum_comp_eq_id`: graded purity of finite direct sums and of direct
  summands, by filtered maps.
* `TauCeti.isGradedPure_biSup_le`: an endomorphism pure of weight `k` on each piece `Vₖ` of a
  grading is pure of weight `w` on the graded pieces of `a ↦ ⨆_{k ≤ w + a} Vₖ`.
* `TauCeti.isGradedPure_biSup_le_iff`: for independent pieces `Vₖ` the converse holds too.
* `TauCeti.isGradedPure_biSup_weightPart`: every endomorphism is pure of weight `0` on the graded
  pieces of its filtration by weights.
* `LinearMap.isStrict_biSup_weightPart`: equivariant maps are strict for the filtrations by weights.
* `TauCeti.eventually_biSup_weightPart_eq_bot`,
  `TauCeti.IsMixed.eventually_biSup_weightPart_eq_top`,
  `TauCeti.IsMixed.finrank_gradedPiece_biSup_weightPart`: the filtration `a ↦ ⨆_{k ≤ a}` of the
  weight parts of a mixed endomorphism runs from `0` to everything, and the dimensions of its graded
  pieces are the multiplicities of the weights.
* `TauCeti.IsSl2TripleOrZero.isGradedPure_monodromyFiltration_iff`: for an `sl₂` triple `(h, e, f)`
  of endomorphisms, purity of weight `w` on the monodromy filtration of `f` is purity of weight
  `w + j` on the eigenspace of `h` for every integer `j`.
* `TauCeti.isGradedPure_monodromyFiltration_of_iSup_eq_top`: purity on the graded pieces of the
  monodromy filtration from a decomposition by weights on which `N ^ j : V_{w + j} → V_{w - j}` is
  an isomorphism.
* `TauCeti.isGradedPure_monodromyFiltration_iff_isMonodromyGrading`: if `N` is nilpotent and
  lowers the weights of `φ` by two, purity on the graded pieces of the monodromy filtration of `N`
  is equivalent to the weight parts of `φ` being a monodromy grading of `N`.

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

/-- For a filtration that jumps from `0` to everything at the step `c`, such as a monodromy
filtration of `N = 0` centred at `c`, purity of weight `w` on the graded pieces is purity of weight
`w + c`: the only nonzero graded piece is `F c ⧸ F (c - 1) ≅ V`. -/
theorem isGradedPure_iff_isPure_of_eq_bot_of_eq_top {c : ℤ} (hbot : ∀ a < c, F a = ⊥)
    (htop : ∀ a, c ≤ a → F a = ⊤) : IsGradedPure q w F φ ↔ IsPure q (w + c) φ := by
  have hF : ∀ a, F a ≤ (F a).comap φ := fun a x hx ↦ by
    rcases lt_or_ge a c with ha | ha
    · rw [hbot a ha, Submodule.mem_bot] at hx
      rw [hbot a ha, Submodule.mem_comap, hx, map_zero, Submodule.mem_bot]
    · rw [htop a ha, Submodule.comap_top]
      exact Submodule.mem_top
  -- The graded piece of degree `c` is identified with `V`, compatibly with `φ`.
  let e := Submodule.Subquotient.equivOfEqBotOfEqTop (hbot (c - 1) (by omega)) (htop c le_rfl)
  have hconj : e.conj (GradedPiece.map φ hF c) = φ := by
    ext v
    simp [LinearEquiv.conj_apply, e]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hF, fun a ↦ ?_⟩⟩
  · rw [← hconj, isPure_conj_iff]
    exact h.isPure c
  · rcases eq_or_ne a c with rfl | ha
    · rwa [← isPure_conj_iff e, hconj]
    · -- In the other degrees `F a ≤ F (a - 1)`, so the graded piece is zero.
      have : Subsingleton (GradedPiece F a) := Submodule.Subquotient.subsingleton_iff.2 <| by
        rcases lt_or_gt_of_ne ha with ha | ha
        · exact (hbot a ha).trans_le bot_le
        · exact le_top.trans_eq (htop _ (by omega)).symm
      exact isPure_of_subsingleton

/-- **Twisting adds weights.** If `b` is a Weil `q`-number of weight `m`, then `b • φ` is pure of
weight `m + w` on the graded pieces of `F` exactly when `φ` is pure of weight `w` on them. -/
theorem isGradedPure_smul_iff {b : K} {m : ℤ} (hb : IsWeilNumber q m b) :
    IsGradedPure q (m + w) F (b • φ) ↔ IsGradedPure q w F φ := by
  have hF : (∀ a, F a ≤ (F a).comap (b • φ)) ↔ ∀ a, F a ≤ (F a).comap φ :=
    forall_congr' fun a ↦ by rw [Submodule.comap_smul _ _ _ hb.ne_zero]
  have hmap (h : ∀ a, F a ≤ (F a).comap φ) (h' : ∀ a, F a ≤ (F a).comap (b • φ)) (a : ℤ) :
      GradedPiece.map (b • φ) h' a = b • GradedPiece.map φ h a :=
    Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp [← Submodule.Quotient.mk_smul]
  refine ⟨fun h ↦ ⟨hF.1 h.le_comap, fun a ↦ ?_⟩, fun h ↦ ⟨hF.2 h.le_comap, fun a ↦ ?_⟩⟩
  · rw [← isPure_smul_iff hb, ← add_assoc, ← hmap _ h.le_comap]
    exact h.isPure a
  · rw [hmap h.le_comap, add_assoc, isPure_smul_iff hb]
    exact h.isPure a

/-- If `φ` preserves every step of `F`, then for `r ≠ 0` and `q ≥ 0` the power `φ ^ r` is pure of
weight `w` relative to `q ^ r` on the graded pieces of `F` exactly when `φ` is pure of weight `w`
relative to `q` on them. -/
theorem isGradedPure_pow_iff (hφ : ∀ a, F a ≤ (F a).comap φ) {r : ℕ} (hr : r ≠ 0) (hq : 0 ≤ q) :
    IsGradedPure (q ^ r) w F (φ ^ r) ↔ IsGradedPure q w F φ := by
  have hφr (a : ℤ) : F a ≤ (F a).comap (φ ^ r) := (F a).le_comap_pow_of_le_comap (hφ a) r
  refine ⟨fun h ↦ ⟨hφ, fun a ↦ ?_⟩, fun h ↦ ⟨hφr, fun a ↦ ?_⟩⟩
  · rw [← isPure_pow_iff hr hq, ← GradedPiece.map_pow hφ r hφr]
    exact h.isPure a
  · rw [GradedPiece.map_pow hφ r hφr, isPure_pow_iff hr hq]
    exact h.isPure a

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
  have ⟨a, ha⟩ := hF.exists_eq_bot
  have ⟨b, hb⟩ := hF.exists_eq_top
  h.isMixed (le_max_left a b) ha (top_unique (hb ▸ hF.monotone (le_max_right a b)))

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
        rw [← hgr, hφ.weightMultiset_eq, Multiset.count_replicate,
          ite_eq_right (by simpa using hp.symm)]
    rw [← LinearMap.range_eq_bot, LinearMap.range_eq_map, ← htop, eq_bot_iff, ← hbot]
    exact (hF.map_le c).trans (hF.monotone (by omega))
  · rintro rfl
    obtain rfl := (Module.End.isMonodromyFiltration_iff .zero).1 hF
    exact (isGradedPure_iff_isPure_of_eq_bot_of_eq_top
      (fun _ _ ↦ Module.End.monodromyFiltration_zero_eq_bot_of_neg (by omega))
      (fun _ _ ↦ Module.End.monodromyFiltration_zero_eq_top_of_nonneg (by omega))).1 h

end Weights

/-! ### The filtration by weights -/

section WeightPart

/-- One step of a graded-pure filtration: `F a` is the sum of `F (a - 1)` and vectors of weight
`w + a`, because the weight decomposition is exact and `φ` is pure of weight `w + a` on
`F a ⧸ F (a - 1)`. -/
private theorem IsGradedPure.le_sup_weightPart (h : IsGradedPure q w F φ) (a : ℤ) :
    F a ≤ F (a - 1) ⊔ weightPart q (w + a) φ := by
  intro x hx
  have hmap := (Submodule.mkQ _).map_weightPart_of_surjective (q := q) (n := w + a)
    (F := φ.restrict (h.le_comap a)) (G := GradedPiece.map φ h.le_comap a)
    (LinearMap.ext fun y ↦ by simp [LinearMap.restrict_apply]) (Submodule.mkQ_surjective _)
  rw [weightPart_eq_top_iff.2 (h.isPure a)] at hmap
  obtain ⟨y, hy, hyx⟩ := hmap.ge (Submodule.mem_top (x := Submodule.Quotient.mk ⟨x, hx⟩))
  have hy' : (y : V) ∈ weightPart q (w + a) φ :=
    (F a).subtype.map_weightPart_le (LinearMap.ext fun _ ↦ rfl) (Submodule.mem_map_of_mem hy)
  have hxy : x - y ∈ F (a - 1) := by
    simpa using (Submodule.Subquotient.mk_eq_mk_iff _ _).1 hyx.symm
  exact Submodule.mem_sup.2 ⟨x - y, hxy, y, hy', sub_add_cancel _ _⟩

/-- If the whole part of weight `w + b` lies in the step `F c` of a graded-pure filtration and
`b < c`, then it lies in the previous step, because `φ` is pure of the different weight `w + c` on
`F c ⧸ F (c - 1)`. -/
private theorem IsGradedPure.weightPart_le_sub_one (h : IsGradedPure q w F φ) {b c : ℤ}
    (hbc : b < c) (hc : weightPart q (w + b) φ ≤ F c) : weightPart q (w + b) φ ≤ F (c - 1) := by
  have hu := eq_zero_of_comp_eq_of_isPure (isPure_restrict_weightPart (F := φ)) (h.isPure c)
    (by omega) (u := Submodule.mkQ _ ∘ₗ Submodule.inclusion hc) (LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, GradedPiece.map_mk]
      exact congrArg _ (Subtype.ext (by simp)))
  intro x hx
  simpa using LinearMap.congr_fun hu ⟨x, hx⟩

/-- **A graded-pure filtration is the filtration by weights.** If `φ` is pure of weight `w` on the
graded pieces of an increasing filtration `F` running from `0` to `V`, then `F a` is the sum of the
parts of `φ` of weight at most `w + a`. In particular `F` is determined by `φ` and `w`. -/
theorem IsGradedPure.eq_biSup_weightPart (h : IsGradedPure q w F φ) (hF : Monotone F) {a₀ b₀ : ℤ}
    (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤) (a : ℤ) : F a = ⨆ k ≤ w + a, weightPart q k φ := by
  refine le_antisymm ?_ (iSup₂_le fun k hk ↦ ?_)
  · -- Induction on the distance to a step where the filtration vanishes.
    have key (n : ℕ) : ∀ a ≤ a₀ + n, F a ≤ ⨆ k ≤ w + a, weightPart q k φ := by
      induction n with
      | zero => exact fun a ha ↦ (hF (by omega)).trans (ha₀.trans_le bot_le)
      | succ n ih =>
        refine fun a ha ↦ (h.le_sup_weightPart a).trans (sup_le ?_ ?_)
        · exact (ih (a - 1) (by omega)).trans (biSup_mono fun k hk ↦ by omega)
        · exact le_iSup₂ (f := fun k (_ : k ≤ w + a) ↦ weightPart q k φ) _ le_rfl
    exact key (a - a₀).toNat a (by omega)
  · -- Descending induction on the step, from the steps where the filtration is everything.
    obtain ⟨b, rfl⟩ : ∃ b, k = w + b := ⟨k - w, by ring⟩
    refine le_trans ?_ (hF (show b ≤ a by omega))
    have key (n : ℕ) : weightPart q (w + b) φ ≤ F (b + n) → weightPart q (w + b) φ ≤ F b := by
      induction n with
      | zero => simp
      | succ n ih =>
        refine fun hn ↦ ih ?_
        have := h.weightPart_le_sub_one (by omega) hn
        rwa [Nat.cast_succ, ← add_assoc, add_sub_cancel_right] at this
    exact key (b₀ - b).toNat (le_top.trans (hb₀.ge.trans (hF (by omega))))

/-- **A graded-pure filtration of a pure endomorphism has one step.** Let `φ` be pure of weight `w`
on the graded pieces of an increasing filtration `F` running from `0` to `V`. If `φ` is itself pure
of weight `w + c`, then `F` jumps from `0` to `V` at the step `c`. This is the converse of
`TauCeti.isGradedPure_iff_isPure_of_eq_bot_of_eq_top`. -/
theorem IsGradedPure.eq_bot_and_eq_top_of_isPure (h : IsGradedPure q w F φ) (hF : Monotone F)
    {a₀ b₀ c : ℤ} (ha₀ : F a₀ = ⊥) (hb₀ : F b₀ = ⊤) (hφ : IsPure q (w + c) φ) :
    (∀ a < c, F a = ⊥) ∧ ∀ a, c ≤ a → F a = ⊤ := by
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ eq_top_iff.mpr ?_⟩
  · rw [h.eq_biSup_weightPart hF ha₀ hb₀]
    exact iSup₂_eq_bot.mpr fun k hk ↦ weightPart_eq_bot_of_isPure hφ (by omega)
  · rw [h.eq_biSup_weightPart hF ha₀ hb₀, ← weightPart_eq_top_iff.mpr hφ]
    exact le_iSup₂ (f := fun k (_ : k ≤ w + a) ↦ weightPart q k φ) (w + c) (by omega)

end WeightPart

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

section Functoriality

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {F' : ℤ → Submodule K W} {φ' : End K W}

/-- **Graded purity of a preimage filtration.** If `u` intertwines `φ` and `φ'`, and `φ'` is pure of
weight `w` on the graded pieces of `F'`, then `φ` is pure of weight `w` on the graded pieces of the
filtration `a ↦ u⁻¹ (F' a)`, which embed into those of `F'`. -/
theorem IsGradedPure.comap (h : IsGradedPure q w F' φ') (u : V →ₗ[K] W) (hu : φ' ∘ₗ u = u ∘ₗ φ) :
    IsGradedPure q w (fun a ↦ (F' a).comap u) φ := by
  have hle (a : ℤ) : (F' a).comap u ≤ ((F' a).comap u).comap φ := by
    rw [← Submodule.comap_comp, ← hu, Submodule.comap_comp]
    exact Submodule.comap_mono (h.le_comap a)
  refine ⟨hle, fun a ↦ (h.isPure a).of_injective (i := GradedPiece.map u (fun _ ↦ le_rfl) a) ?_ ?_⟩
  · rw [GradedPiece.map_def, Submodule.Subquotient.map_injective_iff]
    exact inf_le_right
  · rw [← GradedPiece.map_comp, ← GradedPiece.map_comp]
    simp only [hu]

/-- **Graded purity of an image filtration.** If `u` intertwines `φ` and `φ'`, and `φ` is pure of
weight `w` on the graded pieces of `F`, then `φ'` is pure of weight `w` on the graded pieces of the
filtration `a ↦ u (F a)`, which are quotients of those of `F`. -/
theorem IsGradedPure.map (h : IsGradedPure q w F φ) (u : V →ₗ[K] W) (hu : φ' ∘ₗ u = u ∘ₗ φ) :
    IsGradedPure q w (fun a ↦ (F a).map u) φ' := by
  have hle (a : ℤ) : (F a).map u ≤ ((F a).map u).comap φ' := by
    rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp, hu, Submodule.map_comp]
    exact Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (h.le_comap a))
  refine ⟨hle, fun a ↦ (h.isPure a).of_surjective
    (π := GradedPiece.map u (fun _ ↦ Submodule.le_comap_map _ _) a) ?_ ?_⟩
  · rw [GradedPiece.map_def, Submodule.Subquotient.map_surjective_iff]
    exact le_sup_left
  · rw [← GradedPiece.map_comp, ← GradedPiece.map_comp]
    simp only [hu]

end Functoriality

section Conj

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Purity on the graded pieces is transported along a linear equivalence `e`: the conjugate
`e φ e⁻¹` is pure on the graded pieces of the image filtration. -/
theorem IsGradedPure.conj (h : IsGradedPure q w F φ) (e : V ≃ₗ[K] W) :
    IsGradedPure q w (fun a ↦ (F a).map (e : V →ₗ[K] W)) (e.conj φ) :=
  h.map _ (LinearMap.ext fun x ↦ by simp [LinearEquiv.conj_apply_apply])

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

section BaseChange

open scoped TensorProduct

/-- **Purity on the graded pieces is preserved and reflected by extension of scalars** to any field
`L` over `K`. The graded pieces of the extended filtration are the scalar extensions of those of
`F`. -/
@[simp]
theorem isGradedPure_baseChange_iff (L : Type*) [Field L] [Algebra K L] [Algebra ℚ L] :
    IsGradedPure q w (fun a ↦ (F a).baseChange L) (φ.baseChange L) ↔ IsGradedPure q w F φ := by
  have hle : (∀ a, (F a).baseChange L ≤ ((F a).baseChange L).comap (φ.baseChange L)) ↔
      ∀ a, F a ≤ (F a).comap φ := by
    simp only [← Submodule.baseChange_comap_of_flat, Submodule.baseChange_le_iff]
  have key (hφ : ∀ a, F a ≤ (F a).comap φ) (a n : ℤ) :
      IsPure q n (GradedPiece.map (F := fun a ↦ (F a).baseChange L)
        (G := fun a ↦ (F a).baseChange L) (φ.baseChange L) (hle.2 hφ) a) ↔
        IsPure q n (GradedPiece.map φ hφ a) := by
    let e := Submodule.baseChangeSubquotientEquivOfFlat L (F a) (F (a - 1))
    -- The equivalence intertwines the base change of the map induced by `φ` with the map induced by
    -- the base change of `φ`.
    have he : GradedPiece.map (F := fun a ↦ (F a).baseChange L)
        (G := fun a ↦ (F a).baseChange L) (φ.baseChange L) (hle.2 hφ) a ∘ₗ e.toLinearMap =
          e.toLinearMap ∘ₗ (GradedPiece.map φ hφ a).baseChange L := by
      refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext fun l ↦
        LinearMap.ext fun x ↦ ?_)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp [e]
    rw [← isPure_baseChange_iff (F := GradedPiece.map φ hφ a) L, ← isPure_conj_iff e,
      LinearEquiv.conj_apply, ← he, LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.comp_id]
  exact ⟨fun h ↦ ⟨hle.1 h.le_comap, fun a ↦ (key _ a _).1 (h.isPure a)⟩,
    fun h ↦ ⟨hle.2 h.le_comap, fun a ↦ (key _ a _).2 (h.isPure a)⟩⟩

end BaseChange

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

/-! ### Tensor products, duals and direct summands -/

section Operations

open scoped TensorProduct

section TensorProduct

variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] {w' : ℤ}
  {F' : ℤ → Submodule K V'} {φ' : End K V'}

/-- **Graded purity of a tensor product.** If `φ` is pure of weight `w` on the graded pieces of `F`
and `φ'` is pure of weight `w'` on those of `F'`, then `φ ⊗ φ'` is pure of weight `w + w'` on the
graded pieces of the tensor product filtration `n ↦ ∑_a F a ⊗ F' (n - a)`: the graded piece of
degree `n` is spanned by the images of `gr_a F ⊗ gr_(n - a) F'`. -/
theorem IsGradedPure.tensorProduct (h : IsGradedPure q w F φ) (h' : IsGradedPure q w' F' φ') :
    IsGradedPure q (w + w')
      (fun n ↦ ⨆ a, Submodule.map₂ (TensorProduct.mk K V V') (F a) (F' (n - a)))
      (TensorProduct.map φ φ') := by
  set T : ℤ → Submodule K (V ⊗[K] V') :=
    fun n ↦ ⨆ a, Submodule.map₂ (TensorProduct.mk K V V') (F a) (F' (n - a))
  have hT (a b : ℤ) : Submodule.map₂ (TensorProduct.mk K V V') (F a) (F' b) ≤ T (a + b) :=
    le_iSup_of_le a (by rw [add_sub_cancel_left])
  have hle (n : ℤ) : T n ≤ (T n).comap (TensorProduct.map φ φ') :=
    iSup_le fun a ↦ Submodule.map₂_le.2 fun x hx y hy ↦
      Submodule.mem_iSup_of_mem a
        (Submodule.apply_mem_map₂ _ (h.le_comap a hx) (h'.le_comap _ hy))
  refine ⟨hle, fun n ↦ ?_⟩
  -- The maps `gr_a F ⊗ gr_(n - a) F' → gr_n T`, `x ⊗ y ↦ x ⊗ y`, are jointly surjective.
  refine isPure_of_iSup_range_eq_top (F := fun a ↦ TensorProduct.map
    (GradedPiece.map φ h.le_comap a) (GradedPiece.map φ' h'.le_comap (n - a))) (fun a ↦ ?_) _
    (fun a ↦ TensorProduct.ext' fun x y ↦ ?_)
    (GradedPiece.iSup_range_lift_map₂_eq_top (TensorProduct.mk K V V') hT le_rfl)
  · rw [show w + w' + n = (w + a) + (w' + (n - a)) by ring]
    exact (h.isPure a).tensorProduct (h'.isPure (n - a))
  · induction x using Submodule.Quotient.induction_on with | _ x
    induction y using Submodule.Quotient.induction_on with | _ y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      GradedPiece.map₂_mk_mk, GradedPiece.map_mk, TensorProduct.mk_apply]

end TensorProduct

/-- **Graded purity of a contragredient.** If `φ` is pure of weight `w` on the graded pieces of `F`
and `ψ` is its inverse, then the transpose of `ψ` is pure of weight `-w` on the graded pieces of the
dual filtration `a ↦ (F (-a - 1))^⊥`: its graded piece of degree `a` pairs with `gr_(-a) F`. -/
theorem IsGradedPure.dualMap (h : IsGradedPure q w F φ) {ψ : End K V} (hψ : ψ * φ = 1) :
    IsGradedPure q (-w) (fun a ↦ (F (-a - 1)).dualAnnihilator) ψ.dualMap := by
  have hψF (a : ℤ) : F a ≤ (F a).comap ψ :=
    (End.mem_invtSubmodule ψ).1 <|
      End.mem_invtSubmodule_of_mul_eq_one hψ ((End.mem_invtSubmodule φ).2 (h.le_comap a))
  refine ⟨fun a ↦ (End.mem_invtSubmodule _).1 <| Submodule.dualAnnihilator_mem_invtSubmodule <|
    (End.mem_invtSubmodule ψ).2 (hψF (-a - 1)), fun a ↦ ?_⟩
  have hmap : GradedPiece.map ψ hψF (-a) * GradedPiece.map φ h.le_comap (-a) = 1 := by
    rw [End.mul_eq_comp, ← GradedPiece.map_comp]
    simp only [← End.mul_eq_comp, hψ, End.one_eq_id, GradedPiece.map_id]
  -- The transpose of the map induced by `ψ` on `gr_(-a) F` is pure of weight `-(w - a)`.
  have hdual : IsPure q (-w + a) (GradedPiece.map ψ hψF (-a)).dualMap := by
    refine IsPure.of_charpoly_dvd ((isPure_iff_of_mul_eq_one hmap).2 ?_)
      (LinearMap.charpoly_dualMap _).dvd
    rw [neg_add, neg_neg]
    exact h.isPure (-a)
  -- Evaluation embeds `gr_a` of the dual filtration into the dual of `gr_(-a) F`.
  exact hdual.of_injective (GradedPiece.dualAnnihilatorToDual_injective (add_neg_cancel a))
    (GradedPiece.dualAnnihilatorToDual_comp_map ψ hψF (h := add_neg_cancel a)).symm

/-- **Graded purity from a decomposition of the identity.** Let `uᵢ : Vᵢ → W` and `vᵢ : W → Vᵢ` be
filtered maps with `∑ uᵢ vᵢ = 1`, where the `uᵢ` intertwine endomorphisms `φᵢ` with `ψ`. If every
`φᵢ` is pure of weight `w` on the graded pieces, then so is `ψ`. With one index this says that
graded purity passes to filtered direct summands; when `vᵢ uᵢ = 1` and `vᵢ uⱼ = 0` for `i ≠ j`, it
is graded purity of a finite direct sum. -/
theorem IsGradedPure.of_sum_comp_eq_id {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    {F : ∀ i, ℤ → Submodule K (V i)} {φ : ∀ i, End K (V i)} {W : Type*} [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {G : ℤ → Submodule K W} {ψ : End K W}
    (h : ∀ i, IsGradedPure q w (F i) (φ i)) (u : ∀ i, V i →ₗ[K] W) (v : ∀ i, W →ₗ[K] V i)
    (hu : ∀ i, ∀ a, F i a ≤ (G a).comap (u i)) (hv : ∀ i, ∀ a, G a ≤ (F i a).comap (v i))
    (hψ : ∀ i, ψ ∘ₗ u i = u i ∘ₗ φ i) (hsum : ∑ i, u i ∘ₗ v i = LinearMap.id) :
    IsGradedPure q w G ψ := by
  have hsum' (x : W) : ∑ i, u i (v i x) = x := by
    simpa using LinearMap.congr_fun hsum x
  have hle (a : ℤ) : G a ≤ (G a).comap ψ := fun x hx ↦ by
    rw [Submodule.mem_comap, ← hsum' x, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [← LinearMap.comp_apply, hψ i]
    exact hu i a ((h i).le_comap a (hv i a hx))
  refine ⟨hle, fun a ↦ ?_⟩
  refine isPure_of_iSup_range_eq_top (fun i ↦ (h i).isPure a)
    (fun i ↦ GradedPiece.map (u i) (hu i) a) (fun i ↦ ?_) (eq_top_iff.2 fun z _ ↦ ?_)
  · refine LinearMap.ext fun z ↦ ?_
    induction z using Submodule.Quotient.induction_on with | _ x
    simp only [LinearMap.comp_apply, GradedPiece.map_mk]
    exact congrArg _ (Subtype.ext (LinearMap.congr_fun (hψ i) x))
  · induction z using Submodule.Quotient.induction_on with | _ x
    have hx : x = ∑ i, (⟨u i (v i x), hu i a (hv i a x.property)⟩ : G a) :=
      Subtype.ext <| by
        rw [AddSubmonoidClass.coe_finsetSum, hsum']
    rw [hx, ← Submodule.mkQ_apply, map_sum]
    exact sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem i
      ⟨Submodule.Quotient.mk ⟨v i x, hv i a x.property⟩, GradedPiece.map_mk ..⟩

end Operations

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

/-- **Purity of the filtration of a grading, as an equivalence.** Let `φ` preserve every piece of an
independent family `G : ℤ → Submodule K V`. Then `φ` is pure of weight `w` on the graded pieces of
the filtration `a ↦ ⨆_{k ≤ w + a} G k` exactly when it is pure of weight `k` on `G k` for
every `k`. -/
theorem isGradedPure_biSup_le_iff (hG : iSupIndep G) (hφ : ∀ k, G k ≤ (G k).comap φ) :
    IsGradedPure q w (fun a ↦ ⨆ k ≤ w + a, G k) φ ↔ ∀ k, IsPure q k (φ.restrict (hφ k)) := by
  refine ⟨fun h k ↦ ?_, isGradedPure_biSup_le hφ⟩
  obtain ⟨a, rfl⟩ : ∃ a, k = w + a := ⟨k - w, by ring⟩
  -- The piece `G (w + a)` embeds into the graded piece of degree `a`, compatibly with `φ`.
  have hmem : G (w + a) ≤ ⨆ k ≤ w + a, G k :=
    le_iSup₂ (f := fun k (_ : k ≤ w + a) ↦ G k) (w + a) le_rfl
  have hdisj : Disjoint (G (w + a)) (⨆ k ≤ w + (a - 1), G k) :=
    hG.disjoint_biSup (y := Set.Iic (w + (a - 1))) (by simp)
  refine (h.isPure a).of_injective (i := Submodule.mkQ _ ∘ₗ Submodule.inclusion hmem)
    ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · exact Subtype.ext (Submodule.disjoint_def.1 hdisj x x.property
      ((Submodule.Subquotient.mk_eq_zero_iff (Submodule.inclusion hmem x)).1 hx))
  · simp only [LinearMap.comp_apply, Submodule.mkQ_apply, GradedPiece.map_mk]
    exact congrArg _ (Subtype.ext (by simp))

/-- Every endomorphism `φ` is pure of weight `0` on the graded pieces of its filtration by weights
`a ↦ ⨆_{k ≤ a} weightPart q k φ`: the graded piece of degree `a` is pure of weight `a`. -/
theorem isGradedPure_biSup_weightPart :
    IsGradedPure q 0 (fun a ↦ ⨆ k ≤ a, weightPart q k φ) φ := by
  simpa only [zero_add] using isGradedPure_biSup_le (w := 0) (fun _ ↦ weightPart_le_comap)
    fun _ ↦ isPure_restrict_weightPart

/-- **Strictness of the filtration by weights.** A linear map intertwining `φ` and `ψ` is strict for
the filtrations of `φ` and `ψ` by their weights. -/
theorem _root_.LinearMap.isStrict_biSup_weightPart {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (u : V →ₗ[K] W) {φ : End K V} {ψ : End K W} (hu : ψ ∘ₗ u = u ∘ₗ φ) :
    u.IsStrict (fun a : ℤ ↦ ⨆ k ≤ a, weightPart q k φ) fun a ↦ ⨆ k ≤ a, weightPart q k ψ :=
  LinearMap.isStrict_iff.2 fun a ↦ by
    simpa only [Submodule.map_iSup, u.map_weightPart hu, Set.mem_Iic] using
      (inf_biSup_weightPart (LinearMap.range_le_comap_range_of_comp_eq hu) (Set.Iic a)).symm

open Filter in
/-- The filtration of an endomorphism by its weights starts at `0`. -/
theorem eventually_biSup_weightPart_eq_bot :
    ∀ᶠ a : ℤ in atBot, ⨆ k ≤ a, weightPart q k φ = ⊥ := by
  obtain ⟨c, hc⟩ := (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (iSupIndep_weightPart (q := q) (F := φ))).bddBelow
  filter_upwards [eventually_lt_atBot c] with a ha
  exact iSup₂_eq_bot.2 fun k hk ↦ by_contra fun h ↦ (hc h).not_gt (hk.trans_lt ha)

open Filter in
/-- The filtration of a mixed endomorphism by its weights ends at the whole space. -/
theorem IsMixed.eventually_biSup_weightPart_eq_top (h : IsMixed q φ) :
    ∀ᶠ a : ℤ in atTop, ⨆ k ≤ a, weightPart q k φ = ⊤ := by
  obtain ⟨c, hc⟩ := (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (iSupIndep_weightPart (q := q) (F := φ))).bddAbove
  filter_upwards [eventually_ge_atTop c] with a ha
  refine top_unique ((iSup_weightPart_eq_top fun _ hα ↦
    h.exists_isWeilNumber_of_mem_aroots hα).ge.trans (iSup_le fun k ↦ ?_))
  by_cases hk : weightPart q k φ = ⊥
  · exact hk.trans_le bot_le
  · exact le_iSup₂_of_le k ((hc hk).trans ha) le_rfl

/-- The graded piece of degree `a` of the filtration of a mixed endomorphism by its weights has
dimension the multiplicity of the weight `a`. -/
theorem IsMixed.finrank_gradedPiece_biSup_weightPart (h : IsMixed q φ) (a : ℤ) :
    finrank K (GradedPiece (fun a ↦ ⨆ k ≤ a, weightPart q k φ) a) =
      (weightMultiset q φ).count a := by
  obtain ⟨b, hb⟩ := (eventually_biSup_weightPart_eq_bot (q := q) (φ := φ)).exists
  obtain ⟨c, hc⟩ := h.eventually_biSup_weightPart_eq_top.exists
  rw [← isGradedPure_biSup_weightPart.count_weightMultiset_add
    (fun _ _ hab ↦ biSup_mono fun _ hk ↦ hk.trans hab) hb hc, zero_add]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Purity on the monodromy filtration of an `sl₂` triple.** Let `(h, e, f)` be an `sl₂` triple of
endomorphisms of a finite-dimensional space, or zero, and let `φ` commute with `h`. Then `φ` is pure
of weight `w` on the graded pieces of the monodromy filtration of `f` exactly when it is pure of
weight `w + j` on the eigenspace of `h` for every integer `j`. -/
theorem IsSl2TripleOrZero.isGradedPure_monodromyFiltration_iff
    {h e f : End K V} (t : IsSl2TripleOrZero h e f) (hφ : Commute φ h) :
    IsGradedPure q w f.monodromyFiltration φ ↔
      ∀ j : ℤ, IsPure q (w + j) (φ.restrict (p := h.eigenspace (j : K)) (q := h.eigenspace (j : K))
        fun _ hv ↦ Module.End.mapsTo_genEigenspace_of_comm hφ.symm _ _ hv) := by
  have : CharZero K := algebraRat.charZero K
  -- The monodromy filtration is that of the grading by `h`, shifted to have centre `w`.
  have hfil : f.monodromyFiltration =
      fun a ↦ ⨆ k ≤ w + a, h.eigenspace ((k - w : ℤ) : K) := by
    have := t.monodromyFiltration_toEnd_f (K := K) (M := V)
    rw [LieModule.toEnd_module_end] at this
    funext a
    refine (congrFun this a).trans ?_
    rw [weightFiltration_def]
    exact (Equiv.subRight w).symm.iSup_congr fun j ↦ by simp [add_comm]
  let P (k j : ℤ) := IsPure q k (φ.restrict (p := h.eigenspace (j : K)) (q := h.eigenspace (j : K))
    fun _ hv ↦ Module.End.mapsTo_genEigenspace_of_comm hφ.symm _ _ hv)
  have hP : (∀ k, P k (k - w)) ↔ ∀ j, P (w + j) j :=
    ⟨fun H j ↦ by simpa only [add_sub_cancel_left] using H (w + j),
      fun H k ↦ by simpa only [add_sub_cancel] using H (k - w)⟩
  rw [hfil]
  exact (isGradedPure_biSup_le_iff (G := fun k ↦ h.eigenspace ((k - w : ℤ) : K))
    (h.eigenspaces_iSupIndep.comp (Int.cast_injective.comp (sub_left_injective (b := w))))
    fun k _ hv ↦ Module.End.mapsTo_genEigenspace_of_comm hφ.symm _ _ hv).trans hP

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
    funext (Module.End.IsMonodromyGrading.monodromyFiltration_eq_biSup_le
      ⟨hint, hmap, hsurj, hinj⟩)
  rw [this]
  exact isGradedPure_biSup_le hφ hpure

/-- **The weight decomposition of a pure object is a monodromy grading.** Let `N` be nilpotent and
lower the weights of `φ` by two. Then `φ` is pure of weight `w` on the graded pieces of the
monodromy filtration of `N` exactly when the weight parts of `φ` form a monodromy grading of `N`
centred at `w`: they span `V`, and `N ^ j` maps the part of weight `w + j` isomorphically onto the
part of weight `w - j`. This is the eigenweight form of weight–monodromy purity. -/
theorem isGradedPure_monodromyFiltration_iff_isMonodromyGrading {N : End K V} (hN : IsNilpotent N)
    (hmap : ∀ k, (weightPart q k φ).map N ≤ weightPart q (k - 2) φ) :
    IsGradedPure q w N.monodromyFiltration φ ↔
      N.IsMonodromyGrading w fun k ↦ weightPart q k φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isGradedPure_monodromyFiltration_of_iSup_eq_top
    h.isInternal.submodule_iSup_eq_top hmap h.le_map_pow h.disjoint_ker_pow
      (fun _ ↦ weightPart_le_comap) fun _ ↦ isPure_restrict_weightPart⟩
  obtain ⟨d, hd⟩ := hN
  have hd' : N ^ (d + 1) = 0 := pow_eq_zero_of_le (Nat.le_succ d) hd
  have htop := N.monodromyFiltration_eq_top_of_le hd' le_rfl
  have hM := h.eq_biSup_weightPart N.monodromyFiltration_mono
    (N.monodromyFiltration_eq_bot_of_le hd' le_rfl) htop
  have hle (j : ℤ) : weightPart q (w + j) φ ≤ N.monodromyFiltration j :=
    (hM j).symm ▸ le_iSup₂ (f := fun k (_ : k ≤ w + j) ↦ weightPart q k φ) _ le_rfl
  -- The part of weight `w + j` meets the lower steps of the filtration trivially.
  have hdisj {i j : ℤ} (hij : i < j) :
      Disjoint (weightPart q (w + j) φ) (N.monodromyFiltration i) := by
    rw [hM i]
    exact iSupIndep_weightPart.disjoint_biSup (y := Set.Iic (w + i)) (by simpa using hij)
  refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_weightPart
    (eq_top_iff.2 (htop.ge.trans ((hM d).le.trans (iSup₂_le_iSup _ _)))), hmap, fun j y hy ↦ ?_,
    fun j ↦ Submodule.disjoint_def.2 fun x hx hNx ↦ ?_⟩
  · -- Lift `y` through `N ^ j : gr_j → gr_{-j}` and correct the lift by its lower-weight part.
    have hy' : y ∈ N.monodromyFiltration (-j) := hle (-j) hy
    rw [← N.map_pow_monodromyFiltration_sup] at hy'
    obtain ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hy'
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 (h.le_sup_weightPart j hx)
    have hNx₂ : (N ^ j) x₂ ∈ weightPart q (w - j) φ := by
      have := Module.End.map_pow_le_of_map_le hmap j _ (Submodule.mem_map_of_mem hx₂)
      rwa [show w + j - 2 * (j : ℤ) = w - j by ring] at this
    have hNx₁ : (N ^ j) x₁ ∈ N.monodromyFiltration (-j - 1) := by
      have := N.map_pow_monodromyFiltration_le j _ (Submodule.mem_map_of_mem hx₁)
      rwa [show (j : ℤ) - 1 - 2 * (j : ℤ) = -j - 1 by ring] at this
    refine ⟨x₂, hx₂, ?_⟩
    have h0 := Submodule.disjoint_def.1 (hdisj (i := -j - 1) (j := -j) (by omega)) _
      (sub_mem hy hNx₂) (by
        rw [map_add, show (N ^ j) x₁ + (N ^ j) x₂ + z - (N ^ j) x₂ = (N ^ j) x₁ + z by abel]
        exact add_mem hNx₁ hz)
    exact (sub_eq_zero.1 h0).symm
  · have hx' : x ∈ N.monodromyFiltration (j - 1) := by
      rw [← N.comap_pow_monodromyFiltration, Submodule.mem_comap, LinearMap.mem_ker.1 hNx]
      exact zero_mem _
    exact Submodule.disjoint_def.1 (hdisj (by omega)) x hx hx'

end Grading

end TauCeti
