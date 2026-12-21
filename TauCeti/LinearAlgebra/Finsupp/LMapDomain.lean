/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Data.Finsupp.NeLocus
import Mathlib.Order.Preorder.Finite

/-!
# Linear maps induced by index maps on finitely supported functions

An index map `s : α → β` induces `Finsupp.lmapDomain M R s : (α →₀ M) →ₗ[R] (β →₀ M)`, sending the
coefficient at `a` to `s a` (summed on fibres). This file records that the powers of the
endomorphism `Finsupp.lmapDomain M R f` induced by `f : α → α` are induced by the iterates of
`f`, together with injectivity results over a commutative semiring `R`. Over a ring,
subtracting a transposition of the coordinates gives a multiple of the corresponding basis
difference. For coefficients in an additive group, the kernel of `Finsupp.lmapDomain M R f` is
spanned by the differences of basis vectors whose indices `f` identifies.

* For an injective inflationary shift `s : α → α` (`∀ a, a ≤ s a`) and `a + b = 1`, the
  combination `a • id + b • lmapDomain M R s` is injective when `M` is additively cancellative.
* For injections `s₀, s₁` with disjoint ranges, `a • (lmapDomain N R s₀).comp f₀ +
  b • (lmapDomain N R s₁).comp f₁` is injective if and only if `v ↦ (f₀ (a • v), f₁ (b • v))` is.
  In particular it is injective when `f₀, f₁` are injective and `a + b = 1`.

Translation along addition in an additive commutative index group is bundled as
`Finsupp.translateDomain`, with its coefficient, composition and inverse formulas.

## Main results

* `Finsupp.lmapDomain_pow`: `lmapDomain M R f ^ n = lmapDomain M R f^[n]`.
* `Finsupp.smul_id_add_smul_lmapDomain_injective`.
* `Finsupp.ker_lmapDomain`: the kernel of `lmapDomain M R f` is spanned by the differences
  `single a m - single b m` with `f a = f b`.
* `Finsupp.smul_lmapDomain_comp_add_smul_lmapDomain_comp_injective_iff` and its corollary
  `Finsupp.smul_lmapDomain_comp_add_smul_lmapDomain_comp_injective`.
-/

public section

namespace Finsupp

/-- The powers of the linear map induced by an endofunction of the index type are induced by its
iterates. -/
theorem lmapDomain_pow {R M α : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (f : α → α)
    (n : ℕ) : lmapDomain M R f ^ n = lmapDomain M R f^[n] := by
  induction n with
  | zero => rw [pow_zero, Function.iterate_zero, lmapDomain_id, Module.End.one_eq_id]
  | succ n ih => rw [pow_succ, ih, Function.iterate_succ, lmapDomain_comp, Module.End.mul_eq_comp]

/-- Over a commutative semiring `R`, if `a + b = 1`, then `a • id + b • lmapDomain M R s` is
injective on `α →₀ M` for any additively cancellative `M` and any injective inflationary shift
`s : α → α` (`∀ x, x ≤ s x`) on a partial order `α`. -/
theorem smul_id_add_smul_lmapDomain_injective
    {α R M : Type*} [PartialOrder α] [CommSemiring R] [AddCancelCommMonoid M] [Module R M]
    {s : α → α} (hs : Function.Injective s) (hle : ∀ x, x ≤ s x) {a b : R} (hab : a + b = 1) :
    Function.Injective
      (a • (LinearMap.id : (α →₀ M) →ₗ[R] (α →₀ M)) + b • lmapDomain M R s) := by
  classical
  intro v w hvw
  -- Strong induction on the number of points where `v` and `w` differ: `b • v` and `b • w` have
  -- the same image too, and differ at fewer points, so `b • v = b • w`, and then `a • v = a • w`.
  induction hn : (v.neLocus w).card using Nat.strong_induction_on generalizing v w with | _ n ih
  rcases (v.neLocus w).eq_empty_or_nonempty with h | h
  · exact neLocus_eq_empty.1 h
  obtain ⟨m, hm⟩ := (v.neLocus w).exists_maximal h
  -- The point `m` is not fixed by `s`: at a fixed point the map returns the coefficient itself, so
  -- `v` and `w` would agree at `m`.
  have h_lt : m < s m := by
    refine (hle m).lt_of_ne fun h_eq ↦ mem_neLocus.1 hm.prop ?_
    have hfix (u : α →₀ M) :
        (a • (LinearMap.id : (α →₀ M) →ₗ[R] (α →₀ M)) + b • lmapDomain M R s) u m = u m := by
      have hmap : mapDomain s u m = u m :=
        (congrArg (mapDomain s u) h_eq).trans (mapDomain_apply_of_injective hs u m)
      simp [hmap, ← add_smul, hab]
    simpa only [hfix] using congrArg (· m) hvw
  -- By maximality of `m`, `v` and `w` agree at `s m`, so evaluating at `s m` gives
  -- `b • v m = b • w m`.
  have hsm : v (s m) = w (s m) := by
    by_contra hne
    exact h_lt.ne (hm.eq_of_le (mem_neLocus.2 hne) h_lt.le)
  have hbm : b • v m = b • w m := by
    have h' := congrArg (· (s m)) hvw
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, lmapDomain_apply,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      mapDomain_apply_of_injective hs, hsm] at h'
    exact add_left_cancel h'
  have hsub : (b • v).neLocus (b • w) ⊂ v.neLocus w :=
    (Finset.ssubset_iff_of_subset fun x hx ↦
      mem_neLocus.2 fun h ↦ mem_neLocus.1 hx (by simp [h])).2
      ⟨m, hm.prop, by simpa [mem_neLocus] using hbm⟩
  have hbvw : b • v = b • w :=
    ih ((b • v).neLocus (b • w)).card (hn ▸ Finset.card_lt_card hsub)
      (by rw [map_smul, map_smul, hvw]) rfl
  have hav : a • v = a • w := by
    have h' : a • v + mapDomain s (b • v) = a • w + mapDomain s (b • w) := by
      simpa [mapDomain_smul] using hvw
    rw [hbvw] at h'
    exact add_right_cancel h'
  rw [← one_smul R v, ← one_smul R w, ← hab, add_smul, add_smul, hav, hbvw]

/-- Over a commutative semiring `R`, if `s₀, s₁` are injective with disjoint ranges, then
`a • (lmapDomain N R s₀).comp f₀ + b • (lmapDomain N R s₁).comp f₁` is injective if and only if
`v ↦ (f₀ (a • v), f₁ (b • v))` is injective. -/
theorem smul_lmapDomain_comp_add_smul_lmapDomain_comp_injective_iff
    {α₀ α₁ β R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {s₀ : α₀ → β} {s₁ : α₁ → β}
    (hs₀ : Function.Injective s₀) (hs₁ : Function.Injective s₁)
    (hdisj : Disjoint (Set.range s₀) (Set.range s₁)) {f₀ : M →ₗ[R] (α₀ →₀ N)}
    {f₁ : M →ₗ[R] (α₁ →₀ N)} {a b : R} :
    Function.Injective (a • (lmapDomain N R s₀).comp f₀ + b • (lmapDomain N R s₁).comp f₁) ↔
      Function.Injective fun v : M ↦ (f₀ (a • v), f₁ (b • v)) := by
  -- The map factors through `v ↦ (f₀ (a • v), f₁ (b • v))`, followed by gluing the two blocks into
  -- a function on `α₀ ⊕ α₁` and mapping along the injection `Sum.elim s₀ s₁`.
  have hinj : Function.Injective
      (mapDomain (M := N) (Sum.elim s₀ s₁) ∘ sumFinsuppEquivProdFinsupp.symm) :=
    (mapDomain_injective (hs₀.sumElim hs₁ fun x y h ↦
      Set.disjoint_left.1 hdisj ⟨x, rfl⟩ ⟨y, h.symm⟩)).comp
      sumFinsuppEquivProdFinsupp.symm.injective
  have hfac : ⇑(a • (lmapDomain N R s₀).comp f₀ + b • (lmapDomain N R s₁).comp f₁) =
      (mapDomain (Sum.elim s₀ s₁) ∘ sumFinsuppEquivProdFinsupp.symm) ∘
        fun v : M ↦ (f₀ (a • v), f₁ (b • v)) := by
    ext v : 1
    simp [sumElim_eq_add, mapDomain_add, ← mapDomain_comp, mapDomain_smul]
  rw [hfac, hinj.of_comp_iff]

/-- Over a commutative semiring `R`, if `a + b = 1`, then
`a • (lmapDomain N R s₀).comp f₀ + b • (lmapDomain N R s₁).comp f₁` is injective whenever `f₀, f₁`
are injective and `s₀, s₁` are injective with disjoint ranges. -/
theorem smul_lmapDomain_comp_add_smul_lmapDomain_comp_injective
    {α₀ α₁ β R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {s₀ : α₀ → β} {s₁ : α₁ → β}
    (hs₀ : Function.Injective s₀) (hs₁ : Function.Injective s₁)
    (hdisj : Disjoint (Set.range s₀) (Set.range s₁)) {f₀ : M →ₗ[R] (α₀ →₀ N)}
    {f₁ : M →ₗ[R] (α₁ →₀ N)} (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    {a b : R} (hab : a + b = 1) :
    Function.Injective
      (a • (lmapDomain N R s₀).comp f₀ + b • (lmapDomain N R s₁).comp f₁) :=
  (smul_lmapDomain_comp_add_smul_lmapDomain_comp_injective_iff hs₀ hs₁ hdisj).2 fun v w h ↦ by
    rw [← one_smul R v, ← one_smul R w, ← hab, add_smul, add_smul,
      hf₀ (congrArg Prod.fst h), hf₁ (congrArg Prod.snd h)]

/-- Subtracting the transposition of two coordinates gives a multiple of the corresponding
basis difference. -/
theorem sub_lmapDomain_swap_mem_span {R σ : Type*} [Ring R] [DecidableEq σ]
    (m : σ →₀ R) (i j : σ) :
    m - lmapDomain R R (Equiv.swap i j) m ∈
      R ∙ (Finsupp.basisSingleOne (R := R) i - Finsupp.basisSingleOne (R := R) j) := by
  by_cases h : i = j
  · subst j
    simp
  refine Submodule.mem_span_singleton.2 ⟨m i - m j, ?_⟩
  ext l
  rcases eq_or_ne l i with rfl | hi
  · simp [lmapDomain_apply, mapDomain_equiv_apply, h]
  rcases eq_or_ne l j with rfl | hj
  · simp [lmapDomain_apply, mapDomain_equiv_apply, Ne.symm h]
  · simp [lmapDomain_apply, mapDomain_equiv_apply, hi, hj,
      Equiv.swap_apply_of_ne_of_ne]

/-- **The kernel of a relabelling.** For coefficients in an additive group `M`, the kernel of the
linear map induced by an index map `f : α → β` is spanned by the differences
`single a m - single b m` of two basis vectors with the same coefficient whose indices `f`
identifies. -/
theorem ker_lmapDomain {α β R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    (f : α → β) :
    LinearMap.ker (lmapDomain M R f) =
      Submodule.span R {c | ∃ (a b : α) (m : M), f a = f b ∧ c = single a m - single b m} := by
  classical
  refine le_antisymm (fun c hc => ?_) (Submodule.span_le.2 ?_)
  · rw [LinearMap.mem_ker, lmapDomain_apply] at hc
    rcases isEmpty_or_nonempty α with hα | hα
    · rw [Subsingleton.elim c 0]
      exact zero_mem _
    -- Relabel `c` along a representative `g a` of the fibre of `f` through each `a`: the result
    -- is the image of `mapDomain f c = 0`, and `c` differs from it by a sum of basis differences.
    let g : α → α := Function.invFun f ∘ f
    have hg (a : α) : f a = f (g a) := (Function.invFun_eq ⟨a, rfl⟩).symm
    have hgc : (c.sum fun a m => single (g a) m) = 0 := by
      -- This sum is `mapDomain g c` by definition, and `g` factors through `f`.
      change mapDomain g c = 0
      rw [mapDomain_comp, hc, mapDomain_zero]
    have hc' : c = c.sum fun a m => single a m - single (g a) m := by
      rw [sum_sub, sum_single, hgc, sub_zero]
    rw [hc']
    exact Submodule.finsuppSum_mem _ _ _ _ fun a _ =>
      Submodule.subset_span ⟨a, g a, c a, hg a, rfl⟩
  · rintro _ ⟨a, b, m, hab, rfl⟩
    simp [mapDomain_sub, hab]

section
variable {R L : Type*} [Semiring R] [AddCommGroup L]

/-- Translation of finitely supported coefficients by `lam` on the index group. -/
noncomputable def translateDomain (lam : L) : (L →₀ R) ≃ₗ[R] (L →₀ R) :=
  Finsupp.mapDomain.linearEquiv R R (Equiv.addRight lam)

/-- Translation is `mapDomain` along addition of `lam` on the right. -/
theorem translateDomain_apply (lam : L) (c : L →₀ R) :
    translateDomain lam c = c.mapDomain (· + lam) := by
  rw [translateDomain, mapDomain.coe_linearEquiv, Equiv.coe_addRight]

/-- Translation evaluates the coefficient at the index translated by `-lam`. -/
@[simp]
theorem translateDomain_apply_apply (lam : L) (c : L →₀ R) (mu : L) :
    translateDomain lam c mu = c (mu - lam) := by
  rw [translateDomain, mapDomain.coe_linearEquiv, mapDomain_equiv_apply]
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, sub_eq_add_neg]

/-- A coefficient concentrated at `mu` translates to a coefficient at `mu + lam`. -/
@[simp]
theorem translateDomain_single (lam mu : L) (r : R) :
    translateDomain lam (Finsupp.single mu r) = Finsupp.single (mu + lam) r := by
  rw [translateDomain_apply, mapDomain_single]

/-- Composition of shifts by `kap` and `lam` is the shift by `kap + lam`. -/
theorem translateDomain_translateDomain (lam kap : L) (c : L →₀ R) :
    translateDomain lam (translateDomain kap c) = translateDomain (kap + lam) c := by
  simp only [translateDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext mu
  exact add_assoc mu kap lam

/-- The zero index shift is the identity linear equivalence. -/
@[simp]
theorem translateDomain_zero_eq_refl :
    translateDomain (R := R) (0 : L) = LinearEquiv.refl R (L →₀ R) := by
  apply LinearEquiv.ext
  intro c
  rw [translateDomain_apply, LinearEquiv.refl_apply]
  rw [show (fun mu : L => mu + 0) = id by
    funext mu
    exact add_zero mu, mapDomain_id]

/-- The shift by `-lam` is inverse to the shift by `lam`. -/
@[simp]
theorem translateDomain_neg_translateDomain (lam : L) (c : L →₀ R) :
    translateDomain (-lam) (translateDomain lam c) = c := by
  rw [translateDomain_translateDomain, add_neg_cancel, translateDomain_zero_eq_refl,
    LinearEquiv.refl_apply]

/-- Bundled index shifts compose in the same order as their action on coefficients. -/
@[simp]
theorem translateDomain_trans (lam kap : L) :
    (translateDomain (R := R) kap).trans (translateDomain lam) = translateDomain (kap + lam) := by
  apply LinearEquiv.ext
  intro c
  exact translateDomain_translateDomain lam kap c

/-- The inverse index shift translates coefficients by the negative index. -/
@[simp]
theorem translateDomain_symm (lam : L) :
    (translateDomain (R := R) lam).symm = translateDomain (-lam) := by
  simp only [translateDomain, mapDomain.linearEquiv_symm, Equiv.addRight_symm]

end

end Finsupp
