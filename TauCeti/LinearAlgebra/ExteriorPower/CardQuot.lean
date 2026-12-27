/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Length
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.Flat.Rank.ModMaximal
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.Quotient.LinearEquiv
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.PruferDomain.Dedekind
import TauCeti.RingTheory.PruferDomain.Projective

/-!
# The index of a top exterior power

Let `R` be a Dedekind domain, `F` a finite projective `R`-module of rank `n` and `N` a submodule
such that `F ⧸ N` is torsion. The top exterior power `⋀[R]^n N` has in `⋀[R]^n F` the same index
as `N` has in `F`, both as a cardinality and as a length. So taking determinants does not change
the index.

The proof enlarges `N` by one element `e` which a maximal ideal `𝔭` maps into `N`. Then both
`N + R e` modulo `N` and the corresponding quotient of top exterior powers are isomorphic to
`R ⧸ 𝔭`.

## Main results

* `Submodule.cardQuot_range_exteriorPower_top_subtype`: the index of the image of `⋀[R]^n N`.
* `Submodule.length_quotient_range_exteriorPower_top_subtype`: the same for lengths.
* `LinearMap.cardQuot_range_exteriorPower_top_of_isTorsion`,
  `LinearMap.length_quotient_range_exteriorPower_top_of_isTorsion`: the same for
  the range of a linear map with torsion cokernel.
-/

public section

open Module TensorProduct exteriorPower
open Ideal (exists_sum_smul_mem_smul_top nonempty_quotient_linearEquiv_map_mkQ
  quotientEquivMapMkQ)

variable {R : Type*} [CommRing R]
variable {E F : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

variable [IsDedekindDomain R]

namespace Submodule

variable [Module.Finite R F] [Module.Projective R F]

/-- If `e ∉ N` and `𝔭 e ⊆ N`, the top exterior power of `N + R e` is not contained in that
of `N`. This is the step of the induction on `N` which shows that the top exterior power
grows when `N` does. The equality of lengths below gives the same for every `e ∉ N`; the maximal
ideal `𝔭` is only needed for the induction. -/
private theorem not_range_le_range {p : Ideal R} [p.IsMaximal] {n : ℕ} (hn : finrank R F = n)
    (N : Submodule R F) (htor : Module.IsTorsion R (F ⧸ N)) (e : F) (he : e ∉ N)
    (hp : ∀ a ∈ p, a • e ∈ N) :
    ¬ LinearMap.range (exteriorPower.map n (N ⊔ span R {e}).subtype) ≤
      LinearMap.range (exteriorPower.map n N.subtype) := by
  set M := N ⊔ span R {e}
  intro hAB
  have hpN : p • (⊤ : Submodule R M) ≤ N.submoduleOf M := by
    rw [smul_le]
    rintro a ha ⟨m, hm⟩ _
    obtain ⟨y, hy, b, rfl⟩ := mem_sup_span_singleton.1 hm
    simp only [mem_submoduleOf, SetLike.val_smul]
    rw [smul_add, smul_comm a b]
    exact add_mem (N.smul_mem _ hy) (N.smul_mem _ (hp a ha))
  have hBp : LinearMap.range (exteriorPower.map n N.subtype) ≤
      p • LinearMap.range (exteriorPower.map n M.subtype) := by
    rw [LinearMap.range_eq_map, ← ιMulti_span, map_span_le]
    rintro _ ⟨x, rfl⟩
    rw [map_apply_ιMulti]
    have hxM i : (x i : F) ∈ M := mem_sup_left (x i).property
    obtain ⟨c, j, hj, hc⟩ := exists_sum_smul_mem_smul_top p
      (hn ▸ M.finrank_le : finrank R M ≤ n) (N.submoduleOf M) hpN
      (mt submoduleOf_eq_top.1 fun h ↦ he (h (mem_sup_right (mem_span_singleton_self e))))
      (fun i ↦ ⟨x i, hxM i⟩) fun i ↦ mem_submoduleOf.2 (x i).property
    have := Submodule.mem_map_of_mem (f := exteriorPower.map n M.subtype)
      (ιMulti_mem_smul_top_of_sum_smul_mem hj hc)
    rwa [map_smul'', ← LinearMap.range_eq_map, map_apply_ιMulti] at this
  obtain ⟨r, hr, h0⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul p _
    (Module.Finite.iff_fg.1 inferInstance) (hAB.trans hBp)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact Ideal.IsMaximal.ne_top ‹p.IsMaximal› (p.eq_top_iff_one.2 (by simpa using hr))
  -- cancelling `r ≠ 0` below needs that `⋀ⁿF` is torsion-free; it is even projective
  have : Module.IsTorsionFree R (⋀[R]^n F) := inferInstance
  have hB : LinearMap.range (exteriorPower.map n N.subtype) = ⊥ := le_bot_iff.1 fun w hw ↦ by
    have hw0 : r • w = 0 := h0 w <|
      range_map_le_range_map (by simp only [range_subtype, M, le_sup_left]) hw
    exact (mem_bot R).2 ((smul_eq_zero.1 hw0).resolve_left hr0)
  -- then `⋀ⁿF` is torsion and torsion-free, hence zero, although its rank is one
  have : Nontrivial (⋀[R]^n F) :=
    nontrivial_of_finrank_eq_succ (n := 0) (by rw [finrank_eq_choose, hn, Nat.choose_self])
  obtain ⟨w, hw⟩ := exists_ne (0 : ⋀[R]^n F)
  have hquot := isTorsion_quotient_range_map_subtype (n := n) htor
  obtain ⟨a, ha⟩ := @hquot (Submodule.Quotient.mk w)
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hB,
    mem_bot] at ha
  exact hw ((smul_eq_zero.1 ha).resolve_left (nonZeroDivisors.ne_zero a.property))

/-- One step: if `e ∉ N` and a maximal ideal `𝔭` maps `e` into `N`, then enlarging `N` by `e`
changes the top exterior power by the same quotient as it changes `N`. This is the step of the
induction on `N` which compares the two quotients. The conditions on `e` and `𝔭` make both
quotients isomorphic to `R ⧸ 𝔭`. -/
private theorem nonempty_quotient_equiv {p : Ideal R} [p.IsMaximal] {n : ℕ} (hn : finrank R F = n)
    (N : Submodule R F) (htor : Module.IsTorsion R (F ⧸ N)) (e : F) (he : e ∉ N)
    (hp : ∀ a ∈ p, a • e ∈ N) :
    Nonempty ((N ⊔ span R {e}).map N.mkQ ≃ₗ[R]
      (LinearMap.range (exteriorPower.map n (N ⊔ span R {e}).subtype)).map
        (LinearMap.range (exteriorPower.map n N.subtype)).mkQ) := by
  have hAB := not_range_le_range hn N htor e he hp
  have hpA := smul_range_map_sup_span_le (n := n) N e hp
  set M := N ⊔ span R {e}
  set A := LinearMap.range (exteriorPower.map n M.subtype)
  set B := LinearMap.range (exteriorPower.map n N.subtype)
  -- `A` has rank at most one, so it is generated by one element `g` modulo `𝔭 A`
  have hA : Module.rank R A ≤ 1 := by
    rw [← finrank_eq_rank]
    exact_mod_cast A.finrank_le.trans_eq (by simp [hn])
  -- the lemma used next needs `A` flat: `A` is torsion-free over a Dedekind domain
  have : Module.Flat R A := inferInstance
  obtain ⟨eA⟩ := nonempty_quotient_linearEquiv_map_mkQ p A B hA hpA hAB
  -- the same for the image of `M` modulo `N`, generated by `e`
  have eM := quotientEquivMapMkQ p M N e (mem_sup_right (mem_span_singleton_self e)) he hp
    fun m hm ↦ by
      obtain ⟨y, hy, b, rfl⟩ := mem_sup_span_singleton.1 hm
      exact ⟨b, by rwa [add_sub_cancel_right]⟩
  exact ⟨eM.symm.trans eA⟩

/-- Index and length of the image of `⋀[R]^n N`. This is the induction on `N` itself; it proves
both equalities at once. -/
private theorem cardQuot_and_length {n : ℕ} (hn : finrank R F = n) (N : Submodule R F)
    (htor : Module.IsTorsion R (F ⧸ N)) :
    (LinearMap.range (exteriorPower.map n N.subtype)).cardQuot = N.cardQuot ∧
      length R (⋀[R]^n F ⧸ LinearMap.range (exteriorPower.map n N.subtype)) =
        length R (F ⧸ N) := by
  induction N using IsNoetherian.induction with
  | hgt N ih =>
    by_cases hN : N = ⊤
    · subst hN
      have : LinearMap.range (exteriorPower.map n (⊤ : Submodule R F).subtype) = ⊤ :=
        LinearMap.range_eq_top.2 <| map_surjective fun y ↦ ⟨⟨y, mem_top⟩, rfl⟩
      rw [this, cardQuot_top, cardQuot_top, length_eq_zero, length_eq_zero]
      exact ⟨rfl, rfl⟩
    obtain ⟨p, _, e, he, hp⟩ := exists_isMaximal_notMem_forall_smul_mem_of_isTorsion hN htor
    have hlt : N < N ⊔ span R {e} :=
      left_lt_sup.2 (mt (span_singleton_le_iff_mem e N).1 he)
    have htor' : Module.IsTorsion R (F ⧸ N ⊔ span R {e}) :=
      Module.IsTorsion.of_surjective htor (factor_surjective (le_sup_left : N ≤ N ⊔ span R {e}))
    obtain ⟨hcard, hlength⟩ := ih _ hlt htor'
    obtain ⟨φ⟩ := nonempty_quotient_equiv hn N htor e he hp
    set A := LinearMap.range (exteriorPower.map n (N ⊔ span R {e}).subtype)
    set B := LinearMap.range (exteriorPower.map n N.subtype)
    have hBA : B ≤ A := range_map_le_range_map (by simp only [range_subtype, le_sup_left])
    -- index and length are both multiplicative along `B ≤ A` and along `N ≤ N + R e`
    have hBcard : B.cardQuot = Nat.card (A.map B.mkQ) * A.cardQuot := by
      simpa only [cardQuot_apply] using (card_quotient_mul_card_quotient A B hBA).symm
    have hNcard :
        N.cardQuot = Nat.card ((N ⊔ span R {e}).map N.mkQ) * (N ⊔ span R {e}).cardQuot := by
      simpa only [cardQuot_apply] using (card_quotient_mul_card_quotient _ _ hlt.le).symm
    have hBlength : length R (⋀[R]^n F ⧸ B) =
        length R (A.map B.mkQ) + length R (⋀[R]^n F ⧸ A) := by
      rw [TauCeti.length_quotient_eq_length_map_add_length_quotient_sup A B, sup_eq_right.2 hBA]
    have hNlength : length R (F ⧸ N) =
        length R ((N ⊔ span R {e}).map N.mkQ) + length R (F ⧸ N ⊔ span R {e}) := by
      rw [TauCeti.length_quotient_eq_length_map_add_length_quotient_sup (N ⊔ span R {e}) N,
        sup_eq_right.2 hlt.le]
    exact ⟨by rw [hBcard, hNcard, hcard, Nat.card_congr φ.toEquiv],
      by rw [hBlength, hNlength, hlength, φ.length_eq]⟩

/-- Over a Dedekind domain, let `F` be a finite projective module of rank `n` and `N` a submodule
with torsion quotient. The image of `⋀[R]^n N` in `⋀[R]^n F` has the same index as `N` in `F`. -/
theorem cardQuot_range_exteriorPower_top_subtype {n : ℕ} (hn : finrank R F = n)
    (N : Submodule R F) (htor : Module.IsTorsion R (F ⧸ N)) :
    (LinearMap.range (exteriorPower.map n N.subtype)).cardQuot = N.cardQuot :=
  (cardQuot_and_length hn N htor).1

/-- Over a Dedekind domain, let `F` be a finite projective module of rank `n` and `N` a submodule
with torsion quotient. The quotient of `⋀[R]^n F` by the image of `⋀[R]^n N` has the same length
as `F ⧸ N`. -/
theorem length_quotient_range_exteriorPower_top_subtype {n : ℕ} (hn : finrank R F = n)
    (N : Submodule R F) (htor : Module.IsTorsion R (F ⧸ N)) :
    length R (⋀[R]^n F ⧸ LinearMap.range (exteriorPower.map n N.subtype)) = length R (F ⧸ N) :=
  (cardQuot_and_length hn N htor).2

end Submodule

namespace LinearMap

variable [Module.Finite R F] [Module.Projective R F]

/-- Over a Dedekind domain, let `f` be a linear map with torsion cokernel into a finite
projective module of rank `n`. Then `⋀[R]^n f` has the same index as `f`. -/
theorem cardQuot_range_exteriorPower_top_of_isTorsion {n : ℕ} (hn : finrank R F = n) (f : E →ₗ[R] F)
    (htor : Module.IsTorsion R (F ⧸ range f)) :
    (range (exteriorPower.map n f)).cardQuot = (range f).cardQuot := by
  rw [range_map_eq_range_map_subtype, Submodule.cardQuot_range_exteriorPower_top_subtype hn _ htor]

/-- Over a Dedekind domain, let `f` be a linear map with torsion cokernel into a finite
projective module of rank `n`. Then the cokernels of `⋀[R]^n f` and `f` have the same length. -/
theorem length_quotient_range_exteriorPower_top_of_isTorsion {n : ℕ} (hn : finrank R F = n)
    (f : E →ₗ[R] F) (htor : Module.IsTorsion R (F ⧸ range f)) :
    length R (⋀[R]^n F ⧸ range (exteriorPower.map n f)) = length R (F ⧸ range f) := by
  rw [range_map_eq_range_map_subtype,
    Submodule.length_quotient_range_exteriorPower_top_subtype hn _ htor]

end LinearMap
