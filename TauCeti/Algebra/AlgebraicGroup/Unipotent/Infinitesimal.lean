/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Augmentation
import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Primitive
import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Unipotent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Augmentation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Nilpotent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Order
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CartierDual
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Injective
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ShortExact
import TauCeti.Algebra.Bialgebra.Primitive
import TauCeti.Algebra.CharP.Bialgebra
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.RingTheory.Idempotents.Connected.Artinian
import TauCeti.RingTheory.Ideal.Radical

/-!
# Infinitesimal unipotent groups are successive extensions of `αₚ`

Let `k` be a field of characteristic `p`. An affine group `G` over `k` is a successive extension of
copies of the Frobenius kernel `αₚ` of `𝔾ₐ` exactly when it is unipotent and infinitesimal. For
finite commutative `G` this says that `G` and its Cartier dual are both connected. The field `k` is
arbitrary, and neither commutativity of `G` nor that `p` kills `G` is needed. Finiteness is a
consequence: an infinitesimal unipotent group is finite, of order a power of `p`.

Here `G` is given by its coordinate Hopf algebra `H`. It is infinitesimal when the augmentation
ideal of `H` is nilpotent, and a chain of closed subgroups is a sequence of Hopf ideals
`I 0 ≤ I 1 ≤ ⋯` of `H`.

## The proof

If `G` is unipotent and not trivial, then `H` has a nonzero primitive element `x`. If `G` is also
infinitesimal, then `x` is nilpotent, and the last nonzero power `x ^ p ^ n` is a primitive element
`y` with `y ^ p = 0`. It gives a short exact sequence `1 → V(y) → G → αₚ → 1`
(`Bialgebra.IsPrimitiveElem.isShortExact_alphaPBialgHom`). The closed subgroup `V(y)` is again
unipotent and infinitesimal, so the argument can be repeated. It stops because the order of
nilpotency of the augmentation ideal drops from `G` to `V(y)`: if `z` is killed by `y`, then `z` is
a multiple of `y` (`Bialgebra.IsPrimitiveElem.pow_mul_eq_zero_iff_pow_sub_dvd`), so it vanishes on
`V(y)`. Conversely, `αₚ` is unipotent and infinitesimal, and both properties pass to extensions.

## Main declarations

* `TauCeti.HopfIdeal.IsAlphaPFiltration`: chains of closed subgroups with successive quotients
  `αₚ`.
* `TauCeti.unipotentCommHopfAlgProperty.exists_isPrimitiveElem_pow_eq_zero`: the coordinate algebra
  of a nontrivial unipotent group has a nonzero primitive element `x` with `x ^ p = 0` if its
  augmentation ideal is nil, as for an infinitesimal group.
* `TauCeti.unipotentCommHopfAlgProperty.exists_isAlphaPFiltration`: infinitesimal unipotent groups
  have an `αₚ`-filtration.
* `TauCeti.HopfIdeal.IsAlphaPFiltration.finrank_eq`: a group with an `αₚ`-filtration of length `r`
  has order `p ^ r`.
* `TauCeti.exists_isAlphaPFiltration_iff`: a group has an `αₚ`-filtration exactly when it is
  infinitesimal and unipotent.
* `TauCeti.exists_isAlphaPFiltration_iff_connectedSpace`: a finite commutative group has an
  `αₚ`-filtration exactly when it and its Cartier dual are connected.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé XVII, Proposition 4.2.1. There
  the filtration of an infinitesimal unipotent group is moreover central.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 14.
* K. Česnavičius, *Purity for the Brauer group*, Appendix A.
-/

public section

open CategoryTheory
open _root_.CommHopfAlgCat

namespace TauCeti

universe u

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

namespace HopfIdeal

variable {H : _root_.CommHopfAlgCat.{u} k}

/-- A sequence `I` of Hopf ideals of the coordinate algebra `H` of an affine group `G` over a field
of characteristic `p` is an **`αₚ`-filtration of length `r`** if it cuts out a chain of closed
subgroups `G = V(I 0) ⊇ V(I 1) ⊇ ⋯ ⊇ V(I r) = 1`, each normal in the previous one with quotient
`αₚ`: there are short exact sequences `1 → V(I (m + 1)) → V(I m) → αₚ → 1` for `m < r`. -/
structure IsAlphaPFiltration (I : ℕ → HopfIdeal k H) (r : ℕ) : Prop where
  /-- The subgroups decrease. -/
  monotone : Monotone I
  /-- The chain starts at the whole group. -/
  zero_eq_bot : I 0 = ⊥
  /-- The chain ends at the trivial subgroup. -/
  eq_augmentation : I r = augmentation k H
  /-- The successive quotients are `αₚ`. -/
  exists_isShortExact : ∀ m < r, ∃ q : .of k (AlphaP.CoordinateRing (R := k) p) ⟶ quotient H (I m),
    CommHopfAlgCat.IsShortExact q (quotientMapOfLe H (monotone m.le_succ))

end HopfIdeal

section Existence

omit [Fact p.Prime] in
/-- **A nontrivial unipotent group with nil augmentation ideal has a nonzero primitive element with
vanishing `p`-th power.** Here `H` is the coordinate algebra of a unipotent group over a field of
characteristic `p`, every element of the augmentation ideal of `H` is nilpotent, and `H` is not just
the scalars. By `Bialgebra.IsPrimitiveElem.isShortExact_alphaPBialgHom` such an element gives an
epimorphism onto `αₚ`. -/
theorem unipotentCommHopfAlgProperty.exists_isPrimitiveElem_pow_eq_zero {H : Type u} [CommRing H]
    [HopfAlgebra k H] (hH : unipotentCommHopfAlgProperty k (.of k H))
    (hnil : (HopfIdeal.augmentation k H).toIdeal ≤ nilradical H)
    (h : ¬Function.Surjective (algebraMap k H)) :
    ∃ x : H, Bialgebra.IsPrimitiveElem k x ∧ x ≠ 0 ∧ x ^ p = 0 := by
  obtain ⟨x, hx, hx0⟩ := hH.exists_isPrimitiveElem_ne_zero h
  have hxnil : IsNilpotent x := hnil (HopfIdeal.mem_toIdeal.mpr
    ((HopfIdeal.mem_augmentation k H).mpr hx.counit_eq_zero))
  -- The order of nilpotency of `x` is positive and vanishes in `k`, so `p` is not zero.
  have : Nontrivial H := ⟨x, 0, hx0⟩
  have hp : p.Prime := CharP.char_prime_of_ne_zero k <| by
    rintro rfl
    exact (pos_nilpotencyClass_iff.mpr hxnil).ne'
      (Nat.zero_dvd.mp ((CharP.cast_eq_zero_iff k 0 _).mp (hx.natCast_nilpotencyClass_eq_zero hx0)))
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar H p := expChar_of_bialgebra k p
  have hfrob (n : ℕ) : frobenius H p ^ n • x = x ^ p ^ n := by
    rw [RingHom.smul_def, RingHom.coe_pow, iterate_frobenius]
  -- Take the last nonzero `p ^ n`-th power of `x`.
  obtain ⟨n, hn0, hn⟩ := exists_pow_smul_ne_zero_and_smul_eq_zero (x := frobenius H p) hx0 <| by
    obtain ⟨n, hxn⟩ := hxnil
    exact ⟨n, (hfrob n).trans (pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le hxn)⟩
  rw [hfrob] at hn0
  rw [hfrob, RingHom.smul_def, frobenius_def] at hn
  exact ⟨x ^ p ^ n, hx.pow_expChar_pow p n, hn0, hn⟩

variable {H : _root_.CommHopfAlgCat.{u} k}

/-- The inductive step: a nontrivial closed subgroup `V(I)` of an infinitesimal unipotent group
contains a closed subgroup `V(J)`, normal in `V(I)`, with quotient `αₚ`, and the order of nilpotency
of the augmentation ideal drops from `V(I)` to `V(J)`. -/
private theorem exists_isShortExact_quotientMapOfLe (hH : unipotentCommHopfAlgProperty k H)
    (hnil : IsNilpotent (HopfIdeal.augmentation k H).toIdeal) {I : HopfIdeal k H}
    (hI : I ≠ HopfIdeal.augmentation k H) :
    ∃ (J : HopfIdeal k H) (hIJ : I ≤ J)
      (q : .of k (AlphaP.CoordinateRing (R := k) p) ⟶ quotient H I),
      CommHopfAlgCat.IsShortExact q (quotientMapOfLe H hIJ) ∧
        ∀ n, (HopfIdeal.augmentation k H).toIdeal ^ (n + 1) ≤ I.toIdeal →
          (HopfIdeal.augmentation k H).toIdeal ^ n ≤ J.toIdeal := by
  have hK : unipotentCommHopfAlgProperty k (quotient H I) :=
    hH.of_surjective (mkQuotient H I).hom (mkQuotient_surjective H I)
  obtain ⟨x, hx, hx0, hxp⟩ := hK.exists_isPrimitiveElem_pow_eq_zero p
    (Ideal.le_nilradical_of_isNilpotent <|
      (mkQuotient H I).isNilpotent_augmentation_of_surjective (mkQuotient_surjective H I) hnil)
    fun hsurj ↦ hI <| (HopfIdeal.augmentation_quotient_eq_bot_iff I).mp <|
      HopfIdeal.augmentation_eq_bot_iff_algebraMap_surjective.mpr hsurj
  -- Take for `J` the inverse image of the Hopf ideal `(x)` of `H ⧸ I`.
  have hIJ : I ≤ (HopfIdeal.ofPrimitive hx).comapOfSurjective (mkQuotient H I).hom
      (mkQuotient_surjective H I) :=
    CommHopfAlgCat.le_comapOfSurjective_mkQuotient ..
  have h := hx.isShortExact_alphaPBialgHom hxp hx0
  refine ⟨_, hIJ, _, ⟨h.faithfullyFlat, quotientMapOfLe_surjective H hIJ, ?_⟩, fun n hn y hy ↦ ?_⟩
  · rw [← h.ker_eq, mkQuotient_ker, quotientMapOfLe_ker, HopfIdeal.map_comapOfSurjective]
  · -- If `y` is in the `n`-th power, then `x` kills the class of `y`, which is thus in `(x)`.
    obtain ⟨z, rfl⟩ := mkQuotient_surjective H I x
    have hz : z ∈ (HopfIdeal.augmentation k H).toIdeal := by
      rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_augmentation,
        ← CoalgHomClass.counit_comp_apply (mkQuotient H I).hom, hx.counit_eq_zero]
    have hzy : (mkQuotient H I).hom z * (mkQuotient H I).hom y = 0 := by
      rw [← map_mul, mkQuotient_eq_zero_iff]
      exact hn (pow_succ' (HopfIdeal.augmentation k H).toIdeal n ▸ Ideal.mul_mem_mul hz hy)
    rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_ofPrimitive,
      Ideal.mem_span_singleton]
    exact (dvd_pow_self _ (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)).trans
      ((hx.pow_mul_eq_zero_iff_pow_sub_dvd (i := 1) hxp hx0).mp (by rwa [pow_one]))

/-- The filtration below a closed subgroup `V(I)` of an infinitesimal unipotent group, by induction
on a bound `n` for the order of nilpotency of the augmentation ideal of `V(I)`. -/
private theorem exists_chain (hH : unipotentCommHopfAlgProperty k H)
    (hnil : IsNilpotent (HopfIdeal.augmentation k H).toIdeal) (n : ℕ) (I : HopfIdeal k H)
    (hn : (HopfIdeal.augmentation k H).toIdeal ^ n ≤ I.toIdeal) :
    ∃ (r : ℕ) (J : ℕ → HopfIdeal k H) (hJ : Monotone J), J 0 = I ∧
      J r = HopfIdeal.augmentation k H ∧
      ∀ m < r, ∃ q : .of k (AlphaP.CoordinateRing (R := k) p) ⟶ quotient H (J m),
        CommHopfAlgCat.IsShortExact q (quotientMapOfLe H (hJ m.le_succ)) := by
  induction n generalizing I with
  | zero =>
    have hI : HopfIdeal.augmentation k H ≤ I := fun x _ ↦ hn (by simp)
    exact ⟨0, fun _ ↦ I, monotone_const, rfl, I.le_augmentation.antisymm hI, by simp⟩
  | succ n ih =>
    by_cases hI : I = HopfIdeal.augmentation k H
    · exact ⟨0, fun _ ↦ I, monotone_const, rfl, hI, by simp⟩
    obtain ⟨J, hIJ, q, hq, hJ⟩ := exists_isShortExact_quotientMapOfLe p hH hnil hI
    obtain ⟨r, K, hK, hK0, hKr, hstep⟩ := ih J (hJ n hn)
    refine ⟨r + 1, fun n ↦ n.casesOn I K, monotone_nat_of_le_succ ?_, rfl, hKr, ?_⟩
    · rintro (_ | n)
      · exact hIJ.trans_eq hK0.symm
      · exact hK n.le_succ
    · rintro (_ | m) hm
      · subst hK0
        exact ⟨q, hq⟩
      · exact hstep m (by omega)

/-- **Infinitesimal unipotent groups are successive extensions of `αₚ`.** Let `H` be the coordinate
algebra of a unipotent group `G` over a field of characteristic `p`, with nilpotent augmentation
ideal. Then `G` has a filtration by closed subgroups, each normal in the previous one, with
successive quotients `αₚ`. In particular `G` is finite
(`TauCeti.HopfIdeal.IsAlphaPFiltration.moduleFinite`). -/
theorem unipotentCommHopfAlgProperty.exists_isAlphaPFiltration
    (hH : unipotentCommHopfAlgProperty k H)
    (hnil : IsNilpotent (HopfIdeal.augmentation k H).toIdeal) :
    ∃ (I : ℕ → HopfIdeal k H) (r : ℕ), HopfIdeal.IsAlphaPFiltration p I r := by
  obtain ⟨n, hn⟩ := hnil
  obtain ⟨r, I, hI, h0, hr, hstep⟩ := exists_chain p hH ⟨n, hn⟩ n ⊥ (hn.le.trans bot_le)
  exact ⟨I, r, hI, h0, hr, hstep⟩

end Existence

namespace HopfIdeal.IsAlphaPFiltration

variable {p} {H : _root_.CommHopfAlgCat.{u} k} {I : ℕ → HopfIdeal k H} {r : ℕ}

/-- From step `r` on, the subgroups of an `αₚ`-filtration of length `r` are trivial. -/
theorem eq_augmentation_of_le (h : IsAlphaPFiltration p I r) {m : ℕ} (hm : r ≤ m) :
    I m = augmentation k H :=
  (I m).le_augmentation.antisymm (h.eq_augmentation.symm.trans_le (h.monotone hm))

/-- The subgroup `V(I m)` in an `αₚ`-filtration of length `r` has order `p ^ (r - m)`, which is `1`
for `r ≤ m`. -/
theorem finrank_quotient (h : IsAlphaPFiltration p I r) (m : ℕ) :
    Module.finrank k (H ⧸ (I m).toIdeal) = p ^ (r - m) := by
  obtain hm | hm := le_total r m
  · rw [h.eq_augmentation_of_le hm, Nat.sub_eq_zero_of_le hm, pow_zero]
    exact finrank_quotient_augmentation H
  induction hm using Nat.decreasingInduction with
  | self =>
    rw [h.eq_augmentation, Nat.sub_self, pow_zero]
    exact finrank_quotient_augmentation H
  | of_succ m hm ih =>
    obtain ⟨q, hq⟩ := h.exists_isShortExact m hm
    rw [← hq.finrank_mul_finrank, AlphaP.finrank_coordinateRing, ih, ← pow_succ']
    congr 1
    omega

/-- **The order of an iterated extension of `αₚ`.** A group with an `αₚ`-filtration of length `r`
has order `p ^ r`. -/
theorem finrank_eq (h : IsAlphaPFiltration p I r) : Module.finrank k H = p ^ r := by
  have h0 := h.finrank_quotient 0
  rw [h.zero_eq_bot, Nat.sub_zero] at h0
  rw [← h0]
  exact (ofIso (quotientBotIso H)).toAlgEquiv.toLinearEquiv.finrank_eq.symm

/-- The subgroups of an `αₚ`-filtration are unipotent. -/
private theorem unipotent_quotient (h : IsAlphaPFiltration p I r) {m : ℕ} (hm : m ≤ r) :
    unipotentCommHopfAlgProperty k (quotient H (I m)) := by
  induction hm using Nat.decreasingInduction with
  | self =>
    -- The coordinate algebra of the trivial group is a quotient of that of `αₚ`.
    have hsurj := augmentation_eq_bot_iff_algebraMap_surjective.mp
      ((augmentation_quotient_eq_bot_iff (I r)).mpr h.eq_augmentation)
    exact (AlphaP.unipotentCommHopfAlgProperty_coordinateRing p k).of_surjective
      ((Bialgebra.unitBialgHom k (quotient H (I r))).comp (Bialgebra.counitBialgHom k _))
      fun x ↦ ((hsurj.comp Bialgebra.counit_surjective) x).imp fun c hc ↦ by simpa using hc
  | of_succ m hm ih =>
    obtain ⟨q, hq⟩ := h.exists_isShortExact m hm
    exact .of_isShortExact hq (AlphaP.unipotentCommHopfAlgProperty_coordinateRing p k) ih

/-- The subgroups of an `αₚ`-filtration are infinitesimal. -/
private theorem isNilpotent_augmentation_quotient (h : IsAlphaPFiltration p I r) {m : ℕ}
    (hm : m ≤ r) : IsNilpotent (HopfIdeal.augmentation k (quotient H (I m))).toIdeal := by
  induction hm using Nat.decreasingInduction with
  | self =>
    rw [(augmentation_quotient_eq_bot_iff (I r)).mpr h.eq_augmentation, bot_toIdeal]
    exact .zero
  | of_succ m hm ih =>
    obtain ⟨q, hq⟩ := h.exists_isShortExact m hm
    exact hq.isNilpotent_augmentation (AlphaP.isNilpotent_augmentation p) ih

/-- A group with an `αₚ`-filtration is finite. -/
theorem moduleFinite (h : IsAlphaPFiltration p I r) : Module.Finite k H :=
  Module.finite_of_finrank_pos (h.finrank_eq ▸ pow_pos (Fact.out : p.Prime).pos r)

/-- A group with an `αₚ`-filtration is unipotent. -/
theorem unipotentCommHopfAlgProperty (h : IsAlphaPFiltration p I r) :
    unipotentCommHopfAlgProperty k H := by
  have h0 := h.unipotent_quotient r.zero_le
  rw [h.zero_eq_bot] at h0
  exact h0.of_surjective (quotientBotIso H).hom.hom
    (ConcreteCategory.bijective_of_isIso (quotientBotIso H).hom).2

/-- A group with an `αₚ`-filtration is infinitesimal. -/
theorem isNilpotent_augmentation (h : IsAlphaPFiltration p I r) :
    IsNilpotent (HopfIdeal.augmentation k H).toIdeal := by
  have h0 := h.isNilpotent_augmentation_quotient r.zero_le
  rw [h.zero_eq_bot] at h0
  exact (quotientBotIso H).hom.isNilpotent_augmentation_of_surjective
    (ConcreteCategory.bijective_of_isIso (quotientBotIso H).hom).2 h0

end HopfIdeal.IsAlphaPFiltration

section Criterion

/-- **An affine group over a field of characteristic `p` is a successive extension of `αₚ` exactly
when it is infinitesimal and unipotent.** -/
theorem exists_isAlphaPFiltration_iff {H : _root_.CommHopfAlgCat.{u} k} :
    (∃ (I : ℕ → HopfIdeal k H) (r : ℕ), HopfIdeal.IsAlphaPFiltration p I r) ↔
      unipotentCommHopfAlgProperty k H ∧ IsNilpotent (HopfIdeal.augmentation k H).toIdeal :=
  ⟨fun ⟨_, _, h⟩ ↦ ⟨h.unipotentCommHopfAlgProperty, h.isNilpotent_augmentation⟩,
    fun ⟨hH, hnil⟩ ↦ hH.exists_isAlphaPFiltration p hnil⟩

/-- **Biconnected groups are successive extensions of `αₚ`.** A finite commutative group scheme
over a field of characteristic `p` has a filtration by closed subgroups with successive quotients
`αₚ` exactly when it and its Cartier dual are connected. -/
theorem exists_isAlphaPFiltration_iff_connectedSpace (H : Type u) [CommRing H] [HopfAlgebra k H]
    [Coalgebra.IsCocomm k H] [Module.Finite k H] :
    (∃ (I : ℕ → HopfIdeal k H) (r : ℕ), HopfIdeal.IsAlphaPFiltration (H := .of k H) p I r) ↔
      ConnectedSpace (PrimeSpectrum H) ∧
        ConnectedSpace (PrimeSpectrum (ConvolutionDual k H)) := by
  have : IsArtinianRing H := .of_finite k H
  have hnil : IsNilpotent (HopfIdeal.augmentation k H).toIdeal ↔
      ConnectedSpace (PrimeSpectrum H) := by
    rw [HopfIdeal.augmentation_toIdeal, RingHom.isNilpotent_ker_iff_connectedSpace_primeSpectrum]
  rw [← hnil, ← unipotentCommHopfAlgProperty_iff_connectedSpace_convolutionDual]
  exact (exists_isAlphaPFiltration_iff p (H := .of k H)).trans and_comm

end Criterion

end TauCeti
