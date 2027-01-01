/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.AdjointAction.JordanChevalley
public import Mathlib.Algebra.Central.End
public import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Engel
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.Basic
import TauCeti.LinearAlgebra.End.Nilpotent.Basic
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.JordanChevalley.Additive

/-!
# Nilpotent and semisimple elements, and the adjoint action

This file relates the Jordan–Chevalley decomposition of the endomorphisms by which a Lie algebra
acts to the bracket of the Lie algebra.

## Ad-nilpotent endomorphisms

The adjoint action of an associative algebra does not see its centre, so the adjoint action of a
central element, such as a scalar, plus a nilpotent element is nilpotent
(`IsNilpotent.ad_of_sub_of_mem_center`, over any commutative ring).
For the endomorphisms of a finite-dimensional vector space over a perfect field this is the only
way `ad f` can be nilpotent: the semisimple part `s` of the Jordan–Chevalley decomposition
`f = n + s` has a semisimple adjoint action, which is also nilpotent since it is `ad f - ad n`.
Hence `ad s = 0`, so `s` is central, hence a scalar.

This is the general linear instance of the fact that, in a reductive Lie algebra, ad-nilpotence
alone allows an arbitrary central component. The trace-zero version, where the central component
is forced to vanish when the matrix size is nonzero in the field, is in
`TauCeti.Algebra.Lie.GeneralLinear.AdNilpotent`.

The perfectness hypothesis cannot be dropped: if `K` has characteristic `p` and `a ∈ K` is not a
`p`-th power, the companion matrix `f` of `X ^ p - a` satisfies `ad f ^ p = ad (f ^ p) = 0`, but
`(f - c) ^ p = (a - c ^ p) • 1 ≠ 0` for every `c : K`.

## Semisimple and nilpotent elements in a faithful representation

Let `V` be a faithful representation of a Lie algebra `L`.

* Over a perfect field, if `x = n + s` in `L`, where `n` acts nilpotently and `s` semisimply on `V`,
  and `n` and `s` commute, then `s` commutes with everything that `x` commutes with. Here `V` can
  have any dimension.
* Over any commutative ring, let `c` be a Lie subalgebra that is a Noetherian module. If every
  element of `c` is the sum of an element that acts nilpotently on `V` and one that commutes with
  `c`, then `c` is nilpotent, by Engel's theorem.
* Over a perfect field, an element of a nilpotent Lie subalgebra `c` that acts semisimply on `V`
  commutes with `c`, because an endomorphism killed by a power of `ad s` commutes with `s` if `s` is
  semisimple. Here, too, `V` can have any dimension.

## Main statements

* `TauCeti.LieAlgebra.isNilpotent_ad_iff_exists_isNilpotent_sub_algebraMap`: over a perfect field,
  an endomorphism of a finite-dimensional space is ad-nilpotent exactly when it is a scalar plus a
  nilpotent endomorphism.
* `LieModule.lie_eq_zero_of_isNilpotent_toEnd_sub`: over a perfect field, the semisimple part of an
  element commutes with everything the element commutes with.
* `LieSubalgebra.isNilpotent_of_forall_exists_isNilpotent_toEnd_sub`: a criterion for a Noetherian
  Lie subalgebra to be nilpotent.
* `LieSubalgebra.lie_eq_zero_of_isSemisimple_toEnd`: over a perfect field, an element of a nilpotent
  Lie subalgebra that acts semisimply on a faithful representation is central in the subalgebra.
* `Module.End.IsSemisimple.commute_of_ad_pow_apply_eq_zero`: over a perfect field, an endomorphism
  killed by a power of `ad s`, for `s` semisimple, commutes with `s`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §4.2.
-/

public section

namespace TauCeti.LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

open Module

/-- **Ad-nilpotent endomorphisms.** Over a perfect field, the adjoint action of an endomorphism `f`
of a finite-dimensional vector space is nilpotent exactly when `f` is a scalar plus a nilpotent
endomorphism. -/
theorem isNilpotent_ad_iff_exists_isNilpotent_sub_algebraMap [PerfectField K]
    [FiniteDimensional K V] {f : End K V} :
    IsNilpotent (LieAlgebra.ad K (End K V) f) ↔
      ∃ c : K, IsNilpotent (f - algebraMap K (End K V) c) := by
  refine ⟨fun hf ↦ ?_, fun ⟨c, hc⟩ ↦ hc.ad_of_sub_of_mem_center (Subalgebra.algebraMap_mem _ c)⟩
  obtain ⟨n, hn, s, -, hn_nil, hs_ss, rfl⟩ := f.exists_isNilpotent_isSemisimple
  -- The adjoint action of the semisimple part is semisimple and nilpotent, hence zero.
  have hcomm : Commute (LieAlgebra.ad K (End K V) (n + s)) (LieAlgebra.ad K (End K V) n) :=
    LieAlgebra.commute_ad_of_commute (Algebra.commute_of_mem_adjoin_self hn)
  have hs : LieAlgebra.ad K (End K V) s = 0 := by
    refine End.eq_zero_of_isNilpotent_isSemisimple ?_
      (LieAlgebra.ad_isSemisimple_of_isSemisimple hs_ss)
    simpa using hcomm.isNilpotent_sub hf (LieAlgebra.ad_nilpotent_of_nilpotent hn_nil)
  -- So the semisimple part is central, and the centre of `End K V` is the scalars.
  rw [ad_eq_zero_iff_mem_center, Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hs
  obtain ⟨c, rfl⟩ := hs
  exact ⟨c, by simpa using hn_nil⟩

end TauCeti.LieAlgebra

section Faithful

open Module
open LieModule hiding IsNilpotent

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The semisimple part of an element commutes with everything the element commutes with.** Let
`V` be a faithful representation, of any dimension, of a Lie algebra over a perfect field, and let
`s` be an element that commutes with `x`, acts semisimply on `V`, and is such that `x - s` acts
nilpotently on `V`. If `y` commutes with `x`, then `y` commutes with `s`. -/
theorem LieModule.lie_eq_zero_of_isNilpotent_toEnd_sub {K L : Type*} (V : Type*) [Field K]
    [PerfectField K] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [IsFaithful K L V] {x y s : L} (hs : (toEnd K L V s).IsSemisimple)
    (hn : _root_.IsNilpotent (toEnd K L V (x - s))) (hsx : ⁅s, x⁆ = 0) (hy : ⁅y, x⁆ = 0) :
    ⁅y, s⁆ = 0 := by
  have hcomm {a b : L} : Commute (toEnd K L V a) (toEnd K L V b) ↔ ⁅a, b⁆ = 0 := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, toEnd_eq_zero_iff]
  obtain ⟨m, hm⟩ := hn
  refine hcomm.mp (hs.commute_of_commute_add (fun v ↦ ⟨m, by rw [hm, LinearMap.zero_apply]⟩)
    (hcomm.mpr ?_) ?_)
  · rw [sub_lie, lie_self, sub_zero, ← lie_skew, hsx, neg_zero]
  · rw [← map_add, sub_add_cancel]
    exact hcomm.mpr hy

/-- **An endomorphism killed by a power of `ad s` commutes with `s`**, if `s` is a semisimple
endomorphism of a vector space, of any dimension, over a perfect field. In finite dimension this is
because `ad s` is semisimple. -/
theorem Module.End.IsSemisimple.commute_of_ad_pow_apply_eq_zero {K V : Type*} [Field K]
    [PerfectField K] [AddCommGroup V] [Module K V] {s f : End K V} (hs : s.IsSemisimple) {n : ℕ}
    (h : (LieAlgebra.ad K (End K V) s ^ n) f = 0) : Commute s f := by
  -- If `z = ⁅s, f⁆` commutes with `s`, then `v ↦ (f v, v)` intertwines `s` with the sum of the
  -- semisimple map `s × s` and the nilpotent map `(a, b) ↦ (-z b, 0)`, which commute. So `z = 0`.
  have key {f z : End K V} (hz : ⁅s, f⁆ = z) (hc : Commute s z) : z = 0 := by
    have hf (v : V) : f (s v) = -z v + s (f v) := by simp [← hz, Module.End.lie_apply]
    have hs' (v : V) : s (z v) = z (s v) := LinearMap.congr_fun hc.eq v
    have h := (End.comp_eq_comp_of_locallyNilpotent_of_isSemisimple (n := 0)
      (n' := -(.inl K V V ∘ₗ z ∘ₗ .snd K V V)) (f := f.prod .id) (fun v ↦ ⟨1, by simp⟩) hs
      (Commute.zero_left s) (fun w ↦ ⟨2, by simp [pow_two]⟩) (hs.prodMap hs)
      (LinearMap.ext fun w ↦ by simp [hs']) (LinearMap.ext fun v ↦ by simp [hf])).1
    ext v
    simpa using congrArg Prod.fst (LinearMap.congr_fun h v)
  rw [commute_iff_lie_eq]
  induction n generalizing f with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at h
    rw [h, lie_zero]
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply] at h
    exact key rfl (commute_iff_lie_eq.mpr (ih h))

namespace LieSubalgebra

variable {R L : Type*} (V : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V]
  [Module R V] [LieRingModule L V] [LieModule R L V] [IsFaithful R L V]

/-- **A nilpotency criterion for a Lie subalgebra.** Let `c` be a Lie subalgebra that is a
Noetherian module over the base ring, for example a finite-dimensional one over a field. Then `c` is
nilpotent if each of its elements is the sum of an element that commutes with `c` and an element
that acts nilpotently in a faithful representation `V`. The two summands need not lie in `c`. -/
theorem isNilpotent_of_forall_exists_isNilpotent_toEnd_sub {c : LieSubalgebra R L}
    [IsNoetherian R c]
    (h : ∀ a ∈ c, ∃ s, (∀ b ∈ c, ⁅s, b⁆ = 0) ∧ IsNilpotent (toEnd R L V (a - s))) :
    LieRing.IsNilpotent c := by
  refine (LieAlgebra.isNilpotent_iff_forall (R := R)).mpr fun a ↦ ?_
  obtain ⟨s, hs, hn⟩ := h a a.property
  -- On `c`, the adjoint action of `a` is that of the nilpotent `a - s`.
  have hcomp : (toEnd R c V : c →ₗ[R] End R V) ∘ₗ LieAlgebra.ad R c a =
      LieAlgebra.ad R (End R V) (toEnd R L V (a - s)) ∘ₗ (toEnd R c V : c →ₗ[R] End R V) := by
    ext1 b
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
      LieHom.coe_toLinearMap, LieHom.map_lie, toEnd_eq, toEnd_eq, ← LieHom.map_lie,
      ← LieHom.map_lie, sub_lie, hs b b.property, sub_zero]
  exact End.isNilpotent_of_comp_eq_comp IsFaithful.injective_toEnd hcomp
    (LieAlgebra.ad_nilpotent_of_nilpotent (R := R) hn)

/-- **A semisimple element of a nilpotent Lie subalgebra is central in it.** Semisimplicity is
tested in a faithful representation `V`, of any dimension, over a perfect field. -/
theorem lie_eq_zero_of_isSemisimple_toEnd {K L : Type*} (V : Type*) [Field K] [PerfectField K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [IsFaithful K L V] {c : LieSubalgebra K L} [LieRing.IsNilpotent c] {x y : L}
    (hx : x ∈ c) (hxs : (toEnd K L V x).IsSemisimple) (hy : y ∈ c) : ⁅x, y⁆ = 0 := by
  obtain ⟨n, hn⟩ := isNilpotent_toEnd_of_isNilpotent K c c ⟨x, hx⟩
  have h : (LieAlgebra.ad K (End K V) (toEnd K L V x) ^ n) (toEnd K L V y) = 0 := by
    rw [← toEnd_mk K L V c hx, ← toEnd_mk K L V c hy, ← LieHom.map_ad_pow, LieAlgebra.ad, hn,
      LinearMap.zero_apply, map_zero]
  rw [← toEnd_eq_zero_iff K L V, LieHom.map_lie, ← commute_iff_lie_eq]
  exact hxs.commute_of_ad_pow_apply_eq_zero h

end LieSubalgebra

end Faithful
