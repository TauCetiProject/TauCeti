/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.Algebra.Lie.BaseChange.Subalgebra
import TauCeti.Algebra.Lie.AdjointAction.JordanChevalley
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.BaseChange.Centralizer
import TauCeti.Algebra.Lie.Engel
import TauCeti.LinearAlgebra.Semisimple

/-!
# Semisimple elements after extension of scalars

Let `V` be a faithful representation of a finite-dimensional Lie algebra `L` over a field `k`, and
let `t` be a Lie subalgebra of `L` whose elements act semisimply on `V`, also after extension of
scalars to a perfect field `K`. Suppose that `t` accounts for all semisimple elements commuting with
it, in the sense that every element of `L` that commutes with `t` is the sum of an element of `t`
and an element acting nilpotently on `V`. This file shows that `K ⊗ t` then accounts for all
semisimple elements of `K ⊗ L` commuting with `t`: every element of `K ⊗ L` that commutes with `t`
and acts semisimply on `K ⊗ V` lies in `K ⊗ t`.

The Lie algebra of a maximal torus of an affine group over a field of characteristic zero satisfies
the hypothesis, and the result then says that no larger torus appears over `K`.

The proof goes through the centralizer `c` of `t` in `L`. It is nilpotent by Engel's theorem, hence
so is `K ⊗ c`, and a semisimple element of a nilpotent Lie algebra is central. So a semisimple
element `x` of `K ⊗ c` lies in `K ⊗ z`, where `z` is the center of `c`. The elements of `z` are sums
of a nilpotent element and an element of `z ⊓ t`, which all commute, so the same holds for `x`. Its
nilpotent part vanishes because `x` is semisimple.

## Main results

* `LieSubalgebra.mem_baseChange_of_isSemisimple_toEnd`: the theorem described above.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §§3.2, 4.2
  and 15.1.
-/

public section

open scoped TensorProduct
open Module
open LieModule hiding IsNilpotent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieSubalgebra

variable {k K L V : Type*} [Field k] [Field K] [Algebra k K] [LieRing L] [LieAlgebra k L]
  [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  [PerfectField K] [IsFaithful k L V]

/-- If the semisimple part `s` of `a` becomes semisimple over `K`, then `s` commutes with everything
that `a` commutes with. -/
private theorem lie_eq_zero_of_isSemisimple_baseChange {a s y : L}
    (hs : (toEnd K (K ⊗[k] L) (K ⊗[k] V) (1 ⊗ₜ s)).IsSemisimple)
    (hn : IsNilpotent (toEnd k L V (a - s))) (hsa : ⁅s, a⁆ = 0) (hy : ⁅y, a⁆ = 0) :
    ⁅y, s⁆ = 0 := by
  obtain ⟨m, hm⟩ := isNilpotent_toEnd_one_tmul (A := K) hn
  have h := lie_eq_zero_of_locallyNilpotent_toEnd_sub (K ⊗[k] V) (x := (1 : K) ⊗ₜ[k] a)
    (y := (1 : K) ⊗ₜ[k] y) hs
    (fun v ↦ ⟨m, by rw [← TensorProduct.tmul_sub, hm, LinearMap.zero_apply]⟩)
    (by rw [LieAlgebra.ExtendScalars.bracket_tmul, hsa, TensorProduct.tmul_zero])
    (by rw [LieAlgebra.ExtendScalars.bracket_tmul, hy, TensorProduct.tmul_zero])
  rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one] at h
  exact Module.Flat.tensorProduct_mk_injective (R := k) (S := K) L (by simpa using h)

/-- Let `z` be a commutative subspace of `L`, each of whose elements is the sum of a nilpotent
element and an element of `z ⊓ t` that becomes semisimple over `K`. Then every element of `K ⊗ z`
that is semisimple lies in `K ⊗ t`. -/
private theorem mem_baseChange_of_mem_baseChange_of_forall_exists {z t : Submodule k L}
    (hz : ∀ a ∈ z, ∀ b ∈ z, ⁅a, b⁆ = 0)
    (h : ∀ a ∈ z, ∃ s ∈ z ⊓ t, (toEnd K (K ⊗[k] L) (K ⊗[k] V) (1 ⊗ₜ s)).IsSemisimple ∧
      IsNilpotent (toEnd k L V (a - s)))
    {x : K ⊗[k] L} (hx : x ∈ z.baseChange K)
    (hxs : (toEnd K (K ⊗[k] L) (K ⊗[k] V) x).IsSemisimple) : x ∈ t.baseChange K := by
  have hcomm {a b : K ⊗[k] L} (ha : a ∈ z.baseChange K) (hb : b ∈ z.baseChange K) :
      Commute (toEnd K (K ⊗[k] L) (K ⊗[k] V) a) (toEnd K (K ⊗[k] L) (K ⊗[k] V) b) := by
    have hab : ⁅a, b⁆ ∈ (⊥ : Submodule k L).baseChange K :=
      Submodule.lie_mem_baseChange (fun ha hb ↦ hz _ ha _ hb) ha hb
    rw [Submodule.baseChange_bot, Submodule.mem_bot] at hab
    rw [commute_iff_lie_eq, ← LieHom.map_lie, hab, map_zero]
  have hle : (z ⊓ t).baseChange K ≤ z.baseChange K := Submodule.baseChange_mono K inf_le_left
  -- Every element of `K ⊗ z` decomposes in the same way.
  have key {w : K ⊗[k] L} (hw : w ∈ z.baseChange K) : ∃ s ∈ (z ⊓ t).baseChange K,
      (toEnd K (K ⊗[k] L) (K ⊗[k] V) s).IsSemisimple ∧
      IsNilpotent (toEnd K (K ⊗[k] L) (K ⊗[k] V) (w - s)) := by
    rw [Submodule.baseChange_eq_span] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, ha, rfl⟩ := hw
      obtain ⟨s, hs, hss, hn⟩ := h a ha
      refine ⟨1 ⊗ₜ s, Submodule.tmul_mem_baseChange_of_mem 1 hs, hss, ?_⟩
      simpa only [TensorProduct.mk_apply, TensorProduct.tmul_sub] using
        isNilpotent_toEnd_one_tmul (A := K) hn
    | zero => exact ⟨0, zero_mem _, by simp, by simp⟩
    | add v w hv hw hv' hw' =>
      rw [← Submodule.baseChange_eq_span] at hv hw
      obtain ⟨s, hs, hss, hn⟩ := hv'
      obtain ⟨s', hs', hss', hn'⟩ := hw'
      refine ⟨s + s', add_mem hs hs', ?_, ?_⟩
      · rw [map_add]
        exact End.isSemisimple_add_of_commute hss hss' (hcomm (hle hs) (hle hs'))
      · rw [add_sub_add_comm, map_add]
        exact (hcomm (sub_mem hv (hle hs)) (sub_mem hw (hle hs'))).isNilpotent_add hn hn'
    | smul r w _ hw =>
      obtain ⟨s, hs, hss, hn⟩ := hw
      refine ⟨r • s, Submodule.smul_mem _ r hs, ?_, ?_⟩
      · rw [map_smul]
        exact End.IsSemisimple_smul r hss
      · rw [← smul_sub, map_smul]
        exact hn.smul r
  -- For `x` the nilpotent summand is also semisimple, so it vanishes.
  obtain ⟨s, hs, hss, hn⟩ := key hx
  rw [map_sub] at hn
  have hsub := End.isSemisimple_add_of_commute hxs (End.isSemisimple_neg.mpr hss)
    (hcomm hx (hle hs)).neg_right
  rw [← sub_eq_add_neg] at hsub
  have h0 := End.eq_zero_of_isNilpotent_isSemisimple hn hsub
  rw [(toEnd_eq_iff K (K ⊗[k] L) (K ⊗[k] V)).mp (sub_eq_zero.mp h0)]
  exact Submodule.baseChange_mono K inf_le_right hs

/-- **Semisimple elements that commute with a subalgebra, after extension of scalars.** Let `V` be a
faithful representation, of any dimension, of a finite-dimensional Lie algebra `L` over a field `k`,
let `K` be a perfect field extension of `k`, and let `t` be a Lie subalgebra of `L` such that

* every `s ∈ t` acts semisimply on `K ⊗ V`, which for perfect `k` means that it acts semisimply on
  `V`;
* every `x ∈ L` that commutes with `t` is the sum of an element of `t` and an element that acts
  nilpotently on `V`.

Then every element of `K ⊗ L` that commutes with `t` and acts semisimply on `K ⊗ V` lies in
`K ⊗ t`. -/
theorem mem_baseChange_of_isSemisimple_toEnd [FiniteDimensional k L] {t : LieSubalgebra k L}
    (ht : ∀ s ∈ t, (toEnd K (K ⊗[k] L) (K ⊗[k] V) (1 ⊗ₜ s)).IsSemisimple)
    (hc : ∀ x, (∀ y ∈ t, ⁅y, x⁆ = 0) → ∃ s ∈ t, IsNilpotent (toEnd k L V (x - s)))
    {x : K ⊗[k] L} (hx : ∀ y ∈ t, ⁅(1 : K) ⊗ₜ[k] y, x⁆ = 0)
    (hxs : (toEnd K (K ⊗[k] L) (K ⊗[k] V) x).IsSemisimple) : x ∈ t.baseChange K := by
  -- The centralizer `c` of `t` is a nilpotent Lie algebra.
  let c := centralizer k (t : Set L)
  have : LieRing.IsNilpotent c := isNilpotent_of_forall_exists_isNilpotent_toEnd_sub V fun a ha ↦
    have ⟨s, hs, hn⟩ := hc a (mem_centralizer_iff.mp ha)
    ⟨s, fun b hb ↦ mem_centralizer_iff.mp hb s hs, hn⟩
  -- So `x` lies in `K ⊗ z`, for `z` the center of `c`.
  have hxc : x ∈ c.baseChange K := mem_baseChange_centralizer_iff_of_projective.mpr hx
  have hxz : x ∈ (c.toSubmodule ⊓ (centralizer k (c : Set L)).toSubmodule).baseChange K := by
    rw [Submodule.baseChange_inf_of_flat, Submodule.mem_inf, ← mem_baseChange_iff,
      ← mem_baseChange_iff]
    refine ⟨hxc, mem_baseChange_centralizer_iff_of_projective.mpr fun y hy ↦ ?_⟩
    rw [← lie_skew, neg_eq_zero]
    exact lie_eq_zero_of_isSemisimple_toEnd (K ⊗[k] V) hxc hxs (tmul_mem_baseChange 1 hy)
  rw [mem_baseChange_iff]
  refine mem_baseChange_of_mem_baseChange_of_forall_exists
    (z := c.toSubmodule ⊓ (centralizer k (c : Set L)).toSubmodule) (t := t.toSubmodule)
    (fun a ha b hb ↦ mem_centralizer_iff.mp hb.2 a ha.1) (fun a ⟨ha, haz⟩ ↦ ?_) hxz hxs
  replace ha := mem_centralizer_iff.mp ha
  replace haz := mem_centralizer_iff.mp haz
  obtain ⟨s, hs, hn⟩ := hc a ha
  have hsy {y : L} (hy : ⁅y, a⁆ = 0) : ⁅y, s⁆ = 0 :=
    lie_eq_zero_of_isSemisimple_baseChange (ht s hs) hn (ha s hs) hy
  exact ⟨s, ⟨⟨mem_centralizer_iff.mpr fun y hy ↦ hsy (ha y hy),
    mem_centralizer_iff.mpr fun y hy ↦ hsy (haz y hy)⟩, hs⟩, ht s hs, hn⟩

end LieSubalgebra
