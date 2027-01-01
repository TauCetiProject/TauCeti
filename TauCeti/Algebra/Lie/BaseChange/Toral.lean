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
import TauCeti.Algebra.Lie.BaseChange.MaxTrivSubmodule

/-!
# Semisimple elements after extension of scalars

Let `V` be a faithful finite-dimensional representation of a Lie algebra `L` over a field `k`, and
let `t` be a Lie subalgebra of `L` whose elements act semisimply on `V`, also after extension of
scalars to a perfect field `K`. Suppose that `t` accounts for all semisimple elements commuting with
it, in the sense that every element of `L` that commutes with `t` is the sum of an element of `t`
and an element acting nilpotently on `V`. This file shows that `K ⊗ t` has the same property in
`K ⊗ L`: every element of `K ⊗ L` that commutes with `t` and acts semisimply on `K ⊗ V` lies in
`K ⊗ t`.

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

/-- The centralizer of a Lie subalgebra, as a Lie subalgebra. -/
private def centralizer (t : LieSubalgebra k L) : LieSubalgebra k L where
  __ := (maxTrivSubmodule k t L).toSubmodule
  lie_mem' {a b} ha hb y := by rw [leibniz_lie, ha y, hb y, zero_lie, lie_zero, add_zero]

private theorem toSubmodule_centralizer (t : LieSubalgebra k L) :
    t.centralizer.toSubmodule = (maxTrivSubmodule k t L).toSubmodule := rfl

private theorem mem_centralizer {t : LieSubalgebra k L} {a : L} :
    a ∈ t.centralizer ↔ ∀ y ∈ t, ⁅y, a⁆ = 0 :=
  ⟨fun h y hy ↦ h ⟨y, hy⟩, fun h y ↦ h y y.property⟩

/-- Centralizers of Lie subalgebras commute with extension of scalars. -/
private theorem mem_baseChange_centralizer [FiniteDimensional k L] {t : LieSubalgebra k L}
    {x : K ⊗[k] L} :
    x ∈ t.centralizer.baseChange K ↔ ∀ y ∈ t, ⁅(1 : K) ⊗ₜ[k] y, x⁆ = 0 := by
  have h (y : t) : ⁅(1 : K) ⊗ₜ[k] y, x⁆ = ⁅(1 : K) ⊗ₜ[k] (y : L), x⁆ := by
    rw [← toEnd_apply_apply K (K ⊗[k] t) (K ⊗[k] L), ← toEnd_apply_apply K (K ⊗[k] L) (K ⊗[k] L),
      toEnd_baseChange, toEnd_baseChange, toEnd_eq]
  rw [mem_baseChange_iff, toSubmodule_centralizer]
  refine mem_baseChange_maxTrivSubmodule_iff.trans ?_
  rw [Subtype.forall]
  exact forall₂_congr fun y hy ↦ by rw [h ⟨y, hy⟩]

/-- Extension of scalars preserves elements that act nilpotently. -/
private theorem isNilpotent_toEnd_one_tmul {a : L} (ha : IsNilpotent (toEnd k L V a)) :
    IsNilpotent (toEnd K (K ⊗[k] L) (K ⊗[k] V) (1 ⊗ₜ a)) := by
  rw [toEnd_baseChange]
  exact ha.map (End.baseChangeHom k K V)

variable [PerfectField K] [FiniteDimensional k V] [IsFaithful k L V]

/-- If the semisimple part `s` of `a` becomes semisimple over `K`, then `s` commutes with everything
that `a` commutes with. -/
private theorem lie_eq_zero_of_isSemisimple_baseChange {a s y : L}
    (hs : (toEnd K (K ⊗[k] L) (K ⊗[k] V) (1 ⊗ₜ s)).IsSemisimple)
    (hn : IsNilpotent (toEnd k L V (a - s))) (hsa : ⁅s, a⁆ = 0) (hy : ⁅y, a⁆ = 0) :
    ⁅y, s⁆ = 0 := by
  have h := lie_eq_zero_of_isNilpotent_toEnd_sub (K ⊗[k] V) (x := (1 : K) ⊗ₜ[k] a)
    (y := (1 : K) ⊗ₜ[k] y) hs
    (by simpa only [TensorProduct.tmul_sub] using isNilpotent_toEnd_one_tmul (K := K) hn)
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
        isNilpotent_toEnd_one_tmul (K := K) hn
    | zero => exact ⟨0, zero_mem _, by simp, by simp⟩
    | add v w hv hw hv' hw' =>
      rw [← Submodule.baseChange_eq_span] at hv hw
      obtain ⟨s, hs, hss, hn⟩ := hv'
      obtain ⟨s', hs', hss', hn'⟩ := hw'
      refine ⟨s + s', add_mem hs hs', ?_, ?_⟩
      · rw [map_add]
        exact hss.add_of_commute (hcomm (hle hs) (hle hs')) hss'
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
  have h0 := End.eq_zero_of_isNilpotent_isSemisimple hn
    (hxs.sub_of_commute (hcomm hx (hle hs)) hss)
  rw [(toEnd_eq_iff K (K ⊗[k] L) (K ⊗[k] V)).mp (sub_eq_zero.mp h0)]
  exact Submodule.baseChange_mono K inf_le_right hs

/-- **Semisimple elements that commute with a subalgebra, after extension of scalars.** Let `V` be a
faithful finite-dimensional representation of a Lie algebra `L` over a field `k`, let `K` be a
perfect field extension of `k`, and let `t` be a Lie subalgebra of `L` such that

* every `s ∈ t` acts semisimply on `K ⊗ V`, which for perfect `k` means that it acts semisimply on
  `V` (`Module.End.IsSemisimple.baseChange`);
* every `x ∈ L` that commutes with `t` is the sum of an element of `t` and an element that acts
  nilpotently on `V`.

Then every element of `K ⊗ L` that commutes with `t` and acts semisimply on `K ⊗ V` lies in
`K ⊗ t`. -/
theorem mem_baseChange_of_isSemisimple_toEnd {t : LieSubalgebra k L}
    (ht : ∀ s ∈ t, (toEnd K (K ⊗[k] L) (K ⊗[k] V) (1 ⊗ₜ s)).IsSemisimple)
    (hc : ∀ x, (∀ y ∈ t, ⁅y, x⁆ = 0) → ∃ s ∈ t, IsNilpotent (toEnd k L V (x - s)))
    {x : K ⊗[k] L} (hx : ∀ y ∈ t, ⁅(1 : K) ⊗ₜ[k] y, x⁆ = 0)
    (hxs : (toEnd K (K ⊗[k] L) (K ⊗[k] V) x).IsSemisimple) : x ∈ t.baseChange K := by
  have : FiniteDimensional k L :=
    .of_injective (toEnd k L V : L →ₗ[k] End k V) IsFaithful.injective_toEnd
  -- The centralizer `c` of `t` is a nilpotent Lie algebra.
  let c := t.centralizer
  have : LieRing.IsNilpotent c := isNilpotent_of_forall_exists_isNilpotent_toEnd_sub V fun a ha ↦
    have ⟨s, hs, hn⟩ := hc a (mem_centralizer.mp ha)
    ⟨s, fun b hb ↦ mem_centralizer.mp hb s hs, hn⟩
  -- So `x` lies in `K ⊗ z`, for `z` the center of `c`.
  have hxc : x ∈ c.baseChange K := mem_baseChange_centralizer.mpr hx
  have hxz : x ∈ (c.toSubmodule ⊓ c.centralizer.toSubmodule).baseChange K := by
    rw [Submodule.baseChange_inf_of_flat, Submodule.mem_inf, ← mem_baseChange_iff,
      ← mem_baseChange_iff]
    refine ⟨hxc, mem_baseChange_centralizer.mpr fun y hy ↦ ?_⟩
    rw [← lie_skew, neg_eq_zero]
    exact lie_eq_zero_of_isSemisimple_toEnd (K ⊗[k] V) hxc hxs (tmul_mem_baseChange 1 hy)
  rw [mem_baseChange_iff]
  refine mem_baseChange_of_mem_baseChange_of_forall_exists
    (z := c.toSubmodule ⊓ c.centralizer.toSubmodule) (t := t.toSubmodule)
    (fun a ha b hb ↦ mem_centralizer.mp hb.2 a ha.1) (fun a ⟨ha, haz⟩ ↦ ?_) hxz hxs
  replace ha := mem_centralizer.mp ha
  replace haz := mem_centralizer.mp haz
  obtain ⟨s, hs, hn⟩ := hc a ha
  have hsy {y : L} (hy : ⁅y, a⁆ = 0) : ⁅y, s⁆ = 0 :=
    lie_eq_zero_of_isSemisimple_baseChange (ht s hs) hn (ha s hs) hy
  exact ⟨s, ⟨⟨mem_centralizer.mpr fun y hy ↦ hsy (ha y hy),
    mem_centralizer.mpr fun y hy ↦ hsy (haz y hy)⟩, hs⟩, ht s hs, hn⟩

end LieSubalgebra
