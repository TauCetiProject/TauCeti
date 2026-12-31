/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Stream.Init
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Topology.Instances.CantorSpace

/-!
# Baire space: joins, prefix codes and the continuity criterion

Type-2 computability studies maps `F : (ℕ → ℕ) → ℕ → ℕ` on Baire space, with Mathlib's product
topology over the discrete `ℕ`. A map is computed by an oracle program that reads an advice stream
`p` and the input `x` through one oracle, their **join** `join p x`: the advice sits at the even
addresses and the input at the odd ones. The join is Mathlib's interleaving of streams,
`Stream'.interleave`. Streams agreeing below `m` have joins agreeing below `2 m`.

The **prefix code** `prefixCode x m` is the code of the list `PiNat.res x m` of the first `m`
entries of `x`. Two streams have the same length-`m` prefix code exactly when they agree below `m`,
and prefixes of different lengths have different codes. Every natural number is a prefix code.

A map into Baire space is continuous exactly when each output coordinate is determined by a finite
prefix of the input. The length of the prefix depends on both the input and the output coordinate:
for `F x n = x (x 0)`, the input `x` needs a prefix of length `max 1 (x 0 + 1)`, which no single
length bounds.

## Main definitions

* `TauCeti.TypeTwo.join p x`: the join of two streams, reading `p` at even addresses and `x` at
  odd addresses.
* `TauCeti.TypeTwo.prefixCode x m`: the code of the length-`m` prefix of `x`.

## Main results

* `TauCeti.TypeTwo.join_even_odd`: a stream is the join of its even and odd subsequences.
* `TauCeti.TypeTwo.uncurry_join_surjective`, `TauCeti.TypeTwo.exists_join_iff`: surjectivity of
  `Function.uncurry join` and transport of existential quantifiers over joins.
* `TauCeti.TypeTwo.continuous_join`: joining two streams is jointly continuous on Baire space.
* `TauCeti.TypeTwo.join_mem_cylinder`: streams agreeing below `m` have joins agreeing below `2 m`.
* `TauCeti.TypeTwo.le_prefixCode`: a prefix code of length `m` is at least `m`.
* `TauCeti.TypeTwo.prefixCode_eq_iff`: equal length-`m` prefix codes are agreement below `m`.
* `TauCeti.TypeTwo.eq_and_mem_cylinder_of_prefixCode_eq`: equal prefix codes have equal lengths.
* `TauCeti.TypeTwo.exists_prefixCode_eq`: every natural number is a prefix code.
* `TauCeti.TypeTwo.continuous_iff_forall_exists_cylinder`: a map into Baire space is continuous
  exactly when each output coordinate at each input is determined by a finite prefix of the input.
-/

public section

open Topology

namespace TauCeti.TypeTwo

/-- The **join** of the streams `p` and `x`: it reads `p` at even addresses and `x` at odd
addresses. It is Mathlib's interleaving `Stream'.interleave`. -/
def join (p x : ℕ → ℕ) : ℕ → ℕ :=
  Stream'.interleave p x

/-- The join reads its first stream at even addresses. -/
@[simp]
theorem join_two_mul (p x : ℕ → ℕ) (k : ℕ) : join p x (2 * k) = p k :=
  Stream'.get_interleave_left k p x

/-- The join reads its second stream at odd addresses. -/
@[simp]
theorem join_two_mul_add_one (p x : ℕ → ℕ) (k : ℕ) : join p x (2 * k + 1) = x k :=
  Stream'.get_interleave_right k p x

/-- The join read by parity: even addresses read `p`, odd addresses read `x`. -/
theorem join_apply (p x : ℕ → ℕ) (z : ℕ) :
    join p x z = if z % 2 = 0 then p (z / 2) else x (z / 2) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' z
  · simp
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [hdiv]

/-- A stream is the join of its even and odd subsequences. -/
@[simp]
theorem join_even_odd (x : ℕ → ℕ) :
    join (fun k => x (2 * k)) (fun k => x (2 * k + 1)) = x := by
  have he : (fun k => x (2 * k)) = Stream'.even x := funext fun k => (Stream'.get_even k x).symm
  have ho : (fun k => x (2 * k + 1)) = Stream'.odd x := funext fun k => (Stream'.get_odd k x).symm
  rw [join, he, ho]
  exact Stream'.interleave_even_odd x

/-- Joining two streams is surjective onto Baire space. -/
theorem uncurry_join_surjective : Function.Surjective (Function.uncurry join) :=
  fun x => ⟨(fun k => x (2 * k), fun k => x (2 * k + 1)), join_even_odd x⟩

/-- Existential quantification over a pair of joined streams is equivalent to quantification over
a single stream. -/
theorem exists_join_iff {P : (ℕ → ℕ) → Prop} :
    (∃ a b : ℕ → ℕ, P (join a b)) ↔ ∃ x : ℕ → ℕ, P x :=
  (Prod.exists (p := fun q => P (Function.uncurry join q))).symm.trans
    uncurry_join_surjective.exists.symm

/-- Joining two streams is jointly continuous on Baire space. -/
theorem continuous_join : Continuous (Function.uncurry join) := by
  refine continuous_pi fun n => ?_
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ((continuous_apply k).comp continuous_fst).congr fun p => (join_two_mul p.1 p.2 k).symm
  · exact ((continuous_apply k).comp continuous_snd).congr fun p =>
      (join_two_mul_add_one p.1 p.2 k).symm

/-- Streams agreeing below `m` have joins, with the same first stream, agreeing below `2 m`. -/
theorem join_mem_cylinder {p x y : ℕ → ℕ} {m : ℕ} (h : y ∈ PiNat.cylinder x m) :
    join p y ∈ PiNat.cylinder (join p x) (2 * m) := by
  rw [PiNat.mem_cylinder_iff] at h ⊢
  intro i hi
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [join_two_mul, join_two_mul]
  · rw [join_two_mul_add_one, join_two_mul_add_one, h k (by omega)]

/-- The **prefix code** of `x` of length `m`: the code of the list `PiNat.res x m` of the first `m`
entries of `x`. -/
def prefixCode (x : ℕ → ℕ) (m : ℕ) : ℕ :=
  Encodable.encode (PiNat.res x m)

/-- The prefix code is the code of the list of the first `m` entries. -/
theorem prefixCode_def (x : ℕ → ℕ) (m : ℕ) : prefixCode x m = Encodable.encode (PiNat.res x m) :=
  (rfl)

/-- A prefix code of length `m` is at least `m`. -/
theorem le_prefixCode (x : ℕ → ℕ) (m : ℕ) : m ≤ prefixCode x m :=
  calc m = (PiNat.res x m).length := (PiNat.res_length x m).symm
    _ ≤ Encodable.encode (PiNat.res x m) := Encodable.length_le_encode _

/-- Two streams have the same length-`m` prefix code exactly when they agree below `m`. -/
theorem prefixCode_eq_iff {x y : ℕ → ℕ} {m : ℕ} :
    prefixCode y m = prefixCode x m ↔ y ∈ PiNat.cylinder x m := by
  rw [prefixCode, prefixCode, Encodable.encode_inj, PiNat.cylinder_eq_res]
  rfl

/-- Equal prefix codes have equal lengths, and their streams agree below that length. -/
theorem eq_and_mem_cylinder_of_prefixCode_eq {x y : ℕ → ℕ} {m m' : ℕ}
    (h : prefixCode y m' = prefixCode x m) : m' = m ∧ y ∈ PiNat.cylinder x m := by
  have hres : PiNat.res y m' = PiNat.res x m := Encodable.encode_injective h
  obtain rfl : m' = m := by simpa using congrArg List.length hres
  exact ⟨rfl, prefixCode_eq_iff.1 h⟩

/-- Every natural number is a prefix code. -/
theorem exists_prefixCode_eq (k : ℕ) : ∃ (x : ℕ → ℕ) (m : ℕ), prefixCode x m = k := by
  -- `k` codes the list `Denumerable.ofNat (List ℕ) k`, which is a prefix of some stream
  obtain ⟨x, hx⟩ := PiNat.exists_res_eq (Denumerable.ofNat (List ℕ) k)
  exact ⟨x, _, by rw [prefixCode, hx, Denumerable.encode_ofNat]⟩

/-- **The continuity criterion.** A map into Baire space is continuous exactly when, at each input
`x` and output coordinate `n`, the value `F x n` is determined by a finite prefix of `x`. -/
theorem continuous_iff_forall_exists_cylinder {F : (ℕ → ℕ) → ℕ → ℕ} :
    Continuous F ↔ ∀ x n, ∃ m, ∀ y ∈ PiNat.cylinder x m, F y n = F x n := by
  have hb := PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)
  -- each coordinate map into the discrete `ℕ` is continuous exactly when its fibres are open,
  -- and the cylinders form a basis
  have key : ∀ n, Continuous (fun x => F x n) ↔
      ∀ x, ∃ m, ∀ y ∈ PiNat.cylinder x m, F y n = F x n := by
    intro n
    rw [continuous_discrete_rng]
    constructor
    · intro h x
      have hx : (fun y => F y n) ⁻¹' {F x n} ∈ 𝓝 x := (h _).mem_nhds rfl
      obtain ⟨_, ⟨z, m, rfl⟩, hxz, hsub⟩ := hb.mem_nhds_iff.1 hx
      refine ⟨m, fun y hy => hsub ?_⟩
      rwa [← PiNat.mem_cylinder_iff_eq.1 hxz]
    · intro h b
      rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨m, hm⟩ := h x
      refine Filter.mem_of_superset
        ((PiNat.isOpen_cylinder (E := fun _ : ℕ => ℕ) x m).mem_nhds
          (PiNat.self_mem_cylinder x m)) fun y hy => ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      rw [hm y hy, hx]
  rw [continuous_pi_iff, forall_comm]
  exact forall_congr' key

end TauCeti.TypeTwo
