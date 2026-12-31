/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.BlockFamily
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Wire systems, supplies and the upper price

Let `X` be a pseudometric space of sites. A tensor with its legs placed at the sites of a finite
set `S ⊆ X`, grouped at their sites, is a coordinate tensor `T : CoordTensor K S`. The *upper
price* of `T` is the asymptotic cost of obtaining the powers of `T` from networks of wires, a wire
costing its length times `log₂` of the size of its alphabet.

* A *wire* on a finite set `S` of sites (`TauCeti.Wire`) has two endpoints in `S` and an alphabet
  of `q ≥ 1` letters. Its tensor (`TauCeti.Wire.tensor`) is the wire `E_ab(q)` padded to `S`: the
  label `Δ_{a, b}(q)`, the diagonal tensor with one index of dimension `q` at `a` and at `b` and
  coordinate `1` where the two indices agree, padded with sites of dimension `1`. Its cost
  (`TauCeti.Wire.cost`) is `d(a, b) · log₂ q`.
* A *wire system* on `S` (`TauCeti.WireSystem`) is a finite list of wires. Its tensor is the
  Kronecker product of the tensors of its wires, and its cost the sum of their costs.
* `T` has an *exact supply* of cost `p` (`TauCeti.HasExactSupply`) if, on some finite `S' ⊇ S`,
  the padding of `T` is a restriction of the tensor of a wire system on `S'` of cost at most `p`.
* `T` has a *short supply* of cost `p` with `r` bits (`TauCeti.HasShortSupply`) if it is an
  ordinary sum, coordinatewise, of at most `2 ^ r` tensors of its format, each with an exact supply
  of cost `p`.
* `T` has an *asymptotic supply* of cost `p ≥ 0` (`TauCeti.HasAsymptoticSupply`) if for every
  `ε > 0` and all large `n` the Kronecker power `npowRec n T` has a short supply of cost
  `(p + ε) n` with `ε n` bits. The upper price (`TauCeti.upperPrice`) is the infimum of these `p`.
* A number `w ≥ 0` is a *width* of a set `A ⊆ X` (`TauCeti.IsWidth`) if the label `Δ_S(q)` has
  upper price at most `w · log₂ q` for every nonempty finite `S ⊆ A` and every `q ≥ 1`.

The first rules of the upper price follow.

* *Exact supplies.* An exact supply of cost `p` gives exact supplies of cost `n p` of the powers, so
  the upper price is at most `p` (`TauCeti.HasExactSupply.upperPrice_le`). In particular the
  tensor of a wire system has upper price at most its cost
  (`TauCeti.WireSystem.upperPrice_tensor_le`).

* *The star bound.* If `T` is a restriction of the unit tensor `⟨r⟩`, then for every site `s`, `T`
  has an exact supply of cost `(∑_{t ∈ S} d(t, s)) · log₂ r`
  (`TauCeti.hasExactSupply_of_restrictLE_unaryCast`): `⟨r⟩` is the label `Δ_S(r)`, which is read
  off the star of wires of `r` letters from `s` to the sites of `S` by equating the indices at `s`.
  Hence `upperPrice T ≤ (∑_{t ∈ S} d(t, s)) · log₂ R(T)` with `R(T)` the tensor rank
  (`TauCeti.upperPrice_le_mul_logb_tensorRank`). On two sites `a`, `b` this is the bound
  `UP(T) ≤ d(a, b) · log₂ R(T)` (`TauCeti.upperPrice_pair_le`), the easy half of rule (R10). A
  tensor of rank one has upper price `0` (`TauCeti.upperPrice_eq_zero_of_restrictLE_one`, part of
  rule (R4)), and every finite set `A` has the width `∑_{a ∈ A} d(a, s)` for every site `s`
  (`TauCeti.isWidth_sum_dist`); in particular `{a, b}` has the width `d(a, b)`
  (`TauCeti.isWidth_pair`).
* *Rule (R1).* Restriction does not raise the upper price
  (`TauCeti.upperPrice_le_of_restrictLE`): exact supplies, short supplies and asymptotic supplies
  pass to restrictions, summand by summand, since padding preserves restriction
  (`TauCeti.CoordTensor.restrictLE.pad`).
* *Rule (R3), first half.* The upper price of a Kronecker product is at most the sum of the upper
  prices (`TauCeti.upperPrice_mul_le`): the wire systems are appended and the sums are multiplied
  out. Hence `UP(npowRec n T) ≤ n · UP(T)` (`TauCeti.upperPrice_npowRec_le`).

* *Padding.* Supplies and the upper price do not change when `T` is padded with sites of
  dimension `1` (`TauCeti.hasExactSupply_pad_iff`, `TauCeti.hasShortSupply_pad_iff`,
  `TauCeti.upperPrice_pad`), so the upper price of a placed tensor does not depend on the finite
  set of sites on which its grouped tensor is viewed.

The upper price is nonnegative (`TauCeti.upperPrice_nonneg`). If there is a site, every tensor has
an asymptotic supply, by the star bound after padding (`TauCeti.exists_hasAsymptoticSupply`), so
the infimum is over a nonempty set. If there is no site, there is no wire, and every upper price is
`0` (`TauCeti.upperPrice_eq_zero_of_isEmpty`).

## Main definitions

* `TauCeti.Wire`, `TauCeti.WireSystem`: wires and wire systems on a finite set of sites, with
  their tensors and costs.
* `TauCeti.HasExactSupply`, `TauCeti.HasShortSupply`, `TauCeti.HasAsymptoticSupply`: exact, short
  and asymptotic supplies.
* `TauCeti.upperPrice`: the upper price.
* `TauCeti.IsWidth`: widths of sets of sites.

## Main results

* `TauCeti.HasExactSupply.upperPrice_le`, `TauCeti.WireSystem.upperPrice_tensor_le`: the upper
  price is at most the cost of an exact supply, and that of a wire system.
* `TauCeti.hasExactSupply_of_restrictLE_unaryCast`: the star bound.
* `TauCeti.upperPrice_le_mul_logb_tensorRank`, `TauCeti.upperPrice_pair_le`: the upper price is at
  most the cost of a star of wires carrying the tensor rank.
* `TauCeti.upperPrice_eq_zero_of_restrictLE_one`: tensors of rank one have upper price `0`.
* `TauCeti.upperPrice_le_of_restrictLE`: rule (R1).
* `TauCeti.upperPrice_mul_le`, `TauCeti.upperPrice_npowRec_le`: rule (R3) for products, and its
  consequence for powers.
* `TauCeti.upperPrice_pad`: padding does not change the upper price.
* `TauCeti.isWidth_sum_dist`, `TauCeti.isWidth_pair`: widths of finite sets and of pairs.

## References

* TauCetiRoadmap, *Spectral points of placed tensors*, README, Sections 6.1–6.4. The definitions
  and the routes of the rules are given there in full, without a published source.
* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint dated November 24,
  2026, in the repository [openai/math](https://github.com/openai/math); not peer reviewed. Its
  formal library defines wire systems with their cost, exact and short supplies, the asymptotic
  supply bound and widths (file Tensor/Price.lean), for tensors over `ℂ`; context only, no
  declaration is taken from it.
-/

@[expose] public section

open Filter
open scoped Matrix

namespace TauCeti

open CoordTensor

variable {X : Type*}

/-! ### Wires and wire systems -/

/-- A wire on a finite set `S` of sites: two endpoints in `S` and an alphabet of `size ≥ 1`
letters. -/
structure Wire (S : Finset X) where
  /-- The first endpoint. -/
  src : S
  /-- The second endpoint. -/
  tgt : S
  /-- The number of letters of the alphabet. -/
  size : ℕ
  /-- The alphabet is nonempty. -/
  one_le_size : 1 ≤ size

namespace Wire

variable {S S' : Finset X}

/-- The endpoints of a wire on `S` form a subset of `S`. -/
theorem pair_subset [DecidableEq X] (w : Wire S) : ({(w.src : X), (w.tgt : X)} : Finset X) ⊆ S :=
  Finset.insert_subset_iff.2 ⟨w.src.property, Finset.singleton_subset_iff.2 w.tgt.property⟩

/-- The tensor of a wire: the label with one index of dimension `size` at each endpoint and
coordinate `1` where the indices agree, padded to `S`. For distinct endpoints `a`, `b` it is the
wire `E_ab(size)`. -/
def tensor [DecidableEq X] (K : Type*) [CommSemiring K] (w : Wire S) : CoordTensor K S :=
  CoordTensor.pad w.pair_subset (diagonal (fun _ => w.size) (1 : Fin w.size → K))

/-- The cost of a wire: the distance of its endpoints times `log₂` of the size of its alphabet. -/
noncomputable def cost [PseudoMetricSpace X] (w : Wire S) : ℝ :=
  dist (w.src : X) w.tgt * Real.logb 2 w.size

/-- A wire costs a nonnegative amount, since its alphabet is nonempty. -/
theorem cost_nonneg [PseudoMetricSpace X] (w : Wire S) : 0 ≤ w.cost :=
  mul_nonneg dist_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast w.one_le_size))

/-- The same wire on a larger set of sites. -/
def pad (h : S ⊆ S') (w : Wire S) : Wire S' :=
  ⟨⟨w.src, h w.src.property⟩, ⟨w.tgt, h w.tgt.property⟩, w.size, w.one_le_size⟩

/-- Moving a wire to a larger set of sites pads its tensor. -/
@[simp]
theorem tensor_pad [DecidableEq X] (K : Type*) [CommSemiring K] (h : S ⊆ S') (w : Wire S) :
    (w.pad h).tensor K = CoordTensor.pad h (w.tensor K) := by
  rw [tensor, tensor, pad_pad]
  -- Both sides pad the same label on the same endpoints; only the proofs of inclusion differ.
  rfl

/-- Moving a wire to a larger set of sites does not change its cost. -/
@[simp]
theorem cost_pad [PseudoMetricSpace X] (h : S ⊆ S') (w : Wire S) : (w.pad h).cost = w.cost :=
  rfl

end Wire

/-- A wire system on a finite set `S` of sites: a finite list of wires on `S`. -/
structure WireSystem (S : Finset X) where
  /-- The wires. -/
  wires : List (Wire S)

namespace WireSystem

variable {S S' : Finset X}

/-- The tensor of a wire system: the Kronecker product of the tensors of its wires. -/
def tensor [DecidableEq X] (K : Type*) [CommSemiring K] (𝒲 : WireSystem S) : CoordTensor K S :=
  (𝒲.wires.map (Wire.tensor K)).prod

/-- The cost of a wire system: the sum of the costs of its wires. -/
noncomputable def cost [PseudoMetricSpace X] (𝒲 : WireSystem S) : ℝ :=
  (𝒲.wires.map Wire.cost).sum

/-- A wire system costs a nonnegative amount. -/
theorem cost_nonneg [PseudoMetricSpace X] (𝒲 : WireSystem S) : 0 ≤ 𝒲.cost :=
  List.sum_nonneg fun _ hc => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hc
    exact w.cost_nonneg

/-- The wire system with no wires has the unit tensor. -/
@[simp]
theorem tensor_mk_nil [DecidableEq X] (K : Type*) [CommSemiring K] :
    (⟨[]⟩ : WireSystem S).tensor K = 1 :=
  rfl

/-- The wire system with no wires costs nothing. -/
@[simp]
theorem cost_mk_nil [PseudoMetricSpace X] : (⟨[]⟩ : WireSystem S).cost = 0 :=
  rfl

/-- Adding a wire multiplies the tensor by the tensor of the wire. -/
@[simp]
theorem tensor_mk_cons [DecidableEq X] (K : Type*) [CommSemiring K] (w : Wire S)
    (ws : List (Wire S)) :
    (⟨w :: ws⟩ : WireSystem S).tensor K = w.tensor K * (⟨ws⟩ : WireSystem S).tensor K :=
  rfl

/-- Adding a wire adds its cost. -/
@[simp]
theorem cost_mk_cons [PseudoMetricSpace X] (w : Wire S) (ws : List (Wire S)) :
    (⟨w :: ws⟩ : WireSystem S).cost = w.cost + (⟨ws⟩ : WireSystem S).cost :=
  List.sum_cons

/-- The wire system with the wires of two wire systems. -/
instance : Append (WireSystem S) :=
  ⟨fun 𝒲 𝒲' => ⟨𝒲.wires ++ 𝒲'.wires⟩⟩

/-- The wires of the union of two wire systems. -/
@[simp]
theorem wires_append (𝒲 𝒲' : WireSystem S) : (𝒲 ++ 𝒲').wires = 𝒲.wires ++ 𝒲'.wires :=
  rfl

/-- The cost of the union of two wire systems is the sum of their costs. -/
@[simp]
theorem cost_append [PseudoMetricSpace X] (𝒲 𝒲' : WireSystem S) :
    (𝒲 ++ 𝒲').cost = 𝒲.cost + 𝒲'.cost := by
  simp [cost]

/-- The tensor of the union of two wire systems is the Kronecker product of their tensors, up to
equivalence. -/
theorem antisymmRel_restrictLE_tensor_append [DecidableEq X] (K : Type*) [CommSemiring K]
    (𝒲 𝒲' : WireSystem S) :
    AntisymmRel restrictLE ((𝒲 ++ 𝒲').tensor K) (𝒲.tensor K * 𝒲'.tensor K) := by
  obtain ⟨ws⟩ := 𝒲
  induction ws with
  | nil =>
    rw [tensor_mk_nil, one_mul]
    rfl
  | cons w ws ih =>
    -- `⟨w :: ws⟩ ++ 𝒲'` is `⟨w :: (ws ++ 𝒲'.wires)⟩` by the definition of `List.append`.
    change AntisymmRel restrictLE (w.tensor K * (⟨ws⟩ ++ 𝒲' : WireSystem S).tensor K)
      (w.tensor K * (⟨ws⟩ : WireSystem S).tensor K * 𝒲'.tensor K)
    exact (antisymmRel_restrictLE_mul_congr ⟨restrictLE_refl _, restrictLE_refl _⟩ ih).trans
      (antisymmRel_restrictLE_mul_assoc _ _ _).symm

/-- The same wire system on a larger set of sites. -/
def pad (h : S ⊆ S') (𝒲 : WireSystem S) : WireSystem S' :=
  ⟨𝒲.wires.map (Wire.pad h)⟩

/-- Moving a wire system to a larger set of sites pads its tensor. -/
@[simp]
theorem tensor_pad [DecidableEq X] (K : Type*) [CommSemiring K] (h : S ⊆ S') (𝒲 : WireSystem S) :
    (𝒲.pad h).tensor K = CoordTensor.pad h (𝒲.tensor K) := by
  obtain ⟨ws⟩ := 𝒲
  induction ws with
  | nil => exact (pad_one h).symm
  | cons w ws ih =>
    -- `pad h ⟨w :: ws⟩` is `⟨w.pad h :: (pad h ⟨ws⟩).wires⟩` by the definition of `List.map`.
    change (w.pad h).tensor K * (pad h ⟨ws⟩).tensor K = _
    rw [ih, Wire.tensor_pad, tensor_mk_cons, pad_mul]

/-- Moving a wire system to a larger set of sites does not change its cost. -/
@[simp]
theorem cost_pad [PseudoMetricSpace X] (h : S ⊆ S') (𝒲 : WireSystem S) :
    (𝒲.pad h).cost = 𝒲.cost := by
  simp [pad, cost, Function.comp_def]

end WireSystem

/-! ### Supplies and the upper price -/

variable [DecidableEq X] [PseudoMetricSpace X] {K : Type*} [CommSemiring K] {S : Finset X}

/-- An exact supply of cost `p` of a tensor `T` on a finite set `S` of sites: on some finite
`S' ⊇ S`, the padding of `T` is a restriction of the tensor of a wire system on `S'` of cost at
most `p`. -/
def HasExactSupply (T : CoordTensor K S) (p : ℝ) : Prop :=
  ∃ (S' : Finset X) (h : S ⊆ S') (𝒲 : WireSystem S'), 𝒲.cost ≤ p ∧
    (CoordTensor.pad h T).restrictLE (𝒲.tensor K)

/-- A short supply of cost `p` with `r` bits of a tensor `T`: `T` is an ordinary sum,
coordinatewise, of at most `2 ^ r` tensors of its format, each with an exact supply of cost `p`. -/
def HasShortSupply (T : CoordTensor K S) (p r : ℝ) : Prop :=
  ∃ (m : ℕ) (f : Fin m → (∀ s, Fin (T.dim s)) → K), (m : ℝ) ≤ 2 ^ r ∧ T.coeff = ∑ k, f k ∧
    ∀ k, HasExactSupply (⟨T.dim, f k⟩ : CoordTensor K S) p

/-- An asymptotic supply of cost `p ≥ 0` of a tensor `T`: for every `ε > 0` and all large `n`, the
Kronecker power `npowRec n T` has a short supply of cost `(p + ε) n` with `ε n` bits. -/
def HasAsymptoticSupply (T : CoordTensor K S) (p : ℝ) : Prop :=
  0 ≤ p ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, HasShortSupply (npowRec n T) ((p + ε) * n) (ε * n)

/-- The upper price of a tensor `T`: the infimum of the costs of its asymptotic supplies. -/
noncomputable def upperPrice (T : CoordTensor K S) : ℝ :=
  sInf {p : ℝ | HasAsymptoticSupply T p}

variable (K) in
/-- A number `w ≥ 0` is a width of a set `A` of sites when, on every nonempty finite `S ⊆ A` and
for every `q ≥ 1`, the label `Δ_S(q)`, with one index of dimension `q` at every site of `S` and
coordinate `1` where all indices agree, has upper price at most `w · log₂ q`. -/
def IsWidth (A : Set X) (w : ℝ) : Prop :=
  0 ≤ w ∧ ∀ S : Finset X, S.Nonempty → (S : Set X) ⊆ A → ∀ q : ℕ, 1 ≤ q →
    upperPrice (diagonal (fun _ : S => q) (1 : Fin q → K)) ≤ w * Real.logb 2 q

/-! ### Exact supplies -/

/-- A restriction of the unit tensor, that is a tensor of rank at most one, has an exact supply of
cost `0`, from the wire system with no wires. -/
theorem hasExactSupply_of_restrictLE_one {T : CoordTensor K S} (hT : T.restrictLE 1) :
    HasExactSupply T 0 :=
  ⟨S, subset_refl S, ⟨[]⟩, le_rfl, by rwa [pad_refl, WireSystem.tensor_mk_nil]⟩

namespace HasExactSupply

variable {T U : CoordTensor K S} {p p' : ℝ}

/-- An exact supply of cost `p` is one of every larger cost. -/
theorem mono (hT : HasExactSupply T p) (hp : p ≤ p') : HasExactSupply T p' := by
  obtain ⟨S', h, 𝒲, hc, hr⟩ := hT
  exact ⟨S', h, 𝒲, hc.trans hp, hr⟩

/-- An exact supply of `T` is one of every restriction of `T`. -/
theorem of_restrictLE (hT : HasExactSupply T p) (hUT : U.restrictLE T) : HasExactSupply U p := by
  obtain ⟨S', h, 𝒲, hc, hr⟩ := hT
  exact ⟨S', h, 𝒲, hc, (hUT.pad h).trans hr⟩

/-- Exact supplies of `T` and `U` give one of `T * U`, with the wires of both. -/
theorem mul (hT : HasExactSupply T p) (hU : HasExactSupply U p') :
    HasExactSupply (T * U) (p + p') := by
  obtain ⟨S₁, h₁, 𝒲₁, hc₁, hr₁⟩ := hT
  obtain ⟨S₂, h₂, 𝒲₂, hc₂, hr₂⟩ := hU
  refine ⟨S₁ ∪ S₂, h₁.trans Finset.subset_union_left,
    𝒲₁.pad Finset.subset_union_left ++ 𝒲₂.pad Finset.subset_union_right, ?_, ?_⟩
  · rw [WireSystem.cost_append, WireSystem.cost_pad, WireSystem.cost_pad]
    exact add_le_add hc₁ hc₂
  · refine restrictLE.trans ?_
      (WireSystem.antisymmRel_restrictLE_tensor_append K _ _).2
    rw [pad_mul, WireSystem.tensor_pad, WireSystem.tensor_pad]
    have h₁' := hr₁.pad (Finset.subset_union_left : S₁ ⊆ S₁ ∪ S₂)
    have h₂' := hr₂.pad (Finset.subset_union_right : S₂ ⊆ S₁ ∪ S₂)
    rw [pad_pad] at h₁' h₂'
    -- Both paddings of `U` are to `S₁ ∪ S₂`; only the proofs of inclusion differ.
    exact h₁'.mul h₂'

/-- An exact supply is a short supply with any nonnegative number of bits, with one summand. -/
theorem hasShortSupply (hT : HasExactSupply T p) {r : ℝ} (hr : 0 ≤ r) : HasShortSupply T p r :=
  ⟨1, fun _ => T.coeff, by simpa using Real.one_le_rpow one_le_two hr, by simp,
    fun _ => hT⟩

/-- The cost of an exact supply is nonnegative. -/
theorem nonneg (hT : HasExactSupply T p) : 0 ≤ p := by
  obtain ⟨_, _, 𝒲, hc, _⟩ := hT
  exact 𝒲.cost_nonneg.trans hc

/-- An exact supply of `T` of cost `p` gives one of the Kronecker power `npowRec n T` of cost
`n p`. -/
theorem npowRec (hT : HasExactSupply T p) (n : ℕ) : HasExactSupply (npowRec n T) (n * p) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact hasExactSupply_of_restrictLE_one (restrictLE_refl 1)
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul]
    exact ih.mul hT

/-- An exact supply of cost `p` is an asymptotic supply of cost `p`: the powers have exact supplies
of cost `n p`. -/
theorem hasAsymptoticSupply (hT : HasExactSupply T p) : HasAsymptoticSupply T p :=
  ⟨hT.nonneg, fun ε hε => Eventually.of_forall fun n =>
    ((hT.npowRec n).mono (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).hasShortSupply
      (mul_nonneg hε.le (Nat.cast_nonneg n))⟩

end HasExactSupply

/-- The tensor of a wire system has an exact supply at the cost of the wire system. -/
theorem WireSystem.hasExactSupply_tensor (𝒲 : WireSystem S) :
    HasExactSupply (𝒲.tensor K) 𝒲.cost :=
  ⟨S, subset_refl S, 𝒲, le_rfl, by rw [pad_refl]⟩

/-- **Padding does not change exact supplies.** A supply of the padding of `T` to `S' ⊇ S` is one
of `T`, and a supply of `T` on `S''` gives one of the padding on `S'' ∪ S'`. -/
theorem hasExactSupply_pad_iff {S' : Finset X} (h : S ⊆ S') {T : CoordTensor K S} {p : ℝ} :
    HasExactSupply (CoordTensor.pad h T) p ↔ HasExactSupply T p := by
  refine ⟨fun ⟨S'', h', 𝒲, hc, hr⟩ => ⟨S'', h.trans h', 𝒲, hc, by rwa [pad_pad] at hr⟩,
    fun ⟨S'', h', 𝒲, hc, hr⟩ => ⟨S'' ∪ S', Finset.subset_union_right,
      𝒲.pad Finset.subset_union_left, by rwa [WireSystem.cost_pad], ?_⟩⟩
  have hr' := hr.pad (Finset.subset_union_left : S'' ⊆ S'' ∪ S')
  rw [pad_pad] at hr'
  rwa [pad_pad, WireSystem.tensor_pad]

omit [PseudoMetricSpace X] in
/-- On a finite set `S'` of sites, the label `Δ_V(q)` on a set `V ⊆ S'` of the sites `s` and those
of a list `L`, padded to `S'`, is a restriction of the tensor of the star of wires of `q` letters
from `s` to the sites of `L`: each wire is equated with the index at `s`. -/
private theorem pad_diagonal_restrictLE_star {S' : Finset X} (s : S') {q : ℕ} (hq : 1 ≤ q)
    (L : List S') : ∀ (V : Finset X) (hV : V ⊆ S'), (∀ x, x ∈ V ↔ x = s ∨ ∃ t ∈ L, (t : X) = x) →
      (CoordTensor.pad hV (diagonal (fun _ : V => q) (1 : Fin q → K))).restrictLE
        (WireSystem.tensor K ⟨L.map fun t => ⟨s, t, q, hq⟩⟩) := by
  induction L with
  | nil =>
    intro V hV hmem
    -- A label on one site has all coordinates `1`, so it is a restriction of `⟨1⟩ ≈ 1`.
    obtain rfl : V = {(s : X)} := Finset.ext fun x => by simpa using hmem x
    refine (restrictLE_unaryCast_iff.2 (hasDecomposition_iff.2 ⟨fun _ _ _ => 1,
      funext fun x => ?_⟩)).trans
      antisymmRel_restrictLE_unaryCast_one.1
    have hsub (a b : ({(s : X)} : Finset X)) : a = b :=
      Subtype.ext ((Finset.mem_singleton.1 a.property).trans
        (Finset.mem_singleton.1 b.property).symm)
    rw [coeff_pad, coeff_diagonal_eq_ite _ ⟨s, Finset.mem_singleton_self _⟩]
    split_ifs with hc
    · simp
    · exact absurd (fun t => by rw [hsub t ⟨s, Finset.mem_singleton_self _⟩]) hc
  | cons t L ih =>
    intro V hV hmem
    set V' : Finset X := insert (s : X) ((L.map Subtype.val).toFinset) with hV'
    have hV'S : V' ⊆ S' := Finset.insert_subset s.property fun x hx => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact t.property
    have hmem' (x : X) : x ∈ V' ↔ x = s ∨ ∃ t ∈ L, (t : X) = x := by
      simp [hV', eq_comm]
    obtain rfl : V = {(s : X), (t : X)} ∪ V' := Finset.ext fun x => by
      rw [hmem, Finset.mem_union, hmem']
      simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, exists_eq_or_imp]
      tauto
    have hu := (restrictLE_diagonal_union (K := K) (S₁ := {(s : X), (t : X)}) (S₂ := V')
      ⟨s, by simp [hV']⟩ (1 : Fin q → K) 1).pad hV
    rw [mul_one, pad_mul, pad_pad, pad_pad] at hu
    exact hu.trans ((restrictLE_refl _).mul (ih V' hV'S hmem'))

/-- **The star bound.** If `T` is a restriction of the unit tensor `⟨r⟩`, then for every site `s`,
`T` has an exact supply of cost `(∑_{t ∈ S} d(t, s)) · log₂ r`: on `S ∪ {s}`, the padding of `T`
is a restriction of the label `Δ(r)`, and that of the star of wires of `r` letters from `s` to the
sites of `S`. -/
theorem hasExactSupply_of_restrictLE_unaryCast {T : CoordTensor K S} (s : X) {r : ℕ}
    (hT : T.restrictLE (Nat.unaryCast r)) :
    HasExactSupply T ((∑ t ∈ S, dist t s) * Real.logb 2 r) := by
  have hS : S ⊆ insert s S := Finset.subset_insert s S
  have : Nonempty (insert s S : Finset X) := ⟨⟨s, Finset.mem_insert_self s S⟩⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- A restriction of `⟨0⟩ = 0` is a zero tensor, a restriction of the empty wire system.
    refine ⟨insert s S, hS, ⟨[]⟩, by simp, ?_⟩
    have h0 : (CoordTensor.pad hS T).coeff = 0 :=
      (coeff_pad_eq_zero_iff hS T).2 (restrictLE_zero_iff.1 hT)
    exact (restrictLE_zero_iff.2 h0).trans (zero_restrictLE _)
  let L : List ↥(insert s S) := S.attach.toList.map fun t : S => ⟨t, hS t.property⟩
  refine ⟨insert s S, hS, ⟨L.map fun t => ⟨⟨s, Finset.mem_insert_self s S⟩, t, r, hr⟩⟩,
    le_of_eq ?_, ?_⟩
  · simp only [WireSystem.cost, L, List.map_map, Function.comp_def, Wire.cost,
      Finset.sum_map_toList, Finset.sum_mul]
    rw [Finset.sum_attach S fun t => dist s t * Real.logb 2 r]
    exact Finset.sum_congr rfl fun t _ => by rw [dist_comm]
  · rw [← diagonal_one_eq_unaryCast] at hT
    refine ((hT.pad hS).trans (restrictLE_iff.2 ⟨_, coeff_pad_diagonal_eq_kroneckerPi_mulVec hS
      (1 : Fin r → K)⟩)).trans ?_
    have h := pad_diagonal_restrictLE_star (K := K) ⟨s, Finset.mem_insert_self s S⟩ hr L
      (insert s S) subset_rfl fun x => by simp [L, eq_comm]; tauto
    rwa [pad_refl] at h

/-! ### Short supplies -/

namespace HasShortSupply

variable {T U : CoordTensor K S} {p p' r r' : ℝ}

/-- A short supply is one of every larger cost with every larger number of bits. -/
theorem mono (hT : HasShortSupply T p r) (hp : p ≤ p') (hr : r ≤ r') : HasShortSupply T p' r' := by
  obtain ⟨m, f, hm, hf, hs⟩ := hT
  exact ⟨m, f, hm.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hr), hf,
    fun k => (hs k).mono hp⟩

/-- A short supply of `T` gives one of every restriction of `T`, summand by summand. -/
theorem of_restrictLE (hT : HasShortSupply T p r) (hUT : U.restrictLE T) :
    HasShortSupply U p r := by
  obtain ⟨A, hA⟩ := restrictLE_iff.1 hUT
  obtain ⟨m, f, hm, hf, hs⟩ := hT
  refine ⟨m, fun k => Matrix.kroneckerPi A *ᵥ f k, hm, by rw [hA, hf, Matrix.mulVec_sum],
    fun k => (hs k).of_restrictLE (restrictLE_iff.2 ⟨A, rfl⟩)⟩

/-- Short supplies of `T` and `U` give one of `T * U`: the sums are multiplied out. -/
theorem mul (hT : HasShortSupply T p r) (hU : HasShortSupply U p' r') :
    HasShortSupply (T * U) (p + p') (r + r') := by
  obtain ⟨m, f, hm, hf, hs⟩ := hT
  obtain ⟨m', f', hm', hf', hs'⟩ := hU
  refine ⟨m * m', fun k x => f k.divNat (fun s => (x s).divNat) * f' k.modNat
    (fun s => (x s).modNat), ?_, funext fun x => ?_, fun k => (hs k.divNat).mul (hs' k.modNat)⟩
  · rw [Nat.cast_mul, Real.rpow_add two_pos]
    exact mul_le_mul hm hm' (Nat.cast_nonneg _) (Real.rpow_nonneg zero_le_two _)
  · rw [coeff_mul, hf, hf', Finset.sum_apply, Finset.sum_apply, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type', Finset.sum_apply]
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun k => ?_
    rw [Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv]

end HasShortSupply

/-- **Padding does not change short supplies.** The summands of a short supply of the padding of
`T` are the paddings of the summands of one of `T`. -/
theorem hasShortSupply_pad_iff {S' : Finset X} (h : S ⊆ S') {T : CoordTensor K S} {p r : ℝ} :
    HasShortSupply (CoordTensor.pad h T) p r ↔ HasShortSupply T p r := by
  refine ⟨fun ⟨m, f, hm, hf, hs⟩ => ⟨m, fun k => f k ∘ (padEquiv h T).symm, hm, funext fun y => ?_,
    fun k => ?_⟩, fun ⟨m, f, hm, hf, hs⟩ => ⟨m, fun k => f k ∘ padEquiv h T, hm,
      funext fun x => ?_, fun k => ?_⟩⟩
  · have hy := congrFun hf ((padEquiv h T).symm y)
    rw [coeff_pad, Equiv.apply_symm_apply] at hy
    simpa [Finset.sum_apply] using hy
  · rw [← hasExactSupply_pad_iff h, pad_mk_comp_padEquiv_symm]
    exact hs k
  · simp [coeff_pad, hf, Finset.sum_apply]
  · have he := pad_mk_comp_padEquiv_symm h T (f k ∘ padEquiv h T)
    rw [show (f k ∘ padEquiv h T) ∘ (padEquiv h T).symm = f k from
      funext fun y => by simp] at he
    rw [← he]
    exact (hasExactSupply_pad_iff h).2 (hs k)

/-! ### Asymptotic supplies and the upper price -/

namespace HasAsymptoticSupply

variable {T U : CoordTensor K S} {p p' : ℝ}

/-- The cost of an asymptotic supply is nonnegative. -/
theorem nonneg (hT : HasAsymptoticSupply T p) : 0 ≤ p :=
  hT.1

/-- An asymptotic supply of cost `p` is one of every larger cost. -/
theorem mono (hT : HasAsymptoticSupply T p) (hp : p ≤ p') : HasAsymptoticSupply T p' :=
  ⟨hT.1.trans hp, fun ε hε => (hT.2 ε hε).mono fun n hn =>
    hn.mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)) le_rfl⟩

/-- An asymptotic supply of `T` is one of every restriction of `T`. -/
theorem of_restrictLE (hT : HasAsymptoticSupply T p) (hUT : U.restrictLE T) :
    HasAsymptoticSupply U p :=
  ⟨hT.1, fun ε hε => (hT.2 ε hε).mono fun n hn => hn.of_restrictLE (hUT.npowRec n)⟩

/-- Asymptotic supplies of `T` and `U` give one of `T * U`. -/
theorem mul (hT : HasAsymptoticSupply T p) (hU : HasAsymptoticSupply U p') :
    HasAsymptoticSupply (T * U) (p + p') := by
  refine ⟨add_nonneg hT.1 hU.1, fun ε hε => ?_⟩
  filter_upwards [hT.2 (ε / 2) (half_pos hε), hU.2 (ε / 2) (half_pos hε)] with n hn hn'
  refine ((hn.mul hn').mono (le_of_eq (by ring)) (le_of_eq (by ring))).of_restrictLE
    (antisymmRel_restrictLE_npowRec_mul T U n).1

end HasAsymptoticSupply

/-- **Padding does not change asymptotic supplies**, since the powers of the padding are the
paddings of the powers. -/
theorem hasAsymptoticSupply_pad_iff {S' : Finset X} (h : S ⊆ S') {T : CoordTensor K S} {p : ℝ} :
    HasAsymptoticSupply (CoordTensor.pad h T) p ↔ HasAsymptoticSupply T p := by
  simp only [HasAsymptoticSupply, ← pad_npowRec, hasShortSupply_pad_iff]

/-- **Padding does not change the upper price.** So the upper price of a placed tensor does not
depend on the finite set of sites on which its grouped tensor is viewed. -/
@[simp]
theorem upperPrice_pad {S' : Finset X} (h : S ⊆ S') (T : CoordTensor K S) :
    upperPrice (CoordTensor.pad h T) = upperPrice T := by
  simp only [upperPrice, hasAsymptoticSupply_pad_iff]

/-- **The star bound for the upper price.** If `T` is a restriction of the unit tensor `⟨r⟩`, then
for every site `s`, `T` has an asymptotic supply of cost `(∑_{t ∈ S} d(t, s)) · log₂ r`. -/
theorem hasAsymptoticSupply_of_restrictLE_unaryCast {T : CoordTensor K S} (s : X) {r : ℕ}
    (hT : T.restrictLE (Nat.unaryCast r)) :
    HasAsymptoticSupply T ((∑ t ∈ S, dist t s) * Real.logb 2 r) :=
  (hasExactSupply_of_restrictLE_unaryCast s hT).hasAsymptoticSupply

/-- If there is a site, every tensor has an asymptotic supply: pad it to a nonempty set of sites
and apply the star bound with its tensor rank there. -/
theorem exists_hasAsymptoticSupply [Nonempty X] (T : CoordTensor K S) :
    ∃ p, HasAsymptoticSupply T p := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Nonempty (insert x S : Finset X) := ⟨⟨x, Finset.mem_insert_self x S⟩⟩
  exact ⟨_, (hasAsymptoticSupply_pad_iff (Finset.subset_insert x S)).1
    (hasAsymptoticSupply_of_restrictLE_unaryCast x
      (restrictLE_unaryCast_tensorRank _))⟩

/-- The upper price is nonnegative. -/
theorem upperPrice_nonneg (T : CoordTensor K S) : 0 ≤ upperPrice T :=
  Real.sInf_nonneg fun _ hp => hp.1

/-- The upper price is at most the cost of every asymptotic supply. -/
theorem HasAsymptoticSupply.upperPrice_le {T : CoordTensor K S} {p : ℝ}
    (hT : HasAsymptoticSupply T p) : upperPrice T ≤ p :=
  csInf_le ⟨0, fun _ hq => hq.1⟩ hT

/-- The upper price is at most the cost of every exact supply. -/
theorem HasExactSupply.upperPrice_le {T : CoordTensor K S} {p : ℝ} (hT : HasExactSupply T p) :
    upperPrice T ≤ p :=
  hT.hasAsymptoticSupply.upperPrice_le

/-- The tensor of a wire system has upper price at most the cost of the wire system. -/
theorem WireSystem.upperPrice_tensor_le (𝒲 : WireSystem S) : upperPrice (𝒲.tensor K) ≤ 𝒲.cost :=
  𝒲.hasExactSupply_tensor.upperPrice_le

/-- If there is a site, every cost above the upper price is that of an asymptotic supply. -/
theorem hasAsymptoticSupply_of_upperPrice_lt [Nonempty X] {T : CoordTensor K S} {p : ℝ}
    (hp : upperPrice T < p) : HasAsymptoticSupply T p := by
  obtain ⟨q, hq, hqp⟩ := exists_lt_of_csInf_lt (s := {p | HasAsymptoticSupply T p})
    (exists_hasAsymptoticSupply T) hp
  exact hq.mono hqp.le

/-! ### The first rules of the upper price -/

/-- **The star bound with the tensor rank.** For every site `s`,
`upperPrice T ≤ (∑_{t ∈ S} d(t, s)) · log₂ R(T)`, where `R(T)` is the tensor rank of `T`. With no
site in `S`, both sides are `0`: padded to `{s}`, `T` is a vector at `s`, carried by no wire. -/
theorem upperPrice_le_mul_logb_tensorRank (T : CoordTensor K S) (s : X) :
    upperPrice T ≤ (∑ t ∈ S, dist t s) * Real.logb 2 T.tensorRank := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have : Nonempty ({s} : Finset X) := ⟨⟨s, Finset.mem_singleton_self s⟩⟩
    rw [← upperPrice_pad (Finset.empty_subset {s}) T]
    simpa using (hasAsymptoticSupply_of_restrictLE_unaryCast (T := CoordTensor.pad
      (Finset.empty_subset {s}) T) s
      (restrictLE_unaryCast_tensorRank _)).upperPrice_le
  · have : Nonempty S := hS.to_subtype
    exact (hasAsymptoticSupply_of_restrictLE_unaryCast s
      (restrictLE_unaryCast_tensorRank _)).upperPrice_le

/-- **The upper price on two sites is at most the cost of a wire carrying the rank**, the easy
half of rule (R10): a tensor `T` on two sites `a`, `b` has `upperPrice T ≤ d(a, b) · log₂ R(T)`,
where the tensor rank `R(T)` is the rank of `T` as a matrix. -/
theorem upperPrice_pair_le (a b : X) (T : CoordTensor K ({a, b} : Finset X)) :
    upperPrice T ≤ dist a b * Real.logb 2 T.tensorRank := by
  refine (upperPrice_le_mul_logb_tensorRank T a).trans_eq ?_
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [Finset.sum_pair hab, dist_self, zero_add, dist_comm]

/-- **Tensors of rank one have upper price `0`**, part of rule (R4): a restriction of the unit
tensor has an exact supply of cost `0`. -/
theorem upperPrice_eq_zero_of_restrictLE_one {T : CoordTensor K S} (hT : T.restrictLE 1) :
    upperPrice T = 0 :=
  le_antisymm (hasExactSupply_of_restrictLE_one hT).upperPrice_le (upperPrice_nonneg T)

/-- With no site, every upper price is `0`: there are no wires, so every exact supply costs `0`, and
an asymptotic supply of any cost is one of cost `0`. -/
theorem upperPrice_eq_zero_of_isEmpty [IsEmpty X] (T : CoordTensor K S) : upperPrice T = 0 := by
  have h0 {U : CoordTensor K S} {p : ℝ} (hU : HasExactSupply U p) : HasExactSupply U 0 := by
    obtain ⟨S', h, ⟨ws⟩, -, hr⟩ := hU
    obtain rfl : ws = [] := List.eq_nil_iff_forall_not_mem.2 fun w _ => isEmptyElim (w.src : X)
    exact ⟨S', h, ⟨[]⟩, le_rfl, hr⟩
  refine le_antisymm ?_ (upperPrice_nonneg T)
  rcases Set.eq_empty_or_nonempty {p | HasAsymptoticSupply T p} with he | ⟨p, hp⟩
  · rw [upperPrice, he, Real.sInf_empty]
  refine HasAsymptoticSupply.upperPrice_le ⟨le_rfl, fun ε hε => (hp.2 ε hε).mono fun n hn => ?_⟩
  obtain ⟨m, f, hm, hf, hs⟩ := hn
  exact ⟨m, f, hm, hf, fun k => (h0 (hs k)).mono (by positivity)⟩

/-- **Rule (R1): restriction does not raise the upper price.** -/
theorem upperPrice_le_of_restrictLE {T U : CoordTensor K S} (hUT : U.restrictLE T) :
    upperPrice U ≤ upperPrice T := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [upperPrice_eq_zero_of_isEmpty U]
    exact upperPrice_nonneg T
  · exact csInf_le_csInf ⟨0, fun _ hq => hq.1⟩ (exists_hasAsymptoticSupply T)
      fun _ hp => HasAsymptoticSupply.of_restrictLE hp hUT

/-- **Rule (R3) for products: the upper price is subadditive under the Kronecker product.** -/
theorem upperPrice_mul_le (T U : CoordTensor K S) :
    upperPrice (T * U) ≤ upperPrice T + upperPrice U := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [upperPrice_eq_zero_of_isEmpty (T * U)]
    exact add_nonneg (upperPrice_nonneg T) (upperPrice_nonneg U)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hT := hasAsymptoticSupply_of_upperPrice_lt (lt_add_of_pos_right (upperPrice T)
    (half_pos hε))
  have hU := hasAsymptoticSupply_of_upperPrice_lt (lt_add_of_pos_right (upperPrice U)
    (half_pos hε))
  exact ((hT.mul hU).upperPrice_le).trans_eq (by ring)

/-- The upper price of a Kronecker power is at most the power times the upper price. -/
theorem upperPrice_npowRec_le (T : CoordTensor K S) (n : ℕ) :
    upperPrice (npowRec n T) ≤ n * upperPrice T := by
  induction n with
  | zero =>
    rw [npowRec, upperPrice_eq_zero_of_restrictLE_one (restrictLE_refl 1), Nat.cast_zero,
      zero_mul]
  | succ n ih =>
    rw [npowRec, Nat.cast_succ, add_one_mul]
    exact (upperPrice_mul_le _ _).trans (add_le_add_left ih _)

/-! ### Widths -/

namespace IsWidth

variable {A B : Set X} {w w' : ℝ}

/-- A width is nonnegative. -/
theorem nonneg (h : IsWidth K A w) : 0 ≤ w :=
  h.1

/-- Every number above a width is a width. -/
theorem mono (h : IsWidth K A w) (hw : w ≤ w') : IsWidth K A w' :=
  ⟨h.1.trans hw, fun S hS hSA q hq => (h.2 S hS hSA q hq).trans
    (mul_le_mul_of_nonneg_right hw (Real.logb_nonneg one_lt_two (by exact_mod_cast hq)))⟩

/-- A width of a set is a width of each of its subsets. -/
theorem subset (h : IsWidth K A w) (hBA : B ⊆ A) : IsWidth K B w :=
  ⟨h.1, fun S hS hSB q hq => h.2 S hS (hSB.trans hBA) q hq⟩

end IsWidth

/-- **Every finite set of sites has the width `∑_{a ∈ A} d(a, s)`**, for every site `s`: a label on
`S ⊆ A` is carried by the star of wires from `s` to the sites of `S`. -/
theorem isWidth_sum_dist (A : Finset X) (s : X) : IsWidth K (A : Set X) (∑ a ∈ A, dist a s) := by
  refine ⟨Finset.sum_nonneg fun _ _ => dist_nonneg, fun S _ hSA q hq => ?_⟩
  have hΔ : (diagonal (fun _ : S => q) (1 : Fin q → K)).restrictLE (Nat.unaryCast q) := by
    rw [diagonal_one_eq_unaryCast]
  refine ((hasAsymptoticSupply_of_restrictLE_unaryCast s hΔ).upperPrice_le).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.coe_subset.1 hSA) fun _ _ _ => dist_nonneg)
    (Real.logb_nonneg one_lt_two (by exact_mod_cast hq))

/-- **A pair of sites has the width of its distance.** -/
theorem isWidth_pair (a b : X) : IsWidth K ({a, b} : Set X) (dist a b) := by
  have h := isWidth_sum_dist (K := K) {a, b} a
  rw [Finset.coe_pair] at h
  rcases eq_or_ne a b with rfl | hab
  · simpa using h
  · rwa [Finset.sum_pair hab, dist_self, zero_add, dist_comm] at h

end TauCeti
