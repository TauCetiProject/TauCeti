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
  of `q ≥ 1` letters. Its tensor (`TauCeti.Wire.tensor`) is the label `Δ_{a, b}(q)`, the diagonal
  tensor with one index of dimension `q` at each site of `{a, b}` and coordinate `1` where all
  indices agree, padded to `S` with sites of dimension `1`. For `a ≠ b` it is the wire `E_ab(q)`,
  the `q × q` identity matrix; for `a = b` it is a vector with all coordinates `1`. The cost of the
  wire (`TauCeti.Wire.cost`) is `d(a, b) · log₂ q`.
* A *wire system* on `S` (`TauCeti.WireSystem`) is a finite list of wires. Its tensor is the
  Kronecker product of the tensors of its wires, and its cost the sum of their costs. Its
  coordinate where all indices are `0` is `1` (`TauCeti.WireSystem.exists_coeff_tensor_eq_one`),
  so over a nontrivial semiring its Kronecker powers are not zero
  (`TauCeti.WireSystem.coeff_npowRec_tensor_ne_zero`).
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
* *The format bound.* For every site `s`, `T` has an exact supply of cost
  `∑_{t ∈ S} d(t, s) · log₂ (T.dim t)` (`TauCeti.hasExactSupply_sum_dist_mul_logb_dim`): the star of
  wires from `s` to the sites `t` of `S`, with `T.dim t` letters each, carries every index to `s`,
  where the coordinates of `T` are read off. So this cost bounds the upper price
  (`TauCeti.upperPrice_le_sum_dist_mul_logb_dim`), and every finite set `A` has the width
  `∑_{a ∈ A} d(a, s)` (`TauCeti.isWidth_sum_dist`); in particular `{a, b}` has the width `d(a, b)`
  (`TauCeti.isWidth_pair`).
* *The rank bound.* If `T` is a restriction of the unit tensor `⟨r⟩`, the format bound for `⟨r⟩`
  gives `T` an exact supply of cost `(∑_{t ∈ S} d(t, s)) · log₂ r`
  (`TauCeti.hasExactSupply_of_restrictLE_unaryCast`). Hence
  `upperPrice T ≤ (∑_{t ∈ S} d(t, s)) · log₂ R(T)` with `R(T)` the tensor rank
  (`TauCeti.upperPrice_le_mul_logb_tensorRank`), and `upperPrice T ≤ d(a, b) · log₂ R(T)` on two
  sites `a`, `b` (`TauCeti.upperPrice_pair_le`). A restriction of the unit tensor `1` has upper
  price `0` (`TauCeti.upperPrice_eq_zero_of_restrictLE_one`); for nonempty `S` these are the tensors
  of rank at most one.
* *Monotonicity.* Restriction does not raise the upper price
  (`TauCeti.upperPrice_le_of_restrictLE`): exact supplies, short supplies and asymptotic supplies
  pass to restrictions, summand by summand, since padding preserves restriction
  (`TauCeti.CoordTensor.restrictLE.pad`).
* *Subadditivity.* The upper price of a Kronecker product is at most the sum of the upper
  prices (`TauCeti.upperPrice_mul_le`): the wire systems are appended and the sums are multiplied
  out. Hence `upperPrice (npowRec n T) ≤ n · upperPrice T` (`TauCeti.upperPrice_npowRec_le`), and
  more generally a Kronecker product of `n` tensors of the format of `T`, in the format of
  `npowRec n T`, has upper price at most the sum of theirs
  (`TauCeti.upperPrice_prod_npowRecIndex_le`).
* *Padding.* Supplies and the upper price do not change when `T` is padded with sites of
  dimension `1` (`TauCeti.hasExactSupply_pad_iff`, `TauCeti.hasShortSupply_pad_iff`,
  `TauCeti.hasAsymptoticSupply_pad_iff`, `TauCeti.upperPrice_pad`), so the upper price of a placed
  tensor does not depend on the finite set of sites on which its grouped tensor is viewed.

The upper price is nonnegative (`TauCeti.upperPrice_nonneg`). If `X` is nonempty, every tensor has
an asymptotic supply, by the format bound (`TauCeti.exists_hasAsymptoticSupply`), and the infimum is
attained (`TauCeti.hasAsymptoticSupply_upperPrice`). If `X` is empty, a scalar may have no
asymptotic supply (over `ℚ`, the scalar `2` has none), and its upper price is `0` by the convention
`sInf ∅ = 0`. So the upper price of a tensor on the empty set of sites is always `0`
(`TauCeti.upperPrice_eq_zero_of_isEmpty`), partly by this convention.

## Main definitions

* `TauCeti.Wire`, `TauCeti.WireSystem`: wires and wire systems on a finite set of sites, with
  their tensors and costs.
* `TauCeti.HasExactSupply`, `TauCeti.HasShortSupply`, `TauCeti.HasAsymptoticSupply`: exact, short
  and asymptotic supplies.
* `TauCeti.upperPrice`: the upper price.
* `TauCeti.IsWidth`: widths of sets of sites.

## Main results

* `TauCeti.hasAsymptoticSupply_iff_upperPrice_le`: for nonempty `X`, the costs of the asymptotic
  supplies are the numbers that are at least the upper price.
* `TauCeti.HasExactSupply.upperPrice_le`, `TauCeti.WireSystem.upperPrice_tensor_le`: the upper
  price is at most the cost of an exact supply, and that of a wire system.
* `TauCeti.hasExactSupply_sum_dist_mul_logb_dim`, `TauCeti.upperPrice_le_sum_dist_mul_logb_dim`:
  the format bound.
* `TauCeti.upperPrice_le_mul_logb_tensorRank`, `TauCeti.upperPrice_pair_le`: the upper price is at
  most the cost of a star of wires carrying the tensor rank.
* `TauCeti.upperPrice_eq_zero_of_restrictLE_one`: restrictions of the unit tensor `1` have upper
  price `0`.
* `TauCeti.upperPrice_le_of_restrictLE`: the upper price is monotone under restriction.
* `TauCeti.upperPrice_mul_le`, `TauCeti.upperPrice_npowRec_le`,
  `TauCeti.upperPrice_prod_npowRecIndex_le`: the upper price is subadditive under the Kronecker
  product, and its consequences for powers and for products of tensors of one format.
* `TauCeti.upperPrice_pad`: padding does not change the upper price.
* `TauCeti.isWidth_sum_dist`, `TauCeti.isWidth_pair`: widths of finite sets and of pairs.

## References

* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint dated November 24,
  2026, in the repository [openai/math](https://github.com/openai/math); not peer reviewed. The text
  uses wires, restrictions and ordinary sums (Sections 2.1–2.2, pp. 7–9), and does not define
  supplies or upper prices. Its bound (2.1), p. 8, reads a label off the wires of a tree. The
  accompanying formal library defines wire systems with their cost, exact and short supplies, the
  asymptotic supply bound and widths, for tensors over `ℂ`, as `Wires`, `Supply`, `ShortSupply`,
  `TP` and `Width` in the file `lean/OAI/NumberTheory/Transcendence/Tensor/Price.lean`.
-/

public section

open Filter
open scoped Matrix

namespace TauCeti

open CoordTensor

variable {X : Type*}

/-! ### Wires and wire systems -/

/-- A wire on a finite set `S` of sites: two endpoints in `S` and an alphabet of `size ≥ 1`
letters. -/
@[ext]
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

/-- The tensor of a wire is the label on its endpoints, padded to `S`. -/
theorem tensor_def [DecidableEq X] (K : Type*) [CommSemiring K] (w : Wire S) :
    w.tensor K =
      CoordTensor.pad w.pair_subset (diagonal (fun _ => w.size) (1 : Fin w.size → K)) :=
  (rfl)

/-- The tensor of a wire has dimension `size` at the endpoints and dimension `1` elsewhere. -/
@[simp]
theorem dim_tensor [DecidableEq X] (K : Type*) [CommSemiring K] (w : Wire S) (u : S) :
    (w.tensor K).dim u = if u = w.src ∨ u = w.tgt then w.size else 1 := by
  rw [tensor_def]
  split_ifs with hu
  · rw [dim_pad_of_mem _ _ (by simpa using hu), dim_diagonal]
  · rw [dim_pad_of_notMem _ _ (by simpa using hu)]

/-- The coordinate of the tensor of a wire is `1` where the indices at the two endpoints agree, and
`0` elsewhere. -/
@[simp]
theorem coeff_tensor [DecidableEq X] (K : Type*) [CommSemiring K] (w : Wire S)
    (x : ∀ u, Fin ((w.tensor K).dim u)) :
    (w.tensor K).coeff x = if (x w.src : ℕ) = x w.tgt then 1 else 0 := by
  rw [coeff_eq_of_eq (w.tensor_def K), coeff_pad,
    coeff_diagonal_eq_ite _ ⟨w.src, Finset.mem_insert_self _ _⟩]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · simpa using (h ⟨w.tgt, by simp⟩).symm
  · rintro ⟨v, hv⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rfl
    · obtain rfl := Finset.mem_singleton.1 hv
      simpa using h.symm

/-- The tensor of a wire has a coordinate `1`: the one where all indices are `0`. -/
theorem exists_coeff_tensor_eq_one [DecidableEq X] (K : Type*) [CommSemiring K] (w : Wire S) :
    ∃ x, (w.tensor K).coeff x = 1 := by
  have hpos (u : S) : 0 < (w.tensor K).dim u := by
    rw [dim_tensor]
    split_ifs
    exacts [w.one_le_size, one_pos]
  exact ⟨fun u => ⟨0, hpos u⟩, by simp⟩

/-- The cost of a wire: the distance of its endpoints times `log₂` of the size of its alphabet. -/
noncomputable def cost [PseudoMetricSpace X] (w : Wire S) : ℝ :=
  dist (w.src : X) w.tgt * Real.logb 2 w.size

/-- The cost of a wire is the distance of its endpoints times `log₂` of the size of its
alphabet. -/
theorem cost_def [PseudoMetricSpace X] (w : Wire S) :
    w.cost = dist (w.src : X) w.tgt * Real.logb 2 w.size :=
  (rfl)

/-- A wire costs a nonnegative amount, since its alphabet is nonempty. -/
theorem cost_nonneg [PseudoMetricSpace X] (w : Wire S) : 0 ≤ w.cost :=
  mul_nonneg dist_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast w.one_le_size))

/-- The same wire on a larger set of sites. -/
def pad (h : S ⊆ S') (w : Wire S) : Wire S' :=
  ⟨⟨w.src, h w.src.property⟩, ⟨w.tgt, h w.tgt.property⟩, w.size, w.one_le_size⟩

/-- Moving a wire to a larger set of sites keeps its endpoints and its alphabet. -/
theorem pad_def (h : S ⊆ S') (w : Wire S) :
    w.pad h =
      ⟨⟨w.src, h w.src.property⟩, ⟨w.tgt, h w.tgt.property⟩, w.size, w.one_le_size⟩ :=
  (rfl)

/-- Moving a wire to a larger set of sites keeps its first endpoint. -/
@[simp]
theorem coe_src_pad (h : S ⊆ S') (w : Wire S) : ((w.pad h).src : X) = w.src := by
  rw [pad_def]

/-- Moving a wire to a larger set of sites keeps its second endpoint. -/
@[simp]
theorem coe_tgt_pad (h : S ⊆ S') (w : Wire S) : ((w.pad h).tgt : X) = w.tgt := by
  rw [pad_def]

/-- Moving a wire to a larger set of sites keeps its alphabet. -/
@[simp]
theorem size_pad (h : S ⊆ S') (w : Wire S) : (w.pad h).size = w.size := by
  rw [pad_def]

/-- Moving a wire to a larger set of sites pads its tensor. -/
@[simp]
theorem tensor_pad [DecidableEq X] (K : Type*) [CommSemiring K] (h : S ⊆ S') (w : Wire S) :
    (w.pad h).tensor K = CoordTensor.pad h (w.tensor K) := by
  rw [pad_def, tensor_def, tensor_def, pad_pad]

/-- Moving a wire to a larger set of sites does not change its cost. -/
@[simp]
theorem cost_pad [PseudoMetricSpace X] (h : S ⊆ S') (w : Wire S) : (w.pad h).cost = w.cost := by
  simp [cost_def]

end Wire

/-- A wire system on a finite set `S` of sites: a finite list of wires on `S`. -/
@[ext]
structure WireSystem (S : Finset X) where
  /-- The wires. -/
  wires : List (Wire S)

namespace WireSystem

variable {S S' : Finset X}

/-- The tensor of a wire system: the Kronecker product of the tensors of its wires. -/
def tensor [DecidableEq X] (K : Type*) [CommSemiring K] (𝒲 : WireSystem S) : CoordTensor K S :=
  (𝒲.wires.map (Wire.tensor K)).prod

/-- The tensor of a wire system is the Kronecker product of the tensors of its wires. -/
theorem tensor_def [DecidableEq X] (K : Type*) [CommSemiring K] (𝒲 : WireSystem S) :
    𝒲.tensor K = (𝒲.wires.map (Wire.tensor K)).prod :=
  (rfl)

/-- The dimension of the tensor of a wire system at a site is the product of the alphabet sizes of
the wires with an endpoint there. -/
@[simp]
theorem dim_tensor [DecidableEq X] (K : Type*) [CommSemiring K] (𝒲 : WireSystem S) (u : S) :
    (𝒲.tensor K).dim u =
      (𝒲.wires.map fun w => if u = w.src ∨ u = w.tgt then w.size else 1).prod := by
  rw [tensor_def]
  induction 𝒲.wires with
  | nil => simp
  | cons w ws ih => simp [ih]

/-- The cost of a wire system: the sum of the costs of its wires. -/
noncomputable def cost [PseudoMetricSpace X] (𝒲 : WireSystem S) : ℝ :=
  (𝒲.wires.map Wire.cost).sum

/-- The cost of a wire system is the sum of the costs of its wires. -/
theorem cost_def [PseudoMetricSpace X] (𝒲 : WireSystem S) :
    𝒲.cost = (𝒲.wires.map Wire.cost).sum :=
  (rfl)

/-- A wire system costs a nonnegative amount. -/
theorem cost_nonneg [PseudoMetricSpace X] (𝒲 : WireSystem S) : 0 ≤ 𝒲.cost :=
  List.sum_nonneg fun _ hc => by
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hc
    exact w.cost_nonneg

/-- The wire system with no wires has the unit tensor. -/
@[simp]
theorem tensor_mk_nil [DecidableEq X] (K : Type*) [CommSemiring K] :
    (⟨[]⟩ : WireSystem S).tensor K = 1 := by
  rw [tensor_def, List.map_nil, List.prod_nil]

/-- The wire system with no wires costs nothing. -/
@[simp]
theorem cost_mk_nil [PseudoMetricSpace X] : (⟨[]⟩ : WireSystem S).cost = 0 := by
  rw [cost_def, List.map_nil, List.sum_nil]

/-- Adding a wire multiplies the tensor by the tensor of the wire. -/
@[simp]
theorem tensor_mk_cons [DecidableEq X] (K : Type*) [CommSemiring K] (w : Wire S)
    (ws : List (Wire S)) :
    (⟨w :: ws⟩ : WireSystem S).tensor K = w.tensor K * (⟨ws⟩ : WireSystem S).tensor K := by
  rw [tensor_def, tensor_def, List.map_cons, List.prod_cons]

/-- Adding a wire adds its cost. -/
@[simp]
theorem cost_mk_cons [PseudoMetricSpace X] (w : Wire S) (ws : List (Wire S)) :
    (⟨w :: ws⟩ : WireSystem S).cost = w.cost + (⟨ws⟩ : WireSystem S).cost := by
  rw [cost_def, cost_def, List.map_cons, List.sum_cons]

/-- The tensor of a wire system has a coordinate `1`: the one where all indices are `0`. -/
theorem exists_coeff_tensor_eq_one [DecidableEq X] (K : Type*) [CommSemiring K]
    (𝒲 : WireSystem S) : ∃ x, (𝒲.tensor K).coeff x = 1 := by
  obtain ⟨ws⟩ := 𝒲
  induction ws with
  | nil =>
    rw [tensor_mk_nil]
    exact ⟨fun _ => ⟨0, Nat.one_pos⟩, coeff_one _⟩
  | cons w ws ih =>
    obtain ⟨x, hx⟩ := w.exists_coeff_tensor_eq_one K
    obtain ⟨y, hy⟩ := ih
    rw [tensor_mk_cons]
    exact ⟨fun u => finProdFinEquiv (x u, y u), by
      simp only [coeff_mul, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv, hx, hy,
        mul_one]⟩

/-- Over a nontrivial semiring, the Kronecker powers of the tensor of a wire system are not
zero. -/
theorem coeff_npowRec_tensor_ne_zero [DecidableEq X] (K : Type*) [CommSemiring K] [Nontrivial K]
    (𝒲 : WireSystem S) (n : ℕ) : (npowRec n (𝒲.tensor K)).coeff ≠ 0 := by
  obtain ⟨x, hx⟩ := 𝒲.exists_coeff_tensor_eq_one K
  obtain ⟨y, hy⟩ := exists_coeff_npowRec_eq_pow (𝒲.tensor K) n x
  exact Function.ne_iff.2 ⟨y, by rw [hy, hx, one_pow]; exact one_ne_zero⟩

/-- The wire system with the wires of two wire systems. -/
instance : Append (WireSystem S) :=
  ⟨fun 𝒲 𝒲' => ⟨𝒲.wires ++ 𝒲'.wires⟩⟩

/-- The wires of the union of two wire systems. -/
@[simp]
theorem wires_append (𝒲 𝒲' : WireSystem S) : (𝒲 ++ 𝒲').wires = 𝒲.wires ++ 𝒲'.wires :=
  (rfl)

/-- The union of two wire systems given by lists of wires is given by the appended list. -/
@[simp]
theorem mk_append_mk (ws ws' : List (Wire S)) :
    (⟨ws⟩ ++ ⟨ws'⟩ : WireSystem S) = ⟨ws ++ ws'⟩ :=
  (rfl)

/-- The cost of the union of two wire systems is the sum of their costs. -/
@[simp]
theorem cost_append [PseudoMetricSpace X] (𝒲 𝒲' : WireSystem S) :
    (𝒲 ++ 𝒲').cost = 𝒲.cost + 𝒲'.cost := by
  simp [cost_def]

/-- The tensor of the union of two wire systems is the Kronecker product of their tensors, up to
equivalence. -/
theorem antisymmRel_restrictLE_tensor_append [DecidableEq X] (K : Type*) [CommSemiring K]
    (𝒲 𝒲' : WireSystem S) :
    AntisymmRel restrictLE ((𝒲 ++ 𝒲').tensor K) (𝒲.tensor K * 𝒲'.tensor K) := by
  obtain ⟨ws⟩ := 𝒲
  obtain ⟨ws'⟩ := 𝒲'
  induction ws with
  | nil => rw [mk_append_mk, List.nil_append, tensor_mk_nil, one_mul]
  | cons w ws ih =>
    rw [mk_append_mk] at ih
    rw [mk_append_mk, List.cons_append, tensor_mk_cons, tensor_mk_cons]
    exact (antisymmRel_restrictLE_mul_congr (.refl _ _) ih).trans
      (antisymmRel_restrictLE_mul_assoc _ _ _).symm

/-- The same wire system on a larger set of sites. -/
def pad (h : S ⊆ S') (𝒲 : WireSystem S) : WireSystem S' :=
  ⟨𝒲.wires.map (Wire.pad h)⟩

/-- Moving a wire system to a larger set of sites moves each of its wires. -/
@[simp]
theorem wires_pad (h : S ⊆ S') (𝒲 : WireSystem S) :
    (𝒲.pad h).wires = 𝒲.wires.map (Wire.pad h) :=
  (rfl)

/-- Moving a wire system to a larger set of sites pads its tensor. -/
@[simp]
theorem tensor_pad [DecidableEq X] (K : Type*) [CommSemiring K] (h : S ⊆ S') (𝒲 : WireSystem S) :
    (𝒲.pad h).tensor K = CoordTensor.pad h (𝒲.tensor K) := by
  rw [tensor_def, tensor_def, wires_pad]
  induction 𝒲.wires with
  | nil => simp only [List.map_nil, List.prod_nil, pad_one]
  | cons w ws ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih,
      Wire.tensor_pad, pad_mul]

/-- Moving a wire system to a larger set of sites does not change its cost. -/
@[simp]
theorem cost_pad [PseudoMetricSpace X] (h : S ⊆ S') (𝒲 : WireSystem S) :
    (𝒲.pad h).cost = 𝒲.cost := by
  simp [cost_def, Function.comp_def]

end WireSystem

/-! ### Supplies and the upper price -/

variable [DecidableEq X] [PseudoMetricSpace X] {K : Type*} [CommSemiring K] {S : Finset X}

/-- An exact supply of cost `p` of a tensor `T` on a finite set `S` of sites: on some finite
`S' ⊇ S`, the padding of `T` is a restriction of the tensor of a wire system on `S'` of cost at
most `p`. -/
def HasExactSupply (T : CoordTensor K S) (p : ℝ) : Prop :=
  ∃ (S' : Finset X) (h : S ⊆ S') (𝒲 : WireSystem S'), 𝒲.cost ≤ p ∧
    (CoordTensor.pad h T).restrictLE (𝒲.tensor K)

/-- An exact supply, unfolded. -/
theorem hasExactSupply_iff {T : CoordTensor K S} {p : ℝ} :
    HasExactSupply T p ↔ ∃ (S' : Finset X) (h : S ⊆ S') (𝒲 : WireSystem S'), 𝒲.cost ≤ p ∧
      (CoordTensor.pad h T).restrictLE (𝒲.tensor K) :=
  Iff.rfl

/-- A short supply of cost `p` with `r` bits of a tensor `T`: `T` is an ordinary sum,
coordinatewise, of at most `2 ^ r` tensors of its format, each with an exact supply of cost `p`. -/
def HasShortSupply (T : CoordTensor K S) (p r : ℝ) : Prop :=
  ∃ (m : ℕ) (f : Fin m → (∀ s, Fin (T.dim s)) → K), (m : ℝ) ≤ 2 ^ r ∧ T.coeff = ∑ k, f k ∧
    ∀ k, HasExactSupply (⟨T.dim, f k⟩ : CoordTensor K S) p

/-- A short supply, unfolded. -/
theorem hasShortSupply_iff {T : CoordTensor K S} {p r : ℝ} :
    HasShortSupply T p r ↔ ∃ (m : ℕ) (f : Fin m → (∀ s, Fin (T.dim s)) → K), (m : ℝ) ≤ 2 ^ r ∧
      T.coeff = ∑ k, f k ∧ ∀ k, HasExactSupply (⟨T.dim, f k⟩ : CoordTensor K S) p :=
  Iff.rfl

/-- An asymptotic supply of cost `p ≥ 0` of a tensor `T`: for every `ε > 0` and all large `n`, the
Kronecker power `npowRec n T` has a short supply of cost `(p + ε) n` with `ε n` bits. -/
def HasAsymptoticSupply (T : CoordTensor K S) (p : ℝ) : Prop :=
  0 ≤ p ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, HasShortSupply (npowRec n T) ((p + ε) * n) (ε * n)

/-- An asymptotic supply, unfolded. -/
theorem hasAsymptoticSupply_iff {T : CoordTensor K S} {p : ℝ} :
    HasAsymptoticSupply T p ↔ 0 ≤ p ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, HasShortSupply (npowRec n T) ((p + ε) * n) (ε * n) :=
  Iff.rfl

/-- The upper price of a tensor `T`: the infimum of the costs of its asymptotic supplies. It is `0`,
the infimum of the empty set in `ℝ`, if `T` has no asymptotic supply; this happens only if the space
`X` of sites is empty (`TauCeti.exists_hasAsymptoticSupply`). -/
noncomputable def upperPrice (T : CoordTensor K S) : ℝ :=
  sInf {p : ℝ | HasAsymptoticSupply T p}

/-- The upper price is the infimum of the costs of the asymptotic supplies. -/
theorem upperPrice_def (T : CoordTensor K S) :
    upperPrice T = sInf {p : ℝ | HasAsymptoticSupply T p} :=
  (rfl)

variable (K) in
/-- A number `w ≥ 0` is a width of a set `A` of sites when, on every nonempty finite `S ⊆ A` and
for every `q ≥ 1`, the label `Δ_S(q)`, with one index of dimension `q` at every site of `S` and
coordinate `1` where all indices agree, has upper price at most `w · log₂ q`. -/
def IsWidth (A : Set X) (w : ℝ) : Prop :=
  0 ≤ w ∧ ∀ S : Finset X, S.Nonempty → (S : Set X) ⊆ A → ∀ q : ℕ, 1 ≤ q →
    upperPrice (diagonal (fun _ : S => q) (1 : Fin q → K)) ≤ w * Real.logb 2 q

/-- A width, unfolded. -/
theorem isWidth_iff {A : Set X} {w : ℝ} :
    IsWidth K A w ↔ 0 ≤ w ∧ ∀ S : Finset X, S.Nonempty → (S : Set X) ⊆ A → ∀ q : ℕ, 1 ≤ q →
      upperPrice (diagonal (fun _ : S => q) (1 : Fin q → K)) ≤ w * Real.logb 2 q :=
  Iff.rfl

/-! ### Exact supplies -/

/-- A restriction of the unit tensor `1` has an exact supply of cost `0`, that of the wire system
with no wires. -/
theorem hasExactSupply_of_restrictLE_one {T : CoordTensor K S} (hT : T.restrictLE 1) :
    HasExactSupply T 0 :=
  ⟨S, subset_refl S, ⟨[]⟩, WireSystem.cost_mk_nil.le, by rwa [pad_refl, WireSystem.tensor_mk_nil]⟩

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
    rw [npowRec.eq_1, Nat.cast_zero, zero_mul]
    exact hasExactSupply_of_restrictLE_one (restrictLE_refl 1)
  | succ n ih =>
    rw [npowRec.eq_2, Nat.cast_succ, add_one_mul]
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

/-- **Padding does not change exact supplies.** -/
@[simp]
theorem hasExactSupply_pad_iff {S' : Finset X} (h : S ⊆ S') {T : CoordTensor K S} {p : ℝ} :
    HasExactSupply (CoordTensor.pad h T) p ↔ HasExactSupply T p := by
  -- A supply of the padding to `S'` is one of `T`; a supply of `T` on `S''` gives one of the
  -- padding on `S'' ∪ S'`.
  refine ⟨fun ⟨S'', h', 𝒲, hc, hr⟩ => ⟨S'', h.trans h', 𝒲, hc, by rwa [pad_pad] at hr⟩,
    fun ⟨S'', h', 𝒲, hc, hr⟩ => ⟨S'' ∪ S', Finset.subset_union_right,
      𝒲.pad Finset.subset_union_left, by rwa [WireSystem.cost_pad], ?_⟩⟩
  have hr' := hr.pad (Finset.subset_union_left : S'' ⊆ S'' ∪ S')
  rw [pad_pad] at hr'
  rwa [pad_pad, WireSystem.tensor_pad]

omit [PseudoMetricSpace X] in
/-- The coordinates of a wire: if every site `u` holds a letter `y u`, mapped to the index
`e u (y u)`, the coordinate is `1` where the letters at the two endpoints agree. -/
private theorem exists_coeff_wire_tensor (w : Wire S) :
    ∃ e : ∀ u, Fin w.size → Fin ((w.tensor K).dim u), ∀ y : S → Fin w.size,
      (w.tensor K).coeff (fun u => e u (y u)) = if y w.src = y w.tgt then 1 else 0 := by
  refine ⟨fun u i => if hu : u = w.src ∨ u = w.tgt then Fin.cast (by simp [hu]) i
    else Fin.cast (by simp [hu]) (0 : Fin 1), fun y => ?_⟩
  simp [Fin.ext_iff]

omit [PseudoMetricSpace X] in
/-- The coordinates of the star of wires from `s` to the sites `t` of a list `L`, with `q t` letters
each: if every site `u` holds a tuple `Y u` of letters, mapped to the index `e u (Y u)`, the
coordinate is `1` where, for every `t` in `L`, the tuples at `s` and at `t` have the same letter
at `t`. -/
private theorem exists_coeff_tensor_star (s : S) (q : S → ℕ) (hq : ∀ t, 1 ≤ q t) (L : List S) :
    ∃ e : ∀ u, (∀ t, Fin (q t)) →
        Fin ((WireSystem.tensor K ⟨L.map fun t => ⟨s, t, q t, hq t⟩⟩).dim u),
      ∀ Y : S → ∀ t, Fin (q t),
        (WireSystem.tensor K ⟨L.map fun t => ⟨s, t, q t, hq t⟩⟩).coeff (fun u => e u (Y u)) =
          if ∀ t ∈ L, Y s t = Y t t then 1 else 0 := by
  induction L with
  | nil =>
    rw [List.map_nil, WireSystem.tensor_mk_nil]
    exact ⟨fun u _ => Fin.cast (dim_one u).symm 0, fun Y => by simp⟩
  | cons t L ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := exists_coeff_wire_tensor (K := K) ⟨s, t, q t, hq t⟩
    rw [List.map_cons, WireSystem.tensor_mk_cons]
    refine ⟨fun u y => finProdFinEquiv (e' u (y t), e u y), fun Y => ?_⟩
    simp only [coeff_mul, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv]
    rw [he, he' fun u => Y u t]
    simp only [List.forall_mem_cons, ite_and, ite_mul, one_mul, zero_mul]

omit [PseudoMetricSpace X] in
/-- A tensor `T` on `S` with positive dimensions is a restriction of the tensor of the star of wires
from a site `s ∈ S` to all sites `t` of `S`, with `T.dim t` letters each. -/
private theorem restrictLE_tensor_star (T : CoordTensor K S) (s : S) (hq : ∀ t, 1 ≤ T.dim t) :
    T.restrictLE (WireSystem.tensor K
      ⟨(Finset.univ.toList : List S).map fun t => ⟨s, t, T.dim t, hq t⟩⟩) := by
  obtain ⟨e, he⟩ := exists_coeff_tensor_star (K := K) s T.dim hq Finset.univ.toList
  let E := Fintype.equivFin (∀ t, Fin (T.dim t))
  -- `P` is the star with a full index tuple of `T` at every site.
  let P : CoordTensor K S := ⟨fun _ => Fintype.card (∀ t, Fin (T.dim t)),
    fun Y => if ∀ t, E.symm (Y s) t = E.symm (Y t) t then 1 else 0⟩
  refine restrictLE.trans (t := P) ?_ (restrictLE_of_coeff_eq (fun u i => e u (E.symm i))
    fun Y => (Eq.trans (he _) (by simp [P])).symm)
  -- At `u ≠ s` an index `i` of `T` selects the tuple with entry `i` at `u` and `0` elsewhere.
  -- At `s` the tuples `y` with `y s = i` are summed with the coefficients `T.coeff y`.
  let y₀ (u : S) (i : Fin (T.dim u)) : ∀ t, Fin (T.dim t) :=
    Function.update (fun t => ⟨0, hq t⟩) u i
  let A (u : S) : Matrix (Fin (T.dim u)) (Fin (P.dim u)) K := Matrix.of fun i j =>
    if u = s then if E.symm j u = i then T.coeff (E.symm j) else 0
    else if j = E (y₀ u i) then 1 else 0
  refine restrictLE_iff.2 ⟨A, funext fun x => ?_⟩
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (fun u => if u = s then E x else E (y₀ u (x u)))]
  · rw [Matrix.kroneckerPi_apply, Fintype.prod_eq_single s fun u hu => by simp [A, hu]]
    have hP (t : S) : E.symm (if t = s then E x else E (y₀ t (x t))) t = x t := by
      split_ifs <;> simp [y₀]
    simp [A, P, hP]
  · intro Y _ hY
    by_contra h
    rw [Matrix.kroneckerPi_apply] at h
    have hprod := left_ne_zero_of_mul h
    have hP : ∀ t, E.symm (Y s) t = E.symm (Y t) t := by
      by_contra hc
      exact right_ne_zero_of_mul h (ite_eq_right hc)
    have hne (u : S) (hu : u ≠ s) : Y u = E (y₀ u (x u)) := by
      by_contra hc
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ u) (by simp [A, hu, hc]))
    have hs : E.symm (Y s) s = x s := by
      by_contra hc
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ s) (by simp [A, hc]))
    refine hY (funext fun u => ?_)
    split_ifs with hu
    · subst hu
      refine E.symm_apply_eq.1 (funext fun t => ?_)
      rcases eq_or_ne t u with rfl | ht
      · exact hs
      · simp [hP t, hne t ht, y₀]
    · exact hne u hu
  · simp

/-- **The format bound.** For every site `s`, a tensor `T` on `S` has an exact supply of cost
`∑_{t ∈ S} d(t, s) · log₂ (T.dim t)`, that of the star of wires from `s` to the sites `t` of `S`
with `T.dim t` letters each. -/
theorem hasExactSupply_sum_dist_mul_logb_dim (T : CoordTensor K S) (s : X) :
    HasExactSupply T (∑ t : S, dist (t : X) s * Real.logb 2 (T.dim t)) := by
  -- Pad `T` to a set of sites with `s`; the wire from `s` to itself costs nothing.
  have hS : S ⊆ insert s S := Finset.subset_insert s S
  let s' : ↥(insert s S) := ⟨s, Finset.mem_insert_self s S⟩
  let T' := CoordTensor.pad hS T
  have hcost : ∑ t : ↥(insert s S), dist (t : X) s * Real.logb 2 (T'.dim t) =
      ∑ t : S, dist (t : X) s * Real.logb 2 (T.dim t) := by
    refine (Fintype.sum_of_injective (Subtype.map id hS)
      (Subtype.map_injective hS Function.injective_id) _ _ (fun t ht => ?_) fun t => ?_).symm
    · have ht' : (t : X) ∉ S := fun h => ht ⟨⟨t, h⟩, rfl⟩
      simp [T', ht']
    · simp [T']
  rw [← hasExactSupply_pad_iff hS, ← hcost]
  by_cases hq : ∀ t, 1 ≤ T'.dim t
  · refine ⟨_, subset_rfl, _, le_of_eq ?_, by rw [pad_refl]; exact restrictLE_tensor_star T' s' hq⟩
    simp [WireSystem.cost_def, Wire.cost_def, Function.comp_def, s', dist_comm]
  · -- A tensor with a dimension `0` has no coordinates, so it is a restriction of `1`.
    push Not at hq
    obtain ⟨t, ht⟩ := hq
    have : Nonempty ↥(insert s S) := ⟨s'⟩
    have h0 : T'.coeff = 0 := funext fun x => absurd (x t).isLt (by omega)
    refine (hasExactSupply_of_restrictLE_one
      ((restrictLE_zero_iff.2 h0).trans (zero_restrictLE 1))).mono (Finset.sum_nonneg fun t _ => ?_)
    rw [← Real.log_div_log]
    exact mul_nonneg dist_nonneg
      (div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg one_le_two))

/-- **The rank bound.** If `T` is a restriction of the unit tensor `⟨r⟩`, then for every site `s`,
`T` has an exact supply of cost `(∑_{t ∈ S} d(t, s)) · log₂ r`. -/
theorem hasExactSupply_of_restrictLE_unaryCast {T : CoordTensor K S} (s : X) {r : ℕ}
    (hT : T.restrictLE (Nat.unaryCast r)) :
    HasExactSupply T ((∑ t ∈ S, dist t s) * Real.logb 2 r) := by
  have h := (hasExactSupply_sum_dist_mul_logb_dim (Nat.unaryCast r) s).of_restrictLE hT
  simp only [dim_unaryCast] at h
  rwa [← Finset.sum_mul, Finset.sum_coe_sort S fun t => dist t s] at h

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
    (fun s => (x s).modNat), ?_, funext fun x => ?_, fun k => ?_⟩
  · rw [Nat.cast_mul, Real.rpow_add two_pos]
    exact mul_le_mul hm hm' (Nat.cast_nonneg _) (Real.rpow_nonneg zero_le_two _)
  · rw [coeff_mul, hf, hf', Finset.sum_apply, Finset.sum_apply, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type', Finset.sum_apply]
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun k => ?_
    rw [Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv]
  · -- Each summand is the Kronecker product of a summand for `T` and one for `U`.
    have h : (⟨(T * U).dim, fun x => f k.divNat (fun s => (x s).divNat) *
        f' k.modNat (fun s => (x s).modNat)⟩ : CoordTensor K S) =
          ⟨T.dim, f k.divNat⟩ * ⟨U.dim, f' k.modNat⟩ :=
      CoordTensor.ext (funext fun s => by simp only [dim_mul]) fun x => by
        simp only [coeff_mul, Fin.cast_eq_self]
    rw [h]
    exact (hs k.divNat).mul (hs' k.modNat)

end HasShortSupply

/-- **Padding does not change short supplies.** -/
@[simp]
theorem hasShortSupply_pad_iff {S' : Finset X} (h : S ⊆ S') {T : CoordTensor K S} {p r : ℝ} :
    HasShortSupply (CoordTensor.pad h T) p r ↔ HasShortSupply T p r := by
  -- The summands of a short supply of the padding are the paddings of those of one of `T`.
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

/-- For every `ε > 0`, the large powers of a tensor with an asymptotic supply of cost `p` have short
supplies of cost `(p + ε) n` with `ε n` bits. -/
theorem eventually_hasShortSupply (hT : HasAsymptoticSupply T p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, HasShortSupply (npowRec n T) ((p + ε) * n) (ε * n) :=
  hT.2 ε hε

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

/-- **Padding does not change asymptotic supplies.** -/
@[simp]
theorem hasAsymptoticSupply_pad_iff {S' : Finset X} (h : S ⊆ S') {T : CoordTensor K S} {p : ℝ} :
    HasAsymptoticSupply (CoordTensor.pad h T) p ↔ HasAsymptoticSupply T p := by
  simp only [HasAsymptoticSupply, ← pad_npowRec, hasShortSupply_pad_iff]

/-- **Padding does not change the upper price.** So the upper price of a placed tensor does not
depend on the finite set of sites on which its grouped tensor is viewed. -/
@[simp]
theorem upperPrice_pad {S' : Finset X} (h : S ⊆ S') (T : CoordTensor K S) :
    upperPrice (CoordTensor.pad h T) = upperPrice T := by
  simp only [upperPrice, hasAsymptoticSupply_pad_iff]

/-- If `X` is nonempty, every tensor has an asymptotic supply. -/
theorem exists_hasAsymptoticSupply [Nonempty X] (T : CoordTensor K S) :
    ∃ p, HasAsymptoticSupply T p :=
  ‹Nonempty X›.elim fun x => ⟨_, (hasExactSupply_sum_dist_mul_logb_dim T x).hasAsymptoticSupply⟩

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

/-- **The infimum is attained.** If `X` is nonempty, the upper price is the cost of an asymptotic
supply. -/
theorem hasAsymptoticSupply_upperPrice [Nonempty X] (T : CoordTensor K S) :
    HasAsymptoticSupply T (upperPrice T) := by
  refine ⟨upperPrice_nonneg T, fun ε hε => ?_⟩
  obtain ⟨p, hp, hpT⟩ := exists_lt_of_csInf_lt (s := {p | HasAsymptoticSupply T p})
    (exists_hasAsymptoticSupply T) (lt_add_of_pos_right (upperPrice T) (half_pos hε))
  filter_upwards [hp.eventually_hasShortSupply (half_pos hε)] with n hn
  exact hn.mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

/-- If `X` is nonempty, the costs of the asymptotic supplies are the numbers that are at least the
upper price. -/
theorem hasAsymptoticSupply_iff_upperPrice_le [Nonempty X] {T : CoordTensor K S} {p : ℝ} :
    HasAsymptoticSupply T p ↔ upperPrice T ≤ p :=
  ⟨HasAsymptoticSupply.upperPrice_le, (hasAsymptoticSupply_upperPrice T).mono⟩

/-- If `X` is nonempty, a number is at most the upper price exactly when it is at most the cost of
every asymptotic supply. -/
theorem le_upperPrice_iff [Nonempty X] {T : CoordTensor K S} {c : ℝ} :
    c ≤ upperPrice T ↔ ∀ p, HasAsymptoticSupply T p → c ≤ p :=
  ⟨fun hc _ hp => hc.trans hp.upperPrice_le, fun h => h _ (hasAsymptoticSupply_upperPrice T)⟩

/-! ### The first rules of the upper price -/

/-- **The format bound for the upper price.** For every site `s`,
`upperPrice T ≤ ∑_{t ∈ S} d(t, s) · log₂ (T.dim t)`. -/
theorem upperPrice_le_sum_dist_mul_logb_dim (T : CoordTensor K S) (s : X) :
    upperPrice T ≤ ∑ t : S, dist (t : X) s * Real.logb 2 (T.dim t) :=
  (hasExactSupply_sum_dist_mul_logb_dim T s).upperPrice_le

/-- On the empty set of sites, every upper price is `0`. If `X` is empty and `T` has no asymptotic
supply, this is the convention `sInf ∅ = 0`. -/
theorem upperPrice_eq_zero_of_isEmpty [IsEmpty S] (T : CoordTensor K S) : upperPrice T = 0 := by
  refine le_antisymm ?_ (upperPrice_nonneg T)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  swap
  · simpa using upperPrice_le_sum_dist_mul_logb_dim T x
  -- With `X` empty there are no wires, so every exact supply is one of cost `0`.
  have h0 {U : CoordTensor K S} {p : ℝ} (hU : HasExactSupply U p) : HasExactSupply U 0 := by
    obtain ⟨S', h, ⟨ws⟩, -, hr⟩ := hU
    obtain rfl : ws = [] := List.eq_nil_iff_forall_not_mem.2 fun w _ => isEmptyElim (w.src : X)
    exact ⟨S', h, ⟨[]⟩, WireSystem.cost_mk_nil.le, hr⟩
  rcases Set.eq_empty_or_nonempty {p | HasAsymptoticSupply T p} with he | ⟨p, hp⟩
  · rw [upperPrice_def, he, Real.sInf_empty]
  refine HasAsymptoticSupply.upperPrice_le ⟨le_rfl, fun ε hε => (hp.2 ε hε).mono fun n hn => ?_⟩
  obtain ⟨m, f, hm, hf, hs⟩ := hn
  exact ⟨m, f, hm, hf, fun k => (h0 (hs k)).mono (by positivity)⟩

/-- **The rank bound for the upper price.** For every site `s`,
`upperPrice T ≤ (∑_{t ∈ S} d(t, s)) · log₂ R(T)`, where `R(T)` is the tensor rank
`TauCeti.CoordTensor.tensorRank` of `T`. -/
theorem upperPrice_le_mul_logb_tensorRank (T : CoordTensor K S) (s : X) :
    upperPrice T ≤ (∑ t ∈ S, dist t s) * Real.logb 2 T.tensorRank := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [upperPrice_eq_zero_of_isEmpty T]
  · have : Nonempty S := hS.to_subtype
    exact (hasExactSupply_of_restrictLE_unaryCast s
      (restrictLE_unaryCast_tensorRank T)).upperPrice_le

/-- **The upper price on two sites is at most the cost of a wire carrying the tensor rank**: a
tensor `T` on two sites `a`, `b` has `upperPrice T ≤ d(a, b) · log₂ R(T)`, where `R(T)` is the
tensor rank `TauCeti.CoordTensor.tensorRank` of `T`. -/
theorem upperPrice_pair_le (a b : X) (T : CoordTensor K ({a, b} : Finset X)) :
    upperPrice T ≤ dist a b * Real.logb 2 T.tensorRank := by
  refine (upperPrice_le_mul_logb_tensorRank T a).trans_eq ?_
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [Finset.sum_pair hab, dist_self, zero_add, dist_comm]

/-- **The restrictions of the unit tensor `1` have upper price `0`.** If `S` is nonempty, these are
the tensors of rank at most one. -/
theorem upperPrice_eq_zero_of_restrictLE_one {T : CoordTensor K S} (hT : T.restrictLE 1) :
    upperPrice T = 0 :=
  le_antisymm (hasExactSupply_of_restrictLE_one hT).upperPrice_le (upperPrice_nonneg T)

/-- The unit tensor has upper price `0`. -/
@[simp]
theorem upperPrice_one : upperPrice (1 : CoordTensor K S) = 0 :=
  upperPrice_eq_zero_of_restrictLE_one (restrictLE_refl 1)

/-- **Monotonicity: restriction does not raise the upper price.** -/
theorem upperPrice_le_of_restrictLE {T U : CoordTensor K S} (hUT : U.restrictLE T) :
    upperPrice U ≤ upperPrice T := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty S := ⟨fun s => isEmptyElim (s : X)⟩
    rw [upperPrice_eq_zero_of_isEmpty U]
    exact upperPrice_nonneg T
  · exact ((hasAsymptoticSupply_upperPrice T).of_restrictLE hUT).upperPrice_le

/-- Equivalent tensors, restrictions of each other, have the same upper price. -/
theorem upperPrice_eq_of_antisymmRel {T U : CoordTensor K S} (h : AntisymmRel restrictLE T U) :
    upperPrice T = upperPrice U :=
  le_antisymm (upperPrice_le_of_restrictLE h.1) (upperPrice_le_of_restrictLE h.2)

/-- **Subadditivity: the upper price is subadditive under the Kronecker product.** -/
theorem upperPrice_mul_le (T U : CoordTensor K S) :
    upperPrice (T * U) ≤ upperPrice T + upperPrice U := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty S := ⟨fun s => isEmptyElim (s : X)⟩
    simp [upperPrice_eq_zero_of_isEmpty]
  · exact ((hasAsymptoticSupply_upperPrice T).mul (hasAsymptoticSupply_upperPrice U)).upperPrice_le

/-- **Subadditivity for words.** The Kronecker product of `n` tensors `⟨T.dim, z l⟩` of the format
of `T`, in the format of `npowRec n T` with the coordinates of `TauCeti.CoordTensor.npowRecIndex`,
has upper price at most the sum of their upper prices. -/
theorem upperPrice_prod_npowRecIndex_le (T : CoordTensor K S) {n : ℕ}
    (z : Fin n → (∀ s, Fin (T.dim s)) → K) :
    upperPrice (⟨(npowRec n T).dim, fun x => ∏ l, z l (T.npowRecIndex n x l)⟩ : CoordTensor K S) ≤
      ∑ l, upperPrice (⟨T.dim, z l⟩ : CoordTensor K S) := by
  -- In both cases the two sides have the same format by definition of `npowRec`, the unit tensor
  -- and the Kronecker product, so only the coordinates are compared.
  induction n with
  | zero =>
    have h1 : (⟨(npowRec 0 T).dim, fun x => ∏ l, z l (T.npowRecIndex 0 x l)⟩ : CoordTensor K S) =
        1 :=
      congrArg (CoordTensor.mk _) (funext fun _ => Fin.prod_univ_zero _)
    rw [h1, upperPrice_one, Fin.sum_univ_zero]
  | succ n ih =>
    -- The word of length `n + 1` is the word of its first `n` letters times its last letter.
    have hmul : (⟨(npowRec (n + 1) T).dim, fun x => ∏ l, z l (T.npowRecIndex (n + 1) x l)⟩ :
        CoordTensor K S) =
          ⟨(npowRec n T).dim, fun x => ∏ l : Fin n, z l.castSucc (T.npowRecIndex n x l)⟩ *
            ⟨T.dim, z (Fin.last n)⟩ := by
      refine congrArg (CoordTensor.mk _) (funext fun x => ?_)
      rw [Fin.prod_univ_castSucc, npowRecIndex_succ_last]
      simp only [npowRecIndex_succ_castSucc]
    rw [hmul, Fin.sum_univ_castSucc]
    exact (upperPrice_mul_le _ _).trans (add_le_add_left (ih fun l => z l.castSucc) _)

/-- The upper price of a Kronecker power is at most the power times the upper price. -/
theorem upperPrice_npowRec_le (T : CoordTensor K S) (n : ℕ) :
    upperPrice (npowRec n T) ≤ n * upperPrice T := by
  -- `npowRec n T` is the tensor with its own format and the coordinates of
  -- `coeff_npowRec_eq_prod`, a word in `n` copies of `T`.
  have h : npowRec n T = ⟨(npowRec n T).dim, fun x => ∏ l, T.coeff (T.npowRecIndex n x l)⟩ :=
    congrArg (CoordTensor.mk _) (funext (coeff_npowRec_eq_prod T n))
  rw [h]
  refine (upperPrice_prod_npowRecIndex_le T fun _ => T.coeff).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Widths -/

namespace IsWidth

variable {A B : Set X} {w w' : ℝ}

/-- A width is nonnegative. -/
theorem nonneg (h : IsWidth K A w) : 0 ≤ w :=
  h.1

/-- If `w` is a width of `A`, the label `Δ_S(q)` on a finite `S ⊆ A` has upper price at most
`w · log₂ q`. This includes `S = ∅` and `q = 0`, where the upper price is `0`. -/
theorem upperPrice_diagonal_le (h : IsWidth K A w) (hSA : (S : Set X) ⊆ A) (q : ℕ) :
    upperPrice (diagonal (fun _ : S => q) (1 : Fin q → K)) ≤ w * Real.logb 2 q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq <;> rcases isEmpty_or_nonempty S with hS | hS
  · simp [upperPrice_eq_zero_of_isEmpty]
  · simpa using upperPrice_le_sum_dist_mul_logb_dim (diagonal (fun _ : S => 0) (1 : Fin 0 → K))
      (hS.some : X)
  · rw [upperPrice_eq_zero_of_isEmpty]
    exact mul_nonneg h.1 (Real.logb_nonneg one_lt_two (by exact_mod_cast hq))
  · exact h.2 S (Finset.nonempty_coe_sort.1 hS) hSA q hq

/-- Every number above a width is a width. -/
theorem mono (h : IsWidth K A w) (hw : w ≤ w') : IsWidth K A w' :=
  ⟨h.1.trans hw, fun S hS hSA q hq => (h.2 S hS hSA q hq).trans
    (mul_le_mul_of_nonneg_right hw (Real.logb_nonneg one_lt_two (by exact_mod_cast hq)))⟩

/-- A width of a set is a width of each of its subsets. -/
theorem subset (h : IsWidth K A w) (hBA : B ⊆ A) : IsWidth K B w :=
  ⟨h.1, fun S hS hSB q hq => h.2 S hS (hSB.trans hBA) q hq⟩

end IsWidth

/-- **Every finite set `A` of sites has the width `∑_{a ∈ A} d(a, s)`**, for every site `s`. -/
theorem isWidth_sum_dist (A : Finset X) (s : X) : IsWidth K (A : Set X) (∑ a ∈ A, dist a s) := by
  refine ⟨Finset.sum_nonneg fun _ _ => dist_nonneg, fun S _ hSA q hq => ?_⟩
  refine (upperPrice_le_sum_dist_mul_logb_dim _ s).trans ?_
  simp only [dim_diagonal]
  rw [← Finset.sum_mul, Finset.sum_coe_sort S fun t => dist t s]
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
