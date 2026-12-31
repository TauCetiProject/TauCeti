/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.Flattening.Basic
public import TauCeti.LinearAlgebra.CoordTensor.IntegralRestriction
import TauCeti.LinearAlgebra.Matrix.Rank.Block
import TauCeti.LinearAlgebra.Matrix.Rank.ERank
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Block families of coordinate tensors

Coordinate arrays `f i : (∀ s, Fin (d s)) → K`, `i : κ`, of one format `d` on a type `ι` of sites
form a *block family* (`TauCeti.CoordTensor.IsBlockFamily`) when they occupy disjoint coordinate
blocks at every site: whenever `f i x ≠ 0` and `f j y ≠ 0` for `i ≠ j`, the index tuples `x` and
`y` differ at every site. Equivalently, at each site `s` the indices `x s` occurring in the
supports of two different members are disjoint
(`TauCeti.CoordTensor.isBlockFamily_iff_forall_pairwise_disjoint`). The sum of a block family is
a direct sum placed inside one format: with at least one site, each coordinate of the sum is a
coordinate of at most one member (`TauCeti.CoordTensor.IsBlockFamily.sum_apply`), so the sum
vanishes only when every member does (`TauCeti.CoordTensor.IsBlockFamily.sum_eq_zero_iff`).

Block families are the families on which a price of tensors over a valued field is asked to obey
an exact direct-sum law, the value of the sum being a soft maximum of the values of the members.
For the flattening rank across a cut `S`, over a commutative domain, this law reads as follows.

* If `S` contains some site and misses another, the members have disjoint nonzero rows and disjoint
  nonzero columns in the flattening at `S`, so the flattening rank of the sum is the sum of the
  flattening ranks of the members (`TauCeti.CoordTensor.IsBlockFamily.flatRank_sum`). A direct sum
  `s + t` is the sum of a block family with two members, so its flattening rank is the sum of those
  of `s` and `t` (`TauCeti.CoordTensor.flatRank_add`).
* With at least one site, if every site lies on one side of `S`, all these ranks are at most `1`,
  and the flattening rank of the sum is the largest flattening rank of a member
  (`TauCeti.CoordTensor.IsBlockFamily.flatRank_sum_eq_sup`).

For the entry size `e_v(T) = log₂ max_x v(T_x)` the law is the maximum: with at least one site, the
entry size of the sum is the largest entry size of a member
(`TauCeti.CoordTensor.IsBlockFamily.entrySize_sum_eq_sup`).

The terms `c j · ⊗_s e_j` of a diagonal tensor (`TauCeti.CoordTensor.diagonal`) form a block
family (`TauCeti.CoordTensor.isBlockFamily_diagonal`), and multiplying the members of a block family
termwise by any family of one format, on either side of the Kronecker product, gives a block family
(`TauCeti.CoordTensor.IsBlockFamily.mul_left`, `TauCeti.CoordTensor.IsBlockFamily.mul_right`).
Together these tag arbitrary tensors `T i` by `⊗_s e_i` on an extra leg at every site, which turns
any finite family into a block family. Diagonal tensors also restrict to each other: contracting
the sites outside `S` with all-ones covectors maps a diagonal tensor on `S' ⊇ S` to the diagonal
tensor on `S`, and equating the two indices at the common sites maps the product of diagonal
tensors on two sets that meet to the diagonal tensor on their union. These comparisons bound the
width function `W` of a local price: for nonempty `S`, `W S` is the value of the diagonal tensor on
`S` with one index of dimension `2` at every site and both diagonal entries `1`.

## Main definitions

* `TauCeti.CoordTensor.IsBlockFamily`: block families of coordinate arrays of one format.
* `TauCeti.CoordTensor.diagonal`: the diagonal tensor of a format with a given diagonal.

## Main results

* `TauCeti.CoordTensor.isBlockFamily_iff`, `TauCeti.CoordTensor.IsBlockFamily.apply_ne`: the
  defining property.
* `TauCeti.CoordTensor.isBlockFamily_iff_forall_pairwise_disjoint`: the characterisation by
  disjoint index sets at each site.
* `TauCeti.CoordTensor.IsBlockFamily.sum_apply`,
  `TauCeti.CoordTensor.IsBlockFamily.sum_eq_zero_iff`: coordinates of the sum.
* `TauCeti.CoordTensor.IsBlockFamily.eq_zero_of_dim_le_one`: at a site of dimension at most `1`,
  at most one member is nonzero.
* `TauCeti.CoordTensor.isBlockFamily_diagonal`, `TauCeti.CoordTensor.IsBlockFamily.mul_left`,
  `TauCeti.CoordTensor.IsBlockFamily.mul_right`: constructions of block families.
* `TauCeti.CoordTensor.coeff_diagonal_eq_ite`: the coordinates of a diagonal tensor.
* `TauCeti.CoordTensor.diagonal_mul_diagonal`, `TauCeti.CoordTensor.exists_npowRec_diagonal_eq`:
  Kronecker products and Kronecker powers of diagonal tensors are diagonal.
* `TauCeti.CoordTensor.diagonal_one_eq_unaryCast`: the diagonal tensor with all diagonal entries
  `1` and one index of dimension `q` at every site is the unit tensor `Nat.unaryCast q`.
* `TauCeti.CoordTensor.isIntegralRestriction_sum_tag`: the ordinary sum of a family is an integral
  restriction of the sum of the tagged family.
* `TauCeti.CoordTensor.kroneckerPi_mulVec_coeff_diagonal`: a restriction of a diagonal tensor.
* `TauCeti.CoordTensor.coeff_pad_diagonal_eq_kroneckerPi_mulVec`,
  `TauCeti.CoordTensor.isIntegralRestriction_pad_diagonal`: a diagonal tensor on `S`, padded to
  `S' ⊇ S`, is read off the diagonal tensor on `S'` by matrices with entries `0` and `1`, and so
  is an integral restriction of it.
* `TauCeti.CoordTensor.exists_injective_coeff_pad_diagonal_eq_comp`: for nonempty `S`, the
  coordinates of that padded tensor are distinct coordinates of the diagonal tensor on `S'`.
* `TauCeti.CoordTensor.restrictLE_diagonal_union`,
  `TauCeti.CoordTensor.isIntegralRestriction_diagonal_union`: a diagonal tensor on `S₁ ∪ S₂`, for
  `S₁` and `S₂` that meet, is a restriction, and an integral restriction, of the product of
  diagonal tensors on `S₁` and on `S₂`.
* `TauCeti.CoordTensor.IsBlockFamily.entrySize_sum_eq_sup`: the entry size of the sum.
* `TauCeti.CoordTensor.IsBlockFamily.pairwise_disjoint_support_row_flattening`,
  `TauCeti.CoordTensor.IsBlockFamily.pairwise_disjoint_support_col_flattening`: across a cut that
  contains a site, respectively misses one, the flattenings of the members have disjoint rows,
  respectively disjoint columns.
* `TauCeti.CoordTensor.IsBlockFamily.flatRank_sum`,
  `TauCeti.CoordTensor.IsBlockFamily.flatRank_sum_eq_sup`: flattening ranks of the sum.
* `TauCeti.CoordTensor.flatRank_add`: across a cut that contains a site and misses another, the
  flattening rank is additive under the direct sum.
* `TauCeti.CoordTensor.flatRank_diagonal_le`: a diagonal tensor with diagonal of length `q` has
  flattening rank at most `q` across every cut.

## References

* OpenAI, *Adelic comparison for tensors and Hodge filtrations*, December 11, 2026 edition, not
  peer reviewed, Section A1, p. 5: direct sums on a set of points, whose summands occupy disjoint
  coordinate blocks at each point.
-/

public section

open Function

namespace TauCeti.CoordTensor

variable {ι κ K : Type*} {d : ι → ℕ}

/-- Coordinate arrays `f i` of one format `d` on the sites `ι` form a block family when, at every
site, the indices occurring in the supports of two different members are disjoint: if `f i x ≠ 0`
and `f j y ≠ 0` with `i ≠ j`, then `x s ≠ y s` for every site `s`. -/
def IsBlockFamily [Zero K] (f : κ → (∀ s, Fin (d s)) → K) : Prop :=
  Pairwise fun i j => ∀ x y, f i x ≠ 0 → f j y ≠ 0 → ∀ s, x s ≠ y s

section Zero

variable [Zero K] {f : κ → (∀ s, Fin (d s)) → K}

/-- The defining property of a block family. -/
theorem isBlockFamily_iff :
    IsBlockFamily f ↔ ∀ ⦃i j : κ⦄, i ≠ j → ∀ x y, f i x ≠ 0 → f j y ≠ 0 → ∀ s, x s ≠ y s :=
  Iff.rfl

/-- In a block family, tuples in the supports of two different members differ at every site. -/
theorem IsBlockFamily.apply_ne (h : IsBlockFamily f) {i j : κ} (hij : i ≠ j)
    {x y : ∀ s, Fin (d s)} (hx : f i x ≠ 0) (hy : f j y ≠ 0) (s : ι) : x s ≠ y s :=
  h hij x y hx hy s

/-- A family is a block family exactly when, at each site `s`, the sets of indices `x s` of the
tuples `x` in the supports of the members are pairwise disjoint. -/
theorem isBlockFamily_iff_forall_pairwise_disjoint :
    IsBlockFamily f ↔ ∀ s, Pairwise (Disjoint on fun i => (· s) '' support (f i)) := by
  constructor
  · rintro h s i j hij
    rw [onFun, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact h.apply_ne hij hx hy s hyx.symm
  · refine fun h => isBlockFamily_iff.2 fun i j hij x y hx hy s hxy => ?_
    exact Set.disjoint_left.1 (h s hij) ⟨x, hx, rfl⟩ ⟨y, hy, hxy.symm⟩

/-- A family with at most one member is a block family. -/
theorem isBlockFamily_of_subsingleton [Subsingleton κ] (f : κ → (∀ s, Fin (d s)) → K) :
    IsBlockFamily f :=
  isBlockFamily_iff.2 fun i j hij => absurd (Subsingleton.elim i j) hij

/-- A subfamily, or a reindexing, of a block family is a block family. -/
theorem IsBlockFamily.comp {κ' : Type*} (h : IsBlockFamily f) {e : κ' → κ} (he : Injective e) :
    IsBlockFamily (f ∘ e) :=
  isBlockFamily_iff.2 fun _ _ hij _ _ hx hy => h.apply_ne (he.ne hij) hx hy

/-- With at least one site, a coordinate at which one member of a block family is nonzero is a
zero coordinate of every other member. -/
theorem IsBlockFamily.apply_eq_zero [Nonempty ι] (h : IsBlockFamily f) {i j : κ} (hij : i ≠ j)
    {x : ∀ s, Fin (d s)} (hx : f i x ≠ 0) : f j x = 0 := by
  by_contra hy
  exact h.apply_ne hij hx hy (Classical.arbitrary ι) rfl

/-- At a site of dimension at most `1`, which carries at most one index, at most one member of
a block family is nonzero. -/
theorem IsBlockFamily.eq_zero_of_dim_le_one (h : IsBlockFamily f) {s : ι} (hs : d s ≤ 1)
    {i j : κ} (hij : i ≠ j) (hi : f i ≠ 0) : f j = 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hi
  funext y
  by_contra hy
  have : Subsingleton (Fin (d s)) := Fin.subsingleton_iff_le_one.2 hs
  exact h.apply_ne hij hx hy s (Subsingleton.elim _ _)

/-- The terms `c j · ⊗_s e_j` of a diagonal tensor with diagonal `c`, placed in any format `d`,
form a block family: the term `j` lives at the index tuple `(j, …, j)`. -/
theorem isBlockFamily_diagonal [Fintype ι] {q : ℕ} (c : Fin q → K) :
    IsBlockFamily (d := d) fun (j : Fin q) x => if ∀ s, (x s : ℕ) = j then c j else 0 := by
  refine isBlockFamily_iff.2 fun i j hij x y hx hy s hxy => ?_
  rw [Ne, ite_eq_right_iff, not_forall] at hx hy
  obtain ⟨hx, -⟩ := hx
  obtain ⟨hy, -⟩ := hy
  exact hij (Fin.ext ((hx s).symm.trans ((congrArg Fin.val hxy).trans (hy s))))

end Zero

section MulZeroClass

variable [MulZeroClass K] {d' : ι → ℕ}

/-- Multiplying the members of a block family `g` termwise on the left, in the Kronecker product,
by the members of any family `f` of one format gives a block family. -/
theorem IsBlockFamily.mul_left {g : κ → (∀ s, Fin (d' s)) → K} (hg : IsBlockFamily g)
    (f : κ → (∀ s, Fin (d s)) → K) :
    IsBlockFamily (d := fun s => d s * d' s)
      fun i => ((⟨d, f i⟩ : CoordTensor K ι) * ⟨d', g i⟩).coeff := by
  refine isBlockFamily_iff.2 fun i j hij x y hx hy s hxy => ?_
  simp only [coeff_mul] at hx hy
  exact hg.apply_ne hij (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy) s (by simp only [hxy])

/-- Multiplying the members of a block family `f` termwise on the right, in the Kronecker product,
by the members of any family `g` of one format gives a block family. -/
theorem IsBlockFamily.mul_right {f : κ → (∀ s, Fin (d s)) → K} (hf : IsBlockFamily f)
    (g : κ → (∀ s, Fin (d' s)) → K) :
    IsBlockFamily (d := fun s => d s * d' s)
      fun i => ((⟨d, f i⟩ : CoordTensor K ι) * ⟨d', g i⟩).coeff := by
  refine isBlockFamily_iff.2 fun i j hij x y hx hy s hxy => ?_
  simp only [coeff_mul] at hx hy
  exact hf.apply_ne hij (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy) s (by simp only [hxy])

end MulZeroClass

section AddCommMonoid

variable [AddCommMonoid K] [Fintype κ] {f : κ → (∀ s, Fin (d s)) → K}

/-- With at least one site, the coordinate of the sum of a block family at a tuple where the
member `f i` is nonzero is the coordinate of `f i`. -/
theorem IsBlockFamily.sum_apply [Nonempty ι] (h : IsBlockFamily f) {i : κ}
    {x : ∀ s, Fin (d s)} (hx : f i x ≠ 0) : (∑ j, f j) x = f i x := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_single i (fun j _ hji => h.apply_eq_zero hji.symm hx)
    (fun hi => absurd (Finset.mem_univ i) hi)

/-- With at least one site, the sum of a block family vanishes exactly when every member does. -/
theorem IsBlockFamily.sum_eq_zero_iff [Nonempty ι] (h : IsBlockFamily f) :
    ∑ j, f j = 0 ↔ ∀ i, f i = 0 := by
  refine ⟨fun hs i => funext fun x => ?_, fun hf => Finset.sum_eq_zero fun i _ => hf i⟩
  by_contra hx
  exact hx ((h.sum_apply hx).symm.trans (congrFun hs x))

variable (d) in
/-- The diagonal tensor of format `d` with diagonal `c : Fin q → K`: the sum of the terms
`c j · ⊗_s e_j`. If there is at least one site, its coordinate at the index tuple `(j, …, j)` is
`c j`, and it vanishes off these tuples; with no site it is the scalar `∑ j, c j`. The terms with
`j ≥ d s` at some site `s` vanish. For `d = fun _ => q` this is the diagonal tensor `D(c)` with one
index of dimension `q` at every site. -/
def diagonal [Fintype ι] {q : ℕ} (c : Fin q → K) : CoordTensor K ι where
  dim := d
  coeff := ∑ j : Fin q, fun x => if ∀ s, (x s : ℕ) = (j : ℕ) then c j else 0

/-- A diagonal tensor is the sum of its terms `c j · ⊗_s e_j`, in the format `d`. -/
theorem diagonal_def [Fintype ι] {q : ℕ} (c : Fin q → K) :
    diagonal d c = ⟨d, ∑ j : Fin q, fun x => if ∀ s, (x s : ℕ) = (j : ℕ) then c j else 0⟩ :=
  (rfl)

/-- The format of a diagonal tensor. -/
@[simp]
theorem dim_diagonal [Fintype ι] {q : ℕ} (c : Fin q → K) : (diagonal d c).dim = d :=
  (rfl)

/-- The coordinates of a diagonal tensor. -/
@[simp]
theorem coeff_diagonal [Fintype ι] {q : ℕ} (c : Fin q → K)
    (x : ∀ s, Fin ((diagonal d c).dim s)) :
    (diagonal d c).coeff x = ∑ j : Fin q, if ∀ s, (x s : ℕ) = (j : ℕ) then c j else 0 := by
  simp only [diagonal]
  exact Finset.sum_apply x Finset.univ _

/-- With at least one site, the coordinate of a diagonal tensor at the index tuple `(j, …, j)` is
the diagonal entry `c j`. -/
theorem coeff_diagonal_of_forall_eq [Fintype ι] [Nonempty ι] {q : ℕ} (c : Fin q → K)
    {x : ∀ s, Fin ((diagonal d c).dim s)} {j : Fin q} (hx : ∀ s, (x s : ℕ) = j) :
    (diagonal d c).coeff x = c j := by
  simp [hx, Fin.val_inj]

/-- A diagonal tensor vanishes off the index tuples `(j, …, j)`. -/
theorem coeff_diagonal_eq_zero [Fintype ι] {q : ℕ} (c : Fin q → K)
    {x : ∀ s, Fin ((diagonal d c).dim s)} (hx : ∀ j : Fin q, ¬∀ s, (x s : ℕ) = j) :
    (diagonal d c).coeff x = 0 := by
  simp only [coeff_diagonal, hx, ↓reduceIte, Finset.sum_const_zero]

/-- Given a site `s₀`, the coordinate of a diagonal tensor with one index of dimension `q` at every
site, at the index tuple `x`, is `c (x s₀)` if `x` is constant and `0` otherwise. -/
theorem coeff_diagonal_eq_ite [Fintype ι] {q : ℕ} (c : Fin q → K) (s₀ : ι)
    (x : ∀ s, Fin ((diagonal (fun _ => q) c).dim s)) :
    (diagonal (fun _ : ι => q) c).coeff x =
      if ∀ s, (x s : ℕ) = x s₀ then c (Fin.cast (congrFun (dim_diagonal c) s₀) (x s₀)) else 0 := by
  have : Nonempty ι := ⟨s₀⟩
  split_ifs with hx
  · exact coeff_diagonal_of_forall_eq c hx
  · exact coeff_diagonal_eq_zero c fun j hj => hx fun s => (hj s).trans (hj s₀).symm

/-- **A padded diagonal tensor is a subfamily of a diagonal tensor.** For `S ⊆ S'` with `S`
nonempty, the coordinates of the diagonal tensor with diagonal `c` on `S`, padded to `S'`, are
coordinates of the diagonal tensor with diagonal `c` on `S'`, at distinct index tuples: the padded
tensor has one index at the sites of `S' \ S`, and there one repeats the index of a site of `S`. -/
theorem exists_injective_coeff_pad_diagonal_eq_comp {X : Type*} [DecidableEq X] {S S' : Finset X}
    (h : S ⊆ S') (hS : S.Nonempty) {q : ℕ} (c : Fin q → K) :
    ∃ e : (∀ s, Fin ((pad h (diagonal (fun _ => q) c)).dim s)) →
        ∀ s, Fin ((diagonal (fun _ : S' => q) c).dim s),
      Function.Injective e ∧
        (pad h (diagonal (fun _ => q) c)).coeff = (diagonal (fun _ => q) c).coeff ∘ e := by
  have : Nonempty S := hS.to_subtype
  -- A map `σ` choosing a site of `S` for each site of `S'`, and hitting every site of `S`.
  obtain ⟨σ, hσ⟩ : ∃ σ : S' → S, Function.Surjective σ :=
    ⟨_, Function.invFun_surjective
      (Subtype.impEmbedding (· ∈ S) (· ∈ S') fun _ hs => h hs).injective⟩
  refine ⟨fun x s => Fin.cast (by simp only [dim_diagonal]) (padEquiv h _ x (σ s)),
    fun x y hxy => (padEquiv h _).injective (funext fun s => ?_), funext fun x => ?_⟩
  · obtain ⟨t, rfl⟩ := hσ s
    exact Fin.cast_injective _ (congrFun hxy t)
  · simp only [Function.comp_apply, coeff_pad, coeff_diagonal, Fin.val_cast, hσ.forall]

end AddCommMonoid

section Mul

variable [Fintype ι]

/-- **The Kronecker product of two diagonal tensors is diagonal.** With one index of dimension `m`,
respectively `n`, at every site, it is the diagonal tensor with one index of dimension `m * n` at
every site whose diagonal is the Kronecker product `j ↦ c (j / n) * c' (j % n)` of the diagonals,
in the order of `finProdFinEquiv`. -/
@[simp]
theorem diagonal_mul_diagonal [NonUnitalNonAssocSemiring K] {m n : ℕ} (c : Fin m → K)
    (c' : Fin n → K) :
    diagonal (fun _ : ι => m) c * diagonal (fun _ => n) c' =
      diagonal (fun _ => m * n) fun j => c j.divNat * c' j.modNat := by
  refine CoordTensor.ext (funext fun s => by simp) fun x => ?_
  rw [coeff_mul, coeff_diagonal, coeff_diagonal, coeff_diagonal, Finset.sum_mul_sum,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [ite_zero_mul_ite_zero, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv]
  refine if_congr ?_ rfl rfl
  -- An index tuple is constant at `(i, i')` exactly when its quotients and remainders by `n` are
  -- constant at `i` and at `i'`.
  rw [← forall_and]
  refine forall_congr' fun s => ?_
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => (h ▸ i').elim0
  simp only [Fin.coe_divNat, Fin.coe_modNat, dim_diagonal, Fin.val_cast, finProdFinEquiv_apply_val]
  rw [Nat.div_mod_unique hn]
  exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, i'.isLt⟩⟩

/-- **The Kronecker powers of a diagonal tensor are diagonal.** For every `k`, there is one
diagonal `c'`, of some length `n`, such that on every finite type of sites the `k`-th Kronecker
power of the diagonal tensor with diagonal `c` is the diagonal tensor with diagonal `c'`. -/
theorem exists_npowRec_diagonal_eq [NonAssocSemiring K] {q : ℕ} (c : Fin q → K) (k : ℕ) :
    ∃ (n : ℕ) (c' : Fin n → K), ∀ (ι : Type*) [Fintype ι],
      npowRec k (diagonal (fun _ : ι => q) c) = diagonal (fun _ => n) c' := by
  induction k with
  | zero =>
    refine ⟨1, 1, fun ι _ => ?_⟩
    rw [npowRec.eq_1]
    refine CoordTensor.ext (funext fun s => by simp) fun x => ?_
    simp [Fin.val_eq_zero]
  | succ k ih =>
    obtain ⟨n, c', hc'⟩ := ih
    exact ⟨n * q, fun j => c' j.divNat * c j.modNat, fun ι _ => by
      rw [npowRec.eq_2, hc', diagonal_mul_diagonal]⟩

end Mul

section Tag

/-- **Sums as restrictions of tagged sums.** Tag each array `f i`, `i : κ`, by multiplying it in
the Kronecker product by the simple tensor `⊗_s e_(t i)` of dimension `m` at every site. Then the
ordinary sum of the `f i` is an integral restriction, for every absolute value, of the sum of the
tagged arrays: the matrices contract the extra legs with all-ones covectors, and have entries `0`
and `1`. For injective `t` the tagged arrays form a block family
(`TauCeti.CoordTensor.isBlockFamily_diagonal`, `TauCeti.CoordTensor.IsBlockFamily.mul_left`). -/
theorem isIntegralRestriction_sum_tag [CommSemiring K] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (v : AbsoluteValue K ℝ) {m : ℕ} (t : κ → Fin m) (f : κ → (∀ s, Fin (d s)) → K) :
    IsIntegralRestriction v (⟨d, ∑ i, f i⟩ : CoordTensor K ι)
      ⟨fun s => d s * m, ∑ i, ((⟨d, f i⟩ : CoordTensor K ι) *
        ⟨fun _ => m, fun z => if ∀ s, z s = t i then 1 else 0⟩).coeff⟩ := by
  rw [isIntegralRestriction_iff]
  dsimp only
  refine ⟨fun s => Matrix.of fun a b => if b.divNat = a then 1 else 0, fun s a b => ?_, ?_⟩
  · simp only [Matrix.of_apply]
    split_ifs
    · rcases subsingleton_or_nontrivial K with hK | hK
      · simp [Subsingleton.elim (1 : K) 0]
      · simp
    · simp
  -- The restriction is linear, so it suffices to recover each `f i` from its tagged array. In the
  -- coordinate at `x`, only the index tuple `y` with `y s = (x s, t i)` for all `s` contributes.
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => funext fun x => ?_
  rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_eq_single fun s => finProdFinEquiv (x s, t i)]
  · simp [Matrix.kroneckerPi_apply]
  · intro y hy
    have h : ¬((∀ s, (y s).divNat = x s) ∧ ∀ s, (y s).modNat = t i) := fun h =>
      hy (funext fun s => finProdFinEquiv.symm.injective (by simp [h.1 s, h.2 s]))
    simp only [Matrix.kroneckerPi_apply, Matrix.of_apply, Finset.prod_boole, Finset.mem_univ,
      forall_const, coeff_mul]
    split_ifs <;> simp_all

end Tag

/-- **Labels are unit tensors.** The diagonal tensor with one index of dimension `q` at every site
and all diagonal entries `1`, the label `Δ(q)`, is the natural number `Nat.unaryCast q`, the unit
tensor `⟨q⟩`. -/
theorem diagonal_one_eq_unaryCast [CommSemiring K] [Fintype ι] (q : ℕ) :
    diagonal (fun _ : ι => q) (1 : Fin q → K) = Nat.unaryCast q := by
  refine CoordTensor.ext (funext fun p => (dim_unaryCast q p).symm) fun x => ?_
  simp [coeff_diagonal, coeff_unaryCast, Fintype.prod_boole]

section Restriction

open scoped Matrix

/-- A Kronecker product of matrices `A s` with `q` columns maps the diagonal tensor with one index
of dimension `q` at every site and diagonal `c` to the array `x ↦ ∑_j c j · ∏_s A s (x s) j`. The
columns of `A s` are the indices of the tensor at `s`, which `Fin.cast` identifies with `Fin q`. -/
theorem kroneckerPi_mulVec_coeff_diagonal [CommSemiring K] [Fintype ι] [DecidableEq ι] {q : ℕ}
    (c : Fin q → K) {a : ι → Type*}
    (A : ∀ s, Matrix (a s) (Fin ((diagonal (fun _ => q) c).dim s)) K) :
    Matrix.kroneckerPi A *ᵥ (diagonal (fun _ : ι => q) c).coeff =
      fun x => ∑ j, c j * ∏ s, A s (x s) (Fin.cast (congrFun (dim_diagonal c) s).symm j) := by
  have h : (diagonal (fun _ : ι => q) c).coeff =
      ∑ j, Pi.single (fun s => Fin.cast (congrFun (dim_diagonal c) s).symm j) (c j) := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply, funext_iff, Fin.ext_iff]
  funext x
  simp [h, Matrix.mulVec_sum, Matrix.kroneckerPi_apply]

variable {X : Type*} [DecidableEq X] [CommSemiring K]

/-- **Padding a diagonal tensor contracts the new legs with all-ones covectors.** For `S ⊆ S'`,
the diagonal tensor with diagonal `c` on `S`, padded to `S'`, is read off the diagonal tensor with
diagonal `c` on `S'` by the matrices that are the identity at the sites of `S` and the all-ones
covector at the sites of `S' \ S`, all with entries `0` and `1`. -/
theorem coeff_pad_diagonal_eq_kroneckerPi_mulVec {S S' : Finset X} (h : S ⊆ S') {q : ℕ}
    (c : Fin q → K) :
    (pad h (diagonal (fun _ => q) c)).coeff =
      Matrix.kroneckerPi (fun s : S' =>
          (Matrix.of fun i j => if (s : X) ∈ S → (i : ℕ) = (j : ℕ) then (1 : K) else 0 :
            Matrix (Fin ((pad h (diagonal (fun _ => q) c)).dim s))
              (Fin ((diagonal (fun _ : S' => q) c).dim s)) K)) *ᵥ
        (diagonal (fun _ => q) c).coeff := by
  rw [kroneckerPi_mulVec_coeff_diagonal]
  funext x
  simp only [coeff_pad, padEquiv_apply, Fin.val_cast, coeff_diagonal, Matrix.of_apply,
    Finset.prod_boole, mul_ite, mul_one, mul_zero, Finset.mem_univ, true_implies]
  refine Finset.sum_congr rfl fun j _ => if_congr ⟨fun hx s hs => hx ⟨s, hs⟩, fun hx s =>
    hx ⟨s, h s.property⟩ s.property⟩ rfl rfl

/-- **Padding a diagonal tensor is an integral restriction.** For `S ⊆ S'`, the diagonal tensor
with diagonal `c` on `S`, padded to `S'`, is an integral restriction, for every absolute value, of
the diagonal tensor with diagonal `c` on `S'`: the matrices of
`TauCeti.CoordTensor.coeff_pad_diagonal_eq_kroneckerPi_mulVec` contract the indices at the sites
of `S' \ S` with all-ones covectors, and have entries `0` and `1`. -/
theorem isIntegralRestriction_pad_diagonal (v : AbsoluteValue K ℝ) {S S' : Finset X} (h : S ⊆ S')
    {q : ℕ} (c : Fin q → K) :
    IsIntegralRestriction v (pad h (diagonal (fun _ => q) c)) (diagonal (fun _ => q) c) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact isIntegralRestriction_iff.2 ⟨fun _ _ _ => 0, fun _ _ _ => by simp, Subsingleton.elim _ _⟩
  refine isIntegralRestriction_iff.2 ⟨_, fun s i j => ?_, coeff_pad_diagonal_eq_kroneckerPi_mulVec
    h c⟩
  simp only [Matrix.of_apply]
  split_ifs <;> simp

/-- The index maps behind `TauCeti.CoordTensor.restrictLE_diagonal_union`: `i ↦ (i, i)` at the
sites of `S₁ ∩ S₂`, `i ↦ (i, 0)` at the other sites of `S₁` and `i ↦ (0, i)` at the other sites of
`S₂` read the diagonal tensor on `S₁ ∪ S₂` off the product of the padded diagonal tensors. -/
private theorem exists_coeff_diagonal_union_eq {S₁ S₂ : Finset X} (h : (S₁ ∩ S₂).Nonempty) {q : ℕ}
    (c c' : Fin q → K) :
    ∃ f : ∀ s, Fin ((diagonal (fun _ : ↥(S₁ ∪ S₂) => q) (c * c')).dim s) →
        Fin ((pad Finset.subset_union_left (diagonal (fun _ => q) c) *
          pad Finset.subset_union_right (diagonal (fun _ => q) c')).dim s),
      ∀ x, (diagonal (fun _ : ↥(S₁ ∪ S₂) => q) (c * c')).coeff x =
        (pad Finset.subset_union_left (diagonal (fun _ => q) c) *
          pad Finset.subset_union_right (diagonal (fun _ => q) c')).coeff fun s => f s (x s) := by
  obtain ⟨b, hb⟩ := h
  rw [Finset.mem_inter] at hb
  have hi (s) (i : Fin ((diagonal (fun _ : ↥(S₁ ∪ S₂) => q) (c * c')).dim s)) : (i : ℕ) < q :=
    i.isLt.trans_eq (congrFun (dim_diagonal _) s)
  refine ⟨fun s i => finProdFinEquiv
    (⟨if (s : X) ∈ S₁ then i else 0, by split_ifs with hs <;> simp [hs, hi s i]⟩,
      ⟨if (s : X) ∈ S₂ then i else 0, by split_ifs with hs <;> simp [hs, hi s i]⟩), fun x => ?_⟩
  simp only [coeff_mul, coeff_pad, Fin.divNat_finProdFinEquiv, Fin.modNat_finProdFinEquiv]
  rw [coeff_diagonal_eq_ite (c * c') ⟨b, Finset.mem_union_left _ hb.1⟩,
    coeff_diagonal_eq_ite c ⟨b, hb.1⟩, coeff_diagonal_eq_ite c' ⟨b, hb.2⟩]
  simp only [padEquiv_apply, Fin.val_cast, Finset.coe_mem, ↓reduceIte, Pi.mul_apply]
  have key : (∀ s : ↥(S₁ ∪ S₂), (x s : ℕ) = x ⟨b, Finset.mem_union_left _ hb.1⟩) ↔
      (∀ s : S₁, (x ⟨s, Finset.mem_union_left _ s.property⟩ : ℕ) =
        x ⟨b, Finset.mem_union_left _ hb.1⟩) ∧
      ∀ s : S₂, (x ⟨s, Finset.mem_union_right _ s.property⟩ : ℕ) =
        x ⟨b, Finset.mem_union_left _ hb.1⟩ := by
    refine ⟨fun h => ⟨fun s => h _, fun s => h _⟩, fun h s => ?_⟩
    obtain ⟨s, hs⟩ := s
    rcases Finset.mem_union.1 hs with hs | hs
    · exact h.1 ⟨s, hs⟩
    · exact h.2 ⟨s, hs⟩
  simp only [hb.1, hb.2, ↓reduceIte, key, ite_zero_mul_ite_zero, Fin.cast_mk]
  exact if_congr Iff.rfl (congrArg₂ _ (congrArg c (Fin.ext (Fin.val_cast _ _)))
    (congrArg c' (Fin.ext (Fin.val_cast _ _)))) rfl

/-- **A diagonal tensor on a union is read from a product.** If the finite sets `S₁` and `S₂` of
sites meet, the diagonal tensor with diagonal `c * c'` on `S₁ ∪ S₂` is a restriction of the
Kronecker product of the diagonal tensors with diagonals `c` on `S₁` and `c'` on `S₂`, both padded
to `S₁ ∪ S₂`, by the maps of indices `i ↦ (i, i)` at the sites of `S₁ ∩ S₂`, `i ↦ (i, 0)` at the
other sites of `S₁` and `i ↦ (0, i)` at the other sites of `S₂`. -/
theorem restrictLE_diagonal_union {S₁ S₂ : Finset X} (h : (S₁ ∩ S₂).Nonempty) {q : ℕ}
    (c c' : Fin q → K) :
    (diagonal (fun _ : ↥(S₁ ∪ S₂) => q) (c * c')).restrictLE
      (pad Finset.subset_union_left (diagonal (fun _ => q) c) *
        pad Finset.subset_union_right (diagonal (fun _ => q) c')) := by
  obtain ⟨f, hf⟩ := exists_coeff_diagonal_union_eq h c c'
  exact restrictLE_of_coeff_eq f hf

/-- **A diagonal tensor on a union is an integral restriction of a product.** The maps of indices
of `TauCeti.CoordTensor.restrictLE_diagonal_union` make the diagonal tensor with diagonal `c * c'`
on `S₁ ∪ S₂` an integral restriction, for every absolute value, of the Kronecker product of the
diagonal tensors with diagonals `c` on `S₁` and `c'` on `S₂`, padded to `S₁ ∪ S₂`. -/
theorem isIntegralRestriction_diagonal_union (v : AbsoluteValue K ℝ)
    {S₁ S₂ : Finset X} (h : (S₁ ∩ S₂).Nonempty) {q : ℕ} (c c' : Fin q → K) :
    IsIntegralRestriction v (diagonal (fun _ : ↥(S₁ ∪ S₂) => q) (c * c'))
      (pad Finset.subset_union_left (diagonal (fun _ => q) c) *
        pad Finset.subset_union_right (diagonal (fun _ => q) c')) := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact isIntegralRestriction_iff.2 ⟨fun _ _ _ => 0, fun _ _ _ => by simp, Subsingleton.elim _ _⟩
  obtain ⟨f, hf⟩ := exists_coeff_diagonal_union_eq h c c'
  exact isIntegralRestriction_of_coeff_eq v f hf

end Restriction

section EntrySize

/-- With at least one site, the entry size of the sum of a block family is the largest entry size
of a member: every nonzero coordinate of the sum is a coordinate of a single member. -/
theorem IsBlockFamily.entrySize_sum_eq_sup [CommSemiring K] [Finite ι] [Nonempty ι] [Fintype κ]
    {f : κ → (∀ s, Fin (d s)) → K} (hf : IsBlockFamily f) (v : AbsoluteValue K ℝ) :
    (⟨d, ∑ i, f i⟩ : CoordTensor K ι).entrySize v =
      Finset.univ.sup fun i => (⟨d, f i⟩ : CoordTensor K ι).entrySize v := by
  refine le_antisymm (entrySize_le_iff.2 fun x hx => ?_) (Finset.sup_le fun i _ => ?_)
  · dsimp only at hx ⊢
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
      (f := fun i => f i x) (by rwa [← Finset.sum_apply])
    rw [hf.sum_apply hi]
    exact (logb_abv_coeff_le_entrySize (T := ⟨d, f i⟩) hi).trans
      (Finset.le_sup (f := fun i => (⟨d, f i⟩ : CoordTensor K ι).entrySize v)
        (Finset.mem_univ i))
  · refine entrySize_le_iff.2 fun x hx => ?_
    have hsum : (∑ j, f j) x = f i x := hf.sum_apply hx
    have := logb_abv_coeff_le_entrySize (v := v) (T := ⟨d, ∑ j, f j⟩) (x := x)
      (by dsimp only; rwa [hsum])
    dsimp only at this ⊢
    rwa [hsum] at this

end EntrySize

section FlatRank

variable {f : κ → (∀ s, Fin (d s)) → K} {S : Finset ι} [DecidablePred (· ∈ S)]

/-- **Disjoint rows.** If the cut `S` contains a site `a`, the flattenings at `S` of the members of
a block family have pairwise disjoint sets of nonzero rows: two members sharing a row agree at
`a`. -/
theorem IsBlockFamily.pairwise_disjoint_support_row_flattening [Zero K] (h : IsBlockFamily f)
    {a : ι} (ha : a ∈ S) :
    Pairwise (Disjoint on fun i => Function.support (Matrix.row
      (m := ∀ p : {p // p ∈ S}, Fin (d p)) (n := ∀ p : {p // p ∉ S}, Fin (d p))
      ((⟨d, f i⟩ : CoordTensor K ι).flattening S))) :=
  fun i j hij => Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hx
    obtain ⟨y', hy'⟩ := Function.ne_iff.1 hx'
    rw [Matrix.row_apply, flattening_apply, Pi.zero_apply] at hy hy'
    exact h.apply_ne hij hy hy' a (by simp [ha])

/-- **Disjoint columns.** If the cut `S` misses a site `b`, the flattenings at `S` of the members of
a block family have pairwise disjoint sets of nonzero columns: two members sharing a column agree at
`b`. -/
theorem IsBlockFamily.pairwise_disjoint_support_col_flattening [Zero K] (h : IsBlockFamily f)
    {b : ι} (hb : b ∉ S) :
    Pairwise (Disjoint on fun i => Function.support (Matrix.col
      (m := ∀ p : {p // p ∈ S}, Fin (d p)) (n := ∀ p : {p // p ∉ S}, Fin (d p))
      ((⟨d, f i⟩ : CoordTensor K ι).flattening S))) :=
  fun i j hij => Set.disjoint_left.2 fun y hy hy' => by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hy
    obtain ⟨x', hx'⟩ := Function.ne_iff.1 hy'
    rw [Matrix.col_apply, flattening_apply, Pi.zero_apply] at hx hx'
    exact h.apply_ne hij hx hx' b (by simp [hb])

variable [Fintype κ]

/-- **Flattening ranks add on block families.** Over a commutative domain, if the cut `S`
contains a site and misses another, the flattening rank at `S` of the sum of a block family is the
sum of the flattening ranks of its members. -/
theorem IsBlockFamily.flatRank_sum [CommRing K] [IsDomain K] (h : IsBlockFamily f) {a b : ι}
    (ha : a ∈ S) (hb : b ∉ S) :
    (⟨d, ∑ i, f i⟩ : CoordTensor K ι).flatRank S =
      ∑ i, (⟨d, f i⟩ : CoordTensor K ι).flatRank S := by
  simp only [flatRank_def]
  rw [flattening_mk_sum]
  -- The flattenings have finitely many rows, as `S` is finite, so their ranks in `ℕ∞` are finite.
  exact Matrix.rank_sum_of_pairwise_disjoint (fun i => Matrix.eRank_ne_top_of_finite_height _)
    (IsBlockFamily.pairwise_disjoint_support_row_flattening h ha)
    (IsBlockFamily.pairwise_disjoint_support_col_flattening h hb)

/-- **Flattening ranks are additive.** Over a commutative domain, if the cut `S` contains a site and
misses another, the flattening rank at `S` of a direct sum is the sum of the flattening ranks. Both
hypotheses on `S` are needed: when every site lies in `S`, or none does, flattening ranks are at
most `1` (`flatRank_le_one_of_forall_mem`, `flatRank_le_one_of_forall_notMem`). -/
theorem flatRank_add [CommRing K] [IsDomain K] [Fintype ι] {a b : ι} (ha : a ∈ S) (hb : b ∉ S)
    (s t : CoordTensor K ι) : (s + t).flatRank S = s.flatRank S + t.flatRank S := by
  classical
  -- The two blocks of `s + t` are the direct sums with one summand replaced by zero coordinates.
  -- They are equivalent to `s` and to `t`.
  let s₀ : CoordTensor K ι := ⟨s.dim, 0⟩
  let t₀ : CoordTensor K ι := ⟨t.dim, 0⟩
  let f : Bool → (∀ p, Fin ((s + t).dim p)) → K := fun i =>
    bif i then (s + t₀).coeff else (s₀ + t).coeff
  have hs {x} (h : f true x ≠ 0) (p : ι) : (x p : ℕ) < s.dim p := by
    by_contra hp
    exact h (by simp [f, t₀, coeff_add, show ¬∀ p, (x p : ℕ) < s.dim p from fun h => hp (h p)])
  have ht {x} (h : f false x ≠ 0) (p : ι) : s.dim p ≤ x p := by
    by_contra hp
    exact h (by simp [f, s₀, coeff_add, show ¬∀ p, s.dim p ≤ x p from fun h => hp (h p)])
  have hf : IsBlockFamily f := isBlockFamily_iff.2 fun i j hij x y hx hy p hxy => by
    cases i <;> cases j <;> try exact hij rfl
    · exact (ht hx p).not_gt (hxy ▸ hs hy p)
    · exact (ht hy p).not_gt (hxy ▸ hs hx p)
  have hsum : s + t = ⟨(s + t).dim, ∑ i, f i⟩ :=
    CoordTensor.ext rfl fun x => by simp [f, s₀, t₀, coeff_add]
  rw [hsum, hf.flatRank_sum ha hb, Fintype.sum_bool,
    ← flatRank_eq_of_antisymmRel S (antisymmRel_restrictLE_add_of_coeff_eq_zero s (t := t₀) rfl),
    ← flatRank_eq_of_antisymmRel S ((antisymmRel_restrictLE_add_comm s₀ t).trans
      (antisymmRel_restrictLE_add_of_coeff_eq_zero t rfl))]
  -- By definition, `f true` and `f false` are the coordinates of `s + t₀` and of `s₀ + t`.
  rfl

/-- **Flattening ranks on one side of a cut.** Over a domain with the strong rank condition,
such as a commutative domain or a field, and with at least one site, if every site lies in `S` or
none does, the flattening rank at `S` of the sum of a block family is the largest flattening rank of
a member; all these ranks are at most `1`. -/
theorem IsBlockFamily.flatRank_sum_eq_sup [Ring K] [IsDomain K] [StrongRankCondition K]
    [Nonempty ι] (h : IsBlockFamily f) (hS : (∀ s, s ∈ S) ∨ ∀ s, s ∉ S) :
    (⟨d, ∑ i, f i⟩ : CoordTensor K ι).flatRank S =
      Finset.univ.sup fun i => (⟨d, f i⟩ : CoordTensor K ι).flatRank S := by
  classical
  -- On one side of a cut, the flattening rank is `0` at zero arrays and `1` elsewhere.
  have key (g : (∀ s, Fin (d s)) → K) :
      (⟨d, g⟩ : CoordTensor K ι).flatRank S = if g = 0 then 0 else 1 := by
    split_ifs with hg
    · exact flatRank_eq_zero_iff.2 hg
    · exact le_antisymm
        (hS.elim (flatRank_le_one_of_forall_mem _) (flatRank_le_one_of_forall_notMem _))
        (Nat.one_le_iff_ne_zero.2 (mt flatRank_eq_zero_iff.1 hg))
  simp only [key, h.sum_eq_zero_iff]
  by_cases hf : ∀ i, f i = 0
  · simpa [hf] using (Finset.sup_bot (α := ℕ) Finset.univ).symm
  · obtain ⟨i, hi⟩ := not_forall.1 hf
    refine le_antisymm (Finset.le_sup_of_le (Finset.mem_univ i) (by simp [hf, hi]))
      (Finset.sup_le fun j _ => ?_)
    split_ifs <;> simp

/-- Across every cut, a diagonal tensor with diagonal `c : Fin q → K` has flattening rank at most
`q`, whatever its format `d`. -/
theorem flatRank_diagonal_le [Semiring K] [StrongRankCondition K] [Fintype ι] {q : ℕ}
    (c : Fin q → K) : (diagonal d c).flatRank S ≤ q := by
  -- The columns of the flattening are sums of the `q` vectors `u j`, where `u j` is `c j` at the
  -- index tuple `(j, …, j)` on `S` and `0` elsewhere.
  let u (j : Fin q) (x : ∀ p : {p // p ∈ S}, Fin ((diagonal d c).dim p)) : K :=
    if ∀ p, (x p : ℕ) = j then c j else 0
  have hle : Submodule.span K (Set.range ((diagonal d c).flattening S).col) ≤
      Submodule.span K (Set.range u) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, rfl⟩
    -- The term `j` contributes to the column `y` only if `y` is constant with value `j`.
    have hcol : ((diagonal d c).flattening S).col y =
        ∑ j : Fin q, if ∀ p, (y p : ℕ) = j then u j else 0 := by
      ext x
      rw [Matrix.col_apply, flattening_apply, coeff_diagonal, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ite_apply, Pi.zero_apply, ← ite_and]
      refine if_congr ⟨fun h => ⟨fun p => ?_, fun p => ?_⟩, fun h s => ?_⟩ rfl rfl
      · simpa [Equiv.piEquivPiSubtypeProd_symm_apply, p.property] using h p
      · simpa [Equiv.piEquivPiSubtypeProd_symm_apply, p.property] using h p
      · by_cases hs : s ∈ S
        · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hs, h.2 ⟨s, hs⟩]
        · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hs, h.1 ⟨s, hs⟩]
    rw [hcol]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs
    · exact Submodule.subset_span ⟨j, rfl⟩
    · exact Submodule.zero_mem _
  have := Module.Finite.span_of_finite K (Set.finite_range u)
  rw [flatRank_def, ← Matrix.finrank_span_range_col]
  exact (Submodule.finrank_mono hle).trans
    ((finrank_range_le_card u).trans_eq (Fintype.card_fin q))

end FlatRank

end TauCeti.CoordTensor
