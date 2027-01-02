/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.Data.Fin.Sum

/-!
# A vector followed by a basis of a hyperplane

Let `V` be a vector space of dimension `k + 1`, `W` a subspace and `b` a basis of `W` indexed by
`Fin k`. For any `v ∉ W`, the vectors `v, b 0, …, b (k - 1)` form a basis of `V`
(`Module.Basis.mkFinConsOfNotMem`). This is Mathlib's `Module.Basis.mkFinCons` for vector spaces,
where the dimension count replaces the hypothesis that `v` and `W` together span `V`.

Over any commutative ring, if a basis `c` of `V` is `v` followed by a basis `b` of `W`, then
`u ↦ c.det (v, u)` is the determinant with respect to `b`
(`Module.Basis.det_finCons_eq_det`). In particular, `v` followed by a basis of `W` has nonzero
determinant with respect to every basis of `V` (`Module.Basis.det_finCons_ne_zero`).

Reindexing a basis along `finCongr` and then precomposing with a `Fin.cast` is the original basis
precomposed with the composite cast (`Module.Basis.reindex_finCongr_comp_cast`). This identifies
the families on which top-degree forms are evaluated when the dimension is written in different
but equal ways. A basis `b` indexed by `Fin n` shows that `finrank R M = n`
(`Module.Basis.finrank_eq_of_fin`), so it can be reindexed by `Fin (finrank R M)`
(`Module.Basis.reindexFinrank`), for coordinates indexed by the dimension.

The product of bases `b` of `M` and `c` of `N` indexed by `Fin m` and `Fin n`, reindexed by
`Fin (m + n)`, is `(b 0, 0), …, (b (m - 1), 0), (0, c 0), …, (0, c (n - 1))`
(`Module.Basis.coe_prod_reindex_finSumFinEquiv`), and similarly when it is reindexed by `Fin k`
for `m + n = k` (`Module.Basis.coe_prod_reindex_finSumFinEquiv_trans_finCongr`). When `m = 1` it is
`(b 0, 0), (0, c 0), …, (0, c (n - 1))`, indexed by `Fin (n + 1)`
(`Module.Basis.coe_prod_reindex_finOneSumEquivFinSucc`). For the
coordinate bases of `Fin m → R` and `Fin n → R`, concatenating the two components of its vectors
gives the coordinate basis of `Fin (m + n) → R`
(`Module.Basis.addCases_basisFun_prod_reindex_finSumFinEquiv`). After a further
reindexing it begins with a chosen vector of either factor, followed by the remaining vectors in
their order
(`Module.Basis.coe_prod_reindex_finSumFinEquiv_finCongr`,
`Module.Basis.coe_prod_reindex_finSumFinEquiv_cycleRange`). These are the bases of `M × N` that
begin with a vector transverse to a hyperplane of one factor. Similarly, for the unit basis of `R`
and the coordinate basis of `Fin m → R`, reindexed by `Fin (m + 1)`, prepending the first
component of each vector to its second gives the coordinate basis of `Fin (m + 1) → R`
(`Module.Basis.cons_singleton_prod_basisFun_reindex_finOneSumEquivFinSucc`). The product of the
unit basis of `R` and a basis `b` of `M`, reindexed in this way, is the basis
`(1, 0), (0, b 0), …` of `R × M` (`Module.Basis.singletonProd`).

A basis indexed by `Fin n × Fin 2`, reindexed by `Fin k` for `n * 2 = k`, lists its vectors in
the interleaved order (`Module.Basis.coe_reindex_finProdFinEquiv`), as for Darboux bases
`(q₁, p₁, …, qₙ, pₙ)`. Interleaving the product of two such bases lists the interleaved basis of
the first factor before that of the second (`Module.Basis.coe_reindex_prod_finProdFinEquiv`).
The interleaved basis of `M × M` attached to a basis `b` of `M` is
`(b 0, 0), (0, b 0), …, (b (n - 1), 0), (0, b (n - 1))` (`Module.Basis.interleave`).

## Main definitions

* `Module.Basis.mkFinConsOfNotMem`: the basis `v, b 0, …, b (k - 1)` of `V`.
* `Module.Basis.reindexFinrank`: a basis indexed by `Fin n`, reindexed by `Fin (finrank R M)`.
* `Module.Basis.interleave`: the basis `(b 0, 0), (0, b 0), …` of `M × M` for a basis `b` of `M`.
* `Module.Basis.singletonProd`: the basis `(1, 0), (0, b 0), …, (0, b (n - 1))` of `R × M`.

## Main results

* `Module.Basis.det_finCons_eq_det`: the determinant of `v` followed by a family in `W`, with
  respect to a basis beginning with `v` and continuing with `b`, is its determinant with respect
  to `b`.
* `Module.Basis.det_finCons_ne_zero`: `v` followed by a basis of `W` has nonzero determinant.
* `Module.Basis.exists_repr_zero_ne_zero`: a nonzero vector of a free module of rank `k + 1` has
  nonzero zeroth coordinate in some basis indexed by `Fin (k + 1)`.
* `Module.Basis.exists_basis_finCons_of_apply_eq_one`: if a linear functional takes the value one
  on `v`, then `v` followed by a basis of its kernel is a basis.
* `Module.Basis.reindex_finCongr_comp_cast`: a basis reindexed along `finCongr` and precomposed
  with a `Fin.cast` is the original basis precomposed with a `Fin.cast`.
* `Module.Basis.finrank_eq_of_fin`, `Module.Basis.reindexFinrank_apply`,
  `Module.Basis.reindexFinrank_repr_apply`: a basis indexed by `Fin n` shows `finrank R M = n`,
  and reindexed by `Fin (finrank R M)` it has the same vectors and coordinates.
* `Module.Basis.coe_prod_reindex_finSumFinEquiv`,
  `Module.Basis.coe_prod_reindex_finSumFinEquiv_trans_finCongr`,
  `Module.Basis.coe_prod_reindex_finOneSumEquivFinSucc`: the product basis indexed by
  `Fin (m + n)`, by `Fin k` for `m + n = k`, or by `Fin (n + 1)` when `m = 1`.
* `Module.Basis.prod_reindex_finSumFinEquiv_castAdd`,
  `Module.Basis.prod_reindex_finSumFinEquiv_last`: its vectors at the first indices, and at the
  last index when the second factor has rank one.
* `Module.Basis.addCases_basisFun_prod_reindex_finSumFinEquiv`: concatenating the components of
  the product of two coordinate bases gives the coordinate basis.
* `Module.Basis.cons_singleton_prod_basisFun_reindex_finOneSumEquivFinSucc`: prepending
  the first component of the product of the unit basis and a coordinate basis gives the coordinate
  basis.
* `Module.Basis.coe_singletonProd`: the vectors of `Module.Basis.singletonProd`.
* `Module.Basis.coe_prod_reindex_finSumFinEquiv_finCongr`,
  `Module.Basis.coe_prod_reindex_finSumFinEquiv_cycleRange`,
  `Module.Basis.coe_prod_reindex_finSumFinEquiv_finCongr_cycleRange`: the product basis beginning
  with the first vector of the first or of the second factor.
* `Module.Basis.coe_reindex_finProdFinEquiv`: a basis indexed by `Fin n × Fin 2` in the
  interleaved order.
* `Module.Basis.coe_reindex_prod_finProdFinEquiv`: the interleaved product of two bases indexed by
  `Fin m × Fin 2` and `Fin n × Fin 2`.
* `Module.Basis.interleave_map`: the interleaved basis of an image under a linear equivalence.
-/

public section

noncomputable section

namespace Module.Basis

/-- A basis reindexed along `finCongr h` and precomposed with `Fin.cast h'` is the original basis
precomposed with the composite cast. -/
theorem reindex_finCongr_comp_cast {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {k m m' : ℕ} (b : Basis (Fin m) R M) (h : m = m') (h' : k = m') :
    ⇑(b.reindex (finCongr h)) ∘ Fin.cast h' = ⇑b ∘ Fin.cast (h'.trans h.symm) := by
  funext i
  simp

section Finrank

variable {R M : Type*} [Semiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M]
  {n : ℕ}

/-- A module with a basis indexed by `Fin n` has dimension `n`. -/
theorem finrank_eq_of_fin (b : Basis (Fin n) R M) : finrank R M = n := by
  rw [finrank_eq_card_basis b, Fintype.card_fin]

/-- A basis indexed by `Fin n`, reindexed by `Fin (finrank R M)`, which has the same size. -/
def reindexFinrank (b : Basis (Fin n) R M) : Basis (Fin (finrank R M)) R M :=
  b.reindex (finCongr b.finrank_eq_of_fin.symm)

/-- The vectors of `b.reindexFinrank` are those of `b`, read through the cast
`Fin (finrank R M) ≃ Fin n`. -/
@[simp]
theorem reindexFinrank_apply (b : Basis (Fin n) R M) (i : Fin (finrank R M)) :
    b.reindexFinrank i = b (finCongr b.finrank_eq_of_fin i) := by
  simp [reindexFinrank]

/-- The coordinates of `v` in `b.reindexFinrank` are those in `b`, read through the cast
`Fin (finrank R M) ≃ Fin n`. -/
@[simp]
theorem reindexFinrank_repr_apply (b : Basis (Fin n) R M) (v : M) (i : Fin (finrank R M)) :
    b.reindexFinrank.repr v i = b.repr v (finCongr b.finrank_eq_of_fin i) := by
  simp [reindexFinrank]

/-- A nonzero vector of a free module of rank `k + 1` has nonzero zeroth coordinate in some
basis indexed by `Fin (k + 1)`. -/
theorem exists_repr_zero_ne_zero [Module.Free R M] {k : ℕ} (hk : finrank R M = k + 1) {v : M}
    (hv : v ≠ 0) : ∃ b : Basis (Fin (k + 1)) R M, b.repr v 0 ≠ 0 := by
  have := Module.finite_of_finrank_eq_succ hk
  let b₀ := Module.finBasisOfFinrankEq R M hk
  obtain ⟨i₀, hi₀⟩ := not_forall.mp (mt b₀.forall_coord_eq_zero_iff.mp hv)
  exact ⟨b₀.reindex (Equiv.swap i₀ 0), by simpa using hi₀⟩

end Finrank

section Prod

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {m n : ℕ}

/-- The product of bases `b` and `c` indexed by `Fin m` and `Fin n`, reindexed by `Fin (m + n)`,
is `(b 0, 0), …, (b (m - 1), 0), (0, c 0), …, (0, c (n - 1))`. -/
theorem coe_prod_reindex_finSumFinEquiv (b : Basis (Fin m) R M) (c : Basis (Fin n) R N) :
    ⇑((b.prod c).reindex finSumFinEquiv) = Fin.append (fun i ↦ (b i, 0)) (fun j ↦ (0, c j)) := by
  funext i
  induction i using Fin.addCases <;> simp [prod_apply]

/-- The vectors of the product basis of `b` and `c`, reindexed by `Fin (m + n)`, at the first `m`
indices are those of `b`. -/
theorem prod_reindex_finSumFinEquiv_castAdd (b : Basis (Fin m) R M) (c : Basis (Fin n) R N)
    (i : Fin m) : (b.prod c).reindex finSumFinEquiv (Fin.castAdd n i) = (b i, 0) := by
  rw [coe_prod_reindex_finSumFinEquiv, Fin.append_left]

/-- The vector of the product basis of `b` and a basis `c` indexed by `Fin 1`, reindexed by
`Fin (m + 1)`, at the last index is that of `c`. -/
theorem prod_reindex_finSumFinEquiv_last (b : Basis (Fin m) R M) (c : Basis (Fin 1) R N) :
    (b.prod c).reindex finSumFinEquiv (Fin.last m) = (0, c 0) := by
  rw [coe_prod_reindex_finSumFinEquiv, Fin.append_right_eq_snoc, Fin.snoc_last]

/-- Concatenating the two components of the product of the coordinate bases of `Fin m → R` and
`Fin n → R`, reindexed by `Fin (m + n)`, gives the coordinate basis of `Fin (m + n) → R`. -/
theorem addCases_basisFun_prod_reindex_finSumFinEquiv (i : Fin (m + n)) :
    Fin.addCases (motive := fun _ ↦ R)
        (((Pi.basisFun R (Fin m)).prod (Pi.basisFun R (Fin n))).reindex finSumFinEquiv i).1
        (((Pi.basisFun R (Fin m)).prod (Pi.basisFun R (Fin n))).reindex finSumFinEquiv i).2 =
      Pi.basisFun R (Fin (m + n)) i := by
  funext l
  induction i using Fin.addCases <;> induction l using Fin.addCases <;>
    simp [prod_apply, Pi.single_apply, Fin.ext_iff] <;> omega

/-- The product of bases `b` and `c` indexed by `Fin m` and `Fin n`, reindexed by `Fin k` for
`m + n = k`, is `(b 0, 0), …, (b (m - 1), 0), (0, c 0), …, (0, c (n - 1))` read through
`Fin.cast`. -/
theorem coe_prod_reindex_finSumFinEquiv_trans_finCongr {k : ℕ} (b : Basis (Fin m) R M)
    (c : Basis (Fin n) R N) (h : m + n = k) :
    ⇑((b.prod c).reindex (finSumFinEquiv.trans (finCongr h))) =
      fun r ↦ Fin.append (fun i ↦ (b i, 0)) (fun j ↦ (0, c j)) (Fin.cast h.symm r) := by
  funext r
  rw [← coe_prod_reindex_finSumFinEquiv]
  simp [reindex_apply]

/-- The product of bases `b` and `c` indexed by `Fin 1` and `Fin n`, reindexed by `Fin (n + 1)`, is
`(b 0, 0), (0, c 0), …, (0, c (n - 1))`. -/
theorem coe_prod_reindex_finOneSumEquivFinSucc (b : Basis (Fin 1) R M) (c : Basis (Fin n) R N) :
    ⇑((b.prod c).reindex (TauCeti.finOneSumEquivFinSucc n)) =
      Fin.cons (b 0, 0) fun j ↦ (0, c j) := by
  funext i
  induction i using Fin.cases <;> simp [prod_apply]

/-- Prepending the first component to the second component of the product of the unit basis of
`R` and the coordinate basis of `Fin m → R`, reindexed by `Fin (m + 1)`, gives the coordinate basis
of `Fin (m + 1) → R`. -/
theorem cons_singleton_prod_basisFun_reindex_finOneSumEquivFinSucc (i : Fin (m + 1)) :
    Fin.cons (α := fun _ ↦ R)
        (((Basis.singleton (Fin 1) R).prod (Pi.basisFun R (Fin m))).reindex
          (TauCeti.finOneSumEquivFinSucc m) i).1
        (((Basis.singleton (Fin 1) R).prod (Pi.basisFun R (Fin m))).reindex
          (TauCeti.finOneSumEquivFinSucc m) i).2 =
      Pi.basisFun R (Fin (m + 1)) i := by
  rw [coe_prod_reindex_finOneSumEquivFinSucc]
  funext l
  induction i using Fin.cases <;> induction l using Fin.cases <;> simp [Pi.single_apply]

/-- The basis of `R × M` made of `(1, 0)` followed by the vectors `(0, b i)` of a basis `b` of
`M`. -/
def singletonProd (b : Basis (Fin n) R M) : Basis (Fin (n + 1)) R (R × M) :=
  ((Basis.singleton (Fin 1) R).prod b).reindex (TauCeti.finOneSumEquivFinSucc n)

/-- The basis `b.singletonProd` is the product of the unit basis of `R` and `b`, reindexed. -/
theorem singletonProd_def (b : Basis (Fin n) R M) :
    b.singletonProd =
      ((Basis.singleton (Fin 1) R).prod b).reindex (TauCeti.finOneSumEquivFinSucc n) :=
  (rfl)

/-- The basis `b.singletonProd` is `(1, 0), (0, b 0), …, (0, b (n - 1))`. -/
theorem coe_singletonProd (b : Basis (Fin n) R M) :
    ⇑b.singletonProd = Fin.cons (1, 0) fun j ↦ (0, b j) := by
  rw [singletonProd_def, coe_prod_reindex_finOneSumEquivFinSucc, singleton_apply]

/-- The first vector of `b.singletonProd` is `(1, 0)`. -/
@[simp]
theorem singletonProd_zero (b : Basis (Fin n) R M) : b.singletonProd 0 = (1, 0) := by
  rw [coe_singletonProd, Fin.cons_zero]

/-- The other vectors of `b.singletonProd` are those of `b`. -/
@[simp]
theorem singletonProd_succ (b : Basis (Fin n) R M) (i : Fin n) :
    b.singletonProd i.succ = (0, b i) := by
  rw [coe_singletonProd, Fin.cons_succ]

/-- The product basis of `b` and `c` begins with `(b 0, 0)`: reindexed by `Fin (m + n + 1)`, it is
`(b 0, 0)` followed by `(b 1, 0), …, (b m, 0), (0, c 0), …, (0, c (n - 1))`. -/
theorem coe_prod_reindex_finSumFinEquiv_finCongr (b : Basis (Fin (m + 1)) R M)
    (c : Basis (Fin n) R N) :
    ⇑(((b.prod c).reindex finSumFinEquiv).reindex (finCongr (Nat.add_right_comm m 1 n))) =
      Fin.cons (b 0, 0) (Fin.append (fun i ↦ (b i.succ, 0)) (fun j ↦ (0, c j))) := by
  rw [coe_reindex, coe_prod_reindex_finSumFinEquiv, ← Fin.cons_self_tail fun i ↦ (b i, (0 : N)),
    Fin.append_cons]
  funext i
  simp [Fin.tail_def]

/-- Moving `(0, c 0)` to the front of the product basis of `b` and `c` with the cycle
`Fin.cycleRange m` gives `(0, c 0)` followed by
`(b 0, 0), …, (b (m - 1), 0), (0, c 1), …, (0, c n)`. -/
theorem coe_prod_reindex_finSumFinEquiv_cycleRange (b : Basis (Fin m) R M)
    (c : Basis (Fin (n + 1)) R N) :
    ⇑(((b.prod c).reindex finSumFinEquiv).reindex (⟨m, by omega⟩ : Fin (m + n + 1)).cycleRange) =
      Fin.cons (0, c 0) (Fin.append (fun i ↦ (b i, 0)) (fun j ↦ (0, c j.succ))) := by
  set i₀ : Fin (m + n + 1) := ⟨m, by omega⟩
  funext i
  induction i using Fin.cases with
  | zero =>
    have : (finSumFinEquiv.symm i₀ : Fin m ⊕ Fin (n + 1)) = Sum.inr 0 := by
      rw [← finSumFinEquiv_symm_apply_natAdd]
      exact congrArg _ (Fin.ext (by simp [i₀]))
    simp [Fin.cycleRange_symm_zero, this, prod_apply]
  | succ i =>
    induction i using Fin.addCases with
    | left j =>
      have hlt : (Fin.castAdd n j).castSucc < i₀ := by simp [Fin.lt_def, i₀]
      have : (finSumFinEquiv.symm (Fin.castAdd n j).castSucc : Fin m ⊕ Fin (n + 1)) =
          Sum.inl j := by
        rw [← finSumFinEquiv_symm_apply_castAdd]
        exact congrArg _ (Fin.ext (by simp))
      simp [Fin.cycleRange_symm_succ, Fin.succAbove_of_castSucc_lt _ _ hlt, this, prod_apply]
    | right j =>
      have hle : i₀ ≤ (Fin.natAdd m j).castSucc := by simp [Fin.le_def, i₀]
      have : (finSumFinEquiv.symm (Fin.natAdd m j).succ : Fin m ⊕ Fin (n + 1)) =
          Sum.inr j.succ := by
        rw [← finSumFinEquiv_symm_apply_natAdd]
        exact congrArg _ (Fin.ext (by simp; omega))
      simp [Fin.cycleRange_symm_succ, Fin.succAbove_of_le_castSucc _ _ hle, this, prod_apply]

/-- The form of `Module.Basis.coe_prod_reindex_finSumFinEquiv_cycleRange` for an index type
`Fin (k + 1)` with `m + (n + 1) = k + 1`: moving `(0, c 0)` to the front of the product basis of
`b` and `c`, reindexed by `Fin (k + 1)`, gives `(0, c 0)` followed by
`(b 0, 0), …, (b (m - 1), 0), (0, c 1), …, (0, c n)` read through `Fin.cast`. -/
theorem coe_prod_reindex_finSumFinEquiv_finCongr_cycleRange {k : ℕ} (b : Basis (Fin m) R M)
    (c : Basis (Fin (n + 1)) R N) (h : m + (n + 1) = k + 1) :
    ⇑((((b.prod c).reindex finSumFinEquiv).reindex (finCongr h)).reindex
        (⟨m, by omega⟩ : Fin (k + 1)).cycleRange) =
      Fin.cons (0, c 0) fun j ↦
        Fin.append (fun i ↦ (b i, 0)) (fun j ↦ (0, c j.succ)) (Fin.cast (by omega) j) := by
  obtain rfl : k = m + n := by omega
  have hb : ((b.prod c).reindex finSumFinEquiv).reindex (finCongr h) =
      (b.prod c).reindex finSumFinEquiv :=
    eq_of_apply_eq fun i ↦ by
      rw [reindex_apply]
      -- `Fin.cast` along `m + n + 1 = m + n + 1` is the identity by definition.
      rfl
  rw [hb, coe_prod_reindex_finSumFinEquiv_cycleRange]
  -- After `obtain rfl`, the remaining `Fin.cast` is along `m + n = m + n`, the identity by
  -- definition.
  rfl

/-- The product basis of `b` and `c` begins with `(b 0, 0)`, followed by the images under `f × g`
of the product basis of `b'` and `c'`, when `b` is `b 0` followed by the images of `b'` under `f`
and `c` is the image of `c'` under `g`. -/
theorem coe_prod_reindex_finSumFinEquiv_finCongr_eq_cons_prodMap {M' N' : Type*}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (b : Basis (Fin (m + 1)) R M) (c : Basis (Fin n) R N) (b' : Basis (Fin m) R M')
    (c' : Basis (Fin n) R N') (f : M' →ₗ[R] M) (g : N' →ₗ[R] N) (hb : ∀ i, b i.succ = f (b' i))
    (hc : ∀ j, c j = g (c' j)) :
    ⇑(((b.prod c).reindex finSumFinEquiv).reindex (finCongr (Nat.add_right_comm m 1 n))) =
      Fin.cons (b 0, 0) fun j ↦ Prod.map f g ((b'.prod c').reindex finSumFinEquiv j) := by
  rw [coe_prod_reindex_finSumFinEquiv_finCongr, coe_prod_reindex_finSumFinEquiv]
  refine congrArg _ (funext fun j ↦ ?_)
  induction j using Fin.addCases <;> simp [hb, hc]

/-- Moving `(0, c 0)` to the front of the product basis of `b` and `c`, reindexed by `Fin (k + 1)`,
gives `(0, c 0)` followed by the images under `f × g` of the product basis of `b'` and `c'`, when
`b` is the image of `b'` under `f` and `c` is `c 0` followed by the images of `c'` under `g`. -/
theorem coe_prod_reindex_finSumFinEquiv_finCongr_cycleRange_eq_cons_prodMap {k : ℕ}
    {M' N' : Type*} [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (b : Basis (Fin m) R M) (c : Basis (Fin (n + 1)) R N) (b' : Basis (Fin m) R M')
    (c' : Basis (Fin n) R N') (f : M' →ₗ[R] M) (g : N' →ₗ[R] N) (hb : ∀ i, b i = f (b' i))
    (hc : ∀ j, c j.succ = g (c' j)) (h : m + (n + 1) = k + 1) :
    ⇑((((b.prod c).reindex finSumFinEquiv).reindex (finCongr h)).reindex
        (⟨m, by omega⟩ : Fin (k + 1)).cycleRange) =
      Fin.cons (0, c 0) fun j ↦ Prod.map f g
        ((((b'.prod c').reindex finSumFinEquiv).reindex (finCongr (by omega : m + n = k))) j) := by
  rw [coe_prod_reindex_finSumFinEquiv_finCongr_cycleRange]
  refine congrArg _ (funext fun j ↦ ?_)
  obtain ⟨j, rfl⟩ := (finCongr (by omega : m + n = k)).surjective j
  rw [reindex_apply, Equiv.symm_apply_apply, coe_prod_reindex_finSumFinEquiv]
  induction j using Fin.addCases <;> simp [hb, hc]

/-- A basis indexed by `Fin n × Fin 2`, reindexed by `Fin k` for `n * 2 = k` through
`finProdFinEquiv`, lists its vectors in the interleaved order
`d (0, 0), d (0, 1), …, d (n - 1, 0), d (n - 1, 1)`. -/
theorem coe_reindex_finProdFinEquiv {k : ℕ} (d : Basis (Fin n × Fin 2) R M) (h : n * 2 = k) :
    ⇑(d.reindex (finProdFinEquiv.trans (finCongr h))) =
      fun r ↦ d (finProdFinEquiv.symm (Fin.cast h.symm r)) := by
  funext r
  simp only [coe_reindex, Function.comp_apply, Equiv.symm_trans_apply, finCongr_symm,
    finCongr_apply]

/-- The product of bases `d₁` and `d₂` indexed by `Fin m × Fin 2` and `Fin n × Fin 2`, reindexed
by `(Fin m ⊕ Fin n) × Fin 2 ≃ Fin (m + n) × Fin 2` and then interleaved, lists the interleaved
`d₁` in the first factor followed by the interleaved `d₂` in the second factor, read through
`Fin.cast` for `k = k₁ + k₂`. -/
theorem coe_reindex_prod_finProdFinEquiv {k k₁ k₂ : ℕ} (d₁ : Basis (Fin m × Fin 2) R M)
    (d₂ : Basis (Fin n × Fin 2) R N) (h₁ : m * 2 = k₁) (h₂ : n * 2 = k₂) (h : (m + n) * 2 = k)
    (hk : k = k₁ + k₂) :
    ⇑(((d₁.prod d₂).reindex
        ((Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _)))).reindex
          (finProdFinEquiv.trans (finCongr h))) =
      fun r ↦ Fin.append
        (fun i ↦ (d₁.reindex (finProdFinEquiv.trans (finCongr h₁)) i, (0 : N)))
        (fun j ↦ ((0 : M), d₂.reindex (finProdFinEquiv.trans (finCongr h₂)) j))
        (Fin.cast hk r) := by
  subst h₁ h₂ hk
  funext r
  rw [coe_reindex_finProdFinEquiv, coe_reindex_finProdFinEquiv, coe_reindex_finProdFinEquiv]
  beta_reduce
  simp only [Fin.cast_eq_self]
  -- Both sides read off the pair `(⌊r / 2⌋, r mod 2)`, shifted by `m` in the second block.
  induction r using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    have : finProdFinEquiv.symm (Fin.cast h.symm (Fin.castAdd (n * 2) i)) =
        (Fin.castAdd n (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2) := by
      ext <;> simp [finProdFinEquiv_symm_apply]
    rw [this]
    simp [reindex_apply]
  | right j =>
    rw [Fin.append_right]
    have : finProdFinEquiv.symm (Fin.cast h.symm (Fin.natAdd (m * 2) j)) =
        (Fin.natAdd m (finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2) := by
      ext <;> simp [finProdFinEquiv_symm_apply]
      omega
    rw [this]
    simp [reindex_apply]

/-- The interleaved basis `(b 0, 0), (0, b 0), …, (b (n - 1), 0), (0, b (n - 1))` of `M × M`
attached to a basis `b` of `M` indexed by `Fin n`, itself indexed by `Fin k` for `n * 2 = k`. -/
def interleave {k : ℕ} (b : Basis (Fin n) R M) (h : n * 2 = k) : Basis (Fin k) R (M × M) :=
  ((b.prod b).reindex (TauCeti.sumEquivProdFinTwo (Fin n))).reindex
    (finProdFinEquiv.trans (finCongr h))

@[simp]
theorem interleave_cast_finProdFinEquiv_zero {k : ℕ} (b : Basis (Fin n) R M) (h : n * 2 = k)
    (i : Fin n) : b.interleave h (Fin.cast h (finProdFinEquiv (i, 0))) = (b i, 0) := by
  rw [interleave, coe_reindex_finProdFinEquiv]
  simp [prod_apply]

@[simp]
theorem interleave_cast_finProdFinEquiv_one {k : ℕ} (b : Basis (Fin n) R M) (h : n * 2 = k)
    (i : Fin n) : b.interleave h (Fin.cast h (finProdFinEquiv (i, 1))) = (0, b i) := by
  rw [interleave, coe_reindex_finProdFinEquiv]
  simp [prod_apply]

/-- The coordinate of `x` in the interleaved basis at the vector `(b i, 0)` is the coordinate of the
first component of `x` at `b i`. -/
@[simp]
theorem interleave_repr_cast_finProdFinEquiv_zero {k : ℕ} (b : Basis (Fin n) R M) (h : n * 2 = k)
    (x : M × M) (i : Fin n) :
    (b.interleave h).repr x (Fin.cast h (finProdFinEquiv (i, 0))) = b.repr x.1 i := by
  simp [interleave]

/-- The coordinate of `x` in the interleaved basis at the vector `(0, b i)` is the coordinate of the
second component of `x` at `b i`. -/
@[simp]
theorem interleave_repr_cast_finProdFinEquiv_one {k : ℕ} (b : Basis (Fin n) R M) (h : n * 2 = k)
    (x : M × M) (i : Fin n) :
    (b.interleave h).repr x (Fin.cast h (finProdFinEquiv (i, 1))) = b.repr x.2 i := by
  simp [interleave]

/-- The interleaved basis of the image of `b` under a linear equivalence `e` is the image of the
interleaved basis of `b` under `e × e`. -/
theorem interleave_map {k : ℕ} (b : Basis (Fin n) R M) (h : n * 2 = k) (e : M ≃ₗ[R] N) :
    (b.map e).interleave h = (b.interleave h).map (e.prodCongr e) := by
  ext i : 1
  obtain ⟨⟨j, ε⟩, rfl⟩ := (finProdFinEquiv.trans (finCongr h)).surjective i
  fin_cases ε <;> simp

/-- The interleaved basis indexed by `Fin k`, precomposed with a `Fin.cast`, is the interleaved
basis indexed by `Fin k'`. -/
@[simp]
theorem interleave_comp_cast {k k' : ℕ} (b : Basis (Fin n) R M) (h : n * 2 = k) (hk : k' = k) :
    ⇑(b.interleave h) ∘ Fin.cast hk = b.interleave (h.trans hk.symm) := by
  subst hk
  simp

end Prod

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {k : ℕ} {W : Submodule R V}
  {v : V}

/-- For a basis `c` of `V` beginning with `v` and continuing with a basis `b` of `W`, and a family
`u` in `W`, the determinant of `v, u 0, …, u (k - 1)` with respect to `c` is that of `u` with
respect to `b`: `u ↦ c.det (v, u)` is an alternating form on `W` taking the value `1` on `b`. -/
theorem det_finCons_eq_det (b : Basis (Fin k) R W) (c : Basis (Fin (k + 1)) R V)
    (hc : ⇑c = Fin.cons v (W.subtype ∘ b)) (u : Fin k → W) :
    c.det (Fin.cons v (W.subtype ∘ u)) = b.det u := by
  let f : W [⋀^Fin k]→ₗ[R] R := (c.det.curryLeft v).compLinearMap W.subtype
  have hf (u : Fin k → W) : f u = c.det (Fin.cons v (W.subtype ∘ u)) := by
    simp only [f, AlternatingMap.compLinearMap_apply, AlternatingMap.curryLeft_apply_apply,
      Matrix.vecCons, Function.comp_def]
  have h1 : f b = 1 := by rw [hf, ← hc, c.det_self]
  rw [← hf, f.eq_smul_basis_det b, h1, one_smul]

end CommRing

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {k : ℕ}
  {W : Submodule K V}

/-- **A vector outside a hyperplane, followed by a basis of the hyperplane, is a basis.** For a
space `V` of dimension `k + 1`, a basis `b` of a subspace `W` indexed by `Fin k` and `v ∉ W`, the
vectors `v, b 0, …, b (k - 1)` form a basis of `V`. -/
def mkFinConsOfNotMem (v : V) (b : Basis (Fin k) K W) (hv : v ∉ W) (hV : finrank K V = k + 1) :
    Basis (Fin (k + 1)) K V :=
  basisOfLinearIndependentOfCardEqFinrank
    ((b.linearIndependent.map' W.subtype W.ker_subtype).finCons (by
      rwa [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]))
    (by rw [Fintype.card_fin, hV])

@[simp]
theorem coe_mkFinConsOfNotMem (v : V) (b : Basis (Fin k) K W) (hv : v ∉ W)
    (hV : finrank K V = k + 1) : ⇑(mkFinConsOfNotMem v b hv hV) = Fin.cons v (W.subtype ∘ b) :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

end DivisionRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {k : ℕ} {W : Submodule K V}

/-- **The vectors `v, b 0, …, b (k - 1)` form a basis.** For a basis `b` of a subspace `W` of
codimension one and `v ∉ W`, their determinant with respect to any basis of `V` is nonzero. -/
theorem det_finCons_ne_zero (e : Basis (Fin (k + 1)) K V) (b : Basis (Fin k) K W) {v : V}
    (hv : v ∉ W) : e.det (Fin.cons v (W.subtype ∘ b)) ≠ 0 := by
  have hV : finrank K V = k + 1 := e.finrank_eq_of_fin
  rw [← coe_mkFinConsOfNotMem v b hv hV]
  exact (e.isUnit_det _).ne_zero

end Field

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If a linear functional `f` takes the value one on `v`, then `v` followed by any basis `b` of
the kernel of `f` is a basis: `M` is the direct sum of `R v` and the kernel of `f`. -/
theorem exists_basis_finCons_of_apply_eq_one {f : M →ₗ[R] R} {v : M} (hf : f v = 1) {m : ℕ}
    (b : Basis (Fin m) R (LinearMap.ker f)) :
    ∃ c : Basis (Fin (m + 1)) R M, c 0 = v ∧ ∀ i, c i.succ = b i := by
  refine ⟨.mkFinCons v b (fun a x hx hax ↦ ?_) (fun z ↦ ⟨-f z, by simp [hf]⟩), by simp, by simp⟩
  simpa [hf, LinearMap.mem_ker.1 hx] using congrArg f hax

end Ring

end Module.Basis
