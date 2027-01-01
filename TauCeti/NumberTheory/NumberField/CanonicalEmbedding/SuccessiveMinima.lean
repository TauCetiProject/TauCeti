/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ModuleCovolume
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ReducedBasis
import Mathlib.Analysis.Convex.Measure
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Analysis.Convex.Gauge.StarConvex
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.LocallyConvex.Absorbent
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.Order.Northcott.Basic

/-!
# Successive minima and Minkowski's second theorem over a number field

Let `K` be a number field of degree `d`, let `ι` be a finite type, and let `Λ` be an
`𝓞 K`-submodule of `ι → K` whose mixed image `Λ.mixedImage` is a full lattice in
`ι → mixedSpace K` (`Submodule.isZLattice_mixedImage`). For a convex body `B` in
`ι → mixedSpace K` with `0` in its interior, the `l`-th **successive minimum of `Λ` over `K`**,
`Submodule.successiveMinimum Λ B l`, is the infimum of the `t > 0` for which `t • B` contains
the images of `l + 1` vectors of `Λ` linearly independent over `K`. It is indexed from `0`, like
`ZLattice.successiveMin`. It vanishes from the dimension of the `K`-span of `Λ` on, which is `#ι`
for a full lattice, since no such family exists there. Most results below hold for more general sets
`B` and modules `Λ`, and say so.

These are the minima of Bombieri and Gubler's adelic geometry of numbers, stated for the real
lattice `Λ.mixedImage` of rank `d * #ι` instead of in the adèles. Writing `μ` for the minima over
`K` and `λ` for the real minima of `Λ.mixedImage` (`ZLattice.successiveMinNat`), this file proves
that the minima over `K` are attained, all by a single family of `#ι` vectors independent over
`K`, compares them with the real minima, and deduces Minkowski's second theorem over `K`.

Without any balancedness assumption on `B`:

```text
λ l  ≤  μ l  ≤  λ (d * l)        (l < #ι),
```

and `μ 0 = λ 0` (`Submodule.successiveMinimum_zero_eq_successiveMin_mixedImage`).
The first inequality holds because vectors independent over `K` have images independent over `ℝ`;
the second because `d * l + 1` vectors independent over `ℝ` come from vectors of `Λ` that span more
than `l` dimensions over `K`. When `B` is moreover balanced at every infinite
place (`∀ z ∈ B, ∀ a, (∀ w, normAtPlace w a ≤ 1) → (fun i ↦ a * z i) ∈ B`), multiplying `l + 1`
`K`-independent vectors of `Λ` by
`reducedIntegralBasis K` gives `d * (l + 1)` `ℝ`-independent vectors in `Λ.mixedImage`
(`NumberField.mixedEmbedding.linearIndependent_real_mixedEmbedding_mul`), yielding

```text
λ (d * (l + 1) - 1)  ≤  c_K * μ l        (l < #ι),
```

where `c_K = integralBasisHouse K ≤ max 1 (d / 2) * √|discr K|` and `c_ℚ = 1`. Combining these
blockwise comparisons with Minkowski's second theorem over `ℝ` yields **Minkowski's second theorem
over `K`**:

```text
2 ^ (d n) / ((d n)! · c_K ^ (d n)) · covolume Λ.mixedImage μ
  ≤ (∏ l, μ l ^ d) · μ B
  ≤ 2 ^ (d n) · covolume Λ.mixedImage μ,
```

where `n = #ι`, the upper bound holds for any compact symmetric convex set `B`, and the lower bound
holds for any compact convex neighbourhood `B` of `0` balanced at every infinite place.

## Main definitions

* `Submodule.successiveMinimum Λ B l`: the `l`-th successive minimum of `Λ` over `K` with
  respect to `B`.

## Main results

* `Submodule.successiveMinimum_of_rank_span_le`, `Submodule.successiveMinimum_of_finrank_span_le`
  and `Submodule.successiveMinimum_of_card_le`: the minima vanish from the rank of the `K`-span of
  `Λ` on, in particular from `#ι` on.
* `Submodule.successiveMinimum_smul`: the minima scale inversely with positive dilations of `B`.
* `Submodule.exists_pos_linearIndependent_mem_smul`: for an absorbent set `B` and `l` below the
  rank of the `K`-span of `Λ`, some positive dilate of `B` contains the images of `l + 1`
  vectors of `Λ` independent over `K`, so the infimum defining `μ l` is over a nonempty set.
* `Submodule.exists_gauge_le_successiveMinimum`: for a bounded absorbent set `B` and `l` below the
  dimension of the `K`-span of `Λ`, there are `l + 1` independent vectors of `Λ` whose images have
  gauge at most `μ l`.
* `Submodule.isLeast_successiveMinimum`: for a bounded closed absorbent set `B` and `l` below the
  dimension of the `K`-span of `Λ`, the infimum defining `μ l` is attained.
* `Submodule.successiveMinimum_le_iff`: for a bounded closed absorbent set `B` star-shaped about
  zero, `l` below the dimension of the `K`-span of `Λ` and `t > 0`, `μ l ≤ t` exactly when `t • B`
  contains the images of `l + 1` vectors of `Λ` independent over `K`.
* `Submodule.successiveMinimum_pos` and `Submodule.monotoneOn_successiveMinimum`: below the
  dimension of the `K`-span of `Λ`, the minima are positive for a bounded absorbent set `B`, and
  nondecreasing in `l` for an absorbent set `B`.
* `Submodule.successiveMinimum_antitone_body` and `Submodule.successiveMinimum_antitone_lattice`:
  at every index, the minima decrease when an absorbent set `B` is enlarged, and when `Λ` is
  enlarged within its `K`-span.
* `Submodule.exists_linearIndependent_mem_smul_successiveMinimum`: for `n` at most the dimension of
  the `K`-span of `Λ`, there are `n` vectors of `Λ`, independent over `K`, the `l`-th of them with
  image in `μ l • B`.
* `Submodule.successiveMin_mixedImage_le`,
  `Submodule.successiveMinimum_le_successiveMin_mixedImage`,
  `Submodule.successiveMinimum_zero_eq_successiveMin_mixedImage`, and
  `Submodule.successiveMin_mixedImage_le_mul`: comparisons between `μ` and `λ`. They compare the
  admissible dilations, so they need neither a discrete nor a full `Λ.mixedImage`.
* `Submodule.finrank_span_setOf_mem` and `Submodule.span_setOf_mem_eq_span_image`: the rank and
  initial-segment span of the lattice points in a positive dilate.
* `Submodule.prod_successiveMinimum_pow_mul_measure_le_two_pow_mul_covolume` and
  `Submodule.two_pow_div_factorial_mul_covolume_le_prod_successiveMinimum_pow_mul_measure`
  (together with their `measureReal` counterparts): Minkowski's second theorem over `K`.

## Implementation notes

Attainment uses finiteness: a bounded dilate of `B` holds the images of only finitely many vectors
of `Λ`, so a single family is admissible for dilations arbitrarily close to `μ l`, and, if `B` is
closed, also for `μ l` itself. In the same way no vector of `Λ` has gauge in some interval just
above `μ l`, which bounds the gauge of an admissible family without closedness
(`Submodule.exists_gauge_le_successiveMinimum`). That every dilation `t ≥ μ l` is admissible uses in
addition that `B` is star-shaped about zero (`IsClosed.gauge_le_iff_mem_smul`). A single family
realizing all the minima is then assembled one vector at a time, since `l + 1` independent vectors
realizing `μ l` include one outside the span of the `l` already chosen; Cassels' greedy construction
with its minimality clause is not needed.

Admissible dilations exist for `l` below the rank of the `K`-span of `Λ`, because a positive dilate
of an absorbent set contains any given finite family. Positivity follows from the gauge bound, since
the gauge of a bounded absorbent set vanishes only at zero. For a full lattice `Λ.mixedImage` the
dimension of the span is `#ι` (`Submodule.finrank_span_eq_card_of_isZLattice`).

The bounds on the index are stated with the cardinal `Module.rank` where `ι` may be infinite. Where
`ι` is finite, the span is finite-dimensional and they use `Module.finrank`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Appendix C.2, Definition C.2.9, Remark C.2.10, and Theorem C.2.11.
* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Springer, 1959, Chapter VIII.
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics **785**, Springer, 1980,
  Chapter IV.
* The definition and the proofs of attainment and basic comparisons adapt
  `DiophantineApproximation/FieldMinima.lean` of R. Stephan's `Subspace-Theorems` formalization
  (Apache 2.0), <https://github.com/rwst/Subspace-Theorems>, to the real successive minima
  `ZLattice.successiveMin` of Tau Ceti.
-/

public section

open MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.NumberField
open scoped Pointwise Topology

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*}

/-- The `l`-th **successive minimum over `K`** of an `𝓞 K`-submodule `Λ` of `ι → K` with respect
to a set `B` of `ι → mixedSpace K`: the infimum of the `t > 0` for which the dilate `t • B`
contains the mixed embeddings of `l + 1` vectors of `Λ` linearly independent over `K`. It is
indexed from `0`, like `ZLattice.successiveMin`.

From the rank of the `K`-span of `Λ` on, and so from `l = #ι` on, there is no such family, and the
value is the junk value `sInf ∅ = 0` (`Submodule.successiveMinimum_of_rank_span_le`,
`Submodule.successiveMinimum_of_card_le`). Below this rank, for finite `ι`, a discrete
`Λ.mixedImage` and a convex body `B` with `0` in its interior, the infimum is attained and positive
(`Submodule.successiveMinimum_le_iff`, `Submodule.successiveMinimum_pos`). -/
noncomputable def successiveMinimum (Λ : Submodule (𝓞 K) (ι → K))
    (B : Set (ι → mixedSpace K)) (l : ℕ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧
    ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B}

theorem successiveMinimum_def (Λ : Submodule (𝓞 K) (ι → K))
    (B : Set (ι → mixedSpace K)) (l : ℕ) :
    successiveMinimum Λ B l = sInf {t : ℝ | 0 < t ∧ ∃ x : Fin (l + 1) → ι → K,
      LinearIndependent K x ∧
        ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B} :=
  (rfl)

variable {Λ : Submodule (𝓞 K) (ι → K)} {l : ℕ}

theorem successiveMinimum_nonneg (Λ : Submodule (𝓞 K) (ι → K))
    (B : Set (ι → mixedSpace K)) (l : ℕ) : 0 ≤ successiveMinimum Λ B l :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

/-- A dilate `t • B` containing the images of `l + 1` vectors of `Λ` independent over `K` bounds
the `l`-th successive minimum by `t`. -/
theorem successiveMinimum_le {B : Set (ι → mixedSpace K)} {t : ℝ} (ht : 0 < t)
    {x : Fin (l + 1) → ι → K} (hx : LinearIndependent K x) (hxΛ : ∀ k, x k ∈ Λ)
    (hxB : ∀ k, (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B) :
    successiveMinimum Λ B l ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨ht, x, hx, fun k ↦ ⟨hxΛ k, hxB k⟩⟩

/-- A set whose `K`-span has rank greater than `l`, possibly infinite, contains `l + 1` vectors
independent over `K`. -/
private theorem exists_linearIndependent_of_lt_rank_span {s : Set (ι → K)}
    (hl : (l : Cardinal) < Module.rank K (span K s)) :
    ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧ ∀ k, x k ∈ s := by
  obtain ⟨b, hbs, hbspan, hb⟩ := exists_linearIndependent K s
  rw [← hbspan, rank_span_set hb, ← Cardinal.natCast_add_one_le_iff, ← Nat.cast_succ,
    ← Cardinal.lift_mk_fin, ← Cardinal.lift_uzero (Cardinal.mk b), Cardinal.lift_mk_le'] at hl
  obtain ⟨e⟩ := hl
  exact ⟨_, hb.comp _ e.injective, fun k ↦ hbs (e k).property⟩

/-- If the mixed embeddings of a set of module points lie in a positive dilate `t • B` and the
cardinal rank of their `K`-span exceeds `l`, the `l`-th successive minimum is at most `t`. -/
theorem successiveMinimum_le_of_lt_rank_span {B : Set (ι → mixedSpace K)} {t : ℝ}
    (ht : 0 < t) {s : Set (ι → K)}
    (hsΛ : s ⊆ Λ) (hsB : ∀ x ∈ s, (fun j ↦ mixedEmbedding K (x j)) ∈ t • B)
    (hl : (l : Cardinal) < Module.rank K (span K s)) : successiveMinimum Λ B l ≤ t := by
  obtain ⟨x, hx, hxs⟩ := exists_linearIndependent_of_lt_rank_span hl
  exact successiveMinimum_le ht hx (fun k ↦ hsΛ (hxs k)) fun k ↦ hsB _ (hxs k)

/-- Dilating `B` by `c > 0` divides every successive minimum over `K` by `c`. -/
theorem successiveMinimum_smul (Λ : Submodule (𝓞 K) (ι → K)) (B : Set (ι → mixedSpace K))
    {c : ℝ} (hc : 0 < c) (l : ℕ) :
    successiveMinimum Λ (c • B) l = successiveMinimum Λ B l / c := by
  rw [successiveMinimum_def, successiveMinimum_def, div_eq_inv_mul, ← smul_eq_mul,
    ← Real.sInf_smul_of_nonneg (inv_nonneg.2 hc.le)]
  congr 1
  ext t
  simp only [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'), inv_inv, smul_eq_mul,
    Set.mem_ofPred_eq, smul_smul, mul_comm t c, mul_pos_iff_of_pos_left hc]

/-- From the rank of the `K`-span of `Λ` on, the successive minima over `K` vanish: `Λ` holds no
`l + 1` vectors independent over `K` if this rank is at most `l`. -/
theorem successiveMinimum_of_rank_span_le (B : Set (ι → mixedSpace K))
    (hl : Module.rank K (span K (Λ : Set (ι → K))) ≤ l) : successiveMinimum Λ B l = 0 := by
  rw [successiveMinimum_def]
  refine (congrArg sInf (Set.eq_empty_of_forall_notMem ?_)).trans Real.sInf_empty
  rintro t ⟨-, x, hx, hxΛ⟩
  have h : ((l + 1 : ℕ) : Cardinal) ≤ Module.rank K (span K (Λ : Set (ι → K))) :=
    le_rank_iff.2 ⟨fun k ↦ ⟨x k, subset_span (hxΛ k).1⟩, .of_comp (Submodule.subtype _) hx⟩
  exact absurd (Nat.cast_le.1 (h.trans hl)) (Nat.not_succ_le_self l)

/-- From the dimension of the `K`-span of `Λ` on, the successive minima over `K` vanish, if this
span is finite-dimensional. See `Submodule.successiveMinimum_of_rank_span_le` for the version with
cardinals, which needs no finiteness. -/
theorem successiveMinimum_of_finrank_span_le [Module.Finite K (span K (Λ : Set (ι → K)))]
    (B : Set (ι → mixedSpace K)) (hl : finrank K (span K (Λ : Set (ι → K))) ≤ l) :
    successiveMinimum Λ B l = 0 :=
  successiveMinimum_of_rank_span_le B (by rw [← finrank_eq_rank]; exact_mod_cast hl)

/-- From `#ι` on the successive minima over `K` vanish: `ι → K` holds no `#ι + 1` vectors
independent over `K`. -/
@[simp]
theorem successiveMinimum_of_card_le [Fintype ι] (Λ : Submodule (𝓞 K) (ι → K))
    (B : Set (ι → mixedSpace K)) (hl : Fintype.card ι ≤ l) :
    successiveMinimum Λ B l = 0 :=
  successiveMinimum_of_finrank_span_le B <|
    (finrank_le _).trans ((finrank_fintype_fun_eq_card K).trans_le hl)

/-- **Enlarging the body decreases the successive minima over `K`.** If `B ⊆ B'` and `B` is
absorbent, then every successive minimum with respect to `B'` is at most the corresponding minimum
with respect to `B`. No hypothesis on `Λ` is needed. -/
theorem successiveMinimum_antitone_body (Λ : Submodule (𝓞 K) (ι → K))
    {B B' : Set (ι → mixedSpace K)} (hB : Absorbent ℝ B) (hBB' : B ⊆ B') (l : ℕ) :
    successiveMinimum Λ B' l ≤ successiveMinimum Λ B l := by
  by_cases h : ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧ ∀ k, x k ∈ Λ
  · obtain ⟨x, hx, hxΛ⟩ := h
    obtain ⟨t, ht, hxB⟩ :=
      hB.exists_pos_forall_mem_smul fun k j ↦ mixedEmbedding K (x k j)
    exact csInf_le_csInf ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨t, ht, x, hx, fun k ↦ ⟨hxΛ k, hxB k⟩⟩
      fun s ⟨hs, y, hy, hyB⟩ ↦ ⟨hs, y, hy, fun k ↦ ⟨(hyB k).1, Set.smul_set_mono hBB' (hyB k).2⟩⟩
  · -- Without `l + 1` independent vectors in `Λ`, both minima are `0`.
    refine le_of_eq_of_le ?_ (successiveMinimum_nonneg Λ B l)
    rw [successiveMinimum_def, ← Real.sInf_empty]
    congr 1
    exact Set.eq_empty_of_forall_notMem fun t ⟨_, x, hx, hxB⟩ ↦ h ⟨x, hx, fun k ↦ (hxB k).1⟩

/-- For an absorbent set `B` and `l` below the rank of the `K`-span of `Λ`, which may be infinite,
some positive dilate of `B` contains the images of `l + 1` vectors of `Λ` independent over `K`: the
infimum defining `Submodule.successiveMinimum Λ B l` is over a nonempty set. -/
theorem exists_pos_linearIndependent_mem_smul {B : Set (ι → mixedSpace K)} (hB : Absorbent ℝ B)
    (hl : (l : Cardinal) < Module.rank K (span K (Λ : Set (ι → K)))) :
    ∃ t : ℝ, 0 < t ∧ ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧
      ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B := by
  obtain ⟨x, hx, hxΛ⟩ := exists_linearIndependent_of_lt_rank_span hl
  obtain ⟨t, ht, hxB⟩ := hB.exists_pos_forall_mem_smul fun k j ↦ mixedEmbedding K (x k j)
  exact ⟨t, ht, x, hx, fun k ↦ ⟨hxΛ k, hxB k⟩⟩

/-- The successive minima over `K` with respect to an absorbent set are nondecreasing below the
rank of the `K`-span of `Λ`; if this rank is infinite, they are nondecreasing on all of `ℕ`. From a
finite rank on they vanish (`Submodule.successiveMinimum_of_finrank_span_le`), so there a positive
minimum is followed by a smaller one. -/
theorem monotoneOn_successiveMinimum {B : Set (ι → mixedSpace K)} (hB : Absorbent ℝ B) :
    MonotoneOn (successiveMinimum Λ B)
      {l : ℕ | (l : Cardinal) < Module.rank K (span K (Λ : Set (ι → K)))} := by
  intro i _ j hj hij
  have hle : i + 1 ≤ j + 1 := by omega
  exact csInf_le_csInf ⟨0, fun _ ht ↦ ht.1.le⟩ (exists_pos_linearIndependent_mem_smul hB hj)
    fun t ⟨ht, x, hx, hxB⟩ ↦
      ⟨ht, x ∘ Fin.castLE hle, hx.comp _ (Fin.castLE_injective hle), fun k ↦ hxB _⟩

/-- **Enlarging the `𝓞 K`-submodule within its `K`-span decreases the successive minima over `K`**,
at every index and with respect to any set `B`. In particular this applies to every larger `Λ'` when
`Λ` spans `ι → K` over `K`. The field `K` may be an infinite algebraic extension of `ℚ`. -/
theorem successiveMinimum_antitone_lattice [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {Λ Λ' : Submodule (𝓞 K) (ι → K)} (hΛ : Λ ≤ Λ')
    (hspan : (Λ' : Set (ι → K)) ⊆ span K (Λ : Set (ι → K))) (B : Set (ι → mixedSpace K)) (l : ℕ) :
    successiveMinimum Λ' B l ≤ successiveMinimum Λ B l := by
  by_cases h : ∃ t : ℝ, 0 < t ∧ ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧
      ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B
  · exact csInf_le_csInf ⟨0, fun _ ht ↦ ht.1.le⟩ h
      fun t ⟨ht, x, hx, hxB⟩ ↦ ⟨ht, x, hx, fun k ↦ ⟨hΛ (hxB k).1, (hxB k).2⟩⟩
  · -- A common multiple of an admissible family in `Λ'` is one in `Λ`, so both minima are `0`.
    refine le_of_eq_of_le ?_ (successiveMinimum_nonneg Λ B l)
    rw [successiveMinimum_def]
    refine (congrArg sInf (Set.eq_empty_of_forall_notMem ?_)).trans Real.sInf_empty
    refine fun t ⟨ht, x, hx, hxB⟩ ↦ h ?_
    obtain ⟨N, hN, hNx'⟩ := exists_smul_mem_of_forall_exists_smul_mem (Λ.restrictScalars ℤ)
      Finset.univ fun k _ ↦ exists_zsmul_mem_of_mem_span (hspan (hxB k).1)
    have hNx (k) : N.natAbs • x k ∈ Λ := by
      obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (dvd_refl N)
      rw [← natCast_zsmul, hc, mul_comm, mul_smul]
      exact Λ.toAddSubgroup.zsmul_mem (hNx' k (Finset.mem_univ k)) c
    have hN' : 0 < (N.natAbs : ℝ) := Nat.cast_pos.2 (Int.natAbs_pos.2 hN)
    refine ⟨N.natAbs * t, mul_pos hN' ht, fun k ↦ N.natAbs • x k, ?_, fun k ↦ ⟨hNx k, ?_⟩⟩
    · simpa only [Units.smul_def, Units.val_mk0, Nat.cast_smul_eq_nsmul, Pi.smul_def'] using
        hx.units_smul fun _ ↦
          Units.mk0 (N.natAbs : K) (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hN))
    · rw [mul_smul]
      exact ⟨_, (hxB k).2, funext fun j ↦
        (Nat.cast_smul_eq_nsmul ℝ _ _).trans (map_nsmul (mixedEmbedding K) _ (x k j)).symm⟩

/-- Let the `K`-span of `Λ` have rank at most `n`. Any family of `n` independent vectors of `Λ`
realizing the successive minima with respect to a set `B` star-shaped about zero spans the lattice
points in a positive dilate of `B` with its first `r` vectors, where `r` is the rank of those
lattice points. Such a family exists for a discrete `Λ.mixedImage` and a bounded closed absorbent
set, see `Submodule.exists_linearIndependent_mem_smul_successiveMinimum`. -/
theorem span_setOf_mem_eq_span_image {B : Set (ι → mixedSpace K)} (hBs : StarConvex ℝ 0 B) {n : ℕ}
    (hn : Module.rank K (span K (Λ : Set (ι → K))) ≤ n) {t : ℝ} (ht : 0 < t)
    {x : Fin n → ι → K} (hx : LinearIndependent K x) (hxΛ : ∀ l, x l ∈ Λ)
    (hxB : ∀ l : Fin n, (fun j ↦ mixedEmbedding K (x l j)) ∈ successiveMinimum Λ B l • B) :
    span K {a | a ∈ Λ ∧ (fun j ↦ mixedEmbedding K (a j)) ∈ t • B} =
      span K (x '' {l | l.val < finrank K (span K {a | a ∈ Λ ∧
        (fun j ↦ mixedEmbedding K (a j)) ∈ t • B})}) := by
  let s : Set (ι → K) := {a | a ∈ Λ ∧ (fun j ↦ mixedEmbedding K (a j)) ∈ t • B}
  have hsΛ : s ⊆ Λ := fun _ ha ↦ ha.1
  let U := span K s
  have hU : Module.rank K U ≤ n := (rank_mono (span_mono hsΛ)).trans hn
  have : Module.Finite K U := rank_lt_aleph0_iff.1 (hU.trans_lt Cardinal.natCast_lt_aleph0)
  have hle : span K (x '' {l | l.val < finrank K U}) ≤ U := by
    refine span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    have hμ : successiveMinimum Λ B l ≤ t :=
      successiveMinimum_le_of_lt_rank_span ht hsΛ (fun _ (ha : _ ∈ s) ↦ ha.2)
        (lt_rank_of_lt_finrank hl)
    -- A dilate `c • B` with `0 ≤ c ≤ t` lies in `t • B`, as `B` is star-shaped about zero.
    obtain ⟨z, hz, hzx⟩ := hxB l
    refine subset_span ⟨hxΛ l, (successiveMinimum Λ B l / t) • z, hBs.smul_mem hz
      (div_nonneg (successiveMinimum_nonneg Λ B l) ht.le) ((div_le_one ht).2 hμ), ?_⟩
    exact (smul_smul _ _ _).trans ((congrArg (· • z) (mul_div_cancel₀ _ ht.ne')).trans hzx)
  have hdim : finrank K (span K (x '' {l | l.val < finrank K U})) = finrank K U := by
    rw [Set.image_eq_range]
    exact (finrank_span_eq_card (hx.comp _ Subtype.val_injective)).trans
      (Fintype.card_fin_lt_of_le (finrank_le_of_rank_le hU))
  exact (eq_of_le_of_finrank_eq hle hdim).symm

/-- If a dilate `t • B` with `0 ≤ t` contains a nonzero vector, then `0 < t`. -/
private theorem pos_of_mem_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {B : Set E} {t : ℝ}
    (ht : 0 ≤ t) {v : E} (hv : v ≠ 0) (h : v ∈ t • B) : 0 < t := by
  refine ht.lt_of_ne' ?_
  rintro rfl
  exact hv (Set.zero_smul_set_subset _ h)

/-- The mixed embedding of an integral multiple of a vector of `Λ` lies in the mixed image. -/
private theorem mixedEmbedding_mul_mem_mixedImage (a : 𝓞 K) {x : ι → K} (hx : x ∈ Λ) :
    (fun i ↦ mixedEmbedding K ((a : K) * x i)) ∈ Λ.mixedImage :=
  mem_mixedImage.2 ⟨a • x, Λ.smul_mem a hx, by ext1 i; simp [Algebra.smul_def]⟩

variable [NumberField K]

/-- If the mixed image of `Λ` is discrete, `B` is bounded and absorbent and `l` is below the
dimension of the `K`-span of `Λ`, there are `l + 1` vectors of `Λ` independent over `K` whose images
have gauge at most the `l`-th successive minimum `μ l`. If `B` is not closed or not star-shaped
about zero, the images need not lie in `μ l • B`; if it is both, see
`Submodule.successiveMinimum_le_iff`. The span is finite-dimensional because `ι` is finite. -/
theorem exists_gauge_le_successiveMinimum [Finite ι] [DiscreteTopology Λ.mixedImage]
    {B : Set (ι → mixedSpace K)} (hB : Bornology.IsBounded B) (hBa : Absorbent ℝ B)
    (hl : l < finrank K (span K (Λ : Set (ι → K)))) :
    ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧ ∀ k, x k ∈ Λ ∧
      gauge B (fun j ↦ mixedEmbedding K (x k j)) ≤ successiveMinimum Λ B l := by
  classical
  cases nonempty_fintype ι
  have : Northcott fun x : Λ ↦ gauge B (fun j ↦ mixedEmbedding K ((x : ι → K) j)) :=
    ⟨fun r ↦ ((finite_setOf_gauge_le Λ hB.isCompact_closure hBa r).preimage
      Subtype.val_injective.injOn).subset fun x hx ↦ ⟨x.property, hx⟩⟩
  -- No vector of `Λ` has gauge strictly between `μ l` and some `r > μ l`. Dilate by less than `r`.
  obtain ⟨r, hr, hgap⟩ := Northcott.exists_gt_forall_lt_imp_le
    (fun x : Λ ↦ gauge B (fun j ↦ mixedEmbedding K ((x : ι → K) j))) (successiveMinimum Λ B l)
  rw [gt_iff_lt, successiveMinimum_def] at hr
  obtain ⟨t, ⟨ht, x, hx, hxB⟩, htr⟩ :=
    exists_lt_of_csInf_lt (by
      exact exists_pos_linearIndependent_mem_smul hBa (lt_rank_of_lt_finrank hl)) hr
  exact ⟨x, hx, fun k ↦ ⟨(hxB k).1, not_lt.1 fun h ↦ (hgap ⟨x k, (hxB k).1⟩ h).not_gt
    ((gauge_le_of_mem ht.le (hxB k).2).trans_lt htr)⟩⟩

/-- Below the dimension of the `K`-span of `Λ`, the successive minima over `K` with respect to a
bounded absorbent set are positive when the mixed image of `Λ` is discrete. The set need not be
convex. -/
theorem successiveMinimum_pos [Finite ι] [DiscreteTopology Λ.mixedImage]
    {B : Set (ι → mixedSpace K)} (hB : Bornology.IsBounded B) (hBa : Absorbent ℝ B)
    (hl : l < finrank K (span K (Λ : Set (ι → K)))) : 0 < successiveMinimum Λ B l := by
  classical
  cases nonempty_fintype ι
  obtain ⟨x, hx, hxB⟩ := exists_gauge_le_successiveMinimum hB hBa hl
  refine lt_of_lt_of_le ((gauge_pos hBa ((NormedSpace.isVonNBounded_iff ℝ).2 hB)).2
    fun h ↦ hx.ne_zero 0 ?_) (hxB 0).2
  exact funext fun j ↦ (map_eq_zero_iff _ (mixedEmbedding_injective K)).1 (congrFun h j)

/-- **The successive minima over `K` are attained**: if the mixed image of `Λ` is discrete, `B` is
bounded, closed and absorbent and `l` is below the dimension of the `K`-span of `Λ`, then the `l`-th
successive minimum is the least `t > 0` for which `t • B` contains the images of `l + 1` vectors of
`Λ` independent over `K`. The set `B` need not be star-shaped, and then larger dilates of `B` need
not contain such images. -/
theorem isLeast_successiveMinimum [Finite ι] [DiscreteTopology Λ.mixedImage]
    {B : Set (ι → mixedSpace K)} (hB : Bornology.IsBounded B) (hBc : IsClosed B)
    (hBa : Absorbent ℝ B) (hl : l < finrank K (span K (Λ : Set (ι → K)))) :
    IsLeast {t : ℝ | 0 < t ∧ ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧
      ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B} (successiveMinimum Λ B l) := by
  classical
  cases nonempty_fintype ι
  have hμ := successiveMinimum_pos hB hBa hl
  set μ := successiveMinimum Λ B l
  -- Admissible dilations arbitrarily close to `μ` use only finitely many families, so one family
  -- is used arbitrarily close to `μ`, and it is admissible at `μ` because `B` is closed.
  have hF := Set.Finite.pi' fun _ : Fin (l + 1) ↦
    finite_setOf_gauge_le Λ hB.isCompact_closure hBa (μ + 1)
  let A : Set ℝ := {t : ℝ | 0 < t ∧ ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧
    ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B}
  have hA : A.Nonempty := exists_pos_linearIndependent_mem_smul hBa (lt_rank_of_lt_finrank hl)
  have hμA : μ ∈ closure A := csInf_mem_closure hA ⟨0, fun _ ht ↦ ht.1.le⟩
  obtain ⟨x, -, hx⟩ := hF.frequently_exists.1 <|
    ((mem_closure_iff_frequently.1 hμA).and_eventually (Iio_mem_nhds (lt_add_one μ))).mono
      fun t ⟨⟨ht₀, x, hx, hxB⟩, htμ⟩ ↦
      ⟨x, fun k ↦ ⟨(hxB k).1, (gauge_le_of_mem ht₀.le (hxB k).2).trans (le_of_lt htμ)⟩,
        show 0 < t ∧ LinearIndependent K x ∧
          ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B from ⟨ht₀, hx, hxB⟩⟩
  obtain ⟨_, -, hxi, hxΛ⟩ := hx.exists
  refine ⟨⟨hμ, x, hxi, fun k ↦ ⟨(hxΛ k).1, (Set.mem_smul_set_iff_inv_smul_mem₀ hμ.ne' _ _).2 ?_⟩⟩,
    fun t ht ↦ csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ht⟩
  exact hBc.mem_of_frequently_of_tendsto (hx.mono fun t ht ↦
    (Set.mem_smul_set_iff_inv_smul_mem₀ ht.1.ne' _ _).1 (ht.2.2 k).2)
    ((tendsto_inv₀ hμ.ne').smul_const _)

/-- **The successive minima over `K` as thresholds.** Below the dimension of the `K`-span of `Λ` and
for `t > 0`, the `l`-th successive minimum over `K` with respect to a bounded closed absorbent set
`B` star-shaped about zero is at most `t` exactly when `t • B` contains the images of `l + 1`
vectors of `Λ` independent over `K`. A convex body with zero in its interior is
such a set. -/
theorem successiveMinimum_le_iff [Finite ι] [DiscreteTopology Λ.mixedImage]
    {B : Set (ι → mixedSpace K)} (hB : Bornology.IsBounded B) (hBc : IsClosed B)
    (hBs : StarConvex ℝ 0 B) (hBa : Absorbent ℝ B)
    (hl : l < finrank K (span K (Λ : Set (ι → K)))) {t : ℝ} (ht : 0 < t) :
    successiveMinimum Λ B l ≤ t ↔ ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧
      ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hxB⟩ ↦
    successiveMinimum_le ht hx (fun k ↦ (hxB k).1) fun k ↦ (hxB k).2⟩
  obtain ⟨x, hx, hxB⟩ := exists_gauge_le_successiveMinimum hB hBa hl
  exact ⟨x, hx, fun k ↦ ⟨(hxB k).1, (hBc.gauge_le_iff_mem_smul hBs (hBa _) ht).1
    ((hxB k).2.trans h)⟩⟩

/-- **The successive minima over `K` are attained by one family**: for `n` at most the dimension of
the `K`-span of `Λ`, there are `n` vectors of `Λ`, linearly independent over `K`, the `l`-th of
which has its image in `μ l • B`. Here `B` is a bounded closed absorbent set. -/
theorem exists_linearIndependent_mem_smul_successiveMinimum [Finite ι]
    [DiscreteTopology Λ.mixedImage] {B : Set (ι → mixedSpace K)} (hB : Bornology.IsBounded B)
    (hBc : IsClosed B) (hBa : Absorbent ℝ B) {n : ℕ}
    (hn : n ≤ finrank K (span K (Λ : Set (ι → K)))) :
    ∃ x : Fin n → ι → K, LinearIndependent K x ∧ ∀ l : Fin n, x l ∈ Λ ∧
      (fun j ↦ mixedEmbedding K (x l j)) ∈ successiveMinimum Λ B l • B := by
  induction n with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun l ↦ l.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx, hxB⟩ := ih (by omega)
    obtain ⟨-, y, hy, hyB⟩ := (isLeast_successiveMinimum hB hBc hBa hn).1
    -- Of the `n + 1` independent vectors `y`, one lies outside the span of the `n` vectors `x`.
    obtain ⟨j, hj⟩ : ∃ j, y j ∉ Submodule.span K (Set.range x) := by
      by_contra! h
      have h₁ := Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 h))
      have h₂ := finrank_range_le_card (R := K) x
      rw [finrank_span_eq_card hy, Fintype.card_fin] at h₁
      rw [Set.finrank, Fintype.card_fin] at h₂
      omega
    refine ⟨Fin.snoc x (y j), linearIndependent_finSnoc.2 ⟨hx, hj⟩, Fin.lastCases ?_ fun l ↦ ?_⟩
    · simpa using hyB j
    · simpa using hxB l

/-- For `l` below the dimension of the `K`-span of `Λ`, a positive dilate of a bounded closed
absorbent set star-shaped about zero contains lattice points spanning more than `l` dimensions
exactly when its dilation factor is at least the `l`-th successive minimum. -/
theorem successiveMinimum_le_iff_lt_finrank_span [Finite ι] [DiscreteTopology Λ.mixedImage]
    {B : Set (ι → mixedSpace K)} (hB : Bornology.IsBounded B) (hBc : IsClosed B)
    (hBs : StarConvex ℝ 0 B) (hBa : Absorbent ℝ B)
    (hl : l < finrank K (span K (Λ : Set (ι → K)))) {t : ℝ} (ht : 0 < t) :
    successiveMinimum Λ B l ≤ t ↔
      l < finrank K (span K {x | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ t • B}) := by
  refine ⟨fun hm ↦ le_finrank_span_iff_exists_linearIndependent.2
    ((successiveMinimum_le_iff hB hBc hBs hBa hl ht).1 hm), fun h ↦ ?_⟩
  refine successiveMinimum_le_of_lt_rank_span ht ?_ ?_ (lt_rank_of_lt_finrank h)
  · exact fun _ hx ↦ hx.1
  · exact fun _ hx ↦ hx.2

-- At the minimum itself the boundary vectors already contribute `l + 1` dimensions.
example [Finite ι] [DiscreteTopology Λ.mixedImage] {B : Set (ι → mixedSpace K)}
    (hB : Bornology.IsBounded B) (hBc : IsClosed B) (hBs : StarConvex ℝ 0 B) (hBa : Absorbent ℝ B)
    (hl : l < finrank K (span K (Λ : Set (ι → K)))) :
    l < finrank K (span K {x | x ∈ Λ ∧
      (fun j ↦ mixedEmbedding K (x j)) ∈ successiveMinimum Λ B l • B}) :=
  (successiveMinimum_le_iff_lt_finrank_span hB hBc hBs hBa hl
    (successiveMinimum_pos hB hBa hl)).1 le_rfl

/-- The rank of the lattice points in a positive dilate of a bounded closed absorbent set
star-shaped about zero is the number of successive minima at most the dilation factor. Only indices
below the dimension `n` of the `K`-span of `Λ` are counted, since the minima have junk value zero
from `n` on. For a full lattice, `n = #ι` by `Submodule.finrank_span_eq_card_of_isZLattice`. -/
theorem finrank_span_setOf_mem [Finite ι] [DiscreteTopology Λ.mixedImage]
    {B : Set (ι → mixedSpace K)} (hB : Bornology.IsBounded B) (hBc : IsClosed B)
    (hBs : StarConvex ℝ 0 B) (hBa : Absorbent ℝ B) {n : ℕ}
    (hn : finrank K (span K (Λ : Set (ι → K))) = n) {t : ℝ} (ht : 0 < t)
    [DecidablePred fun l : Fin n ↦ successiveMinimum Λ B l ≤ t] :
    finrank K (span K {x | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ t • B}) =
      (Finset.univ.filter fun l : Fin n ↦ successiveMinimum Λ B l ≤ t).card := by
  classical
  simp_rw [successiveMinimum_le_iff_lt_finrank_span hB hBc hBs hBa
    ((Fin.isLt _).trans_eq hn.symm) ht]
  rw [Fin.card_filter_val_lt, min_eq_right]
  exact le_of_le_of_eq (finrank_mono (span_mono fun _ hx ↦ hx.1)) hn

/-- If `t • B` contains more than `[K : ℚ] * l` vectors of `Λ.mixedImage` independent over `ℝ`, then
it contains the images of `l + 1` vectors of `Λ` independent over `K`: the preimages span more than
`l` dimensions over `K`. -/
private theorem exists_linearIndependent_of_lt_card {B : Set (ι → mixedSpace K)} {t : ℝ} {m : ℕ}
    (hm : finrank ℚ K * l < m) {v : Fin m → ι → mixedSpace K} (hv : LinearIndependent ℝ v)
    (hvB : ∀ k, v k ∈ Λ.mixedImage ∧ v k ∈ t • B) :
    ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧
      ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • B := by
  choose u huΛ hu using fun k ↦ mem_mixedImage.1 (hvB k).1
  let f : (ι → K) →ₗ[ℚ] ι → mixedSpace K :=
    LinearMap.piMap fun _ ↦ (mixedEmbedding K).toRatAlgHom.toLinearMap
  have huv : f ∘ u = v := funext hu
  have hu' : LinearIndependent ℚ u := .of_comp f (huv ▸ hv.restrict_scalars' ℚ)
  have := FiniteDimensional.span_of_finite K (Set.finite_range u)
  have : Module.Finite ℚ (span K (Set.range u)) := .trans K _
  have hspan : LinearIndependent ℚ
      fun k ↦ (⟨u k, subset_span ⟨k, rfl⟩⟩ : span K (Set.range u)) :=
    .of_comp ((span K (Set.range u)).subtype.restrictScalars ℚ) hu'
  have hcard := hspan.fintype_card_le_finrank
  rw [Fintype.card_fin, ← finrank_mul_finrank ℚ K] at hcard
  obtain ⟨x, hx, hxu⟩ := exists_linearIndependent_of_lt_rank_span
    (lt_rank_of_lt_finrank (lt_of_mul_lt_mul_left (hm.trans_le hcard) (Nat.zero_le _)))
  choose i hi using hxu
  exact ⟨x, hx, fun k ↦ hi k ▸ ⟨huΛ _, (hu _).symm ▸ (hvB _).2⟩⟩

variable [Fintype ι]

section Lattice

open scoped Classical in
private theorem successiveMinNat_nonneg (L : Submodule ℤ (ι → mixedSpace K))
    (B : ConvexBody (ι → mixedSpace K)) (i : ℕ) : 0 ≤ ZLattice.successiveMinNat L B i := by
  rcases lt_or_ge i (finrank ℝ (ι → mixedSpace K)) with h | h
  · exact (ZLattice.successiveMinNat_of_lt L B h).symm ▸ ZLattice.successiveMin_nonneg _ _ _
  · exact (ZLattice.successiveMinNat_of_le L B h).ge

open scoped Classical in
/-- **The real minima are at most the minima over `K`**: below the dimension of the `K`-span of `Λ`,
which is `#ι` for a full lattice, the `l`-th successive minimum of `Λ.mixedImage` is at most the
`l`-th successive minimum of `Λ` over `K`. The mixed image need not be discrete. -/
theorem successiveMin_mixedImage_le {B : ConvexBody (ι → mixedSpace K)}
    (hB : 0 ∈ interior (B : Set (ι → mixedSpace K)))
    (hl : l < finrank K (span K (Λ : Set (ι → K)))) :
    ZLattice.successiveMinNat Λ.mixedImage B l ≤ successiveMinimum Λ B l := by
  have hl' : l < finrank ℝ (ι → mixedSpace K) := by
    have hcard := hl.trans_le ((finrank_le _).trans_eq (finrank_fintype_fun_eq_card K))
    rw [mixedEmbedding.finrank_pi]
    nlinarith [Module.finrank_pos (R := ℚ) (M := K)]
  rw [ZLattice.successiveMinNat_of_lt _ _ hl', successiveMinimum_def]
  -- Vectors independent over `K` have mixed embeddings independent over `ℝ`.
  exact le_csInf (exists_pos_linearIndependent_mem_smul
    (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hB)) (lt_rank_of_lt_finrank hl))
    fun t ⟨ht, x, hx, hxB⟩ ↦ ZLattice.successiveMin_le ht.le
      (v := fun k j ↦ mixedEmbedding K (x k j))
      (mixedEmbedding.linearIndependent_pi (hx.restrict_scalars' ℚ))
      (fun k ↦ mem_mixedImage.2 ⟨x k, (hxB k).1, rfl⟩) fun k ↦ (hxB k).2

open scoped Classical in
/-- **The minima over `K` are at most real minima of index `[K : ℚ]` times larger**: for every `l`,
the `l`-th successive minimum of `Λ` over `K` is at most the `([K : ℚ] * l)`-th successive minimum
of `Λ.mixedImage`. The mixed image need not be discrete. From the dimension of the `K`-span of `Λ`
on, the left side is `0`. -/
theorem successiveMinimum_le_successiveMin_mixedImage {B : ConvexBody (ι → mixedSpace K)}
    (hB : 0 ∈ interior (B : Set (ι → mixedSpace K))) (l : ℕ) :
    successiveMinimum Λ B l ≤ ZLattice.successiveMinNat Λ.mixedImage B (finrank ℚ K * l) := by
  rcases le_or_gt (finrank K (span K (Λ : Set (ι → K)))) l with hl | hl
  · rw [successiveMinimum_of_finrank_span_le _ hl]
    exact successiveMinNat_nonneg _ _ _
  have hdl : finrank ℚ K * l < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    exact Nat.mul_lt_mul_of_pos_left
      (hl.trans_le ((finrank_le _).trans_eq (finrank_fintype_fun_eq_card K))) finrank_pos
  rw [ZLattice.successiveMinNat_of_lt _ _ hdl, ZLattice.successiveMin_def]
  refine le_csInf ?_ fun t ⟨ht, v, hv, hvB⟩ ↦ ?_
  · -- The products of `reducedIntegralBasis K` and `l + 1` independent vectors of `Λ` contain
    -- `[K : ℚ] * l + 1` real-independent vectors, and a dilate of `B` contains these.
    obtain ⟨x, hx, hxΛ⟩ := le_finrank_span_iff_exists_linearIndependent.1 (Nat.succ_le_of_lt hl)
    have hle : finrank ℚ K * l + 1 ≤ finrank ℚ K * (l + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self l) finrank_pos
    let e : Fin (finrank ℚ K * l + 1) → Fin (finrank ℚ K) × Fin (l + 1) :=
      finProdFinEquiv.symm ∘ Fin.castLE hle
    have he : Function.Injective e := finProdFinEquiv.symm.injective.comp (Fin.castLE_injective hle)
    let w (m : Fin (finrank ℚ K * l + 1)) (i : ι) : mixedSpace K :=
      mixedEmbedding K ((reducedIntegralBasis K (e m).1 : K) * x (e m).2 i)
    have hBa := absorbent_nhds_zero (𝕜 := ℝ) (mem_interior_iff_mem_nhds.1 hB)
    obtain ⟨t, ht, hwB⟩ := hBa.exists_pos_forall_mem_smul w
    exact ⟨t, ht.le, w, (linearIndependent_real_mixedEmbedding_mul
      (linearIndependent_real_mixedEmbedding_reducedIntegralBasis K) hx).comp e he,
      fun m ↦ ⟨mixedEmbedding_mul_mem_mixedImage _ (hxΛ _), hwB m⟩⟩
  · obtain ⟨x, hx, hxB⟩ := exists_linearIndependent_of_lt_card (Nat.lt_succ_self _) hv hvB
    exact successiveMinimum_le (pos_of_mem_smul ht (hv.ne_zero 0) (hvB 0).2) hx (fun k ↦ (hxB k).1)
      fun k ↦ (hxB k).2

open scoped Classical in
/-- **Bombieri–Gubler Remark C.2.10**: the zeroth successive minimum over `K` equals the zeroth real
successive minimum of `Λ.mixedImage`, without symmetry or balancedness. This holds for every `Λ` and
every convex body, because one vector is independent over `K`, or over `ℝ`, exactly when it is
nonzero. -/
theorem successiveMinimum_zero_eq_successiveMin_mixedImage (Λ : Submodule (𝓞 K) (ι → K))
    (B : ConvexBody (ι → mixedSpace K)) :
    successiveMinimum Λ B 0 = ZLattice.successiveMinNat Λ.mixedImage B 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [successiveMinimum_of_card_le _ _ (by simp), ZLattice.successiveMinNat_of_le _ _
      (by simp [mixedEmbedding.finrank_pi])]
  have h₀ : 0 < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    exact Nat.mul_pos finrank_pos Fintype.card_pos
  rw [ZLattice.successiveMinNat_of_lt _ _ h₀, successiveMinimum_def, ZLattice.successiveMin_def]
  congr 1 with t
  constructor
  · rintro ⟨ht, x, hx, hxB⟩
    exact ⟨ht.le, fun k j ↦ mixedEmbedding K (x k j),
      mixedEmbedding.linearIndependent_pi (hx.restrict_scalars' ℚ),
      fun k ↦ ⟨mem_mixedImage.2 ⟨x k, (hxB k).1, rfl⟩, (hxB k).2⟩⟩
  · rintro ⟨ht, v, hv, hvB⟩
    choose u huΛ hu using fun m ↦ mem_mixedImage.1 (hvB m).1
    refine ⟨pos_of_mem_smul ht (hv.ne_zero 0) (hvB 0).2, u,
      (linearIndependent_unique_iff (ι := Fin 1)).2 fun h ↦ ?_,
      fun k ↦ ⟨huΛ k, hu k ▸ (hvB k).2⟩⟩
    refine hv.ne_zero 0 ((hu 0).symm.trans (funext fun j ↦ ?_))
    exact (congrArg (mixedEmbedding K) (congrFun h j)).trans (map_zero _)

open scoped Classical in
/-- **Upper bound on the `(d * (l + 1) - 1)`-th real successive minimum**: if the convex body `B` is
balanced at every infinite place (`∀ z ∈ B, ∀ a, (∀ w, normAtPlace w a ≤ 1) →
(fun i ↦ a * z i) ∈ B`), then for every `l` the `([K : ℚ] * (l + 1) - 1)`-th real successive minimum
of `Λ.mixedImage` is at most `integralBasisHouse K * successiveMinimum Λ B l`. The mixed image need
not be discrete. If no dilate of `B` contains the images of `l + 1` independent vectors of `Λ`, both
sides are `0`. -/
theorem successiveMin_mixedImage_le_mul (Λ : Submodule (𝓞 K) (ι → K))
    {B : ConvexBody (ι → mixedSpace K)}
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) → (fun i ↦ a * z i) ∈ B)
    (l : ℕ) :
    ZLattice.successiveMinNat Λ.mixedImage B (finrank ℚ K * (l + 1) - 1) ≤
      integralBasisHouse K * successiveMinimum Λ B l := by
  set cK := integralBasisHouse K
  have hcK : 0 < cK := integralBasisHouse_pos
  have hd_pos : 0 < finrank ℚ K * (l + 1) := Nat.mul_pos Module.finrank_pos (Nat.succ_pos l)
  rcases le_or_gt (finrank ℝ (ι → mixedSpace K)) (finrank ℚ K * (l + 1) - 1) with hlt | hlt
  · rw [ZLattice.successiveMinNat_of_le _ _ hlt]
    exact mul_nonneg hcK.le (successiveMinimum_nonneg Λ B l)
  rw [ZLattice.successiveMinNat_of_lt _ _ hlt]
  by_cases hne : ∃ t : ℝ, 0 < t ∧ ∃ x : Fin (l + 1) → ι → K, LinearIndependent K x ∧
      ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ t • (B : Set (ι → mixedSpace K))
  swap
  · -- Real-independent vectors in a dilate would give `l + 1` vectors independent over `K`.
    refine le_of_eq_of_le ?_ (mul_nonneg hcK.le (successiveMinimum_nonneg Λ B l))
    rw [ZLattice.successiveMin_def]
    refine (congrArg sInf (Set.eq_empty_of_forall_notMem ?_)).trans Real.sInf_empty
    rintro t ⟨ht, v, hv, hvB⟩
    refine hne ⟨t, pos_of_mem_smul ht (hv.ne_zero 0) (hvB 0).2,
      exists_linearIndependent_of_lt_card ?_ hv hvB⟩
    exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self l) finrank_pos).trans_eq
      (Nat.sub_add_cancel hd_pos).symm
  rw [← div_le_iff₀' hcK, successiveMinimum_def]
  refine le_csInf hne fun t ⟨ht, v, hv, hvΛB⟩ ↦ ?_
  rw [div_le_iff₀' hcK]
  -- Index the `[K : ℚ] * (l + 1)` products of `reducedIntegralBasis K` and `v` by `Fin`.
  have hsub : finrank ℚ K * (l + 1) - 1 + 1 = finrank ℚ K * (l + 1) := Nat.sub_add_cancel hd_pos
  let e : Fin (finrank ℚ K * (l + 1) - 1 + 1) ≃ Fin (finrank ℚ K) × Fin (l + 1) :=
    (finCongr hsub).trans finProdFinEquiv.symm
  let w : Fin (finrank ℚ K * (l + 1) - 1 + 1) → ι → mixedSpace K := fun m i ↦
    mixedEmbedding K ((reducedIntegralBasis K (e m).1 : K) * v (e m).2 i)
  have hw_lin : LinearIndependent ℝ w :=
    (linearIndependent_real_mixedEmbedding_mul
      (linearIndependent_real_mixedEmbedding_reducedIntegralBasis K) hv).comp e e.injective
  have hw_mem (m : Fin (finrank ℚ K * (l + 1) - 1 + 1)) : w m ∈ Λ.mixedImage :=
    mixedEmbedding_mul_mem_mixedImage _ (hvΛB (e m).2).1
  -- Rescale by `cK⁻¹` and apply placewise balancedness to keep each `w m` in the dilated body.
  have hw_body (m : Fin (finrank ℚ K * (l + 1) - 1 + 1)) :
      w m ∈ (cK * t) • (B : Set (ι → mixedSpace K)) := by
    rcases (hvΛB (e m).2).2 with ⟨z, hz, hzv⟩
    set a : mixedSpace K := cK⁻¹ • mixedEmbedding K (reducedIntegralBasis K (e m).1 : K)
    have ha (u : InfinitePlace K) : normAtPlace u a ≤ 1 := by
      rw [normAtPlace_smul, abs_of_pos (inv_pos.2 hcK)]
      have hub := normAtPlace_mixedEmbedding_reducedIntegralBasis_le u (e m).1
      exact (mul_le_mul_of_nonneg_left hub (inv_nonneg.2 hcK.le)).trans_eq
        (inv_mul_cancel₀ hcK.ne')
    refine ⟨fun i ↦ a * z i, hBbal z hz a ha, ?_⟩
    ext1 i
    have hzi' : t • z i = mixedEmbedding K (v (e m).2 i) := by
      simpa using congr_fun hzv i
    simp [w, a, map_mul, ← hzi', mul_comm cK, mul_smul, hcK.ne']
  exact ZLattice.successiveMin_le (mul_pos hcK ht).le hw_lin hw_mem hw_body

end Lattice

section MinkowskiSecond

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- Equivalence `Fin (card ι) × Fin [K : ℚ] ≃ Fin (finrank ℝ (ι → mixedSpace K))` sending `(l, r)`
to `[K : ℚ] * l + r`. -/
private noncomputable def blockIndexEquiv :
    Fin (Fintype.card ι) × Fin (finrank ℚ K) ≃ Fin (finrank ℝ (ι → mixedSpace K)) :=
  finProdFinEquiv.trans (finCongr (by rw [mul_comm, mixedEmbedding.finrank_pi]))

private theorem coe_blockIndexEquiv (l : Fin (Fintype.card ι)) (r : Fin (finrank ℚ K)) :
    (blockIndexEquiv (l, r) : ℕ) = finrank ℚ K * (l : ℕ) + (r : ℕ) := by
  simp [blockIndexEquiv, add_comm]

private theorem prod_pow_finrank_eq (g : Fin (Fintype.card ι) → ℝ) :
    ∏ l, g l ^ finrank ℚ K =
      ∏ p : Fin (Fintype.card ι) × Fin (finrank ℚ K), g p.1 := by
  rw [Fintype.prod_prod_type]
  simp

open scoped Classical in
/-- Block-product lower bound on `∏ m, ZLattice.successiveMin Λ.mixedImage B m` in terms of the
`[K : ℚ]`-th powers of `Λ.successiveMinimum B`. -/
private theorem prod_successiveMinimum_pow_le_prod_successiveMin
    (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    {B : ConvexBody (ι → mixedSpace K)}
    (hB0 : (0 : ι → mixedSpace K) ∈ interior (B : Set (ι → mixedSpace K))) :
    ∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K ≤
      ∏ m, ZLattice.successiveMin Λ.mixedImage B m := by
  rw [prod_pow_finrank_eq, ← Equiv.prod_comp (blockIndexEquiv (K := K) (ι := ι))]
  refine Finset.prod_le_prod₀ (fun p _ ↦ Λ.successiveMinimum_nonneg B p.1) fun ⟨l, r⟩ _ ↦ ?_
  have hdl : finrank ℚ K * (l : ℕ) < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    exact Nat.mul_lt_mul_of_pos_left l.isLt Module.finrank_pos
  refine (successiveMinimum_le_successiveMin_mixedImage (Λ := Λ) hB0 l).trans ?_
  rw [ZLattice.successiveMinNat_of_lt _ _ hdl]
  refine ZLattice.monotone_successiveMin Λ.mixedImage hB0 (Fin.le_def.2 ?_)
  simp only [coe_blockIndexEquiv]
  exact Nat.le_add_right _ _

open scoped Classical in
/-- Block-product upper bound on `∏ m, ZLattice.successiveMin Λ.mixedImage B m` for a body balanced
at every infinite place. -/
private theorem prod_successiveMin_le_integralBasisHouse_pow_mul_prod
    (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    {B : ConvexBody (ι → mixedSpace K)}
    (hB0 : (0 : ι → mixedSpace K) ∈ interior (B : Set (ι → mixedSpace K)))
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) →
      (fun i ↦ a * z i) ∈ B) :
    ∏ m, ZLattice.successiveMin Λ.mixedImage B m ≤
      integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) *
        ∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K := by
  have hpow : integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) *
      ∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K =
      ∏ l : Fin (Fintype.card ι),
        (integralBasisHouse K * Λ.successiveMinimum B l) ^ finrank ℚ K := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul]
  rw [hpow, prod_pow_finrank_eq, ← Equiv.prod_comp (blockIndexEquiv (K := K) (ι := ι))]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ ZLattice.successiveMin_nonneg _ _ _) fun ⟨l, r⟩ _ ↦ ?_
  have hlt : finrank ℚ K * ((l : ℕ) + 1) - 1 < finrank ℝ (ι → mixedSpace K) := by
    rw [mixedEmbedding.finrank_pi]
    have hd_pos : 0 < finrank ℚ K * ((l : ℕ) + 1) :=
      Nat.mul_pos Module.finrank_pos (Nat.succ_pos _)
    have hle : finrank ℚ K * ((l : ℕ) + 1) ≤ finrank ℚ K * Fintype.card ι :=
      Nat.mul_le_mul_left _ l.isLt
    omega
  refine (ZLattice.monotone_successiveMin Λ.mixedImage hB0 (a := blockIndexEquiv (l, r))
    (b := ⟨finrank ℚ K * ((l : ℕ) + 1) - 1, hlt⟩) (Fin.le_def.2 ?_)).trans ?_
  · simp only [coe_blockIndexEquiv]
    have hr : (r : ℕ) + 1 ≤ finrank ℚ K := r.isLt
    have hmul : finrank ℚ K * ((l : ℕ) + 1) = finrank ℚ K * (l : ℕ) + finrank ℚ K :=
      Nat.mul_succ _ _
    omega
  · rw [← ZLattice.successiveMinNat_of_lt _ _ hlt]
    exact Λ.successiveMin_mixedImage_le_mul hBbal l

open scoped Classical in
/-- **Minkowski's second theorem over `K`, upper bound** (`ENNReal` measure form; Bombieri–Gubler
Theorem C.2.11, upper inequality): for a full `𝓞 K`-lattice `Λ` in `ι → K`, an additive Haar
measure `μ` on `ι → mixedSpace K`, and a compact symmetric convex set `B`,
`(∏ l, μ l ^ [K : ℚ]) * μ B ≤ 2 ^ ([K : ℚ] * card ι) * covolume Λ.mixedImage μ`. -/
theorem prod_successiveMinimum_pow_mul_measure_le_two_pow_mul_covolume
    (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K) := by volume_tac) [μ.IsAddHaarMeasure]
    {B : Set (ι → mixedSpace K)} (hBc : Convex ℝ B) (hBk : IsCompact B)
    (hBs : ∀ z ∈ B, -z ∈ B) :
    ENNReal.ofReal (∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K) * μ B ≤
      2 ^ (finrank ℚ K * Fintype.card ι) *
        ENNReal.ofReal (ZLattice.covolume Λ.mixedImage μ) := by
  rcases (interior B).eq_empty_or_nonempty with hempty | hne
  · rw [← measure_interior_of_null_frontier (hBc.addHaar_frontier μ), hempty]
    simp
  let Bbody : ConvexBody (ι → mixedSpace K) := ⟨B, hBc, hBk, hne.mono interior_subset⟩
  have hB0 : (0 : ι → mixedSpace K) ∈ interior (Bbody : Set (ι → mixedSpace K)) :=
    (hBc.zero_mem_interior_iff_interior_nonempty hBs).2 hne
  have hprod := Λ.prod_successiveMinimum_pow_le_prod_successiveMin hB0
  calc ENNReal.ofReal (∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K) * μ B
      ≤ ENNReal.ofReal (∏ m, ZLattice.successiveMin Λ.mixedImage Bbody m) * μ B := by
        gcongr
        exact hprod
      _ ≤ 2 ^ finrank ℝ (ι → mixedSpace K) *
          ENNReal.ofReal (ZLattice.covolume Λ.mixedImage μ) :=
        ZLattice.prod_successiveMin_mul_measure_le_two_pow_mul_covolume Λ.mixedImage μ hBs
      _ = 2 ^ (finrank ℚ K * Fintype.card ι) *
          ENNReal.ofReal (ZLattice.covolume Λ.mixedImage μ) := by rw [mixedEmbedding.finrank_pi]

open scoped Classical in
/-- **Minkowski's second theorem over `K`, upper bound** (`ℝ`-valued measure form):
`(∏ l, μ l ^ [K : ℚ]) * μ.real B ≤ 2 ^ ([K : ℚ] * card ι) * covolume Λ.mixedImage μ`. -/
theorem prod_successiveMinimum_pow_mul_measureReal_le_two_pow_mul_covolume
    (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K) := by volume_tac) [μ.IsAddHaarMeasure]
    {B : Set (ι → mixedSpace K)} (hBc : Convex ℝ B) (hBk : IsCompact B)
    (hBs : ∀ z ∈ B, -z ∈ B) :
    (∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K) * μ.real B ≤
      2 ^ (finrank ℚ K * Fintype.card ι) * ZLattice.covolume Λ.mixedImage μ := by
  have h := ENNReal.toReal_mono (by finiteness)
    (Λ.prod_successiveMinimum_pow_mul_measure_le_two_pow_mul_covolume μ hBc hBk hBs)
  have hnn : 0 ≤ ∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K :=
    Finset.prod_nonneg fun l _ ↦ pow_nonneg (Λ.successiveMinimum_nonneg B l) _
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos Λ.mixedImage μ).le, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ← measureReal_def] at h

open scoped Classical in
/-- **Minkowski's second theorem over `K`, lower bound** (`ENNReal` measure form; Bombieri–Gubler
Theorem C.2.11, lower inequality): for a full `𝓞 K`-lattice `Λ` in `ι → K`, an additive Haar
measure `μ` on `ι → mixedSpace K`, and a compact convex neighbourhood `B` of `0` balanced at every
infinite place,
`2 ^ N / (N! · c_K ^ N) * covolume Λ.mixedImage μ ≤ (∏ l, μ l ^ [K : ℚ]) * μ B`,
where `N = [K : ℚ] * card ι` and `c_K = integralBasisHouse K`. -/
theorem two_pow_div_factorial_mul_covolume_le_prod_successiveMinimum_pow_mul_measure
    (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K) := by volume_tac) [μ.IsAddHaarMeasure]
    {B : Set (ι → mixedSpace K)} (hBc : Convex ℝ B) (hBk : IsCompact B) (hB0 : B ∈ 𝓝 0)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) → (fun i ↦ a * z i) ∈ B) :
    ENNReal.ofReal ((2 : ℝ) ^ (finrank ℚ K * Fintype.card ι) /
        (((finrank ℚ K * Fintype.card ι).factorial : ℝ) *
          integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι)) *
        ZLattice.covolume Λ.mixedImage μ) ≤
      ENNReal.ofReal (∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K) *
        μ B := by
  let Bbody : ConvexBody (ι → mixedSpace K) := ⟨B, hBc, hBk, ⟨0, mem_of_mem_nhds hB0⟩⟩
  have hBint : (0 : ι → mixedSpace K) ∈ interior (Bbody : Set (ι → mixedSpace K)) :=
    mem_interior_iff_mem_nhds.2 hB0
  have hBs : ∀ z ∈ B, -z ∈ B := fun z hz ↦ by
    simpa [Pi.neg_def] using hBbal z hz (-1) fun w ↦ by simp [normAtPlace_neg]
  set N := finrank ℚ K * Fintype.card ι
  have hN : finrank ℝ (ι → mixedSpace K) = N := mixedEmbedding.finrank_pi
  have hcK : 0 < integralBasisHouse K ^ N := pow_pos integralBasisHouse_pos N
  have hprod := Λ.prod_successiveMin_le_integralBasisHouse_pow_mul_prod hBint hBbal
  have hmink := ZLattice.two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measure
    Λ.mixedImage μ hBint hBs
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hcK).ne' ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (integralBasisHouse K ^ N) *
        ENNReal.ofReal ((2 : ℝ) ^ N / ((N.factorial : ℝ) * integralBasisHouse K ^ N) *
          ZLattice.covolume Λ.mixedImage μ)
      = ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ (ι → mixedSpace K) /
          (finrank ℝ (ι → mixedSpace K)).factorial * ZLattice.covolume Λ.mixedImage μ) := by
          rw [hN, ← ENNReal.ofReal_mul hcK.le]
          congr 1
          field_simp [hcK.ne']
    _ ≤ ENNReal.ofReal (∏ m, ZLattice.successiveMin Λ.mixedImage Bbody m) * μ B := hmink
    _ ≤ ENNReal.ofReal (integralBasisHouse K ^ N *
          ∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K) * μ B := by
          gcongr
          exact hprod
    _ = ENNReal.ofReal (integralBasisHouse K ^ N) *
          (ENNReal.ofReal (∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K) *
            μ B) := by
          rw [ENNReal.ofReal_mul hcK.le, mul_assoc]

open scoped Classical in
/-- **Minkowski's second theorem over `K`, lower bound** (`ℝ`-valued measure form): for a compact
convex neighbourhood `B` of `0` balanced at every infinite place,
`2 ^ N / (N! · c_K ^ N) * covolume Λ.mixedImage μ ≤ (∏ l, μ l ^ [K : ℚ]) * μ.real B`. -/
theorem two_pow_div_factorial_mul_covolume_le_prod_successiveMinimum_pow_mul_measureReal
    (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K) := by volume_tac) [μ.IsAddHaarMeasure]
    {B : Set (ι → mixedSpace K)} (hBc : Convex ℝ B) (hBk : IsCompact B) (hB0 : B ∈ 𝓝 0)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) → (fun i ↦ a * z i) ∈ B) :
    (2 : ℝ) ^ (finrank ℚ K * Fintype.card ι) /
        (((finrank ℚ K * Fintype.card ι).factorial : ℝ) *
          integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι)) *
        ZLattice.covolume Λ.mixedImage μ ≤
      (∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K) * μ.real B := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBk.measure_lt_top.ne)
    (Λ.two_pow_div_factorial_mul_covolume_le_prod_successiveMinimum_pow_mul_measure
      μ hBc hBk hB0 hBbal)
  have hnn : 0 ≤ ∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l ^ finrank ℚ K :=
    Finset.prod_nonneg fun l _ ↦ pow_nonneg (Λ.successiveMinimum_nonneg B l) _
  have hcK : 0 < integralBasisHouse K := integralBasisHouse_pos
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) (ZLattice.covolume_pos Λ.mixedImage μ).le),
    ← measureReal_def] at h

open scoped Classical in
-- Over `ℚ`, `integralBasisHouse ℚ = 1`, so the lower bound in Minkowski's second theorem over `ℚ`
-- recovers the classical constant `2 ^ n / n!` without loss.
example {ι : Type*} [Fintype ι] (Λ : Submodule (𝓞 ℚ) (ι → ℚ))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    {B : Set (ι → mixedSpace ℚ)} (hBc : Convex ℝ B) (hBk : IsCompact B) (hB0 : B ∈ 𝓝 0)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace ℚ, (∀ w, normAtPlace w a ≤ 1) → (fun i ↦ a * z i) ∈ B) :
    (2 : ℝ) ^ Fintype.card ι / (Fintype.card ι).factorial *
        ZLattice.covolume Λ.mixedImage ≤
      (∏ l : Fin (Fintype.card ι), Λ.successiveMinimum B l) * volume.real B := by
  simpa [Module.finrank_self, integralBasisHouse_rat] using
    Λ.two_pow_div_factorial_mul_covolume_le_prod_successiveMinimum_pow_mul_measureReal
      volume hBc hBk hB0 hBbal

end MinkowskiSecond

end Submodule
