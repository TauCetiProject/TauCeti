/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.ModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.ModTwo
import TauCeti.Geometry.Euclidean.SphericalCode.KissingNumbers
import TauCeti.Geometry.Euclidean.SphericalCode.MinimalVectors
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Covolume
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.InnerProduct

/-!
# The kissing configuration of the Leech lattice

The inner product of two minimal vectors of the Leech lattice `Λ`, which are its vectors of
norm `4`, is `4`, `-4` or an integer between `-2` and `2`
(`TauCeti.leechLattice_integralForm_eq_or_of_mem_vectorsOfNorm_four`). This file counts, for a
fixed minimal vector `v`, the minimal vectors `w` with each inner product `⟨v, w⟩` between `-2`
and `2`:

| `⟨v, w⟩` | `2` | `1` | `0` | `-1` | `-2` |
| --- | --- | --- | --- | --- | --- |
| number of `w` | `4600` | `47104` | `93150` | `47104` | `4600` |

These are `196558 = 196560 - 2` vectors. The proof does not enumerate the `196560` minimal
vectors. Realised in `ℝ²⁴` and rescaled to unit length, they form a spherical code with
inner-product bound `1 / 2`, and the linear programming bound determines the distribution of the
inner products in every such code with `196560` points
(`TauCeti.IsSphericalCode.inner_of_card_eq_196560`).

## Classes modulo `2Λ`

The class of a minimal vector in `Λ / 2Λ` is a class of *type 2*. The classes of `v + w` and of
`v - w` agree, and these vectors have norms `8 + 2 ⟨v, w⟩` and `8 - 2 ⟨v, w⟩`, so the sum of the
classes of two minimal vectors `v` and `w` is represented by a vector of norm `8 - 2 |⟨v, w⟩|`,
and by no vector of another norm at most `8`
(`TauCeti.mk_add_mk_mem_normClassesModTwo_leechLattice_iff`). A type-2 class is represented by
exactly two minimal vectors, so halving the counts above distributes the type-2 classes `c`
according to their sum with a given type-2 class `c₀`:

* `4600` have `c₀ + c` of type 2, represented by a vector of norm `4`;
* `47104` have `c₀ + c` of type 3, represented by a vector of norm `6`; these are the type-2
  classes that are not orthogonal to `c₀` for the bilinear form of `Λ / 2Λ`
  (`TauCeti.polar_reduceModTwo_quadraticForm_leechLattice_eq_one_iff`);
* `46575` have `c₀ + c` of type 4, represented by a vector of norm `8`.

These are `98279 = 98280 - 1` classes.

In Conway's construction of the Monster the classes of type 2 index the basis vectors `X_s` of
the summand `98280_x` of the Griess algebra, and a short element `r` of the extraspecial group
`Q_x` negates `X_s` exactly when the classes of `r` and `s` are not orthogonal
(`TauCeti.BinaryGolay.shortRep_conj_apply`). The three counts are the numbers of basis vectors
`X_s` in the three cases of the table of eigenvectors in the proof of Lemma 2.4 of Höhn and
Seysen: `2 · 2300`, `22528 + 24576` and `24047 + 22528`.

## Main results

* `TauCeti.ncard_setOf_leechLattice_integralForm_eq_two`, `_eq_one`, `_eq_zero`, `_eq_neg_one`,
  `_eq_neg_two`: the numbers `4600`, `47104`, `93150`, `47104`, `4600` of minimal vectors with a
  given inner product with a fixed minimal vector.
* `TauCeti.mk_add_mk_mem_normClassesModTwo_leechLattice_iff`: the norms at most `8` of the
  vectors representing the sum of two type-2 classes.
* `TauCeti.ncard_setOf_add_mem_normClassesModTwo_four_leechLattice`, `_six_leechLattice`,
  `_eight_leechLattice`: the numbers `4600`, `47104`, `46575` of type-2 classes whose sum with a
  given type-2 class has type 2, 3, 4.
* `TauCeti.ncard_setOf_polar_reduceModTwo_quadraticForm_leechLattice_eq_one`: a type-2 class is
  not orthogonal to `47104` type-2 classes.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapters 10 and 14.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  Lemma 2.4.
-/

public section

namespace TauCeti

open IntegralLattice
open scoped InnerProductSpace

/-! ### Minimal vectors -/

/-- The minimal vectors of the Leech lattice are realised as a spherical code of `196560` points
in `ℝ²⁴` with inner-product bound `1 / 2`, in which a given minimal vector `v` becomes a point
`p` such that the minimal vectors `w` with `⟨v, w⟩ = t` become the points with inner product
`t / 4` with `p`. -/
private theorem exists_isSphericalCode_forall_ncard_eq_card_filter {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 24)), IsSphericalCode C (1 / 2) ∧ C.card = 196560 ∧
      ∃ p ∈ C, ∀ t : ℤ,
        {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = t}.ncard =
          (C.filter fun y ↦ ⟪p, y⟫_ℝ = t / 4).card := by
  classical
  -- A realisation of the lattice in `ℝ²⁴`, carrying the form to the inner product.
  obtain ⟨n, hn, φ, hφ, hφi⟩ : ∃ n, n = 24 ∧ ∃ φ : leechLattice →ₗ[ℤ] EuclideanSpace ℝ (Fin n),
      (∀ x y, ⟪φ x, φ y⟫_ℝ = leechLattice.integralForm x y) ∧ Function.Injective φ := by
    obtain ⟨φ, hφ, -⟩ := isPosDef_leechLattice.exists_realization
    exact ⟨_, finrank_leechLattice, φ, hφ, injective_of_inner_eq hφ⟩
  subst hn
  have hS := isPosDef_leechLattice.finite_vectorsOfNorm 4
  -- The realisation, rescaled by `1 / 2`.
  have hg : Function.Injective fun x ↦ (2 : ℝ)⁻¹ • φ x := fun x y hxy ↦
    hφi <| smul_right_injective _ (inv_ne_zero two_ne_zero) hxy
  have hgi (x y : leechLattice) :
      ⟪(2 : ℝ)⁻¹ • φ x, (2 : ℝ)⁻¹ • φ y⟫_ℝ = leechLattice.integralForm x y / 4 := by
    rw [real_inner_smul_left, real_inner_smul_right, hφ]
    ring
  refine ⟨hS.toFinset.image fun x ↦ (2 : ℝ)⁻¹ • φ x, ?_, ?_, _,
    Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr hv), fun t ↦ ?_⟩
  · refine isPosDef_leechLattice.isSphericalCode_image_of_inner_eq (fun x y ↦ ?_) fun x hx ↦ ?_
    · rw [hgi, minimum_leechLattice, Nat.cast_ofNat]
    · rw [minimum_leechLattice, Nat.cast_ofNat]
      refine ⟨hS.mem_toFinset.mp hx, fun h0 ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp h0] at hx
      simp at hx
  · rw [Finset.card_image_of_injective _ hg, ← Set.ncard_eq_toFinset_card _ hS,
      ncard_vectorsOfNorm_four_leechLattice]
  · rw [Finset.filter_image, Finset.card_image_of_injective _ hg, ← Set.ncard_coe_finset]
    have h4 (w : leechLattice) : (leechLattice.integralForm v w : ℝ) / 4 = (t : ℝ) / 4 ↔
        leechLattice.integralForm v w = t := by
      rw [div_left_inj₀ (by norm_num), Int.cast_inj]
    refine congrArg Set.ncard (Set.ext fun w ↦ ?_)
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hgi, h4]

/-- The distribution of the inner products of the minimal vectors of the Leech lattice with a
given minimal vector `v`: the five counts for the inner products `-2`, `-1`, `0`, `1`, `2`. -/
private theorem ncard_setOf_integralForm_eq {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) :
    {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = -2}.ncard = 4600 ∧
      {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = -1}.ncard = 47104 ∧
      {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = 0}.ncard = 93150 ∧
      {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = 1}.ncard = 47104 ∧
      {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = 2}.ncard = 4600 := by
  obtain ⟨C, hC, hcard, p, hp, h⟩ := exists_isSphericalCode_forall_ncard_eq_card_filter hv
  obtain ⟨-, h₁, h₂, h₃, h₄, h₅⟩ := (hC.inner_of_card_eq_196560 hcard).2 p hp
  refine ⟨(h (-2)).trans ?_, (h (-1)).trans ?_, (h 0).trans ?_, (h 1).trans ?_,
    (h 2).trans ?_⟩
  · convert h₁ using 4
    norm_num
  · convert h₂ using 4
    norm_num
  · convert h₃ using 4
    norm_num
  · convert h₄ using 4
    norm_num
  · convert h₅ using 4
    norm_num

/-- **Minimal vectors of the Leech lattice with inner product `2`.** A minimal vector `v` of the
Leech lattice has inner product `2` with exactly `4600` minimal vectors. -/
theorem ncard_setOf_leechLattice_integralForm_eq_two {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) :
    {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = 2}.ncard = 4600 :=
  (ncard_setOf_integralForm_eq hv).2.2.2.2

/-- **Minimal vectors of the Leech lattice with inner product `1`.** A minimal vector `v` of the
Leech lattice has inner product `1` with exactly `47104` minimal vectors. -/
theorem ncard_setOf_leechLattice_integralForm_eq_one {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) :
    {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = 1}.ncard = 47104 :=
  (ncard_setOf_integralForm_eq hv).2.2.2.1

/-- **Minimal vectors of the Leech lattice with inner product `0`.** A minimal vector `v` of the
Leech lattice is orthogonal to exactly `93150` minimal vectors. -/
theorem ncard_setOf_leechLattice_integralForm_eq_zero {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) :
    {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = 0}.ncard = 93150 :=
  (ncard_setOf_integralForm_eq hv).2.2.1

/-- **Minimal vectors of the Leech lattice with inner product `-1`.** A minimal vector `v` of the
Leech lattice has inner product `-1` with exactly `47104` minimal vectors. -/
theorem ncard_setOf_leechLattice_integralForm_eq_neg_one {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) :
    {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = -1}.ncard = 47104 :=
  (ncard_setOf_integralForm_eq hv).2.1

/-- **Minimal vectors of the Leech lattice with inner product `-2`.** A minimal vector `v` of the
Leech lattice has inner product `-2` with exactly `4600` minimal vectors. -/
theorem ncard_setOf_leechLattice_integralForm_eq_neg_two {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) :
    {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = -2}.ncard = 4600 :=
  (ncard_setOf_integralForm_eq hv).1

/-- The minimal vectors of the Leech lattice whose inner product with `v` has a given absolute
value `a > 0` are those with inner product `a` and those with inner product `-a`. -/
private theorem ncard_setOf_abs_integralForm_eq (v : leechLattice) {a : ℤ} (ha : 0 < a) :
    {w ∈ leechLattice.vectorsOfNorm 4 | |leechLattice.integralForm v w| = a}.ncard =
      {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = a}.ncard +
        {w ∈ leechLattice.vectorsOfNorm 4 | leechLattice.integralForm v w = -a}.ncard := by
  have hfin (P : leechLattice → Prop) : {w ∈ leechLattice.vectorsOfNorm 4 | P w}.Finite :=
    (isPosDef_leechLattice.finite_vectorsOfNorm 4).subset fun _ h ↦ h.1
  rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun w h₁ h₂ ↦ by
    have := h₁.2.symm.trans h₂.2
    omega) (hfin _) (hfin _)]
  refine congrArg Set.ncard (Set.ext fun w ↦ ⟨?_, ?_⟩)
  · rintro ⟨hw, h⟩
    exact ((abs_eq ha.le).mp h).imp (fun h' ↦ ⟨hw, h'⟩) fun h' ↦ ⟨hw, h'⟩
  · rintro (⟨hw, h⟩ | ⟨hw, h⟩)
    · exact ⟨hw, (abs_eq ha.le).mpr (Or.inl h)⟩
    · exact ⟨hw, (abs_eq ha.le).mpr (Or.inr h)⟩

/-! ### Classes modulo `2Λ` -/

/-- The sum of the classes modulo `2Λ` of two minimal vectors `v` and `w` of the Leech lattice
is represented by a vector of norm `8 - 2 |⟨v, w⟩|`: by `v - w` when `⟨v, w⟩ ≥ 0`, and by `v + w`
otherwise. -/
private theorem mk_add_mk_mem_normClassesModTwo {v w : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) (hw : w ∈ leechLattice.vectorsOfNorm 4) :
    (Submodule.Quotient.mk v + Submodule.Quotient.mk w : QuotSMulTop (2 : ℤ) leechLattice) ∈
      leechLattice.normClassesModTwo ((8 - 2 * |leechLattice.integralForm v w| : ℤ) : ℚ) := by
  have hv' : leechLattice.integralNorm v = 4 :=
    leechLattice.mem_vectorsOfNorm_intCast.mp (by simpa using hv)
  have hw' : leechLattice.integralNorm w = 4 :=
    leechLattice.mem_vectorsOfNorm_intCast.mp (by simpa using hw)
  rcases le_total 0 (leechLattice.integralForm v w) with h | h
  · have hmem : v - w ∈ leechLattice.vectorsOfNorm
        ((8 - 2 * |leechLattice.integralForm v w| : ℤ) : ℚ) := by
      rw [leechLattice.mem_vectorsOfNorm_intCast, leechLattice.integralNorm_sub, hv', hw',
        abs_of_nonneg h]
      ring
    rw [← ZModModule.sub_eq_add, ← Submodule.Quotient.mk_sub]
    exact leechLattice.mk_mem_normClassesModTwo hmem
  · have hmem : v + w ∈ leechLattice.vectorsOfNorm
        ((8 - 2 * |leechLattice.integralForm v w| : ℤ) : ℚ) := by
      rw [leechLattice.mem_vectorsOfNorm_intCast, leechLattice.integralNorm_add, hv', hw',
        abs_of_nonpos h]
      ring
    exact leechLattice.mk_mem_normClassesModTwo hmem

/-- **The type of the sum of two type-2 classes of the Leech lattice.** Let `v` and `w` be
minimal vectors of the Leech lattice `Λ` and let `m ≤ 8`. The sum of the classes of `v` and `w`
in `Λ / 2Λ` is represented by a vector of norm `m` exactly when `m = 8 - 2 |⟨v, w⟩|`. -/
theorem mk_add_mk_mem_normClassesModTwo_leechLattice_iff {v w : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) (hw : w ∈ leechLattice.vectorsOfNorm 4) {m : ℤ}
    (hm : m ≤ 8) :
    (Submodule.Quotient.mk v + Submodule.Quotient.mk w : QuotSMulTop (2 : ℤ) leechLattice) ∈
        leechLattice.normClassesModTwo m ↔ 8 - 2 * |leechLattice.integralForm v w| = m := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mk_add_mk_mem_normClassesModTwo hv hw⟩
  by_contra hne
  -- Shells of distinct norms at most `8` have no class in common.
  refine Set.disjoint_left.mp (disjoint_normClassesModTwo_leechLattice
    (m := ((8 - 2 * |leechLattice.integralForm v w| : ℤ) : ℚ)) (n := (m : ℚ))
    (by exact_mod_cast hne) ?_) (mk_add_mk_mem_normClassesModTwo hv hw) h
  have h16 : 8 - 2 * |leechLattice.integralForm v w| + m < 16 := by
    have := abs_nonneg (leechLattice.integralForm v w)
    omega
  exact_mod_cast h16

/-- Twice the number of type-2 classes `c` of the Leech lattice whose sum with the class of a
minimal vector `v` is represented by a vector of norm `8 - 2a` is the number of minimal vectors
`w` with `|⟨v, w⟩| = a`. -/
private theorem two_mul_ncard_setOf_mk_add_mem_normClassesModTwo {v : leechLattice}
    (hv : v ∈ leechLattice.vectorsOfNorm 4) {a : ℤ} (ha : 0 ≤ a) :
    2 * {c ∈ leechLattice.normClassesModTwo 4 |
        (Submodule.Quotient.mk v : QuotSMulTop (2 : ℤ) leechLattice) + c ∈
          leechLattice.normClassesModTwo ((8 - 2 * a : ℤ) : ℚ)}.ncard =
      {w ∈ leechLattice.vectorsOfNorm 4 | |leechLattice.integralForm v w| = a}.ncard := by
  have h := leechLattice.ncard_setOf_mem_vectorsOfNorm_and_mk_mem (n := 4) (by norm_num)
    four_lt_two_mul_norm_leechLattice
    {c | (Submodule.Quotient.mk v : QuotSMulTop (2 : ℤ) leechLattice) + c ∈
      leechLattice.normClassesModTwo ((8 - 2 * a : ℤ) : ℚ)}
  refine h.symm.trans (congrArg Set.ncard (Set.ext fun w ↦ ?_))
  change w ∈ leechLattice.vectorsOfNorm 4 ∧ _ ↔ w ∈ leechLattice.vectorsOfNorm 4 ∧ _
  refine and_congr_right fun hw ↦
    (mk_add_mk_mem_normClassesModTwo_leechLattice_iff hv hw (by omega)).trans ?_
  constructor <;> intro h' <;> omega

/-- **Type-2 classes whose sum has type 2.** For a type-2 class `c₀` of the Leech lattice `Λ`
modulo `2Λ`, exactly `4600` type-2 classes `c` have a sum `c₀ + c` of type 2. -/
theorem ncard_setOf_add_mem_normClassesModTwo_four_leechLattice
    {c₀ : QuotSMulTop (2 : ℤ) leechLattice} (hc₀ : c₀ ∈ leechLattice.normClassesModTwo 4) :
    {c ∈ leechLattice.normClassesModTwo 4 | c₀ + c ∈ leechLattice.normClassesModTwo 4}.ncard =
      4600 := by
  obtain ⟨v, hv, rfl⟩ := leechLattice.mem_normClassesModTwo.mp hc₀
  have h := two_mul_ncard_setOf_mk_add_mem_normClassesModTwo hv (a := 2) (by norm_num)
  rw [ncard_setOf_abs_integralForm_eq v (by norm_num),
    ncard_setOf_leechLattice_integralForm_eq_two hv,
    ncard_setOf_leechLattice_integralForm_eq_neg_two hv,
    show ((8 - 2 * 2 : ℤ) : ℚ) = 4 by norm_num] at h
  omega

/-- **Type-2 classes whose sum has type 3.** For a type-2 class `c₀` of the Leech lattice `Λ`
modulo `2Λ`, exactly `47104` type-2 classes `c` have a sum `c₀ + c` of type 3, represented by a
vector of norm `6`. -/
theorem ncard_setOf_add_mem_normClassesModTwo_six_leechLattice
    {c₀ : QuotSMulTop (2 : ℤ) leechLattice} (hc₀ : c₀ ∈ leechLattice.normClassesModTwo 4) :
    {c ∈ leechLattice.normClassesModTwo 4 | c₀ + c ∈ leechLattice.normClassesModTwo 6}.ncard =
      47104 := by
  obtain ⟨v, hv, rfl⟩ := leechLattice.mem_normClassesModTwo.mp hc₀
  have h := two_mul_ncard_setOf_mk_add_mem_normClassesModTwo hv (a := 1) (by norm_num)
  rw [ncard_setOf_abs_integralForm_eq v (by norm_num),
    ncard_setOf_leechLattice_integralForm_eq_one hv,
    ncard_setOf_leechLattice_integralForm_eq_neg_one hv,
    show ((8 - 2 * 1 : ℤ) : ℚ) = 6 by norm_num] at h
  omega

/-- **Type-2 classes whose sum has type 4.** For a type-2 class `c₀` of the Leech lattice `Λ`
modulo `2Λ`, exactly `46575` type-2 classes `c` have a sum `c₀ + c` of type 4, represented by a
vector of norm `8`. -/
theorem ncard_setOf_add_mem_normClassesModTwo_eight_leechLattice
    {c₀ : QuotSMulTop (2 : ℤ) leechLattice} (hc₀ : c₀ ∈ leechLattice.normClassesModTwo 4) :
    {c ∈ leechLattice.normClassesModTwo 4 | c₀ + c ∈ leechLattice.normClassesModTwo 8}.ncard =
      46575 := by
  obtain ⟨v, hv, rfl⟩ := leechLattice.mem_normClassesModTwo.mp hc₀
  have h := two_mul_ncard_setOf_mk_add_mem_normClassesModTwo hv (a := 0) le_rfl
  simp only [abs_eq_zero] at h
  rw [ncard_setOf_leechLattice_integralForm_eq_zero hv,
    show ((8 - 2 * 0 : ℤ) : ℚ) = 8 by norm_num] at h
  omega

/-- **Two type-2 classes of the Leech lattice are not orthogonal exactly when their sum has
type 3.** For type-2 classes `c₀` and `c` of the Leech lattice `Λ` modulo `2Λ`, the bilinear
form of `Λ / 2Λ`, the polar form of the reduction of `x ↦ ⟨x, x⟩ / 2` modulo two, takes the
value `1` at `(c₀, c)` exactly when `c₀ + c` is represented by a vector of norm `6`. -/
theorem polar_reduceModTwo_quadraticForm_leechLattice_eq_one_iff
    {c₀ c : QuotSMulTop (2 : ℤ) leechLattice} (hc₀ : c₀ ∈ leechLattice.normClassesModTwo 4)
    (hc : c ∈ leechLattice.normClassesModTwo 4) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c₀ c = 1 ↔
      c₀ + c ∈ leechLattice.normClassesModTwo 6 := by
  obtain ⟨v, hv, rfl⟩ := leechLattice.mem_normClassesModTwo.mp hc₀
  obtain ⟨w, hw, rfl⟩ := leechLattice.mem_normClassesModTwo.mp hc
  have h6 := mk_add_mk_mem_normClassesModTwo_leechLattice_iff hv hw (m := 6) (by norm_num)
  rw [Int.cast_ofNat] at h6
  rw [h6, QuadraticForm.polar_reduceModTwo_mk, polar_quadraticForm,
    ZMod.intCast_eq_one_iff_odd, Int.odd_iff]
  -- The inner product is `±4` or between `-2` and `2`, so it is odd exactly when it is `±1`.
  have := leechLattice_integralForm_eq_or_of_mem_vectorsOfNorm_four hv hw
  rcases abs_cases (leechLattice.integralForm v w) with ⟨h, h0⟩ | ⟨h, h0⟩ <;> rw [h] <;>
    constructor <;> intro h' <;> omega

/-- **A type-2 class of the Leech lattice is not orthogonal to `47104` type-2 classes.** For a
type-2 class `c₀` of the Leech lattice `Λ` modulo `2Λ`, the bilinear form of `Λ / 2Λ` takes the
value `1` at `(c₀, c)` for exactly `47104` type-2 classes `c`. -/
theorem ncard_setOf_polar_reduceModTwo_quadraticForm_leechLattice_eq_one
    {c₀ : QuotSMulTop (2 : ℤ) leechLattice} (hc₀ : c₀ ∈ leechLattice.normClassesModTwo 4) :
    {c ∈ leechLattice.normClassesModTwo 4 | QuadraticMap.polar
      (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c₀ c = 1}.ncard = 47104 := by
  rw [← ncard_setOf_add_mem_normClassesModTwo_six_leechLattice hc₀]
  exact congrArg Set.ncard (Set.ext fun c ↦ and_congr_right fun hc ↦
    polar_reduceModTwo_quadraticForm_leechLattice_eq_one_iff hc₀ hc)

end TauCeti
