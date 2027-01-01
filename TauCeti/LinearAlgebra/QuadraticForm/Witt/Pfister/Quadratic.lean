/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.ExtendScalars
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Dual
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Round
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Round

/-!
# Quadratic Pfister forms

For units `a₁, …, aₘ` and a scalar `a₀` of a commutative ring `R`, the quadratic Pfister form of
fold `m + 1` is `⟨⟨a₁, …, aₘ⟩⟩_b ⊗ [1, a₀]`: the bilinear Pfister form
`⟨1, -a₁⟩_b ⊗ ⋯ ⊗ ⟨1, -aₘ⟩_b`, with diagonal weights `TauCeti.pfisterForm a`, tensored with the
binary block `[1, a₀] = x² + x y + a₀ y²` (`TauCeti.binaryQuadraticForm R 1 a₀`), the norm form of
the quadratic algebra `R[t]/(t² + t + a₀)`. Concretely `TauCeti.quadraticPfister a a₀` is the
orthogonal sum, over the `2ᵐ` weights `w k` of `TauCeti.pfisterForm a`, of the scaled blocks
`w k • [1, a₀]`, on `Fin (2 ^ m) × Fin 2 → R`, a free module of rank `2 ^ (m + 1)`.

The definition, its evaluation, the splitting off of a slot and its scalar extensions are stated
over commutative rings, so that a form with slots in a ring can be compared with its images over
several fields. The results on nonsingularity, roundness and hyperbolicity are over a field `K`.

Unlike the diagonal Pfister forms `⟨⟨a₁, …, aₙ⟩⟩` of `TauCeti.pfisterForm`, this family is uniform
in the characteristic: the mixed term `x y` keeps it nonsingular in characteristic two, where every
diagonal form has zero polar form. It is nonsingular exactly when `1 - 4 a₀ ≠ 0`, in particular
always in characteristic two (Elman--Karpenko--Merkurjev's `⟨⟨a₁, …, aₘ, a₀]]`). When `2` is
invertible, completing the square turns `[1, a₀]` into `⟨1, -(1 - 4 a₀)⟩`, so a nonsingular
quadratic Pfister form is the diagonal Pfister form `⟨⟨a₁, …, aₘ, 1 - 4 a₀⟩⟩`, and every diagonal
Pfister form of positive fold arises this way.

## Main definitions

* `TauCeti.quadraticPfister a a₀`: the quadratic Pfister form `⟨⟨a₁, …, aₘ⟩⟩_b ⊗ [1, a₀]`.

## Main results

* `TauCeti.quadraticPfister_apply`: its value
  `∑ k, w k * (x (k, 0) ^ 2 + x (k, 0) * x (k, 1) + a₀ * x (k, 1) ^ 2)`.
* `TauCeti.quadraticPfister_apply_eq_add`: over a field, the same value
  `β(x₀, x₀) + β(x₀, x₁) + a₀ β(x₁, x₁)` through the bilinear Pfister form `β`.
* `TauCeti.represents_quadraticPfister_one`: it represents `1`.
* `TauCeti.quadraticPfister_zero_equivalent_binaryQuadraticForm`: the one-fold form is `[1, a₀]`.
* `TauCeti.quadraticPfister_cons_equivalent_prod`: adding a slot `b` gives `ρ ⊥ -b ρ`, that is
  `⟨⟨b⟩⟩_b ⊗ ρ` for `ρ = TauCeti.quadraticPfister a a₀`.
* `TauCeti.quadraticPfister_append_cons_equivalent_prod`: the same for a slot added in front of
  slots `Fin.append π a`.
* `TauCeti.not_anisotropic_quadraticPfister_append`: adding slots `π` in front preserves isotropy.
* `TauCeti.nondegenerate_polarBilin_quadraticPfister_iff`: it is nonsingular if and only if
  `1 - 4 a₀ ≠ 0`.
* `TauCeti.extendScalars_quadraticPfister`: its coordinate scalar extension is the quadratic
  Pfister form of the mapped slots, along any algebra map of commutative rings.
* `TauCeti.not_anisotropic_quadraticPfister_of_isSquare`: a quadratic Pfister form with a square
  slot is isotropic.
* `TauCeti.quadraticPfister_equivalent_presentedForm`,
  `TauCeti.presentedForm_pfisterForm_snoc_equivalent_quadraticPfister`: with `2` invertible, the
  nonsingular quadratic Pfister forms are exactly the diagonal Pfister forms of positive fold.
* `TauCeti.quadraticPfister_smul_equivalent_of_represents`,
  `TauCeti.quadraticPfister_smul_equivalent_iff`: quadratic Pfister forms are round, in every
  characteristic and without a nonsingularity hypothesis: their similarity factors are exactly the
  units they represent.
* `TauCeti.not_anisotropic_quadraticPfister_iff_equivalent_dualProd`: a nonsingular quadratic
  Pfister form is isotropic exactly when it is hyperbolic.

## References

* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  American Mathematical Society Colloquium Publications 56 (2008), Chapter II, Examples 9.3--9.4,
  §9.B and Corollaries 9.9--9.10.
* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  §3.
-/

public section

open QuadraticMap

namespace TauCeti

universe u

variable {m : ℕ}

section CommRing

variable {R : Type u} [CommRing R]

/-- The quadratic Pfister form `⟨⟨a₁, …, aₘ⟩⟩_b ⊗ [1, a₀]` of fold `m + 1` on
`Fin (2 ^ m) × Fin 2 → R`: the orthogonal sum over the diagonal weights `w k` of the bilinear
Pfister form `TauCeti.pfisterForm a` of the scaled binary blocks
`w k • [1, a₀] = w k (x² + x y + a₀ y²)`, the `k`-th block on the coordinates `(k, 0)` and
`(k, 1)` (Elman--Karpenko--Merkurjev, Example 9.4 and §9.B). -/
noncomputable def quadraticPfister (a : Fin m → Rˣ) (a₀ : R) :
    QuadraticForm R (Fin (2 ^ m) × Fin 2 → R) :=
  (QuadraticMap.pi fun k ↦ (pfisterForm a k : R) • binaryQuadraticForm R 1 a₀).comp
    (LinearEquiv.curry R R (Fin (2 ^ m)) (Fin 2)).toLinearMap

/-- `TauCeti.quadraticPfister a a₀` is the orthogonal sum `QuadraticMap.pi` of the scaled blocks
`w k • [1, a₀]`, read on `Fin (2 ^ m) × Fin 2 → R` through currying. -/
theorem quadraticPfister_def (a : Fin m → Rˣ) (a₀ : R) :
    quadraticPfister a a₀ =
      (QuadraticMap.pi fun k ↦ (pfisterForm a k : R) • binaryQuadraticForm R 1 a₀).comp
        (LinearEquiv.curry R R (Fin (2 ^ m)) (Fin 2)).toLinearMap :=
  (rfl)

/-- `TauCeti.quadraticPfister a a₀` is isometric to the orthogonal sum `QuadraticMap.pi` of the
scaled blocks `w k • [1, a₀]` on `Fin (2 ^ m) → Fin 2 → R`, by currying. -/
theorem quadraticPfister_equivalent_pi (a : Fin m → Rˣ) (a₀ : R) :
    (quadraticPfister a a₀).Equivalent
      (QuadraticMap.pi fun k ↦ (pfisterForm a k : R) • binaryQuadraticForm R 1 a₀) := by
  rw [quadraticPfister_def]
  exact ⟨((QuadraticMap.pi _).isometryEquivOfCompLinearEquiv _).symm⟩

/-- Evaluation of the quadratic Pfister form in coordinates. -/
@[simp]
theorem quadraticPfister_apply (a : Fin m → Rˣ) (a₀ : R) (x : Fin (2 ^ m) × Fin 2 → R) :
    quadraticPfister a a₀ x =
      ∑ k, (pfisterForm a k : R) * (x (k, 0) ^ 2 + x (k, 0) * x (k, 1) + a₀ * x (k, 1) ^ 2) := by
  simp [quadraticPfister_def, pi_apply]

/-- The quadratic Pfister form represents `1`, at the first coordinate vector. -/
theorem represents_quadraticPfister_one (a : Fin m → Rˣ) (a₀ : R) :
    Represents (quadraticPfister a a₀) 1 := by
  classical
  rw [represents_iff]
  exact ⟨Pi.single (0, 0) 1, by simp [Pi.single_apply, Prod.ext_iff]⟩

/-- The one-fold quadratic Pfister form, with no slots, is the binary block `[1, a₀]`. -/
theorem quadraticPfister_zero_equivalent_binaryQuadraticForm (a : Fin 0 → Rˣ) (a₀ : R) :
    (quadraticPfister a a₀).Equivalent (binaryQuadraticForm R 1 a₀) := by
  have : Unique (Fin (2 ^ 0)) := (finCongr (pow_zero 2)).unique
  exact ⟨{ toLinearEquiv := LinearEquiv.funCongrLeft R R (Equiv.uniqueProd (Fin 2) _).symm
           map_app' x := by rw [quadraticPfister_apply]; simp }⟩

/-- Adding a slot `b` to a quadratic Pfister form `ρ` gives `⟨⟨b⟩⟩_b ⊗ ρ = ρ ⊥ -b ρ`. -/
theorem quadraticPfister_cons_equivalent_prod (b : Rˣ) (a : Fin m → Rˣ) (a₀ : R) :
    (quadraticPfister (Fin.cons b a) a₀).Equivalent
      ((quadraticPfister a a₀).prod (-(b : R) • quadraticPfister a a₀)) := by
  have e := quadraticPfister_equivalent_pi a a₀
  exact (quadraticPfister_equivalent_pi _ a₀).trans
    ((b.pi_pfisterForm_cons_smul_equivalent_prod a _).trans (e.prod (e.smul _)).symm)

/-- Reindexing the slots of a quadratic Pfister form along an equality of lengths `m = n`, through
`Fin.cast`, gives an isometric form. -/
theorem quadraticPfister_comp_cast_equivalent {n : ℕ} (h : m = n) (a : Fin n → Rˣ) (a₀ : R) :
    (quadraticPfister (a ∘ Fin.cast h) a₀).Equivalent (quadraticPfister a a₀) := by
  subst h
  exact .refl _

/-- Adding a slot `b` in front of the slots `Fin.append π a` gives `ρ ⊥ -b ρ`, that is
`⟨⟨b⟩⟩_b ⊗ ρ` for `ρ = TauCeti.quadraticPfister (Fin.append π a) a₀`. -/
theorem quadraticPfister_append_cons_equivalent_prod {s : ℕ} (b : Rˣ) (π : Fin s → Rˣ)
    (a : Fin m → Rˣ) (a₀ : R) :
    (quadraticPfister (Fin.append (Fin.cons b π) a) a₀).Equivalent
      ((quadraticPfister (Fin.append π a) a₀).prod
        (-(b : R) • quadraticPfister (Fin.append π a) a₀)) := by
  rw [Fin.append_cons]
  exact (quadraticPfister_comp_cast_equivalent _ _ a₀).trans
    (quadraticPfister_cons_equivalent_prod b _ a₀)

/-- Adding slots preserves isotropy: if `ρ = ⟨⟨a₁, …, aₘ⟩⟩_b ⊗ [1, a₀]` is isotropic, then so is
`⟨⟨π₁, …, πₛ⟩⟩_b ⊗ ρ`, the quadratic Pfister form with slots `Fin.append π a`, which contains `ρ`
as an orthogonal summand. -/
theorem not_anisotropic_quadraticPfister_append {s : ℕ} (π : Fin s → Rˣ) {a : Fin m → Rˣ}
    {a₀ : R} (h : ¬(quadraticPfister a a₀).Anisotropic) :
    ¬(quadraticPfister (Fin.append π a) a₀).Anisotropic := by
  induction s with
  | zero =>
    obtain rfl : π = Fin.elim0 := Subsingleton.elim _ _
    rwa [Fin.elim0_append, (quadraticPfister_comp_cast_equivalent _ _ a₀).anisotropic_iff]
  | succ s ih =>
    rw [← Fin.cons_self_tail π,
      (quadraticPfister_append_cons_equivalent_prod _ _ _ a₀).anisotropic_iff]
    exact fun h' ↦ ih (Fin.tail π) (anisotropic_of_prod h').1

/-- The coordinate scalar extension of a quadratic Pfister form along `R → S` is the quadratic
Pfister form of the mapped slots. -/
@[simp]
theorem extendScalars_quadraticPfister (S : Type*) [CommRing S] [Algebra R S] (a : Fin m → Rˣ)
    (a₀ : R) :
    QuadraticForm.extendScalars S (quadraticPfister a a₀) =
      quadraticPfister (fun i ↦ Units.map (algebraMap R S : R →* S) (a i))
        (algebraMap R S a₀) := by
  refine ((QuadraticForm.eq_extendScalars_iff S).mpr fun v ↦ ?_).symm
  simp [map_sum]

/-- A quadratic Pfister form with a square slot `aᵢ = c²` is isotropic, because its outer factor
`⟨1, -c²⟩_b` is metabolic. This holds for every `a₀`, so also for singular forms. -/
theorem not_anisotropic_quadraticPfister_of_isSquare [Nontrivial R] (a : Fin m → Rˣ) (a₀ : R)
    {i : Fin m} (hi : IsSquare (a i : R)) : ¬(quadraticPfister a a₀).Anisotropic := by
  classical
  obtain ⟨c, hc⟩ := hi
  obtain ⟨k, k', hne, hw⟩ := exists_ne_pfisterForm_eq_neg_mul a i
  -- the vector `c` at `(k, 0)` and `1` at `(k', 0)` has value `w k c² - aᵢ w k = 0`
  refine (not_anisotropic_iff_exists _).mpr
    ⟨Pi.single (k, 0) c + Pi.single (k', 0) 1, Function.ne_iff.mpr ⟨(k', 0), ?_⟩, ?_⟩
  · simp [hne.symm]
  · rw [quadraticPfister_apply, Fintype.sum_eq_add k k' hne fun l hl ↦ by simp [hl.1, hl.2]]
    simp [hne, hne.symm, hw, hc]
    ring

end CommRing

variable {K : Type u} [Field K]

/-- The value of `β ⊗ [1, a₀]` at `x` is `β(x₀, x₀) + β(x₀, x₁) + a₀ β(x₁, x₁)`, for the bilinear
Pfister form `β = ⟨⟨a₁, …, aₘ⟩⟩_b` and the vectors `x₀` and `x₁` of the coordinates `(k, 0)` and
`(k, 1)` of `x`, where `β(u, v) = ∑ₖ wₖ uₖ vₖ`. -/
theorem quadraticPfister_apply_eq_add (a : Fin m → Kˣ) (a₀ : K) (x : Fin (2 ^ m) × Fin 2 → K) :
    quadraticPfister a a₀ x =
      presentedForm ⟨2 ^ m, pfisterForm a⟩ (fun k ↦ x (k, 0)) +
        ∑ k, (pfisterForm a k : K) * x (k, 0) * x (k, 1) +
          a₀ * presentedForm ⟨2 ^ m, pfisterForm a⟩ (fun k ↦ x (k, 1)) := by
  rw [quadraticPfister_apply, presentedForm_apply, presentedForm_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The quadratic Pfister form is nonsingular, that is its polar form is nondegenerate, if and
only if `1 - 4 a₀ ≠ 0`. -/
theorem nondegenerate_polarBilin_quadraticPfister_iff (a : Fin m → Kˣ) (a₀ : K) :
    (quadraticPfister a a₀).polarBilin.Nondegenerate ↔ (1 : K) - 4 * a₀ ≠ 0 := by
  rw [(quadraticPfister_equivalent_pi a a₀).some.nondegenerate_polarBilin_iff,
    nondegenerate_polarBilin_pi_iff]
  simp_rw [polarBilin_smul, BilinForm.nondegenerate_smul_iff (Units.isRegular _),
    nondegenerate_polarBilin_binaryQuadraticForm_iff, mul_one]
  exact ⟨fun h ↦ h ⟨0, Nat.two_pow_pos m⟩, fun h _ ↦ h⟩

/-- In characteristic two every quadratic Pfister form is nonsingular. -/
theorem nondegenerate_polarBilin_quadraticPfister [CharP K 2] (a : Fin m → Kˣ) (a₀ : K) :
    (quadraticPfister a a₀).polarBilin.Nondegenerate := by
  have h4 : (4 : K) = 0 := by linear_combination 2 * CharTwo.two_eq_zero (R := K)
  simp [nondegenerate_polarBilin_quadraticPfister_iff, h4]

/-- With `2` invertible, the quadratic Pfister form `⟨⟨a₁, …, aₘ⟩⟩_b ⊗ [1, a₀]` with
`1 - 4 a₀ = b` a unit is isometric to the diagonal Pfister form `⟨⟨a₁, …, aₘ, b⟩⟩`. -/
theorem quadraticPfister_equivalent_presentedForm [Invertible (2 : K)] (a : Fin m → Kˣ) (a₀ : K)
    (b : Kˣ) (hb : 1 - 4 * a₀ = b) :
    (quadraticPfister a a₀).Equivalent
      (presentedForm ⟨2 ^ (m + 1), pfisterForm (Fin.snoc a b)⟩) := by
  -- the index `(k, j)` of the slots `a` and the new slot `b` sits at position `2 k + j`
  have hdiag : (QuadraticMap.pi fun k ↦
      (pfisterForm a k : K) • weightedSumSquares K ![1, -(b : K)]).Equivalent
        (presentedForm ⟨2 ^ (m + 1), pfisterForm (Fin.cons b a)⟩) :=
    ⟨{ toLinearEquiv :=
        (LinearEquiv.curry K K _ _).symm.trans
          (LinearEquiv.funCongrLeft K K (finProdFinTwoEquiv m).symm)
       map_app' y := by
        rw [presentedForm_apply, ← (finProdFinTwoEquiv m).sum_comp, Fintype.sum_prod_type]
        simp [weightedSumSquares_apply, pi_apply, Fin.sum_univ_two, mul_add, mul_assoc] }⟩
  have hsnoc : (presentedForm ⟨2 ^ (m + 1), pfisterForm (Fin.cons b a)⟩).Equivalent
      (presentedForm ⟨2 ^ (m + 1), pfisterForm (Fin.snoc a b)⟩) := by
    rw [← RegularFormClass.mk_eq_mk_iff, ← pfisterFormClass_eq_mk, ← pfisterFormClass_eq_mk,
      Fin.snoc_eq_cons_rotate]
    exact (pfisterFormClass_comp_equiv _ (finRotate _)).symm
  have hblock := equivalent_binaryQuadraticForm_one_weightedSumSquares a₀
  rw [hb] at hblock
  exact (quadraticPfister_equivalent_pi a a₀).trans
    ((QuadraticMap.Equivalent.pi fun _ ↦ hblock.smul _).trans (hdiag.trans hsnoc))

/-- With `2` invertible, every diagonal Pfister form `⟨⟨a₁, …, aₘ, b⟩⟩` of positive fold is the
quadratic Pfister form `⟨⟨a₁, …, aₘ⟩⟩_b ⊗ [1, (1 - b) / 4]`. -/
theorem presentedForm_pfisterForm_snoc_equivalent_quadraticPfister [Invertible (2 : K)]
    (a : Fin m → Kˣ) (b : Kˣ) :
    (presentedForm ⟨2 ^ (m + 1), pfisterForm (Fin.snoc a b)⟩).Equivalent
      (quadraticPfister a ((1 - b) / 4)) := by
  have h2 := Invertible.ne_zero (2 : K)
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  exact (quadraticPfister_equivalent_presentedForm a _ b (by field_simp; ring)).symm

/-! ### Roundness and isotropy -/

/-- **Quadratic Pfister forms are round** (Elman--Karpenko--Merkurjev, Corollary 9.9): every unit
`c` represented by `TauCeti.quadraticPfister a a₀` is a similarity factor of it, that is
`c • ρ ≅ ρ`. This holds in every characteristic and with no hypothesis on `a₀`, so also for
singular forms. -/
theorem quadraticPfister_smul_equivalent_of_represents (a : Fin m → Kˣ) (a₀ : K) {c : Kˣ}
    (hc : (quadraticPfister a a₀).Represents (c : K)) :
    ((c : K) • quadraticPfister a a₀).Equivalent (quadraticPfister a a₀) := by
  have e := quadraticPfister_equivalent_pi a a₀
  refine (e.smul _).trans (Equivalent.trans ?_ e.symm)
  exact pi_pfisterForm_smul_smul_equivalent_of_represents
    (fun d hd ↦ (binaryQuadraticForm_one_smul_equivalent_iff a₀ d).mpr (mem_unitValueSet.mpr hd))
    a ((e.some.represents_iff _).mp hc)

/-- **Quadratic Pfister forms are round** (Elman--Karpenko--Merkurjev, Corollary 9.9): a unit is
a similarity factor of `TauCeti.quadraticPfister a a₀` exactly when the form represents it. -/
@[simp]
theorem quadraticPfister_smul_equivalent_iff (a : Fin m → Kˣ) (a₀ : K) (c : Kˣ) :
    ((c : K) • quadraticPfister a a₀).Equivalent (quadraticPfister a a₀) ↔
      c ∈ unitValueSet (quadraticPfister a a₀) :=
  ⟨fun h ↦ mem_unitValueSet.mpr (represents_of_smul_equivalent
    (represents_quadraticPfister_one a a₀) h),
    fun h ↦ quadraticPfister_smul_equivalent_of_represents a a₀ (mem_unitValueSet.mp h)⟩

/-- **Isotropic quadratic Pfister forms are hyperbolic** (Elman--Karpenko--Merkurjev,
Corollary 9.10): if `1 - 4 a₀ ≠ 0`, so that it is nonsingular, the quadratic Pfister form
`⟨⟨a₁, …, aₘ⟩⟩_b ⊗ [1, a₀]` is isotropic exactly when it is isometric to the hyperbolic form
`QuadraticForm.dualProd K (Fin (2 ^ m) → K)`. This holds in every characteristic. The
nonsingularity hypothesis is needed: with `2 ≠ 0`, `[1, 1 / 4] = (x + y / 2)²` is isotropic but
not hyperbolic. -/
theorem not_anisotropic_quadraticPfister_iff_equivalent_dualProd (a : Fin m → Kˣ) {a₀ : K}
    (ha₀ : 1 - 4 * a₀ ≠ 0) :
    ¬(quadraticPfister a a₀).Anisotropic ↔
      (quadraticPfister a a₀).Equivalent (QuadraticForm.dualProd K (Fin (2 ^ m) → K)) := by
  cases m with
  | zero =>
    have : Unique (Fin (2 ^ 0)) := (finCongr (pow_zero 2)).unique
    have hD : (binaryQuadraticForm K 0 0).Equivalent
        (QuadraticForm.dualProd K (Fin (2 ^ 0) → K)) :=
      equivalent_binaryQuadraticForm_zero_dualProd.trans
        ⟨QuadraticForm.dualProdIsometry (LinearEquiv.funUnique (Fin (2 ^ 0)) K K).symm⟩
    rw [← equivalent_binaryQuadraticForm_zero_iff_not_anisotropic (by simp)
      ((nondegenerate_polarBilin_quadraticPfister_iff a a₀).mpr ha₀)]
    exact ⟨fun h ↦ h.trans hD, fun h ↦ h.trans hD.symm⟩
  | succ m =>
    cases a using Fin.consCases with
    | cons b a =>
      have : Nonempty (Fin (2 ^ m)) := ⟨⟨0, Nat.two_pow_pos m⟩⟩
      have e := quadraticPfister_cons_equivalent_prod b a a₀
      -- the hyperbolic form on `Fin (2 ^ m) × Fin 2 → K` is the one on `Fin (2 ^ (m + 1)) → K`
      have hD : (QuadraticForm.dualProd K (Fin (2 ^ m) × Fin 2 → K)).Equivalent
          (QuadraticForm.dualProd K (Fin (2 ^ (m + 1)) → K)) :=
        ⟨QuadraticForm.dualProdIsometry
          (LinearEquiv.funCongrLeft K K (finProdFinTwoEquiv m).symm)⟩
      have h := (prod_neg_smul_tfae (fun c hc ↦ quadraticPfister_smul_equivalent_of_represents
        a a₀ hc) ((nondegenerate_polarBilin_quadraticPfister_iff a a₀).mpr ha₀) b).out 1 2
      rw [e.anisotropic_iff, h]
      exact ⟨fun h ↦ e.trans (h.trans hD), fun h ↦ (e.symm.trans h).trans hD.symm⟩

end TauCeti
