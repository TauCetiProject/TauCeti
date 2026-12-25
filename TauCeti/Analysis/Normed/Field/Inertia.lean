/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import TauCeti.Analysis.AbsoluteValue.Inertia
public import TauCeti.Analysis.AbsoluteValue.ValuationSubring
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Algebra.Polynomial.Lifts
import TauCeti.Analysis.AbsoluteValue.Frobenius
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Inertia of an isometric action on a nonarchimedean normed field

Let a group `G` act by isometric ring automorphisms on a normed field `L`. Every element of `G`
fixes the norm of `L`, seen as the absolute value `NormedField.toAbsoluteValue L`, so the
decomposition group of the norm is all of `G` (`NormedField.stabilizer_toAbsoluteValue`), and
its inertia group `(NormedField.toAbsoluteValue L).inertia G` is a normal subgroup of `G`
(`NormedField.normal_inertia_toAbsoluteValue`). When `L` is nonarchimedean, this inertia group
consists of the `σ` with `‖σ • x - x‖ < 1` whenever `‖x‖ ≤ 1`
(`NormedField.mem_inertia_toAbsoluteValue_iff`): the elements acting trivially on the residue
field of the closed unit ball. It is closed when the stabilizers of the points of `L` are open,
as they are for the Krull topology on the automorphisms of an algebraic extension.

The main case is that of an algebraic extension `L` of a complete nonarchimedean field `K`, where
every `K`-automorphism of `L` is an isometry (`AlgHom.isometry`). There the inertia group of the
norm is the group of residue-trivial automorphisms, and for the closed unit ball `A` of `L` it is
Mathlib's inertia subgroup `ValuationSubring.inertiaSubgroup K A`, the kernel of the action of the
decomposition subgroup on the residue field of `A`; that decomposition subgroup is everything
(`NormedField.decompositionSubgroup_eq_top`). It is also the zeroth lower ramification group
`TauCeti.IsLocalRing.ramificationGroup` of the action on `A`. No discreteness of the valuation and
no finiteness of the residue field is assumed. This is the inertia group in the statement of the
Tate–Sen character criterion, for `L` an algebraic closure of a `p`-adic field.

Inertia fixes the unramified elements: if `x` is a root, in the closed unit ball, of a polynomial
with coefficients of norm at most `1` fixed by `σ`, and the derivative has norm `1` at `x`, then
`σ` fixes `x` (`NormedField.smul_eq_self_of_mem_inertia_toAbsoluteValue`). No isometry is needed
for this. In particular inertia fixes the roots of unity of order prime to the residue
characteristic, and every element of `Gal(L/K)` in the inertia group of the norm fixes the roots of
integral polynomials over `K` that are simple modulo the maximal ideal, such as the generators of
the rings of integers of finite unramified subextensions.

## Main results

* `NormedField.stabilizer_toAbsoluteValue`, `NormedField.normal_inertia_toAbsoluteValue`: an
  isometric action fixes the norm, and its inertia group is normal.
* `NormedField.mem_inertia_toAbsoluteValue_iff`: the inertia group consists of the elements
  acting trivially modulo `{x | ‖x‖ < 1}` on `{x | ‖x‖ ≤ 1}`.
* `NormedField.isClosed_inertia_toAbsoluteValue`,
  `NormedField.isClosed_inertia_toAbsoluteValue_algEquiv`: closedness, in particular for the Krull
  topology.
* `NormedField.inertia_toAbsoluteValue_eq_inertiaGroup`: the inertia group of the norm is that of
  the closed unit ball as a valuation subring.
* `NormedField.inertia_toAbsoluteValue_eq_map_inertiaSubgroup` and
  `NormedField.inertia_toAbsoluteValue_eq_map_ramificationGroup_zero`: over a complete
  nonarchimedean `K`, it is the kernel of the action on the residue field of the unit ball, and
  the zeroth ramification group of the action on the unit ball.
* `NormedField.smul_eq_self_of_mem_inertia_toAbsoluteValue`,
  `NormedField.smul_eq_self_of_mem_inertia_toAbsoluteValue_of_pow_eq_one` and
  `NormedField.algEquiv_apply_eq_self_of_mem_inertia_toAbsoluteValue`: inertia fixes the simple
  roots, modulo the maximal ideal, of integral polynomials it fixes.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter I, §7.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §2.2.
-/

public section

open MulAction Polynomial

open scoped Pointwise

namespace NormedField

section Group

variable {L G : Type*} [NormedField L] [Group G] [MulSemiringAction G L] [IsIsometricSMul G L]

/-- An isometric action fixes the norm, so the decomposition group of the norm is everything. -/
@[simp]
theorem stabilizer_toAbsoluteValue : stabilizer G (toAbsoluteValue L) = ⊤ := by
  refine eq_top_iff.mpr fun σ _ ↦ ?_
  rw [AbsoluteValue.mem_stabilizer_iff_forall_apply_smul_eq]
  simp

/-- The inertia group of the norm of `L` under an isometric action is normal. -/
instance normal_inertia_toAbsoluteValue : ((toAbsoluteValue L).inertia G).Normal := by
  simp_rw [Subgroup.normal_iff_map_conj_eq, ← AbsoluteValue.inertia_smul]
  intro g
  rw [mem_stabilizer_iff.mp (stabilizer_toAbsoluteValue (G := G) (L := L) ▸ Subgroup.mem_top g)]

/-- **Inertia of a nonarchimedean norm.** Under an isometric action on a nonarchimedean normed
field, the inertia group of the norm consists of the elements `σ` with `‖σ • x - x‖ < 1` whenever
`‖x‖ ≤ 1`. -/
@[simp]
theorem mem_inertia_toAbsoluteValue_iff [IsUltrametricDist L] {σ : G} :
    σ ∈ (toAbsoluteValue L).inertia G ↔ ∀ x : L, ‖x‖ ≤ 1 → ‖σ • x - x‖ < 1 := by
  simp [AbsoluteValue.mem_inertia_iff_of_isNonarchimedean (isNonarchimedean_toAbsoluteValue L)]

/-- The inertia group of the norm is closed when the stabilizers of the points are open, for
instance for the Krull topology (`NormedField.isClosed_inertia_toAbsoluteValue_algEquiv`). -/
theorem isClosed_inertia_toAbsoluteValue [TopologicalSpace G] [ContinuousMul G]
    (hG : ∀ x : L, IsOpen (stabilizer G x : Set G)) :
    IsClosed ((toAbsoluteValue L).inertia G : Set G) := by
  by_cases hna : IsNonarchimedean (toAbsoluteValue L)
  · have : IsUltrametricDist L :=
      .isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ by simpa using hna x y
    have h : ((toAbsoluteValue L).inertia G : Set G) =
        ⋂ x ∈ {x : L | ‖x‖ ≤ 1}, {σ : G | ‖σ • x - x‖ < 1} := by
      ext σ
      simp [mem_inertia_toAbsoluteValue_iff]
    rw [h]
    refine isClosed_biInter fun x _ ↦ ?_
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    -- the complement is a union of left cosets of the stabilizer of `x`
    refine fun σ hσ ↦ ⟨σ • (stabilizer G x : Set G), ?_, (hG x).smul σ, 1, one_mem _, mul_one σ⟩
    rintro _ ⟨τ, hτ, rfl⟩
    simpa [mul_smul, mem_stabilizer_iff.mp hτ] using hσ
  · rw [AbsoluteValue.inertia_eq_stabilizer hna, stabilizer_toAbsoluteValue]
    exact isClosed_univ

section ValuationSubring

variable [IsUltrametricDist L] {A : ValuationSubring L}

omit [Group G] [MulSemiringAction G L] [IsIsometricSMul G L] in
private theorem eq_valuationSubring_toAbsoluteValue (hA : ∀ x : L, x ∈ A ↔ ‖x‖ ≤ 1) :
    A = (toAbsoluteValue L).valuationSubring (isNonarchimedean_toAbsoluteValue L) := by
  ext x
  simp [hA]

/-- Under an isometric action, the decomposition group of the closed unit ball is everything. -/
theorem decompositionGroup_eq_top (hA : ∀ x : L, x ∈ A ↔ ‖x‖ ≤ 1) :
    A.decompositionGroup G = ⊤ := by
  refine eq_top_iff.mpr fun σ _ ↦ ?_
  rw [ValuationSubring.mem_decompositionGroup_iff, eq_valuationSubring_toAbsoluteValue hA]
  exact mem_stabilizer_iff.mp <| AbsoluteValue.stabilizer_le_stabilizer_valuationSubring _ <|
    stabilizer_toAbsoluteValue (G := G) (L := L) ▸ Subgroup.mem_top σ

/-- Under an isometric action, the inertia group of the norm is the inertia group of the closed
unit ball `A`, as a valuation subring of `L`. -/
theorem inertia_toAbsoluteValue_eq_inertiaGroup (hA : ∀ x : L, x ∈ A ↔ ‖x‖ ≤ 1) :
    (toAbsoluteValue L).inertia G = A.inertiaGroup G := by
  ext σ
  rw [mem_inertia_toAbsoluteValue_iff, ValuationSubring.mem_inertiaGroup_iff,
    ValuationSubring.isFrob_iff, decompositionGroup_eq_top hA,
    eq_valuationSubring_toAbsoluteValue hA,
    AbsoluteValue.forall_mem_valuationSubring_smul_sub_pow_mem_nonunits_iff]
  simp

end ValuationSubring

section SimpleRoot

variable [IsUltrametricDist L]

omit [IsIsometricSMul G L] in
/-- **Inertia fixes simple roots modulo the maximal ideal.** Let `σ` be in the inertia group of
the norm, and let `f` be a polynomial fixed by `σ` whose coefficients have norm at most `1`. If
`x` is a root of `f` with `‖x‖ ≤ 1` at which the derivative of `f` has norm `1`, then `σ` fixes
`x`. -/
theorem smul_eq_self_of_mem_inertia_toAbsoluteValue {σ : G}
    (hσ : σ ∈ (toAbsoluteValue L).inertia G) {f : L[X]} (hfσ : σ • f = f)
    (hf : ∀ n, ‖f.coeff n‖ ≤ 1) {x : L} (hx : ‖x‖ ≤ 1) (hfx : f.eval x = 0)
    (hdf : ‖f.derivative.eval x‖ = 1) : σ • x = x := by
  let A := (toAbsoluteValue L).valuationSubring (isNonarchimedean_toAbsoluteValue L)
  obtain ⟨fA, rfl⟩ := (mem_lifts f).mp <| (lifts_iff_coeff_lifts (f := A.subtype) f).mpr
    fun n ↦ ⟨⟨f.coeff n, by simpa [A] using hf n⟩, rfl⟩
  -- evaluation commutes with the inclusion of the closed unit ball
  have heval (q : A[X]) (c : A) : ((q.eval c : A) : L) = (q.map A.subtype).eval (c : L) :=
    (eval_map_apply (p := q) (f := A.subtype) c).symm
  have hσx : ‖σ • x - x‖ < 1 := by
    simpa using ((AbsoluteValue.mem_inertia_iff_of_isNonarchimedean
      (isNonarchimedean_toAbsoluteValue L)).mp hσ).2 x (by simpa using hx)
  let a : A := ⟨x, by simpa [A] using hx⟩
  let b : A := ⟨σ • x, by
    simpa [A] using (IsUltrametricDist.norm_add_le_max (σ • x - x) x).trans (max_le hσx.le hx)⟩
  have hba : b - a ∈ Ring.jacobson A := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal,
      AbsoluteValue.mem_maximalIdeal_valuationSubring_iff]
    simpa [a, b] using hσx
  have hu : IsUnit (fA.derivative.eval a) := by
    rw [AbsoluteValue.isUnit_valuationSubring_iff]
    simpa [heval, derivative_map, a] using hdf
  have hfb : (fA.map A.subtype).eval (σ • x) = 0 := by
    rw [← hfσ, smul_eval_smul, hfx, smul_zero]
  have hb := (fA.eval_sub_eval_mem_iff_sub_mem (K := ⊥) hba hu).mp <| by
    rw [Ideal.mem_bot, sub_eq_zero]
    exact Subtype.ext <| by simp only [heval, a, b, hfb, hfx]
  simpa [a, b, sub_eq_zero] using congrArg Subtype.val (Ideal.mem_bot.mp hb)

omit [IsIsometricSMul G L] in
/-- **Inertia fixes roots of unity of order prime to the residue characteristic.** If `‖N‖ = 1`
in `L`, every element of the inertia group of the norm fixes every `N`-th root of unity. -/
theorem smul_eq_self_of_mem_inertia_toAbsoluteValue_of_pow_eq_one {σ : G}
    (hσ : σ ∈ (toAbsoluteValue L).inertia G) {N : ℕ} (hN : ‖(N : L)‖ = 1) {ζ : L}
    (hζ : ζ ^ N = 1) : σ • ζ = ζ := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have hζ1 : ‖ζ‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hN0, ← norm_pow, hζ, norm_one]
  refine smul_eq_self_of_mem_inertia_toAbsoluteValue hσ (f := X ^ N - 1) ?_ (fun n ↦ ?_) hζ1.le
    (by simp [hζ]) (by simp [derivative_X_pow, hN, hζ1])
  · rw [smul_sub, smul_pow', smul_X, smul_one]
  · rw [coeff_sub, coeff_X_pow, coeff_one]
    split_ifs <;> simp

end SimpleRoot

end Group

section AlgEquiv

variable (K : Type*) {L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]

/-- For an algebraic extension `L` of a complete nonarchimedean field `K`, the inertia group of
the norm in `Gal(L/K)` is closed for the Krull topology. -/
theorem isClosed_inertia_toAbsoluteValue_algEquiv :
    IsClosed ((toAbsoluteValue L).inertia (L ≃ₐ[K] L) : Set (L ≃ₐ[K] L)) :=
  isClosed_inertia_toAbsoluteValue stabilizer_isOpen_of_isIntegral

variable {A : ValuationSubring L}

/-- Over a complete nonarchimedean field `K`, every `K`-automorphism of the algebraic extension `L`
preserves the closed unit ball: Mathlib's decomposition subgroup of the unit ball is everything. -/
theorem decompositionSubgroup_eq_top (hA : ∀ x : L, x ∈ A ↔ ‖x‖ ≤ 1) :
    A.decompositionSubgroup K = ⊤ := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  refine eq_top_iff.mpr fun σ _ ↦ ?_
  have hσ : σ ∈ A.decompositionGroup (L ≃ₐ[K] L) :=
    decompositionGroup_eq_top (G := L ≃ₐ[K] L) hA ▸ Subgroup.mem_top σ
  exact mem_stabilizer_iff.mpr ((A.mem_decompositionGroup_iff _).mp hσ)

/-- **Inertia is the kernel of the residue action.** Over a complete nonarchimedean field `K`, the
inertia group of the norm in `Gal(L/K)` is the image of Mathlib's inertia subgroup of the closed
unit ball `A`, the kernel of the action of its decomposition subgroup on the residue field of `A`
(`NormedField.decompositionSubgroup_eq_top`). -/
theorem inertia_toAbsoluteValue_eq_map_inertiaSubgroup (hA : ∀ x : L, x ∈ A ↔ ‖x‖ ≤ 1) :
    (toAbsoluteValue L).inertia (L ≃ₐ[K] L) =
      (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  rw [inertia_toAbsoluteValue_eq_inertiaGroup hA,
    ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup]

/-- Over a complete nonarchimedean field `K`, the inertia group of the norm in `Gal(L/K)` is the
image of the zeroth lower ramification group of the action of the decomposition subgroup, which is
everything (`NormedField.decompositionSubgroup_eq_top`), on the closed unit ball `A`. -/
theorem inertia_toAbsoluteValue_eq_map_ramificationGroup_zero
    (hA : ∀ x : L, x ∈ A ↔ ‖x‖ ≤ 1) :
    (toAbsoluteValue L).inertia (L ≃ₐ[K] L) =
      (TauCeti.IsLocalRing.ramificationGroup (A.decompositionSubgroup K) A 0).map
        (A.decompositionSubgroup K).subtype := by
  rw [TauCeti.IsLocalRing.ramificationGroup_zero_eq_inertiaSubgroup,
    inertia_toAbsoluteValue_eq_map_inertiaSubgroup K hA]

omit [CompleteSpace K] [Algebra.IsAlgebraic K L] in
/-- **Inertia fixes unramified generators.** For a nonarchimedean field `K`, an element of the
inertia group of the norm in `Gal(L/K)` fixes every root `x` with `‖x‖ ≤ 1` of a
polynomial `f` over `K` with coefficients of norm at most `1` whose derivative has norm `1` at
`x`. -/
theorem algEquiv_apply_eq_self_of_mem_inertia_toAbsoluteValue {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ (toAbsoluteValue L).inertia (L ≃ₐ[K] L)) {f : K[X]} (hf : ∀ n, ‖f.coeff n‖ ≤ 1)
    {x : L} (hx : ‖x‖ ≤ 1) (hfx : aeval x f = 0) (hdf : ‖aeval x (derivative f)‖ = 1) :
    σ x = x := by
  have : IsUltrametricDist L := .of_normedAlgebra K
  refine smul_eq_self_of_mem_inertia_toAbsoluteValue hσ (f := f.map (algebraMap K L)) ?_
    (fun n ↦ by simpa using hf n) hx (by simpa [eval_map_algebraMap] using hfx)
    (by simpa [derivative_map, eval_map_algebraMap] using hdf)
  rw [smul_eq_map, map_map]
  congr 1
  ext c
  exact σ.commutes c

end AlgEquiv

end NormedField
