/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.GradedAction.ChevalleyTwist
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TensorProduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QuasiRMatrix.Bar
import TauCeti.Algebra.TensorProduct.External.Basic
import TauCeti.RingTheory.MvPowerSeries.Semiconj
import TauCeti.RingTheory.MvPowerSeries.SumSMul

/-!
# The action of the quasi-R-matrix on tensor products of modules

Let `U = QuantizedEnvelopingAlgebra D q` over a field, with `q ≠ 0` and no `qᵢ² = 1`. Lusztig's
quasi-R-matrix `Θ^L = ∑_ν Θ^L_ν` and its inverse `Θ = ∑_ν Θ_ν` are infinite sums with components in
`U⁻_(-ν) ⊗ U⁺_ν`. Let `M` and `N` be `U`-modules such that each vector of `M ⊗ N` is killed by
`U⁻_(-ν) ⊗ U⁺_ν` for all but finitely many `ν`. This holds if the positive half acts locally
finitely on `N`, for instance for `N` in `O_int` and finitely many simple roots. It also holds if
the negative half acts locally finitely on `M`, for instance if `M` is the Chevalley twist of such
a module. Then both sums act on `M ⊗ N`. This file defines the two operators, and proves that they
are inverse to each other and that they intertwine two coproducts of `U`. No weight decomposition
of `M` or `N` is used.

Local finiteness for the negative half on `M` is local finiteness for the positive half on the
Chevalley twist of `M`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsQuasiRFinite`: the finiteness condition on `M ⊗ N`.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiROperator`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiROperator`: the operators `Θ^L` and `Θ` on `M ⊗ N`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsQuasiRFinite.of_tmul`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsQuasiRFinite.of_positive`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsQuasiRFinite.of_negative`: criteria for finiteness.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiROperator_quasiROperator`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiROperator_lusztigQuasiROperator`: `Θ^L Θ = 1` and
  `Θ Θ^L = 1` as operators.
* `TauCeti.QuantizedEnvelopingAlgebra.tensorAction_lusztigQuasiROperator`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiROperator_tensorAction`: `Δ(u) Θ^L = Θ^L Δ'(u)` and
  `Θ Δ(u) = Δ'(u) Θ` as operators, where `Δ' = (ψ ⊗ ψ) Δ ψ` for Lusztig's bar involution `ψ`. The
  versions for the generators need no bar involution.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiROperator_tmul_of_e_smul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiROperator_tmul_of_f_smul_eq_zero`:
  `Θ^L (m ⊗ n) = m ⊗ n` if every `Eᵢ` kills `n`, or if every `Fᵢ` kills `m`; likewise for `Θ`.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiROperator_tmul_of_e_smul_e_smul_eq_zero`: the
  formula `Θ^L (m ⊗ n) = m ⊗ n - (qᵢ - qᵢ⁻¹) Fᵢ m ⊗ Eᵢ n` if `Eⱼ n = 0` for `j ≠ i` and
  `Eⱼ Eᵢ n = 0` for all `j`. These conditions are sufficient for the terms of degree other than `0`
  and `αᵢ` to vanish. In rank one they hold on two-dimensional simple modules.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiROperator_tmul_of_f_smul_f_smul_eq_zero`: the same
  formula if `Fⱼ m = 0` for `j ≠ i` and `Fⱼ Fᵢ m = 0` for all `j`.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiROperator_tmul_sub_mem`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiROperator_tmul_sub_mem`: `Θ^L (m ⊗ n) - m ⊗ n` and
  `Θ (m ⊗ n) - m ⊗ n` lie in each subspace that contains the `x⁻ m ⊗ y⁺ n` for `x` and `y` of the
  same nonzero degree.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §4.1 and §24.1.
* H. Bao and W. Wang, *Canonical bases in tensor products revisited*, Amer. J. Math. 138 (2016),
  §2.
-/

public section

open Finset TensorProduct TauCeti.BialgebraModule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "ℋ" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

/-! ### The finiteness condition -/

variable (D q M N) in
/-- Each vector of `M ⊗ N` is killed by `U⁻_(-ν) ⊗ U⁺_ν` for all but finitely many `ν`. -/
def IsQuasiRFinite : Prop :=
  ∀ x : M ⊗[K] N, {ν | ∃ t ∈ tensorHalfPiece D q ν, tensorPairAction K M N t x ≠ 0}.Finite

/-- The defining property of `IsQuasiRFinite`. -/
theorem isQuasiRFinite_iff : IsQuasiRFinite D q M N ↔
    ∀ x : M ⊗[K] N, {ν | ∃ t ∈ tensorHalfPiece D q ν, tensorPairAction K M N t x ≠ 0}.Finite :=
  Iff.rfl

/-- An element of `U⁻_(-ν) ⊗ U⁺_ν` maps `m ⊗ n` into a subspace if the products `x⁻ ⊗ y⁺` do. -/
private theorem tensorPairAction_tmul_mem {ν : ι →₀ ℕ} {m : M} {n : N} {P : Submodule K (M ⊗[K] N)}
    (h : ∀ x ∈ ℋ ν, ∀ y ∈ ℋ ν, (negativeHalf D q x • m) ⊗ₜ[K] (positiveHalf D q y • n) ∈ P)
    {t : U ⊗[K] U} (ht : t ∈ tensorHalfPiece D q ν) :
    tensorPairAction K M N t (m ⊗ₜ n) ∈ P := by
  have hle : tensorHalfPiece D q ν ≤
      P.comap ((tensorPairAction K M N (A := U) (B := U)).toLinearMap.flip (m ⊗ₜ n)) := by
    rw [tensorHalfPiece_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
      tensorPairAction_tmul]
    exact h x hx y hy
  exact hle ht

/-- An element of `U⁻_(-ν) ⊗ U⁺_ν` kills `m ⊗ n` if the products `x⁻ ⊗ y⁺` do. -/
private theorem tensorPairAction_tmul_eq_zero {ν : ι →₀ ℕ} {m : M} {n : N}
    (h : ∀ x ∈ ℋ ν, ∀ y ∈ ℋ ν, (negativeHalf D q x • m) ⊗ₜ[K] (positiveHalf D q y • n) = 0)
    {t : U ⊗[K] U} (ht : t ∈ tensorHalfPiece D q ν) :
    tensorPairAction K M N t (m ⊗ₜ n) = 0 :=
  (Submodule.mem_bot K).1 <| tensorPairAction_tmul_mem
    (fun x hx y hy => (Submodule.mem_bot K).2 (h x hx y hy)) ht

/-- The finiteness condition holds if for all `m` and `n` there are only finitely many degrees `ν`
in which some `x⁻ m ⊗ y⁺ n` with `x` and `y` of degree `ν` is nonzero. -/
theorem IsQuasiRFinite.of_tmul (h : ∀ (m : M) (n : N), {ν | ∃ x ∈ ℋ ν, ∃ y ∈ ℋ ν,
      (negativeHalf D q x • m) ⊗ₜ[K] (positiveHalf D q y • n) ≠ 0}.Finite) :
    IsQuasiRFinite D q M N := by
  intro x
  induction x with
  | tmul m n =>
    refine (h m n).subset fun ν ⟨t, ht, hne⟩ => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hc
    exact hne (tensorPairAction_tmul_eq_zero hc ht)
  | add x y hx hy =>
    refine (hx.union hy).subset fun ν ⟨t, ht, hne⟩ => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at hc
    exact hne (by rw [map_add, hc.1 t ht, hc.2 t ht, add_zero])

/-- The finiteness condition holds if the positive half acts locally finitely on `N`. -/
theorem IsQuasiRFinite.of_positive (h : IsPositiveLocallyFinite D q N) :
    IsQuasiRFinite D q M N :=
  .of_tmul fun _ n => (isPositiveLocallyFinite_iff.mp h n).subset
    fun _ ⟨_, _, y, hy, hne⟩ => ⟨y, hy, fun h0 => hne (by rw [h0, TensorProduct.tmul_zero])⟩

/-- The finiteness condition holds if the negative half acts locally finitely on `M`, that is, if
the positive half acts locally finitely on the Chevalley twist of `M`. -/
theorem IsQuasiRFinite.of_negative (h : IsPositiveLocallyFinite D q (ChevalleyTwist D q M)) :
    IsQuasiRFinite D q M N :=
  .of_tmul fun m _ => (isPositiveLocallyFinite_chevalleyTwist_iff.mp h m).subset
    fun _ ⟨x, hx, _, _, hne⟩ => ⟨x, hx, fun h0 => hne (by rw [h0, TensorProduct.zero_tmul])⟩

/-- The finiteness condition holds for `M` twisted by the Chevalley involution and any `N` if the
positive half acts locally finitely on `M`. -/
theorem IsQuasiRFinite.chevalleyTwist_of_positive (h : IsPositiveLocallyFinite D q M) :
    IsQuasiRFinite D q (ChevalleyTwist D q M) N :=
  .of_negative (h.of_surjective (chevalleyTwistTwistEquiv M).toLinearMap
    (chevalleyTwistTwistEquiv M).surjective)

/-! ### The action of a family of components -/

section Family

-- `U ⊗ U` acts on `M ⊗ N` through `tensorPairAction`.
open scoped TauCeti.Algebra.TensorProduct.External

variable (h : IsQuasiRFinite D q M N)
  {Z W : MvPowerSeries ι (QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D q)}
  (hZ : ∀ ν, MvPowerSeries.coeff ν Z ∈ tensorHalfPiece D q ν)
  (hW : ∀ ν, MvPowerSeries.coeff ν W ∈ tensorHalfPiece D q ν)

/-- The operator `∑_ν Z_ν` on `M ⊗ N`, for a family with generating series `Z`. -/
private noncomputable def familyOperator : M ⊗[K] N →ₗ[K] M ⊗[K] N where
  toFun x := Z.sumSMul x
  map_add' x y := MvPowerSeries.sumSMul_add (MvPowerSeries.finite_smul_ne_zero_of_mem hZ (h x))
    (MvPowerSeries.finite_smul_ne_zero_of_mem hZ (h y))
  map_smul' c x := by
    rw [MvPowerSeries.sumSMul_def, MvPowerSeries.sumSMul_def, RingHom.id_apply,
      smul_finsum' c (MvPowerSeries.finite_smul_ne_zero_of_mem hZ (h x))]
    exact finsum_congr fun ν => smul_comm _ c x

private theorem familyOperator_apply (x : M ⊗[K] N) :
    familyOperator h hZ x = Z.sumSMul x := rfl

private theorem familyOperator_eq_finsum (x : M ⊗[K] N) :
    familyOperator h hZ x = ∑ᶠ ν, tensorPairAction K M N (MvPowerSeries.coeff ν Z) x :=
  MvPowerSeries.sumSMul_def Z x

/-- If `Z W = 1`, then the operator of `W` followed by that of `Z` is the identity. -/
private theorem familyOperator_familyOperator (hZW : Z * W = 1) (x : M ⊗[K] N) :
    familyOperator h hZ (familyOperator h hW x) = x := by
  rw [familyOperator_apply, familyOperator_apply,
    ← MvPowerSeries.mul_sumSMul_of_graded hZ hW (h x), hZW, MvPowerSeries.one_sumSMul]

/-- If `a Z_(ν + αᵢ) + b' Z_ν = Z_(ν + αᵢ) a + Z_ν b` for all `ν`, and `a` commutes with `Z_ν` when
`αᵢ` does not occur in `ν`, then `(a + b') Z = Z (a + b)` as operators. -/
private theorem tensorPairAction_add_familyOperator {a b b' : U ⊗[K] U} (i : ι)
    (h0 : ∀ ν, ν i = 0 → Commute a (MvPowerSeries.coeff ν Z))
    (h1 : ∀ ν, a * MvPowerSeries.coeff (ν + Finsupp.single i 1) Z + b' * MvPowerSeries.coeff ν Z =
      MvPowerSeries.coeff (ν + Finsupp.single i 1) Z * a + MvPowerSeries.coeff ν Z * b)
    (x : M ⊗[K] N) :
    tensorPairAction K M N (a + b') (familyOperator h hZ x) =
      familyOperator h hZ (tensorPairAction K M N (a + b) x) :=
  (MvPowerSeries.sumSMul_add_smul_of_semiconjBy
    ((MvPowerSeries.semiconjBy_C_add_monomial_iff Z a b b' i).2 ⟨h0, fun ν => (h1 ν).symm⟩)
    (MvPowerSeries.finite_smul_ne_zero_of_mem hZ (h x))
    (MvPowerSeries.finite_smul_ne_zero_of_mem hZ (h (a • x)))).symm

/-- An element that commutes with all `Z_ν` commutes with the operator of `Z`. -/
private theorem tensorPairAction_familyOperator_of_commute {c : U ⊗[K] U}
    (hc : ∀ ν, Commute c (MvPowerSeries.coeff ν Z)) (x : M ⊗[K] N) :
    tensorPairAction K M N c (familyOperator h hZ x) =
      familyOperator h hZ (tensorPairAction K M N c x) := by
  have hZc : MvPowerSeries.C c * Z = Z * MvPowerSeries.C c := by
    ext1 ν
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_mul_C, (hc ν).eq]
  exact (MvPowerSeries.C_mul_sumSMul c
    (MvPowerSeries.finite_smul_ne_zero_of_mem hZ (h x))).symm.trans
      ((congrArg (·.sumSMul x) hZc).trans (MvPowerSeries.mul_C_sumSMul Z c x))

/-- If `Z_0 = 1`, and the products `x⁻ ⊗ y⁺` of nonzero degree map `m ⊗ n` into a subspace, then
`Z (m ⊗ n) - m ⊗ n` lies in this subspace. -/
private theorem familyOperator_tmul_sub_mem (h0 : MvPowerSeries.coeff 0 Z = 1) {m : M} {n : N}
    {P : Submodule K (M ⊗[K] N)} (hP : ∀ ν ≠ 0, ∀ x ∈ ℋ ν, ∀ y ∈ ℋ ν,
      (negativeHalf D q x • m) ⊗ₜ[K] (positiveHalf D q y • n) ∈ P) :
    familyOperator h hZ (m ⊗ₜ n) - m ⊗ₜ n ∈ P := by
  rw [familyOperator_eq_finsum, ← add_finsum_cond_ne 0 ((h (m ⊗ₜ n)).subset fun ν hν =>
      ⟨_, hZ ν, hν⟩), h0, map_one, one_apply_eq_self, add_sub_cancel_left]
  exact finsum_induction (· ∈ P) (zero_mem _) (fun _ _ => add_mem) fun ν =>
    finsum_induction (· ∈ P) (zero_mem _) (fun _ _ => add_mem) fun hν =>
      tensorPairAction_tmul_mem (hP ν hν) (hZ ν)

/-- If `Z_0 = 1`, and the products `x⁻ ⊗ y⁺` of nonzero degree kill `m ⊗ n`, then
`Z (m ⊗ n) = m ⊗ n`. -/
private theorem familyOperator_tmul_eq_self (h0 : MvPowerSeries.coeff 0 Z = 1) {m : M} {n : N}
    (hmn : ∀ ν ≠ 0, ∀ x ∈ ℋ ν, ∀ y ∈ ℋ ν,
      (negativeHalf D q x • m) ⊗ₜ[K] (positiveHalf D q y • n) = 0) :
    familyOperator h hZ (m ⊗ₜ n) = m ⊗ₜ n :=
  sub_eq_zero.1 <| (Submodule.mem_bot K).1 <| familyOperator_tmul_sub_mem h hZ h0
    fun ν hν x hx y hy => (Submodule.mem_bot K).2 (hmn ν hν x hx y hy)

/-- If `Z_0 = 1`, and the products `x⁻ ⊗ y⁺` of degree other than `0` and `αᵢ` kill `m ⊗ n`, then
`Z (m ⊗ n) = m ⊗ n + Z_(αᵢ) (m ⊗ n)`. -/
private theorem familyOperator_tmul_eq_add (h0 : MvPowerSeries.coeff 0 Z = 1) {m : M} {n : N}
    (i : ι)
    (hmn : ∀ ν ≠ 0, ν ≠ Finsupp.single i 1 → ∀ x ∈ ℋ ν, ∀ y ∈ ℋ ν,
      (negativeHalf D q x • m) ⊗ₜ[K] (positiveHalf D q y • n) = 0) :
    familyOperator h hZ (m ⊗ₜ n) =
      m ⊗ₜ n +
        tensorPairAction K M N (MvPowerSeries.coeff (Finsupp.single i 1) Z) (m ⊗ₜ n) := by
  rw [familyOperator_eq_finsum, finsum_eq_sum_of_support_subset (s := {0, Finsupp.single i 1}) _
    fun ν hν => ?_, sum_pair (Finsupp.single_ne_zero.2 one_ne_zero).symm, h0, map_one,
    one_apply_eq_self]
  by_contra hc
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  exact hν (tensorPairAction_tmul_eq_zero (hmn ν hc.1 hc.2) (hZ ν))

end Family

/-! ### The operators `Θ^L` and `Θ` -/

variable (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1) (h : IsQuasiRFinite D q M N)

/-- The generating series of the `Θ^L_ν`. -/
private noncomputable def lusztigSeries :
    MvPowerSeries ι (QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D q) :=
  lusztigQuasiRComponent hq hq2

/-- The generating series of the `Θ_ν`. -/
private noncomputable def quasiRSeries :
    MvPowerSeries ι (QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D q) :=
  quasiRComponent hq hq2

private theorem coeff_lusztigSeries (ν : ι →₀ ℕ) :
    MvPowerSeries.coeff ν (lusztigSeries hq hq2) = lusztigQuasiRComponent hq hq2 ν := rfl

private theorem coeff_quasiRSeries (ν : ι →₀ ℕ) :
    MvPowerSeries.coeff ν (quasiRSeries hq hq2) = quasiRComponent hq hq2 ν := rfl

/-- The operator `Θ^L = ∑_ν Θ^L_ν` on `M ⊗ N`, for Lusztig's quasi-R-matrix. -/
noncomputable def lusztigQuasiROperator : M ⊗[K] N →ₗ[K] M ⊗[K] N :=
  familyOperator (Z := lusztigSeries hq hq2) h (lusztigQuasiRComponent_mem_tensorHalfPiece hq hq2)

/-- The operator `Θ = ∑_ν Θ_ν` on `M ⊗ N`, for the inverse of Lusztig's quasi-R-matrix. -/
noncomputable def quasiROperator : M ⊗[K] N →ₗ[K] M ⊗[K] N :=
  familyOperator (Z := quasiRSeries hq hq2) h (quasiRComponent_mem_tensorHalfPiece hq hq2)

/-- `Θ^L x = ∑_ν Θ^L_ν x`, a finite sum. -/
theorem lusztigQuasiROperator_apply (x : M ⊗[K] N) : lusztigQuasiROperator hq hq2 h x =
    ∑ᶠ ν, tensorPairAction K M N (lusztigQuasiRComponent hq hq2 ν) x :=
  familyOperator_eq_finsum h _ x

/-- `Θ x = ∑_ν Θ_ν x`, a finite sum. -/
theorem quasiROperator_apply (x : M ⊗[K] N) : quasiROperator hq hq2 h x =
    ∑ᶠ ν, tensorPairAction K M N (quasiRComponent hq hq2 ν) x :=
  familyOperator_eq_finsum h _ x

/-- **`Θ^L Θ = 1`** on `M ⊗ N`. -/
@[simp]
theorem lusztigQuasiROperator_quasiROperator (x : M ⊗[K] N) :
    lusztigQuasiROperator hq hq2 h (quasiROperator hq hq2 h x) = x := by
  refine familyOperator_familyOperator h _ _ ?_ x
  ext1 ν
  simp only [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one, coeff_lusztigSeries,
    coeff_quasiRSeries, sum_lusztigQuasiRComponent_mul_quasiRComponent]

/-- **`Θ Θ^L = 1`** on `M ⊗ N`. -/
@[simp]
theorem quasiROperator_lusztigQuasiROperator (x : M ⊗[K] N) :
    quasiROperator hq hq2 h (lusztigQuasiROperator hq hq2 h x) = x := by
  refine familyOperator_familyOperator h _ _ ?_ x
  ext1 ν
  simp only [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one, coeff_lusztigSeries,
    coeff_quasiRSeries, sum_quasiRComponent_mul_lusztigQuasiRComponent]

/-! ### Values on pure tensors -/

/-- `Θ^L (m ⊗ n) = m ⊗ n` if `Eᵢ n = 0` for all `i`. -/
theorem lusztigQuasiROperator_tmul_of_e_smul_eq_zero (m : M) {n : N}
    (hn : ∀ i, e D q i • n = 0) : lusztigQuasiROperator hq hq2 h (m ⊗ₜ n) = m ⊗ₜ n :=
  familyOperator_tmul_eq_self h _ (lusztigQuasiRComponent_zero hq hq2) fun ν hν x _ y hy => by
    rw [positiveHalf_smul_of_forall_e_smul_eq_zero hn, halfAugmentation_eq_zero_of_mem _ _ hν hy,
      zero_smul, TensorProduct.tmul_zero]

/-- `Θ (m ⊗ n) = m ⊗ n` if `Eᵢ n = 0` for all `i`. -/
theorem quasiROperator_tmul_of_e_smul_eq_zero (m : M) {n : N}
    (hn : ∀ i, e D q i • n = 0) : quasiROperator hq hq2 h (m ⊗ₜ n) = m ⊗ₜ n := by
  conv_lhs => rw [← lusztigQuasiROperator_tmul_of_e_smul_eq_zero hq hq2 h m hn]
  exact quasiROperator_lusztigQuasiROperator hq hq2 h _

/-- `Θ^L (m ⊗ n) = m ⊗ n` if `Fᵢ m = 0` for all `i`. -/
theorem lusztigQuasiROperator_tmul_of_f_smul_eq_zero {m : M} (n : N)
    (hm : ∀ i, f D q i • m = 0) : lusztigQuasiROperator hq hq2 h (m ⊗ₜ n) = m ⊗ₜ n :=
  familyOperator_tmul_eq_self h _ (lusztigQuasiRComponent_zero hq hq2) fun ν hν x hx y _ => by
    rw [negativeHalf_smul_of_forall_f_smul_eq_zero hm, halfAugmentation_eq_zero_of_mem _ _ hν hx,
      zero_smul, TensorProduct.zero_tmul]

/-- `Θ (m ⊗ n) = m ⊗ n` if `Fᵢ m = 0` for all `i`. -/
theorem quasiROperator_tmul_of_f_smul_eq_zero {m : M} (n : N)
    (hm : ∀ i, f D q i • m = 0) : quasiROperator hq hq2 h (m ⊗ₜ n) = m ⊗ₜ n := by
  conv_lhs => rw [← lusztigQuasiROperator_tmul_of_f_smul_eq_zero hq hq2 h n hm]
  exact quasiROperator_lusztigQuasiROperator hq hq2 h _

/-- `Θ^L (m ⊗ n) = m ⊗ n - (qᵢ - qᵢ⁻¹) Fᵢ m ⊗ Eᵢ n` if `Eⱼ n = 0` for `j ≠ i` and `Eⱼ Eᵢ n = 0` for
all `j`. -/
theorem lusztigQuasiROperator_tmul_of_e_smul_e_smul_eq_zero (m : M) {n : N} {i : ι}
    (h1 : ∀ j ≠ i, e D q j • n = 0) (h2 : ∀ j, e D q j • e D q i • n = 0) :
    lusztigQuasiROperator hq hq2 h (m ⊗ₜ n) = m ⊗ₜ n -
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹) • ((f D q i • m) ⊗ₜ (e D q i • n)) := by
  refine (familyOperator_tmul_eq_add (Z := lusztigSeries hq hq2) h _
    (lusztigQuasiRComponent_zero hq hq2) i
    fun ν hν hν' x _ y hy => ?_).trans ?_
  · rw [positiveHalf_smul_eq_zero_of_e_smul_e_smul_eq_zero h1 h2 hν hν' hy,
      TensorProduct.tmul_zero]
  · rw [coeff_lusztigSeries, lusztigQuasiRComponent_single, map_smul, LinearMap.smul_apply,
      tensorPairAction_tmul, neg_smul, ← sub_eq_add_neg]

/-- `Θ^L (m ⊗ n) = m ⊗ n - (qᵢ - qᵢ⁻¹) Fᵢ m ⊗ Eᵢ n` if `Fⱼ m = 0` for `j ≠ i` and `Fⱼ Fᵢ m = 0` for
all `j`. -/
theorem lusztigQuasiROperator_tmul_of_f_smul_f_smul_eq_zero {m : M} (n : N) {i : ι}
    (h1 : ∀ j ≠ i, f D q j • m = 0) (h2 : ∀ j, f D q j • f D q i • m = 0) :
    lusztigQuasiROperator hq hq2 h (m ⊗ₜ n) = m ⊗ₜ n -
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹) • ((f D q i • m) ⊗ₜ (e D q i • n)) := by
  refine (familyOperator_tmul_eq_add (Z := lusztigSeries hq hq2) h _
    (lusztigQuasiRComponent_zero hq hq2) i
    fun ν hν hν' x hx y _ => ?_).trans ?_
  · rw [negativeHalf_smul_eq_zero_of_f_smul_f_smul_eq_zero h1 h2 hν hν' hx,
      TensorProduct.zero_tmul]
  · rw [coeff_lusztigSeries, lusztigQuasiRComponent_single, map_smul, LinearMap.smul_apply,
      tensorPairAction_tmul, neg_smul, ← sub_eq_add_neg]

/-- **Triangularity.** The vector `Θ^L (m ⊗ n) - m ⊗ n` lies in each subspace `W` that contains
`x⁻ m ⊗ y⁺ n` for all `x` and `y` of the same nonzero degree. -/
theorem lusztigQuasiROperator_tmul_sub_mem {m : M} {n : N} {W : Submodule K (M ⊗[K] N)}
    (hW : ∀ ν ≠ 0, ∀ x ∈ ℋ ν, ∀ y ∈ ℋ ν,
      (negativeHalf D q x • m) ⊗ₜ[K] (positiveHalf D q y • n) ∈ W) :
    lusztigQuasiROperator hq hq2 h (m ⊗ₜ n) - m ⊗ₜ n ∈ W :=
  familyOperator_tmul_sub_mem h _ (lusztigQuasiRComponent_zero hq hq2) hW

/-- **Triangularity.** The vector `Θ (m ⊗ n) - m ⊗ n` lies in each subspace `W` that contains
`x⁻ m ⊗ y⁺ n` for all `x` and `y` of the same nonzero degree. -/
theorem quasiROperator_tmul_sub_mem {m : M} {n : N} {W : Submodule K (M ⊗[K] N)}
    (hW : ∀ ν ≠ 0, ∀ x ∈ ℋ ν, ∀ y ∈ ℋ ν,
      (negativeHalf D q x • m) ⊗ₜ[K] (positiveHalf D q y • n) ∈ W) :
    quasiROperator hq hq2 h (m ⊗ₜ n) - m ⊗ₜ n ∈ W :=
  familyOperator_tmul_sub_mem h _ (quasiRComponent_zero hq hq2) hW

/-! ### The intertwining relations -/

/-- **`Δ(Eᵢ) Θ^L = Θ^L Δ'(Eᵢ)`** on `M ⊗ N`, where `Δ'(Eᵢ) = Eᵢ ⊗ 1 + Kᵢ⁻¹ ⊗ Eᵢ`. -/
theorem tensorAction_e_lusztigQuasiROperator (i : ι) (x : M ⊗[K] N) :
    tensorAction K U M N (e D q i) (lusztigQuasiROperator hq hq2 h x) =
      lusztigQuasiROperator hq hq2 h
        (tensorPairAction K M N (e D q i ⊗ₜ 1 + simpleKInv D q i ⊗ₜ e D q i) x) := by
  rw [tensorAction_apply, ← Bialgebra.comulAlgHom_apply, bialgebra_comulAlgHom, comulAlgHom_e]
  exact tensorPairAction_add_familyOperator h _ i
    (fun _ hν => commute_e_tmul_one_lusztigQuasiRComponent hq hq2 hν)
    (fun ν => e_tmul_one_mul_lusztigQuasiRComponent_add_single_add hq hq2 ν i) x

/-- **`Δ(Fᵢ) Θ^L = Θ^L Δ'(Fᵢ)`** on `M ⊗ N`, where `Δ'(Fᵢ) = Fᵢ ⊗ Kᵢ + 1 ⊗ Fᵢ`. -/
theorem tensorAction_f_lusztigQuasiROperator (i : ι) (x : M ⊗[K] N) :
    tensorAction K U M N (f D q i) (lusztigQuasiROperator hq hq2 h x) =
      lusztigQuasiROperator hq hq2 h
        (tensorPairAction K M N (f D q i ⊗ₜ simpleK D q i + 1 ⊗ₜ f D q i) x) := by
  rw [tensorAction_apply, ← Bialgebra.comulAlgHom_apply, bialgebra_comulAlgHom, comulAlgHom_f,
    add_comm (f D q i ⊗ₜ[K] simpleKInv D q i), add_comm (f D q i ⊗ₜ[K] simpleK D q i)]
  exact tensorPairAction_add_familyOperator h _ i
    (fun _ hν => commute_one_tmul_f_lusztigQuasiRComponent hq hq2 hν)
    (fun ν => one_tmul_f_mul_lusztigQuasiRComponent_add_single_add hq hq2 ν i) x

/-- `Θ^L` commutes with the action of `K_y` on `M ⊗ N`. -/
theorem tensorAction_k_lusztigQuasiROperator (y : Y) (x : M ⊗[K] N) :
    tensorAction K U M N (k D q y) (lusztigQuasiROperator hq hq2 h x) =
      lusztigQuasiROperator hq hq2 h (tensorAction K U M N (k D q y) x) := by
  simp only [tensorAction_apply, ← Bialgebra.comulAlgHom_apply, bialgebra_comulAlgHom,
    comulAlgHom_k]
  exact tensorPairAction_familyOperator_of_commute h _
    (fun ν => commute_k_tmul_k_lusztigQuasiRComponent hq hq2 ν y) x

/-- An identity `A Θ^L = Θ^L B` gives `Θ A = B Θ`. -/
private theorem quasiROperator_apply_eq {A B : Module.End K (M ⊗[K] N)}
    (hAB : ∀ x, A (lusztigQuasiROperator hq hq2 h x) = lusztigQuasiROperator hq hq2 h (B x))
    (x : M ⊗[K] N) : quasiROperator hq hq2 h (A x) = B (quasiROperator hq hq2 h x) :=
  Function.Semiconj.inverse_left (fun x => (hAB x).symm)
    (quasiROperator_lusztigQuasiROperator hq hq2 h)
    (lusztigQuasiROperator_quasiROperator hq hq2 h) x

/-- **`Θ Δ(Eᵢ) = Δ'(Eᵢ) Θ`** on `M ⊗ N`, where `Δ'(Eᵢ) = Eᵢ ⊗ 1 + Kᵢ⁻¹ ⊗ Eᵢ`. -/
theorem quasiROperator_tensorAction_e (i : ι) (x : M ⊗[K] N) :
    quasiROperator hq hq2 h (tensorAction K U M N (e D q i) x) =
      tensorPairAction K M N (e D q i ⊗ₜ 1 + simpleKInv D q i ⊗ₜ e D q i)
        (quasiROperator hq hq2 h x) :=
  quasiROperator_apply_eq hq hq2 h (tensorAction_e_lusztigQuasiROperator hq hq2 h i) x

/-- **`Θ Δ(Fᵢ) = Δ'(Fᵢ) Θ`** on `M ⊗ N`, where `Δ'(Fᵢ) = Fᵢ ⊗ Kᵢ + 1 ⊗ Fᵢ`. -/
theorem quasiROperator_tensorAction_f (i : ι) (x : M ⊗[K] N) :
    quasiROperator hq hq2 h (tensorAction K U M N (f D q i) x) =
      tensorPairAction K M N (f D q i ⊗ₜ simpleK D q i + 1 ⊗ₜ f D q i)
        (quasiROperator hq hq2 h x) :=
  quasiROperator_apply_eq hq hq2 h (tensorAction_f_lusztigQuasiROperator hq hq2 h i) x

/-- `Θ` commutes with the action of `K_y` on `M ⊗ N`. -/
theorem quasiROperator_tensorAction_k (y : Y) (x : M ⊗[K] N) :
    quasiROperator hq hq2 h (tensorAction K U M N (k D q y) x) =
      tensorAction K U M N (k D q y) (quasiROperator hq hq2 h x) :=
  quasiROperator_apply_eq hq hq2 h (tensorAction_k_lusztigQuasiROperator hq hq2 h y) x

section Bar

variable {σ : K →+* K} (hσ : σ q = q⁻¹) (hσ₂ : Function.Involutive σ)

/-- **`Δ(u) Θ^L = Θ^L Δ'(u)`** on `M ⊗ N` for all `u ∈ U`, where `Δ'(u) = (ψ ⊗ ψ) Δ(ψ u)` for
Lusztig's bar involution `ψ`, semilinear for an involution `σ` with `σ q = q⁻¹`. -/
theorem tensorAction_lusztigQuasiROperator (u : U) (x : M ⊗[K] N) :
    tensorAction K U M N u (lusztigQuasiROperator hq hq2 h x) =
      lusztigQuasiROperator hq hq2 h (tensorPairAction K M N
        (tensorBar D hq hσ hσ₂ (comulAlgHom D q (lusztigBar D hq hσ hσ₂ u))) x) := by
  induction u using QuantizedEnvelopingAlgebra.induction generalizing x with
  | algebraMap' c =>
    rw [lusztigBar_algebraMap, AlgHom.commutes, AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one, hσ₂ c]
  | e i => simpa using tensorAction_e_lusztigQuasiROperator hq hq2 h i x
  | f i => simpa using tensorAction_f_lusztigQuasiROperator hq hq2 h i x
  | k y =>
    rw [tensorAction_k_lusztigQuasiROperator, tensorAction_apply, ← Bialgebra.comulAlgHom_apply,
      bialgebra_comulAlgHom]
    simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => simp only [map_mul, tensorBar_mul, mul_apply_eq_comp, ha, hb]

/-- **`Θ Δ(u) = Δ'(u) Θ`** on `M ⊗ N` for all `u ∈ U`, where `Δ'(u) = (ψ ⊗ ψ) Δ(ψ u)` for
Lusztig's bar involution `ψ`, semilinear for an involution `σ` with `σ q = q⁻¹`. -/
theorem quasiROperator_tensorAction (u : U) (x : M ⊗[K] N) :
    quasiROperator hq hq2 h (tensorAction K U M N u x) =
      tensorPairAction K M N (tensorBar D hq hσ hσ₂ (comulAlgHom D q (lusztigBar D hq hσ hσ₂ u)))
        (quasiROperator hq hq2 h x) :=
  quasiROperator_apply_eq hq hq2 h (tensorAction_lusztigQuasiROperator hq hq2 h hσ hσ₂ u) x

end Bar

end TauCeti.QuantizedEnvelopingAlgebra
