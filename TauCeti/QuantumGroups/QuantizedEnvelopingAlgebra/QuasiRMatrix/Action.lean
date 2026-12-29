/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.GradedAction
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TensorProduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QuasiRMatrix.Bar
import TauCeti.Algebra.BigOperators.FinsumAntidiagonal
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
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

* `TauCeti.QuantizedEnvelopingAlgebra.tensorHalfPiece`: the subspace `U⁻_(-ν) ⊗ U⁺_ν` of `U ⊗ U`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsQuasiRFinite`: the finiteness condition on `M ⊗ N`.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigQuasiROperator`,
  `TauCeti.QuantizedEnvelopingAlgebra.quasiROperator`: the operators `Θ^L` and `Θ` on `M ⊗ N`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsQuasiRFinite.of_positive`,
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
  formula `Θ^L (m ⊗ n) = m ⊗ n - (qᵢ - qᵢ⁻¹) Fᵢ m ⊗ Eᵢ n` when only the terms of degree `0` and `αᵢ`
  contribute. It covers two-dimensional modules in rank one.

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

/-! ### The subspaces `U⁻_(-ν) ⊗ U⁺_ν` -/

variable (D q) in
/-- The subspace `U⁻_(-ν) ⊗ U⁺_ν` of `U ⊗ U`, where `U⁻_(-ν)` and `U⁺_ν` are the images of the
elements of degree `ν` of the half algebra in the two halves of `U`. -/
noncomputable def tensorHalfPiece (ν : ι →₀ ℕ) : Submodule K (U ⊗[K] U) :=
  Submodule.map₂ (TensorProduct.mk K U U) ((ℋ ν).map (negativeHalf D q).toLinearMap)
    ((ℋ ν).map (positiveHalf D q).toLinearMap)

variable (D q) in
/-- `U⁻_(-ν) ⊗ U⁺_ν` is spanned by the `x⁻ ⊗ y⁺` for `x` and `y` of degree `ν`. -/
theorem tensorHalfPiece_eq_span (ν : ι →₀ ℕ) : tensorHalfPiece D q ν =
    Submodule.span K
      {t | ∃ x ∈ ℋ ν, ∃ y ∈ ℋ ν, negativeHalf D q x ⊗ₜ[K] positiveHalf D q y = t} := by
  rw [tensorHalfPiece, Submodule.map₂_eq_span_image2]
  congr 1
  ext t
  simp [Set.mem_image2]

/-- `x⁻ ⊗ y⁺ ∈ U⁻_(-ν) ⊗ U⁺_ν` for `x` and `y` of degree `ν`. -/
theorem tmul_mem_tensorHalfPiece {ν : ι →₀ ℕ}
    {x y : Half (cartanBraiding D q) (cartanBraiding_symm D q)} (hx : x ∈ ℋ ν) (hy : y ∈ ℋ ν) :
    negativeHalf D q x ⊗ₜ[K] positiveHalf D q y ∈ tensorHalfPiece D q ν := by
  rw [tensorHalfPiece_eq_span]
  exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- The product of `U⁻_(-α) ⊗ U⁺_α` and `U⁻_(-β) ⊗ U⁺_β` lies in `U⁻_(-(α + β)) ⊗ U⁺_(α + β)`. -/
theorem mul_mem_tensorHalfPiece {α β : ι →₀ ℕ} {s t : U ⊗[K] U}
    (hs : s ∈ tensorHalfPiece D q α) (ht : t ∈ tensorHalfPiece D q β) :
    s * t ∈ tensorHalfPiece D q (α + β) := by
  have h := Submodule.mul_mem_mul hs ht
  rw [tensorHalfPiece, tensorHalfPiece, Submodule.map₂_mk_mul_map₂_mk, ← Submodule.map_mul,
    ← Submodule.map_mul] at h
  have hℋ : ℋ α * ℋ β ≤ ℋ (α + β) :=
    Submodule.mul_le.2 fun _ ha _ hb => SetLike.mul_mem_graded ha hb
  exact Submodule.map₂_le_map₂ (Submodule.map_mono hℋ) (Submodule.map_mono hℋ) h

section Components

variable (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1)

/-- `Θ^L_ν ∈ U⁻_(-ν) ⊗ U⁺_ν`. -/
theorem lusztigQuasiRComponent_mem_tensorHalfPiece (ν : ι →₀ ℕ) :
    lusztigQuasiRComponent hq hq2 ν ∈ tensorHalfPiece D q ν := by
  have h := lusztigQuasiRComponent_mem_range_negativeHalf_positiveHalf hq hq2 ν
  rwa [← TensorProduct.mapIncl, TensorProduct.range_mapIncl] at h

/-- `Θ_ν ∈ U⁻_(-ν) ⊗ U⁺_ν`. -/
theorem quasiRComponent_mem_tensorHalfPiece (ν : ι →₀ ℕ) :
    quasiRComponent hq hq2 ν ∈ tensorHalfPiece D q ν := by
  have h := quasiRComponent_mem_range_negativeHalf_positiveHalf hq hq2 ν
  rwa [← TensorProduct.mapIncl, TensorProduct.range_mapIncl] at h

end Components

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

/-! ### The negative half and the Chevalley twist -/

omit [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- An element `x⁺` acts on the Chevalley twist of `M` as `x⁻` acts on `M`. -/
theorem positiveHalf_smul_chevalleyTwist
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) (m : M) :
    positiveHalf D q x • chevalleyTwist D q M m =
      chevalleyTwist D q M (negativeHalf D q x • m) := by
  rw [smul_chevalleyTwist, chevalleyInvolution_positiveHalf]

omit [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- The positive half acts locally finitely on the Chevalley twist of `M` if and only if each vector
of `M` is killed by all but finitely many components of the negative half. -/
theorem isPositiveLocallyFinite_chevalleyTwist_iff :
    IsPositiveLocallyFinite D q (ChevalleyTwist D q M) ↔
      ∀ m : M, {ν : ι →₀ ℕ | ∃ x ∈ ℋ ν, negativeHalf D q x • m ≠ 0}.Finite := by
  simp only [isPositiveLocallyFinite_iff, (chevalleyTwist D q M).surjective.forall,
    positiveHalf_smul_chevalleyTwist, ne_eq, EmbeddingLike.map_eq_zero_iff]

/-- An element `z⁻` of the negative half acts on a vector killed by every `Fᵢ` by the scalar
`ε(z)`, the augmentation of `z`. -/
theorem negativeHalf_smul_of_forall_f_smul_eq_zero {m : M} (hm : ∀ i, f D q i • m = 0)
    (z : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    negativeHalf D q z • m = halfAugmentation _ _ z • m := by
  have h := positiveHalf_smul_of_forall_e_smul_eq_zero (m := chevalleyTwist D q M m)
    (fun i => by rw [smul_chevalleyTwist, chevalleyInvolution_e, hm, map_zero]) z
  rwa [positiveHalf_smul_chevalleyTwist, ← map_smul, (chevalleyTwist D q M).injective.eq_iff] at h

/-! ### The finiteness condition -/

variable (D q M N) in
/-- Each vector of `M ⊗ N` is killed by `U⁻_(-ν) ⊗ U⁺_ν` for all but finitely many `ν`. -/
def IsQuasiRFinite : Prop :=
  ∀ x : M ⊗[K] N, {ν | ∃ t ∈ tensorHalfPiece D q ν, tensorPairAction K M N t x ≠ 0}.Finite

/-- The defining property of `IsQuasiRFinite`. -/
theorem isQuasiRFinite_iff : IsQuasiRFinite D q M N ↔
    ∀ x : M ⊗[K] N, {ν | ∃ t ∈ tensorHalfPiece D q ν, tensorPairAction K M N t x ≠ 0}.Finite :=
  Iff.rfl

/-- An element of `U⁻_(-ν) ⊗ U⁺_ν` kills `m ⊗ n` if the products `x⁻ ⊗ y⁺` do. -/
private theorem tensorPairAction_tmul_eq_zero {ν : ι →₀ ℕ} {m : M} {n : N}
    (h : ∀ x ∈ ℋ ν, ∀ y ∈ ℋ ν, (negativeHalf D q x • m) ⊗ₜ[K] (positiveHalf D q y • n) = 0)
    {t : U ⊗[K] U} (ht : t ∈ tensorHalfPiece D q ν) :
    tensorPairAction K M N t (m ⊗ₜ n) = 0 := by
  rw [tensorHalfPiece_eq_span] at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    rw [tensorPairAction_tmul, h x hx y hy]
  | zero => simp
  | add s t _ _ hs ht => rw [map_add, LinearMap.add_apply, hs, ht, add_zero]
  | smul c t _ ht => rw [map_smul, LinearMap.smul_apply, ht, smul_zero]

/-- It is enough to check finiteness for `x⁻ ⊗ y⁺` on pure tensors. -/
private theorem isQuasiRFinite_of_tmul (h : ∀ (m : M) (n : N), {ν | ∃ x ∈ ℋ ν, ∃ y ∈ ℋ ν,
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
  isQuasiRFinite_of_tmul fun _ n => (isPositiveLocallyFinite_iff.mp h n).subset
    fun _ ⟨_, _, y, hy, hne⟩ => ⟨y, hy, fun h0 => hne (by rw [h0, TensorProduct.tmul_zero])⟩

/-- The finiteness condition holds if the negative half acts locally finitely on `M`, that is, if
the positive half acts locally finitely on the Chevalley twist of `M`. -/
theorem IsQuasiRFinite.of_negative (h : IsPositiveLocallyFinite D q (ChevalleyTwist D q M)) :
    IsQuasiRFinite D q M N :=
  isQuasiRFinite_of_tmul fun m _ => (isPositiveLocallyFinite_chevalleyTwist_iff.mp h m).subset
    fun _ ⟨x, hx, _, _, hne⟩ => ⟨x, hx, fun h0 => hne (by rw [h0, TensorProduct.zero_tmul])⟩

/-- The finiteness condition holds for `M` twisted by the Chevalley involution and any `N` if the
positive half acts locally finitely on `M`. -/
theorem IsQuasiRFinite.chevalleyTwist_of_positive (h : IsPositiveLocallyFinite D q M) :
    IsQuasiRFinite D q (ChevalleyTwist D q M) N :=
  .of_negative (h.of_surjective (chevalleyTwistTwistEquiv M).toLinearMap
    (chevalleyTwistTwistEquiv M).surjective)

/-- If `Z_ν ∈ U⁻_(-ν) ⊗ U⁺_ν` for all `ν`, then only finitely many `Z_ν x` are nonzero. -/
theorem IsQuasiRFinite.hasFiniteSupport (h : IsQuasiRFinite D q M N) {Z : (ι →₀ ℕ) → U ⊗[K] U}
    (hZ : ∀ ν, Z ν ∈ tensorHalfPiece D q ν) (x : M ⊗[K] N) :
    (fun ν => tensorPairAction K M N (Z ν) x).HasFiniteSupport :=
  (h x).subset fun ν hν => ⟨Z ν, hZ ν, hν⟩

/-! ### The action of a family of components -/

section Family

variable (h : IsQuasiRFinite D q M N)
  {Z W : (ι →₀ ℕ) → QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D q}
  (hZ : ∀ ν, Z ν ∈ tensorHalfPiece D q ν) (hW : ∀ ν, W ν ∈ tensorHalfPiece D q ν)

/-- The operator `∑_ν Z_ν` on `M ⊗ N`. -/
private noncomputable def familyOperator : M ⊗[K] N →ₗ[K] M ⊗[K] N where
  toFun x := ∑ᶠ ν, tensorPairAction K M N (Z ν) x
  map_add' x y := by
    simp only [map_add]
    exact finsum_add_distrib (h.hasFiniteSupport hZ x) (h.hasFiniteSupport hZ y)
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    exact (smul_finsum' c (h.hasFiniteSupport hZ x)).symm

private theorem familyOperator_apply (x : M ⊗[K] N) :
    familyOperator h hZ x = ∑ᶠ ν, tensorPairAction K M N (Z ν) x := rfl

/-- If `∑_(α + β = ν) Z_α W_β` is `1` for `ν = 0` and `0` otherwise, then the operator of `W`
followed by that of `Z` is the identity. -/
private theorem familyOperator_familyOperator
    (hZW : ∀ ν, ∑ r ∈ antidiagonal ν, Z r.1 * W r.2 = if ν = 0 then 1 else 0) (x : M ⊗[K] N) :
    familyOperator h hZ (familyOperator h hW x) = x := by
  let ρ := tensorPairAction K M N (A := U) (B := U)
  -- The power series of operators on `M ⊗ N` with coefficients `Z_ν` and `W_ν`.
  let A : MvPowerSeries ι (Module.End K (M ⊗[K] N)) := fun ν => ρ (Z ν)
  let B : MvPowerSeries ι (Module.End K (M ⊗[K] N)) := fun ν => ρ (W ν)
  let T (ν : ι →₀ ℕ) : Submodule K (Module.End K (M ⊗[K] N)) :=
    (tensorHalfPiece D q ν).map ρ.toLinearMap
  have : SetLike.GradedMul T := ⟨by
    rintro α β _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s * t, mul_mem_tensorHalfPiece hs ht, map_mul ρ s t⟩⟩
  have hAB : A * B = 1 := by
    ext1 ν
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one]
    refine Eq.trans ?_ ((congrArg ρ (hZW ν)).trans (by split_ifs <;> simp))
    rw [map_sum]
    exact sum_congr rfl fun r _ => (map_mul ρ _ _).symm
  have hfin : {ν | ∃ s ∈ T ν, s • x ≠ 0}.Finite :=
    (h x).subset fun ν ⟨_, ⟨t, ht, hts⟩, hne⟩ => ⟨t, ht, by subst hts; exact hne⟩
  have key := MvPowerSeries.mul_sumSMul_of_graded (Z := A) (W := B) (T := T) (m := x)
    (fun ν => ⟨Z ν, hZ ν, rfl⟩) (fun ν => ⟨W ν, hW ν, rfl⟩) hfin
  rw [hAB, MvPowerSeries.one_sumSMul, MvPowerSeries.sumSMul_def, MvPowerSeries.sumSMul_def] at key
  exact key.symm

/-- If `a Z_(ν + αᵢ) + b' Z_ν = Z_(ν + αᵢ) a + Z_ν b` for all `ν`, and `a` commutes with `Z_ν` when
`αᵢ` does not occur in `ν`, then `(a + b') Z = Z (a + b)` as operators. -/
private theorem tensorPairAction_add_familyOperator {a b b' : U ⊗[K] U} (i : ι)
    (h0 : ∀ ν, ν i = 0 → Commute a (Z ν))
    (h1 : ∀ ν, a * Z (ν + Finsupp.single i 1) + b' * Z ν =
      Z (ν + Finsupp.single i 1) * a + Z ν * b) (x : M ⊗[K] N) :
    tensorPairAction K M N (a + b') (familyOperator h hZ x) =
      familyOperator h hZ (tensorPairAction K M N (a + b) x) := by
  let ρ := tensorPairAction K M N (A := U) (B := U)
  have hf (y : M ⊗[K] N) := h.hasFiniteSupport hZ y
  have hc (c : U ⊗[K] U) : (fun ν => ρ c (ρ (Z ν) x)).HasFiniteSupport :=
    (hf x).subset fun ν hν h' => hν ((congrArg (ρ c) h').trans (map_zero _))
  have hsum (c : U ⊗[K] U) : ρ c (familyOperator h hZ x) = ∑ᶠ ν, ρ c (ρ (Z ν) x) :=
    (ρ c).toAddMonoidHom.map_finsum (hf x)
  -- Both sides are zero unless `αᵢ` occurs in the degree, and then agree after a shift by `αᵢ`.
  have key : ∑ᶠ ν, (ρ (Z ν) (ρ a x) - ρ a (ρ (Z ν) x)) =
      ∑ᶠ ν, (ρ b' (ρ (Z ν) x) - ρ (Z ν) (ρ b x)) := by
    refine finsum_eq_of_telescope (b := 0) (Finsupp.single i 1)
      (by simp [Function.HasFiniteSupport, Function.support_zero]) (fun ν hν => ?_) fun ν => ?_
    · have hν' : ν i = 0 := by simpa using hν
      rw [Pi.zero_apply, sub_eq_zero, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul,
        ← map_mul, (h0 ν hν').eq]
    · have h2 := LinearMap.congr_fun (congrArg ρ (h1 ν)) x
      simp only [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp] at h2
      rw [Pi.zero_apply, Pi.zero_apply, sub_zero, zero_add, sub_eq_sub_iff_add_eq_add, ← h2,
        add_comm]
  rw [finsum_sub_distrib (hf _) (hc a), finsum_sub_distrib (hc b') (hf _), ← hsum, ← hsum,
    sub_eq_sub_iff_add_eq_add] at key
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, add_comm]
  exact key.symm

/-- An element that commutes with all `Z_ν` commutes with the operator of `Z`. -/
private theorem tensorPairAction_familyOperator_of_commute {c : U ⊗[K] U}
    (hc : ∀ ν, Commute c (Z ν)) (x : M ⊗[K] N) :
    tensorPairAction K M N c (familyOperator h hZ x) =
      familyOperator h hZ (tensorPairAction K M N c x) := by
  refine ((tensorPairAction K M N c).toAddMonoidHom.map_finsum (h.hasFiniteSupport hZ x)).trans
    (finsum_congr fun ν => ?_)
  rw [LinearMap.toAddMonoidHom_coe, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul,
    ← map_mul, (hc ν).eq]

/-- If `Z_0 = 1`, and the products `x⁻ ⊗ y⁺` of nonzero degree kill `m ⊗ n`, then
`Z (m ⊗ n) = m ⊗ n`. -/
private theorem familyOperator_tmul_eq_self (h0 : Z 0 = 1) {m : M} {n : N}
    (hmn : ∀ ν ≠ 0, ∀ x ∈ ℋ ν, ∀ y ∈ ℋ ν,
      (negativeHalf D q x • m) ⊗ₜ[K] (positiveHalf D q y • n) = 0) :
    familyOperator h hZ (m ⊗ₜ n) = m ⊗ₜ n := by
  rw [familyOperator_apply, finsum_eq_single _ 0 fun ν hν =>
    tensorPairAction_tmul_eq_zero (hmn ν hν) (hZ ν), h0, map_one, one_apply_eq_self]

/-- If `Z_0 = 1`, and the products `x⁻ ⊗ y⁺` of degree other than `0` and `αᵢ` kill `m ⊗ n`, then
`Z (m ⊗ n) = m ⊗ n + Z_(αᵢ) (m ⊗ n)`. -/
private theorem familyOperator_tmul_eq_add (h0 : Z 0 = 1) {m : M} {n : N} (i : ι)
    (hmn : ∀ ν ≠ 0, ν ≠ Finsupp.single i 1 → ∀ x ∈ ℋ ν, ∀ y ∈ ℋ ν,
      (negativeHalf D q x • m) ⊗ₜ[K] (positiveHalf D q y • n) = 0) :
    familyOperator h hZ (m ⊗ₜ n) =
      m ⊗ₜ n + tensorPairAction K M N (Z (Finsupp.single i 1)) (m ⊗ₜ n) := by
  rw [familyOperator_apply, finsum_eq_sum_of_support_subset (s := {0, Finsupp.single i 1}) _
    fun ν hν => ?_, sum_pair (Finsupp.single_ne_zero.2 one_ne_zero).symm, h0, map_one,
    one_apply_eq_self]
  by_contra hc
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  exact hν (tensorPairAction_tmul_eq_zero (hmn ν hc.1 hc.2) (hZ ν))

end Family

/-- If every `Eⱼ` with `j ≠ i` kills `n`, and every `Eⱼ` kills `Eᵢ n`, then the components of the
positive half of degree other than `0` and `αᵢ` kill `n`. -/
private theorem positiveHalf_smul_eq_zero {n : N} {i : ι} (h1 : ∀ j ≠ i, e D q j • n = 0)
    (h2 : ∀ j, e D q j • e D q i • n = 0) {ν : ι →₀ ℕ} (hν : ν ≠ 0)
    (hν' : ν ≠ Finsupp.single i 1) {y : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hy : y ∈ ℋ ν) : positiveHalf D q y • n = 0 := by
  refine (Submodule.mem_bot K).mp (positiveHalf_smul_mem_of_forall_words (fun w hw => ?_) hy)
  rw [Submodule.mem_bot]
  induction w using List.reverseRecOn with
  | nil => exact absurd hw.symm (by simpa using hν)
  | append_singleton w j _ =>
    rw [List.map_append, List.prod_append, mul_smul, List.map_singleton, List.prod_singleton]
    by_cases hj : j = i
    · subst hj
      induction w using List.reverseRecOn with
      | nil => exact absurd hw.symm (by simpa using hν')
      | append_singleton w l _ => simp [mul_smul, h2]
    · rw [h1 j hj, smul_zero]

/-- `positiveHalf_smul_eq_zero` for the negative half. -/
private theorem negativeHalf_smul_eq_zero {m : M} {i : ι} (h1 : ∀ j ≠ i, f D q j • m = 0)
    (h2 : ∀ j, f D q j • f D q i • m = 0) {ν : ι →₀ ℕ} (hν : ν ≠ 0)
    (hν' : ν ≠ Finsupp.single i 1) {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hx : x ∈ ℋ ν) : negativeHalf D q x • m = 0 := by
  have h := positiveHalf_smul_eq_zero (n := chevalleyTwist D q M m) (i := i)
    (fun j hj => by rw [smul_chevalleyTwist, chevalleyInvolution_e, h1 j hj, map_zero])
    (fun j => by rw [smul_chevalleyTwist, smul_chevalleyTwist, chevalleyInvolution_e,
      chevalleyInvolution_e, h2, map_zero]) hν hν' hx
  rwa [positiveHalf_smul_chevalleyTwist, EmbeddingLike.map_eq_zero_iff] at h

/-! ### The operators `Θ^L` and `Θ` -/

variable (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1) (h : IsQuasiRFinite D q M N)

/-- The operator `Θ^L = ∑_ν Θ^L_ν` on `M ⊗ N`, for Lusztig's quasi-R-matrix. -/
noncomputable def lusztigQuasiROperator : M ⊗[K] N →ₗ[K] M ⊗[K] N :=
  familyOperator h (lusztigQuasiRComponent_mem_tensorHalfPiece hq hq2)

/-- The operator `Θ = ∑_ν Θ_ν` on `M ⊗ N`, for the inverse of Lusztig's quasi-R-matrix. -/
noncomputable def quasiROperator : M ⊗[K] N →ₗ[K] M ⊗[K] N :=
  familyOperator h (quasiRComponent_mem_tensorHalfPiece hq hq2)

/-- `Θ^L x = ∑_ν Θ^L_ν x`, a finite sum. -/
theorem lusztigQuasiROperator_apply (x : M ⊗[K] N) : lusztigQuasiROperator hq hq2 h x =
    ∑ᶠ ν, tensorPairAction K M N (lusztigQuasiRComponent hq hq2 ν) x := (rfl)

/-- `Θ x = ∑_ν Θ_ν x`, a finite sum. -/
theorem quasiROperator_apply (x : M ⊗[K] N) : quasiROperator hq hq2 h x =
    ∑ᶠ ν, tensorPairAction K M N (quasiRComponent hq hq2 ν) x := (rfl)

/-- **`Θ^L Θ = 1`** on `M ⊗ N`. -/
@[simp]
theorem lusztigQuasiROperator_quasiROperator (x : M ⊗[K] N) :
    lusztigQuasiROperator hq hq2 h (quasiROperator hq hq2 h x) = x :=
  familyOperator_familyOperator h _ _ (sum_lusztigQuasiRComponent_mul_quasiRComponent hq hq2) x

/-- **`Θ Θ^L = 1`** on `M ⊗ N`. -/
@[simp]
theorem quasiROperator_lusztigQuasiROperator (x : M ⊗[K] N) :
    quasiROperator hq hq2 h (lusztigQuasiROperator hq hq2 h x) = x :=
  familyOperator_familyOperator h _ _ (sum_quasiRComponent_mul_lusztigQuasiRComponent hq hq2) x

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
  refine (familyOperator_tmul_eq_add h _ (lusztigQuasiRComponent_zero hq hq2) i
    fun ν hν hν' x _ y hy => ?_).trans ?_
  · rw [positiveHalf_smul_eq_zero h1 h2 hν hν' hy, TensorProduct.tmul_zero]
  · rw [lusztigQuasiRComponent_single, map_smul, LinearMap.smul_apply, tensorPairAction_tmul,
      neg_smul, ← sub_eq_add_neg]

/-- `Θ^L (m ⊗ n) = m ⊗ n - (qᵢ - qᵢ⁻¹) Fᵢ m ⊗ Eᵢ n` if `Fⱼ m = 0` for `j ≠ i` and `Fⱼ Fᵢ m = 0` for
all `j`. -/
theorem lusztigQuasiROperator_tmul_of_f_smul_f_smul_eq_zero {m : M} (n : N) {i : ι}
    (h1 : ∀ j ≠ i, f D q j • m = 0) (h2 : ∀ j, f D q j • f D q i • m = 0) :
    lusztigQuasiROperator hq hq2 h (m ⊗ₜ n) = m ⊗ₜ n -
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹) • ((f D q i • m) ⊗ₜ (e D q i • n)) := by
  refine (familyOperator_tmul_eq_add h _ (lusztigQuasiRComponent_zero hq hq2) i
    fun ν hν hν' x hx y _ => ?_).trans ?_
  · rw [negativeHalf_smul_eq_zero h1 h2 hν hν' hx, TensorProduct.zero_tmul]
  · rw [lusztigQuasiRComponent_single, map_smul, LinearMap.smul_apply, tensorPairAction_tmul,
      neg_smul, ← sub_eq_add_neg]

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
    (x : M ⊗[K] N) : quasiROperator hq hq2 h (A x) = B (quasiROperator hq hq2 h x) := by
  rw [← quasiROperator_lusztigQuasiROperator hq hq2 h (B _), ← hAB,
    lusztigQuasiROperator_quasiROperator]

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
    rw [lusztigBar_algebraMap, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, LinearMap.map_smulₛₗ, tensorBar_one, hσ₂, map_smul, map_one,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, one_apply_eq_self,
      one_apply_eq_self]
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
