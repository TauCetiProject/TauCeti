/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Category
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Vandermonde

/-!
# Tensor products of type-1 modules

Let `U_k` be the specialized integral form over a field `k` for which it is a Hopf algebra
(`IsIntegralFormTensorSeparated D k`). The tensor product `M ⊗ N` of two type-1 `U_k`-modules, with
the action through the coproduct, is type-1, and its weight spaces are
`(M ⊗ N)_μ = ∑_λ M_λ ⊗ N_(μ - λ)` (`InternalGrading.tensorProduct_piece_eq_iSup`). The modules can
have any dimension.

The toral binomials act on `M_λ ⊗ N_μ` by the signed Gaussian binomials at `λ + μ` because of the
signed quantum Vandermonde identity. This step is proved for elements of any bialgebra that have the
coproduct of the toral binomials.

## Main results

* `TauCeti.BialgebraModule.smul_tmul_eq_signedLaurentQuantumBinomial_smul`: elements with the
  coproduct of the toral binomials act on the tensor product of two weight vectors by the signed
  Gaussian binomials at the sum of the weights.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.tensorProduct`: the total grading of
  `M ⊗ N` satisfies the weight laws.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.tensor`: `M ⊗ N` is type-1.

The property `FiniteHopfModuleCat.isTypeOne` of finite-dimensional `U_k`-modules is closed under the
tensor product of `FiniteHopfModuleCat`, as an instance of `ObjectProperty.TensorLE`.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 3 and 31.
-/

public section

open CategoryTheory Finset LaurentPolynomial
open scoped TensorProduct

namespace TauCeti

namespace BialgebraModule

variable {k H M N : Type*} [CommRing k] [Ring H] [Bialgebra k H]
  [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
  [AddCommGroup N] [Module k N] [Module H N] [IsScalarTower k H N]

private theorem smul_tmul_of_comul_eq_sum {κ : Type*} {s : Finset κ} {x : H} {c : κ → k}
    {f g : κ → H} (hx : Coalgebra.comul (R := k) x = ∑ i ∈ s, c i • (f i ⊗ₜ[k] g i))
    (m : M) (n : N) :
    x • tmul k H m n = ∑ i ∈ s, c i • tmul k H (f i • m) (g i • n) :=
  (tensorEquiv k H M N).injective (by simp [tensorAction_apply, hx, map_sum])

/-- Let `x n` and `b c r` be elements of a bialgebra such that `b c r` has the coproduct of the
toral binomial `[K; c choose r]`, with `x n` in the place of `Kⁿ`. If they act on `m` and on `n` by
their values at the integers `p` and `q`, then `b c r` acts on `m ⊗ n` by its value
`[p + q + c choose r]` at `p + q`. The Laurent polynomials are specialized along any ring
homomorphism `φ`. -/
theorem smul_tmul_eq_signedLaurentQuantumBinomial_smul (φ : ℤ[T;T⁻¹] →+* k) {x : ℤ → H}
    {b : ℤ → ℕ → H} {c : ℤ} {r : ℕ}
    (hb : Coalgebra.comul (R := k) (b c r) = ∑ a ∈ range (r + 1), φ (T (c * (r - a : ℕ))) •
      ((b c a * x (r - a : ℕ)) ⊗ₜ[k] (x (-a) * b 0 (r - a))))
    {p q : ℤ} {m : M} {n : N} (hxm : ∀ j, x j • m = φ (T (p * j)) • m)
    (hbm : ∀ a, b c a • m = φ (signedLaurentQuantumBinomial (p + c) a) • m)
    (hxn : ∀ j, x j • n = φ (T (q * j)) • n)
    (hbn : ∀ a, b 0 a • n = φ (signedLaurentQuantumBinomial q a) • n) :
    b c r • tmul k H m n = φ (signedLaurentQuantumBinomial (p + q + c) r) • tmul k H m n := by
  rw [smul_tmul_of_comul_eq_sum hb, add_right_comm, signedLaurentQuantumBinomial_add_eq_sum_range,
    map_sum, sum_smul]
  refine sum_congr rfl fun a _ => ?_
  have hT : (T ((p + c) * (r - a : ℕ) - q * a) : ℤ[T;T⁻¹]) =
      T (c * (r - a : ℕ)) * T (p * (r - a : ℕ)) * T (q * -a) := by
    rw [← T_add, ← T_add]
    congr 1
    ring
  rw [mul_smul, mul_smul, hxm, hbn, smul_comm (b c a), hbm, smul_comm (x _), hxn, hT]
  simp only [map_mul, ← smul_tmul', tmul_smul, smul_smul]
  congr 1
  ring

end BialgebraModule

namespace QuantizedEnvelopingAlgebra

open BialgebraModule

section Module

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M N : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]
  [AddCommGroup N] [Module k N] [Module (IntegralFormBaseChange D k) N]
  [IsScalarTower k (IntegralFormBaseChange D k) N]

local notation "𝒰" => IntegralFormBaseChange D k

omit [DecidableEq ι] in
/-- The value of `Kᵢʲ` at the weight `μ` is `T ^ (⟨μ, hᵢ⟩ j)` in the parameter `qᵢ`. -/
private theorem laurentParameter_zpow_pairing_zsmul_simpleTorus (μ : X) (i : ι) (j : ℤ) :
    laurentParameter k ^ D.pairing μ (j • D.simpleTorus i) =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (T (D.pairing μ (D.coroot i) * j)) := by
  rw [laurentEval_T, ← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val,
    val_laurentParameterUnit]
  congr 1
  simp only [map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul, D.simpleTorus_def, Int.cast_id]
  ring

private theorem SatisfiesWeightLaws.k_pow_smul_mem {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) {μ : X} {m : M} (hm : m ∈ w μ) (y : Y) (n : ℕ) :
    specializedK D k y ^ n • m ∈ w μ := by
  induction n with
  | zero => simpa using hm
  | succ n ih => rw [pow_succ', mul_smul, h.k_smul ih]; exact Submodule.smul_mem _ _ ih

variable [IsIntegralFormTensorSeparated D k]

/-- The `k`-structure on `M ⊗ N` is the restriction of the `U_k`-structure. This is the general
instance for `BialgebraModule.Tensor`, stated for `U_k` because instance search does not find it:
it has to unify the action of `k` on `k ⊗ U_A` with that of an unknown bialgebra structure. -/
instance instIsScalarTowerTensorBaseChange : IsScalarTower k 𝒰 (Tensor k 𝒰 M N) :=
  instIsScalarTowerTensor k 𝒰 M N

variable [DecidableEq X] {G : InternalGrading k M X} {H : InternalGrading k N X}

/-- A subspace of `M ⊗ N` contains the weight space `(M ⊗ N)_ν` if it contains the tensors of
weight vectors with weights of sum `ν`. -/
private theorem mem_of_forall_tmul_mem {ν : X} {C : Submodule k (Tensor k 𝒰 M N)}
    (hC : ∀ p q, p + q = ν → ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, tmul k 𝒰 x y ∈ C)
    {z : Tensor k 𝒰 M N}
    (hz : z ∈ ((G.tensorProduct H).map (tensorEquiv k 𝒰 M N).symm).piece ν) : z ∈ C := by
  rw [InternalGrading.map_piece] at hz
  obtain ⟨z, hz, rfl⟩ := hz
  exact InternalGrading.tensorProduct_piece_le_of_add_eq G H
    (C := C.comap (tensorEquiv k 𝒰 M N).symm.toLinearMap)
    (fun p q hpq x hx y hy => by simpa using hC p q hpq x hx y hy) hz

private theorem smul_eq_of_forall_tmul {ν : X} {a : 𝒰} {c : k}
    (ha : ∀ p q, p + q = ν → ∀ x ∈ G.piece p, ∀ y ∈ H.piece q,
      a • tmul k 𝒰 x y = c • tmul k 𝒰 x y) {z : Tensor k 𝒰 M N}
    (hz : z ∈ ((G.tensorProduct H).map (tensorEquiv k 𝒰 M N).symm).piece ν) : a • z = c • z := by
  simpa using mem_of_forall_tmul_mem
    (C := LinearMap.eqLocus (Algebra.lsmul k k (Tensor k 𝒰 M N) a) (LinearMap.lsmul k _ c))
    (fun p q hpq x hx y hy => by simpa using ha p q hpq x hx y hy) hz

private theorem smul_mem_of_forall_tmul {ν : X} {a : 𝒰} {C : Submodule k (Tensor k 𝒰 M N)}
    (ha : ∀ p q, p + q = ν → ∀ x ∈ G.piece p, ∀ y ∈ H.piece q, a • tmul k 𝒰 x y ∈ C)
    {z : Tensor k 𝒰 M N}
    (hz : z ∈ ((G.tensorProduct H).map (tensorEquiv k 𝒰 M N).symm).piece ν) : a • z ∈ C := by
  simpa using mem_of_forall_tmul_mem (C := C.comap (Algebra.lsmul k k (Tensor k 𝒰 M N) a))
    (fun p q hpq x hx y hy => by simpa using ha p q hpq x hx y hy) hz

private theorem tmul_mem_piece {p q ν : X} (h : p + q = ν) {x : M} (hx : x ∈ G.piece p) {y : N}
    (hy : y ∈ H.piece q) :
    tmul k 𝒰 x y ∈ ((G.tensorProduct H).map (tensorEquiv k 𝒰 M N).symm).piece ν := by
  rw [InternalGrading.map_piece, ← h]
  exact ⟨_, InternalGrading.tmul_mem_tensorProduct G H hx hy, by simp⟩

/-- **The total grading `(M ⊗ N)_μ = ∑_λ M_λ ⊗ N_(μ - λ)` satisfies the weight laws** if the
gradings of `M` and `N` do. -/
theorem SatisfiesWeightLaws.tensorProduct (hG : SatisfiesWeightLaws D M G.piece)
    (hH : SatisfiesWeightLaws D N H.piece) :
    SatisfiesWeightLaws D (Tensor k 𝒰 M N)
      ((G.tensorProduct H).map (tensorEquiv k 𝒰 M N).symm).piece where
  k_smul hz y := smul_eq_of_forall_tmul (fun p q hpq m hm n hn => by
    rw [smul_tmul_of_comul_eq_sum (s := {()}) (c := 1) (f := fun _ => specializedK D k y)
        (g := fun _ => specializedK D k y) (by simp), ← hpq, map_add, LinearMap.add_apply,
      zpow_add₀ (laurentParameter_ne_zero k), hG.k_smul hm, hH.k_smul hn]
    simp [← smul_tmul', smul_smul, mul_comm]) hz
  toralBinomial_smul hz y c r := smul_eq_of_forall_tmul (fun p q hpq m hm n hn => by
    rw [← hpq, map_add, LinearMap.add_apply]
    exact smul_tmul_eq_signedLaurentQuantumBinomial_smul (algebraMap ℤ[T;T⁻¹] k)
      (x := fun j => specializedK D k (j • y)) (b := specializedToralBinomial D k y)
      (by simp only [comul_specializedToralBinomial, algebraMap_smul, natCast_zsmul, neg_smul])
      (fun j => by simp [hG.k_smul hm, mul_comm]) (hG.toralBinomial_smul hm y c)
      (fun j => by simp [hH.k_smul hn, mul_comm])
      fun a => by simpa using hH.toralBinomial_smul hn y 0 a) hz
  simpleToralBinomial_smul hz i r := smul_eq_of_forall_tmul (fun p q hpq m hm n hn => by
    rw [← hpq, map_add, LinearMap.add_apply, ← add_zero (D.pairing p _ + _)]
    exact smul_tmul_eq_signedLaurentQuantumBinomial_smul
      (laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)).toRingHom
      (x := fun j => specializedK D k (j • D.simpleTorus i))
      (b := fun _ => specializedSimpleToralBinomial D k i)
      (by simp [comul_specializedSimpleToralBinomial, natCast_zsmul, neg_smul])
      (fun j => (hG.k_smul hm _).trans
        (congrArg (· • m) (laurentParameter_zpow_pairing_zsmul_simpleTorus p i j)))
      (fun a => by simpa using hG.simpleToralBinomial_smul hm i a)
      (fun j => (hH.k_smul hn _).trans
        (congrArg (· • n) (laurentParameter_zpow_pairing_zsmul_simpleTorus q i j)))
      (hH.simpleToralBinomial_smul hn i)) hz
  dividedE_smul_mem hz i r := smul_mem_of_forall_tmul
    (fun p q hpq m hm n hn => by
      rw [smul_tmul_of_comul_eq_sum
        ((comul_specializedDividedE D k i r).trans
          (sum_congr rfl fun a _ => (algebraMap_smul k _ _).symm))]
      refine sum_mem fun a ha => Submodule.smul_mem _ _ (tmul_mem_piece ?_
        (by rw [mul_smul]; exact hG.dividedE_smul_mem (hG.k_pow_smul_mem hm _ _) i a)
        (hH.dividedE_smul_mem hn i (r - a)))
      rw [add_add_add_comm, hpq, ← add_nsmul, Nat.add_sub_cancel' (mem_range_succ_iff.1 ha)]) hz
  dividedF_smul_mem hz i r := smul_mem_of_forall_tmul
    (fun p q hpq m hm n hn => by
      rw [smul_tmul_of_comul_eq_sum
        ((comul_specializedDividedF D k i r).trans
          (sum_congr rfl fun a _ => (algebraMap_smul k _ _).symm))]
      refine sum_mem fun a ha => Submodule.smul_mem _ _ (tmul_mem_piece ?_
        (hG.dividedF_smul_mem hm i a)
        (by rw [mul_smul]; exact hH.dividedF_smul_mem (hH.k_pow_smul_mem hn _ _) i (r - a)))
      rw [sub_add_sub_comm, hpq, ← add_nsmul, Nat.add_sub_cancel' (mem_range_succ_iff.1 ha)]) hz

/-- **The tensor product of two type-1 modules is type-1.** -/
theorem IsTypeOne.tensor (hM : IsTypeOne D k M) (hN : IsTypeOne D k N) :
    IsTypeOne D k (Tensor k 𝒰 M N) := by
  obtain ⟨G, hG⟩ := isTypeOne_iff.1 hM
  obtain ⟨H, hH⟩ := isTypeOne_iff.1 hN
  exact (hG.tensorProduct hH).isTypeOne

end Module

section Category

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] (D : CartanDatum ι X Y) (k : Type u) [Field k] [Algebra ℤ[T;T⁻¹] k]
  [IsIntegralFormTensorSeparated D k]

/-- The tensor product of two finite-dimensional type-1 modules is type-1. -/
instance : (FiniteHopfModuleCat.isTypeOne D k).TensorLE (FiniteHopfModuleCat.isTypeOne D k)
    (FiniteHopfModuleCat.isTypeOne D k) where
  prop_tensor _ _ hM hN := hM.tensor hN

end Category

end QuantizedEnvelopingAlgebra

end TauCeti
