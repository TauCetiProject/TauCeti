/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.Algebra.Group.Action.List
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.LinearAlgebra.Dimension.TensorProduct
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Graded

/-!
# Tensor products of integrable modules over the quantized enveloping algebra

Let `M` and `N` be modules over `U = QuantizedEnvelopingAlgebra D q`. The coproduct of `U` makes
`M ⊗ N` a `U`-module, `BialgebraModule.Tensor K U M N`, on which

`Eᵢ (m ⊗ n) = Eᵢ m ⊗ n + Kᵢ m ⊗ Eᵢ n`, `Fᵢ (m ⊗ n) = Fᵢ m ⊗ Kᵢ⁻¹ n + m ⊗ Fᵢ n`,
`K_y (m ⊗ n) = K_y m ⊗ K_y n`.

This file shows that type-1 weight modules, integrable modules and modules in `O_int` are closed
under tensor products, and that the trivial module, their unit, is a type-1 weight module. There
the parameter `q` is arbitrary: nilpotence is proved by induction from the formulas above and not
from the quantum binomial formula, so no quantum factorial has to be invertible. The action of the
divided powers of `Eᵢ` and `Fᵢ` is computed when the quantum factorial is invertible.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.e_smul_tmul`,
  `TauCeti.QuantizedEnvelopingAlgebra.f_smul_tmul`,
  `TauCeti.QuantizedEnvelopingAlgebra.k_smul_tmul`: the action of the generators. The versions
  `TauCeti.QuantizedEnvelopingAlgebra.tensorAction_e`,
  `TauCeti.QuantizedEnvelopingAlgebra.tensorAction_f` and
  `TauCeti.QuantizedEnvelopingAlgebra.tensorAction_k` are identities of operators on `M ⊗ N`.
* `TauCeti.QuantizedEnvelopingAlgebra.normalizedE_smul_tmul`,
  `TauCeti.QuantizedEnvelopingAlgebra.normalizedF_smul_tmul`: the action of Kashiwara's generators
  `eᵢ = Kᵢ⁻¹ Eᵢ` and `fᵢ = Fᵢ Kᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.tmul_mem_weightSpace`: `M_λ ⊗ N_μ ⊆ (M ⊗ N)_(λ+μ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.map_tensorEquiv_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.finrank_weightSpace_tensor`: for type-1
  weight modules, `(M ⊗ N)_ν` is the sum of the images of the `M_a ⊗ N_(ν-a)`, and
  `dim (M ⊗ N)_ν = Σ_a dim M_a · dim N_(ν-a)` when `q` is generic and the weight spaces of `M` and
  `N` are finite-dimensional.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.tensor`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.tensor`,
  `TauCeti.QuantizedEnvelopingAlgebra.InOint.tensor`: closure under tensor products.
* `TauCeti.QuantizedEnvelopingAlgebra.isTypeOneWeightModule_trivial`: the trivial module is a
  type-1 weight module.
* `TauCeti.QuantizedEnvelopingAlgebra.e_pow_smul_tmul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.f_pow_smul_tmul_eq_zero`: if `Eᵢʳ m = 0` and `Eᵢˢ n = 0`,
  then `Eᵢᵏ (m ⊗ n) = 0` for `r + s ≤ k + 1`, and likewise for `Fᵢ`; the versions for words are
  `list_prod_e_smul_tmul_eq_zero` and `list_prod_f_smul_tmul_eq_zero`.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_f_smul_tmul`,
  `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_f_add_smul_tmul`: the action of the
  divided powers of `Fᵢ`, and the formula `Fᵢ^(r+s) (m ⊗ n) = Fᵢ^(r) m ⊗ Fᵢ^(s) n` when
  `Fᵢʳ⁺¹ m = 0`, `Fᵢˢ⁺¹ n = 0`, and `n` has weight `μ` with `⟨μ, hᵢ⟩ = s`, assuming the
  quantum factorial `[r+s]ᵢ!` is nonzero.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_e_smul_tmul`,
  `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_e_add_smul_tmul`: the corresponding
  formulas for `Eᵢ`; in the second one `m` has weight `λ` with `⟨λ, hᵢ⟩ = -r`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapters 3 and 5.
-/

public section

open TauCeti.BialgebraModule
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q

/-! ### The action of the generators -/

section Operators

variable {M : Type*} [AddCommMonoid M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommMonoid N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

/-- `Eᵢ` acts on `M ⊗ N` as `Eᵢ ⊗ 1 + Kᵢ ⊗ Eᵢ`. -/
theorem tensorAction_e (i : ι) : tensorAction K U M N (e D q i) =
    tensorPairAction K M N (e D q i ⊗ₜ[K] (1 : U) + simpleK D q i ⊗ₜ[K] e D q i) := by
  refine LinearMap.ext fun x => ?_
  rw [tensorAction_apply, ← Bialgebra.comulAlgHom_apply, bialgebra_comulAlgHom, comulAlgHom_e]

/-- `Fᵢ` acts on `M ⊗ N` as `Fᵢ ⊗ Kᵢ⁻¹ + 1 ⊗ Fᵢ`. -/
theorem tensorAction_f (i : ι) : tensorAction K U M N (f D q i) =
    tensorPairAction K M N (f D q i ⊗ₜ[K] simpleKInv D q i + (1 : U) ⊗ₜ[K] f D q i) := by
  refine LinearMap.ext fun x => ?_
  rw [tensorAction_apply, ← Bialgebra.comulAlgHom_apply, bialgebra_comulAlgHom, comulAlgHom_f]

/-- `K_y` acts on `M ⊗ N` as `K_y ⊗ K_y`. -/
theorem tensorAction_k (y : Y) : tensorAction K U M N (k D q y) =
    tensorPairAction K M N (k D q y ⊗ₜ[K] k D q y) := by
  refine LinearMap.ext fun x => ?_
  rw [tensorAction_apply, ← Bialgebra.comulAlgHom_apply, bialgebra_comulAlgHom, comulAlgHom_k]

end Operators

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

/-- `Eᵢ (m ⊗ n) = Eᵢ m ⊗ n + Kᵢ m ⊗ Eᵢ n`. -/
@[simp] theorem e_smul_tmul (i : ι) (m : M) (n : N) :
    e D q i • tmul K U m n =
      tmul K U (e D q i • m) n + tmul K U (simpleK D q i • m) (e D q i • n) :=
  (tensorEquiv K U M N).injective (by simp [tensorAction_apply])

/-- `Fᵢ (m ⊗ n) = Fᵢ m ⊗ Kᵢ⁻¹ n + m ⊗ Fᵢ n`. -/
@[simp] theorem f_smul_tmul (i : ι) (m : M) (n : N) :
    f D q i • tmul K U m n =
      tmul K U (f D q i • m) (simpleKInv D q i • n) + tmul K U m (f D q i • n) :=
  (tensorEquiv K U M N).injective (by simp [tensorAction_apply])

/-- `K_y (m ⊗ n) = K_y m ⊗ K_y n`. -/
@[simp] theorem k_smul_tmul (y : Y) (m : M) (n : N) :
    k D q y • tmul K U m n = tmul K U (k D q y • m) (k D q y • n) :=
  (tensorEquiv K U M N).injective (by simp [tensorAction_apply])

/-- `Kᵢ (m ⊗ n) = Kᵢ m ⊗ Kᵢ n`. -/
@[simp] theorem simpleK_smul_tmul (i : ι) (m : M) (n : N) :
    simpleK D q i • tmul K U m n = tmul K U (simpleK D q i • m) (simpleK D q i • n) := by
  simp only [simpleK_def, k_smul_tmul]

/-- `Kᵢ⁻¹ (m ⊗ n) = Kᵢ⁻¹ m ⊗ Kᵢ⁻¹ n`. -/
@[simp] theorem simpleKInv_smul_tmul (i : ι) (m : M) (n : N) :
    simpleKInv D q i • tmul K U m n = tmul K U (simpleKInv D q i • m) (simpleKInv D q i • n) := by
  simp only [simpleKInv_def, k_smul_tmul]

/-- `eᵢ (m ⊗ n) = eᵢ m ⊗ Kᵢ⁻¹ n + m ⊗ eᵢ n` for `eᵢ = Kᵢ⁻¹ Eᵢ`. -/
@[simp] theorem normalizedE_smul_tmul (i : ι) (m : M) (n : N) :
    normalizedE D q i • tmul K U m n =
      tmul K U (normalizedE D q i • m) (simpleKInv D q i • n) +
        tmul K U m (normalizedE D q i • n) :=
  (tensorEquiv K U M N).injective (by simp [tensorAction_apply])

/-- `fᵢ (m ⊗ n) = fᵢ m ⊗ n + Kᵢ m ⊗ fᵢ n` for `fᵢ = Fᵢ Kᵢ`. -/
@[simp] theorem normalizedF_smul_tmul (i : ι) (m : M) (n : N) :
    normalizedF D q i • tmul K U m n =
      tmul K U (normalizedF D q i • m) n + tmul K U (simpleK D q i • m) (normalizedF D q i • n) :=
  (tensorEquiv K U M N).injective (by simp [tensorAction_apply])

/-! ### Weights -/

/-- `M_λ ⊗ N_μ ⊆ (M ⊗ N)_(λ+μ)`. -/
theorem tmul_mem_weightSpace {lam mu : X} {m : M} {n : N} (hm : m ∈ weightSpace D q M lam)
    (hn : n ∈ weightSpace D q N mu) :
    tmul K U m n ∈ weightSpace D q (Tensor K U M N) (lam + mu) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  refine mem_weightSpace.mpr fun y => ?_
  rw [k_smul_tmul, mem_weightSpace.mp hm y, mem_weightSpace.mp hn y, tmul_smul, ← smul_tmul',
    smul_smul, zpow_pairing_add_of_mem_weightSpace hm hm0, mul_comm]

/-- **The tensor product of two type-1 weight modules is a type-1 weight module.** -/
theorem IsTypeOneWeightModule.tensor (hM : IsTypeOneWeightModule D q M)
    (hN : IsTypeOneWeightModule D q N) : IsTypeOneWeightModule D q (Tensor K U M N) := by
  rw [isTypeOneWeightModule_iff, eq_top_iff]
  rintro x -
  induction x using Tensor.inductionOn with
  | hadd x y hx hy => exact add_mem hx hy
  | htmul m n =>
    have hm : m ∈ ⨆ lam, weightSpace D q M lam := isTypeOneWeightModule_iff.mp hM ▸ trivial
    have hn : n ∈ ⨆ lam, weightSpace D q N lam := isTypeOneWeightModule_iff.mp hN ▸ trivial
    induction hm using Submodule.iSup_induction' with
    | zero => simp
    | add m m' _ _ h h' => rw [add_tmul]; exact add_mem h h'
    | mem lam m hm =>
      induction hn using Submodule.iSup_induction' with
      | zero => simp
      | add n n' _ _ h h' => rw [tmul_add]; exact add_mem h h'
      | mem mu n hn =>
        exact Submodule.mem_iSup_of_mem (lam + mu) (tmul_mem_weightSpace hm hn)

variable (D q) in
/-- The trivial module, on which `U` acts through its counit, is a type-1 weight module: every
vector has weight `0`, since the counit sends every `K_y` to `1`. -/
theorem isTypeOneWeightModule_trivial : IsTypeOneWeightModule D q (Trivial K U) := by
  rw [isTypeOneWeightModule_iff, eq_top_iff]
  refine fun x _ => Submodule.mem_iSup_of_mem 0 <| mem_weightSpace.mpr fun y =>
    (trivialEquiv K U).injective ?_
  simp

/-- **The weight spaces of a tensor product.** For type-1 weight modules `M` and `N`, the weight
space `(M ⊗ N)_ν` is the sum over `a` of the images of `M_a ⊗ N_(ν-a)`. The parameter `q` is
arbitrary. -/
theorem IsTypeOneWeightModule.map_tensorEquiv_weightSpace (hM : IsTypeOneWeightModule D q M)
    (hN : IsTypeOneWeightModule D q N) (nu : X) :
    (weightSpace D q (Tensor K U M N) nu).map (tensorEquiv K U M N).toLinearMap =
      ⨆ a, Submodule.map₂ (TensorProduct.mk K M N) (weightSpace D q M a)
        (weightSpace D q N (nu - a)) := by
  let S (p : X × X) : Submodule K (M ⊗[K] N) :=
    Submodule.map₂ (TensorProduct.mk K M N) (weightSpace D q M p.1) (weightSpace D q N p.2)
  have hS (p : X × X) : S p ≤
      (weightSpace D q (Tensor K U M N) (p.1 + p.2)).map (tensorEquiv K U M N).toLinearMap :=
    Submodule.map₂_le.mpr fun m hm n hn =>
      ⟨tmul K U m n, tmul_mem_weightSpace hm hn, tensorEquiv_tmul K U m n⟩
  refine le_antisymm ?_ (iSup_le fun a => (hS (a, nu - a)).trans_eq (by rw [add_sub_cancel]))
  -- The weight spaces of `M ⊗ N` are the joint eigenspaces of the `K_y`.
  let T (y : Y) : Module.End K (M ⊗[K] N) := tensorAction K U M N (k D q y)
  have hT (mu : X) :
      (weightSpace D q (Tensor K U M N) mu).map (tensorEquiv K U M N).toLinearMap =
        ⨅ y, (T y).eigenspace (q ^ D.pairing mu y) := by
    ext t
    obtain ⟨t, rfl⟩ := (tensorEquiv K U M N).surjective t
    simp [T, Submodule.mem_iInf, ← tensorEquiv_smul, ← map_smul]
  -- The spaces `M_a ⊗ N_b` span `M ⊗ N`, so a joint eigenspace is the sum of those it contains.
  have htop : ⨆ χ : Y → K, ⨆ (p : X × X) (_ : (fun y => q ^ D.pairing (p.1 + p.2) y) = χ), S p =
      ⊤ := by
    rw [iSup_comm]
    simpa only [iSup_iSup_eq_right, S, iSup_prod] using TauCeti.iSup_map₂_mk_eq_top
      (isTypeOneWeightModule_iff.mp hM) (isTypeOneWeightModule_iff.mp hN)
  rw [hT]
  refine (iInf_eigenspace_eq_of_iSup_eq_top T (g := fun χ => χ)
    (fun χ => iSup₂_le fun p hp => (hS p).trans_eq (by rw [hT, ← hp])) htop
    Function.injective_id fun y => q ^ D.pairing nu y).trans_le ?_
  -- If `M_a ≠ 0` and `a + b` has the same character as `ν`, then so do `b` and `ν - a`.
  refine iSup₂_le fun p hp => ?_
  by_cases h0 : weightSpace D q M p.1 = ⊥
  · simp [S, h0]
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).mp h0
  refine le_iSup_of_le p.1
    (Submodule.map₂_le_map₂_right fun n hn => mem_weightSpace.mpr fun y => ?_)
  rw [mem_weightSpace.mp hn y]
  refine congrArg (· • n) (mul_left_cancel₀ (zpow_pairing_ne_zero_of_mem_weightSpace hm hm0 y) ?_)
  rw [← zpow_pairing_add_of_mem_weightSpace hm hm0, ← zpow_pairing_add_of_mem_weightSpace hm hm0,
    add_sub_cancel]
  exact congrFun hp y

/-- **Weight multiplicities of a tensor product.** For type-1 weight modules `M` and `N` with
finite-dimensional weight spaces and a generic parameter `q`,
`dim (M ⊗ N)_ν = Σ_a dim M_a · dim N_(ν-a)`. So the character `ν ↦ dim M_ν` is multiplicative. If
infinitely many terms are nonzero, then `(M ⊗ N)_ν` is infinite-dimensional and both sides are
zero. -/
theorem IsTypeOneWeightModule.finrank_weightSpace_tensor (hq : IsGenericQuantumParameter q)
    (hM : IsTypeOneWeightModule D q M) (hN : IsTypeOneWeightModule D q N)
    [∀ a, FiniteDimensional K (weightSpace D q M a)]
    [∀ b, FiniteDimensional K (weightSpace D q N b)] (nu : X) :
    Module.finrank K (weightSpace D q (Tensor K U M N) nu) =
      ∑ᶠ a, Module.finrank K (weightSpace D q M a) *
        Module.finrank K (weightSpace D q N (nu - a)) := by
  classical
  rw [← (tensorEquiv K U M N).finrank_map_eq, hM.map_tensorEquiv_weightSpace hN]
  exact (hM.isInternal_weightSpace hq).finrank_iSup_map₂_mk_eq_finsum
    (hN.isInternal_weightSpace hq) nu

/-! ### Nilpotence -/

/-- If all words of length `r` in the `Eᵢ`, `i ∈ S`, kill `m`, and all those of length `s` kill
`n`, then all those of length at least `r + s - 1` kill `m ⊗ n`. -/
theorem list_prod_e_smul_tmul_eq_zero {S : Set ι} {r s : ℕ} {m : M} {n : N}
    (hm : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = r → (w.map (e D q)).prod • m = 0)
    (hn : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = s → (w.map (e D q)).prod • n = 0)
    (w : List ι) (hS : ∀ i ∈ w, i ∈ S) (hw : r + s ≤ w.length + 1) :
    (w.map (e D q)).prod • tmul K U m n = 0 :=
  list_prod_map_smul_tmul_eq_zero (a := simpleK D q) (b := 1) (fun i _ ↦ by simp)
    (fun i _ j _ ↦ ⟨_, simpleK_def D q j ▸ e_mul_k D q _ i⟩) (fun _ _ _ _ ↦ ⟨1, by simp⟩)
    hm hn w hS hw

/-- If all words of length `r` in the `Fᵢ`, `i ∈ S`, kill `m`, and all those of length `s` kill
`n`, then all those of length at least `r + s - 1` kill `m ⊗ n`. -/
theorem list_prod_f_smul_tmul_eq_zero {S : Set ι} {r s : ℕ} {m : M} {n : N}
    (hm : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = r → (w.map (f D q)).prod • m = 0)
    (hn : ∀ w : List ι, (∀ i ∈ w, i ∈ S) → w.length = s → (w.map (f D q)).prod • n = 0)
    (w : List ι) (hS : ∀ i ∈ w, i ∈ S) (hw : r + s ≤ w.length + 1) :
    (w.map (f D q)).prod • tmul K U m n = 0 :=
  list_prod_map_smul_tmul_eq_zero (a := 1) (b := simpleKInv D q) (fun i _ ↦ by simp)
    (fun _ _ _ _ ↦ ⟨1, by simp⟩) (fun i _ j _ ↦ ⟨_, simpleKInv_def D q j ▸ f_mul_k D q _ i⟩)
    hm hn w hS hw

/-- If `Eᵢʳ m = 0` and `Eᵢˢ n = 0`, then `Eᵢᵏ (m ⊗ n) = 0` for `r + s ≤ k + 1`. -/
theorem e_pow_smul_tmul_eq_zero {i : ι} {r s k : ℕ} {m : M} {n : N}
    (hm : e D q i ^ r • m = 0) (hn : e D q i ^ s • n = 0) (hk : r + s ≤ k + 1) :
    e D q i ^ k • tmul K U m n = 0 := by
  simpa using list_prod_e_smul_tmul_eq_zero (list_prod_map_smul_eq_zero_of_pow_smul_eq_zero hm)
    (list_prod_map_smul_eq_zero_of_pow_smul_eq_zero hn) (List.replicate k i) (by simp) (by simpa)

/-- If `Fᵢʳ m = 0` and `Fᵢˢ n = 0`, then `Fᵢᵏ (m ⊗ n) = 0` for `r + s ≤ k + 1`. -/
theorem f_pow_smul_tmul_eq_zero {i : ι} {r s k : ℕ} {m : M} {n : N}
    (hm : f D q i ^ r • m = 0) (hn : f D q i ^ s • n = 0) (hk : r + s ≤ k + 1) :
    f D q i ^ k • tmul K U m n = 0 := by
  simpa using list_prod_f_smul_tmul_eq_zero (list_prod_map_smul_eq_zero_of_pow_smul_eq_zero hm)
    (list_prod_map_smul_eq_zero_of_pow_smul_eq_zero hn) (List.replicate k i) (by simp) (by simpa)

/-- `Fᵢ^(k) (m ⊗ n) = Σ_(a ≤ k) qᵢ^(a(k-a)) Fᵢ^(a) m ⊗ Fᵢ^(k-a) Kᵢ^(-a) n`, when `[k]_(qᵢ)! ≠ 0`. -/
theorem quantumDividedPower_f_smul_tmul {i : ι} {k : ℕ}
    (hk : quantumFactorial (q ^ D.symmetrizer i) k ≠ 0) (m : M) (n : N) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) k • tmul K U m n =
      ∑ a ∈ Finset.range (k + 1), (q ^ D.symmetrizer i) ^ (a * (k - a)) •
        tmul K U (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) a • m)
          (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (k - a) •
            simpleKInv D q i ^ a • n) := by
  refine (tensorEquiv K U M N).injective ?_
  rw [tensorEquiv_smul, tensorEquiv_tmul, tensorAction_apply, ← Bialgebra.comulAlgHom_apply,
    bialgebra_comulAlgHom, comulAlgHom_quantumDividedPower_f D q hk]
  simp [mul_smul]

private theorem pow_mul_zpow_neg_pow {t : K} {r s : ℕ}
    (h : quantumFactorial t (r + s) ≠ 0) : t ^ (r * s) * (t ^ (-(s : ℤ))) ^ r = 1 := by
  rcases eq_or_ne (r + s) 0 with h0 | h0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0
    simp
  rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul t s, mul_comm s,
    mul_inv_cancel₀ (pow_ne_zero _ (ne_zero_of_quantumFactorial_ne_zero h0 h))]

/-- **Extremal vectors multiply**: let `m` and `n` satisfy `Fᵢʳ⁺¹ m = 0` and `Fᵢˢ⁺¹ n = 0`,
where `n` has weight `μ` with `⟨μ, hᵢ⟩ = s`. If `[r+s]_(qᵢ)! ≠ 0`, then
`Fᵢ^(r+s) (m ⊗ n) = Fᵢ^(r) m ⊗ Fᵢ^(s) n`. -/
theorem quantumDividedPower_f_add_smul_tmul {i : ι} {r s : ℕ}
    (hrs : quantumFactorial (q ^ D.symmetrizer i) (r + s) ≠ 0) {mu : X} {m : M} {n : N}
    (hm : f D q i ^ (r + 1) • m = 0) (hn : f D q i ^ (s + 1) • n = 0)
    (hmu : n ∈ weightSpace D q N mu) (hs : D.coweight mu i = s) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (r + s) • tmul K U m n =
      tmul K U (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) r • m)
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) s • n) := by
  have hK (a : ℕ) : simpleKInv D q i ^ a • n = ((q ^ D.symmetrizer i) ^ (-(s : ℤ))) ^ a • n :=
    pow_smul_eq_of_smul_eq (by rw [simpleKInv_smul_of_mem_weightSpace hmu, ← D.coweight_def, hs]) a
  rw [quantumDividedPower_f_smul_tmul hrs, Finset.sum_eq_single r]
  · rw [hK, Nat.add_sub_cancel_left, smul_comm (quantumDividedPower _ _ s), tmul_smul, smul_smul,
      pow_mul_zpow_neg_pow hrs, one_smul]
  · intro a _ har
    rcases lt_or_gt_of_ne har with h | h
    · rw [quantumDividedPower_smul_eq_zero_of_le (m := simpleKInv D q i ^ a • n) (N := s + 1)
        (by rw [hK, smul_comm, hn, smul_zero]) (by omega)]
      simp
    · rw [quantumDividedPower_smul_eq_zero_of_le hm h]
      simp
  · simp

/-- `Eᵢ^(k) (m ⊗ n) = Σ_(a ≤ k) qᵢ^(a(k-a)) Eᵢ^(a) Kᵢ^(k-a) m ⊗ Eᵢ^(k-a) n`,
when `[k]_(qᵢ)! ≠ 0`. -/
theorem quantumDividedPower_e_smul_tmul {i : ι} {k : ℕ}
    (hk : quantumFactorial (q ^ D.symmetrizer i) k ≠ 0) (m : M) (n : N) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) k • tmul K U m n =
      ∑ a ∈ Finset.range (k + 1), (q ^ D.symmetrizer i) ^ (a * (k - a)) •
        tmul K U (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a •
            simpleK D q i ^ (k - a) • m)
          (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (k - a) • n) := by
  refine (tensorEquiv K U M N).injective ?_
  rw [tensorEquiv_smul, tensorEquiv_tmul, tensorAction_apply, ← Bialgebra.comulAlgHom_apply,
    bialgebra_comulAlgHom, comulAlgHom_quantumDividedPower_e D q hk]
  simp [mul_smul]

/-- Let `m` and `n` satisfy `Eᵢʳ⁺¹ m = 0` and `Eᵢˢ⁺¹ n = 0`, where `m` has weight `λ` with
`⟨λ, hᵢ⟩ = -r`. If `[r+s]_(qᵢ)! ≠ 0`, then
`Eᵢ^(r+s) (m ⊗ n) = Eᵢ^(r) m ⊗ Eᵢ^(s) n`. -/
theorem quantumDividedPower_e_add_smul_tmul {i : ι} {r s : ℕ}
    (hrs : quantumFactorial (q ^ D.symmetrizer i) (r + s) ≠ 0)
    {lam : X} {m : M} {n : N}
    (hm : e D q i ^ (r + 1) • m = 0) (hn : e D q i ^ (s + 1) • n = 0)
    (hlam : m ∈ weightSpace D q M lam) (hr : D.coweight lam i = -(r : ℤ)) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (r + s) • tmul K U m n =
      tmul K U (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) r • m)
        (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) s • n) := by
  have hK (a : ℕ) : simpleK D q i ^ a • m = ((q ^ D.symmetrizer i) ^ (-(r : ℤ))) ^ a • m :=
    pow_smul_eq_of_smul_eq (by rw [simpleK_smul_of_mem_weightSpace hlam, ← D.coweight_def, hr]) a
  have hc : (q ^ D.symmetrizer i) ^ (r * s) * ((q ^ D.symmetrizer i) ^ (-(r : ℤ))) ^ s = 1 := by
    simpa only [Nat.mul_comm s r] using
      pow_mul_zpow_neg_pow (r := s) (s := r) (Nat.add_comm r s ▸ hrs)
  rw [quantumDividedPower_e_smul_tmul hrs, Finset.sum_eq_single r]
  · rw [hK, Nat.add_sub_cancel_left, smul_comm (quantumDividedPower _ _ r), smul_tmul', smul_smul,
      hc, one_smul]
  · intro a _ har
    rcases lt_or_gt_of_ne har with h | h
    · rw [quantumDividedPower_smul_eq_zero_of_le hn (by omega : s + 1 ≤ r + s - a)]
      simp
    · rw [quantumDividedPower_smul_eq_zero_of_le (m := simpleK D q i ^ (r + s - a) • m)
        (by rw [hK, smul_comm, hm, smul_zero]) h]
      simp
  · simp

/-- **The tensor product of two integrable modules is integrable.** -/
theorem IsIntegrable.tensor (hM : IsIntegrable D q M) (hN : IsIntegrable D q N) :
    IsIntegrable D q (Tensor K U M N) := by
  refine .mk (hM.isTypeOneWeightModule.tensor hN.isTypeOneWeightModule)
    (fun i => exists_pow_smul_eq_zero_of_tmul fun m n => ?_)
    fun i => exists_pow_smul_eq_zero_of_tmul fun m n => ?_
  · obtain ⟨r, hr⟩ := hM.exists_pow_e_smul_eq_zero i m
    obtain ⟨s, hs⟩ := hN.exists_pow_e_smul_eq_zero i n
    exact ⟨r + s, e_pow_smul_tmul_eq_zero hr hs (by omega)⟩
  · obtain ⟨r, hr⟩ := hM.exists_pow_f_smul_eq_zero i m
    obtain ⟨s, hs⟩ := hN.exists_pow_f_smul_eq_zero i n
    exact ⟨r + s, f_pow_smul_tmul_eq_zero hr hs (by omega)⟩

/-- **`O_int` is closed under tensor products.** -/
theorem InOint.tensor (hM : InOint D q M) (hN : InOint D q N) :
    InOint D q (Tensor K U M N) := by
  refine .mk (hM.isIntegrable.tensor hN.isIntegrable) fun t => ?_
  induction t using Tensor.inductionOn with
  | htmul m n =>
    obtain ⟨r, hr⟩ := hM.exists_list_prod_e_smul_eq_zero m
    obtain ⟨s, hs⟩ := hN.exists_list_prod_e_smul_eq_zero n
    exact ⟨r + s, fun w hw => list_prod_e_smul_tmul_eq_zero (S := Set.univ)
      (fun v _ hv => hr v hv) (fun v _ hv => hs v hv) w (by simp) (by omega)⟩
  | hadd t t' ht ht' =>
    obtain ⟨r, hr⟩ := ht
    obtain ⟨s, hs⟩ := ht'
    exact ⟨r + s, fun w hw => by
      rw [smul_add, list_prod_map_smul_eq_zero_of_le_length hr (by omega),
        list_prod_map_smul_eq_zero_of_le_length hs (by omega), add_zero]⟩

end TauCeti.QuantizedEnvelopingAlgebra
