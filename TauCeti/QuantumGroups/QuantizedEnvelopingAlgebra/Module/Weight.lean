/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.Algebra.Group.Action.List
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Transport
import TauCeti.Algebra.Module.Submodule.ISupRange
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Type-1 weight modules and integrable modules

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q` (and over `K`, compatibly). For a
weight `λ ∈ X`, the type-1 weight space `M_λ` consists of the vectors on which every `K_y` acts by
`q^⟨λ, y⟩`. A *type-1 weight module* is spanned by its weight spaces; it is *integrable along* a set
`S` of indices when, in addition, `Eᵢ` and `Fᵢ` act locally nilpotently for every `i ∈ S`, and
*integrable* when this holds for every `i`; and it lies in Kashiwara's category
`O_int` when, in addition, every vector is killed by all words of some fixed length in the `Eᵢ`.

The raising operator `Eᵢ` maps `M_λ` to `M_(λ+αᵢ)` and `Fᵢ` maps `M_λ` to `M_(λ-αᵢ)`. For a generic
parameter `q` (nonzero and not a root of unity) the sum of the weight spaces is direct, because
the pairing is perfect, so distinct weights give distinct characters `y ↦ q^⟨λ, y⟩` of `Y`. For
every `q`, the type-1 weight spaces are joint eigenspaces of the `K_y`, so a `U`-submodule meets
the sum of the weight spaces in the sum of its intersections with them; in particular every
`U`-submodule of a type-1 weight module is again one.

Images and sums of images of type-1 weight modules, modules integrable along `S`, integrable
modules and modules in `O_int` under `U`-linear maps are again of the same kind; in particular
these classes are closed under quotients and direct sums, and under submodules.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weightSpace`: the type-1 weight space `M_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule`: `M` is the sum of its `M_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrableAlong`: a type-1 weight module on which `Eᵢ`
  and `Fᵢ` act locally nilpotently for every `i` in a set `S`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable`: a type-1 weight module on which every `Eᵢ`
  and `Fᵢ` acts locally nilpotently, the case `S = Set.univ`.
* `TauCeti.QuantizedEnvelopingAlgebra.InOint`: an integrable module in which every vector is
  killed by all words of some length in the `Eᵢ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.isTypeOneWeightModule_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.isIntegrableAlong_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.isIntegrable_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.inOint_iff`: the defining properties, with the constructors
  `IsIntegrable.mk`, `InOint.mk` and projections such as
  `IsIntegrable.exists_pow_e_smul_eq_zero` and `InOint.exists_list_prod_e_smul_eq_zero`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.inOint_of_subsingleton`: with at most one simple
  root, every integrable module lies in `O_int`, for every `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.mem_weightSpace_of_repr_ne_zero`: the vectors of a basis of
  weight vectors that occur in a vector of weight `μ` have weight `μ`, for every `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.isTypeOneWeightModule_of_basis`: a module with a basis of
  weight vectors is a type-1 weight module, for every `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.zpow_pairing_ne_zero_of_mem_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.zpow_pairing_add_of_mem_weightSpace`: if `M_λ ≠ 0`, then
  `q^⟨λ, y⟩ ≠ 0` and `q^⟨λ + μ, y⟩ = q^⟨λ, y⟩ q^⟨μ, y⟩`, for every `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.e_smul_mem_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.f_smul_mem_weightSpace`: `Eᵢ M_λ ⊆ M_(λ+αᵢ)` and
  `Fᵢ M_λ ⊆ M_(λ-αᵢ)`, with the powers `e_pow_smul_mem_weightSpace`, `f_pow_smul_mem_weightSpace`
  and the divided powers `quantumDividedPower_e_smul_mem_weightSpace`,
  `quantumDividedPower_f_smul_mem_weightSpace`.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_f_smul_mem_weightSpace_reflection`:
  `Fᵢ^(p) M_λ ⊆ M_(sᵢλ)` for `p = ⟨λ, hᵢ⟩ ≥ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.list_prod_f_smul_mem_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.list_prod_quantumDividedPower_f_smul_mem_weightSpace`: a word
  in the `Fᵢ`, or in their divided powers, lowers the weight by the weight of the word.
* `TauCeti.QuantizedEnvelopingAlgebra.f_smul_quantumDividedPower_f_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.simpleK_smul_quantumDividedPower_f_smul`:
  `Fᵢ Fᵢ^(n) m = [n + 1] Fᵢ^(n+1) m` for every `m`, when `[n + 1] ≠ 0`, and
  `Kᵢ Fᵢ^(n) m = qᵢ^(⟨λ, hᵢ⟩ - 2n) Fᵢ^(n) m` for `m ∈ M_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_simpleK_smul_eq`,
  `TauCeti.QuantizedEnvelopingAlgebra.exists_simpleKInv_smul_eq`: if `qᵢ^⟨λ, hᵢ⟩` or
  `qᵢ^(-⟨λ, hᵢ⟩)` comes from a semiring `A`, then `Kᵢ` or `Kᵢ⁻¹` respectively acts on a
  vector of weight `λ` by a scalar from `A`.
* `TauCeti.QuantizedEnvelopingAlgebra.e_smul_f_pow_succ_smul`: `EᵢFᵢⁿ⁺¹` on `M_λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.iSupIndep_weightSpace`: for generic `q` the weight spaces
  are independent; `IsTypeOneWeightModule.isInternal_weightSpace`: a type-1 weight module is their
  direct sum.
* `TauCeti.QuantizedEnvelopingAlgebra.weight_eq_of_repr_ne_zero`: for generic `q`, let `b j` be a
  basis of vectors of weights `wt j`. If `b j` occurs in a vector of weight `μ`, then `wt j = μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.exists_mem_weightSpace_f_pow_smul_eq`:
  for generic `q`, a vector of weight `μ` in `Fᵢⁿ M` is the image of a vector of weight `μ + n αᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.toralBinomial_smul_mem_weightSpace`: the toral binomials
  preserve the weight spaces.
* `TauCeti.QuantizedEnvelopingAlgebra.toralBinomial_nsmul_smul_of_mem_weightSpace`: the binomial
  `[K_(d y); c choose n]` in `q^d` acts on `M_λ` by `[⟨λ, y⟩ + c choose n]_(q^d)`, when
  `[n]_(q^d)! ≠ 0`. For `d = dᵢ` and `y = hᵢ` this is the binomial `[Kᵢ; c choose n]` in `qᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.eq_weightSpace_of_iSup_eq_top`: for generic `q`, spanning
  submodules on which the `K_y` act by the characters of the weights are the weight spaces.
* `TauCeti.QuantizedEnvelopingAlgebra.simpleToralBinomial_succ_smul_eq_zero_of_coweight_eq_zero`:
  `[Kᵢ; 0 choose n + 1]` kills `M_λ` when `⟨λ, hᵢ⟩ = 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.inf_iSup_weightSpace`: a `U`-submodule meets `⨆ λ, M_λ` in
  `⨆ λ, (S ⊓ M_λ)`, for every `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.mem_of_forall_mem_e_smul_eq_zero`: in a
  type-1 weight module, the vectors killed by the `Eᵢ` with `i ∈ S` are sums of weight vectors
  killed by the same `Eᵢ`, for every `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.list_prod_e_smul_mem_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.list_prod_f_smul_mem_weightSpace`: words in the `Eᵢ` raise,
  and words in the `Fᵢ` lower, weights by the sum of the corresponding simple roots.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.map_smul_of_generators`: a `K`-linear
  map out of a type-1 weight module is `U`-linear if it commutes with the generators on weight
  vectors.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.exists_forall_list_prod_smul_eq_zero`:
  if long words in a family of elements of `U` kill every weight vector of a type-1 weight module,
  they kill every vector of it.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.map_mem_iSup_weightSpace`: a `U`-linear
  map sends a type-1 weight module into the span of the weight spaces.
* `LinearMap.comap_weightSpace_of_injective`: the preimage of a weight space under an injective
  `U`-linear map is the weight space.
* `TauCeti.QuantizedEnvelopingAlgebra.map_weightSpace_of_surjective`: a surjective `U`-linear map
  out of a type-1 weight module maps weight spaces onto weight spaces, for every `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.exists_mem_weightSpace_map_eq`: a weight
  vector in the image of a type-1 weight module lifts to a vector of the same weight.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.of_iSup_range`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrableAlong.of_iSup_range`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.of_iSup_range`,
  `TauCeti.QuantizedEnvelopingAlgebra.InOint.of_iSup_range`: closure under sums of images of
  `U`-linear maps, with the special cases `of_surjective` (quotients) and `directSum`, and
  `IsTypeOneWeightModule.prod` for the product of two type-1 weight modules.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.submodule`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrableAlong.submodule`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.submodule`,
  `TauCeti.QuantizedEnvelopingAlgebra.InOint.submodule`: closure under submodules.
* `TauCeti.QuantizedEnvelopingAlgebra.finite_range_weightSpace`: a finite-dimensional module has
  finitely many type-1 weight spaces, counted as subspaces, for every `q`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197.
* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485.
-/

public section

open Module DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

section Defs

variable (M : Type*) [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]


/-- The **type-1 weight space** `M_λ`: the vectors on which every `K_y` acts by `q^⟨λ, y⟩`. -/
def weightSpace (lam : X) : Submodule K M where
  carrier := {m | ∀ y, k D q y • m = q ^ D.pairing lam y • m}
  add_mem' {a b} ha hb y := by rw [smul_add, smul_add, ha y, hb y]
  zero_mem' y := by rw [smul_zero, smul_zero]
  smul_mem' c m hm y := by rw [smul_comm, hm y, smul_comm]

/-- A **type-1 weight module**: the type-1 weight spaces span `M`. -/
def IsTypeOneWeightModule : Prop := ⨆ lam : X, weightSpace D q M lam = ⊤

/-- A module **integrable along** a set `S` of indices: a type-1 weight module on which `Eᵢ` and
`Fᵢ` act locally nilpotently for every `i ∈ S`. -/
def IsIntegrableAlong (S : Set ι) : Prop :=
  IsTypeOneWeightModule D q M ∧
    ∀ i ∈ S, ∀ m : M, (∃ n : ℕ, e D q i ^ n • m = 0) ∧ ∃ n : ℕ, f D q i ^ n • m = 0

/-- An **integrable module** (Kashiwara 1993): a type-1 weight module on which every `Eᵢ`
and every `Fᵢ` acts locally nilpotently, that is, a module integrable along all indices. -/
def IsIntegrable : Prop :=
  IsIntegrableAlong D q M Set.univ

/-- Kashiwara's category **`O_int`** (Kashiwara 1995; Kashiwara 1993):
integrable modules in which every vector is killed by all words of some length in the `Eᵢ`.
Weight spaces may be infinite-dimensional. -/
def InOint : Prop :=
  IsIntegrable D q M ∧
    ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0

end Defs

variable {D q} {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- The defining property of `M_λ`. -/
@[simp]
theorem mem_weightSpace {lam : X} {m : M} :
    m ∈ weightSpace D q M lam ↔ ∀ y, k D q y • m = q ^ D.pairing lam y • m :=
  Iff.rfl

/-- The defining property of a type-1 weight module. -/
theorem isTypeOneWeightModule_iff :
    IsTypeOneWeightModule D q M ↔ ⨆ lam : X, weightSpace D q M lam = ⊤ :=
  Iff.rfl

/-- The defining property of a module integrable along `S`. -/
theorem isIntegrableAlong_iff {S : Set ι} :
    IsIntegrableAlong D q M S ↔ IsTypeOneWeightModule D q M ∧
      ∀ i ∈ S, ∀ m : M, (∃ n : ℕ, e D q i ^ n • m = 0) ∧ ∃ n : ℕ, f D q i ^ n • m = 0 :=
  Iff.rfl

/-- Integrable along all indices means integrable. -/
@[simp]
theorem isIntegrableAlong_univ : IsIntegrableAlong D q M Set.univ ↔ IsIntegrable D q M :=
  Iff.rfl

/-- Integrable along no index means being a type-1 weight module. -/
@[simp]
theorem isIntegrableAlong_empty :
    IsIntegrableAlong D q M ∅ ↔ IsTypeOneWeightModule D q M := by
  simp [isIntegrableAlong_iff]

/-- The defining property of an integrable module. -/
theorem isIntegrable_iff : IsIntegrable D q M ↔ IsTypeOneWeightModule D q M ∧
    ∀ i (m : M), (∃ n : ℕ, e D q i ^ n • m = 0) ∧ ∃ n : ℕ, f D q i ^ n • m = 0 := by
  simp [← isIntegrableAlong_univ, isIntegrableAlong_iff]

/-- The defining property of `O_int`. -/
theorem inOint_iff : InOint D q M ↔ IsIntegrable D q M ∧
    ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0 :=
  Iff.rfl

namespace IsIntegrableAlong

variable {S T : Set ι}

/-- A weight module on which `Eᵢ` and `Fᵢ` act locally nilpotently for every `i ∈ S` is integrable
along `S`. -/
theorem mk (h : IsTypeOneWeightModule D q M)
    (he : ∀ i ∈ S, ∀ m : M, ∃ n : ℕ, e D q i ^ n • m = 0)
    (hf : ∀ i ∈ S, ∀ m : M, ∃ n : ℕ, f D q i ^ n • m = 0) : IsIntegrableAlong D q M S :=
  ⟨h, fun i hi m => ⟨he i hi m, hf i hi m⟩⟩

/-- A module integrable along `S` is a type-1 weight module. -/
theorem isTypeOneWeightModule (h : IsIntegrableAlong D q M S) : IsTypeOneWeightModule D q M :=
  h.1

/-- In a module integrable along `S`, `Eᵢ` acts locally nilpotently for `i ∈ S`. -/
theorem exists_pow_e_smul_eq_zero (h : IsIntegrableAlong D q M S) {i : ι} (hi : i ∈ S) (m : M) :
    ∃ n : ℕ, e D q i ^ n • m = 0 :=
  (h.2 i hi m).1

/-- In a module integrable along `S`, `Fᵢ` acts locally nilpotently for `i ∈ S`. -/
theorem exists_pow_f_smul_eq_zero (h : IsIntegrableAlong D q M S) {i : ι} (hi : i ∈ S) (m : M) :
    ∃ n : ℕ, f D q i ^ n • m = 0 :=
  (h.2 i hi m).2

/-- A module integrable along `S` is integrable along every subset of `S`. -/
theorem mono (h : IsIntegrableAlong D q M S) (hST : T ⊆ S) : IsIntegrableAlong D q M T :=
  ⟨h.1, fun i hi => h.2 i (hST hi)⟩

end IsIntegrableAlong

/-- An integrable module is integrable along every set of indices. -/
theorem IsIntegrable.isIntegrableAlong (h : IsIntegrable D q M) (S : Set ι) :
    IsIntegrableAlong D q M S :=
  (isIntegrableAlong_univ.mpr h).mono (Set.subset_univ S)

/-- A weight module on which every `Eᵢ` and `Fᵢ` acts locally nilpotently is integrable. -/
theorem IsIntegrable.mk (h : IsTypeOneWeightModule D q M)
    (he : ∀ i (m : M), ∃ n : ℕ, e D q i ^ n • m = 0)
    (hf : ∀ i (m : M), ∃ n : ℕ, f D q i ^ n • m = 0) : IsIntegrable D q M :=
  IsIntegrableAlong.mk h (fun i _ => he i) fun i _ => hf i

/-- An integrable module is a type-1 weight module. -/
theorem IsIntegrable.isTypeOneWeightModule (h : IsIntegrable D q M) :
    IsTypeOneWeightModule D q M :=
  h.1

/-- In an integrable module, `Eᵢ` acts locally nilpotently. -/
theorem IsIntegrable.exists_pow_e_smul_eq_zero (h : IsIntegrable D q M) (i : ι) (m : M) :
    ∃ n : ℕ, e D q i ^ n • m = 0 :=
  IsIntegrableAlong.exists_pow_e_smul_eq_zero h (Set.mem_univ i) m

/-- In an integrable module, `Fᵢ` acts locally nilpotently. -/
theorem IsIntegrable.exists_pow_f_smul_eq_zero (h : IsIntegrable D q M) (i : ι) (m : M) :
    ∃ n : ℕ, f D q i ^ n • m = 0 :=
  IsIntegrableAlong.exists_pow_f_smul_eq_zero h (Set.mem_univ i) m

/-- An integrable module in which every vector is killed by all words of some length in the
`Eᵢ` lies in `O_int`. -/
theorem InOint.mk (h : IsIntegrable D q M)
    (he : ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0) :
    InOint D q M :=
  ⟨h, he⟩

/-- A module in `O_int` is integrable. -/
theorem InOint.isIntegrable (h : InOint D q M) : IsIntegrable D q M :=
  h.1

/-- With at most one simple root, every integrable module lies in `O_int`, for every `q`. -/
theorem IsIntegrable.inOint_of_subsingleton [Subsingleton ι] (hM : IsIntegrable D q M) :
    InOint D q M := by
  refine .mk hM fun m => ?_
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · exact ⟨1, fun w hw => by simp [Unique.eq_default w] at hw⟩
  · obtain ⟨l, hl⟩ := hM.exists_pow_e_smul_eq_zero i m
    exact ⟨l, fun w hw => list_prod_map_smul_eq_zero_of_pow_smul_eq_zero hl w
      (fun j _ => Set.mem_singleton_iff.mpr (Subsingleton.elim j i)) hw⟩

/-- In a module in `O_int`, every vector is killed by all words of some length in the `Eᵢ`. -/
theorem InOint.exists_list_prod_e_smul_eq_zero (h : InOint D q M) (m : M) :
    ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0 :=
  h.2 m

/-- Let `b` be a basis of weight vectors. If `b j` has a nonzero coefficient in a vector of weight
`μ`, then `b j` has weight `μ`. -/
theorem mem_weightSpace_of_repr_ne_zero {I : Type*} {b : Basis I K M}
    (hb : ∀ j, ∃ μ, b j ∈ weightSpace D q M μ) {μ : X} {m : M} (hm : m ∈ weightSpace D q M μ)
    {j : I} (hj : b.repr m j ≠ 0) : b j ∈ weightSpace D q M μ := by
  choose ν hν using hb
  have h : (fun y => q ^ D.pairing (ν j) y) = fun y => q ^ D.pairing μ y := by
    by_contra hne
    exact hj <| b.repr_eq_zero_of_weight_ne (f := fun y => Algebra.lsmul K K M (k D q y))
      (a := fun j y => q ^ D.pairing (ν j) y) (fun j y => mem_weightSpace.mp (hν j) y)
      (fun y => mem_weightSpace.mp hm y) hne
  exact mem_weightSpace.mpr fun y => by rw [mem_weightSpace.mp (hν j) y, congrFun h y]

/-- A module with a basis of weight vectors is a type-1 weight module, for every `q`. -/
theorem isTypeOneWeightModule_of_basis {I : Type*} (b : Basis I K M)
    (hb : ∀ j, ∃ μ, b j ∈ weightSpace D q M μ) : IsTypeOneWeightModule D q M := by
  rw [isTypeOneWeightModule_iff, eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨μ, hμ⟩ := hb j
  exact Submodule.mem_iSup_of_mem μ hμ

/-- If `M_λ` contains a nonzero vector, then `q^⟨λ, y⟩ ≠ 0` for every `y`, since `K_y` is
invertible. This holds for every `q`, also for `q = 0`. -/
theorem zpow_pairing_ne_zero_of_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    (hm0 : m ≠ 0) (y : Y) : q ^ D.pairing lam y ≠ 0 := fun h =>
  hm0 ((isUnit_k D q y).smul_eq_zero.mp (by rw [mem_weightSpace.mp hm y, h, zero_smul]))

/-- If `M_λ` contains a nonzero vector, then `q^⟨λ + μ, y⟩ = q^⟨λ, y⟩ q^⟨μ, y⟩` for every `μ` and
`y`. This holds for every `q`, also for `q = 0`. -/
theorem zpow_pairing_add_of_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    (hm0 : m ≠ 0) (mu : X) (y : Y) :
    q ^ D.pairing (lam + mu) y = q ^ D.pairing lam y * q ^ D.pairing mu y := by
  have h := zpow_pairing_ne_zero_of_mem_weightSpace hm hm0 y
  rw [map_add, LinearMap.add_apply]
  rcases eq_or_ne q 0 with rfl | hq
  · have h0 : D.pairing lam y = 0 := by
      by_contra h0
      exact h (zero_zpow _ h0)
    simp [h0]
  · exact zpow_add₀ hq _ _

/-- `Eᵢ` raises weights by `αᵢ`: `Eᵢ M_λ ⊆ M_(λ+αᵢ)`. -/
theorem e_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι) :
    e D q i • m ∈ weightSpace D q M (lam + D.root i) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  intro y
  rw [← mul_smul, k_mul_e, smul_assoc, mul_smul, hm y, smul_comm (e D q i), smul_smul]
  simp [zpow_add₀ hq, mul_comm]

/-- `Fᵢ` lowers weights by `αᵢ`: `Fᵢ M_λ ⊆ M_(λ-αᵢ)`. -/
theorem f_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι) :
    f D q i • m ∈ weightSpace D q M (lam - D.root i) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  intro y
  rw [← mul_smul, k_mul_f, smul_assoc, mul_smul, hm y, smul_comm (f D q i), smul_smul]
  simp [zpow_sub₀ hq, div_eq_mul_inv, mul_comm]

/-- `Eᵢⁿ` raises weights by `nαᵢ`. -/
theorem e_pow_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι)
    (n : ℕ) : e D q i ^ n • m ∈ weightSpace D q M (lam + n • D.root i) := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [pow_succ', mul_smul, succ_nsmul, ← add_assoc]
    exact e_smul_mem_weightSpace ih i

/-- `Fᵢⁿ` lowers weights by `nαᵢ`. -/
theorem f_pow_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι)
    (n : ℕ) : f D q i ^ n • m ∈ weightSpace D q M (lam - n • D.root i) := by
  induction n with
  | zero => simpa using hm
  | succ n ih =>
    rw [pow_succ', mul_smul, succ_nsmul, ← sub_sub]
    exact f_smul_mem_weightSpace ih i

/-- `Eᵢ^(n)` raises the weight by `n αᵢ`. -/
theorem quantumDividedPower_e_smul_mem_weightSpace {mu : X} {m : M} (hm : m ∈ weightSpace D q M mu)
    (i : ι) (n : ℕ) (d : K) :
    quantumDividedPower d (e D q i) n • m ∈ weightSpace D q M (mu + n • D.root i) := by
  rw [quantumDividedPower_def, smul_assoc]
  exact Submodule.smul_mem _ _ (e_pow_smul_mem_weightSpace hm i n)

/-- `Fᵢ^(n)` lowers the weight by `n αᵢ`. -/
theorem quantumDividedPower_f_smul_mem_weightSpace {mu : X} {m : M} (hm : m ∈ weightSpace D q M mu)
    (i : ι) (n : ℕ) (d : K) :
    quantumDividedPower d (f D q i) n • m ∈ weightSpace D q M (mu - n • D.root i) := by
  rw [quantumDividedPower_def, smul_assoc]
  exact Submodule.smul_mem _ _ (f_pow_smul_mem_weightSpace hm i n)

/-- If `p = ⟨μ, hᵢ⟩ ≥ 0`, then `Fᵢ^(p)` maps `M_μ` into `M_(sᵢμ)`. -/
theorem quantumDividedPower_f_smul_mem_weightSpace_reflection (i : ι) {mu : X}
    (h : 0 ≤ D.pairing mu (D.coroot i)) {x : M} (hx : x ∈ weightSpace D q M mu) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (D.pairing mu (D.coroot i)).toNat • x ∈
      weightSpace D q M (D.reflection i mu) := by
  rw [D.reflection_apply, ← Int.toNat_of_nonneg h, natCast_zsmul, Int.toNat_natCast]
  exact quantumDividedPower_f_smul_mem_weightSpace hx i _ _

/-- A vector killed by `Eᵢ` is killed by `Eᵢ^(r)` for `r > 0`. -/
theorem quantumDividedPower_e_succ_smul_eq_zero {i : ι} {m : M} (he : e D q i • m = 0) (r : ℕ)
    (d : K) : quantumDividedPower d (e D q i) (r + 1) • m = 0 :=
  quantumDividedPower_smul_eq_zero_of_le (N := 1) (by rwa [pow_one]) (Nat.le_add_left 1 r) d

/-- `Kᵢ` acts on `M_λ` by `qᵢ^⟨λ, hᵢ⟩`. -/
theorem simpleK_smul_of_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    (i : ι) : simpleK D q i • m = (q ^ D.symmetrizer i) ^ D.pairing lam (D.coroot i) • m := by
  rw [simpleK_def, mem_weightSpace.mp hm, D.simpleTorus_def, map_nsmul, nsmul_eq_mul,
    ← zpow_natCast, ← zpow_mul]

/-- `Kᵢ⁻¹` acts on `M_λ` by `qᵢ^(-⟨λ, hᵢ⟩)`. -/
theorem simpleKInv_smul_of_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    (i : ι) :
    simpleKInv D q i • m = (q ^ D.symmetrizer i) ^ (-D.pairing lam (D.coroot i)) • m := by
  rw [simpleKInv_def, mem_weightSpace.mp hm, D.simpleTorus_def, map_neg, map_nsmul, nsmul_eq_mul,
    ← zpow_natCast, ← zpow_mul, mul_neg]

/-- If `qᵢ^⟨λ, hᵢ⟩` comes from `A`, then `Kᵢ` acts on a vector of weight `λ` by a scalar from
`A`. -/
theorem exists_simpleK_smul_eq {A : Type*} [CommSemiring A] [Algebra A K] {i : ι} {lam : X}
    (hA : (q ^ D.symmetrizer i) ^ D.pairing lam (D.coroot i) ∈ Set.range (algebraMap A K)) {m : M}
    (hm : m ∈ weightSpace D q M lam) : ∃ a : A, simpleK D q i • m = algebraMap A K a • m := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨a, by rw [simpleK_smul_of_mem_weightSpace hm, ha]⟩

/-- If `qᵢ^(-⟨λ, hᵢ⟩)` comes from `A`, then `Kᵢ⁻¹` acts on a vector of weight `λ` by a scalar from
`A`. -/
theorem exists_simpleKInv_smul_eq {A : Type*} [CommSemiring A] [Algebra A K] {i : ι} {lam : X}
    (hA : (q ^ D.symmetrizer i) ^ (-D.pairing lam (D.coroot i)) ∈ Set.range (algebraMap A K))
    {m : M} (hm : m ∈ weightSpace D q M lam) :
    ∃ a : A, simpleKInv D q i • m = algebraMap A K a • m := by
  obtain ⟨a, ha⟩ := hA
  exact ⟨a, by rw [simpleKInv_smul_of_mem_weightSpace hm, ha]⟩

/-- `Fᵢ Fᵢ^(n) m = [n + 1]_d Fᵢ^(n+1) m` for every vector `m` of a module, where the divided powers
are those for a parameter `d` with `[n + 1]_d ≠ 0`. -/
theorem f_smul_quantumDividedPower_f_smul (i : ι) {d : K} {n : ℕ}
    (hn : quantumInteger d ((n : ℤ) + 1) ≠ 0) (m : M) :
    f D q i • quantumDividedPower d (f D q i) n • m =
      quantumInteger d ((n : ℤ) + 1) • quantumDividedPower d (f D q i) (n + 1) • m := by
  rw [quantumDividedPower_succ, smul_assoc, smul_inv_smul₀ hn, mul_smul]

/-- `Kᵢ` acts on `Fᵢ^(n) m`, for `m ∈ M_λ`, by `qᵢ^(⟨λ, hᵢ⟩ - 2n)`. The divided powers may be those
for any parameter `d`. -/
theorem simpleK_smul_quantumDividedPower_f_smul {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    (i : ι) (n : ℕ) (d : K) :
    simpleK D q i • quantumDividedPower d (f D q i) n • m =
      (q ^ D.symmetrizer i) ^ (D.pairing lam (D.coroot i) - 2 * n) •
        quantumDividedPower d (f D q i) n • m := by
  rw [simpleK_smul_of_mem_weightSpace (quantumDividedPower_f_smul_mem_weightSpace hm i n d) i]
  congr 2
  simp [mul_comm]

/-- When `⟨λ, hᵢ⟩ = 0`, the simple-coroot binomial `[Kᵢ; 0 choose n + 1]` kills `M_λ`. -/
theorem simpleToralBinomial_succ_smul_eq_zero_of_coweight_eq_zero {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) {i : ι} (hi : D.coweight lam i = 0) (n : ℕ) :
    simpleToralBinomial D q i (n + 1) • m = 0 := by
  have hk : k D q (D.simpleTorus i) • m = ((1 : Kˣ) : K) • m := by
    rw [mem_weightSpace.mp hm, D.simpleTorus_def, map_nsmul, ← D.coweight_def, hi, smul_zero,
      zpow_zero, Units.val_one]
  -- The value of `[Kᵢ; 0 choose n + 1]` at `Kᵢ = 1` has the factor `qᵢ^0 - qᵢ^0`.
  rw [simpleToralBinomial_def, toralBinomial_smul_of_k_smul D q hk,
    laurentEval_toralBinomialPolynomial, Finset.prod_range_succ']
  simp

/-- For `d ∈ ℕ`, the binomial `[K_(d y); c choose n]` in `q^d` acts on `M_μ` by the Gaussian
binomial `[⟨μ, y⟩ + c choose n]_(q^d)`, when `[n]_(q^d)! ≠ 0`. The Gaussian is the value at `q^d` of
a Laurent polynomial, so `q` is given as a unit `u`. As `Kᵢ = K_(dᵢ hᵢ)`
(`CartanDatum.simpleTorus_def`), the case `d = dᵢ`, `y = hᵢ` is the action of `[Kᵢ; c choose n]` in
`qᵢ`. -/
theorem toralBinomial_nsmul_smul_of_mem_weightSpace {u : Kˣ} (hu : (u : K) = q) {mu : X} {m : M}
    (hm : m ∈ weightSpace D q M mu) (d : ℕ) (y : Y) (c : ℤ) {n : ℕ}
    (hn : quantumFactorial (q ^ d) n ≠ 0) :
    toralBinomial D q (q ^ d) (d • y) c n • m =
      laurentEval (R := ℤ) (u ^ d) (signedLaurentQuantumBinomial (D.pairing mu y + c) n) • m := by
  subst hu
  have hk : k D (u : K) (d • y) • m = (((u ^ d) ^ D.pairing mu y : Kˣ) : K) • m := by
    rw [mem_weightSpace.mp hm, map_nsmul, nsmul_eq_mul, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, zpow_mul, zpow_natCast]
  rw [← Units.val_pow_eq_pow_val] at hn ⊢
  rw [toralBinomial_smul_of_k_smul D _ hk, laurentEval_zpow_toralBinomialPolynomial _ _ _ hn]

/-- The toral binomials preserve the weight spaces. -/
theorem toralBinomial_smul_mem_weightSpace {mu : X} {m : M} (hm : m ∈ weightSpace D q M mu)
    (u : K) (y : Y) (c : ℤ) (n : ℕ) :
    toralBinomial D q u y c n • m ∈ weightSpace D q M mu := by
  refine mem_weightSpace.mpr fun z => ?_
  rw [← mul_smul, (commute_k_toralBinomial D q z u y c n).eq, mul_smul, mem_weightSpace.mp hm z,
    smul_comm]

/-- **The commutation of `Eᵢ` with `Fᵢⁿ⁺¹`** on `M_λ`, `p = ⟨λ, hᵢ⟩`:
`Eᵢ Fᵢⁿ⁺¹ m = Fᵢⁿ⁺¹ Eᵢ m + [n + 1][p - n] Fᵢⁿ m`. -/
theorem e_smul_f_pow_succ_smul {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) (i : ι)
    (n : ℕ) :
    e D q i • f D q i ^ (n + 1) • m =
      f D q i ^ (n + 1) • e D q i • m +
        (quantumInteger (q ^ D.symmetrizer i) (n + 1) *
          quantumInteger (q ^ D.symmetrizer i) (D.pairing lam (D.coroot i) - n)) •
          f D q i ^ n • m := by
  have h := congrArg (· • m) (e_mul_f_pow_succ_sub (D := D) (q := q) i n)
  simp only [sub_smul, mul_smul, smul_assoc, smul_sub, simpleK_smul_of_mem_weightSpace hm,
    simpleKInv_smul_of_mem_weightSpace hm] at h
  rw [← sub_eq_iff_eq_add', h]
  simp only [smul_comm (f D q i ^ n) (_ : K), smul_smul, ← sub_smul]
  congr 1
  rcases eq_or_ne (q ^ D.symmetrizer i) 0 with ht | ht
  · simp [ht, quantumInteger_def]
  rw [quantumInteger_def _ (_ - _), ← zpow_add₀ ht, ← zpow_add₀ ht, div_eq_mul_inv]
  ring_nf

omit [DecidableEq ι] in
/-- For a generic parameter `q`, distinct weights give distinct characters `y ↦ q^⟨λ, y⟩` of `Y`,
since the pairing is perfect. -/
theorem injective_zpow_pairing (hq : IsGenericQuantumParameter q) :
    Function.Injective fun (lam : X) (y : Y) => q ^ D.pairing lam y := by
  intro a b hab
  refine (LinearMap.IsPerfPair.bijective_left D.pairing).injective (LinearMap.ext fun y => ?_)
  exact hq.zpow_injective (congrFun hab y)

/-- The type-1 weight space `M_λ` is the joint eigenspace of the operators `K_y` with eigenvalues
`q^⟨λ, y⟩`. -/
theorem weightSpace_eq_iInf_eigenspace (lam : X) :
    weightSpace D q M lam =
      ⨅ y, Module.End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (q ^ D.pairing lam y) := by
  ext m
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, DistribSMul.toLinearMap_apply,
    mem_weightSpace]

/-- A finite-dimensional module has only finitely many type-1 weight spaces, counted as subspaces,
for every `q`. -/
theorem finite_range_weightSpace [Module.Finite K M] : (Set.range (weightSpace D q M)).Finite := by
  have h : {χ : Y → K | ⨅ y, Module.End.eigenspace
      (DistribSMul.toLinearMap K M (k D q y)) (χ y) ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep
      (iSupIndep_iInf_eigenspace fun y => DistribSMul.toLinearMap K M (k D q y))
  refine ((h.image fun χ => ⨅ y, Module.End.eigenspace
    (DistribSMul.toLinearMap K M (k D q y)) (χ y)).insert ⊥).subset ?_
  rintro _ ⟨lam, rfl⟩
  rcases eq_or_ne (weightSpace D q M lam) ⊥ with h0 | h0
  · exact Or.inl h0
  · rw [weightSpace_eq_iInf_eigenspace] at h0
    exact Or.inr ⟨_, h0, (weightSpace_eq_iInf_eigenspace lam).symm⟩

/-- For a generic parameter `q`, the type-1 weight spaces are independent: the sum
`⨆ λ, M_λ` is direct. -/
theorem iSupIndep_weightSpace (hq : IsGenericQuantumParameter q) :
    iSupIndep (weightSpace D q M) := by
  let g : Y → End K M := fun y => DistribSMul.toLinearMap K M (k D q y)
  have hcomm (y z : Y) : Commute (g y) (g z) := LinearMap.ext fun m => by
    simp [g, ← mul_smul, add_comm]
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo g
    fun y z φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm z y) φ
  refine (hind.comp (injective_zpow_pairing (D := D) hq)).mono fun lam => ?_
  rw [weightSpace_eq_iInf_eigenspace, Function.comp_apply]
  exact iInf_mono fun y => Module.End.eigenspace_le_maxGenEigenspace

/-- For generic `q`, submodules `G λ` that span `M`, with `K_y` acting on `G λ` by `q^⟨λ, y⟩`, are
the type-1 weight spaces of `M`. -/
theorem eq_weightSpace_of_iSup_eq_top (hq : IsGenericQuantumParameter q) {G : X → Submodule K M}
    (hG : ⨆ lam, G lam = ⊤)
    (hk : ∀ lam y, ∀ m ∈ G lam, k D q y • m = q ^ D.pairing lam y • m) :
    G = weightSpace D q M := by
  funext lam
  rw [weightSpace_eq_iInf_eigenspace]
  refine (iInf_eigenspace_eq_of_iSup_eq_top _ (fun mu => ?_) hG
    (injective_zpow_pairing (D := D) hq) lam).symm
  rw [← weightSpace_eq_iInf_eigenspace]
  exact fun m hm => mem_weightSpace.mpr fun y => hk mu y m hm

/-- For a generic parameter `q`, a type-1 weight module is the direct sum of its weight spaces. -/
theorem IsTypeOneWeightModule.isInternal_weightSpace [DecidableEq X]
    (h : IsTypeOneWeightModule D q M) (hq : IsGenericQuantumParameter q) :
    DirectSum.IsInternal (weightSpace D q M) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace hq)
    (isTypeOneWeightModule_iff.mp h)

/-- Let `b` be a basis of weight vectors, where `b j` has weight `wt j`, and let `q` be generic. If
`b j` has a nonzero coefficient in a vector of weight `μ`, then `wt j = μ`. -/
theorem weight_eq_of_repr_ne_zero (hq : IsGenericQuantumParameter q) {I : Type*} {b : Basis I K M}
    {wt : I → X} (hb : ∀ j, b j ∈ weightSpace D q M (wt j)) {μ : X} {m : M}
    (hm : m ∈ weightSpace D q M μ) {j : I} (hj : b.repr m j ≠ 0) : wt j = μ := by
  by_contra hne
  exact b.ne_zero j <| Submodule.disjoint_def.1
    ((iSupIndep_weightSpace (D := D) (M := M) hq).pairwiseDisjoint hne) _ (hb j)
      (mem_weightSpace_of_repr_ne_zero (fun l => ⟨wt l, hb l⟩) hm hj)

/-- In a type-1 weight module over generic `q`, a vector of weight `μ` in `Fᵢⁿ M` is the image of a
vector of weight `μ + n αᵢ`. -/
theorem IsTypeOneWeightModule.exists_mem_weightSpace_f_pow_smul_eq
    (hM : IsTypeOneWeightModule D q M) (hq : IsGenericQuantumParameter q) {i : ι} {n : ℕ} {μ : X}
    {m : M} (hm : m ∈ weightSpace D q M μ)
    (hmn : m ∈ LinearMap.range (Algebra.lsmul K K M (f D q i ^ n))) :
    ∃ m' ∈ weightSpace D q M (μ + n • D.root i), f D q i ^ n • m' = m := by
  classical
  let _ := (hM.isInternal_weightSpace hq).chooseDecomposition
  have hF : LinearMap.IsHomogeneous (Algebra.lsmul K K M (f D q i ^ n)) (weightSpace D q M)
      (weightSpace D q M) (-(n • D.root i)) := LinearMap.isHomogeneous_def.2 fun ν z hz => by
    rw [← sub_eq_add_neg]
    exact f_pow_smul_mem_weightSpace hz i n
  have hm' : m ∈ (weightSpace D q M (μ + n • D.root i)).map
      (Algebra.lsmul K K M (f D q i ^ n)) := by
    rw [hF.map_piece_eq_inf_range, add_neg_cancel_right]
    exact ⟨hm, hmn⟩
  exact Submodule.mem_map.1 hm'

/-- A `U`-submodule `S` meets the sum of the type-1 weight spaces in the sum of its intersections
with them, for every `q`. -/
theorem inf_iSup_weightSpace (S : Submodule (QuantizedEnvelopingAlgebra D q) M) :
    S.restrictScalars K ⊓ ⨆ lam, weightSpace D q M lam =
      ⨆ lam, S.restrictScalars K ⊓ weightSpace D q M lam := by
  simp_rw [weightSpace_eq_iInf_eigenspace]
  exact (S.restrictScalars K).inf_iSup_iInf_eigenspace (fun y _ hx => S.smul_mem (k D q y) hx)
    fun lam y => q ^ D.pairing lam y

/-- In a type-1 weight module, let `P` be a subspace that contains all weight vectors killed by the
`Eᵢ` with `i ∈ S`. Then `P` contains all vectors killed by these `Eᵢ`, since their weight components
are killed by the same `Eᵢ`. Here `q` is arbitrary. -/
theorem IsTypeOneWeightModule.mem_of_forall_mem_e_smul_eq_zero (h : IsTypeOneWeightModule D q M)
    {S : Set ι} {P : Submodule K M}
    (hP : ∀ lam, ∀ m ∈ weightSpace D q M lam, (∀ i ∈ S, e D q i • m = 0) → m ∈ P) {m : M}
    (hm : ∀ i ∈ S, e D q i • m = 0) : m ∈ P := by
  let N : Submodule K M := ⨅ i ∈ S, LinearMap.ker (DistribSMul.toLinearMap K M (e D q i))
  have hN {n : M} : n ∈ N ↔ ∀ i ∈ S, e D q i • n = 0 := by simp [N]
  -- `N` is stable under the `K_y`, so it is the sum of its intersections with the weight spaces.
  have hstable (y : Y) : Set.MapsTo (DistribSMul.toLinearMap K M (k D q y)) N N := fun n hn =>
    hN.mpr fun i hi => by
      rw [DistribSMul.toLinearMap_apply, ← mul_smul, e_mul_k, smul_assoc, mul_smul, hN.mp hn i hi,
        smul_zero, smul_zero]
  have hsum := N.inf_iSup_iInf_eigenspace hstable fun lam y => q ^ D.pairing lam y
  simp_rw [← weightSpace_eq_iInf_eigenspace, isTypeOneWeightModule_iff.mp h, inf_top_eq] at hsum
  have hle : N ≤ P := hsum.le.trans (iSup_le fun lam n hn => hP lam n hn.2 (hN.mp hn.1))
  exact hle (hN.mpr hm)

/-! ### Highest-weight vectors -/

section HighestWeight

local notation "H" => Half (cartanBraiding D q) (cartanBraiding_symm D q)

/-- An `F`-word lowers weights by the sum of the corresponding simple roots:
`Fᵢ₁ ⋯ Fᵢₙ M_λ ⊆ M_(λ - (αᵢ₁ + ⋯ + αᵢₙ))`. -/
theorem list_prod_f_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    (w : List ι) : (w.map (f D q)).prod • m ∈ weightSpace D q M (lam - (w.map D.root).sum) := by
  induction w with
  | nil => simpa using hm
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, mul_smul, List.sum_cons]
    rw [add_comm, ← sub_sub]
    exact f_smul_mem_weightSpace ih i

/-- The word `F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ)` in the divided powers lowers the weight by
`n₁ α_(i₁) + ⋯ + nₖ α_(iₖ)`. -/
theorem list_prod_quantumDividedPower_f_smul_mem_weightSpace {mu : X} {m : M}
    (hm : m ∈ weightSpace D q M mu) (d : ι → K) (l : List (ι × ℕ)) :
    (l.map fun p => quantumDividedPower (d p.1) (f D q p.1) p.2).prod • m ∈
      weightSpace D q M (mu - (l.map fun p => p.2 • D.root p.1).sum) := by
  induction l with
  | nil => simpa using hm
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, mul_smul, List.sum_cons]
    rw [add_comm, ← sub_sub]
    exact quantumDividedPower_f_smul_mem_weightSpace ih p.1 p.2 _

/-- An `E`-word raises weights by the sum of the corresponding simple roots:
`Eᵢ₁ ⋯ Eᵢₙ M_λ ⊆ M_(λ + (αᵢ₁ + ⋯ + αᵢₙ))`. -/
theorem list_prod_e_smul_mem_weightSpace {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    (w : List ι) : (w.map (e D q)).prod • m ∈ weightSpace D q M (lam + (w.map D.root).sum) := by
  induction w with
  | nil => simpa using hm
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, mul_smul, List.sum_cons]
    rw [add_comm (D.root i), ← add_assoc]
    exact e_smul_mem_weightSpace ih i

/-- An element `z⁺` of the positive half acts on a vector killed by every `Eᵢ` by the scalar
`ε(z)`, the augmentation of `z`. -/
theorem positiveHalf_smul_of_forall_e_smul_eq_zero {m : M} (hm : ∀ i, e D q i • m = 0)
    (z : H) :
    positiveHalf D q z • m = halfAugmentation _ _ z • m := by
  obtain ⟨z, rfl⟩ := halfMk_surjective _ _ z
  rw [positiveHalf_halfMk, halfAugmentation_halfMk]
  induction z using FreeAlgebra.induction with
  | grade0 c => simp [algebraMap_smul]
  | grade1 i => simp [hm, FreeAlgebra.algebraMapInv]
  | mul a b ha hb => rw [map_mul, mul_smul, hb, smul_comm, ha, map_mul, mul_comm, mul_smul]
  | add a b ha hb => rw [map_add, add_smul, ha, hb, map_add, add_smul]

/-- `Fᵢ^(n+1)` applied to a highest-weight vector of weight `λ`, followed by `Eᵢ`, is `Fᵢⁿ`
times the sum `Σ_(t ≤ n) [⟨λ, hᵢ⟩ - 2t]ᵢ`, where `[a]ᵢ = (qᵢ^a - qᵢ^(-a)) / (qᵢ - qᵢ⁻¹)`. -/
private theorem e_smul_f_pow_succ_smul_eq_sum {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    {i : ι} (he : e D q i • m = 0) (n : ℕ) :
    e D q i • (f D q i ^ (n + 1) • m) =
      (∑ t ∈ Finset.range (n + 1), (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ *
        ((q ^ D.symmetrizer i) ^ (D.coweight lam i - 2 * t) -
          (q ^ D.symmetrizer i) ^ (-(D.coweight lam i - 2 * t)))) •
        (f D q i ^ n • m) := by
  set qi := q ^ D.symmetrizer i
  set c := D.coweight lam i
  -- `K_(s dᵢhᵢ)` acts on `Fᵢᵗ m` by `qᵢ^(s(⟨λ, hᵢ⟩ - 2t))`.
  have hK (t : ℕ) (s : ℤ) : k D q (s • D.simpleTorus i) • (f D q i ^ t • m) =
      qi ^ (s * (c - 2 * t)) • (f D q i ^ t • m) := by
    have hw := list_prod_f_smul_mem_weightSpace hm (List.replicate t i)
    simp only [List.map_replicate, List.prod_replicate, List.sum_replicate] at hw
    rw [mem_weightSpace.mp hw (s • D.simpleTorus i),
      show qi = q ^ (D.symmetrizer i : ℤ) from (zpow_natCast _ _).symm, ← zpow_mul]
    congr 2
    simp only [map_sub, map_nsmul, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
      CartanDatum.simpleTorus_def, map_nsmul, D.pairing_root_coroot_self, c,
      CartanDatum.coweight_def, smul_eq_mul, nsmul_eq_mul]
    ring
  have hstep (t : ℕ) : e D q i • (f D q i • (f D q i ^ t • m)) =
      f D q i • (e D q i • (f D q i ^ t • m)) + ((qi - qi⁻¹)⁻¹ *
        (qi ^ (c - 2 * t) - qi ^ (-(c - 2 * t)))) • (f D q i ^ t • m) := by
    have h := e_mul_f_sub_f_mul_e_self D q i
    rw [sub_eq_iff_eq_add'] at h
    have h1 := hK t 1
    have h2 := hK t (-1)
    rw [one_smul, one_mul] at h1
    rw [neg_smul, one_smul, neg_one_mul] at h2
    have h3 : e D q i • (f D q i • (f D q i ^ t • m)) = (f D q i * e D q i) • (f D q i ^ t • m) +
        ((qi - qi⁻¹)⁻¹ • (simpleK D q i - simpleKInv D q i)) • (f D q i ^ t • m) := by
      rw [← mul_smul, h, add_smul]
    rw [h3, smul_assoc, sub_smul, simpleK_def, simpleKInv_def, h1, h2, ← sub_smul]
    simp only [mul_smul]
  induction n with
  | zero =>
    simpa [he] using hstep 0
  | succ n ih =>
    rw [pow_succ', mul_smul, hstep, ih, smul_comm, Finset.sum_range_succ (n := n + 1), add_smul,
      ← mul_smul (f D q i), ← pow_succ']

/-- A **singular vector**: if `m ∈ M_λ` is killed by every `Eⱼ` and `⟨λ, hᵢ⟩ = n`, then
`Fᵢ^(n+1) m` is again killed by every `Eⱼ`. -/
theorem e_smul_f_pow_succ_smul_eq_zero {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam)
    (he : ∀ j, e D q j • m = 0) {i : ι} {n : ℕ} (hn : D.coweight lam i = n) (j : ι) :
    e D q j • (f D q i ^ (n + 1) • m) = 0 := by
  rcases eq_or_ne j i with rfl | hji
  · rw [e_smul_f_pow_succ_smul_eq_sum hm (he j), hn, ← Finset.mul_sum, Finset.sum_sub_distrib]
    suffices h : ∑ t ∈ Finset.range (n + 1), (q ^ D.symmetrizer j) ^ ((n : ℤ) - 2 * t) =
        ∑ t ∈ Finset.range (n + 1), (q ^ D.symmetrizer j) ^ (-((n : ℤ) - 2 * t)) by
      rw [h, sub_self, mul_zero, zero_smul]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun t ht => ?_
    have : ((n + 1 - 1 - t : ℕ) : ℤ) = n - t := by
      have := Finset.mem_range.mp ht
      omega
    rw [this]
    congr 1
    ring
  · rw [← mul_smul, ((commute_e_f D q hji).pow_right _).eq, mul_smul, he j, smul_zero]

end HighestWeight

/-! ### Closure properties -/

section Closure

variable {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]

/-- A `U`-linear map sends `M_λ` into `N_λ`. -/
theorem map_mem_weightSpace (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) : g m ∈ weightSpace D q N lam := fun y => by
  rw [← map_smul, hm y, g.map_smul_of_tower]

/-- A `U`-linear map sends a type-1 weight module into the span of the weight spaces. -/
theorem IsTypeOneWeightModule.map_mem_iSup_weightSpace (hN : IsTypeOneWeightModule D q N)
    (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M) (x : N) :
    g x ∈ ⨆ lam, weightSpace D q M lam := by
  have hx : x ∈ ⨆ lam, weightSpace D q N lam :=
    isTypeOneWeightModule_iff.mp hN ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem lam x hx => exact Submodule.mem_iSup_of_mem lam (map_mem_weightSpace g hx)
  | zero => simp
  | add x x' _ _ h h' => simpa using add_mem h h'

/-- An injective `U`-linear map `g` identifies weight spaces: `g⁻¹(M_λ) = N_λ`. -/
theorem _root_.LinearMap.comap_weightSpace_of_injective (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Injective g) (lam : X) :
    (weightSpace D q M lam).comap (g.restrictScalars K) = weightSpace D q N lam := by
  ext n
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
  refine ⟨fun hn => mem_weightSpace.mpr fun y => hg ?_, map_mem_weightSpace g⟩
  rw [map_smul, g.map_smul_of_tower]
  exact mem_weightSpace.mp hn y

/-- The joint eigenspaces of the torus operators span every type-1 weight module. -/
theorem IsTypeOneWeightModule.iSup_iInf_eigenspace_eq_top (hM : IsTypeOneWeightModule D q M) :
    (⨆ χ : Y → K, ⨅ y, Module.End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (χ y)) =
      ⊤ := by
  rw [eq_top_iff, ← isTypeOneWeightModule_iff.mp hM]
  refine iSup_le fun mu => ?_
  rw [weightSpace_eq_iInf_eigenspace]
  exact le_iSup (fun χ : Y → K =>
    ⨅ y, Module.End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (χ y)) _

/-- A surjective `U`-linear map out of a type-1 weight module is surjective on every type-1 weight
space, for every `q`. -/
theorem map_weightSpace_of_surjective (hM : IsTypeOneWeightModule D q M)
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (hg : Function.Surjective g) (lam : X) :
    (weightSpace D q M lam).map (g.restrictScalars K) = weightSpace D q N lam := by
  have hgK : Function.Surjective (g.restrictScalars K) := by
    simpa only [LinearMap.coe_restrictScalars] using hg
  rw [weightSpace_eq_iInf_eigenspace, weightSpace_eq_iInf_eigenspace]
  refine map_iInf_eigenspace_eq_of_intertwine hgK (fun y m => ?_)
    hM.iSup_iInf_eigenspace_eq_top fun y => q ^ D.pairing lam y
  simp only [DistribSMul.toLinearMap_apply, LinearMap.restrictScalars_apply, map_smul]

/-- A weight vector in the image of a `U`-linear map out of a type-1 weight module is the image of
a vector of the same weight, for every `q`. The map need not be surjective. -/
theorem IsTypeOneWeightModule.exists_mem_weightSpace_map_eq (hM : IsTypeOneWeightModule D q M)
    {g : M →ₗ[QuantizedEnvelopingAlgebra D q] N} {lam : X} {n : N}
    (hn : n ∈ weightSpace D q N lam) (hng : n ∈ LinearMap.range g) :
    ∃ m ∈ weightSpace D q M lam, g m = n := by
  have h : (⟨n, hng⟩ : LinearMap.range g) ∈ weightSpace D q (LinearMap.range g) lam := by
    rw [← (LinearMap.range g).subtype.comap_weightSpace_of_injective Subtype.val_injective lam]
    exact hn
  rw [← map_weightSpace_of_surjective hM g.rangeRestrict g.surjective_rangeRestrict lam] at h
  obtain ⟨m, hm, hmn⟩ := Submodule.mem_map.mp h
  exact ⟨m, hm, congrArg Subtype.val hmn⟩

/-- Let `σ` be a ring endomorphism of `U` which is semilinear along an endomorphism `τ` of `K` with
`τ q = q⁻¹`, and which inverts the `K_y`. A map of `U`-modules which is semilinear along `σ` sends
`M_λ` into `N_λ`. -/
theorem map_mem_weightSpace_of_semilinear
    {σ : QuantizedEnvelopingAlgebra D q →+* QuantizedEnvelopingAlgebra D q} {τ : K →+* K}
    (hτ : τ q = q⁻¹) (hc : ∀ c, σ (algebraMap K _ c) = algebraMap K _ (τ c))
    (hk : ∀ y, σ (k D q y) = k D q (-y)) (g : M →ₛₗ[σ] N) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) : g m ∈ weightSpace D q N lam := fun y => by
  simpa [hk, hτ, LinearMap.map_smulₛₗ_of_tower_of_map_algebraMap hc] using congrArg g (hm (-y))

/-- If every weight vector is killed by all long words in a family `x : κ → U`, then so is every
vector of a type-1 weight module. -/
theorem IsTypeOneWeightModule.exists_forall_list_prod_smul_eq_zero
    (hM : IsTypeOneWeightModule D q M) {κ : Type*} (x : κ → QuantizedEnvelopingAlgebra D q)
    (hx : ∀ lam, ∀ m ∈ weightSpace D q M lam,
      ∃ l : ℕ, ∀ w : List κ, l ≤ w.length → (w.map x).prod • m = 0) (m : M) :
    ∃ l : ℕ, ∀ w : List κ, l ≤ w.length → (w.map x).prod • m = 0 := by
  have hm : m ∈ ⨆ lam, weightSpace D q M lam :=
    (isTypeOneWeightModule_iff.mp hM).symm ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | mem lam m hm => exact hx lam m hm
  | zero => exact ⟨0, fun _ _ => smul_zero _⟩
  | add m n _ _ hm hn =>
    obtain ⟨l, hl⟩ := hm
    obtain ⟨l', hl'⟩ := hn
    exact ⟨max l l', fun w hw => by
      rw [smul_add, hl w (le_of_max_le_left hw), hl' w (le_of_max_le_right hw), add_zero]⟩

/-- A `K`-linear map from a type-1 weight module to a `U`-module is `U`-linear if it commutes with
the generators on weight vectors. -/
theorem IsTypeOneWeightModule.map_smul_of_generators (hM : IsTypeOneWeightModule D q M)
    {T : M →ₗ[K] N}
    (hk : ∀ lam, ∀ m ∈ weightSpace D q M lam, ∀ y, T (k D q y • m) = k D q y • T m)
    (he : ∀ lam, ∀ m ∈ weightSpace D q M lam, ∀ i, T (e D q i • m) = e D q i • T m)
    (hf : ∀ lam, ∀ m ∈ weightSpace D q M lam, ∀ i, T (f D q i • m) = f D q i • T m)
    (u : QuantizedEnvelopingAlgebra D q) (m : M) : T (u • m) = u • T m := by
  have key (u : QuantizedEnvelopingAlgebra D q)
      (h : ∀ lam, ∀ m ∈ weightSpace D q M lam, T (u • m) = u • T m) (m : M) :
      T (u • m) = u • T m :=
    LinearMap.congr_fun (Submodule.hom_ext_of_iSup_eq_top (isTypeOneWeightModule_iff.mp hM)
      (f := T ∘ₗ DistribSMul.toLinearMap K M u) (g := DistribSMul.toLinearMap K N u ∘ₗ T) h) m
  induction u using QuantizedEnvelopingAlgebra.induction generalizing m with
  | algebraMap' c => simp only [algebraMap_smul, map_smul]
  | e i => exact key _ (fun lam m hm => he lam m hm i) m
  | f i => exact key _ (fun lam m hm => hf lam m hm i) m
  | k y => exact key _ (fun lam m hm => hk lam m hm y) m
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | mul a b ha hb => rw [mul_smul, ha, hb, mul_smul]

variable {α : Type*} {P : α → Type*} [∀ a, AddCommGroup (P a)] [∀ a, Module K (P a)]
  [∀ a, Module (QuantizedEnvelopingAlgebra D q) (P a)]
  [∀ a, IsScalarTower K (QuantizedEnvelopingAlgebra D q) (P a)]
  (g : ∀ a, P a →ₗ[QuantizedEnvelopingAlgebra D q] M)

/-- A module spanned by the images of `U`-linear maps out of type-1 weight modules is a type-1
weight module. -/
theorem IsTypeOneWeightModule.of_iSup_range (hg : ⨆ a, LinearMap.range (g a) = ⊤)
    (hP : ∀ a, IsTypeOneWeightModule D q (P a)) : IsTypeOneWeightModule D q M := by
  refine Submodule.eq_top_iff'.mpr fun m => ?_
  induction m using iSup_range_induction g hg with
  | image a x => exact (hP a).map_mem_iSup_weightSpace (g a) x
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy

/-- A module spanned by the images of `U`-linear maps out of modules integrable along `S` is
integrable along `S`. -/
theorem IsIntegrableAlong.of_iSup_range {S : Set ι} (hg : ⨆ a, LinearMap.range (g a) = ⊤)
    (hP : ∀ a, IsIntegrableAlong D q (P a) S) : IsIntegrableAlong D q M S :=
  .mk (.of_iSup_range g hg fun a => (hP a).isTypeOneWeightModule)
    (fun _ hi => exists_pow_smul_eq_zero_of_iSup_range g hg fun a =>
      (hP a).exists_pow_e_smul_eq_zero hi)
    (fun _ hi => exists_pow_smul_eq_zero_of_iSup_range g hg fun a =>
      (hP a).exists_pow_f_smul_eq_zero hi)

/-- A module spanned by the images of `U`-linear maps out of integrable modules is integrable. -/
theorem IsIntegrable.of_iSup_range (hg : ⨆ a, LinearMap.range (g a) = ⊤)
    (hP : ∀ a, IsIntegrable D q (P a)) : IsIntegrable D q M :=
  IsIntegrableAlong.of_iSup_range g hg hP

/-- A module spanned by the images of `U`-linear maps out of modules in `O_int` lies in
`O_int`. -/
theorem InOint.of_iSup_range (hg : ⨆ a, LinearMap.range (g a) = ⊤)
    (hP : ∀ a, InOint D q (P a)) : InOint D q M := by
  refine .mk (.of_iSup_range g hg fun a => (hP a).isIntegrable) fun m => ?_
  suffices ∃ l : ℕ, ∀ w : List ι, l ≤ w.length → (w.map (e D q)).prod • m = 0 from
    this.imp fun l h w hw => h w hw.ge
  induction m using iSup_range_induction g hg with
  | image a x =>
    obtain ⟨l, hl⟩ := (hP a).exists_list_prod_e_smul_eq_zero x
    exact ⟨l, fun w hw => by
      rw [← map_smul, list_prod_map_smul_eq_zero_of_le_length hl hw, map_zero]⟩
  | zero => exact ⟨0, fun w _ => smul_zero _⟩
  | add x y hx hy =>
    obtain ⟨l, hl⟩ := hx
    obtain ⟨l', hl'⟩ := hy
    exact ⟨l + l', fun w hw => by rw [smul_add, hl w (by omega), hl' w (by omega), add_zero]⟩

/-! #### Quotients, direct sums and submodules -/

/-- The target of a surjective `U`-linear map out of a type-1 weight module (a quotient) is a
type-1 weight module. -/
theorem IsTypeOneWeightModule.of_surjective (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Surjective g) (h : IsTypeOneWeightModule D q N) :
    IsTypeOneWeightModule D q M :=
  .of_iSup_range (P := fun _ : Unit => N) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.mpr hg]) fun _ => h

/-- The target of a surjective `U`-linear map out of a module integrable along `S` is integrable
along `S`. -/
theorem IsIntegrableAlong.of_surjective {S : Set ι}
    (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M) (hg : Function.Surjective g)
    (h : IsIntegrableAlong D q N S) : IsIntegrableAlong D q M S :=
  .of_iSup_range (P := fun _ : Unit => N) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.mpr hg]) fun _ => h

/-- The target of a surjective `U`-linear map out of an integrable module is integrable. -/
theorem IsIntegrable.of_surjective (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Surjective g) (h : IsIntegrable D q N) : IsIntegrable D q M :=
  IsIntegrableAlong.of_surjective g hg h

/-- The target of a surjective `U`-linear map out of a module in `O_int` lies in `O_int`. -/
theorem InOint.of_surjective (g : N →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Surjective g) (h : InOint D q N) : InOint D q M :=
  .of_iSup_range (P := fun _ : Unit => N) (fun _ => g)
    (by rw [iSup_const, LinearMap.range_eq_top.mpr hg]) fun _ => h

/-- Being a type-1 weight module depends only on the isomorphism class of the module. -/
theorem isTypeOneWeightModule_congr (g : N ≃ₗ[QuantizedEnvelopingAlgebra D q] M) :
    IsTypeOneWeightModule D q N ↔ IsTypeOneWeightModule D q M :=
  ⟨.of_surjective g.toLinearMap g.surjective,
    .of_surjective g.symm.toLinearMap g.symm.surjective⟩

/-- A direct sum of type-1 weight modules is a type-1 weight module. -/
theorem IsTypeOneWeightModule.directSum
    (h : ∀ a, IsTypeOneWeightModule D q (P a)) : IsTypeOneWeightModule D q (⨁ a, P a) :=
  open scoped Classical in
  .of_iSup_range _ (DFinsupp.iSup_range_lsingle (R := QuantizedEnvelopingAlgebra D q)) h

/-- The product of two type-1 weight modules is a type-1 weight module. -/
theorem IsTypeOneWeightModule.prod (hM : IsTypeOneWeightModule D q M)
    (hN : IsTypeOneWeightModule D q N) : IsTypeOneWeightModule D q (M × N) := by
  rw [isTypeOneWeightModule_iff, eq_top_iff]
  rintro ⟨m, n⟩ -
  simpa using add_mem (hM.map_mem_iSup_weightSpace (LinearMap.inl _ M N) m)
    (hN.map_mem_iSup_weightSpace (LinearMap.inr _ M N) n)

/-- A direct sum of modules integrable along `S` is integrable along `S`. -/
theorem IsIntegrableAlong.directSum {S : Set ι} (h : ∀ a, IsIntegrableAlong D q (P a) S) :
    IsIntegrableAlong D q (⨁ a, P a) S :=
  open scoped Classical in
  .of_iSup_range _ (DFinsupp.iSup_range_lsingle (R := QuantizedEnvelopingAlgebra D q)) h

/-- A direct sum of integrable modules is integrable. -/
theorem IsIntegrable.directSum (h : ∀ a, IsIntegrable D q (P a)) :
    IsIntegrable D q (⨁ a, P a) :=
  IsIntegrableAlong.directSum h

/-- A direct sum of modules in `O_int` lies in `O_int`. -/
theorem InOint.directSum (h : ∀ a, InOint D q (P a)) :
    InOint D q (⨁ a, P a) :=
  open scoped Classical in
  .of_iSup_range _ (DFinsupp.iSup_range_lsingle (R := QuantizedEnvelopingAlgebra D q)) h

/-- A `U`-submodule of a type-1 weight module is a type-1 weight module. -/
theorem IsTypeOneWeightModule.submodule (h : IsTypeOneWeightModule D q M)
    (S : Submodule (QuantizedEnvelopingAlgebra D q) M) : IsTypeOneWeightModule D q S := by
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  have hx : (x : M) ∈ ⨆ lam, S.restrictScalars K ⊓ weightSpace D q M lam := by
    rw [← inf_iSup_weightSpace, isTypeOneWeightModule_iff.mp h, inf_top_eq]
    exact x.property
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  have hx' : x = c.sum fun lam _ => (⟨c lam, (hc lam).1⟩ : S) := by
    classical
    refine Subtype.ext ?_
    rw [← hsum, Finsupp.sum, Finsupp.sum, Submodule.coe_sum]
  rw [hx']
  exact Submodule.sum_mem _ fun lam _ =>
    Submodule.mem_iSup_of_mem lam fun y => Subtype.ext ((hc lam).2 y)

/-- A `U`-submodule of a module integrable along `S` is integrable along `S`. -/
theorem IsIntegrableAlong.submodule {S : Set ι} (h : IsIntegrableAlong D q M S)
    (N : Submodule (QuantizedEnvelopingAlgebra D q) M) : IsIntegrableAlong D q N S := by
  refine .mk (h.isTypeOneWeightModule.submodule N) (fun i hi x => ?_) fun i hi x => ?_
  · obtain ⟨n, hn⟩ := h.exists_pow_e_smul_eq_zero hi (x : M)
    exact ⟨n, Subtype.ext hn⟩
  · obtain ⟨n, hn⟩ := h.exists_pow_f_smul_eq_zero hi (x : M)
    exact ⟨n, Subtype.ext hn⟩

/-- A `U`-submodule of an integrable module is integrable. -/
theorem IsIntegrable.submodule (h : IsIntegrable D q M)
    (S : Submodule (QuantizedEnvelopingAlgebra D q) M) : IsIntegrable D q S :=
  IsIntegrableAlong.submodule h S

/-- A `U`-submodule of a module in `O_int` lies in `O_int`. -/
theorem InOint.submodule (h : InOint D q M)
    (S : Submodule (QuantizedEnvelopingAlgebra D q) M) : InOint D q S := by
  refine .mk (h.isIntegrable.submodule S) fun x => ?_
  obtain ⟨l, hl⟩ := h.exists_list_prod_e_smul_eq_zero x
  exact ⟨l, fun w hw => Subtype.ext (hl w hw)⟩

end Closure

end TauCeti.QuantizedEnvelopingAlgebra
