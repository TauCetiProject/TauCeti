/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Group.Action.List
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString

/-!
# Highest-weight vectors in integrable modules

Let `U = QuantizedEnvelopingAlgebra D q` over a field `K`. A highest-weight vector of weight `λ` in
a `U`-module is a vector of `M_λ` killed by every `Eᵢ`. For every `q`, a nonzero type-1 weight
module in which long words in the `Eᵢ` kill every vector has a nonzero highest-weight vector. This
covers Verma modules and Kashiwara's category `O_int`.

The other results need generic parameters. Suppose every `qᵢ = q^(dᵢ)` is nonzero and not a root of
unity, and let `m` be a highest-weight vector of weight `λ` on which every `Fᵢ` acts nilpotently,
for example any highest-weight vector of an integrable module. Then `m` is the image of the highest
vector `u_λ` under a unique `U`-linear map `V(λ) → M`, and `λ` is dominant if `m ≠ 0`.

If `q` itself is nonzero and not a root of unity, then every simple module in `O_int` is a quotient
of `V(λ)` for exactly one dominant `λ`. When there is at least one simple root this is the same
condition as the one on the `qᵢ`. When there are none, the condition on the `qᵢ` is empty, and
uniqueness of `λ` can fail without genericity of `q`: at `q = 1` every character `y ↦ q^⟨λ, y⟩` is
trivial, so if `X ≠ 0` the one-dimensional module is a quotient of `V(λ)` for every `λ`.

There is no restriction on the Cartan type or on the field. Simplicity of `V(λ)`, by which these
quotient maps are isomorphisms, is proved in `Module/IrreducibleIntegrable/Simple.lean`.

## Main results

* `IsTypeOneWeightModule.exists_mem_weightSpace_forall_e_smul_eq_zero`, in the namespace
  `TauCeti.QuantizedEnvelopingAlgebra`: a nonzero type-1 weight module in which every vector is
  killed by all words of some length in the `Eᵢ` has a nonzero highest-weight vector, for every `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.InOint.exists_mem_weightSpace_forall_e_smul_eq_zero`: in
  particular, a nonzero module in `O_int` has one.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.mem_of_forall_e_smul_eq_zero`: in a
  type-1 weight module, the vectors killed by every `Eᵢ` are sums of highest-weight vectors, for
  every `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.isDominant_of_forall_e_smul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.isDominant`: for generic `qᵢ`, the weight of a
  nonzero highest-weight vector is dominant, if every `Fᵢ` acts nilpotently on the vector.
* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_irreducibleIntegrable_hom`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.existsUnique_irreducibleIntegrable_hom`: for
  generic `qᵢ`, the `U`-linear map `V(λ) → M` with `u_λ ↦ m`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_surjective_irreducibleIntegrable_hom`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.exists_surjective_irreducibleIntegrable_hom`: it
  is surjective if `m` generates `M`.
* `InOint.existsUnique_isDominant_and_exists_surjective_of_isSimpleModule`, in the namespace
  `TauCeti.QuantizedEnvelopingAlgebra`: for generic `q`, a simple module in `O_int` is a quotient
  of `V(λ)` for exactly one dominant `λ`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197.
* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- **A nonzero type-1 weight module on which long words in the `Eᵢ` act by zero has a nonzero
highest-weight vector.** More precisely, every vector has to be killed by all words of some length,
which may depend on the vector. The `Fᵢ` need not act locally nilpotently, so this applies to Verma
modules. -/
theorem IsTypeOneWeightModule.exists_mem_weightSpace_forall_e_smul_eq_zero [Nontrivial M]
    (h : IsTypeOneWeightModule D q M)
    (he : ∀ m : M, ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0) :
    ∃ (lam : X) (m : M), m ∈ weightSpace D q M lam ∧ m ≠ 0 ∧ ∀ i, e D q i • m = 0 := by
  obtain ⟨lam, hlam⟩ : ∃ lam, weightSpace D q M lam ≠ ⊥ := by
    by_contra! h0
    have htop := isTypeOneWeightModule_iff.mp h
    simp [h0] at htop
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam
  obtain ⟨w, hw, hw'⟩ := exists_list_prod_smul_ne_zero_and_forall_smul_eq_zero
    (e D q) hm0 (he m)
  exact ⟨_, _, list_prod_e_smul_mem_weightSpace hm w, hw, hw'⟩

/-- In a type-1 weight module, a subspace that contains all weight vectors killed by every `Eᵢ`
contains all vectors killed by every `Eᵢ`. So these are sums of highest-weight vectors, for every
`q`. -/
theorem IsTypeOneWeightModule.mem_of_forall_e_smul_eq_zero (h : IsTypeOneWeightModule D q M)
    {P : Submodule K M}
    (hP : ∀ mu, ∀ m ∈ weightSpace D q M mu, (∀ i, e D q i • m = 0) → m ∈ P) {m : M}
    (hm : ∀ i, e D q i • m = 0) : m ∈ P := by
  let S : Submodule K M := ⨅ i, LinearMap.ker (DistribSMul.toLinearMap K M (e D q i))
  have hS {n : M} : n ∈ S ↔ ∀ i, e D q i • n = 0 := by simp [S]
  -- `S` is stable under the `K_y`, so it is the sum of its intersections with the weight spaces.
  have hstable (y : Y) : Set.MapsTo (DistribSMul.toLinearMap K M (k D q y)) S S := fun n hn =>
    hS.mpr fun i => by
      rw [DistribSMul.toLinearMap_apply, ← mul_smul, e_mul_k, smul_assoc, mul_smul, hS.mp hn i,
        smul_zero, smul_zero]
  have hsum := S.inf_iSup_iInf_eigenspace hstable fun lam y => q ^ D.pairing lam y
  simp_rw [← weightSpace_eq_iInf_eigenspace, isTypeOneWeightModule_iff.mp h, inf_top_eq] at hsum
  have hle : S ≤ P := hsum.le.trans (iSup_le fun mu n hn => hP mu n hn.2 (hS.mp hn.1))
  exact hle (hS.mpr hm)

/-- **A nonzero module in `O_int` has a nonzero highest-weight vector.** -/
theorem InOint.exists_mem_weightSpace_forall_e_smul_eq_zero [Nontrivial M] (h : InOint D q M) :
    ∃ (lam : X) (m : M), m ∈ weightSpace D q M lam ∧ m ≠ 0 ∧ ∀ i, e D q i • m = 0 :=
  h.isIntegrable.isTypeOneWeightModule.exists_mem_weightSpace_forall_e_smul_eq_zero
    h.exists_list_prod_e_smul_eq_zero

section Generic

variable (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) {lam : X} {m : M}
  (hm : m ∈ weightSpace D q M lam) (he : ∀ i, e D q i • m = 0)

include hgen hm he

/-- For generic `qᵢ`, the weight of a nonzero highest-weight vector on which every `Fᵢ` acts
nilpotently is dominant. -/
theorem isDominant_of_forall_e_smul_eq_zero (hm0 : m ≠ 0)
    (hf : ∀ i, ∃ n : ℕ, f D q i ^ n • m = 0) : D.IsDominant lam :=
  D.isDominant_iff.mpr fun i =>
    coweight_nonneg_of_e_smul_eq_zero i (hgen i) hm hm0 (he i) (hf i)

/-- For generic `qᵢ`, a highest-weight vector `m` of weight `λ` on which every `Fᵢ` acts
nilpotently is the image of `u_λ` under a unique `U`-linear map `V(λ) → M`. -/
theorem existsUnique_irreducibleIntegrable_hom (hf : ∀ i, ∃ n : ℕ, f D q i ^ n • m = 0) :
    ∃! g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M,
      g (highestVector D q lam) = m :=
  ⟨IrreducibleIntegrable.lift m (mem_weightSpace.mp hm) he fun i =>
      f_pow_toNat_succ_smul_eq_zero_of_e_smul_eq_zero i (hgen i) hm (he i) (hf i),
    IrreducibleIntegrable.lift_highestVector ..,
    fun g hg => IrreducibleIntegrable.hom_ext (by
      rw [hg, IrreducibleIntegrable.lift_highestVector])⟩

/-- For generic `qᵢ`, a module generated by a highest-weight vector `m` of weight `λ` on which every
`Fᵢ` acts nilpotently is a quotient of `V(λ)`, by `u_λ ↦ m`. -/
theorem exists_surjective_irreducibleIntegrable_hom (hf : ∀ i, ∃ n : ℕ, f D q i ^ n • m = 0)
    (hspan : Submodule.span (QuantizedEnvelopingAlgebra D q) {m} = ⊤) :
    ∃ g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M,
      g (highestVector D q lam) = m ∧ Function.Surjective g := by
  obtain ⟨g, hg, -⟩ := existsUnique_irreducibleIntegrable_hom hgen hm he hf
  refine ⟨g, hg, LinearMap.range_eq_top.mp (top_le_iff.mp ?_)⟩
  rw [← hspan, Submodule.span_singleton_le_iff_mem]
  exact LinearMap.mem_range.mpr ⟨_, hg⟩

/-- For generic `qᵢ`, **the weight of a nonzero highest-weight vector of an integrable module is
dominant**. -/
theorem IsIntegrable.isDominant (h : IsIntegrable D q M) (hm0 : m ≠ 0) : D.IsDominant lam :=
  isDominant_of_forall_e_smul_eq_zero hgen hm he hm0 fun i => h.exists_pow_f_smul_eq_zero i m

/-- For generic `qᵢ`, a highest-weight vector `m` of weight `λ` in an integrable module is the image
of `u_λ` under a unique `U`-linear map `V(λ) → M`. -/
theorem IsIntegrable.existsUnique_irreducibleIntegrable_hom (h : IsIntegrable D q M) :
    ∃! g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M,
      g (highestVector D q lam) = m :=
  QuantizedEnvelopingAlgebra.existsUnique_irreducibleIntegrable_hom hgen hm he
    fun i => h.exists_pow_f_smul_eq_zero i m

/-- For generic `qᵢ`, an integrable module generated by a highest-weight vector `m` of weight `λ` is
a quotient of `V(λ)`, by `u_λ ↦ m`. -/
theorem IsIntegrable.exists_surjective_irreducibleIntegrable_hom (h : IsIntegrable D q M)
    (hspan : Submodule.span (QuantizedEnvelopingAlgebra D q) {m} = ⊤) :
    ∃ g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M,
      g (highestVector D q lam) = m ∧ Function.Surjective g :=
  QuantizedEnvelopingAlgebra.exists_surjective_irreducibleIntegrable_hom hgen hm he
    (fun i => h.exists_pow_f_smul_eq_zero i m) hspan

end Generic

/-- For generic `q`, **every simple module in `O_int` is a quotient of `V(λ)` for exactly one
dominant `λ`**. -/
theorem InOint.existsUnique_isDominant_and_exists_surjective_of_isSimpleModule
    (hq : IsGenericQuantumParameter q) [IsSimpleModule (QuantizedEnvelopingAlgebra D q) M]
    (h : InOint D q M) :
    ∃! lam : X, D.IsDominant lam ∧
      ∃ g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M,
        Function.Surjective g := by
  have := IsSimpleModule.nontrivial (QuantizedEnvelopingAlgebra D q) M
  have hgen (i : ι) : IsGenericQuantumParameter (q ^ D.symmetrizer i) :=
    hq.pow (D.symmetrizer_pos i)
  obtain ⟨lam, m, hm, hm0, he⟩ := h.exists_mem_weightSpace_forall_e_smul_eq_zero
  obtain ⟨g, -, hg⟩ := h.isIntegrable.exists_surjective_irreducibleIntegrable_hom hgen hm he
    (IsSimpleModule.span_singleton_eq_top (QuantizedEnvelopingAlgebra D q) hm0)
  exact ⟨lam, ⟨h.isIntegrable.isDominant hgen hm he hm0, g, hg⟩, fun mu ⟨_, g', hg'⟩ =>
    IrreducibleIntegrable.eq_of_surjective hq hg' hg⟩

end TauCeti.QuantizedEnvelopingAlgebra
