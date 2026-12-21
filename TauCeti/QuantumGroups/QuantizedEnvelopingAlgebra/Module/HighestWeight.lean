/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString

/-!
# Highest-weight vectors in integrable modules

Let `U = QuantizedEnvelopingAlgebra D q` over a field `K`. A highest-weight vector of weight `λ` in
a `U`-module is a vector of `M_λ` killed by every `Eᵢ`. This file proves that every nonzero module
in Kashiwara's category `O_int` has a nonzero highest-weight vector, that its weight is dominant,
and that it is the image of the highest vector `u_λ` under a unique `U`-linear map `V(λ) → M`. So
every simple module in `O_int` is a quotient of `V(λ)` for some dominant `λ`, and `λ` is unique
because the weights of `V(λ)` lie in `λ - Q⁺`.

For generic `q` the endomorphisms of `V(λ)` are the scalars, because `V(λ)_λ = K u_λ`.

There is no restriction on the Cartan type or on the field. Simplicity of `V(λ)` is not proved
here.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.InOint.exists_mem_weightSpace_forall_e_smul_eq_zero`: a
  nonzero module in `O_int` has a nonzero highest-weight vector.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.isDominant`: the weight of a nonzero
  highest-weight vector of an integrable module is dominant.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.existsUnique_irreducibleIntegrable_hom`: the
  `U`-linear map `V(λ) → M` with `u_λ ↦ m`.
* `TauCeti.QuantizedEnvelopingAlgebra.InOint.existsUnique_surjective_of_isSimpleModule`: a simple
  module in `O_int` is a quotient of `V(λ)` for exactly one dominant `λ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.exists_eq_smul`: every endomorphism of
  `V(λ)` is a scalar.
* `TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable.nonempty_linearEquiv_iff`: for `λ`
  dominant, `V(λ) ≅ V(μ)` if and only if `λ = μ`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197.
* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

section Module

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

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

omit [Module K M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] in
/-- If all `E`-words of some length kill a nonzero vector `m`, then some `E`-word sends `m` to a
nonzero vector killed by every `Eᵢ`. -/
theorem exists_list_prod_e_smul_ne_zero_and_forall_e_smul_eq_zero {m : M} (hm0 : m ≠ 0)
    (h : ∃ l : ℕ, ∀ w : List ι, w.length = l → (w.map (e D q)).prod • m = 0) :
    ∃ w : List ι, (w.map (e D q)).prod • m ≠ 0 ∧
      ∀ i, e D q i • (w.map (e D q)).prod • m = 0 := by
  classical
  have hl := Nat.find_spec h
  have hpos : Nat.find h ≠ 0 := fun h0 => hm0 (by simpa using hl [] h0.symm)
  have hlt := Nat.find_min h (Nat.sub_one_lt hpos)
  push Not at hlt
  obtain ⟨w, hw, hne⟩ := hlt
  refine ⟨w, hne, fun i => ?_⟩
  simpa [mul_smul] using hl (i :: w) (by rw [List.length_cons, hw]; omega)

/-- **A nonzero module in `O_int` has a nonzero highest-weight vector.** -/
theorem InOint.exists_mem_weightSpace_forall_e_smul_eq_zero [Nontrivial M] (h : InOint D q M) :
    ∃ (lam : X) (m : M), m ∈ weightSpace D q M lam ∧ m ≠ 0 ∧ ∀ i, e D q i • m = 0 := by
  obtain ⟨lam, hlam⟩ : ∃ lam, weightSpace D q M lam ≠ ⊥ := by
    by_contra! h0
    have htop := isTypeOneWeightModule_iff.mp h.isIntegrable.isTypeOneWeightModule
    simp [h0] at htop
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam
  obtain ⟨w, hw, he⟩ := exists_list_prod_e_smul_ne_zero_and_forall_e_smul_eq_zero hm0
    (h.exists_list_prod_e_smul_eq_zero m)
  exact ⟨_, _, list_prod_e_smul_mem_weightSpace hm w, hw, he⟩

/-- A surjective `U`-linear map out of a type-1 weight module is surjective on each weight space,
for every `q`: the weight spaces are joint eigenspaces of the `K_y`, and joint eigenspaces for
distinct eigenvalue functions are independent. -/
theorem exists_mem_weightSpace_map_eq {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (hN : IsTypeOneWeightModule D q N) {g : N →ₗ[QuantizedEnvelopingAlgebra D q] M}
    (hg : Function.Surjective g) {lam : X} {m : M} (hm : m ∈ weightSpace D q M lam) :
    ∃ n ∈ weightSpace D q N lam, g n = m := by
  obtain ⟨n, rfl⟩ := hg m
  let JN (χ : Y → K) : Submodule K N :=
    ⨅ y, Module.End.eigenspace (DistribSMul.toLinearMap K N (k D q y)) (χ y)
  let JM (χ : Y → K) : Submodule K M :=
    ⨅ y, Module.End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (χ y)
  have hmap (χ : Y → K) : JN χ ≤ (JM χ).comap (g.restrictScalars K) := fun v hv => by
    simp only [JN, JM, Submodule.mem_comap, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
      DistribSMul.toLinearMap_apply, LinearMap.coe_restrictScalars] at hv ⊢
    exact fun y => by rw [← map_smul, hv y, g.map_smul_of_tower]
  let χ₀ : Y → K := fun y => q ^ D.pairing lam y
  have htop : ⨆ χ, JN χ = ⊤ := top_le_iff.mp <| by
    rw [← isTypeOneWeightModule_iff.mp hN]
    exact iSup_le fun mu => (weightSpace_eq_iInf_eigenspace mu).trans_le (le_iSup JN _)
  have hn : n ∈ JN χ₀ ⊔ ⨆ χ, ⨆ _ : χ ≠ χ₀, JN χ := by
    rw [← iSup_split_single, htop]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hn
  have hb' : g b ∈ ⨆ χ, ⨆ _ : χ ≠ χ₀, JM χ := by
    have hle : ⨆ χ, ⨆ _ : χ ≠ χ₀, JN χ ≤
        (⨆ χ, ⨆ _ : χ ≠ χ₀, JM χ).comap (g.restrictScalars K) :=
      iSup₂_le fun χ hχ => (hmap χ).trans (Submodule.comap_mono (le_iSup₂_of_le χ hχ le_rfl))
    exact hle hb
  have hb₀ : g b ∈ JM χ₀ := by
    rw [weightSpace_eq_iInf_eigenspace] at hm
    have h : g (a + b) - g a ∈ JM χ₀ := sub_mem hm (hmap χ₀ ha)
    rwa [map_add, add_sub_cancel_left] at h
  refine ⟨a, by rwa [weightSpace_eq_iInf_eigenspace], ?_⟩
  rw [map_add, Submodule.disjoint_def.mp (iSupIndep_iInf_eigenspace _ χ₀) _ hb₀ hb', add_zero]

variable (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

include hgen in
/-- **The weight of a highest-weight vector is dominant**, in an integrable module. -/
theorem IsIntegrable.isDominant (h : IsIntegrable D q M) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) (hm0 : m ≠ 0) (he : ∀ i, e D q i • m = 0) :
    D.IsDominant lam := by
  refine D.isDominant_iff.mpr fun i => ?_
  rw [D.coweight_def]
  by_contra! hneg
  exact hm0 (eq_zero_of_e_smul_eq_zero_of_pairing_neg i (hgen i) hm (he i)
    (h.exists_pow_f_smul_eq_zero i m) hneg)

include hgen in
/-- A highest-weight vector `m` of weight `λ` in an integrable module is the image of `u_λ` under a
unique `U`-linear map `V(λ) → M`. -/
theorem IsIntegrable.existsUnique_irreducibleIntegrable_hom (h : IsIntegrable D q M) {lam : X}
    {m : M} (hm : m ∈ weightSpace D q M lam) (he : ∀ i, e D q i • m = 0) :
    ∃! g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M,
      g (highestVector D q lam) = m := by
  have hf (i : ι) : f D q i ^ ((D.coweight lam i).toNat + 1) • m = 0 := by
    refine pow_smul_eq_zero_of_le ?_
      (f_pow_smul_eq_zero_of_e_smul_eq_zero i (hgen i) hm (he i) (h.exists_pow_f_smul_eq_zero i m))
    rw [D.coweight_def]
    omega
  exact ⟨IrreducibleIntegrable.lift m (mem_weightSpace.mp hm) he hf,
    IrreducibleIntegrable.lift_highestVector ..,
    fun g hg => IrreducibleIntegrable.hom_ext (by
      rw [hg, IrreducibleIntegrable.lift_highestVector])⟩

include hgen in
/-- An integrable module generated by a highest-weight vector `m` of weight `λ` is a quotient of
`V(λ)`, by `u_λ ↦ m`. -/
theorem IsIntegrable.exists_surjective (h : IsIntegrable D q M) {lam : X} {m : M}
    (hm : m ∈ weightSpace D q M lam) (he : ∀ i, e D q i • m = 0)
    (hspan : Submodule.span (QuantizedEnvelopingAlgebra D q) {m} = ⊤) :
    ∃ g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M,
      g (highestVector D q lam) = m ∧ Function.Surjective g := by
  obtain ⟨g, hg, -⟩ := h.existsUnique_irreducibleIntegrable_hom hgen hm he
  refine ⟨g, hg, LinearMap.range_eq_top.mp (top_le_iff.mp ?_)⟩
  rw [← hspan, Submodule.span_singleton_le_iff_mem]
  exact ⟨_, hg⟩

end Module

namespace IrreducibleIntegrable

variable {lam mu : X}

/-- For generic `q`, **every `U`-linear endomorphism of `V(λ)` is a scalar**. -/
theorem exists_eq_smul (hq : IsGenericQuantumParameter q)
    (g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q]
      IrreducibleIntegrable D q lam) :
    ∃ c : K, ∀ v, g v = c • v := by
  have h := map_mem_weightSpace g (highestVector_mem_weightSpace (D := D) (q := q) (lam := lam))
  rw [weightSpace_irreducibleIntegrable_self hq] at h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  refine ⟨c, fun v => ?_⟩
  obtain ⟨u, rfl⟩ := exists_smul_highestVector_eq v
  rw [map_smul, ← hc, smul_comm]

omit [DecidableEq ι] in
/-- Two weights that differ by a sum of simple roots in both directions are equal, since the simple
roots are linearly independent. -/
private theorem eq_of_sub_mem_closure (h : mu - lam ∈ AddSubmonoid.closure (Set.range D.root))
    (h' : lam - mu ∈ AddSubmonoid.closure (Set.range D.root)) : lam = mu := by
  have word {x : X} (hx : x ∈ AddSubmonoid.closure (Set.range D.root)) :
      ∃ w : List ι, (w.map D.root).sum = x := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨[i], by simp⟩
    | zero => exact ⟨[], by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨w, rfl⟩ := hx
      obtain ⟨w', rfl⟩ := hy
      exact ⟨w ++ w', by simp⟩
  obtain ⟨w, hw⟩ := word h
  obtain ⟨w', hw'⟩ := word h'
  have hnil : w ++ w' = [] := by
    by_contra hne
    exact D.list_sum_map_root_ne_zero hne (by rw [List.map_append, List.sum_append, hw, hw']; abel)
  rw [List.append_eq_nil_iff] at hnil
  rw [hnil.1, List.map_nil, List.sum_nil] at hw
  exact (sub_eq_zero.mp hw.symm).symm

/-- A nonzero `U`-linear map out of `V(λ)` does not kill `u_λ`. -/
theorem map_highestVector_ne_zero {M : Type*} [AddCommGroup M]
    [Module (QuantizedEnvelopingAlgebra D q) M]
    {g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M} (hg : g ≠ 0) :
    g (highestVector D q lam) ≠ 0 := fun h => hg <| LinearMap.ext fun v => by
  obtain ⟨u, rfl⟩ := exists_smul_highestVector_eq v
  rw [map_smul, h, smul_zero, LinearMap.zero_apply]

/-- For generic `q`, a nonzero quotient of both `V(λ)` and `V(μ)` determines the weight:
`λ = μ`. -/
theorem eq_of_surjective (hq : IsGenericQuantumParameter q) {M : Type*} [AddCommGroup M]
    [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] [Nontrivial M]
    {g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M}
    {g' : IrreducibleIntegrable D q mu →ₗ[QuantizedEnvelopingAlgebra D q] M}
    (hg : Function.Surjective g) (hg' : Function.Surjective g') : lam = mu := by
  have key {a b : X} {g : IrreducibleIntegrable D q a →ₗ[QuantizedEnvelopingAlgebra D q] M}
      {g' : IrreducibleIntegrable D q b →ₗ[QuantizedEnvelopingAlgebra D q] M}
      (hg : Function.Surjective g) (hg' : Function.Surjective g') :
      b - a ∈ AddSubmonoid.closure (Set.range D.root) := by
    have hg0 : g ≠ 0 := by
      rintro rfl
      obtain ⟨x, hx⟩ := exists_ne (0 : M)
      obtain ⟨v, hv⟩ := hg x
      exact hx (by rw [← hv, LinearMap.zero_apply])
    obtain ⟨v, hv, hgv⟩ := exists_mem_weightSpace_map_eq
      (isTypeOneWeightModule_irreducibleIntegrable hq.ne_zero) hg'
      (map_mem_weightSpace g highestVector_mem_weightSpace)
    refine sub_mem_closure_of_weightSpace_irreducibleIntegrable_ne_bot hq <|
      (Submodule.ne_bot_iff _).mpr ⟨v, hv, ?_⟩
    rintro rfl
    exact map_highestVector_ne_zero hg0 (by rw [← hgv, map_zero])
  exact eq_of_sub_mem_closure (key hg hg') (key hg' hg)

/-- For generic `q` and `λ` dominant, `V(λ) ≅ V(μ)` if and only if `λ = μ`. -/
theorem nonempty_linearEquiv_iff (hq : IsGenericQuantumParameter q) (hlam : D.IsDominant lam) :
    Nonempty (IrreducibleIntegrable D q lam ≃ₗ[QuantizedEnvelopingAlgebra D q]
      IrreducibleIntegrable D q mu) ↔ lam = mu := by
  refine ⟨fun ⟨g⟩ => ?_, fun h => h ▸ ⟨.refl _ _⟩⟩
  have := nontrivial_of_ne _ _ (highestVector_ne_zero (D := D) hq.ne_zero hlam)
  exact eq_of_surjective hq (g := LinearMap.id) (g' := g.symm.toLinearMap)
    Function.surjective_id g.symm.surjective

end IrreducibleIntegrable

/-- **Every simple module in `O_int` is a quotient of `V(λ)` for exactly one dominant `λ`.** -/
theorem InOint.existsUnique_surjective_of_isSimpleModule (hq : IsGenericQuantumParameter q)
    {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
    [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
    [IsSimpleModule (QuantizedEnvelopingAlgebra D q) M] (h : InOint D q M) :
    ∃! lam : X, D.IsDominant lam ∧
      ∃ g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M,
        Function.Surjective g := by
  have := IsSimpleModule.nontrivial (QuantizedEnvelopingAlgebra D q) M
  have hgen (i : ι) : IsGenericQuantumParameter (q ^ D.symmetrizer i) :=
    hq.pow (D.symmetrizer_pos i)
  obtain ⟨lam, m, hm, hm0, he⟩ := h.exists_mem_weightSpace_forall_e_smul_eq_zero
  obtain ⟨g, -, hg⟩ := h.isIntegrable.exists_surjective hgen hm he
    (IsSimpleModule.span_singleton_eq_top (QuantizedEnvelopingAlgebra D q) hm0)
  exact ⟨lam, ⟨h.isIntegrable.isDominant hgen hm hm0 he, g, hg⟩, fun mu ⟨_, g', hg'⟩ =>
    IrreducibleIntegrable.eq_of_surjective hq hg' hg⟩

end TauCeti.QuantizedEnvelopingAlgebra
