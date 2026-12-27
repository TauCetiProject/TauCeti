/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Simple
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Algebra.Group.Action.List
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Casimir.Operator

/-!
# Complete reducibility of `O_int`

Let `U = QuantizedEnvelopingAlgebra D q` with `q` generic. We prove that a module `M` in `O_int` on
which the positive half acts locally finitely is semisimple. If there are finitely many simple
roots, the positive half acts locally finitely on every module in `O_int`, so every module in
`O_int` is semisimple. The simple modules in `O_int` are the `V(λ)` with `λ` dominant
(`InOint.existsUnique_nonempty_linearEquiv_of_isSimpleModule`). The Cartan datum is of any
symmetrizable type, and the field has any characteristic.

Local finiteness is needed if there are infinitely many simple roots. For pairwise orthogonal `αᵢ`
let `vᵢ` be the highest vector of `V(αᵢ)`, and let `M` be the span of `⨁ V(αᵢ)` and the vector
`m = (Fᵢ vᵢ)ᵢ` in `∏ V(αᵢ)`. Then `M` lies in `O_int`, and `⨁ V(αᵢ)` has no complement in `M`.

For the proof let `S` be the sum of the simple submodules of `M`, and suppose `S ≠ M`. Then `M / S`
lies in `O_int` and has a nonzero vector of some dominant weight `μ` killed by every `Eᵢ`. Lift it
to `m ∈ M_μ`. Let `Ω` be the quantum Casimir operator, `c` its scalar on highest-weight vectors of
weight `μ`, and `T = Ω - c`, a `U`-linear map with `T m ∈ S`.

* `Ω` is a scalar on each simple submodule, so `T (T s) = T (T m)` for some `s ∈ S`, which can be
  taken of weight `μ`. Put `m' = m - s`, so that `T (T m') = 0`.
* A vector `z` of weight `μ + αᵢ` with `T z = 0` is zero: otherwise a word in the `Eⱼ` sends it to a
  nonzero highest-weight vector, whose weight `ν` is dominant with `ν - μ` a nonzero sum of simple
  roots, and `Ω` separates `ν` from `μ`. This applies to `T (Eᵢ m')` and then to `Eᵢ m'`.
* So `m'` is killed by every `Eᵢ`. If it is not zero, it generates a simple submodule. Hence
  `m' ∈ S` and `m ∈ S`, a contradiction.

A semisimple module in `O_int` is a direct sum of modules `V(λ)`: linearly independent weight
vectors killed by every `Eᵢ` that span all such vectors give a map `⨁ V(λ_k) → M`. It is injective
by `IrreducibleIntegrable.toModule_injective`, and a complement of its image has no nonzero vector
killed by every `Eᵢ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.InOint.isSemisimpleModule_of_isPositiveLocallyFinite`:
  complete reducibility if the positive half acts locally finitely.
* `TauCeti.QuantizedEnvelopingAlgebra.InOint.isSemisimpleModule`: complete reducibility of `O_int`
  for finitely many simple roots.
* `TauCeti.QuantizedEnvelopingAlgebra.InOint.exists_directSum_linearEquiv`: a basis of the
  highest-weight vectors gives a decomposition of a semisimple module in `O_int`.
* `TauCeti.QuantizedEnvelopingAlgebra.InOint.exists_linearEquiv_directSum`: a semisimple module in
  `O_int` is a direct sum of modules `V(λ)` with `λ` dominant.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §1.3.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 6.
-/

public section

open DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

/-- Let `T` be an endomorphism that is a scalar on each simple submodule. On the sum `S` of the
simple submodules, `T` and `T²` have the same image. -/
private theorem exists_mem_sSup_isSimpleModule_apply_apply_eq {K A M : Type*} [Field K] [Ring A]
    [Algebra K A] [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] {T : M →ₗ[A] M}
    (hT : ∀ N : Submodule A M, IsSimpleModule A N → ∃ c : K, ∀ y ∈ N, T y = c • y) {y : M}
    (hy : y ∈ sSup {N : Submodule A M | IsSimpleModule A N}) :
    ∃ s ∈ sSup {N : Submodule A M | IsSimpleModule A N}, T (T s) = T y := by
  rw [sSup_eq_iSup'] at hy
  induction hy using Submodule.iSup_induction' with
  | mem N y hy =>
    obtain ⟨c, hc⟩ := hT N N.property
    refine ⟨c⁻¹ • y, le_sSup N.property (N.val.smul_of_tower_mem _ hy), ?_⟩
    rw [T.map_smul_of_tower, hc y hy, T.map_smul_of_tower, T.map_smul_of_tower, hc y hy, smul_smul,
      smul_smul]
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · rw [inv_mul_cancel₀ hc0, one_mul]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨s, hs, hsy⟩ := hy
    obtain ⟨t, ht, htz⟩ := hz
    exact ⟨s + t, add_mem hs ht, by simp only [map_add, hsy, htz]⟩

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- The quantum Casimir operator is a scalar on each simple submodule of a module in `O_int`. -/
private theorem exists_casimirOperator_eq_smul (hq : IsGenericQuantumParameter q)
    (hM : InOint D q M) (hfin : IsPositiveLocallyFinite D q M) {φ : X → ℤ}
    (hφ : D.IsCasimirExponent φ) (N : Submodule (QuantizedEnvelopingAlgebra D q) M)
    [IsSimpleModule (QuantizedEnvelopingAlgebra D q) N] :
    ∃ c : K, ∀ y ∈ N,
      casimirOperator hq hM.isIntegrable.isTypeOneWeightModule hfin hφ y = c • y := by
  have : Nontrivial N := IsSimpleModule.nontrivial (QuantizedEnvelopingAlgebra D q) N
  obtain ⟨nu, n, hn, hn0, hen⟩ := (hM.submodule N).exists_mem_weightSpace_forall_e_smul_eq_zero
  refine ⟨q ^ φ nu, fun y hy => ?_⟩
  obtain ⟨u, hu⟩ := IsSimpleModule.toSpanSingleton_surjective
    (QuantizedEnvelopingAlgebra D q) hn0 ⟨y, hy⟩
  have hu' : u • N.subtype n = y := congrArg Subtype.val hu
  rw [← hu', map_smul, casimirOperator_apply_of_forall_e_smul_eq_zero hq _ hfin hφ
    (map_mem_weightSpace N.subtype hn) fun i => by rw [← map_smul, hen, map_zero], smul_comm]

/-- For `μ` dominant, a vector of weight `μ + αᵢ` on which the quantum Casimir operator is its
scalar at `μ` is zero. -/
private theorem eq_zero_of_casimirOperator_eq_smul (hq : IsGenericQuantumParameter q)
    (hM : InOint D q M) (hfin : IsPositiveLocallyFinite D q M) {φ : X → ℤ}
    (hφ : D.IsCasimirExponent φ) {mu : X} (hmu : D.IsDominant mu) {i : ι}
    {z : M} (hz : z ∈ weightSpace D q M (mu + D.root i))
    (hΩ : casimirOperator hq hM.isIntegrable.isTypeOneWeightModule hfin hφ z = q ^ φ mu • z) :
    z = 0 := by
  by_contra hz0
  obtain ⟨w, hw0, hew⟩ := exists_list_prod_smul_ne_zero_and_forall_smul_eq_zero (e D q) hz0
    (hM.exists_list_prod_e_smul_eq_zero z)
  have hw := list_prod_e_smul_mem_weightSpace hz w
  have hdom := hM.isIntegrable.isDominant (fun i => hq.pow (D.symmetrizer_pos i)) hw hew hw0
  have hsum : mu + D.root i + (w.map D.root).sum = mu + ((i :: w).map D.root).sum := by
    simp [add_assoc]
  rw [hsum] at hw hdom
  have h := casimirOperator_apply_of_forall_e_smul_eq_zero hq
    hM.isIntegrable.isTypeOneWeightModule hfin hφ hw hew
  rw [map_smul, hΩ, smul_comm] at h
  have hmem : mu + ((i :: w).map D.root).sum - mu ∈ AddSubmonoid.closure (Set.range D.root) := by
    rw [add_sub_cancel_left]
    refine AddSubmonoid.list_sum_mem _ fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact AddSubmonoid.subset_closure ⟨j, rfl⟩
  exact (hφ.lt_of_isDominant hdom hmu hmem
    fun h => D.list_sum_map_root_ne_zero (List.cons_ne_nil i w) (add_eq_left.mp h)).ne
      (hq.zpow_injective (smul_left_injective K hw0 h))

/-- For generic `q`, a nonzero highest-weight vector of an integrable module generates a simple
submodule. -/
theorem IsIntegrable.isSimpleModule_span_singleton (hM : IsIntegrable D q M)
    (hq : IsGenericQuantumParameter q) {mu : X} {m : M} (hm : m ∈ weightSpace D q M mu)
    (he : ∀ i, e D q i • m = 0) (hm0 : m ≠ 0) :
    IsSimpleModule (QuantizedEnvelopingAlgebra D q)
      (Submodule.span (QuantizedEnvelopingAlgebra D q) {m}) := by
  let N := Submodule.span (QuantizedEnvelopingAlgebra D q) {m}
  let n : N := ⟨m, Submodule.mem_span_singleton_self m⟩
  refine (hM.submodule N).isSimpleModule_of_span_singleton_eq_top hq (v := n)
    (mem_weightSpace.mpr fun y => Subtype.ext (mem_weightSpace.mp hm y))
    (fun i => Subtype.ext (he i)) ?_ fun h => hm0 (congrArg Subtype.val h)
  refine Submodule.map_injective_of_injective N.subtype_injective ?_
  rw [Submodule.map_span, Set.image_singleton, Submodule.map_top, Submodule.range_subtype]
  rfl

/-- **Complete reducibility under local finiteness**: for generic `q`, a module in `O_int` on which
the positive half acts locally finitely is semisimple. There may be infinitely many simple roots. -/
theorem InOint.isSemisimpleModule_of_isPositiveLocallyFinite (hM : InOint D q M)
    (hq : IsGenericQuantumParameter q) (hfin : IsPositiveLocallyFinite D q M) :
    IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M := by
  refine .of_sSup_simples_eq_top (by_contra fun hS => ?_)
  set S := sSup {N : Submodule (QuantizedEnvelopingAlgebra D q) M |
    IsSimpleModule (QuantizedEnvelopingAlgebra D q) N}
  obtain ⟨φ, hφ⟩ := D.exists_isCasimirExponent
  have hwt := hM.isIntegrable.isTypeOneWeightModule
  -- A highest-weight vector of `M / S`, of weight `μ`, and a lift `m` of weight `μ`
  have : Nontrivial (M ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hS
  have hQ : InOint D q (M ⧸ S) := hM.of_surjective _ S.mkQ_surjective
  obtain ⟨mu, x, hx, hx0, hex⟩ := hQ.exists_mem_weightSpace_forall_e_smul_eq_zero
  have hmu := hQ.isIntegrable.isDominant (fun i => hq.pow (D.symmetrizer_pos i)) hx hex hx0
  obtain ⟨m, hm, rfl⟩ := hwt.exists_mem_weightSpace_map_eq hx (S.mkQ_surjective x)
  let T : M →ₗ[QuantizedEnvelopingAlgebra D q] M :=
    casimirOperator hq hwt hfin hφ - q ^ φ mu • LinearMap.id
  have hT (y : M) : T y = casimirOperator hq hwt hfin hφ y - q ^ φ mu • y := rfl
  have hTm : T m ∈ S := by
    rw [← S.ker_mkQ, LinearMap.mem_ker, hT, map_sub, LinearMap.map_smul_of_tower,
      ← casimirOperator_map hq hwt hfin hφ hQ.isIntegrable.isTypeOneWeightModule
        (hfin.of_surjective _ S.mkQ_surjective),
      casimirOperator_apply_of_forall_e_smul_eq_zero hq _ _ hφ hx hex, sub_self]
  -- An element `s ∈ S` of weight `μ` with `T (T s) = T (T m)`
  obtain ⟨s₀, hs₀, hTs₀⟩ := exists_mem_sSup_isSimpleModule_apply_apply_eq (K := K) (T := T)
    (fun N hN => by
      obtain ⟨c, hc⟩ := exists_casimirOperator_eq_smul hq hM hfin hφ N
      exact ⟨c - q ^ φ mu, fun y hy => by rw [hT, hc y hy, sub_smul]⟩) hTm
  obtain ⟨s, hs, hTs⟩ := (hwt.submodule S).exists_mem_weightSpace_map_eq
    (g := T ∘ₗ T ∘ₗ S.subtype) (map_mem_weightSpace T (map_mem_weightSpace T hm)) ⟨⟨s₀, hs₀⟩, hTs₀⟩
  have hms := sub_mem hm (map_mem_weightSpace S.subtype hs)
  -- `m - s` is killed by every `Eᵢ`.
  have hzero {i : ι} {z : M} (hz : z ∈ weightSpace D q M (mu + D.root i)) (h : T z = 0) : z = 0 :=
    eq_zero_of_casimirOperator_eq_smul hq hM hfin hφ hmu hz (sub_eq_zero.mp h)
  have he (i : ι) : e D q i • (m - S.subtype s) = 0 := by
    have hz := e_smul_mem_weightSpace hms i
    refine hzero hz (hzero (map_mem_weightSpace T hz) ?_)
    rw [map_smul, map_smul, map_sub, map_sub, ← hTs]
    simp
  have hmem : m - S.subtype s ∈ S := by
    rcases eq_or_ne (m - S.subtype s) 0 with h | h
    · exact h ▸ zero_mem S
    · have hle : Submodule.span (QuantizedEnvelopingAlgebra D q) {m - S.subtype s} ≤ S :=
        le_sSup (hM.isIntegrable.isSimpleModule_span_singleton hq hms he h)
      exact hle (Submodule.mem_span_singleton_self _)
  exact hx0 ((Submodule.Quotient.mk_eq_zero S).mpr ((S.sub_mem_iff_left s.property).mp hmem))

/-- **Complete reducibility of `O_int`**: for generic `q` and finitely many simple roots, every
module in `O_int` is semisimple. -/
theorem InOint.isSemisimpleModule [Finite ι] (hM : InOint D q M)
    (hq : IsGenericQuantumParameter q) : IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M :=
  hM.isSemisimpleModule_of_isPositiveLocallyFinite hq hM.isPositiveLocallyFinite

/-! ### Decompositions into modules `V(λ)` -/

/-- Let `q` be generic and `M` a semisimple module in `O_int`. Let `v k`, of weight `λ k`, be
linearly independent weight vectors killed by every `Eᵢ`, whose span contains all weight vectors
killed by every `Eᵢ`. Then there is an isomorphism `⨁ V(λ k) ≃ M` that sends the highest vector of
the summand `k` to `v k`. -/
theorem InOint.exists_directSum_linearEquiv [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M]
    (hM : InOint D q M) (hq : IsGenericQuantumParameter q) {κ : Type*} [DecidableEq κ] {v : κ → M}
    {wt : κ → X} (hv : ∀ k, v k ∈ weightSpace D q M (wt k)) (he : ∀ k i, e D q i • v k = 0)
    (hli : LinearIndependent K v)
    (hspan : ∀ mu, ∀ m ∈ weightSpace D q M mu, (∀ i, e D q i • m = 0) →
      m ∈ Submodule.span K (Set.range v)) :
    ∃ Φ : (⨁ k, IrreducibleIntegrable D q (wt k)) ≃ₗ[QuantizedEnvelopingAlgebra D q] M,
      ∀ k, Φ (DirectSum.lof (QuantizedEnvelopingAlgebra D q) κ
        (fun k => IrreducibleIntegrable D q (wt k)) k (highestVector D q (wt k))) = v k := by
  choose g hg _ using fun k => hM.isIntegrable.existsUnique_irreducibleIntegrable_hom
    (fun i => hq.pow (D.symmetrizer_pos i)) (hv k) (he k)
  let Φ := DirectSum.toModule (QuantizedEnvelopingAlgebra D q) κ M g
  have hΦ (k : κ) : Φ (DirectSum.lof (QuantizedEnvelopingAlgebra D q) κ _ k
      (highestVector D q (wt k))) = v k :=
    (DirectSum.toModule_lof _ _ _).trans (hg k)
  have hinj : Function.Injective Φ :=
    IrreducibleIntegrable.toModule_injective hq (by simpa only [hg] using hli)
  suffices hsurj : Function.Surjective Φ from ⟨LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩, hΦ⟩
  have hle : Submodule.span K (Set.range v) ≤ (LinearMap.range Φ).restrictScalars K :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k => ⟨_, hΦ k⟩)
  -- A complement of the range has no nonzero highest-weight vector, so it is zero.
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.range Φ)
  have hC0 : C = ⊥ := by
    by_contra h
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr h
    obtain ⟨mu, n, hn, hn0, hen⟩ := (hM.submodule C).exists_mem_weightSpace_forall_e_smul_eq_zero
    refine hn0 (Subtype.ext (Submodule.disjoint_def.mp hC.disjoint _ (hle ?_) n.property))
    exact hspan mu _ (map_mem_weightSpace C.subtype hn) fun i => by
      rw [← Submodule.coe_smul, hen, Submodule.coe_zero]
  exact LinearMap.range_eq_top.mp (by simpa [hC0] using hC.sup_eq_top)

/-- For generic `q`, a semisimple module in `O_int` is a direct sum of modules `V(λ)` with `λ`
dominant. If there are finitely many simple roots, every module in `O_int` is semisimple, by
`InOint.isSemisimpleModule`. The module need not be finitely generated. -/
theorem InOint.exists_linearEquiv_directSum [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M]
    (hM : InOint D q M) (hq : IsGenericQuantumParameter q) :
    ∃ (s : Set M) (wt : s → X), (∀ k, D.IsDominant (wt k)) ∧
      Nonempty (M ≃ₗ[QuantizedEnvelopingAlgebra D q] ⨁ k, IrreducibleIntegrable D q (wt k)) := by
  classical
  obtain ⟨s, hs, hspan, hli⟩ :=
    exists_linearIndependent K {m : M | (∀ i, e D q i • m = 0) ∧ ∃ mu, m ∈ weightSpace D q M mu}
  choose he wt hwt using fun k : s => hs k.property
  obtain ⟨Φ, -⟩ := hM.exists_directSum_linearEquiv hq hwt he hli fun mu m hm hem => by
    rw [Subtype.range_coe, hspan]
    exact Submodule.subset_span ⟨hem, mu, hm⟩
  exact ⟨s, wt, fun k => hM.isIntegrable.isDominant (fun i => hq.pow (D.symmetrizer_pos i)) (hwt k)
    (he k) (hli.ne_zero k), ⟨Φ.symm⟩⟩

end TauCeti.QuantizedEnvelopingAlgebra
