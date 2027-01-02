/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Simple
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Algebra.Group.Action.List
import TauCeti.LinearAlgebra.Submodule.ScalarOn
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Casimir.HighestWeight
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable

/-!
# Complete reducibility of `O_int`

Let `U = QuantizedEnvelopingAlgebra D q` with `q` generic. We prove that an integrable module `M` on
which the positive half acts locally finitely is semisimple. Such a module lies in `O_int`. If there
are finitely many simple roots, the positive half acts locally finitely on every module in `O_int`,
so every module in `O_int` is semisimple, and it is a direct sum of modules `V(λ)` with `λ`
dominant. These are the simple modules in `O_int`
(`InOint.existsUnique_nonempty_linearEquiv_of_isSimpleModule`). The Cartan datum is of any
symmetrizable type, and the field has any characteristic.

Membership in `O_int` is not enough if there are infinitely many simple roots. They can be pairwise
orthogonal: take `X = ℤ^(ℕ)`, `Y = ℤ^ℕ`, `αᵢ = 2eᵢ` and `hᵢ` the `i`-th coordinate, with the pairing
perfect by a theorem of Specker. For infinitely many pairwise orthogonal `αᵢ` let `vᵢ` be the
highest vector of `V(αᵢ)`, and let `M` be the span of `⨁ V(αᵢ)` and the vector `m = (Fᵢ vᵢ)ᵢ` in
`∏ V(αᵢ)`. Then `M` lies in `O_int`, and `⨁ V(αᵢ)` has no complement in `M`.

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

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.isSemisimpleModule_of_isPositiveLocallyFinite`:
  complete reducibility of integrable modules on which the positive half acts locally finitely.
* `TauCeti.QuantizedEnvelopingAlgebra.InOint.isSemisimpleModule`: complete reducibility of `O_int`
  for finitely many simple roots.
* `TauCeti.QuantizedEnvelopingAlgebra.InOint.exists_directSum_linearEquiv`: a basis of the
  highest-weight vectors gives a decomposition of a semisimple module in `O_int`.
* `TauCeti.QuantizedEnvelopingAlgebra.InOint.exists_directSum_linearEquiv_of_basis`: bases of the
  spaces `Hom_U(V(λ), M)` give a decomposition of a semisimple module in `O_int`. It uses
  `linearIndependent_apply_highestVector` and
  `IsIntegrable.highestWeightSpace_le_span_range_apply_highestVector`, in the same namespace: the
  values at the highest vectors of bases of these spaces are linearly independent and span all
  highest-weight vectors.
* `TauCeti.QuantizedEnvelopingAlgebra.InOint.exists_linearEquiv_directSum`: for finitely many simple
  roots, a module in `O_int` is a direct sum of modules `V(λ)` with `λ` dominant. For any number of
  simple roots, `InOint.exists_linearEquiv_directSum_of_isSemisimpleModule` is the statement for
  semisimple modules in `O_int`.

* `TauCeti.QuantizedEnvelopingAlgebra.isSemisimpleModule_directSum_irreducibleIntegrable`: for
  generic `q`, every direct sum of modules `V(λ)` is semisimple, for any number of simple roots and
  of summands.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §1.3.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 6.
* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*, Theorem 5.6,
  arXiv:1506.00826. This is complete reducibility by the quantum Casimir operator for `q` not a root
  of unity in a field of any characteristic, for integrable modules with finite-dimensional weight
  spaces whose weights lie in finitely many `λ - Q⁺`.
-/

public section

open DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- For `μ` dominant, a vector of weight `μ + αᵢ` on which the quantum Casimir operator is its
scalar at `μ` is zero. -/
private theorem eq_zero_of_casimirOperator_eq_smul (hq : IsGenericQuantumParameter q)
    (hM : IsIntegrable D q M) (hfin : IsPositiveLocallyFinite D q M) {φ : X → ℤ}
    (hφ : D.IsCasimirExponent φ) {mu : X} (hmu : D.IsDominant mu) {i : ι}
    {z : M} (hz : z ∈ weightSpace D q M (mu + D.root i))
    (hΩ : casimirOperator hq hM.isTypeOneWeightModule hfin hφ z = q ^ φ mu • z) :
    z = 0 := by
  by_contra hz0
  obtain ⟨w, hw0, hew⟩ := exists_list_prod_smul_ne_zero_and_forall_smul_eq_zero (e D q) hz0
    (hfin.exists_list_prod_e_smul_eq_zero z)
  have hw := list_prod_e_smul_mem_weightSpace hz w
  have hdom := hM.isDominant (fun i => hq.pow (D.symmetrizer_pos i)) hw hew hw0
  have hsum : mu + D.root i + (w.map D.root).sum = mu + ((i :: w).map D.root).sum := by
    simp [add_assoc]
  rw [hsum] at hw hdom
  have h := casimirOperator_apply_of_forall_e_smul_eq_zero hq hM.isTypeOneWeightModule hfin
    hφ hw hew
  rw [map_smul, hΩ, smul_comm] at h
  have hmem : mu + ((i :: w).map D.root).sum - mu ∈ AddSubmonoid.closure (Set.range D.root) := by
    rw [add_sub_cancel_left]
    refine AddSubmonoid.list_sum_mem _ fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact AddSubmonoid.subset_closure ⟨j, rfl⟩
  exact (hφ.lt_of_isDominant hdom hmu hmem
    fun h => D.list_sum_map_root_ne_zero (List.cons_ne_nil i w) (add_eq_left.mp h)).ne
      (hq.zpow_injective (smul_left_injective K hw0 h))

/-- **Complete reducibility under local finiteness**: for generic `q`, an integrable module on
which the positive half acts locally finitely is semisimple. There may be infinitely many simple
roots. Such a module lies in `O_int`, by `IsPositiveLocallyFinite.exists_list_prod_e_smul_eq_zero`.
-/
theorem IsIntegrable.isSemisimpleModule_of_isPositiveLocallyFinite (hM : IsIntegrable D q M)
    (hq : IsGenericQuantumParameter q) (hfin : IsPositiveLocallyFinite D q M) :
    IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M := by
  refine .of_sSup_simples_eq_top (by_contra fun hS => ?_)
  set S := sSup {N : Submodule (QuantizedEnvelopingAlgebra D q) M |
    IsSimpleModule (QuantizedEnvelopingAlgebra D q) N}
  obtain ⟨φ, hφ⟩ := D.exists_isCasimirExponent
  have hwt := hM.isTypeOneWeightModule
  -- A highest-weight vector of `M / S`, of weight `μ`, and a lift `m` of weight `μ`
  have : Nontrivial (M ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hS
  have hQ : InOint D q (M ⧸ S) :=
    (InOint.mk hM hfin.exists_list_prod_e_smul_eq_zero).of_surjective _ S.mkQ_surjective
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
  obtain ⟨s₀, hs₀, hTs₀⟩ := Submodule.exists_mem_sSup_apply_apply_eq (K := K) (T := T)
    (fun N (hN : IsSimpleModule _ N) => by
      obtain ⟨nu, -, -, hc⟩ := exists_casimirOperator_apply_eq_of_isSimpleModule hq hwt hfin hφ N
      exact ⟨q ^ φ nu - q ^ φ mu, fun y hy => by rw [hT, hc y hy, sub_smul]⟩) hTm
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
        le_sSup (hM.isSimpleModule_span_singleton hq hms he h)
      exact hle (Submodule.mem_span_singleton_self _)
  exact hx0 ((Submodule.Quotient.mk_eq_zero S).mpr ((S.sub_mem_iff_left s.property).mp hmem))

/-- **Complete reducibility of `O_int`**: for generic `q` and finitely many simple roots, every
module in `O_int` is semisimple. -/
theorem InOint.isSemisimpleModule [Finite ι] (hM : InOint D q M)
    (hq : IsGenericQuantumParameter q) : IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M :=
  hM.isIntegrable.isSemisimpleModule_of_isPositiveLocallyFinite hq hM.isPositiveLocallyFinite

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
dominant. There may be infinitely many simple roots, and the module need not be finitely
generated. -/
theorem InOint.exists_linearEquiv_directSum_of_isSemisimpleModule
    [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M] (hM : InOint D q M)
    (hq : IsGenericQuantumParameter q) :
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

/-- **Modules in `O_int` are direct sums of modules `V(λ)`** with `λ` dominant, for generic `q` and
finitely many simple roots. The module need not be finitely generated. -/
theorem InOint.exists_linearEquiv_directSum [Finite ι] (hM : InOint D q M)
    (hq : IsGenericQuantumParameter q) :
    ∃ (s : Set M) (wt : s → X), (∀ k, D.IsDominant (wt k)) ∧
      Nonempty (M ≃ₗ[QuantizedEnvelopingAlgebra D q] ⨁ k, IrreducibleIntegrable D q (wt k)) :=
  have := hM.isSemisimpleModule hq
  hM.exists_linearEquiv_directSum_of_isSemisimpleModule hq

/-! ### Decompositions from bases of the multiplicity spaces

The spaces `Hom_U(V(λ), M)` are the multiplicity spaces of `M`. By evaluation at the highest vectors
`u_λ`, families in them give highest-weight vectors of `M`. -/

/-- For generic `q` and different weights `λ_j`, linearly independent families in the spaces
`Hom_U(V(λ_j), M)` give a linearly independent family of highest-weight vectors of `M`, by
evaluation at the highest vectors `u_(λ_j)`. -/
theorem linearIndependent_apply_highestVector (hq : IsGenericQuantumParameter q) {η : Type*}
    {lam : η → X} (hlam : Function.Injective lam) {α : η → Type*}
    {t : ∀ j, α j → IrreducibleIntegrable D q (lam j) →ₗ[QuantizedEnvelopingAlgebra D q] M}
    (ht : ∀ j, LinearIndependent K (t j)) :
    LinearIndependent K fun p : Σ j, α j => t p.1 p.2 (highestVector D q (lam p.1)) := by
  have hle (j : η) : Submodule.span K (Set.range fun a => t j a (highestVector D q (lam j))) ≤
      weightSpace D q M (lam j) :=
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun a =>
      map_mem_weightSpace (t j a) highestVector_mem_weightSpace
  refine linearIndependent_iUnion_finite (f := fun j a => t j a (highestVector D q (lam j)))
    (fun j => ?_) fun j s _ hj =>
      (((iSupIndep_weightSpace hq).comp hlam).disjoint_biSup hj).mono (hle j)
        (iSup₂_mono fun k _ => hle k)
  simpa only [Function.comp_def, LinearMap.applyₗ'_apply_apply] using
    (ht j).map' (LinearMap.applyₗ' K (highestVector D q (lam j))) <|
      LinearMap.ker_eq_bot.mpr fun g g' h => IrreducibleIntegrable.hom_ext <| by
        simpa only [LinearMap.applyₗ'_apply_apply] using h

/-- For `M` integrable and generic `qᵢ`, the values at `u_λ` of a family that spans `Hom_U(V(λ), M)`
span the space of highest-weight vectors of weight `λ`. -/
theorem IsIntegrable.span_range_apply_highestVector (hM : IsIntegrable D q M)
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) {lam : X} {α : Type*}
    {t : α → IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M}
    (ht : Submodule.span K (Set.range t) = ⊤) :
    Submodule.span K (Set.range fun a => t a (highestVector D q lam)) =
      highestWeightSpace D q M lam := by
  let φ := (highestWeightSpace D q M lam).subtype ∘ₗ
    (hM.homEquivHighestWeightSpace hgen lam).toLinearMap
  have hφ (g : IrreducibleIntegrable D q lam →ₗ[QuantizedEnvelopingAlgebra D q] M) :
      φ g = g (highestVector D q lam) := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
      coe_homEquivHighestWeightSpace]
  have hr : LinearMap.range φ = highestWeightSpace D q M lam := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  rw [← hr, LinearMap.range_eq_map, ← ht, Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, hφ]

/-- For `M` integrable and generic `qᵢ`, families that span the spaces `Hom_U(V(λ), M)`, `λ`
dominant, give highest-weight vectors whose span contains all highest-weight vectors of `M`. -/
theorem IsIntegrable.highestWeightSpace_le_span_range_apply_highestVector
    (hM : IsIntegrable D q M) (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
    {α : {lam : X // D.IsDominant lam} → Type*}
    {t : ∀ lam, α lam → IrreducibleIntegrable D q lam.val →ₗ[QuantizedEnvelopingAlgebra D q] M}
    (ht : ∀ lam, Submodule.span K (Set.range (t lam)) = ⊤) (mu : X) :
    highestWeightSpace D q M mu ≤
      Submodule.span K (Set.range fun p : Σ lam, α lam =>
        t p.1 p.2 (highestVector D q p.1.val)) := by
  intro m hm
  rcases eq_or_ne m 0 with rfl | hm0
  · exact zero_mem _
  obtain ⟨hmw, he⟩ := mem_highestWeightSpace.mp hm
  have hmu := hM.isDominant hgen hmw he hm0
  rw [← hM.span_range_apply_highestVector hgen (ht ⟨mu, hmu⟩)] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨⟨mu, hmu⟩, a⟩, rfl⟩

/-- **A decomposition from bases of the multiplicity spaces.** Let `q` be generic and `M` a
semisimple module in `O_int`, and let `t_λ` be a basis of `Hom_U(V(λ), M)` for every dominant `λ`.
Then the members of the `t_λ` are the components of an isomorphism of a direct sum of modules `V(λ)`
with `M`. The summands can be indexed by any type `κ` with a bijection `σ` to the pairs of a
dominant `λ` and a member of `t_λ`. -/
theorem InOint.exists_directSum_linearEquiv_of_basis
    [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M] (hM : InOint D q M)
    (hq : IsGenericQuantumParameter q) {α : {lam : X // D.IsDominant lam} → Type*}
    (t : ∀ lam, _root_.Module.Basis (α lam) K
      (IrreducibleIntegrable D q lam.val →ₗ[QuantizedEnvelopingAlgebra D q] M))
    {κ : Type*} [DecidableEq κ] (σ : κ ≃ Σ lam, α lam) :
    ∃ Φ : (⨁ k, IrreducibleIntegrable D q (σ k).1.val) ≃ₗ[QuantizedEnvelopingAlgebra D q] M,
      ∀ k x, Φ (DirectSum.lof (QuantizedEnvelopingAlgebra D q) κ
        (fun k => IrreducibleIntegrable D q (σ k).1.val) k x) = t (σ k).1 (σ k).2 x := by
  have hli := linearIndependent_apply_highestVector hq Subtype.val_injective
    fun lam => (t lam).linearIndependent
  have hspan := hM.isIntegrable.highestWeightSpace_le_span_range_apply_highestVector
    (fun i => hq.pow (D.symmetrizer_pos i)) fun lam => (t lam).span_eq
  obtain ⟨Φ, hΦ⟩ := hM.exists_directSum_linearEquiv hq
    (v := fun k => t (σ k).1 (σ k).2 (highestVector D q (σ k).1.val))
    (wt := fun k => (σ k).1.val)
    (fun k => map_mem_weightSpace _ highestVector_mem_weightSpace)
    (fun k i => by rw [← map_smul, e_smul_highestVector, map_zero]) (hli.comp σ σ.injective)
    fun mu m hm he => by
      have h := hspan mu (mem_highestWeightSpace.mpr ⟨hm, he⟩)
      rwa [← σ.surjective.range_comp] at h
  refine ⟨Φ, fun k x => ?_⟩
  have h : Φ.toLinearMap ∘ₗ DirectSum.lof (QuantizedEnvelopingAlgebra D q) κ
      (fun k => IrreducibleIntegrable D q (σ k).1.val) k = t (σ k).1 (σ k).2 :=
    IrreducibleIntegrable.hom_ext <| by rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hΦ]
  rw [← h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-! ### Semisimplicity of direct sums -/

/-- **Direct sums of modules `V(λ)` are semisimple**, for generic `q`. The sets of simple roots and
of summands can be infinite, and the weights need not be dominant. -/
theorem isSemisimpleModule_directSum_irreducibleIntegrable (hq : IsGenericQuantumParameter q)
    {κ : Type*} (wt : κ → X) : IsSemisimpleModule (QuantizedEnvelopingAlgebra D q)
      (⨁ k, IrreducibleIntegrable D q (wt k)) :=
  have (k : κ) :
      IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) (IrreducibleIntegrable D q (wt k)) :=
    (isIntegrable_irreducibleIntegrable hq).isSemisimpleModule_of_isPositiveLocallyFinite hq
      isPositiveLocallyFinite_irreducibleIntegrable
  inferInstanceAs (IsSemisimpleModule _ (Π₀ k, IrreducibleIntegrable D q (wt k)))

end TauCeti.QuantizedEnvelopingAlgebra
