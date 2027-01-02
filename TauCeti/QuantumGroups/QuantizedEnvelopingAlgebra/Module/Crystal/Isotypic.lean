/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.RepresentationTheory.Crystal.Basis.Basic
public import TauCeti.RepresentationTheory.Crystal.IsotypicLattice
import TauCeti.Algebra.DirectSum.Submodule
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CompleteReducibility
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Isotypic
import TauCeti.RepresentationTheory.Crystal.Basis.Isotypic.Equiv

/-!
# Decomposition of a crystal basis of a module in `O_int`

Let `q` be generic and let `M` be a semisimple module in `O_int` over
`U = QuantizedEnvelopingAlgebra D q`, with operators `Fₖ`, `Eₖ` that come from operators on the
modules `V(λ)`, `λ` dominant: every `U`-linear map `V(λ) → M` intertwines them. Kashiwara's and
Lusztig's operators are examples. Suppose that `V(λ)` has a raising basis `β_λ`
(`TauCeti.IsRaisingBasis`) of weight vectors, where the distinguished members of the `β_λ` have
different weights, and let `L_λ` be its span over a local ring `O` with fraction field `K`.

We show that every crystal basis `(L, B)` of `M` over `O` is a direct sum of copies of the pairs
`(L_λ, β_λ)`: there is a `U`-linear isomorphism `Φ : ⨁ V(λ_m) ≃ M` that maps `⨁ L_(λ_m)` onto `L`
and the members of the `β_(λ_m)` to the members of `B`, modulo `𝔪 L`. As in
`TauCeti.IsCrystalBasis.exists_basis_of_isotypicEquiv`, which we apply to the isotypic decomposition
of `M`, we assume that `O` is a principal ideal ring and that its quotient map to the residue field
has a section, or that the spaces of highest-weight vectors of `M` are finite-dimensional.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.InOint.exists_directSum_linearEquiv_of_isCrystalBasis`: the
  decomposition of a crystal basis.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.
-/

public section

open _root_.Module IsLocalRing _root_.DirectSum TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "V" => IrreducibleIntegrable D q
local notation "Λ" => {lam : X // CartanDatum.IsDominant D lam}

variable [IsSemisimpleModule (QuantizedEnvelopingAlgebra D q) M] (hM : InOint D q M)
  (hq : IsGenericQuantumParameter q)
  {J : {lam : X // D.IsDominant lam} → Type*}
  {β : ∀ lam, Basis (J lam) K (IrreducibleIntegrable D q lam.val)} {wt : ∀ lam, J lam → X}
  {u : ∀ lam, J lam}

include hM hq in
/-- The isotypic decomposition of `M` as a `K`-linear map from `⨁ V(λ) ⊗ Hom_U(V(λ), M)`: it sends
`x ⊗ a` to `a x`. -/
private theorem exists_linearEquiv_isotypic [DecidableEq X] :
    ∃ e : (⨁ lam : Λ, V lam.val ⊗[K] (V lam.val →ₗ[U] M)) ≃ₗ[K] M,
      ∀ (lam : Λ) (a : V lam.val →ₗ[U] M) x,
        e (lof K Λ (fun lam => V lam.val ⊗[K] (V lam.val →ₗ[U] M)) lam (x ⊗ₜ a)) = a x :=
  ⟨(hM.isotypicEquiv hq).restrictScalars K, fun lam a x => by
    rw [LinearEquiv.restrictScalars_apply, ← DirectSum.single_eq_lof,
      ← hM.isotypicEquiv_symm_apply_apply hq a x, LinearEquiv.apply_symm_apply]⟩

section Bases

variable {α : {lam : X // D.IsDominant lam} → Type*}
  (t : ∀ lam : {lam : X // D.IsDominant lam},
    Basis (α lam) K (IrreducibleIntegrable D q lam.val →ₗ[QuantizedEnvelopingAlgebra D q] M))
include hM hq

variable {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
  {L : Submodule O M} {B : Set M}

/-- The decomposition of a pair `(L, B)` that is given by bases of the spaces `Hom_U(V(λ), M)`. -/
private theorem exists_directSum_linearEquiv_of_span_eq [DecidableEq M]
    (hL : Submodule.span O (Set.range fun p : Σ lam, J lam × α lam =>
      t p.1 p.2.2 (β p.1 p.2.1)) = L)
    (hB : ∀ lam j a, ∃ b ∈ B, t lam a (β lam j) - b ∈ maximalIdeal O • L)
    (hB' : ∀ b ∈ B, ∃ lam j a, t lam a (β lam j) - b ∈ maximalIdeal O • L) :
    ∃ (s : Set M) (lam : s → Λ) (Φ : (⨁ m, V (lam m).val) ≃ₗ[U] M),
      (∀ m, Φ (lof U s (fun m => V (lam m).val) m (highestVector D q (lam m).val)) = m) ∧
      (∀ x, Φ x ∈ L ↔ x ∈ DirectSum.piSubmodule fun m => Submodule.span O (Set.range (β (lam m)))) ∧
      (∀ m j, ∃ b ∈ B, Φ (lof U s (fun m => V (lam m).val) m (β (lam m) j)) - b ∈
        maximalIdeal O • L) ∧
      ∀ b ∈ B, ∃ m j, Φ (lof U s (fun m => V (lam m).val) m (β (lam m) j)) - b ∈
        maximalIdeal O • L := by
  -- The summands are indexed by the images of the highest vectors.
  have hinj := (linearIndependent_apply_highestVector hq Subtype.val_injective
    fun lam => (t lam).linearIndependent).injective
  let σ := Equiv.ofInjective _ hinj
  obtain ⟨Φ, hΦt⟩ := hM.exists_directSum_linearEquiv_of_basis hq t σ.symm
  have hj {lam : Λ} (j : J lam) (a : α lam) {p : Σ lam, α lam} (hp : p = ⟨lam, a⟩) :
      ∃ j', t p.1 p.2 (β p.1 j') = t lam a (β lam j) := by
    subst hp
    exact ⟨j, rfl⟩
  let Ψ := (Φ.restrictScalars K).restrictScalars O
  have hΨ (x) : Ψ x = Φ x := by
    rw [LinearEquiv.restrictScalars_apply, LinearEquiv.restrictScalars_apply]
  have hΨt (m x) : Ψ.toLinearMap (lof O _ (fun m => V (σ.symm m).1.val) m x) =
      t (σ.symm m).1 (σ.symm m).2 x := by
    rw [LinearEquiv.coe_toLinearMap, hΨ, DirectSum.lof_eq_lof O U, hΦt]
  have hmap : (DirectSum.piSubmodule fun m => Submodule.span O (Set.range (β (σ.symm m).1))).map
      Ψ.toLinearMap = L := by
    rw [← hL, DirectSum.piSubmodule_eq_iSup_map_lof, Submodule.map_iSup]
    refine le_antisymm (iSup_le fun m => ?_) (Submodule.span_le.mpr ?_)
    · rw [Submodule.map_span, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨_, j, (σ.symm m).2⟩, (hΨt m _).symm⟩
    · rintro _ ⟨⟨lam, j, a⟩, rfl⟩
      obtain ⟨m, hm⟩ := σ.symm.surjective ⟨lam, a⟩
      obtain ⟨j', hj'⟩ := hj j a hm
      exact Submodule.mem_iSup_of_mem m
        ⟨_, ⟨_, Submodule.subset_span ⟨j', rfl⟩, rfl⟩, (hΨt m _).trans hj'⟩
  refine ⟨_, fun m => (σ.symm m).1, Φ, fun m => ?_, fun x => ?_, fun m j => ?_, fun b hb => ?_⟩
  · rw [hΦt]
    exact Equiv.apply_ofInjective_symm hinj m
  · rw [← hmap, ← hΨ, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  · rw [hΦt]
    exact hB _ j _
  · obtain ⟨lam, j, a, h⟩ := hB' b hb
    obtain ⟨m, hm⟩ := σ.symm.surjective ⟨lam, a⟩
    obtain ⟨j', hj'⟩ := hj j a hm
    exact ⟨m, j', by rwa [hΦt, hj']⟩

end Bases

include hM hq in
/-- **Crystal bases are direct sums of crystal bases of modules `V(λ)`.** Let `q` be generic and
let `M` be a semisimple module in `O_int`. Let `O` be a local ring with maximal ideal `𝔪`, and let
`(L, B)` be a crystal basis of `M` over `O` for operators `Fₖ`, `Eₖ`. Suppose that

* the modules `V(λ)`, `λ` dominant, have operators that every `U`-linear map `V(λ) → M` intertwines
  with the `Fₖ` and `Eₖ`;
* `V(λ)` has a raising basis `β_λ` of weight vectors for these operators, and the distinguished
  members of the `β_λ` have different weights, as when they are multiples of the highest vectors;
* `O` is a principal ideal ring and the quotient map from `O` to its residue field has a ring
  homomorphism as a section, or the spaces of highest-weight vectors of `M` are finite-dimensional.

Then there are a set `s` of highest-weight vectors of `M` and an isomorphism `Φ : ⨁ V(λ_m) ≃ M`,
where `m` runs over `s`, that maps the highest vector of the summand `m` to `m`, such that `L` is
the image of the direct sum of the `O`-spans of the `β_(λ_m)`, and such that modulo `𝔪 L` the images
of the members of the `β_(λ_m)` are the members of `B`. -/
theorem InOint.exists_directSum_linearEquiv_of_isCrystalBasis [DecidableEq M]
    {O : Type*} [CommRing O] [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
    {L : Submodule O M} {B : Set M} {κ : Type*} {F E : κ → End K M}
    (h : IsCrystalBasis F E (weightSpace D q M) L B)
    {F₀ E₀ : ∀ lam : Λ, κ → End K (V lam.val)}
    (hF : ∀ (lam : Λ) k (g : V lam.val →ₗ[U] M) (x : V lam.val), g (F₀ lam k x) = F k (g x))
    (hE : ∀ (lam : Λ) k (g : V lam.val →ₗ[U] M) (x : V lam.val), g (E₀ lam k x) = E k (g x))
    {shift : κ → X → X}
    (hβ : ∀ lam, IsRaisingBasis O (F₀ lam) (E₀ lam) shift (β lam) (wt lam) (u lam))
    (hwt : ∀ lam j, β lam j ∈ weightSpace D q (V lam.val) (wt lam j))
    (hinj : Function.Injective fun lam => wt lam (u lam))
    (hO : (IsPrincipalIdealRing O ∧
        ∃ σ : O ⧸ maximalIdeal O →+* O, ∀ a, Ideal.Quotient.mk (maximalIdeal O) (σ a) = a) ∨
      ∀ μ, FiniteDimensional K (highestWeightSpace D q M μ)) :
    ∃ (s : Set M) (lam : s → Λ) (Φ : (⨁ m, V (lam m).val) ≃ₗ[U] M),
      (∀ m, Φ (lof U s (fun m => V (lam m).val) m (highestVector D q (lam m).val)) = m) ∧
      (∀ x, Φ x ∈ L ↔ x ∈ DirectSum.piSubmodule fun m => Submodule.span O (Set.range (β (lam m)))) ∧
      (∀ m j, ∃ b ∈ B, Φ (lof U s (fun m => V (lam m).val) m (β (lam m) j)) - b ∈
        maximalIdeal O • L) ∧
      ∀ b ∈ B, ∃ m j, Φ (lof U s (fun m => V (lam m).val) m (β (lam m) j)) - b ∈
        maximalIdeal O • L := by
  classical
  obtain ⟨e, he⟩ := exists_linearEquiv_isotypic hM hq
  have he' (lam : Λ) (j : J lam) (a : V lam.val →ₗ[U] M) :
      e (isotypicIncl (H := fun lam : Λ => V lam.val →ₗ[U] M) β lam j a) = a (β lam j) := by
    rw [isotypicIncl_apply, he]
  -- The isotypic decomposition intertwines the operators.
  have hop {g : ∀ lam : Λ, End K (V lam.val)} {g' : End K M}
      (hg : ∀ (lam : Λ) (a : V lam.val →ₗ[U] M) (x : V lam.val), a (g lam x) = g' (a x)) (x) :
      e (isotypicMap (fun lam : Λ => V lam.val →ₗ[U] M) g x) = g' (e x) := by
    refine LinearMap.congr_fun (f := e.toLinearMap ∘ₗ isotypicMap _ g)
      (g := g' ∘ₗ e.toLinearMap) (DirectSum.linearMap_ext K fun lam =>
        TensorProduct.ext' fun v a => ?_) x
    simp only [LinearMap.comp_apply, isotypicMap_lof_tmul, LinearEquiv.coe_toLinearMap, he, hg]
  have hO' : (IsPrincipalIdealRing O ∧
        ∃ σ : O ⧸ maximalIdeal O →+* O, ∀ a, Ideal.Quotient.mk (maximalIdeal O) (σ a) = a) ∨
      ∀ lam : Λ, FiniteDimensional K (V lam.val →ₗ[U] M) := hO.imp_right fun hO lam =>
    have : FiniteDimensional K (highestWeightSpace D q M lam.val) := hO lam.val
    (hM.isIntegrable.homEquivHighestWeightSpace
      (fun i => hq.pow (D.symmetrizer_pos i)) lam.val).symm.finiteDimensional
  obtain ⟨t, hL, -, hB, hB'⟩ := h.exists_basis_of_isotypicEquiv hβ hinj (iSupIndep_weightSpace hq)
    (fun lam j a => he' lam j a ▸ map_mem_weightSpace a (hwt lam j))
    (fun k => hop fun lam => hF lam k) (fun k => hop fun lam => hE lam k) hO'
  simp only [he'] at hL hB hB'
  exact exists_directSum_linearEquiv_of_span_eq hM hq t hL hB hB'

end TauCeti.QuantizedEnvelopingAlgebra
