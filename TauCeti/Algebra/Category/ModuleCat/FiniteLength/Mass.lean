/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.CategoryTheory.Groupoid.Mass.Basic
public import TauCeti.LinearAlgebra.Matrix.Nilpotent.Mass
public import TauCeti.RingTheory.QCalculus.Series
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.Shrink
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Algebra.Category.ModuleCat.FullSubcategory
import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
import TauCeti.Analysis.SpecialFunctions.QPochhammer.Binomial
import TauCeti.LinearAlgebra.LinearMap.SurjectionCount
import TauCeti.LinearAlgebra.LinearMap.SurjectionCount.Limit
import TauCeti.RingTheory.DiscreteValuationRing.SubmoduleCount
import TauCeti.RingTheory.Length

/-!
# The mass of the modules of given length over a discrete valuation ring

Let `O` be a discrete valuation ring whose residue field has `q` elements. There are finitely many
`O`-modules of length `n` up to isomorphism, and each has finitely many automorphisms. This file
computes the mass of the category of these modules:

`∑_{[M], length M = n} 1 / |Aut M| = q⁻ⁿ / (q⁻¹; q⁻¹)ₙ`, `(q⁻¹; q⁻¹)ₙ = ∏_{i=1}^{n} (1 - q⁻ⁱ)`.

The characteristic of `O` plays no role. For `O = κ⟦t⟧` this is the mass of the nilpotent
endomorphisms of `κⁿ` computed in `TauCeti.nilpotentMass_eq_qPochhammer`, and for `O = ℤ_[p]` it is
the sum of `1 / |Aut A|` over the abelian groups `A` of order `p ^ n`.

The modules of length `n` are classified by their elementary divisors, so the mass is also the sum
of `1 / |Aut (∏ i, O ⧸ 𝔪 ^ μ i)|` over the partitions `μ` of `n`. This holds for every discrete
valuation ring `O`.

The proof counts submodules, following Cohen and Lenstra. A submodule of `O ^ k` of colength `n` is
the kernel of a surjection from `O ^ k` to a module `M` of length `n`, unique up to `Aut M`, so
there are `∑_{[M]} |Sur(O ^ k, M)| / |Aut M|` of them. Their number is also the Gaussian binomial
coefficient `[n + k - 1, k - 1]_q`
(`TauCeti.IsDiscreteValuationRing.card_submodule_length_quotient_eq_gaussianBinomial`). Divide both
expressions by `|Hom(O ^ k, M)| = q ^ (n k)` and let `k` tend to infinity: almost all maps become
surjective, and the sum tends to the mass.

## Main results

* `ModuleCat.finite_isomorphismClasses_hasLength`: there are finitely many isomorphism classes of
  modules of length `n` over a discrete valuation ring.
* `ModuleCat.groupoidMass_hasLength_eq_sum_inv_natCard_linearEquiv`: the mass as a sum over the
  partitions of `n`.
* `ModuleCat.groupoidMass_hasLength`: the modules of length `n` have mass `q⁻ⁿ / (q⁻¹; q⁻¹)ₙ`.
* `ModuleCat.mk_groupoidMass_hasLength`: the generating series of these masses.
* `ModuleCat.groupoidMass_hasLength_eq_nilpotentMass`: comparison with nilpotent endomorphisms.

## References

* H. Cohen and H. W. Lenstra, *Heuristics on class groups of number fields*, in *Number Theory
  Noordwijkerhout 1983*, Lecture Notes in Math. 1068, Springer, 1984, §3.
-/

public section

open CategoryTheory Filter Finset Function IsLocalRing Module TauCeti Topology

universe v u

namespace ModuleCat

section DiscreteValuationRing

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n : ℕ}

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- An object of the category of modules of length `n` has finite length. -/
private theorem isFiniteLength_obj (M : (hasLength.{v} O n).FullSubcategory) :
    IsFiniteLength O M.obj :=
  Module.length_ne_top_iff.mp <| (hasLength_iff.mp M.property).trans_ne (ENat.natCast_ne_top n)

/-- The elementary divisors of a module of length `n`, as a partition of `n`. -/
private noncomputable def elementaryDivisorsPartition (M : (hasLength.{v} O n).FullSubcategory) :
    n.Partition where
  parts := IsDiscreteValuationRing.elementaryDivisors O M.obj
  parts_pos := IsDiscreteValuationRing.pos_of_mem_elementaryDivisors
  parts_sum := by
    exact_mod_cast (IsDiscreteValuationRing.length_eq_sum_elementaryDivisors
      (isFiniteLength_obj M)).symm.trans (hasLength_iff.mp M.property)

/-- Two modules of length `n` are isomorphic exactly when they have the same partition of
elementary divisors. -/
private theorem nonempty_iso_iff_elementaryDivisorsPartition_eq
    {M N : (hasLength.{v} O n).FullSubcategory} :
    Nonempty (M ≅ N) ↔ elementaryDivisorsPartition M = elementaryDivisorsPartition N := by
  rw [nonempty_iso_fullSubcategory_iff, Nat.Partition.ext_iff]
  exact IsDiscreteValuationRing.nonempty_linearEquiv_iff_elementaryDivisors_eq
    (isFiniteLength_obj M) (isFiniteLength_obj N)

variable (O n) in
/-- Over a discrete valuation ring there are finitely many isomorphism classes of modules of length
`n`: they are classified by their elementary divisors, which form a partition of `n`. -/
instance finite_isomorphismClasses_hasLength :
    Finite (_root_.Quotient (isIsomorphicSetoid (hasLength.{v} O n).FullSubcategory)) :=
  .of_injective (fun c ↦ elementaryDivisorsPartition c.out) fun _ _ hc ↦
    _root_.Quotient.out_equiv_out.mp (nonempty_iso_iff_elementaryDivisorsPartition_eq.mpr hc)

variable (O n) in
/-- **The mass of the modules of length `n` as a sum over partitions.** Over a discrete valuation
ring with maximal ideal `𝔪`, the modules `∏ i, O ⧸ 𝔪 ^ μ i`, one for each partition `μ` of `n`,
represent every isomorphism class of modules of length `n` exactly once, so their inverse
automorphism counts add up to the mass. -/
theorem groupoidMass_hasLength_eq_sum_inv_natCard_linearEquiv :
    groupoidMass (hasLength.{u} O n).FullSubcategory =
      ∑ μ : n.Partition, (Nat.card
        ((Π i : Fin μ.parts.toList.length, O ⧸ maximalIdeal O ^ μ.parts.toList.get i) ≃ₗ[O]
          Π i : Fin μ.parts.toList.length, O ⧸ maximalIdeal O ^ μ.parts.toList.get i) : ℚ)⁻¹ := by
  have hparts (μ : n.Partition) : univ.val.map μ.parts.toList.get = μ.parts := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  let s (μ : n.Partition) : (hasLength.{u} O n).FullSubcategory :=
    ⟨of O (Π i : Fin μ.parts.toList.length, O ⧸ maximalIdeal O ^ μ.parts.toList.get i), by
      rw [hasLength_iff, IsDiscreteValuationRing.length_pi_quotient_pow_maximalIdeal,
        Finset.sum_eq_multiset_sum, hparts, μ.parts_sum]⟩
  have hs (μ : n.Partition) : elementaryDivisorsPartition (s μ) = μ :=
    Nat.Partition.ext <|
      (IsDiscreteValuationRing.elementaryDivisors_eq_of_linearEquiv (.refl O _)).trans <| by
        rw [hparts, Multiset.filter_eq_self]
        exact fun _ ↦ μ.parts_pos
  rw [groupoidMass_eq_finsum s, finsum_eq_sum_of_fintype]
  · exact sum_congr rfl fun μ _ ↦ by rw [natCard_aut_fullSubcategory]
  · refine ⟨fun μ ν h ↦ ?_, fun c ↦ ?_⟩
    · rw [← hs μ, ← hs ν]
      exact nonempty_iso_iff_elementaryDivisorsPartition_eq.mp (Quotient.exact h)
    · induction c using Quotient.inductionOn with | _ M =>
      exact ⟨elementaryDivisorsPartition M,
        Quotient.sound (nonempty_iso_iff_elementaryDivisorsPartition_eq.mpr (hs _))⟩

variable [Finite (ResidueField O)]

/-- Sorting the submodules of colength `n` of `O ^ k` by the isomorphism class of the quotient:
the class of `M` receives `#Sur(O ^ k, M) / #Aut M` submodules. -/
private theorem natCard_submodule_eq_sum (k : ℕ)
    [Fintype (_root_.Quotient (isIsomorphicSetoid (hasLength.{v} O n).FullSubcategory))] :
    (Nat.card {L : Submodule O (Fin k → O) // Module.length O ((Fin k → O) ⧸ L) = n} : ℝ) =
      ∑ c : _root_.Quotient (isIsomorphicSetoid (hasLength.{v} O n).FullSubcategory),
        (Nat.card {f : (Fin k → O) →ₗ[O] c.out.obj // Surjective f} : ℝ) *
          (Nat.card (Aut c.out) : ℝ)⁻¹ := by
  let g : (Σ c : _root_.Quotient (isIsomorphicSetoid (hasLength.{v} O n).FullSubcategory),
      {L : Submodule O (Fin k → O) // Nonempty (((Fin k → O) ⧸ L) ≃ₗ[O] c.out.obj)}) →
      {L : Submodule O (Fin k → O) // Module.length O ((Fin k → O) ⧸ L) = n} :=
    fun p ↦ ⟨p.snd.val, p.snd.property.some.length_eq.trans (hasLength_iff.mp p.fst.out.property)⟩
  have hg : Bijective g := by
    refine ⟨fun ⟨c, L, ⟨e⟩⟩ ⟨c', L', ⟨e'⟩⟩ h ↦ ?_, fun ⟨L, hL⟩ ↦ ?_⟩
    · obtain rfl : L = L' := congrArg Subtype.val h
      obtain rfl : c = c' := _root_.Quotient.out_equiv_out.mp
        (nonempty_iso_fullSubcategory_iff.mpr ⟨e.symm.trans e'⟩)
      rfl
    · -- The finite module `O ^ k ⧸ L` has a copy in every universe.
      have : Finite ((Fin k → O) ⧸ L) := finite_of_length_eq hL
      have : Small.{v} ((Fin k → O) ⧸ L) := Countable.toSmall _
      let e : Shrink.{v} ((Fin k → O) ⧸ L) ≃ₗ[O] ((Fin k → O) ⧸ L) := Shrink.linearEquiv O _
      let M : (hasLength.{v} O n).FullSubcategory :=
        ⟨of O (Shrink.{v} ((Fin k → O) ⧸ L)), hasLength_iff.mpr (e.length_eq.trans hL)⟩
      have ⟨e'⟩ := nonempty_iso_fullSubcategory_iff.mp
        (_root_.Quotient.mk_out (s := isIsomorphicSetoid _) M)
      exact ⟨⟨⟦M⟧, L, ⟨e.symm.trans e'.symm⟩⟩, rfl⟩
  have := IsDiscreteValuationRing.finite_submodule_length_quotient_eq (O := O) (M := Fin k → O) n
  have (c : _root_.Quotient (isIsomorphicSetoid (hasLength.{v} O n).FullSubcategory)) :
      Finite {L : Submodule O (Fin k → O) // Nonempty (((Fin k → O) ⧸ L) ≃ₗ[O] c.out.obj)} :=
    .of_injective (fun L ↦ g ⟨c, L⟩) (hg.injective.comp sigma_mk_injective)
  rw [← Nat.card_eq_of_bijective g hg, Nat.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have := finite_of_length_eq (hasLength_iff.mp c.out.property)
  have : Finite (c.out.obj ≃ₗ[O] c.out.obj) := .of_injective _ DFunLike.coe_injective
  rw [natCard_linearMap_surjective_eq_mul, natCard_aut_fullSubcategory, Nat.cast_mul,
    mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

variable (O n) in
/-- **The mass of the modules of length `n`** over a discrete valuation ring whose residue field has
`q` elements is `∑ 1 / |Aut M| = q⁻ⁿ / (q⁻¹; q⁻¹)ₙ`, the sum running over the isomorphism classes of
modules `M` of length `n`. -/
theorem groupoidMass_hasLength :
    groupoidMass (hasLength.{v} O n).FullSubcategory =
      (Nat.card (ResidueField O) : ℚ)⁻¹ ^ n /
        qPochhammer (Nat.card (ResidueField O) : ℚ)⁻¹ (Nat.card (ResidueField O) : ℚ)⁻¹ n := by
  let := Fintype.ofFinite
    (_root_.Quotient (isIsomorphicSetoid (hasLength.{v} O n).FullSubcategory))
  set q := Nat.card (ResidueField O) with hqO
  have hq : 1 < q := Finite.one_lt_card
  -- Dividing by `#Hom(O ^ k, M) = q ^ (n k)`, almost all maps being surjective, in the limit each
  -- class contributes `1 / #Aut M`.
  have h₁ : Tendsto (fun k : ℕ ↦ (Nat.card
      {L : Submodule O (Fin k → O) // Module.length O ((Fin k → O) ⧸ L) = n} : ℝ) /
        (q ^ n : ℕ) ^ k) atTop (𝓝 (groupoidMass (hasLength.{v} O n).FullSubcategory : ℝ)) := by
    rw [groupoidMass_eq_finsum_out, finsum_eq_sum_of_fintype]
    push_cast
    refine (tendsto_finsetSum univ fun c _ ↦ ?_).congr fun k ↦ (by
      rw [natCard_submodule_eq_sum.{v}, Finset.sum_div])
    have := finite_of_length_eq (hasLength_iff.mp c.out.property)
    simpa only [natCard_eq_pow_of_length_eq (hasLength_iff.mp c.out.property), one_mul,
      div_mul_eq_mul_div, Nat.cast_pow] using
      (tendsto_natCard_linearMap_surjective_div (R := O) c.out.obj).mul_const
        (Nat.card (Aut c.out) : ℝ)⁻¹
  -- The same quotients are Gaussian binomials divided by powers of `q`.
  have h₂ := (tendsto_gaussianBinomial_add_div_pow (q := (q : ℝ)) (by simpa using hq) n).const_mul
    ((q : ℝ)⁻¹ ^ n)
  have h := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr h₁) <| h₂.congr fun j ↦ by
    rw [IsDiscreteValuationRing.card_submodule_length_quotient_eq_gaussianBinomial
      (O := O) (M := Fin (j + 1) → O) (finrank_fin_fun O) n, ← hqO, ← Nat.coe_castRingHom,
      map_gaussianBinomial, Nat.coe_castRingHom, Nat.cast_pow, pow_succ, ← pow_mul, inv_pow]
    field_simp
  rw [← Rat.cast_inj (α := ℝ), h]
  simp [qPochhammer_def, div_eq_mul_inv]

variable (O) in
/-- **The generating series of the masses of modules of finite length** over a discrete valuation
ring whose residue field has `q` elements is `U(q⁻¹ X)`, where `U = ∑ₙ Xⁿ / (q⁻¹; q⁻¹)ₙ` is the
formal reciprocal `q⁻¹`-Pochhammer series. -/
theorem mk_groupoidMass_hasLength :
    PowerSeries.mk (fun n ↦ groupoidMass (hasLength.{v} O n).FullSubcategory) =
      PowerSeries.rescale (Nat.card (ResidueField O) : ℚ)⁻¹
        (qPochhammerInvSeries (Nat.card (ResidueField O) : ℚ)⁻¹) := by
  ext n
  rw [PowerSeries.coeff_mk, groupoidMass_hasLength, PowerSeries.coeff_rescale,
    coeff_qPochhammerInvSeries, Ring.inverse_eq_inv', div_eq_mul_inv]

variable (O n) in
/-- The modules of length `n` over a discrete valuation ring with finite residue field `κ` have the
same mass as the nilpotent endomorphisms of `κ ^ n`, that is as the modules of length `n` over
`κ⟦t⟧`. The ring may have mixed characteristic. -/
theorem groupoidMass_hasLength_eq_nilpotentMass :
    groupoidMass (hasLength.{v} O n).FullSubcategory =
      nilpotentMass (ResidueField O) (Fin n → ResidueField O) := by
  rw [groupoidMass_hasLength, nilpotentMass_eq_qPochhammer, finrank_fin_fun]

end DiscreteValuationRing

end ModuleCat
