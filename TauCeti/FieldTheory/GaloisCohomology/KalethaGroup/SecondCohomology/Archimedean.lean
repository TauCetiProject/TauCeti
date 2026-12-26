/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.FirstCohomology.Archimedean
import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.Hom
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.Duality
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteCyclic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.ContinuousDual

/-!
# The second cohomology of Kaletha's group over the real and the complex numbers

Let `F` be `ℝ`, or the completion of a field at an infinite place, let `Γ` be its absolute Galois
group and let `u = lim Res_{E/F} μ_n / μ_n` be Kaletha's profinite group. Then `H²(Γ, u)` is `ℤ/2`
if `F` is real, and `0` if `F` is complex.

In the real case `Γ` has order two and acts trivially on `u`, so `H²(Γ, u) = u / 2u`. There is
exactly one nonzero continuous homomorphism `χ : u → ℤ/2`, because `Hom(u, μ₂)^Γ` has two elements
(`TauCeti.KalethaGroup.natCard_hom_kummerCoeff`). As `u` is profinite and abelian, `2u` is its
pro-`2` Frattini subgroup, which is the common kernel of the continuous homomorphisms `u → ℤ/2`.
This is the kernel of `χ`, so `χ` identifies `u / 2u` with `ℤ/2`. The class of a cocycle `f` goes to
`χ (f (1, σ) + f (σ, σ))`, where `σ` is the complex conjugation.

## Main definitions

* `TauCeti.KalethaGroup.H2EquivZModTwo`: the isomorphism `H²(Γ, u) ≃ ℤ/2` given by `χ`.

## Main results

* `TauCeti.KalethaGroup.existsUnique_continuous_hom_zmod_two`: there is exactly one nonzero
  continuous homomorphism `u → ℤ/2`.
* `TauCeti.KalethaGroup.nonempty_H2_real_addEquiv`: `H²(Γ, u) ≃ ℤ/2` for `F = ℝ`.
* `TauCeti.KalethaGroup.nonempty_H2_completion_addEquiv`: the same for the completion at a real
  place.
* `TauCeti.KalethaGroup.subsingleton_H2_completion`: `H²(Γ, u) = 0` for the completion at a complex
  place.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Theorem 3.1.
-/

public section

namespace TauCeti.KalethaGroup

open ContCohomology NumberField

section Inverting

variable {F : Type*} [Field F] (h2 : Nat.card (AbsoluteGaloisGroup F) = 2) (hF : (2 : F) ≠ 0)
  (hneg : ∀ (n : ℕ) [NeZero n] (g : AbsoluteGaloisGroup F), g ≠ 1 →
    ∀ ζ : KummerCoeff F n, g • ζ = -ζ)

include h2 hF hneg

/-- **If the absolute Galois group has order two and its nontrivial element inverts the roots of
unity, then there is exactly one nonzero continuous homomorphism `u → ℤ/2`.** -/
theorem existsUnique_continuous_hom_zmod_two :
    ∃! χ : KalethaGroup F →+ ZMod 2, Continuous χ ∧ χ ≠ 0 := by
  have : Finite (AbsoluteGaloisGroup F) := Nat.finite_of_card_ne_zero (h2 ▸ two_ne_zero)
  have : FiniteDimensional F (SeparableClosure F) := IsGalois.finiteDimensional_of_finite F _
  let E : FiniteGaloisIntermediateField F (SeparableClosure F) :=
    { toIntermediateField := ⊤
      finiteDimensional := inferInstance
      isGalois := IsGalois.of_algEquiv IntermediateField.topEquiv.symm }
  have hE : Module.finrank F E = 2 :=
    IntermediateField.finrank_top'.trans ((IsGalois.card_aut_eq_finrank F _).symm.trans h2)
  have hF' : ((2 : ℕ) : F) ≠ 0 := by exact_mod_cast hF
  let e : KummerCoeff F 2 ≃+ ZMod 2 := kummerCoeffAddEquivZMod (IsUnit.mk0 _ hF')
  have hsmul (g : AbsoluteGaloisGroup F) (t : ZMod 2) : g • e.symm t = e.symm t := by
    by_cases hg : g = 1
    · rw [hg, one_smul]
    · rw [hneg 2 g hg, ← map_neg, ZMod.neg_eq_self_mod_two]
  -- `Hom(u, μ₂)^Γ` is the group of continuous homomorphisms `u → ℤ/2`
  let T : {χ : KalethaGroup F →+ ZMod 2 // Continuous χ} ≃
      {f : KalethaGroup F →+[AbsoluteGaloisGroup F] KummerCoeff F 2 // Continuous f} :=
    { toFun χ := ⟨{ e.symm.toAddMonoidHom.comp χ.val with
          map_smul' := fun g x ↦ by
            simpa [smul_eq_self_of_forall_smul_eq_neg (.inl h2) hneg] using (hsmul g _).symm },
        (continuous_of_discreteTopology (f := e.symm)).comp χ.property⟩
      invFun f := ⟨e.toAddMonoidHom.comp f.val.toAddMonoidHom,
        (continuous_of_discreteTopology (f := e)).comp f.property⟩
      left_inv χ := Subtype.ext (AddMonoidHom.ext fun x ↦ e.apply_symm_apply _)
      right_inv f := Subtype.ext (DistribMulActionHom.ext fun x ↦ e.symm_apply_apply _) }
  have hcard : Nat.card {χ : KalethaGroup F →+ ZMod 2 // Continuous χ} = 2 :=
    (Nat.card_congr T).trans (natCard_hom_kummerCoeff hF' E hE.symm.dvd)
  obtain ⟨χ, hχ, huniq⟩ := (Nat.card_eq_two_iff' ⟨0, continuous_zero⟩).1 hcard
  exact ⟨χ.val, ⟨χ.property, fun h ↦ hχ (Subtype.ext h)⟩, fun ψ hψ ↦
    congrArg Subtype.val (huniq ⟨ψ, hψ.1⟩ fun h ↦ hψ.2 (congrArg Subtype.val h))⟩

/-- The kernel of the nonzero continuous homomorphism `u → ℤ/2` is `2u`. -/
theorem ker_eq_range_nsmul_two {χ : KalethaGroup F →+ ZMod 2} (hχ : Continuous χ) (h0 : χ ≠ 0) :
    χ.ker = (nsmulAddMonoidHom (α := KalethaGroup F) 2).range := by
  ext y
  constructor
  · intro hy
    have hy' : Multiplicative.ofAdd y ∈ proPFrattini 2 (Multiplicative (KalethaGroup F)) := by
      rw [proPFrattini_eq_iInf_ker, Subgroup.mem_iInf]
      intro ψ
      let ψ' : KalethaGroup F →+ ZMod 2 := AddMonoidHom.toMultiplicative.symm ψ.toMonoidHom
      by_cases hψ : ψ' = 0
      · exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun hψ y)
      · have h := (existsUnique_continuous_hom_zmod_two h2 hF hneg).unique
          (y₁ := ψ') ⟨ψ.continuous_toFun, hψ⟩ ⟨hχ, h0⟩
        exact congrArg Multiplicative.ofAdd ((DFunLike.congr_fun h y).trans hy)
    obtain ⟨a, ha⟩ := (mem_proPFrattini_iff_exists_pow Nat.prime_two).1 hy'
    exact ⟨a.toAdd, congrArg Multiplicative.toAdd ha⟩
  · rintro ⟨a, rfl⟩
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, map_nsmul, CharTwo.two_nsmul]

/-- **The second cohomology of `u` is `ℤ/2`** if the absolute Galois group has order two and its
nontrivial element `σ` inverts the roots of unity: the isomorphism is given by the nonzero
continuous homomorphism `χ : u → ℤ/2`. -/
noncomputable def H2EquivZModTwo {σ : AbsoluteGaloisGroup F} (hσ : σ ≠ 1)
    {χ : KalethaGroup F →+ ZMod 2} (hχ : Continuous χ) (h0 : χ ≠ 0) :
    H2 (AbsoluteGaloisGroup F) (KalethaGroup F) ≃+ ZMod 2 :=
  have : Finite (AbsoluteGaloisGroup F) := Nat.finite_of_card_ne_zero (h2 ▸ two_ne_zero)
  letI : Fintype (AbsoluteGaloisGroup F) := Fintype.ofFinite _
  have hsurj : Function.Surjective χ := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 h0
    intro t
    obtain rfl | rfl : t = 0 ∨ t = 1 := by decide +revert
    · exact ⟨0, map_zero χ⟩
    · exact ⟨x, (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) _ hx⟩
  (explicitH2CyclicEquivOfSMulEqSelf _ _ σ (fun _ ↦ mem_zpowers_of_prime_card h2 hσ)
    (smul_eq_self_of_forall_smul_eq_neg (.inl h2) hneg)).trans <|
    (QuotientAddGroup.quotientAddEquivOfEq
      (by rw [h2]; exact (ker_eq_range_nsmul_two h2 hF hneg hχ h0).symm)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective χ hsurj)

/-- The isomorphism `H²(Γ, u) ≃ ℤ/2` sends the class of a cocycle `f` to
`χ (f (1, σ) + f (σ, σ))`. -/
@[simp]
theorem H2EquivZModTwo_mk {σ : AbsoluteGaloisGroup F} (hσ : σ ≠ 1)
    {χ : KalethaGroup F →+ ZMod 2} (hχ : Continuous χ) (h0 : χ ≠ 0)
    (f : Z2 (AbsoluteGaloisGroup F) (KalethaGroup F)) :
    H2EquivZModTwo h2 hF hneg hσ hχ h0 (f : H2 (AbsoluteGaloisGroup F) (KalethaGroup F)) =
      χ ((f : AbsoluteGaloisGroup F × AbsoluteGaloisGroup F → KalethaGroup F) (1, σ) +
        (f : AbsoluteGaloisGroup F × AbsoluteGaloisGroup F → KalethaGroup F) (σ, σ)) := by
  have : Finite (AbsoluteGaloisGroup F) := Nat.finite_of_card_ne_zero (h2 ▸ two_ne_zero)
  let _ : Fintype (AbsoluteGaloisGroup F) := Fintype.ofFinite _
  classical
  have huniv : (Finset.univ : Finset (AbsoluteGaloisGroup F)) = {1, σ} :=
    (Finset.eq_univ_of_card _ (by
      rw [Finset.card_pair hσ.symm, ← Nat.card_eq_fintype_card, h2])).symm
  rw [← Finset.sum_pair (f := fun x ↦
    (f : AbsoluteGaloisGroup F × AbsoluteGaloisGroup F → KalethaGroup F) (x, σ)) hσ.symm, ← huniv,
    H2EquivZModTwo, AddEquiv.trans_apply, explicitH2CyclicEquivOfSMulEqSelf_mk]
  rfl

/-- **The second cohomology of `u` is `ℤ/2`** if the absolute Galois group has order two and its
nontrivial element inverts the roots of unity. -/
theorem nonempty_H2_addEquiv_of_forall_smul_eq_neg :
    Nonempty (H2 (AbsoluteGaloisGroup F) (KalethaGroup F) ≃+ ZMod 2) := by
  have : Finite (AbsoluteGaloisGroup F) := Nat.finite_of_card_ne_zero (h2 ▸ two_ne_zero)
  have : Nontrivial (AbsoluteGaloisGroup F) :=
    Finite.one_lt_card_iff_nontrivial.1 (h2 ▸ one_lt_two)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : AbsoluteGaloisGroup F)
  obtain ⟨χ, ⟨hχ, h0⟩, -⟩ := existsUnique_continuous_hom_zmod_two h2 hF hneg
  exact ⟨H2EquivZModTwo h2 hF hneg hσ hχ h0⟩

end Inverting

/-- **The second cohomology of `u` over `ℝ` is `ℤ/2`** (Kaletha, Theorem 3.1). -/
theorem nonempty_H2_real_addEquiv :
    Nonempty (H2 (AbsoluteGaloisGroup ℝ) (KalethaGroup ℝ) ≃+ ZMod 2) :=
  nonempty_H2_addEquiv_of_forall_smul_eq_neg natCard_absoluteGaloisGroup_real two_ne_zero
    fun _ _ _ hg => ClassFieldTheory.smul_kummerCoeff_real_eq_neg hg

variable {K : Type*} [Field K] (w : InfinitePlace K)

/-- **The second cohomology of `u` over the completion at a real place is `ℤ/2`.** -/
theorem nonempty_H2_completion_addEquiv (hw : w.IsReal) :
    Nonempty (H2 (AbsoluteGaloisGroup w.Completion) (KalethaGroup w.Completion) ≃+ ZMod 2) :=
  nonempty_H2_addEquiv_of_forall_smul_eq_neg (w.natCard_absoluteGaloisGroup_of_isReal hw)
    two_ne_zero fun _ _ _ hg => ClassFieldTheory.smul_kummerCoeff_completion_eq_neg w hg

/-- **The second cohomology of `u` over the completion at a complex place vanishes.** -/
theorem subsingleton_H2_completion (hw : w.IsComplex) :
    Subsingleton (H2 (AbsoluteGaloisGroup w.Completion) (KalethaGroup w.Completion)) := by
  have := ClassFieldTheory.subsingleton_absoluteGaloisGroup_of_isComplex w hw
  let _ : Fintype (AbsoluteGaloisGroup w.Completion) := Fintype.ofFinite _
  have hrange : (nsmulAddMonoidHom (α := KalethaGroup w.Completion)
      (Nat.card (AbsoluteGaloisGroup w.Completion))).range = ⊤ :=
    AddMonoidHom.range_eq_top.2 fun x ↦ ⟨x, by
      rw [nsmulAddMonoidHom_apply, Nat.card_unique, one_nsmul]⟩
  have : Subsingleton (KalethaGroup w.Completion ⧸ (nsmulAddMonoidHom
      (α := KalethaGroup w.Completion) (Nat.card (AbsoluteGaloisGroup w.Completion))).range) := by
    rw [hrange]
    exact QuotientAddGroup.subsingleton_quotient_top
  exact (explicitH2CyclicEquivOfSMulEqSelf _ _ 1
    (fun x ↦ Subsingleton.elim 1 x ▸ Subgroup.one_mem _)
    fun x m ↦ by rw [Subsingleton.elim x 1, one_smul]).injective.subsingleton

end TauCeti.KalethaGroup
