/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Data.ZMod.Two
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Torsion
import TauCeti.FieldTheory.GaloisCohomology.FiniteOrder
import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.FirstCohomology.Archimedean
import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.Hom
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteCyclic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.ContinuousDual

/-!
# The second cohomology of Kaletha's group over the real and the complex numbers

Let `F` be `ℝ`, or the completion of a field at an infinite place, let `Γ` be its absolute Galois
group and let `u = lim Res_{E/F} μ_n / μ_n` be Kaletha's profinite group. Then `H²(Γ, u)` is `ℤ/2`
if `F` is real, and `0` if `F` is complex.

The real case uses only that `Γ` has order two. By the Artin–Schreier theorem, `F` then has
characteristic zero and the element `σ ≠ 1` of `Γ` inverts the roots of unity. So `Γ` acts trivially
on `u`, and `H²(Γ, u) = u / 2u`. There is exactly one nonzero continuous homomorphism `χ : u → ℤ/2`,
because `Hom(u, μ₂)^Γ` has two elements (`TauCeti.KalethaGroup.natCard_hom_kummerCoeff`). As `u` is
profinite and abelian, `2u` is its pro-`2` Frattini subgroup, which is the common kernel of the
continuous homomorphisms `u → ℤ/2`. This is the kernel of `χ`, so `χ` identifies `u / 2u` with
`ℤ/2`. The class of a cocycle `f` goes to `χ (f (1, σ) + f (σ, σ))`.

## Main definitions

* `TauCeti.KalethaGroup.H2EquivZModTwo`: if `Γ` has order two, the isomorphism `H²(Γ, u) ≃ ℤ/2`
  given by `χ`.

## Main results

* `TauCeti.KalethaGroup.existsUnique_continuous_hom_zmod_two`: if `Γ` has order two, there is
  exactly one nonzero continuous homomorphism `χ : u → ℤ/2`.
* `TauCeti.KalethaGroup.ker_eq_range_nsmul_two`: if `Γ` has order two, the kernel of each
  nonzero homomorphism `u → ℤ/2` is `2u`.
* `TauCeti.KalethaGroup.nonempty_H2_real_addEquiv`: `H²(Γ, u) ≃ ℤ/2` for `F = ℝ`.
* `TauCeti.KalethaGroup.nonempty_H2_completion_addEquiv_of_isReal`: the same for the completion at a
  real place.
* `TauCeti.KalethaGroup.subsingleton_H2_completion_of_isComplex`: `H²(Γ, u) = 0` for the completion
  at a complex place.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Theorem 3.1.
-/

public section

namespace TauCeti.KalethaGroup

open ContCohomology NumberField

section OrderTwo

variable {F : Type*} [Field F] (h2 : Nat.card (AbsoluteGaloisGroup F) = 2)

include h2

private theorem smul_kummerCoeff_eq_neg (n : ℕ) [NeZero n] (g : AbsoluteGaloisGroup F) (hg : g ≠ 1)
    (ζ : KummerCoeff F n) : g • ζ = -ζ :=
  have : Finite (AbsoluteGaloisGroup F) := Nat.finite_of_card_ne_zero (h2 ▸ two_ne_zero)
  smul_kummerCoeff_eq_neg_of_isOfFinOrder (isOfFinOrder_of_finite g) hg ζ

private theorem natCast_two_ne_zero : ((2 : ℕ) : F) ≠ 0 := by
  have : Finite (AbsoluteGaloisGroup F) := Nat.finite_of_card_ne_zero (h2 ▸ two_ne_zero)
  have : Nontrivial (AbsoluteGaloisGroup F) :=
    Finite.one_lt_card_iff_nontrivial.1 (h2 ▸ one_lt_two)
  let e := (absoluteGaloisGroupRestrictEquiv F).symm.toMulEquiv
  have : Finite (Field.absoluteGaloisGroup F) := .of_equiv _ e.toEquiv
  have : Nontrivial (Field.absoluteGaloisGroup F) := e.symm.toEquiv.nontrivial
  obtain ⟨τ, hτ⟩ := exists_ne (1 : Field.absoluteGaloisGroup F)
  have := Field.absoluteGaloisGroup.isFormallyReal_of_isOfFinOrder τ (isOfFinOrder_of_finite τ) hτ
  exact Nat.cast_ne_zero.2 two_ne_zero

/-- **If the absolute Galois group has order two, then there is exactly one nonzero continuous
homomorphism `u → ℤ/2`.** -/
theorem existsUnique_continuous_hom_zmod_two :
    ∃! χ : KalethaGroup F →+ ZMod 2, Continuous χ ∧ χ ≠ 0 := by
  have hF := natCast_two_ne_zero h2
  have hneg := smul_kummerCoeff_eq_neg h2
  have : Finite (AbsoluteGaloisGroup F) := Nat.finite_of_card_ne_zero (h2 ▸ two_ne_zero)
  have : FiniteDimensional F (SeparableClosure F) := IsGalois.finiteDimensional_of_finite F _
  let E : FiniteGaloisIntermediateField F (SeparableClosure F) :=
    { toIntermediateField := ⊤
      finiteDimensional := inferInstance
      isGalois := IsGalois.of_algEquiv IntermediateField.topEquiv.symm }
  have hE : Module.finrank F E = 2 :=
    IntermediateField.finrank_top'.trans ((IsGalois.card_aut_eq_finrank F _).symm.trans h2)
  let e : KummerCoeff F 2 ≃+ ZMod 2 := kummerCoeffAddEquivZMod (IsUnit.mk0 _ hF)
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
    (Nat.card_congr T).trans (natCard_hom_kummerCoeff hF E hE.symm.dvd)
  obtain ⟨χ, hχ, huniq⟩ := (Nat.card_eq_two_iff' ⟨0, continuous_zero⟩).1 hcard
  exact ⟨χ.val, ⟨χ.property, fun h ↦ hχ (Subtype.ext h)⟩, fun ψ hψ ↦
    congrArg Subtype.val (huniq ⟨ψ, hψ.1⟩ fun h ↦ hψ.2 (congrArg Subtype.val h))⟩

private theorem ker_eq_range_nsmul_two_of_continuous {χ : KalethaGroup F →+ ZMod 2}
    (hχ : Continuous χ) (h0 : χ ≠ 0) :
    χ.ker = (nsmulAddMonoidHom (α := KalethaGroup F) 2).range := by
  let φ : Multiplicative (KalethaGroup F) →ₜ* Multiplicative (ZMod 2) :=
    { toMonoidHom := AddMonoidHom.toMultiplicative χ
      continuous_toFun := hχ }
  -- a continuous homomorphism `u → ℤ/2` is `0` or `χ`, so it factors through `χ`
  have hφ := φ.ker_eq_range_powMonoidHom_of_forall_exists_comp_eq fun ψ ↦ by
    let ψ' : KalethaGroup F →+ ZMod 2 := AddMonoidHom.toMultiplicative.symm ψ.toMonoidHom
    by_cases hψ : ψ' = 0
    · exact ⟨1, ContinuousMonoidHom.ext fun y ↦
        congrArg Multiplicative.ofAdd (DFunLike.congr_fun hψ y.toAdd).symm⟩
    · have h := (existsUnique_continuous_hom_zmod_two h2).unique
        (y₁ := χ) (y₂ := ψ') ⟨hχ, h0⟩ ⟨ψ.continuous_toFun, hψ⟩
      exact ⟨.id _, ContinuousMonoidHom.ext fun y ↦
        congrArg Multiplicative.ofAdd (DFunLike.congr_fun h y.toAdd)⟩
  -- `Multiplicative` changes only the notation: the two kernels and the two ranges have the same
  -- elements by definition
  exact AddSubgroup.ext fun y ↦ SetLike.ext_iff.1 hφ (Multiplicative.ofAdd y)

/-- If the absolute Galois group has order two, the kernel of each nonzero homomorphism `u → ℤ/2` is
`2u`. So the homomorphism is unique and continuous. -/
theorem ker_eq_range_nsmul_two {χ : KalethaGroup F →+ ZMod 2} (h0 : χ ≠ 0) :
    χ.ker = (nsmulAddMonoidHom (α := KalethaGroup F) 2).range := by
  obtain ⟨ψ, ⟨hψ, hψ0⟩, -⟩ := existsUnique_continuous_hom_zmod_two h2
  have hker := ker_eq_range_nsmul_two_of_continuous h2 hψ hψ0
  have hle : ψ.ker ≤ χ.ker := by
    rw [hker]
    rintro - ⟨y, rfl⟩
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, map_nsmul, ZModModule.char_nsmul_eq_zero]
  refine (le_antisymm (fun y hy ↦ ?_) hle).trans hker
  -- if `ψ y = 1`, then `x - y` is in the kernel of `ψ` for each `x` with `χ x = 1`
  obtain ⟨x, hx⟩ := AddMonoidHom.exists_eq_one_of_ne_zero h0
  have h1 {z : KalethaGroup F} (hz : z ∉ ψ.ker) : ψ z = 1 :=
    (ψ z).eq_zero_or_eq_one.resolve_left hz
  by_contra hy1
  have hx1 : x ∉ ψ.ker := fun h ↦ one_ne_zero (hx.symm.trans (hle h))
  have hxy : x - y ∈ ψ.ker := by rw [AddMonoidHom.mem_ker, map_sub, h1 hx1, h1 hy1, sub_self]
  have hχ := hle hxy
  rw [AddMonoidHom.mem_ker, map_sub, hx, AddMonoidHom.mem_ker.1 hy, sub_zero] at hχ
  exact one_ne_zero hχ

/-- **The second cohomology of `u` is `ℤ/2`** if the absolute Galois group has order two:
the isomorphism is given by the nonzero homomorphism `χ : u → ℤ/2`. -/
noncomputable def H2EquivZModTwo {σ : AbsoluteGaloisGroup F} (hσ : σ ≠ 1)
    {χ : KalethaGroup F →+ ZMod 2} (h0 : χ ≠ 0) :
    H2 (AbsoluteGaloisGroup F) (KalethaGroup F) ≃+ ZMod 2 :=
  have : Finite (AbsoluteGaloisGroup F) := Nat.finite_of_card_ne_zero (h2 ▸ two_ne_zero)
  letI : Fintype (AbsoluteGaloisGroup F) := Fintype.ofFinite _
  have hsurj : Function.Surjective χ := by
    obtain ⟨x, hx⟩ := AddMonoidHom.exists_eq_one_of_ne_zero h0
    exact fun t ↦ t.eq_zero_or_eq_one.elim (fun h ↦ ⟨0, by rw [h, map_zero]⟩)
      fun h ↦ ⟨x, hx.trans h.symm⟩
  (explicitH2CyclicEquivOfSMulEqSelf _ _ σ (fun _ ↦ mem_zpowers_of_prime_card h2 hσ)
    (smul_eq_self_of_forall_smul_eq_neg (.inl h2) (smul_kummerCoeff_eq_neg h2))).trans <|
    (QuotientAddGroup.quotientAddEquivOfEq
      (by rw [h2]; exact (ker_eq_range_nsmul_two h2 h0).symm)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective χ hsurj)

/-- The isomorphism `H²(Γ, u) ≃ ℤ/2` sends the class of a cocycle `f` to
`χ (f (1, σ) + f (σ, σ))`. -/
@[simp]
theorem H2EquivZModTwo_mk {σ : AbsoluteGaloisGroup F} (hσ : σ ≠ 1)
    {χ : KalethaGroup F →+ ZMod 2} (h0 : χ ≠ 0)
    (f : Z2 (AbsoluteGaloisGroup F) (KalethaGroup F)) :
    H2EquivZModTwo h2 hσ h0 (f : H2 (AbsoluteGaloisGroup F) (KalethaGroup F)) =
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
    H2EquivZModTwo, AddEquiv.trans_apply, explicitH2CyclicEquivOfSMulEqSelf_mk,
    AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk,
    TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk]

/-- **The second cohomology of `u` is `ℤ/2`** if the absolute Galois group has order two. -/
theorem nonempty_H2_addEquiv_of_natCard_eq_two :
    Nonempty (H2 (AbsoluteGaloisGroup F) (KalethaGroup F) ≃+ ZMod 2) := by
  have : Finite (AbsoluteGaloisGroup F) := Nat.finite_of_card_ne_zero (h2 ▸ two_ne_zero)
  have : Nontrivial (AbsoluteGaloisGroup F) :=
    Finite.one_lt_card_iff_nontrivial.1 (h2 ▸ one_lt_two)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : AbsoluteGaloisGroup F)
  obtain ⟨χ, ⟨-, h0⟩, -⟩ := existsUnique_continuous_hom_zmod_two h2
  exact ⟨H2EquivZModTwo h2 hσ h0⟩

end OrderTwo

/-- **The second cohomology of `u` over `ℝ` is `ℤ/2`** (Kaletha, Theorem 3.1). -/
theorem nonempty_H2_real_addEquiv :
    Nonempty (H2 (AbsoluteGaloisGroup ℝ) (KalethaGroup ℝ) ≃+ ZMod 2) :=
  nonempty_H2_addEquiv_of_natCard_eq_two natCard_absoluteGaloisGroup_real

variable {K : Type*} [Field K] (w : InfinitePlace K)

/-- **The second cohomology of `u` over the completion at a real place is `ℤ/2`.** -/
theorem nonempty_H2_completion_addEquiv_of_isReal (hw : w.IsReal) :
    Nonempty (H2 (AbsoluteGaloisGroup w.Completion) (KalethaGroup w.Completion) ≃+ ZMod 2) :=
  nonempty_H2_addEquiv_of_natCard_eq_two (w.natCard_absoluteGaloisGroup_of_isReal hw)

/-- **The second cohomology of `u` over the completion at a complex place vanishes.** -/
theorem subsingleton_H2_completion_of_isComplex (hw : w.IsComplex) :
    Subsingleton (H2 (AbsoluteGaloisGroup w.Completion) (KalethaGroup w.Completion)) := by
  have := ClassFieldTheory.subsingleton_absoluteGaloisGroup_of_isComplex w hw
  exact subsingleton_H2_of_subsingleton _ _

end TauCeti.KalethaGroup
