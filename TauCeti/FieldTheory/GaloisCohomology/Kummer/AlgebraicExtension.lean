/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.TensorPower
import TauCeti.FieldTheory.GaloisCohomology.Corestriction.GaloisSymbol
import TauCeti.RepresentationTheory.Homological.ContCohomology.ClosedSubgroup

/-!
# Change of field for `μₙ^{⊗h}` along an algebraic extension

Let `L/K` be an algebraic extension of fields, possibly infinite or inseparable, and `n ≠ 0`. This
file studies the kernel of the change of field `H^q(G_K, μₙ^{⊗h}) → H^q(G_L, μₙ^{⊗h})`
(`TauCeti.kummerTensorBaseChange`).

The group `G_L` embeds in `G_K` as a closed subgroup, and `μₙ(Kˢ) = μₙ(Lˢ)`
(`AlgHom.kummerCoeffBaseChange_bijective`), so the change of field
is the restriction to this subgroup. A class that restricts to zero on a closed subgroup of a
profinite group restricts to zero on an open subgroup containing it, and an open subgroup of `G_K`
containing `G_L` contains `G_E` for a finite separable subextension `E` of `L/K`. So the kernel for
`L/K` is the union of the kernels for the finite separable subextensions, and over those
corestriction bounds it by the degree.

## Main results

* `TauCeti.exists_finiteDimensional_kummerTensorBaseChange_eq_zero`: a class that vanishes over `L`
  vanishes over a finite separable subextension of `L/K`.
* `TauCeti.finrank_nsmul_eq_zero_of_kummerTensorBaseChange_eq_zero`: a class that vanishes over a
  finite extension `L` of `K` is killed by `[L : K]`.
* `TauCeti.kummerTensorBaseChange_injective`: for `h ≥ 1` the change of field is injective when the
  finite separable subextensions of `L/K` have degree prime to `n`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter I, §2.2, Proposition 8, for the
  cohomology of an inverse limit of profinite groups, and §2.4 for restriction and corestriction.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter I, §5.
-/

public section

namespace TauCeti

open CategoryTheory ContCohomology DiagonalTensorPower IntermediateField Module

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {n h q : ℕ}

local notation "μ⊗[" K ", " n ", " h "]" =>
  ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)

/-- If a class over `K` vanishes over the algebraic extension `L`, it restricts to zero on the image
of `G_L` in `G_K`: up to isomorphism, the change of field is the restriction to that image. -/
private theorem res_range_eq_zero_of_kummerTensorBaseChange_eq_zero [Algebra.IsAlgebraic K L]
    [NeZero n] (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    {x : continuousCohomology.{0, u, u} q μ⊗[K, n, h]}
    (hx : kummerTensorBaseChange K L n h q x = 0) :
    ContinuousCohomology.res (G := AbsoluteGaloisGroup K)
      (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range
      _ q x = 0 := by
  let φ := absoluteGaloisGroupMap τ
  let e : AbsoluteGaloisGroup L ≃* (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range :=
    MonoidHom.ofInjective τ.injective_absoluteGaloisGroupMap
  have he : Continuous e := φ.continuous_toFun.subtype_mk _
  let ψ : (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range →ₜ* AbsoluteGaloisGroup L :=
    { (e.symm : (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range →* _) with
      continuous_toFun := he.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) }
  have hψ (k) : φ (ψ k) = k := congrArg Subtype.val (e.apply_symm_apply k)
  let c := AddEquiv.ofBijective _ (τ.kummerCoeffBaseChange_bijective (n := n))
  have hc (k : (φ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range) (y : KummerCoeff L n) :
      c.symm (ψ k • y) = (k : AbsoluteGaloisGroup K) • c.symm y := by
    rw [AddEquiv.symm_apply_eq, ← hψ k]
    exact (congrArg (ψ k • ·) (c.apply_symm_apply y).symm).trans
      (kummerCoeffBaseChange_smul n τ (ψ k) (c.symm y)).symm
  refine (DiagonalTensorPower.resMap_resMap_eq_res φ _ (kummerCoeffBaseChange_smul n τ) h ψ hψ
    c.symm.toAddMonoidHom hc c.symm_apply_apply q x).symm.trans ?_
  rw [← kummerTensorBaseChange_eq_resMap n h q τ, hx]
  exact map_zero _

/-- **Vanishing at a finite stage**: if a class of `H^q(G_K, μₙ^{⊗h})` vanishes over the algebraic
extension `L` of `K`, it vanishes over a finite separable subextension of `L/K`. -/
theorem exists_finiteDimensional_kummerTensorBaseChange_eq_zero [Algebra.IsAlgebraic K L] [NeZero n]
    {x : continuousCohomology.{0, u, u} q μ⊗[K, n, h]}
    (hx : kummerTensorBaseChange K L n h q x = 0) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧
      kummerTensorBaseChange K E n h q x = 0 := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  obtain ⟨V, hV, hxV⟩ := ContinuousCohomology.exists_openSubgroup_le_res_eq_zero
    (ofDiscreteModule_isSmoothDiscrete ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h))
    (H := (absoluteGaloisGroupMap τ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K).range)
    (isCompact_range (absoluteGaloisGroupMap τ).continuous_toFun).isClosed
    (res_range_eq_zero_of_kummerTensorBaseChange_eq_zero τ hx)
  obtain ⟨E, hE, hsep, τ', hτ'⟩ := τ.exists_range_absoluteGaloisGroupMap_le_of_isOpen V.isOpen
    fun g ↦ hV ⟨g, rfl⟩
  refine ⟨E, hE, hsep, ?_⟩
  rw [kummerTensorBaseChange_eq_resMap n h q τ', DiagonalTensorPower.resMap_def]
  exact ContinuousCohomology.resMap_eq_zero_of_res_eq_zero _ _ hτ' hxV

/-- **The kernel of the change of field is killed by the degree**: if a class of
`H^q(G_K, μₙ^{⊗h})` vanishes over `L`, it is killed by `[L : K]`. The extension `L/K` need not be
separable, so there may be no corestriction from `L`. If `L/K` is infinite then `finrank K L = 0`
and the statement is vacuous. -/
theorem finrank_nsmul_eq_zero_of_kummerTensorBaseChange_eq_zero [NeZero n]
    {x : continuousCohomology.{0, u, u} q μ⊗[K, n, h]}
    (hx : kummerTensorBaseChange K L n h q x = 0) :
    finrank K L • x = 0 := by
  by_cases hfin : FiniteDimensional K L
  swap
  · rw [finrank_of_not_finite hfin, zero_smul]
  obtain ⟨E, _, _, hE⟩ := exists_finiteDimensional_kummerTensorBaseChange_eq_zero hx
  rw [← finrank_mul_finrank K E L, mul_comm, mul_smul,
    ← kummerTensorCor_kummerTensorBaseChange K n E IsSepClosed.lift, hE, map_zero, smul_zero]

/-- **Change of field is injective in degree prime to `n`**: if every finite separable subextension
of the algebraic extension `L/K` has degree prime to `n`, then
`H^q(G_K, μₙ^{⊗h}) → H^q(G_L, μₙ^{⊗h})` is injective for `h ≥ 1` and every `q`. -/
theorem kummerTensorBaseChange_injective [Algebra.IsAlgebraic K L] [NeZero n] (hh : h ≠ 0) (q : ℕ)
    (hL : ∀ E : IntermediateField K L, FiniteDimensional K E → Algebra.IsSeparable K E →
      n.Coprime (finrank K E)) :
    Function.Injective (kummerTensorBaseChange K L n h q) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨E, hE, hsep, hxE⟩ := exists_finiteDimensional_kummerTensorBaseChange_eq_zero hx
  exact (nsmul_kummerTensor_bijective_of_coprime hh q (hL E hE hsep).symm).injective
    ((finrank_nsmul_eq_zero_of_kummerTensorBaseChange_eq_zero hxE).trans (smul_zero _).symm)

end TauCeti
