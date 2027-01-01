/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
public import TauCeti.Algebra.Module.GradedModule.Concentrated
public import TauCeti.RepresentationTheory.GaloisGerb.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Checks for gerb representations whose band points do not separate weights

A gerb representation `GroupExtension.GerbRep` asks that an element of the extension move the
weight space of `x` to the weight space of the transformed weight. These examples show that this
condition does not follow from the description of the band action. When the band points separate
weights, it does follow: see `GroupExtension.GerbModule.smul_mem_of_separates`.

* If a field has no primitive third root of unity, then the band with weights `ZMod 3` has only
  the trivial point.
* If a band has only the trivial point, take the split gerb and a Galois element that moves a
  weight `x`. The field itself, placed in weight `x`, carries a semilinear action for which the
  band acts through the weights, but this element does not move the weight space of `x` as
  required.
* The field `ℚ(i)`, with the nontrivial automorphism acting on `ZMod 3` by `-1`, is an instance.

## Main results

* `TauCeti.Examples.RepresentationTheory.GaloisGerb.exists_grading_not_smul_mem`: if the band
  has only the trivial point, a Galois element that moves a weight gives a graded semilinear module
  for the split gerb on which the band acts through the weights, while the weight spaces are not
  transported.

## References

* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §2.
-/

public noncomputable section

universe u

open TauCeti Polynomial

namespace TauCeti.Examples.RepresentationTheory.GaloisGerb

/-- Without a primitive third root of unity, the band with weights `ZMod 3` is trivial. -/
private theorem band_eq_one {K : Type*} [Field K] (hK : ∀ ζ : K, ¬IsPrimitiveRoot ζ 3)
    (d : Multiplicative (ZMod 3) →* Kˣ) : d = 1 := by
  have h3 : (d (.ofAdd 1) : K) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul,
      show (3 • 1 : ZMod 3) = 0 by decide, ofAdd_zero, map_one, Units.val_one]
  have h1 : d (.ofAdd 1) = 1 := by
    refine Units.val_eq_one.mp (by_contra fun h ↦ hK (d (.ofAdd 1) : K) ?_)
    have hζ := IsPrimitiveRoot.orderOf (d (.ofAdd 1) : K)
    rwa [orderOf_eq_prime h3 h] at hζ
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, Multiplicative.ofAdd (1 : ZMod 3) ^ n = g :=
    ⟨g.toAdd.val, by simp [← ofAdd_nsmul]⟩
  rw [map_pow, h1, one_pow, one_apply]

/-- If the band with weights `X` has only the trivial point, then a Galois element that moves a
weight `x` gives a graded semilinear module for the split gerb on which the band acts through the
weights, although the extension does not transport the weight spaces. -/
theorem exists_grading_not_smul_mem {F : Type*} {K : Type u} {X : Type*} [Field F] [Field K]
    [Algebra F K] [AddCommGroup X] [DecidableEq X]
    (hband : ∀ d : Multiplicative X →* Kˣ, d = 1) (rho : Representation ℤ (K ≃ₐ[F] K) X)
    {σ : K ≃ₐ[F] K} {x : X} (hσ : rho σ x ≠ x) :
    let S := SemidirectProduct.toGroupExtension rho.diagonalizablePointsAction
    ∃ (M : GroupExtension.GerbModule.{_, _, _, _, u} S) (_ : Module.Finite K M)
      (G : InternalGrading K M X),
      (∀ y d, ∀ v ∈ G.piece y, S.inl d • v = (d (.ofAdd y) : K) • v) ∧
        ¬∀ e y, ∀ v ∈ G.piece y, e • v ∈ G.piece (rho (S.rightHom e) y) := by
  intro S
  let := MulSemiringAction.compHom K S.rightHom
  refine ⟨EquivariantModuleCat.of K _ K, inferInstanceAs (Module.Finite K K),
    InternalGrading.concentrated K K x, fun y d v _ ↦ ?_, fun h ↦ ?_⟩
  · rw [hband d, map_one, one_smul, one_apply, Units.val_one, one_smul]
  · have hmem := h (SemidirectProduct.inr σ) x (1 : K) (by simp)
    rcases (InternalGrading.mem_concentrated_piece K K).mp hmem with hx | hv
    · exact hσ hx
    · exact one_ne_zero ((smul_eq_zero_iff_eq (SemidirectProduct.inr σ)).mp hv)

/- The fields `K` below are the fourth cyclotomic fields over `ℚ`, that is, the copies of `ℚ(i)`. -/
variable {K : Type u} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- The field `ℚ(i)` has no primitive third root of unity. -/
private theorem not_isPrimitiveRoot_three (ζ : K) : ¬IsPrimitiveRoot ζ 3 :=
  fun hζ ↦ absurd (hζ.dvd_of_isCyclotomicExtension 4 three_ne_zero) (by decide)

variable (K) in
/-- The Galois group of `ℚ(i)` is the group of units of `ZMod 4`. -/
private def galEquiv : (K ≃ₐ[ℚ] K) ≃* (ZMod 4)ˣ :=
  IsCyclotomicExtension.autEquivPow K (cyclotomic.irreducible_rat (by norm_num))

variable (K) in
/-- The action of the Galois group of `ℚ(i)` on `ZMod 3` through the character of conductor
four. -/
private def signRep : Representation ℤ (K ≃ₐ[ℚ] K) (ZMod 3) :=
  (algebraMap ℤ (Module.End ℤ (ZMod 3))).toMonoidHom.comp
    (ZMod.χ₄.toMonoidHom.comp ((Units.coeHom _).comp (galEquiv K).toMonoidHom))

/-- The nontrivial automorphism of `ℚ(i)` acts on `ZMod 3` by `-1`. -/
private theorem signRep_apply (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1) (x : ZMod 3) :
    signRep K σ x = -x := by
  have key : ∀ u : (ZMod 4)ˣ, u ≠ 1 → ZMod.χ₄ u = -1 := by decide
  have h : ZMod.χ₄ (galEquiv K σ) = -1 := key _ (by simpa using hσ)
  simp [signRep, h]

/-- For `ℚ(i)` the band with weights `ZMod 3` is trivial. -/
example (d : Multiplicative (ZMod 3) →* Kˣ) : d = 1 :=
  band_eq_one not_isPrimitiveRoot_three d

/-- For `ℚ(i)` and the weights `ZMod 3`, the description of the band action does not imply that
the split gerb transports the weight spaces. -/
example :
    let S := SemidirectProduct.toGroupExtension (signRep K).diagonalizablePointsAction
    ∃ (M : GroupExtension.GerbModule.{_, _, _, _, u} S) (_ : Module.Finite K M)
      (G : InternalGrading K M (ZMod 3)),
      (∀ x d, ∀ v ∈ G.piece x, S.inl d • v = (d (.ofAdd x) : K) • v) ∧
        ¬∀ e x, ∀ v ∈ G.piece x, e • v ∈ G.piece (signRep K (S.rightHom e) x) := by
  refine exists_grading_not_smul_mem (band_eq_one not_isPrimitiveRoot_three) (signRep K)
    (σ := (galEquiv K).symm (-1)) (x := 1) fun hc ↦ ?_
  rw [signRep_apply _ ((galEquiv K).symm.map_ne_one_iff.mpr (by decide))] at hc
  exact absurd hc (by decide)

end TauCeti.Examples.RepresentationTheory.GaloisGerb
