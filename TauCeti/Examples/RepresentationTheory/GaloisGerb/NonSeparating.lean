/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
public import TauCeti.Algebra.Module.GradedModule.Concentrated
public import TauCeti.FieldTheory.Galois.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Unit
public import TauCeti.RingTheory.RootsOfUnity.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Checks for gerb representations whose band points do not separate weights

A gerb representation `GroupExtension.GerbRep` asks that an element of the extension move the
weight space of `x` to the weight space of the transformed weight. These examples show that this
condition does not follow from the description of the band action. It does follow when the band
points separate weights and the extension acts on the band by conjugation through
`rho.diagonalizablePointsAction`: see `GroupExtension.GerbModule.smul_mem_of_separates`. The split
gerb used here satisfies the second condition, so the failure comes from non-separation.

* Let `x` be a weight on which every band point is trivial, take any extension of the Galois
  group by the band and a Galois element that moves `x`. The tensor unit, placed in weight `x`,
  has the band acting through the weights, but no lift of this element moves the weight space of
  `x` as required.
* The field `ℚ(i)` has no primitive third root of unity, so its band with weights `ZMod 3` has
  only the trivial point.
* The field `ℚ(i)`, with the nontrivial automorphism acting on `ZMod 3` by `-1` and the split
  gerb, is an instance.

## Main results

* `TauCeti.Examples.RepresentationTheory.GaloisGerb.exists_grading_not_smul_mem`: if every band
  point is trivial on a weight, a Galois element that moves this weight gives, for every
  extension, a graded semilinear module on which the band acts through the weights, while the
  weight spaces are not transported.

## References

* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §2.
-/

public noncomputable section

universe u

open TauCeti Polynomial

namespace TauCeti.Examples.RepresentationTheory.GaloisGerb

/-- If every band point is trivial on the weight `x`, then a Galois element that moves `x` gives,
for every extension of the Galois group by the band, a graded semilinear module on which the band
acts through the weights, although the extension does not transport the weight spaces. -/
theorem exists_grading_not_smul_mem {F : Type*} {K : Type u} {X E : Type*} [Field F] [Field K]
    [Algebra F K] [AddCommGroup X] [DecidableEq X] [Group E]
    (S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K))
    (rho : Representation ℤ (K ≃ₐ[F] K) X) {σ : K ≃ₐ[F] K} {x : X}
    (hx : ∀ d : Multiplicative X →* Kˣ, d (.ofAdd x) = 1) (hσ : rho σ x ≠ x) :
    ∃ (M : GroupExtension.GerbModule.{_, _, _, _, u} S) (_ : Module.Finite K M)
      (G : InternalGrading K M X),
      (∀ y d, ∀ v ∈ G.piece y, S.inl d • v = (d (.ofAdd y) : K) • v) ∧
        ¬∀ e y, ∀ v ∈ G.piece y, e • v ∈ G.piece (rho (S.rightHom e) y) := by
  let U := GroupExtension.GerbRep.tensorUnit S rho
  refine ⟨U.toEquivariant, U.finite, InternalGrading.concentrated K _ x, fun y d v hv ↦ ?_,
    fun h ↦ ?_⟩
  · -- The band maps to the trivial Galois element, so it acts trivially on the unit.
    have hd : S.inl d • v = v := by
      rw [GroupExtension.GerbRep.tensorUnit_smul, S.rightHom_inl]
      rfl
    rcases (InternalGrading.mem_concentrated_piece K _).mp hv with rfl | rfl
    · rw [hd, hx d, Units.val_one, one_smul]
    · rw [smul_zero, smul_zero]
  · obtain ⟨e, rfl⟩ := S.rightHom_surjective σ
    have h1 : (1 : K) ≠ 0 := one_ne_zero
    have hmem := h e x (1 : K) ((InternalGrading.mem_concentrated_piece K _).mpr (.inl rfl))
    rcases (InternalGrading.mem_concentrated_piece K _).mp hmem with hmove | hv
    · exact hσ hmove
    · have h0 := (GroupExtension.GerbRep.tensorUnit_smul S rho e (1 : K)).symm.trans hv
      rw [map_one] at h0
      exact h1 h0

/- The fields `K` below are the fourth cyclotomic fields over `ℚ`, that is, the copies of `ℚ(i)`. -/
variable {K : Type u} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- The field `ℚ(i)` has no primitive third root of unity. -/
private theorem not_isPrimitiveRoot_three (ζ : K) : ¬IsPrimitiveRoot ζ 3 :=
  fun hζ ↦ absurd (hζ.dvd_of_isCyclotomicExtension 4 three_ne_zero) (by decide)

variable (K) in
/-- The action of the Galois group of `ℚ(i)` on `ZMod 3` through its quadratic character. -/
private def signRep : Representation ℤ (K ≃ₐ[ℚ] K) (ZMod 3) :=
  (DistribMulAction.toModuleEnd ℤ (ZMod 3)).comp
    (Algebra.IsQuadraticExtension.quadraticCharacter ℚ K)

/-- The nontrivial automorphism of `ℚ(i)` acts on `ZMod 3` by `-1`. -/
private theorem signRep_apply (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1) (x : ZMod 3) :
    signRep K σ x = -x := by
  simp [signRep, (Algebra.IsQuadraticExtension.quadraticCharacter_eq_neg_one_iff ℚ K).2 hσ]

/-- For `ℚ(i)` the band with weights `ZMod 3` is trivial. -/
private theorem band_trivial (d : Multiplicative (ZMod 3) →* Kˣ) : d = 1 := by
  have hbot : rootsOfUnity 3 K = ⊥ :=
    rootsOfUnity_eq_bot_iff.2 fun ⟨ζ, hζ⟩ ↦ not_isPrimitiveRoot_three ζ hζ
  refine MonoidHom.ext fun g ↦ Subgroup.mem_bot.1 (hbot.le ((mem_rootsOfUnity 3 _).2 ?_))
  rw [← map_pow, show g ^ 3 = 1 by revert g; decide, map_one]

/-- For `ℚ(i)` and the weights `ZMod 3`, the description of the band action does not imply that
the split gerb transports the weight spaces. -/
example :
    let S := SemidirectProduct.toGroupExtension (signRep K).diagonalizablePointsAction
    ∃ (M : GroupExtension.GerbModule.{_, _, _, _, u} S) (_ : Module.Finite K M)
      (G : InternalGrading K M (ZMod 3)),
      (∀ x d, ∀ v ∈ G.piece x, S.inl d • v = (d (.ofAdd x) : K) • v) ∧
        ¬∀ e x, ∀ v ∈ G.piece x, e • v ∈ G.piece (signRep K (S.rightHom e) x) := by
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ K
  refine exists_grading_not_smul_mem _ (signRep K) (σ := σ) (x := 1)
    (fun d ↦ by rw [band_trivial d, one_apply]) fun hc ↦ ?_
  rw [signRep_apply σ hσ] at hc
  exact absurd hc (by decide)

end TauCeti.Examples.RepresentationTheory.GaloisGerb
