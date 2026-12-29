/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.LongestElement
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Rigid
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Simple
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.FiniteType
import TauCeti.Algebra.HopfAlgebra.Module.Dual.Simple
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Classification
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.DividedPower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Invariance

/-!
# Duals of the simple type-1 modules in finite type

Let `D` be a Cartan datum of finite type, with longest Weyl group element `w₀`, and let `U_k` be the
specialized integral form over a field `k` for which it is a Hopf algebra
(`IsIntegralFormTensorSeparated D k`), at any `q ∈ kˣ`, roots of unity included. Then
`L(λ)* ≅ L(-w₀λ)`, where `U_k` acts on the dual through the antipode or through its inverse.

For the proof let `λ` be dominant. The dual of `L(λ)` is a finite-dimensional simple type-1 module,
so it is `L(μ)` for a dominant weight `μ`. The weights of `L(λ)` are the negatives of those of
`L(μ)`, both sets of weights are stable under the Weyl group, and both highest weights bound them.
As `-μ` is a weight of `L(λ)`, so is `-w₀μ`, and `λ + w₀μ` is in the cone `Q⁺` spanned by the simple
roots. In the same way `μ + w₀λ` is in `Q⁺`. Now `-w₀` preserves `Q⁺`, so `-(λ + w₀μ)` is in `Q⁺`
too, and `λ + w₀μ = 0`.

## Main results

* `IsHighestWeightVector.sub_weightAction_mem_closure`: if a highest-weight vector of weight `λ`
  generates a type-1 module with finitely many weights, then `λ - wμ ∈ Q⁺` for every weight `μ` and
  every `w` in the Weyl group.
* `nonempty_dual_simpleModule_linearEquiv`, `nonempty_leftDual_simpleModule_linearEquiv`:
  `L(λ)* ≅ L(-w₀λ)`, for the action through the antipode and through its inverse.
* `TypeOneModuleCat.nonempty_rightDual_iso_simpleObject`,
  `TypeOneModuleCat.nonempty_leftDual_iso_simpleObject`: the right and the left dual of the object
  `L(λ)` of `Rep_q(G)` are isomorphic to `L(-w₀λ)`.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104 (1991),
  1--59: Section 6 for the simple modules.
-/

public section

open CategoryTheory LaurentPolynomial Set

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

open BialgebraModule

section Module

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

section Weights

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] [DecidableEq X] {G : InternalGrading k M X}
  {lam : X} {m : M}

/-- If a highest-weight vector of weight `λ` generates a type-1 module with finitely many weights,
then `λ - wμ` is a sum of simple roots for every weight `μ` of the module and every `w` in the Weyl
group. -/
theorem IsHighestWeightVector.sub_weightAction_mem_closure
    (hm : IsHighestWeightVector D G.piece lam m) (h : SatisfiesWeightLaws D M G.piece)
    (hgen : Submodule.span (IntegralFormBaseChange D k) {m} = ⊤)
    (hfin : {μ | G.piece μ ≠ ⊥}.Finite) {μ : X} (hμ : G.piece μ ≠ ⊥) (w : D.weylGroup) :
    lam - D.weightAction w μ ∈ AddSubmonoid.closure (range D.root) := by
  have hx (x : M) : x ∈ ⨆ μ, G.piece μ := G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  obtain ⟨e⟩ := h.nonempty_linearEquiv_weightAction
    (fun i x => h.exists_forall_dividedE_smul_eq_zero hfin i (hx x))
    (fun i x => h.exists_forall_dividedF_smul_eq_zero hfin i (hx x)) w μ
  refine hm.sub_mem_closure h hgen ?_
  rw [← Submodule.nontrivial_iff_ne_bot] at hμ ⊢
  exact e.toEquiv.nontrivial

end Weights

variable [IsIntegralFormTensorSeparated D k] [Fintype ι]

variable (k) in
/-- **The dual of `L(λ)` is `L(-w₀λ)`**, for a Cartan datum of finite type, over every field `k` for
which `U_k` is a Hopf algebra and at every `q ∈ kˣ`. The algebra `U_k` acts on the dual through the
antipode. If `λ` is not dominant, both modules are zero. -/
theorem nonempty_dual_simpleModule_linearEquiv (hD : D.IsFiniteType) (lam : X) :
    Nonempty (Dual k (IntegralFormBaseChange D k) (simpleModule D k lam)
      ≃ₗ[IntegralFormBaseChange D k]
        simpleModule D k (-D.weightAction hD.longestElement lam)) := by
  classical
  by_cases hlam : D.IsDominant lam
  swap
  · have := subsingleton_simpleModule_of_not_isDominant (k := k) hlam
    have := subsingleton_simpleModule_of_not_isDominant (k := k)
      (hD.isDominant_neg_weightAction_longestElement_iff.not.mpr hlam)
    have := (dualEquiv k (IntegralFormBaseChange D k) (simpleModule D k lam)).toEquiv.subsingleton
    exact ⟨0⟩
  have := finite_weylModule k hD lam
  have := isSimpleModule_simpleModule k hlam
  have := isSimpleModule_dual (M := simpleModule D k lam)
    (antipode_bijective_integralFormBaseChange D k).surjective
  let G := simpleModuleGrading D k lam
  have h : SatisfiesWeightLaws D _ G.piece := satisfiesWeightLaws_simpleModule
  have hfin := G.finite_dualPiece_ne_bot G.finite_piece_ne_bot
  let G' := (G.dual hfin).map (dualEquiv k (IntegralFormBaseChange D k) (simpleModule D k lam)).symm
  have h' : SatisfiesWeightLaws D _ G'.piece := h.dual hfin
  have hG' (ν : X) : G'.piece ν ≠ ⊥ ↔ G.piece (-ν) ≠ ⊥ := by
    rw [ne_eq, ne_eq, ← Submodule.finrank_eq_zero (R := k), ← Submodule.finrank_eq_zero (R := k),
      G.finrank_dual_map_symm_piece]
  have := IsSimpleModule.nontrivial (IntegralFormBaseChange D k)
    (Dual k (IntegralFormBaseChange D k) (simpleModule D k lam))
  obtain ⟨mu, n, hn⟩ := h'.exists_isHighestWeightVector G'.finite_piece_ne_bot
  have hm := isHighestWeightVector_simpleModuleHighestVector k hlam
  -- `λ + w₀μ` and `μ + w₀λ` are both in `Q⁺`.
  have h1 := hm.sub_weightAction_mem_closure h hm.span_eq_top G.finite_piece_ne_bot
    ((hG' mu).mp ((Submodule.ne_bot_iff _).mpr ⟨n, hn.mem, hn.ne_zero⟩)) hD.longestElement
  have h2 := hn.sub_weightAction_mem_closure h' hn.span_eq_top G'.finite_piece_ne_bot
    ((hG' (-lam)).mpr (by
      rw [neg_neg]; exact (Submodule.ne_bot_iff _).mpr ⟨_, hm.mem, hm.ne_zero⟩)) hD.longestElement
  rw [← hD.neg_weightAction_longestElement_mem_closure_iff] at h2
  have h0 := D.eq_zero_of_mem_closure_of_neg_mem h1 (by convert h2 using 1; simp; abel)
  have hmu : mu = -D.weightAction hD.longestElement lam := by
    rw [map_neg, sub_neg_eq_add, add_eq_zero_iff_eq_neg] at h0
    simp [h0]
  subst hmu
  obtain ⟨e, -, -⟩ := hn.existsUnique_linearEquiv_simpleModule
    (hD.isDominant_neg_weightAction_longestElement_iff.mpr hlam) h'
  exact ⟨e⟩

variable (k) in
/-- **The dual of `L(λ)` is `L(-w₀λ)` also for the action through the inverse of the antipode**, for
a Cartan datum of finite type, over every field `k` for which `U_k` is a Hopf algebra and at every
`q ∈ kˣ`. If `λ` is not dominant, both modules are zero. -/
theorem nonempty_leftDual_simpleModule_linearEquiv (hD : D.IsFiniteType) (lam : X) :
    Nonempty (LeftDual k (IntegralFormBaseChange D k) (simpleModule D k lam)
        (antipode_bijective_integralFormBaseChange D k)
      ≃ₗ[IntegralFormBaseChange D k]
        simpleModule D k (-D.weightAction hD.longestElement lam)) := by
  classical
  have hS := antipode_bijective_integralFormBaseChange D k
  by_cases hlam : D.IsDominant lam
  swap
  · have := subsingleton_simpleModule_of_not_isDominant (k := k) hlam
    have := subsingleton_simpleModule_of_not_isDominant (k := k)
      (hD.isDominant_neg_weightAction_longestElement_iff.not.mpr hlam)
    have := (leftDualEquiv k (IntegralFormBaseChange D k)
      (simpleModule D k lam) hS).toEquiv.subsingleton
    exact ⟨0⟩
  have := finite_weylModule k hD lam
  have := isSimpleModule_simpleModule k hlam
  have := isSimpleModule_leftDual (M := simpleModule D k lam) hS
  let G := simpleModuleGrading D k lam
  have hfin := G.finite_dualPiece_ne_bot G.finite_piece_ne_bot
  obtain ⟨mu, ⟨-, ⟨e⟩⟩, -⟩ := (satisfiesWeightLaws_simpleModule.leftDual hfin
    hS).existsUnique_nonempty_linearEquiv_simpleModule (InternalGrading.finite_piece_ne_bot _)
  -- The dual of the left dual is `L(λ)`, and it is also the dual of `L(μ)`.
  obtain ⟨f⟩ := nonempty_dual_simpleModule_linearEquiv k hD mu
  have hmu := (nonempty_simpleModule_linearEquiv_iff k hlam).mp
    ⟨(leftDualEvalEquiv k (IntegralFormBaseChange D k) (simpleModule D k lam) hS).trans
      ((dualCongr k (IntegralFormBaseChange D k) e.symm).trans f)⟩
  have hmu' : -D.weightAction hD.longestElement lam = mu := by simp [hmu]
  exact hmu' ▸ ⟨e⟩

end Module

section Category

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  [DecidableEq X] {D : CartanDatum ι X Y} {k : Type u} [Field k] [Algebra ℤ[T;T⁻¹] k]
  [IsIntegralFormTensorSeparated D k] [Fintype ι]

namespace TypeOneModuleCat

variable (k) in
/-- **The right dual of the object `L(λ)` of `Rep_q(G)` is isomorphic to `L(-w₀λ)`**, for a Cartan
datum of finite type. -/
theorem nonempty_rightDual_iso_simpleObject (hD : D.IsFiniteType) (lam : X)
    [Module.Finite k (simpleModule D k lam)]
    [Module.Finite k (simpleModule D k (-D.weightAction hD.longestElement lam))] :
    Nonempty ((simpleObject D k lam)ᘁ ≅
      simpleObject D k (-D.weightAction hD.longestElement lam)) := by
  obtain ⟨e⟩ := nonempty_dual_simpleModule_linearEquiv k hD lam
  -- The underlying module of `Mᘁ` is by definition `Dual k U_k M.obj`.
  exact (nonempty_iso_iff _ _).mpr ⟨((dualCongr k (IntegralFormBaseChange D k)
    (simpleObjectEquiv D k lam)).symm.trans e).trans (simpleObjectEquiv D k _).symm⟩

variable (k) in
/-- **The left dual of the object `L(λ)` of `Rep_q(G)` is isomorphic to `L(-w₀λ)`**, for a Cartan
datum of finite type. -/
theorem nonempty_leftDual_iso_simpleObject (hD : D.IsFiniteType) (lam : X)
    [Module.Finite k (simpleModule D k lam)]
    [Module.Finite k (simpleModule D k (-D.weightAction hD.longestElement lam))] :
    Nonempty ((ᘁ(simpleObject D k lam)) ≅
      simpleObject D k (-D.weightAction hD.longestElement lam)) := by
  obtain ⟨e⟩ : Nonempty ((simpleObject D k (-D.weightAction hD.longestElement lam))ᘁ ≅
      simpleObject D k lam) := by
    have := finite_weylModule k hD
      (-D.weightAction hD.longestElement (-D.weightAction hD.longestElement lam))
    simpa using nonempty_rightDual_iso_simpleObject k hD (-D.weightAction hD.longestElement lam)
  -- So `L(-w₀λ)` is a left dual of `L(λ)`, and left duals are unique.
  exact ⟨leftDualIso HasLeftDual.exact (exactPairingCongrRight e.symm)⟩

end TypeOneModuleCat

end Category

end QuantizedEnvelopingAlgebra

end TauCeti
