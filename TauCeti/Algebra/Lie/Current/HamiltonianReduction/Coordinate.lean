/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ConnectionCoordinate
public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.DrinfeldSokolov
public import TauCeti.Algebra.Lie.Oper.FunctionAlgebra
import Mathlib.Algebra.CharZero.Infinite

/-!
# Coordinate invariance of the Drinfeld–Sokolov bracket

Let `𝔤` be a split semisimple Lie algebra over a field `K` of characteristic zero, with a principal
`sl₂` triple `(2ρ^∨, e, f)`. The Drinfeld–Sokolov reduction identifies the functions on opers on the
trivial torsor over the punctured disc, that is, on the connections
`d + (f + ∑ j, q_j ⊗ p_j) dt` for a basis `p` of `ker (ad e)`, with the reduction of the functions
on all connections. It equips them with the Poisson bracket
`TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson`. The construction uses the coordinate `t`. This
file shows that the result does not depend on it.

A formal coordinate `φ = u t + ⋯` acts on the functions on connections by the rescaled pullback of
connections (`TauCeti.CurrentAlgebra.functionCoordChange`), and on the functions on opers by the
change of coordinate of the normal forms (`IsSl2Triple.operFunctionCoordChange`), where
a Schwarzian appears along `e`. The first action preserves the Drinfeld–Sokolov
level set and the affine Poisson bracket, so it preserves the algebra of gauge invariant functions
on the level set. On gauge invariant functions, restriction to normal forms intertwines the two
actions. Hence the second action preserves the reduced bracket.

## Main results

* `TauCeti.CurrentAlgebra.connectionCoordChange_mem_levelSet_iff`,
  `TauCeti.CurrentAlgebra.functionCoordChange_mem_normalizer_iff`: changes of coordinate preserve
  the level set and the normalizer of its ideal.
* `TauCeti.CurrentAlgebra.restrictSlice_functionCoordChange` and
  `TauCeti.CurrentAlgebra.drinfeldSokolovEquiv_mk_functionCoordChange`: the identification of the
  reduced algebra with the functions on opers is equivariant.
* `TauCeti.CurrentAlgebra.isPoissonHom_operFunctionCoordChange`: formal coordinates act on the
  functions on opers by automorphisms of the Drinfeld–Sokolov bracket.

## References

* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.3, §4.2.4 and §8.3.2.
-/

public section

noncomputable section

open Module
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open LaurentCoordinateAlgebra _root_.LieAlgebra _root_.LieAlgebra.IsKilling

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

variable {ι ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} (c : Basis ι K 𝔤)
  {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκs : κ.IsSymm)
  (hκb : Function.Bijective κ) {e f : 𝔤}

/-! ### The level set and the normalizer of its ideal -/

section LevelSet

variable (hf : f ∈ (ad K 𝔤
  ((2 : K)⁻¹ • ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤))).eigenspace ((-1 : ℤ) : K))

include hκ in
/-- The currents `u ⊗ ρ^∨`, for a Laurent series `u`, are orthogonal to the currents in the positive
nilradical. -/
private theorem residueProductPairing_tmul_twoWeylVector_eq_zero (u : K⸨X⸩) {y : currentAlgebra K 𝔤}
    (hy : y ∈ (positiveNilradical H b).baseChange K⸨X⸩) :
    residueProductPairing K 𝔤 κ
      (u ⊗ₜ ((2 : K)⁻¹ • ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤))) y = 0 := by
  have h : u ⊗ₜ ((2 : K)⁻¹ • ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)) ∈
      levelSet κ (positiveNilradical H b) (0 : currentAlgebra K 𝔤) :=
    mem_levelSet_iff_forall_coeff.2 fun n x hx ↦ by
      rw [sub_zero, coeff_tmul, map_smul, LinearMap.smul_apply,
        hκ.apply_eq_zero_of_mem_cartan_of_mem_rootSpaceSpan (H.smul_mem _ (SetLike.coe_mem _))
          ((mem_positiveNilradical H b x).1 hx), smul_zero]
  simpa using mem_levelSet_iff.1 h y hy

include hκ hf in
private theorem connectionCoordChange_mem_levelSet (φ : FormalCoordinate K) {A : currentAlgebra K 𝔤}
    (hA : A ∈ levelSet κ (positiveNilradical H b) (1 ⊗ₜ f)) :
    connectionCoordChange (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b) φ A ∈
      levelSet κ (positiveNilradical H b) (1 ⊗ₜ f) := by
  have hρ := isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b
  refine mem_levelSet_iff.2 fun y hy ↦ ?_
  -- Write `y` as the image of a current `x` in the nilradical.
  have hx : gradedCoordChange hρ φ⁻¹ y ∈ (positiveNilradical H b).baseChange K⸨X⸩ := by
    rw [LieSubalgebra.mem_baseChange_iff,
      ← ofEigenspaceAd_twoWeylVector_flip_layer_two_eq_positiveNilradical] at hy ⊢
    rw [gradedCoordChange_apply]
    exact gradedPullback_mem_baseChange_layer hρ _ _ hy
  -- The rescaled action fixes `f`, which has weight `-1`.
  have hf' : (φ.derivativeUnit : K⸨X⸩) • gradedCoordChange hρ φ (1 ⊗ₜ f) = 1 ⊗ₜ f := by
    rw [gradedCoordChange_apply, gradedPullback_tmul_of_mem hρ _ _ hf, map_one, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, zpow_neg_one, Units.mul_inv]
  have h : connectionCoordChange hρ φ A - 1 ⊗ₜ f =
      (φ.derivativeUnit : K⸨X⸩) • gradedCoordChange hρ φ (A - 1 ⊗ₜ f) -
        (relativeLaurentSeriesDerivation K K).logDeriv (.ofMul φ.derivativeUnit) ⊗ₜ
          ((2 : K)⁻¹ • ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤)) := by
    rw [connectionCoordChange_eq_sub, map_sub, smul_sub, hf', TensorProduct.smul_tmul', smul_eq_mul,
      mul_one, sub_right_comm]
  rw [h, map_sub, LinearMap.sub_apply, residueProductPairing_tmul_twoWeylVector_eq_zero hκ _ hy,
    sub_zero, ← gradedCoordChange_apply_inv_self hρ φ y,
    residueProductPairing_derivativeUnit_smul_gradedCoordChange hρ hκ]
  exact mem_levelSet_iff.1 hA _ hx

include hκ hf in
/-- **Changes of coordinate preserve the Drinfeld–Sokolov level set**, for every invariant form and
every `f` with `[ρ^∨, f] = -f`, such as the nilnegative element of a principal `sl₂` triple. -/
theorem connectionCoordChange_mem_levelSet_iff (φ : FormalCoordinate K) {A : currentAlgebra K 𝔤} :
    connectionCoordChange (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b) φ A ∈
        levelSet κ (positiveNilradical H b) (1 ⊗ₜ f) ↔
      A ∈ levelSet κ (positiveNilradical H b) (1 ⊗ₜ f) := by
  refine ⟨fun hA ↦ ?_, connectionCoordChange_mem_levelSet hκ hf φ⟩
  simpa using connectionCoordChange_mem_levelSet hκ hf φ⁻¹ hA

include hκ hf in
/-- The action of a formal coordinate on functions preserves the ideal of the Drinfeld–Sokolov level
set. -/
theorem functionCoordChange_mem_levelIdeal_iff (φ : FormalCoordinate K)
    {g : LaurentCoordinateAlgebra ι K} :
    functionCoordChange (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b)
        c hκb φ g ∈ levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f) ↔
      g ∈ levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f) := by
  simp only [mem_levelIdeal_iff_forall_evalConnection_eq_zero c hκb,
    evalConnection_functionCoordChange]
  refine (connectionCoordChange
    (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b) φ).forall_congr fun A ↦ ?_
  rw [connectionCoordChange_mem_levelSet_iff hκ hf]

include hf in
/-- The action of a formal coordinate on functions preserves the normalizer of the ideal of the
Drinfeld–Sokolov level set, the algebra of the functions which are gauge invariant on the level
set. -/
theorem functionCoordChange_mem_normalizer_iff (φ : FormalCoordinate K)
    {g : LaurentCoordinateAlgebra ι K} :
    functionCoordChange (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b)
        c hκb φ g ∈ (affinePoisson c hκ hκs).normalizer
          (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)) ↔
      g ∈ (affinePoisson c hκ hκs).normalizer
        (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)) := by
  have h := (isPoissonHom_functionCoordChange
    (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b) c hκb hκ hκs
      φ).map_mem_normalizer_iff (functionCoordChange _ c hκb φ).surjective
      (J := levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)) (b := g)
  have hI : (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)).comap
      (functionCoordChange (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b)
        c hκb φ).toAlgEquiv.toAlgHom = levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f) :=
    Ideal.ext fun g ↦ functionCoordChange_mem_levelIdeal_iff c hκ hκb hf φ
  rwa [hI] at h

end LevelSet

/-! ### Invariance of the bracket -/

variable (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
  [Fintype ν] (p : Basis ν K (ad K 𝔤 e).ker)

/-- **Restriction to the slice is equivariant on gauge invariant functions**: for a function in the
normalizer of the ideal of the level set, moving it by a formal coordinate and restricting it to the
slice is the same as moving its restriction. -/
theorem restrictSlice_functionCoordChange (φ : FormalCoordinate K)
    {g : LaurentCoordinateAlgebra ι K}
    (hg : g ∈ (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    restrictSlice c κ f (fun j ↦ (p j : 𝔤))
        (functionCoordChange (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b)
          c hκb φ g) =
      t.operFunctionCoordChange (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b)
        p φ (restrictSlice c κ f (fun j ↦ (p j : 𝔤)) g) := by
  refine ext_of_forall_eval_eq fun q hq ↦ ?_
  have hq' := (mem_levelSet_iff_sub_mem_layer_zero b hκ hκb.injective).2 <|
    t.sliceConnection_sub_mem_layer_zero (fun j ↦ (p j).property) q
  have hφ := (connectionCoordChange_mem_levelSet_iff hκ t.f_mem_eigenspace_ad_inv_two_smul φ).2 hq'
  rw [eval_restrictSlice, evalConnection_functionCoordChange, t.eval_operFunctionCoordChange,
    eval_restrictSlice, ← evalConnection_normalForm_of_mem_normalizer c hκ hκs t hg hφ,
    t.operCoordinatesChange_def, t.sliceConnection_normalFormCoordinates _ p
      ((mem_levelSet_iff_sub_mem_layer_zero b hκ hκb.injective).1 hφ)]

/-- **The Drinfeld–Sokolov bracket does not depend on the coordinate**: every formal coordinate acts
on the functions of opers by a Poisson automorphism. -/
theorem isPoissonHom_operFunctionCoordChange (φ : FormalCoordinate K) :
    (drinfeldSokolovOperPoisson c hκ hκs hκb t p).IsPoissonHom
      (drinfeldSokolovOperPoisson c hκ hκs hκb t p)
      (t.operFunctionCoordChange
        (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b) p φ).toAlgEquiv := by
  refine PoissonBracket.isPoissonHom_iff.2 fun u₁ u₂ ↦ ?_
  -- Compute both brackets with the invariant extensions of `u₁` and `u₂`.
  have h₁ := extendSlice_mem_normalizer c hκ hκs hκb t p u₁
  have h₂ := extendSlice_mem_normalizer c hκ hκs hκb t p u₂
  have hf := t.f_mem_eigenspace_ad_inv_two_smul (K := K)
  have hΦ := (isPoissonHom_functionCoordChange
    (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b) c hκb hκ hκs φ).map_apply
      (extendSlice c hκb t p u₁) (extendSlice c hκb t p u₂)
  rw [AlgEquiv.coe_toAlgHom, ContinuousAlgEquiv.coe_toAlgEquiv] at hΦ ⊢
  rw [drinfeldSokolovOperPoisson_apply, ← restrictSlice_functionCoordChange c hκ hκs hκb t p φ
      (PoissonBracket.apply_mem_normalizer _ h₁ h₂), hΦ,
    ← drinfeldSokolovOperPoisson_restrictSlice c hκ hκs hκb t p
      ((functionCoordChange_mem_normalizer_iff c hκ hκs hκb hf φ).2 h₁)
      ((functionCoordChange_mem_normalizer_iff c hκ hκs hκb hf φ).2 h₂),
    restrictSlice_functionCoordChange c hκ hκs hκb t p φ h₁,
    restrictSlice_functionCoordChange c hκ hκs hκb t p φ h₂, restrictSlice_extendSlice,
    restrictSlice_extendSlice]

/-- **The identification of the Drinfeld–Sokolov reduction with the functions on opers is
equivariant**: the class of an invariant function moved by a formal coordinate corresponds to the
function on opers moved by the coordinate. -/
theorem drinfeldSokolovEquiv_mk_functionCoordChange (φ : FormalCoordinate K)
    (g : (affinePoisson c hκ hκs).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    drinfeldSokolovEquiv c hκ hκs hκb t p (Ideal.Quotient.mk _
        ⟨functionCoordChange (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b)
          c hκb φ g, (functionCoordChange_mem_normalizer_iff c hκ hκs hκb
            t.f_mem_eigenspace_ad_inv_two_smul φ).2 g.property⟩) =
      t.operFunctionCoordChange (isInternal_eigenspace_ad_inv_two_smul_twoWeylVector_flip_intCast b)
        p φ (drinfeldSokolovEquiv c hκ hκs hκb t p (Ideal.Quotient.mk _ g)) := by
  rw [drinfeldSokolovEquiv_mk, drinfeldSokolovEquiv_mk,
    restrictSlice_functionCoordChange c hκ hκs hκb t p φ g.property]

end TauCeti.CurrentAlgebra
