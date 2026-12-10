/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Homology.BalancedTor.LongExact
public import TauCeti.Algebra.Homology.Ext.DualNumbers
public import TauCeti.Algebra.TrivSqZeroExt.BaseModule
public import TauCeti.RingTheory.Flat.Balanced.Tor

import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Commutative

/-!
# Tests: `Tor` over the dual numbers

Over the dual numbers `k[ε] = k[x] ⧸ (x²)` of a commutative ring `k`, let `k` be a left and a
right `k[ε]`-module through `fst : k[ε] → k`, so that `ε` acts by zero (the residue module
`TauCeti.dualNumberResidue` and `TrivSqZeroExt.moduleMulOppositeBase`). Then
`Tor_n^{k[ε]}(k, k) ≅ k` as abelian groups in every degree `n`, whatever the ground ring `R` over
which `Tor` is formed (`TauCeti.DualNumber.nonempty_balancedTorAddEquiv`). In particular, when `k`
is nontrivial, `Tor` over `k[ε]` does not vanish in any degree, and `k` is not a flat
`k[ε]`-module (`TauCeti.DualNumber.not_balancedFlat`).

The computation uses the short exact sequence `0 → k → k[ε] → k → 0` of left modules, whose first
map is `x ↦ x ε` (`TauCeti.dualNumberResidueToFree`) and whose second map is `fst`
(`TauCeti.dualNumberProj`). Since `k[ε]` is projective, the connecting maps of the long exact
sequence of `Tor` give `Tor_{n+1}(k, k) ≅ Tor_n(k, k)` for `n ≥ 1`
(`CategoryTheory.ShortComplex.ShortExact.balancedTorSuccIso`). The same holds for
`n = 0`, because `k ⊗ (x ↦ x ε)` is zero: `y ⊗ x ε = y ε ⊗ x = 0`. Finally
`Tor_0(k, k) = k ⊗_{k[ε]} k ≅ k`. This is the periodic resolution
`⋯ → k[ε] → k[ε] → k[ε] → k` whose maps are all multiplication by `ε`, used one step at a time.

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Stud. Adv. Math. 38,
  Cambridge University Press, 1994, Calculation 3.1.6, p. 67, for the same computation over
  `ℤ ⧸ m` with a periodic free resolution.
-/

public section

noncomputable section

open CategoryTheory Limits MulOpposite TrivSqZeroExt
open TauCeti.BalancedTensorProduct
open scoped DualNumber

universe u

namespace TauCeti.DualNumber

variable (k : Type u) [CommRing k]

attribute [local instance] moduleMulOppositeBase

/-- The short exact sequence `0 → k → k[ε] → k → 0` of left `k[ε]`-modules. -/
private def shortComplex : ShortComplex (ModuleCat.{u} k[ε]) :=
  ShortComplex.moduleCatMk (dualNumberResidueToFree k) (dualNumberProj k).hom
    (LinearMap.ext fun x ↦ (dualNumberProj_apply k _).trans
      ((congrArg fst (dualNumberResidueToFree_apply k x)).trans (fst_inr k _)))

private theorem shortComplex_shortExact : (shortComplex k).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun (b : k[ε]) hb ↦
    ⟨(dualNumberResidueEquiv k).symm (snd b), (dualNumberResidueToFree_apply k _).trans <|
      ext ((fst_inr k _).trans ((dualNumberProj_apply k b).symm.trans hb).symm)
        ((snd_inr k _).trans ((dualNumberResidueEquiv k).apply_symm_apply _))⟩
  mono_f := (ModuleCat.mono_iff_injective _).2 (dualNumberResidueToFree_injective k)
  epi_g := (ModuleCat.epi_iff_surjective _).2 (dualNumberProj_surjective k)

section TensorProduct

attribute [local instance] TrivSqZeroExt.algebraBase

/-- `k ⊗_{k[ε]} k ≃+ k`, `x ⊗ y ↦ x y`, for the tensor product formed over `ℤ`. -/
private def intTensorAddEquiv : BalancedTensorProduct ℤ k[ε] k (dualNumberResidue k) ≃+ k :=
  haveI : IsCentralScalar k[ε] k := ⟨fun b x ↦ by
    rw [moduleMulOppositeBase_smul, unop_op, algebraBase_smul, mul_comm]⟩
  haveI : TensorProduct.CompatibleSMul k[ε] k k k := .of_algebraMap_surjective _ _ fst_surjective
  (tensorProductEquiv ℤ k[ε] k k).toAddEquiv.trans
    (Algebra.TensorProduct.lmulEquiv k[ε] k).toAddEquiv

end TensorProduct

variable (R : Type*) [CommRing R] [Algebra R k[ε]]

/-- `k ⊗ (x ↦ x ε) : k ⊗_{k[ε]} k → k ⊗_{k[ε]} k[ε]` is zero, as `y ⊗ x ε = y ε ⊗ x = 0`. -/
private theorem tensorHom_dualNumberResidueToFree :
    tensorHom R (𝟙 (ModuleCat.of k[ε]ᵐᵒᵖ k)) (ModuleCat.ofHom (dualNumberResidueToFree k)) =
      0 := by
  refine tensorObj_hom_ext R fun x y ↦ ?_
  have h (z : k) : (inr z : k[ε]) = (ε : k[ε]) • (inl z : k[ε]) := ext (by simp) (by simp)
  rw [tensorHom_tmul, ModuleCat.id_apply, ModuleCat.ofHom_apply, dualNumberResidueToFree_apply, h,
    ← balance, moduleMulOppositeBase_smul, unop_op, DualNumber.fst_eps, mul_zero, zero_tmul]
  simp

/-- `Tor_0(k, -)` kills the first map `x ↦ x ε` of the short exact sequence. -/
private theorem balancedTor_zero_map_f :
    ((BalancedTor.{u} R k[ε] 0).obj (.of k[ε]ᵐᵒᵖ k)).map (shortComplex k).f = 0 := by
  refine (NatIso.naturality_2 ((asIso (fromBalancedTorZero.{u} R k[ε])).app (.of k[ε]ᵐᵒᵖ k))
    (shortComplex k).f).symm.trans ?_
  have h : ((BalancedTensorProduct.functor R k[ε]).obj (.of k[ε]ᵐᵒᵖ k)).map (shortComplex k).f =
      0 := tensorHom_dualNumberResidueToFree k R
  rw [h, zero_comp, comp_zero]

/-- `Tor_0(k, k) = k ⊗_{k[ε]} k ≅ k`. -/
private theorem nonempty_balancedTorZeroAddEquiv :
    Nonempty ((((BalancedTor.{u} R k[ε] 0).obj (.of k[ε]ᵐᵒᵖ k)).obj (dualNumberResidue k)) ≃+
      k) :=
  ⟨(((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapIso
      (asIso (((fromBalancedTorZero.{u} R k[ε]).app (.of k[ε]ᵐᵒᵖ k)).app
        (dualNumberResidue k)))) ≪≫
    tensorObjForgetIntIso R (.of k[ε]ᵐᵒᵖ k) (dualNumberResidue k)).addCommGroupIsoToAddEquiv.trans
      (intTensorAddEquiv k)⟩

/-- **`Tor` over the dual numbers.** For the residue module `k = k[ε] ⧸ (ε)`, as a right and as a
left `k[ε]`-module, `Tor_n^{k[ε]}(k, k)` is isomorphic to `k` as an abelian group in every degree
`n`, for `Tor` formed over any ground ring `R`. -/
theorem nonempty_balancedTorAddEquiv (n : ℕ) :
    Nonempty ((((BalancedTor.{u} R k[ε] n).obj (.of k[ε]ᵐᵒᵖ k)).obj (dualNumberResidue k)) ≃+
      k) := by
  induction n with
  | zero => exact nonempty_balancedTorZeroAddEquiv k R
  | succ n ih =>
    obtain ⟨e⟩ := ih
    -- The middle term `k[ε]` of the short exact sequence is projective.
    have h₂ : IsZero (((BalancedTor.{u} R k[ε] (n + 1)).obj (.of k[ε]ᵐᵒᵖ k)).obj
        (shortComplex k).X₂) :=
      isZero_balancedTor_succ_of_projective R k[ε] _ (ModuleCat.of k[ε] k[ε]) n
    have hf : ((BalancedTor.{u} R k[ε] n).obj (.of k[ε]ᵐᵒᵖ k)).map (shortComplex k).f = 0 := by
      cases n with
      | zero => exact balancedTor_zero_map_f k R
      | succ m =>
        exact (isZero_balancedTor_succ_of_projective R k[ε] _ (ModuleCat.of k[ε] k[ε])
          m).eq_of_tgt _ _
    exact ⟨((shortComplex_shortExact k).balancedTorSuccIso (.of k[ε]ᵐᵒᵖ k) n h₂
      hf).addCommGroupIsoToAddEquiv.trans e⟩

/-- Over a nontrivial commutative ring `k`, the residue module `k = k[ε] ⧸ (ε)` is not a flat
`k[ε]`-module: `Tor_1^{k[ε]}(k, k) ≅ k` does not vanish. -/
theorem not_balancedFlat [Nontrivial k] : ¬ Module.BalancedFlat k[ε] (dualNumberResidue k) :=
  fun _ ↦ by
  obtain ⟨e⟩ := nonempty_balancedTorAddEquiv k ℤ 1
  have := (ModuleCat.isZero_iff_subsingleton.1
    (Module.BalancedFlat.isZero_balancedTor_succ (M := dualNumberResidue k) ℤ 0
      (.of k[ε]ᵐᵒᵖ k)))
  exact not_subsingleton k e.symm.injective.subsingleton

end TauCeti.DualNumber
