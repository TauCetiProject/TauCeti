/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Cobar.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.SemidirectProduct
public import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The scaling grading of the Weierstrass cobar complex

Let `Γ^{⊗_A n}` be the ring of strings `W → C₀ • W → ⋯` of `n` composable changes of variables
(`TauCeti.WeierstrassHopfAlgebroid.cobarRing`). Over a ring `R` with a unit `μ`, conjugating such a
string by the pure scaling `(μ, 0, 0, 0)` replaces the curve `W` by `(μ, 0, 0, 0) • W` and each
change of variables `C` by its conjugate. This is an automorphism of the groupoid of Weierstrass
curves over `R`, natural in `R`. The universal case, for the unit `μ = T⁻¹` of the Laurent
polynomial ring `B[T, T⁻¹]` over `B = Γ^{⊗_A n}`, is a ring homomorphism

`cobarScaling n : Γ^{⊗_A n} →+* Γ^{⊗_A n}[T, T⁻¹]`,

a coaction of the multiplicative group, which grades `Γ^{⊗_A n}`. In coordinates it multiplies
`aᵢ` by `Tⁱ` (`cobarScaling_zero_apply`) and, in each arrow `(u, r, s, t)`, fixes `u` and multiplies
`r`, `s`, `t` by `T²`, `T`, `T³` (`cobarScaling_universalChange_u` and its siblings). These are the
weights of Bauer's grading of the Weierstrass Hopf algebroid (`aᵢ` in degree `2i`, `r, s, t` in
degrees `4, 2, 6`), here halved and carried by the scaling coordinate `u`.

Conjugation commutes with the simplicial operators of the nerve, so `cobarScaling` commutes with the
structure maps `cobarMap` of the cobar construction (`cobarScaling_comp_cobarMap`). It fixes the
weight characters `u⁻ᵏ` (`cobarScaling_cobarWeight`), so it also commutes with the structure maps
of the weight-`k` cobar construction. Taking the coefficient of `Tʷ` gives the weight-`w` component
`cobarScalingComponent n w`. Every cochain is the sum of its components
(`sum_cobarScalingComponent`), the weight-`w` component is homogeneous of weight `w`
(`cobarScaling_cobarScalingComponent`), and the components are orthogonal idempotents
(`cobarScalingComponent_cobarScalingComponent`). They commute with every weighted structure map
(`cobarScalingComponent_weightedCobarMap`), so they are endomorphisms of the weight-`k` cobar
construction (`weightedCobarObjectComponent`) and cochain maps of the weight-`k` cobar complex
(`weightedCobarComplexComponent`): the cobar complex computing the cohomology of the stack of cubic
curves with coefficients in `ω^k` splits as a direct sum of subcomplexes by scaling weight. All
weights are nonnegative: the cobar complex has no terms of negative weight
(`cobarScalingComponent_eq_zero_of_neg`). In degree `0`, a polynomial in the coefficients that is
weighted homogeneous of weight `k` for the weights `1, 2, 3, 4, 6` has scaling weight `k`
(`cobarScaling_zero_of_isWeightedHomogeneous`); by
`WeierstrassCurve.IsIntegralModularForm.isWeightedHomogeneous`, so has an integral modular form of
weight `k`.

## Main definitions

* `TauCeti.WeierstrassHopfAlgebroid.scalingConj`: conjugation by a pure scaling, as an
  automorphism of the groupoid of Weierstrass curves.
* `TauCeti.WeierstrassHopfAlgebroid.cobarScaling`: the scaling coaction on `Γ^{⊗_A n}`.
* `TauCeti.WeierstrassHopfAlgebroid.cobarScalingComponent`: the weight-`w` component.
* `TauCeti.WeierstrassHopfAlgebroid.weightedCobarObjectComponent`,
  `TauCeti.WeierstrassHopfAlgebroid.weightedCobarComplexComponent`: the weight-`w` component as an
  endomorphism of the weight-`k` cobar construction and of its cobar complex.

## Main results

* `cobarRingEquiv_cobarScaling`: `cobarScaling n` classifies the conjugate of the universal string.
* `cobarScaling_comp_cobarMap`: the coaction commutes with the structure maps.
* `eval₂_one_comp_cobarScaling`: at `T = 1` the coaction is the identity.
* `mapRingHom_cobarScaling_comp_cobarScaling`: the coaction is coassociative.
* `cobarScaling_cobarScalingComponent`, `sum_cobarScalingComponent`,
  `cobarScalingComponent_cobarScalingComponent`: the components grade `Γ^{⊗_A n}`.
* `cobarScalingComponent_eq_zero_of_neg`: there are no negative weights.
* `cobarScalingComponent_weightedCobarMap`: the components commute with the weighted structure maps.

## References

* T. Bauer, *Computation of the homotopy of the spectrum tmf*, in *Groups, homotopy and
  configuration spaces*, Geom. Topol. Monogr. 13 (2008), §3 (the grading of the Weierstrass Hopf
  algebroid).
* P. G. Goerss, *Topological modular forms [after Hopkins, Miller and Lurie]*, Séminaire Bourbaki
  1005 (2009), §3.1.
-/

public section

noncomputable section

open CategoryTheory LaurentPolynomial Simplicial

namespace TauCeti.WeierstrassHopfAlgebroid

open _root_.WeierstrassCurve TauCeti.WeierstrassChange TauCeti.WeierstrassChange.ChangeRing
  TauCeti.ActionGroupoid
open _root_.WeierstrassCurve.VariableChange (scaling conj_scaling_apply)

/-! ### The coaction -/

/-- Conjugation by the pure scaling `(μ, 0, 0, 0)`, as an automorphism of the groupoid of
Weierstrass curves over `R`: the curve `W` goes to `(μ, 0, 0, 0) • W` and the change of variables
`C` to its conjugate. -/
def scalingConj (R : Type*) [CommRing R] (μ : Rˣ) :
    ActionCategory (VariableChange R) (WeierstrassCurve R) ⥤
      ActionCategory (VariableChange R) (WeierstrassCurve R) :=
  ActionCategory.map _ (MulActionHom.conjSMul (scaling R μ))

/-- Conjugation by a pure scaling sends the curve `W` to `(μ, 0, 0, 0) • W`. -/
@[simp]
theorem scalingConj_obj (R : Type*) [CommRing R] (μ : Rˣ) (W : WeierstrassCurve R) :
    (scalingConj R μ).obj (ActionCategory.objEquiv _ _ W) =
      ActionCategory.objEquiv _ _ (scaling R μ • W) := by
  rw [scalingConj, ActionCategory.map_obj, MulActionHom.conjSMul_apply]

/-- The curve underlying the image of an object under conjugation by a pure scaling is
`(μ, 0, 0, 0) • W`. -/
@[simp]
theorem back_scalingConj_obj (R : Type*) [CommRing R] (μ : Rˣ)
    (a : ActionCategory (VariableChange R) (WeierstrassCurve R)) :
    ((scalingConj R μ).obj a).back = scaling R μ • a.back := by
  rw [scalingConj, ActionCategory.back_map_obj, MulActionHom.conjSMul_apply]

/-- Conjugation by a pure scaling sends the change of variables `C` to its conjugate. -/
@[simp]
theorem scalingConj_map_hom (R : Type*) [CommRing R] (μ : Rˣ)
    {a b : ActionCategory (VariableChange R) (WeierstrassCurve R)} (g : a ⟶ b) :
    ((scalingConj R μ).map g).hom = MulAut.conj (scaling R μ) g.hom := by
  rw [scalingConj, ActionCategory.map_map_hom, MulEquiv.coe_toMonoidHom]

/-- Base change along `φ` commutes with conjugation by a pure scaling, whose scaling factor is
mapped by `φ` as well. -/
theorem mapComposableArrows_scalingConj {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (μ : Rˣ) {n : ℕ}
    (x : ComposableArrows (ActionCategory (VariableChange R) (WeierstrassCurve R)) n) :
    ((ActionCategory.map (VariableChange.mapHom φ) (mapMulActionHom φ)).mapComposableArrows n).obj
        (((scalingConj R μ).mapComposableArrows n).obj x) =
      ((scalingConj S (Units.map (φ : R →* S) μ)).mapComposableArrows n).obj
        (((ActionCategory.map (VariableChange.mapHom φ) (mapMulActionHom φ)).mapComposableArrows
          n).obj x) := by
  apply (nerveEquiv _ _ n).injective
  simp only [nerveEquiv_apply, Functor.mapComposableArrows_obj_obj,
    Functor.mapComposableArrows_obj_map, ActionCategory.back_map_obj, ActionCategory.map_map_hom,
    back_scalingConj_obj, scalingConj_map_hom, mapMulActionHom_apply]
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · rw [← map_variableChange, VariableChange.map_scaling]
  · simp only [MulAut.conj_apply, map_mul, map_inv, VariableChange.mapHom_apply,
      VariableChange.map_scaling]

/-- **The scaling coaction** on `Γ^{⊗_A n}`. It classifies, over `Γ^{⊗_A n}[T, T⁻¹]`, the
conjugate of the universal string of `n` composable arrows by the pure scaling `(T⁻¹, 0, 0, 0)`.
It multiplies `aᵢ` by `Tⁱ`, fixes the scaling coordinates `u`, and multiplies the coordinates
`r`, `s`, `t` of each arrow by `T²`, `T`, `T³`. -/
def cobarScaling (n : ℕ) : cobarRing n →+* LaurentPolynomial (cobarRing n) :=
  (cobarNerveEquiv _ n).symm
    (((scalingConj _ (genericUnit (cobarRing n))⁻¹).mapComposableArrows n).obj
      (cobarNerveEquiv _ n C))

/-- **The coaction in coordinates.** `cobarScaling n` classifies the string whose first curve and
changes of variables are those of the universal string over `Γ^{⊗_A n}[T, T⁻¹]`, acted on and
conjugated by the pure scaling `(T⁻¹, 0, 0, 0)`. -/
theorem cobarRingEquiv_cobarScaling (n : ℕ) :
    cobarRingEquiv _ n (cobarScaling n) =
      (scaling _ (genericUnit (cobarRing n))⁻¹ • (cobarRingEquiv _ n C).1,
        fun i ↦ MulAut.conj (scaling _ (genericUnit (cobarRing n))⁻¹)
          ((cobarRingEquiv _ n C).2 i)) := by
  rw [← nerveEquiv_cobarNerveEquiv, cobarScaling, Equiv.apply_symm_apply,
    ← nerveEquiv_cobarNerveEquiv]
  simp only [nerveEquiv_apply, Functor.mapComposableArrows_obj_obj,
    Functor.mapComposableArrows_obj_map, back_scalingConj_obj, scalingConj_map_hom]

/-- Composing the coaction with `k : Γ^{⊗_A n}[T, T⁻¹] →+* R` classifies the conjugate, by the
pure scaling `(k T⁻¹, 0, 0, 0)`, of the string classified by the restriction of `k` to
`Γ^{⊗_A n}`. -/
theorem cobarRingEquiv_comp_cobarScaling (n : ℕ) {R : Type*} [CommRing R]
    (k : LaurentPolynomial (cobarRing n) →+* R) :
    cobarRingEquiv R n (k.comp (cobarScaling n)) =
      (scaling R (Units.map (k : LaurentPolynomial (cobarRing n) →* R) (genericUnit _)⁻¹) •
          (cobarRingEquiv R n (k.comp C)).1,
        fun i ↦ MulAut.conj
          (scaling R (Units.map (k : LaurentPolynomial (cobarRing n) →* R) (genericUnit _)⁻¹))
          ((cobarRingEquiv R n (k.comp C)).2 i)) := by
  rw [cobarRingEquiv_comp, cobarRingEquiv_cobarScaling, cobarRingEquiv_comp]
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · dsimp only
    rw [← map_variableChange, VariableChange.map_scaling]
  · simp only [MulAut.conj_apply, VariableChange.map_mul, VariableChange.map_inv,
      VariableChange.map_scaling]

/-- **The coaction commutes with the structure maps** of the cobar construction: conjugation by a
pure scaling commutes with the simplicial operators of the nerve. -/
theorem cobarScaling_comp_cobarMap {m n : SimplexCategory} (f : m ⟶ n) :
    (cobarScaling n.len).comp (cobarMap f) =
      (AddMonoidAlgebra.mapRingHom ℤ (cobarMap f)).comp (cobarScaling m.len) := by
  apply (cobarNerveEquiv _ m.len).injective
  have hC : (AddMonoidAlgebra.mapRingHom ℤ (cobarMap f)).comp (C (R := cobarRing m.len)) =
      C.comp (cobarMap f) := RingHom.ext fun _ ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← single_eq_C, AddMonoidAlgebra.mapRingHom_single,
      single_eq_C]
  rw [cobarNerveEquiv_comp_cobarMap, cobarNerveEquiv_comp, cobarScaling, cobarScaling,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, mapComposableArrows_scalingConj,
    ← cobarNerveEquiv_comp, hC, map_inv, units_map_mapRingHom_genericUnit,
    cobarNerveEquiv_comp_cobarMap]
  -- The functor induced by conjugation commutes with the simplicial operators of the nerve.
  exact (NatTrans.naturality_apply (nerveMap (scalingConj _ (genericUnit (cobarRing n.len))⁻¹))
    f.op _).symm

/-- The coaction on `Γ^{⊗_A (n + 1)}` extends the coaction on the first `n` factors. -/
theorem cobarScaling_comp_algebraMap (n : ℕ) :
    (cobarScaling (n + 1)).comp (algebraMap (cobarRing n) (cobarRing (n + 1))) =
      (AddMonoidAlgebra.mapRingHom ℤ (algebraMap (cobarRing n) (cobarRing (n + 1)))).comp
        (cobarScaling n) := by
  have h := cobarScaling_comp_cobarMap (SimplexCategory.δ (Fin.last (n + 1)) : ⦋n⦌ ⟶ ⦋n + 1⦌)
  rwa [cobarMap_δ_last] at h

/-- At `T = 1` the coaction is the identity: conjugation by the identity is the identity. -/
theorem eval₂_one_comp_cobarScaling (n : ℕ) :
    (eval₂ (RingHom.id _) 1).comp (cobarScaling n) = RingHom.id (cobarRing n) := by
  apply (cobarRingEquiv _ n).injective
  have hC : (eval₂ (RingHom.id (cobarRing n)) 1).comp C = RingHom.id _ :=
    RingHom.ext fun x ↦ by simp [LaurentPolynomial.eval₂_C]
  have hμ : Units.map
      (eval₂ (RingHom.id (cobarRing n)) 1 : LaurentPolynomial (cobarRing n) →* cobarRing n)
      (genericUnit (cobarRing n))⁻¹ = 1 :=
    Units.ext (by simp [LaurentPolynomial.eval₂_T])
  rw [cobarRingEquiv_comp_cobarScaling, hC, hμ, map_one, one_smul]
  exact Prod.ext rfl (funext fun i ↦ by simp)

/-! ### Values on generators -/

/-- **The coaction on the coefficients** `A = ℤ[a₁, ⋯, a₆]`: it multiplies `aᵢ` by `Tⁱ`, where
`i` is the weight `coefficientWeight` of `aᵢ`. -/
theorem cobarScaling_zero_apply (f : MvPolynomial Coeff ℤ) :
    cobarScaling 0 f =
      MvPolynomial.aeval (fun i ↦ T 1 ^ coefficientWeight i * C (MvPolynomial.X i)) f := by
  have h : cobarScaling 0 =
      (scaling (LaurentPolynomial (cobarRing 0)) (genericUnit (cobarRing 0))⁻¹ •
        (cobarRingEquiv _ 0 C).1).specialize := by
    conv_lhs => rw [← (cobarRingEquiv _ 0).symm_apply_apply (cobarScaling 0)]
    rw [cobarRingEquiv_cobarScaling, cobarRingEquiv_zero_symm_apply]
  rw [h, VariableChange.scaling_apply, specialize_mk_smul, inv_inv, genericUnit_val,
    cobarRingEquiv_zero_apply, specialize_map, Universal.specialize_curve, RingHom.comp_id]
  -- Both sides evaluate the same polynomial; they differ only in spelling `A` as `cobarRing 0`.
  rfl

/-- A polynomial in the coefficients that is weighted homogeneous of weight `k` for the weights
`coefficientWeight` is homogeneous of weight `k` for the coaction. -/
theorem cobarScaling_zero_of_isWeightedHomogeneous {f : MvPolynomial Coeff ℤ} {k : ℕ}
    (hf : f.IsWeightedHomogeneous coefficientWeight k) : cobarScaling 0 f = C f * T k := by
  have hC : (MvPolynomial.aeval fun i ↦ C (MvPolynomial.X i)).toRingHom =
      (C : MvPolynomial Coeff ℤ →+* _) :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun _ ↦ by simp
  rw [cobarScaling_zero_apply, hf.aeval_pow_mul, T_pow, mul_one, mul_comm]
  exact congrArg (· * T k) (RingHom.congr_fun hC f)

/-- The coaction conjugates the change of variables `(u, r, s, t)` of the last arrow of
`Γ^{⊗_A (n + 1)}` by the pure scaling `(T⁻¹, 0, 0, 0)`. -/
theorem map_cobarScaling_universalChange (n : ℕ) :
    (universalChange (cobarRing n)).map (cobarScaling (n + 1)) =
      MulAut.conj (scaling _ (genericUnit _)⁻¹) ((universalChange (cobarRing n)).map C) := by
  have h := congrFun (congrArg Prod.snd (cobarRingEquiv_cobarScaling (n + 1))) (Fin.last n)
  rw [cobarRingEquiv_succ_apply_snd_last] at h
  rw [h]
  dsimp only
  rw [cobarRingEquiv_succ_apply_snd_last]

/-- The coaction fixes the scaling coordinate `u` of the last arrow, as a unit. -/
theorem units_map_cobarScaling_universalChange_u (n : ℕ) :
    Units.map (cobarScaling (n + 1)).toMonoidHom (universalChange (cobarRing n)).u =
      Units.map (C (R := cobarRing (n + 1))).toMonoidHom (universalChange (cobarRing n)).u := by
  have h := congrArg VariableChange.u (map_cobarScaling_universalChange n)
  rw [conj_scaling_apply, VariableChange.map_u, VariableChange.map_u] at h
  rw [RingHom.toMonoidHom_eq_coe, RingHom.toMonoidHom_eq_coe]
  exact h

/-- The coaction fixes the scaling coordinate `u` of the last arrow. -/
theorem cobarScaling_universalChange_u (n : ℕ) :
    cobarScaling (n + 1) ((universalChange (cobarRing n)).u : cobarRing (n + 1)) =
      C ((universalChange (cobarRing n)).u : cobarRing (n + 1)) :=
  congrArg Units.val (units_map_cobarScaling_universalChange_u n)

/-- The coaction multiplies the coordinate `r` of the last arrow by `T²`. -/
theorem cobarScaling_universalChange_r (n : ℕ) :
    cobarScaling (n + 1) (universalChange (cobarRing n)).r =
      C (universalChange (cobarRing n)).r * T 2 := by
  have h := congrArg VariableChange.r (map_cobarScaling_universalChange n)
  rw [conj_scaling_apply, VariableChange.map_r, VariableChange.map_r, inv_inv,
    genericUnit_val] at h
  rw [h, T_pow, mul_comm]
  norm_num

/-- The coaction multiplies the coordinate `s` of the last arrow by `T`. -/
theorem cobarScaling_universalChange_s (n : ℕ) :
    cobarScaling (n + 1) (universalChange (cobarRing n)).s =
      C (universalChange (cobarRing n)).s * T 1 := by
  have h := congrArg VariableChange.s (map_cobarScaling_universalChange n)
  rw [conj_scaling_apply, VariableChange.map_s, VariableChange.map_s, inv_inv,
    genericUnit_val] at h
  rw [h]
  exact mul_comm _ _

/-- The coaction multiplies the coordinate `t` of the last arrow by `T³`. -/
theorem cobarScaling_universalChange_t (n : ℕ) :
    cobarScaling (n + 1) (universalChange (cobarRing n)).t =
      C (universalChange (cobarRing n)).t * T 3 := by
  have h := congrArg VariableChange.t (map_cobarScaling_universalChange n)
  rw [conj_scaling_apply, VariableChange.map_t, VariableChange.map_t, inv_inv,
    genericUnit_val] at h
  rw [h, T_pow, mul_comm]
  norm_num

/-! ### The weight characters -/

/-- The coaction fixes every integer power of the scaling coordinate `u` of the last arrow. -/
@[simp]
theorem cobarScaling_universalChange_u_zpow (n : ℕ) (k : ℤ) :
    cobarScaling (n + 1) ((universalChange (cobarRing n)).u ^ k : (ChangeRing (cobarRing n))ˣ) =
      C (((universalChange (cobarRing n)).u ^ k : (ChangeRing (cobarRing n))ˣ) :
        cobarRing (n + 1)) := by
  have h : Units.map (cobarScaling (n + 1)).toMonoidHom ((universalChange (cobarRing n)).u ^ k) =
      Units.map (C (R := cobarRing (n + 1))).toMonoidHom
        ((universalChange (cobarRing n)).u ^ k) := by
    rw [map_zpow, map_zpow, units_map_cobarScaling_universalChange_u]
  exact congrArg Units.val h

/-- The weight character `u⁻ᵏ` is fixed by the coaction. The ring `Γ` is spelled
`cobarRing ⦋1⦌.len`, the source of the edges `SimplexCategory.mkOfLe` in `cobarWeight`. -/
private theorem cobarScaling_weightCharacter (k : ℤ) :
    cobarScaling ⦋1⦌.len (weightCharacter k : ArrowRing) =
      C (R := cobarRing ⦋1⦌.len) (weightCharacter k : ArrowRing) := by
  rw [weightCharacter_def]
  exact cobarScaling_universalChange_u_zpow 0 (-k)

/-- **The weights of the weighted structure maps are fixed by the coaction**: the twist
`cobarWeight k f` is a power of the scaling coordinates, which conjugation by a scaling fixes. -/
@[simp]
theorem cobarScaling_cobarWeight (k : ℤ) {m n : SimplexCategory} (f : m ⟶ n) :
    cobarScaling n.len (cobarWeight k f) = C (cobarWeight k f) := by
  rw [cobarWeight_def, ← RingHom.comp_apply, cobarScaling_comp_cobarMap, RingHom.comp_apply]
  rw [cobarScaling_weightCharacter, ← single_eq_C, AddMonoidAlgebra.mapRingHom_single, single_eq_C]

/-! ### Coassociativity -/

/-- **The coaction is coassociative**: conjugating by two pure scalings in succession is
conjugating by their product. The right side applies the diagonal `T ↦ T ⊗ T` of `B[T, T⁻¹]`, which
sends `b Tⁿ` to `(b Tⁿ) Tⁿ` in `B[T, T⁻¹][T, T⁻¹]` (inner variable first). -/
theorem mapRingHom_cobarScaling_comp_cobarScaling (n : ℕ) :
    (AddMonoidAlgebra.mapRingHom ℤ (cobarScaling n)).comp (cobarScaling n) =
      ((rescale _ (genericUnit (cobarRing n))).toRingHom.comp
        (AddMonoidAlgebra.mapRingHom ℤ C)).comp (cobarScaling n) := by
  apply (cobarRingEquiv _ n).injective
  have hC : (AddMonoidAlgebra.mapRingHom ℤ (cobarScaling n)).comp (C (R := cobarRing n)) =
      C.comp (cobarScaling n) := RingHom.ext fun _ ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← single_eq_C, AddMonoidAlgebra.mapRingHom_single,
      single_eq_C]
  have hC' : ((rescale _ (genericUnit (cobarRing n))).toRingHom.comp
      (AddMonoidAlgebra.mapRingHom ℤ C)).comp C = C.comp C :=
    RingHom.ext fun b ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← single_eq_C,
        AddMonoidAlgebra.mapRingHom_single, single_eq_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rescale_C, RingHom.comp_apply]
  have hμ : Units.map (((rescale _ (genericUnit (cobarRing n))).toRingHom.comp
        (AddMonoidAlgebra.mapRingHom ℤ C)) :
        LaurentPolynomial (cobarRing n) →* LaurentPolynomial (LaurentPolynomial (cobarRing n)))
        (genericUnit (cobarRing n))⁻¹ =
      Units.map (C (R := LaurentPolynomial (cobarRing n)))
        (genericUnit (cobarRing n))⁻¹ * (genericUnit (LaurentPolynomial (cobarRing n)))⁻¹ := by
    refine Units.ext ?_
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, genericUnit_inv,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    -- `T (-1)` is `single (-1) 1`, so it is fixed by `mapRingHom ℤ C`.
    have hT : AddMonoidAlgebra.mapRingHom ℤ C (T (-1) : LaurentPolynomial (cobarRing n)) = T (-1) :=
      (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl)
    rw [hT, rescale_T, genericUnit_zpow_val]
  rw [cobarRingEquiv_comp_cobarScaling, cobarRingEquiv_comp_cobarScaling, hC,
    cobarRingEquiv_comp_cobarScaling, map_inv, units_map_mapRingHom_genericUnit, hμ, hC']
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · dsimp only
    rw [← mul_smul, ← map_mul, mul_comm (genericUnit (LaurentPolynomial (cobarRing n)))⁻¹]
  · dsimp only
    rw [← MulAut.mul_apply, ← map_mul, ← map_mul,
      mul_comm (genericUnit (LaurentPolynomial (cobarRing n)))⁻¹]

/-! ### The weight components -/

/-- The **weight-`w` component** of a cochain: the coefficient of `Tʷ` in its image under the
coaction. -/
def cobarScalingComponent (n : ℕ) (w : ℤ) : cobarRing n →+ cobarRing n where
  toFun x := (cobarScaling n x).coeff w
  map_zero' := by simp
  map_add' x y := by simp [AddMonoidAlgebra.coeff_add]

theorem cobarScalingComponent_apply (n : ℕ) (w : ℤ) (x : cobarRing n) :
    cobarScalingComponent n w x = (cobarScaling n x).coeff w :=
  (rfl)

/-- **The weight-`w` component is homogeneous of weight `w`.** -/
@[simp]
theorem cobarScaling_cobarScalingComponent (n : ℕ) (w : ℤ) (x : cobarRing n) :
    cobarScaling n (cobarScalingComponent n w x) = C (cobarScalingComponent n w x) * T w := by
  have h := congrArg (fun p ↦ p.coeff w)
    (RingHom.congr_fun (mapRingHom_cobarScaling_comp_cobarScaling n) x)
  simp only [RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, coeff_rescale, genericUnit_zpow_val] at h
  rw [cobarScalingComponent_apply, h, mul_comm]

/-- **A cochain is the sum of its weight components.** -/
theorem sum_cobarScalingComponent (n : ℕ) (x : cobarRing n) :
    ∑ w ∈ (cobarScaling n x).coeff.support, cobarScalingComponent n w x = x := by
  have h := RingHom.congr_fun (eval₂_one_comp_cobarScaling n) x
  rw [RingHom.comp_apply, eval₂_id_one_eq_sum_coeff] at h
  exact h

/-- The weight components are orthogonal idempotents. -/
@[simp]
theorem cobarScalingComponent_cobarScalingComponent (n : ℕ) (v w : ℤ) (x : cobarRing n) :
    cobarScalingComponent n v (cobarScalingComponent n w x) =
      if w = v then cobarScalingComponent n w x else 0 := by
  rw [cobarScalingComponent_apply (w := v), cobarScaling_cobarScalingComponent, coeff_C_mul_T]

/-- **The coaction takes values in polynomials in `T`.** -/
theorem exists_toLaurent_comp_eq_cobarScaling : ∀ n : ℕ,
    ∃ ψ : cobarRing n →+* Polynomial (cobarRing n), Polynomial.toLaurent.comp ψ = cobarScaling n
  | 0 => by
    refine ⟨(MvPolynomial.aeval fun i ↦
      Polynomial.X ^ coefficientWeight i * Polynomial.C (MvPolynomial.X i)).toRingHom, ?_⟩
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ ?_
    rw [RingHom.comp_apply, cobarScaling_zero_apply]
    simp [Polynomial.toLaurent_X_pow, T_pow]
  | n + 1 => by
    -- The coaction on the last arrow is the conjugate change of variables
    -- `(u, T² r, T s, T³ t)`, whose coordinates are polynomials in `T`.
    obtain ⟨ψ, hψ⟩ := exists_toLaurent_comp_eq_cobarScaling n
    refine ⟨ChangeRing.lift ((Polynomial.mapRingHom
      (algebraMap (cobarRing n) (cobarRing (n + 1)))).comp ψ,
      ⟨Units.map Polynomial.C.toMonoidHom (universalChange (cobarRing n)).u,
        Polynomial.X ^ 2 * Polynomial.C (universalChange (cobarRing n)).r,
        Polynomial.X * Polynomial.C (universalChange (cobarRing n)).s,
        Polynomial.X ^ 3 * Polynomial.C (universalChange (cobarRing n)).t⟩), ?_⟩
    refine ChangeRing.ringHom_ext ?_ ?_
    · rw [RingHom.comp_assoc, ChangeRing.lift_comp_algebraMap, ← RingHom.comp_assoc,
        toLaurent_comp_mapRingHom, RingHom.comp_assoc, hψ, cobarScaling_comp_algebraMap]
    · rw [← VariableChange.map_map, ChangeRing.map_lift, map_cobarScaling_universalChange,
        conj_scaling_apply, inv_inv, genericUnit_val]
      ext
      · simp
      · simp [Polynomial.toLaurent_X_pow, T_pow]
      · simp [Polynomial.toLaurent_X]
      · simp [Polynomial.toLaurent_X_pow, T_pow]

/-- **The cobar complex has no terms of negative weight**: every weight component of negative
weight vanishes. -/
theorem cobarScalingComponent_eq_zero_of_neg (n : ℕ) {w : ℤ} (hw : w < 0) (x : cobarRing n) :
    cobarScalingComponent n w x = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_toLaurent_comp_eq_cobarScaling n
  exact TauCeti.exists_toLaurent_eq_iff.mp ⟨ψ x, by rw [← hψ, RingHom.comp_apply]⟩ w hw

/-! ### The weighted cobar complex -/

/-- **The weight components commute with the weighted structure maps.** -/
theorem cobarScalingComponent_weightedCobarMap (k w : ℤ) {m n : SimplexCategory} (f : m ⟶ n)
    (x : cobarRing m.len) :
    cobarScalingComponent n.len w (weightedCobarMap k f x) =
      weightedCobarMap k f (cobarScalingComponent m.len w x) := by
  simp only [weightedCobarMap_apply, cobarScalingComponent_apply, map_mul, cobarScaling_cobarWeight,
    ← RingHom.comp_apply, cobarScaling_comp_cobarMap]
  simp [coeff_C_mul]

/-- The weight-`w` component, as an endomorphism of the weight-`k` cobar construction. -/
def weightedCobarObjectComponent (k w : ℤ) : weightedCobarObject k ⟶ weightedCobarObject k where
  app n := AddCommGrpCat.ofHom (cobarScalingComponent n.len w)
  naturality _ _ f := by
    ext x
    exact cobarScalingComponent_weightedCobarMap k w f x

@[simp]
theorem weightedCobarObjectComponent_app_hom (k w : ℤ) (n : SimplexCategory) :
    ((weightedCobarObjectComponent k w).app n).hom = cobarScalingComponent n.len w :=
  (rfl)

/-- The weight-`w` component, as a cochain map of the weight-`k` cobar complex. -/
def weightedCobarComplexComponent (k w : ℤ) : weightedCobarComplex k ⟶ weightedCobarComplex k :=
  (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat).map
    (weightedCobarObjectComponent k w)

@[simp]
theorem weightedCobarComplexComponent_f_hom (k w : ℤ) (n : ℕ) :
    ((weightedCobarComplexComponent k w).f n).hom = cobarScalingComponent n w :=
  (rfl)

end TauCeti.WeierstrassHopfAlgebroid
