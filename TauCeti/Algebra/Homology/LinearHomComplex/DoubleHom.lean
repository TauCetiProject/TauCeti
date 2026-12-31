/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Bidual
public import TauCeti.Algebra.Homology.LinearHomComplex.Composition
public import TauCeti.Algebra.Homology.LinearHomComplex.Curry
public import TauCeti.Algebra.Homology.LinearHomComplex.DualTensor
public import TauCeti.Algebra.Homology.LinearHomComplex.Homotopy
public import Mathlib.Algebra.Homology.QuasiIso

import TauCeti.Algebra.Homology.ComplexShape.Signs
import TauCeti.Algebra.Homology.LinearHomComplex.Zero
import TauCeti.Algebra.Homology.ModuleCat.Tensor.Basic

/-!
# Evaluation into the double Hom complex

Let `K` and `M` be cochain complexes of modules over a commutative ring `R`. The **signed
evaluation** `CochainComplex.linearHomComplexEval K M : K ⟶ Hom(Hom(K, M), M)` is the morphism of
complexes sending `x` in `Kᵖ` to the cochain of degree `p` that takes a cochain `f` of degree `a`
from `K` to `M` to `(-1)^(p a) f(x)` (`CochainComplex.linearHomComplexEval_f_apply_v_apply`). The
sign is the Koszul sign of moving `x` past `f`: the evaluation is the curried form of the
interchange `K ⊗ Hom(K, M) ≅ Hom(K, M) ⊗ K` followed by the evaluation `Hom(K, M) ⊗ K ⟶ M`, the
counit of the tensor–Hom adjunction `TauCeti.tensorRightLinearHomComplexAdjunction`. Since both are
morphisms of complexes, so is the signed evaluation; the unsigned evaluation is not.

The signed evaluation is natural in `K` (`CochainComplex.linearHomComplexEval_naturality`) and
dinatural in `M` (`CochainComplex.linearHomComplexEval_comp_linearHomComplexPostcomp`). Hence
whether it is a quasi-isomorphism does not change when `M` is replaced by a homotopy equivalent
complex (`CochainComplex.quasiIso_linearHomComplexEval_iff_of_isIso`) or `K` by an isomorphic one
(`CochainComplex.quasiIso_linearHomComplexEval_iff_of_iso_left`), and it holds when `K` is zero
(`CochainComplex.quasiIso_linearHomComplexEval_of_isZero`). On the tensor unit `R[0]`,
after identifying `Hom(R[0], M)` with `M`, it is the identity cochain of `M`
(`CochainComplex.linearHomComplexEval_tensorUnit_comp`): the homothety map `R[0] ⟶ Hom(M, M)`,
`TauCeti.linearHomComplexUnit`. So the evaluation of `R[0]` is a quasi-isomorphism exactly when
the homothety is (`CochainComplex.quasiIso_linearHomComplexEval_singleFunctor_zero_iff`).

For `M = R[0]` the signed evaluation is the chain-compatible bidual map `CochainComplex.bidualHom`
of a complex into its double linear dual, with sign `(-1)^(p (-p)) = (-1)^p`
(`CochainComplex.linearHomComplexEval_eq_bidualHom`). For `M` the K-injective replacement of an
object `ω` of the derived category it descends to the biduality map `L ⟶ RHom(RHom(L, ω), ω)` of the
derived category, `TauCeti.derivedBidual`. When `M` is bounded and the homothety
`R[0] ⟶ Hom(M, M)` is a quasi-isomorphism, the signed evaluation is a quasi-isomorphism for every
complex `K` of finite free modules (`CochainComplex.quasiIso_linearHomComplexEval_of_finite_free`);
this gives biduality for a dualizing complex on pseudo-coherent objects, the pseudo-coherent case
of Stacks, Lemma 47.15.3 (0A7D), `TauCeti.DualizingComplex.biduality`.

## References

* [Stacks Project, Section 15.71 (0A8H)](https://stacks.math.columbia.edu/tag/0A8H), for the
  signed evaluation of Hom complexes, and
  [Stacks Project, Lemma 47.15.3 (0A7D)](https://stacks.math.columbia.edu/tag/0A7D), for its role
  in biduality.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CochainComplex.HomComplex TauCeti
open scoped TensorProduct

namespace CochainComplex

universe v

variable {R : Type v} [CommRing R]

variable (K M : CochainComplex (ModuleCat.{v} R) ℤ)

/-- The **signed evaluation** `K ⟶ Hom(Hom(K, M), M)`, sending `x` in `Kᵖ` to the cochain
`f ↦ (-1)^(p a) f(x)` on cochains `f` of degree `a` from `K` to `M`
(`CochainComplex.linearHomComplexEval_f_apply_v_apply`). It is the curried form of the Koszul
interchange `K ⊗ Hom(K, M) ≅ Hom(K, M) ⊗ K` followed by the evaluation `Hom(K, M) ⊗ K ⟶ M`. -/
def linearHomComplexEval : K ⟶ linearHomComplex R (linearHomComplex R K M) M :=
  linearHomComplexHomEquiv K (linearHomComplex R K M) M
    ((β_ K (linearHomComplex R K M)).hom ≫
      (linearHomComplexHomEquiv (linearHomComplex R K M) K M).symm (𝟙 _))

/-- The signed evaluation is the curried form of the interchange followed by the uncurried
identity of `Hom(K, M)`, which is the evaluation `Hom(K, M) ⊗ K ⟶ M`. -/
lemma linearHomComplexEval_def :
    linearHomComplexEval K M =
      linearHomComplexHomEquiv K (linearHomComplex R K M) M
        ((β_ K (linearHomComplex R K M)).hom ≫
          (linearHomComplexHomEquiv (linearHomComplex R K M) K M).symm (𝟙 _)) :=
  (rfl)

variable {K M}

/-- **The value of the signed evaluation.** For `x` in `Kᵖ` and a cochain `f` of degree `a` from
`K` to `M`, the signed evaluation of `x` takes `f` to `(-1)^(p a) f(x)`. -/
@[simp]
theorem linearHomComplexEval_f_apply_v_apply {p a b : ℤ} (hab : a + p = b) (x : K.X p)
    (f : ModuleCat.of R (Cochain K M a)) :
    (dsimp% only [linearHomComplex_X]
      ((((linearHomComplexEval K M).f p).hom x : Cochain (linearHomComplex R K M) M p).v a b
        hab).hom f) =
      (p * a).negOnePow • ((f : Cochain K M a).v p b (by omega)).hom x := by
  rw [linearHomComplexEval_def, linearHomComplexHomEquiv_f_hom_apply_v_hom_apply,
    HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    braiding_eq_tensorBraiding, HomologicalComplex.tensorBraiding_hom_f_ιTensorObj_tmul,
    Units.smul_def, map_zsmul, linearHomComplexHomEquiv_symm_f_hom_ιTensorObj_apply,
    ComplexShape.σ_up_ℤ, Units.smul_def, HomologicalComplex.id_f, ModuleCat.id_apply]

/-- **Naturality of the signed evaluation.** For a morphism `φ : K' ⟶ K`, evaluating `φ x` is
evaluating `x` after precomposing cochains with `φ`. -/
@[reassoc]
theorem linearHomComplexEval_naturality {K' : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K' ⟶ K) :
    φ ≫ linearHomComplexEval K M =
      linearHomComplexEval K' M ≫
        linearHomComplexPrecomp R (linearHomComplexPrecomp R φ M) M := by
  refine linearHomComplex_hom_ext fun p a b hab x f => ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [linearHomComplexPrecomp_f_apply, Cochain.zero_cochain_comp_v _ _ a b hab, Cochain.ofHom_v,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  -- The value lemma is stated on the cochain modules `Cochain K M a`, which are the objects of the
  -- Hom complex only after unfolding `linearHomComplex_X`.
  erw [linearHomComplexEval_f_apply_v_apply, linearHomComplexEval_f_apply_v_apply]
  rw [linearHomComplexPrecomp_f_apply, Cochain.zero_cochain_comp_v _ _ p b (by omega),
    Cochain.ofHom_v, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- **Dinaturality of the signed evaluation in the target.** For a morphism `g : M ⟶ M'`,
evaluating into `M` and then postcomposing with `g` is evaluating into `M'` and then precomposing
cochains with postcomposition by `g`. -/
@[reassoc]
theorem linearHomComplexEval_comp_linearHomComplexPostcomp
    {M' : CochainComplex (ModuleCat.{v} R) ℤ} (g : M ⟶ M') :
    linearHomComplexEval K M ≫ linearHomComplexPostcomp R (linearHomComplex R K M) g =
      linearHomComplexEval K M' ≫
        linearHomComplexPrecomp R (linearHomComplexPostcomp R K g) M' := by
  refine linearHomComplex_hom_ext fun p a b hab x f => ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [linearHomComplexPostcomp_f_apply, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    ModuleCat.hom_comp, LinearMap.comp_apply, linearHomComplexPrecomp_f_apply,
    Cochain.zero_cochain_comp_v _ _ a b hab, Cochain.ofHom_v, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  -- As in `linearHomComplexEval_naturality`, the value lemma applies only after unfolding
  -- `linearHomComplex_X`.
  erw [linearHomComplexEval_f_apply_v_apply, linearHomComplexEval_f_apply_v_apply]
  rw [linearHomComplexPostcomp_f_apply, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    ModuleCat.hom_comp, LinearMap.comp_apply, Units.smul_def, Units.smul_def, map_zsmul]

/-- **The signed evaluation into homotopy equivalent targets.** If `g : M ⟶ M'` is a homotopy
equivalence, then the signed evaluation `K ⟶ Hom(Hom(K, M), M)` is a quasi-isomorphism exactly
when `K ⟶ Hom(Hom(K, M'), M')` is. So this condition depends on the target only up to homotopy
equivalence. -/
theorem quasiIso_linearHomComplexEval_iff_of_isIso {M M' : CochainComplex (ModuleCat.{v} R) ℤ}
    (g : M ⟶ M') [IsIso ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map g)]
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    QuasiIso (linearHomComplexEval K M) ↔ QuasiIso (linearHomComplexEval K M') := by
  -- By dinaturality, the two evaluations differ by postcomposition with `g` and precomposition
  -- with postcomposition by `g`, which are homotopy equivalences.
  have : QuasiIso (linearHomComplexPostcomp R (linearHomComplex R K M) g) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ((HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).1 (by
        rw [← linearHomComplexHomotopyFunctor_obj_map]
        exact Functor.map_isIso _ _))
  have : IsIso ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
      (linearHomComplexPostcomp R K g)) := by
    rw [← linearHomComplexHomotopyFunctor_obj_map]
    exact Functor.map_isIso _ _
  have : QuasiIso (linearHomComplexPrecomp R (linearHomComplexPostcomp R K g) M') :=
    homotopyEquivalences_le_quasiIso _ _ _
      ((HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).1 (by
        rw [← linearHomComplexHomotopyFunctor_map_app]
        exact NatIso.isIso_app_of_isIso _ _))
  rw [← quasiIso_iff_comp_right _ (linearHomComplexPostcomp R _ g),
    linearHomComplexEval_comp_linearHomComplexPostcomp, quasiIso_iff_comp_right]

/-- Whether the signed evaluation is a quasi-isomorphism does not change when the source is
replaced by an isomorphic complex. -/
theorem quasiIso_linearHomComplexEval_iff_of_iso_left
    {K K' : CochainComplex (ModuleCat.{v} R) ℤ} (e : K ≅ K') :
    QuasiIso (linearHomComplexEval K M) ↔ QuasiIso (linearHomComplexEval K' M) := by
  rw [← quasiIso_iff_comp_left e.hom (linearHomComplexEval K' M), linearHomComplexEval_naturality,
    quasiIso_iff_comp_right]

/-- The signed evaluation of a zero complex is a quasi-isomorphism. -/
theorem quasiIso_linearHomComplexEval_of_isZero {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (hK : IsZero K) : QuasiIso (linearHomComplexEval K M) :=
  have : IsIso (linearHomComplexEval K M) := isIso_of_source_target_iso_zero _ hK.isoZero
    (isZero_linearHomComplex_of_isZero_left R
      (isZero_linearHomComplex_of_isZero_left R hK)).isoZero
  inferInstance

/-- **The signed evaluation into `R[0]` is the bidual map.** For `M = R[0]`, the signed evaluation
`K ⟶ Hom(Hom(K, R[0]), R[0])` is the chain-compatible bidual map `K ⟶ K∨∨` of
`CochainComplex.bidualHom`, with sign `(-1)^(p (-p)) = (-1)^p` in degree `p`. -/
theorem linearHomComplexEval_eq_bidualHom (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    linearHomComplexEval K ((singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)) =
      bidualHom K := by
  refine linearHomComplex_hom_ext fun p a b hab x f => ?_
  by_cases hb : b = 0
  · subst hb
    apply (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (ModuleCat.of R R)).toLinearEquiv.injective
    have h := linearDualXEquiv_bidualHom_f_apply (K := K) hab x f
    rw [linearDualXEquiv_apply, linearDualXEquiv_apply, Cochain.toSingleEquiv_apply,
      Cochain.toSingleEquiv_apply] at h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    obtain rfl : a = -p := by omega
    -- As in `linearHomComplexEval_naturality`, the value lemma applies only after unfolding.
    erw [h, linearHomComplexEval_f_apply_v_apply (by omega)]
    rw [mul_neg, Int.negOnePow_neg, Int.negOnePow_mul_self]
    -- `singleObjXSelf` is `eqToIso` of a definitional equality, so its `hom` is the identity.
    rfl
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R R) b hb)
    exact Subsingleton.elim _ _

variable (M)

/-- **The signed evaluation on the tensor unit is the homothety.** After identifying
`Hom(R[0], M)` with `M` by evaluation at `1`, the signed evaluation `R[0] ⟶ Hom(Hom(R[0], M), M)`
is the map `R[0] ⟶ Hom(M, M)` sending `1` to the identity cochain of `M`. -/
theorem linearHomComplexEval_tensorUnit_comp :
    linearHomComplexEval (𝟙_ (CochainComplex (ModuleCat.{v} R) ℤ)) M ≫
        linearHomComplexPrecomp R (linearHomComplexFromTensorUnitIso R M).inv M =
      linearHomComplexUnit R M := by
  -- `𝟙_` is `R[0]`, the unit `𝟙_ (ModuleCat R)` in degree `0`, by definition
  -- (`HomologicalComplex.tensorUnit_eq_single`), so maps out of it are determined in degree `0` by
  -- their value at `1`.
  refine HomologicalComplex.from_single_hom_ext ?_
  refine (cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (𝟙_ (ModuleCat.{v} R))).inv).1 ?_
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  refine Cochain.ext _ _ fun a b hab => ModuleCat.hom_ext <| LinearMap.ext fun m => ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [linearHomComplexUnit_f_zero_apply, linearHomComplexPrecomp_f_apply,
    Cochain.zero_cochain_comp_v _ _ a b hab, Cochain.ofHom_v, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  -- The value lemma is stated on the cochain modules `Cochain K M a`, which are the objects of the
  -- Hom complex only after unfolding `linearHomComplex_X`.
  erw [linearHomComplexEval_f_apply_v_apply]
  obtain rfl : b = a := by omega
  have h := (cochainFromTensorUnitLinearEquiv R M b).apply_symm_apply m
  rw [cochainFromTensorUnitLinearEquiv_apply] at h
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [zero_mul, Int.negOnePow_zero, one_smul, one_smul, Cochain.ofHom_v, HomologicalComplex.id_f,
    ModuleCat.id_apply]
  -- As above, the inverse of the unit isomorphism is evaluated on an unfolded object.
  erw [linearHomComplexFromTensorUnitIso_inv_f_apply]
  exact h

variable {M}

/-- The signed evaluation of `R` placed in degree `0` is a quasi-isomorphism exactly when the
homothety `R[0] ⟶ Hom(M, M)` is. -/
theorem quasiIso_linearHomComplexEval_singleFunctor_zero_iff :
    QuasiIso (linearHomComplexEval ((singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)) M) ↔
      QuasiIso (linearHomComplexUnit R M) := by
  rw [← linearHomComplexEval_tensorUnit_comp, quasiIso_iff_comp_right]
  -- The tensor unit is `R` placed in degree `0` by definition.
  exact quasiIso_linearHomComplexEval_iff_of_iso_left
    (eqToIso (by rw [HomologicalComplex.tensorUnit_eq_single]; rfl))

end CochainComplex
