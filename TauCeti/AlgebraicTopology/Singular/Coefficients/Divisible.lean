/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Left
import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Singular homology with coefficients annihilated by an integer

If `X` is a topological space and `m : ℤ` acts surjectively on `H_{n + 1}(X; ℤ)` and (when
`n ≠ 0`) bijectively on `Hₙ(X; ℤ)`, then the singular homology of `X` with coefficients in any
`ℤ`-module `M` annihilated by `m` vanishes in degree `n + 1`
(`TauCeti.isZero_singularHomology_of_bijective_zsmul_int`).

The proof passes to the universe-lifted principal ideal domain `ULift.{u} ℤ` and applies the
Künneth short exact sequence with projective first factor
(`HomologicalComplex.homologyKunnethShortComplexLeft_shortExact`) to the integral singular chain
complex `C_*(X; ULift.{u} ℤ)` and the coefficient module `M'` concentrated in degree zero.
Because `L = single₀ M'` has homology only in degree zero, the tensor term reduces to
`H_{n + 1}(X; ULift.{u} ℤ) ⊗ M'` (killed by surjectivity of `m` on `H_{n + 1}` and annihilation
of `M'`) and the `Tor'` term reduces to `Tor'₁(Hₙ(X; ULift.{u} ℤ), M')` (zero when `n = 0` because
`H₀` is projective, and killed when `n > 0` by bijectivity of `m` on `Hₙ` and annihilation of
`M'`).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open scoped MonoidalCategory

universe u

namespace TauCeti

/-- Tensoring an `ℕ`-indexed chain complex `K` on the right with a single-degree complex
`single₀ M` is isomorphic to applying `- ⊗ M` degreewise to `K`. -/
private def tensorSingle₀Iso {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] [HasZeroObject C]
    [∀ X₁ X₂ : GradedObject ℕ C, GradedObject.HasTensor X₁ X₂]
    (K : ChainComplex C ℕ) (M : C) :
    HomologicalComplex.tensorObj K ((ChainComplex.single₀ C).obj M) ≅
      ((MonoidalCategory.tensorRight M).mapHomologicalComplex (.down ℕ)).obj K :=
  (Hom.isoOfComponents
    (fun k ↦
      { hom := (K.X k ◁ (singleObjXSelf (.down ℕ) 0 M).inv) ≫
          ιTensorObj K ((ChainComplex.single₀ C).obj M) k 0 k (add_zero k)
        inv := GradedObject.Monoidal.tensorObjDesc (C := C)
          (X₁ := K.X) (X₂ := ((ChainComplex.single₀ C).obj M).X) (k := k) fun p q h ↦
          if hq : q = 0 then
            (K.XIsoOfEq (by omega)).hom ⊗ₘ
              (((ChainComplex.single₀ C).obj M).XIsoOfEq hq ≪≫
                singleObjXSelf (.down ℕ) 0 M).hom
          else 0
        hom_inv_id := by
          rw [Category.assoc]
          change (K.X k ◁ (singleObjXSelf (.down ℕ) 0 M).inv) ≫
            (GradedObject.Monoidal.ιTensorObj K.X _ k 0 k (add_zero k) ≫ _) = _
          rw [GradedObject.Monoidal.ι_tensorObjDesc]
          simp
        inv_hom_id := by
          refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
          rw [← Category.assoc]
          erw [GradedObject.Monoidal.ι_tensorObjDesc]
          by_cases hq : q = 0
          · subst hq
            obtain rfl : p = k := by omega
            simp only [ChainComplex.single₀_obj_zero, Functor.mapHomologicalComplex_obj_X,
              Functor.flip_obj_obj, MonoidalCategory.curriedTensor_obj_obj, ↓reduceDIte,
              XIsoOfEq_rfl, Iso.refl_hom, ChainComplex.single₀ObjXSelf, Iso.trans_refl,
              MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight, Iso.refl_inv,
              MonoidalCategory.whiskerLeft_id, Category.id_comp]
            symm
            exact Category.comp_id _
          · rw [dite_eq_right hq, zero_comp]
            have hz : IsZero (((ChainComplex.single₀ C).obj M).X q) := by
              cases q with
              | zero => exact (hq rfl).elim
              | succ q => exact Limits.isZero_zero _
            exact ((MonoidalCategory.tensorLeft (K.X p)).map_isZero hz).eq_of_src _ _ })
    (fun i j hij ↦ by
      have hi : i = j + 1 := hij.symm
      subst hi
      simp only [Functor.mapHomologicalComplex_obj_d, Category.assoc]
      rw [ιTensorObj_d_of_not_rel_right _ _ (add_zero (j + 1)) hij (by simp) (add_zero j),
        MonoidalCategory.whisker_exchange_assoc]
      simp)).symm

/-- If multiplication by `m : ℤ` is surjective on `Hₙ₊₁(X; ℤ)` and (when `n ≠ 0`) bijective on
`Hₙ(X; ℤ)`, then `Hₙ₊₁(X; M) = 0` for every `ℤ`-module `M` annihilated by `m`. -/
theorem isZero_singularHomology_of_bijective_zsmul_int {X : Type u} [TopologicalSpace X]
    {m : ℤ} {n : ℕ}
    (hsurj : Function.Surjective fun y :
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 1)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) ↦ m • y)
    (hbij : n ≠ 0 → Function.Bijective fun y :
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) ↦ m • y)
    (M : ModuleCat.{u} ℤ) (hmM : ∀ a : M, m • a = 0) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 1)).obj M).obj
      (TopCat.of X)) := by
  have : NoZeroDivisors (ULift.{u} ℤ) :=
    ⟨fun {a b} hab ↦ (mul_eq_zero.1 (congrArg ULift.down hab)).imp
      (congrArg ULift.up) (congrArg ULift.up)⟩
  have : IsPrincipalIdealRing (ULift.{u} ℤ) := .of_surjective _ ULift.ringEquiv.symm.surjective
  let M' : ModuleCat.{u} (ULift.{u} ℤ) := ModuleCat.of (ULift.{u} ℤ) M
  let K : ChainComplex (ModuleCat.{u} (ULift.{u} ℤ)) ℕ :=
    ((singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℤ))).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X)
  let L : ChainComplex (ModuleCat.{u} (ULift.{u} ℤ)) ℕ :=
    (ChainComplex.single₀ (ModuleCat.{u} (ULift.{u} ℤ))).obj M'
  have (p : ℕ) : Projective (K.X p) := by
    dsimp only [K, singularChainComplexFunctor, SSet.chainComplexFunctor, Functor.comp_obj,
      Functor.whiskeringLeft_obj_obj]
    exact SSet.projective_chainComplex_X_of_projective (TopCat.toSSet.obj (TopCat.of X))
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) p
  let S := HomologicalComplex.homologyKunnethShortComplexLeft K L n
  have hS : S.ShortExact := HomologicalComplex.homologyKunnethShortComplexLeft_shortExact K L n
  have hmM' : m • 𝟙 M' = 0 := by
    ext a
    simpa [ModuleCat.hom_zsmul] using hmM a
  have hmZ₀ : m • 𝟙 (L.cycles 0) = 0 := (cancel_mono (L.iCycles 0)).1 <| by
    calc (m • 𝟙 (L.cycles 0)) ≫ L.iCycles 0
        = m • L.iCycles 0 := by rw [Preadditive.zsmul_comp, Category.id_comp]
      _ = L.iCycles 0 ≫ (m • 𝟙 M') := by
          rw [Preadditive.comp_zsmul]
          erw [Category.comp_id]
      _ = 0 ≫ L.iCycles 0 := by rw [hmM', Limits.comp_zero, Limits.zero_comp]
  have hmL₀ : m • 𝟙 (L.homology 0) = 0 := (cancel_epi (L.homologyπ 0)).1 <| by
    calc L.homologyπ 0 ≫ (m • 𝟙 (L.homology 0))
        = m • L.homologyπ 0 := by rw [Preadditive.comp_zsmul, Category.comp_id]
      _ = (m • 𝟙 (L.cycles 0)) ≫ L.homologyπ 0 := by rw [Preadditive.zsmul_comp, Category.id_comp]
      _ = L.homologyπ 0 ≫ 0 := by rw [hmZ₀, Limits.zero_comp, Limits.comp_zero]
  have hL_succ (q : ℕ) : IsZero (L.homology (q + 1)) := by
    have hX : IsZero (L.X (q + 1)) := Limits.isZero_zero _
    have hZ : IsZero (L.cycles (q + 1)) :=
      (IsZero.iff_id_eq_zero _).2 ((cancel_mono (L.iCycles (q + 1))).1 (hX.eq_of_tgt _ _))
    exact (IsZero.iff_id_eq_zero _).2 ((cancel_epi (L.homologyπ (q + 1))).1 (hZ.eq_of_src _ _))
  have hX₁ : IsZero S.X₁ := by
    rw [IsZero.iff_id_eq_zero]
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
    rw [Category.comp_id]
    rcases q with _ | q
    · obtain rfl : p = n + 1 := hpq
      let e := (TopCat.of X).singularHomologyUliftAddEquiv ℤ (n + 1)
      have hepi : Epi (m • 𝟙 (K.homology (n + 1))) :=
        (ModuleCat.epi_iff_surjective _).2 fun x ↦ by
          obtain ⟨y, hy⟩ := hsurj (e.symm x)
          change m • y = e.symm x at hy
          refine ⟨e y, ?_⟩
          have hy' : e (m • y) = x := by rw [hy, e.apply_symm_apply]
          simpa [ModuleCat.hom_zsmul, ← map_zsmul] using hy'
      have hepiR : Epi ((m • 𝟙 (K.homology (n + 1))) ▷ L.homology 0) :=
        (ModuleCat.epi_iff_surjective _).2 <|
          LinearMap.rTensor_surjective (L.homology 0) ((ModuleCat.epi_iff_surjective _).1 hepi)
      have hzero : (m • 𝟙 (K.homology (n + 1))) ▷ L.homology 0 = 0 := by
        calc (m • 𝟙 (K.homology (n + 1))) ▷ L.homology 0
            = m • (𝟙 (K.homology (n + 1)) ▷ L.homology 0) := zsmul_whiskerRight _ _ _
          _ = m • 𝟙 (K.homology (n + 1) ⊗ L.homology 0) := by
              rw [MonoidalCategory.id_whiskerRight]
          _ = m • (K.homology (n + 1) ◁ 𝟙 (L.homology 0)) := by
              rw [MonoidalCategory.whiskerLeft_id]
          _ = K.homology (n + 1) ◁ (m • 𝟙 (L.homology 0)) := (whiskerLeft_zsmul _ _ _).symm
          _ = 0 := by rw [hmL₀, MonoidalPreadditive.whiskerLeft_zero]
      exact (IsZero.of_epi_eq_zero _ hzero).eq_of_src _ _
    · exact ((MonoidalCategory.tensorLeft (K.homology p)).map_isZero (hL_succ q)).eq_of_src _ _
  have hX₃ : IsZero S.X₃ := by
    rw [IsZero.iff_id_eq_zero]
    refine GradedObject.mapObj_ext _ _ _ _ fun ⟨p, q⟩ hpq ↦ ?_
    erw [Category.comp_id, Limits.comp_zero]
    rcases q with _ | q
    · have hp : p = n := by simpa using hpq
      subst p
      rcases eq_or_ne n 0 with rfl | hn
      · have hK₀ : Projective (K.homology 0) :=
          Projective.of_iso
            ((TopCat.of X).singularHomology₀Iso (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).symm
            inferInstance
        exact (isZero_Tor'_succ_of_projective _ (K.homology 0) (L.homology 0) 0).eq_of_src _ _
      · let e := (TopCat.of X).singularHomologyUliftAddEquiv ℤ n
        have hiso : IsIso (m • 𝟙 (K.homology n)) :=
          (ConcreteCategory.isIso_iff_bijective _).2 <| by
            have h1 : (fun x : K.homology n ↦ m • x) = e ∘ (fun y ↦ m • y) ∘ e.symm := by
              ext x; simp [map_zsmul]
            have hcoe : ⇑(m • 𝟙 (K.homology n)).hom = fun x : K.homology n ↦ m • x := by
              ext x; simp
            rw [hcoe, h1]
            exact e.bijective.comp ((hbij hn).comp e.symm.bijective)
        let T := (MonoidalCategory.tensoringRight (ModuleCat.{u} (ULift.{u} ℤ))).obj
          (L.homology 0)
        let F := T.leftDerived 1
        have hFiso : IsIso (F.map (m • 𝟙 (K.homology n))) := inferInstance
        let P := ProjectiveResolution.of (K.homology n)
        have hcomm : (m • 𝟙 P.complex) ≫ P.π =
            P.π ≫ (ChainComplex.single₀ (ModuleCat.{u} (ULift.{u} ℤ))).map
              (m • 𝟙 (K.homology n)) := by
          rw [Preadditive.zsmul_comp, Category.id_comp, CategoryTheory.Functor.map_zsmul,
            CategoryTheory.Functor.map_id, Preadditive.comp_zsmul, Category.comp_id]
        have hTzero : (T.mapHomologicalComplex (.down ℕ)).map (m • 𝟙 P.complex) = 0 := by
          refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
          change (m • 𝟙 (P.complex.X k)) ▷ L.homology 0 = 0
          calc (m • 𝟙 (P.complex.X k)) ▷ L.homology 0
              = m • (𝟙 (P.complex.X k) ▷ L.homology 0) := zsmul_whiskerRight _ _ _
            _ = m • 𝟙 (P.complex.X k ⊗ L.homology 0) := by
                rw [MonoidalCategory.id_whiskerRight]
            _ = m • (P.complex.X k ◁ 𝟙 (L.homology 0)) := by
                rw [MonoidalCategory.whiskerLeft_id]
            _ = P.complex.X k ◁ (m • 𝟙 (L.homology 0)) := (whiskerLeft_zsmul _ _ _).symm
            _ = 0 := by rw [hmL₀, MonoidalPreadditive.whiskerLeft_zero]
        have hFzero : F.map (m • 𝟙 (K.homology n)) = 0 := by
          rw [CategoryTheory.Functor.leftDerived_map_eq T 1 (m • 𝟙 (K.homology n)) (m • 𝟙 P.complex)
            hcomm, CategoryTheory.Functor.comp_map, hTzero, CategoryTheory.Functor.map_zero,
            Limits.zero_comp, Limits.comp_zero]
        have hTz : IsZero (F.obj (K.homology n)) :=
          (IsZero.iff_id_eq_zero _).2 <| by
            simpa [hFzero] using (@IsIso.inv_hom_id _ _ _ _ _ hFiso).symm
        exact hTz.eq_of_src _ _
    · exact (((Tor' (ModuleCat.{u} (ULift.{u} ℤ)) 1).obj (K.homology p)).map_isZero
        (hL_succ q)).eq_of_src _ _
  have hS₂ : IsZero S.X₂ := hS.exact.isZero_X₂ (hX₁.eq_of_src _ _) (hX₃.eq_of_tgt _ _)
  have hM'zero : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ))
      (n + 1)).obj M').obj (TopCat.of X)) :=
    hS₂.of_iso <|
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) (.down ℕ) (n + 1)).mapIso
        (((singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℤ))).mapIso (λ_ M').symm).app
            (TopCat.of X) ≪≫
          ((Functor.singularChainComplexFunctorObjCompMapIso (MonoidalCategory.tensorRight M')
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).app (TopCat.of X)).symm ≪≫
          (tensorSingle₀Iso K M').symm)
  exact ((TopCat.of X).isZero_singularHomology_uliftModule_iff ℤ M (n + 1)).2 hM'zero

end TauCeti
