/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Left
import TauCeti.Algebra.Homology.Monoidal.Tensor.Single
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

/-- Vanishing of the tensor term `⨁_{p + q = n + 1} Hₚ(K) ⊗ H_q(L)` of the Künneth sequence for
`K = C_*(X; ULift ℤ)` and `L = single₀ M'` when `m` acts surjectively on `H_{n + 1}(X; ℤ)` and
annihilates `L.homology 0`. -/
private lemma isZero_kunneth_X₁ (X : Type u) [TopologicalSpace X] {m : ℤ} {n : ℕ}
    [NoZeroDivisors (ULift.{u} ℤ)] [IsPrincipalIdealRing (ULift.{u} ℤ)]
    (K L : ChainComplex (ModuleCat.{u} (ULift.{u} ℤ)) ℕ)
    [∀ p, Projective (K.X p)]
    (hK : K = ((singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℤ))).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X))
    (hsurj : Function.Surjective fun y :
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 1)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) ↦ m • y)
    (hmL₀ : m • 𝟙 (L.homology 0) = 0)
    (hL_succ : ∀ q : ℕ, IsZero (L.homology (q + 1))) :
    IsZero (HomologicalComplex.homologyKunnethShortComplexLeft K L n).X₁ := by
  subst hK
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
  rw [Category.comp_id]
  rcases q with _ | q
  · obtain rfl : p = n + 1 := hpq
    let e := (TopCat.of X).singularHomologyUliftAddEquiv ℤ (n + 1)
    have hepi : Epi (m • 𝟙 ((((singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℤ))).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X)).homology (n + 1))) :=
      (ModuleCat.epi_iff_surjective _).2 fun x ↦ by
        obtain ⟨y, hy⟩ := hsurj (e.symm x)
        dsimp only at hy
        refine ⟨e y, ?_⟩
        have hy' : e (m • y) = x := by rw [hy, e.apply_symm_apply]
        simpa [ModuleCat.hom_zsmul, ← map_zsmul] using hy'
    have hepiR : Epi ((m • 𝟙 _) ▷ L.homology 0) :=
      (ModuleCat.epi_iff_surjective _).2 <|
        LinearMap.rTensor_surjective (L.homology 0) ((ModuleCat.epi_iff_surjective _).1 hepi)
    have hzero : (m • 𝟙 ((((singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℤ))).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X)).homology (n + 1))) ▷
          L.homology 0 = 0 := by
      rw [zsmul_whiskerRight, MonoidalCategory.id_whiskerRight,
        zsmul_id_tensor_eq_zero_of_right hmL₀]
    exact (IsZero.of_epi_eq_zero _ hzero).eq_of_src _ _
  · exact ((MonoidalCategory.tensorLeft _).map_isZero (hL_succ q)).eq_of_src _ _

/-- If `m : ℤ` acts as an isomorphism on `A` and annihilates `B`, then `Tor'₁(A, B) = 0`. -/
private lemma isZero_tor'_one_of_isIso_zsmul_of_zsmul_eq_zero
    {A B : ModuleCat.{u} (ULift.{u} ℤ)} {m : ℤ}
    (hiso : IsIso (m • 𝟙 A)) (hmB : m • 𝟙 B = 0) :
    IsZero (((Tor' (ModuleCat.{u} (ULift.{u} ℤ)) 1).obj A).obj B) := by
  let T := (MonoidalCategory.tensoringRight (ModuleCat.{u} (ULift.{u} ℤ))).obj B
  let F := T.leftDerived 1
  have hFiso : IsIso (F.map (m • 𝟙 A)) := inferInstance
  let P := ProjectiveResolution.of A
  have hcomm : (m • 𝟙 P.complex) ≫ P.π =
      P.π ≫ (ChainComplex.single₀ (ModuleCat.{u} (ULift.{u} ℤ))).map (m • 𝟙 A) := by
    rw [Preadditive.zsmul_comp, Category.id_comp, CategoryTheory.Functor.map_zsmul,
      CategoryTheory.Functor.map_id, Preadditive.comp_zsmul, Category.comp_id]
  have hTzero : (T.mapHomologicalComplex (.down ℕ)).map (m • 𝟙 P.complex) = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
    rw [Functor.mapHomologicalComplex_map_f, HomologicalComplex.zsmul_f_apply,
      HomologicalComplex.id_f, CategoryTheory.Functor.map_zsmul,
      CategoryTheory.Functor.map_id, HomologicalComplex.zero_f]
    exact zsmul_id_tensor_eq_zero_of_right hmB _
  have hFzero : F.map (m • 𝟙 A) = 0 := by
    rw [CategoryTheory.Functor.leftDerived_map_eq T 1 (m • 𝟙 A) (m • 𝟙 P.complex) hcomm,
      CategoryTheory.Functor.comp_map, hTzero, CategoryTheory.Functor.map_zero,
      Limits.zero_comp, Limits.comp_zero]
  have hTz : IsZero (F.obj A) :=
    (IsZero.iff_id_eq_zero _).2 <| by
      simpa [hFzero] using (@IsIso.inv_hom_id _ _ _ _ _ hFiso).symm
  exact hTz

/-- Vanishing of the `Tor'` term `⨁_{p + q = n} Tor'₁(Hₚ(K), H_q(L))` of the Künneth sequence for
`K = C_*(X; ULift ℤ)` and `L = single₀ M'` when `m` acts bijectively on `Hₙ(X; ℤ)` (for `n ≠ 0`)
and annihilates `L.homology 0`. -/
private lemma isZero_kunneth_X₃ (X : Type u) [TopologicalSpace X] {m : ℤ} {n : ℕ}
    [NoZeroDivisors (ULift.{u} ℤ)] [IsPrincipalIdealRing (ULift.{u} ℤ)]
    (K L : ChainComplex (ModuleCat.{u} (ULift.{u} ℤ)) ℕ)
    [∀ p, Projective (K.X p)]
    (hK : K = ((singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℤ))).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X))
    (hbij : n ≠ 0 → Function.Bijective fun y :
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) ↦ m • y)
    (hmL₀ : m • 𝟙 (L.homology 0) = 0)
    (hL_succ : ∀ q : ℕ, IsZero (L.homology (q + 1))) :
    IsZero (HomologicalComplex.homologyKunnethShortComplexLeft K L n).X₃ := by
  subst hK
  rw [IsZero.iff_id_eq_zero]
  dsimp only [HomologicalComplex.homologyKunnethShortComplexLeft,
    HomologicalComplex.homologyTorLeft]
  refine GradedObject.mapBifunctorMapObj_ext _ _ fun p q hpq ↦ ?_
  rw [Category.comp_id, Limits.comp_zero]
  rcases q with _ | q
  · have hp : p = n := hpq
    subst p
    rcases eq_or_ne n 0 with rfl | hn
    · have hK₀ : Projective ((((singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℤ))).obj
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X)).homology 0) :=
        Projective.of_iso
          ((TopCat.of X).singularHomology₀Iso (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).symm
          inferInstance
      exact (isZero_Tor'_succ_of_projective _ _ (L.homology 0) 0).eq_of_src _ _
    · let e := (TopCat.of X).singularHomologyUliftAddEquiv ℤ n
      have hiso : IsIso (m • 𝟙 ((((singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℤ))).obj
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X)).homology n)) :=
        (ConcreteCategory.isIso_iff_bijective _).2 <| by
          have h1 : (fun x ↦ m • x) = e ∘ (fun y ↦ m • y) ∘ e.symm := by
            ext x; simp [map_zsmul]
          have hcoe : ⇑(m • 𝟙 ((((singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℤ))).obj
              (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of X)).homology n)).hom =
              fun x ↦ m • x := by
            ext x; simp
          rw [hcoe, h1]
          exact e.bijective.comp ((hbij hn).comp e.symm.bijective)
      exact (isZero_tor'_one_of_isIso_zsmul_of_zsmul_eq_zero hiso hmL₀).eq_of_src _ _
  · exact (((Tor' (ModuleCat.{u} (ULift.{u} ℤ)) 1).obj _).map_isZero (hL_succ q)).eq_of_src _ _

/-- If `m : ℤ` annihilates `M'`, then `m • 𝟙 ((single₀ M').homology 0) = 0`. -/
private lemma zsmul_id_single₀_homology_zero {M' : ModuleCat.{u} (ULift.{u} ℤ)} {m : ℤ}
    (hmM' : m • 𝟙 M' = 0) :
    m • 𝟙 (((ChainComplex.single₀ (ModuleCat.{u} (ULift.{u} ℤ))).obj M').homology 0) = 0 :=
  (cancel_mono (singleObjHomologySelfIso (.down ℕ) 0 M').hom).1 <| by
    rw [Preadditive.zsmul_comp, Category.id_comp, Limits.zero_comp,
      ← Category.comp_id (singleObjHomologySelfIso (.down ℕ) 0 M').hom,
      ← Preadditive.comp_zsmul, hmM', Limits.comp_zero]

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
  -- Pass to `ULift.{u} ℤ` and apply the Künneth short exact sequence to `K = C_*(X; ULift ℤ)`
  -- and `L = single₀ M'`; both outer terms vanish by `isZero_kunneth_X₁` and `isZero_kunneth_X₃`,
  -- and `Hₙ₊₁(K ⊗ L)` is identified with `Hₙ₊₁(X; M')` via `tensorSingle₀Iso`.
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
  have (p : ℕ) : Projective (K.X p) :=
    SSet.projective_chainComplex_X_of_projective (TopCat.toSSet.obj (TopCat.of X))
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) p
  have hmL₀ : m • 𝟙 (L.homology 0) = 0 :=
    zsmul_id_single₀_homology_zero <| by
      ext a
      simpa [ModuleCat.hom_zsmul] using hmM a
  have hL_succ (q : ℕ) : IsZero (L.homology (q + 1)) :=
    HomologicalComplex.isZero_single_obj_homology (.down ℕ) 0 M' (q + 1) (Nat.succ_ne_zero q)
  have hS := HomologicalComplex.homologyKunnethShortComplexLeft_shortExact K L n
  have hX₁ := isZero_kunneth_X₁ X K L rfl hsurj hmL₀ hL_succ
  have hX₃ := isZero_kunneth_X₃ X K L rfl hbij hmL₀ hL_succ
  have hS₂ : IsZero (HomologicalComplex.homologyKunnethShortComplexLeft K L n).X₂ :=
    hS.exact.isZero_X₂ (hX₁.eq_of_src _ _) (hX₃.eq_of_tgt _ _)
  have hM'zero : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{u} (ULift.{u} ℤ))
      (n + 1)).obj M').obj (TopCat.of X)) :=
    hS₂.of_iso <|
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} (ULift.{u} ℤ)) (.down ℕ) (n + 1)).mapIso
        (((singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℤ))).mapIso (λ_ M').symm).app
            (TopCat.of X) ≪≫
          ((Functor.singularChainComplexFunctorObjCompMapIso (MonoidalCategory.tensorRight M')
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).app (TopCat.of X)).symm ≪≫
          (K.tensorSingle₀Iso M').symm)
  exact ((TopCat.of X).isZero_singularHomology_uliftModule_iff ℤ M (n + 1)).2 hM'zero

end TauCeti
