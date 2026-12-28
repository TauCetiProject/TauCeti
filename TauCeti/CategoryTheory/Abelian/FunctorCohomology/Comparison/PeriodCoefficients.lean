/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.PeriodAlgebra
public import TauCeti.Algebra.Category.CommAlgCat.TensorModule
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.RingPair
public import TauCeti.RingTheory.WittVector.Ideal.Basic
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.AdicCompletion
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.BaseChange
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.ExtendScalars
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Regular.NatCast
import TauCeti.LinearAlgebra.TensorProduct.IdealSection
import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.RingTheory.WittVector.Ideal.Tensor.Reduction
import TauCeti.RingTheory.WittVector.Ideal.Tensor.Regular
import TauCeti.RingTheory.WittVector.Tensor.Regular

/-!
# From almost coefficients to period coefficients

Let `B` be a perfect ring of characteristic `p`, let `Λ` be an algebra over the Witt vectors `W(B)`
in which `p` is regular, and let `K` be a flat `Λ`-algebra. The period coefficients of a `B`-algebra
`b` are `K ⊗_Λ P_Λ(b)`, where `P_Λ(b)` is the `p`-adic completion of `Λ ⊗_{W(B)} W(b)`. For an ideal
`I` of `B`, the almost coefficients are `b ⊗_B (B ⊗_{W(B)} Λ) ⊗_B I`. This file shows that a natural
map `ψ ∘ φ → ψ'` of functors to perfect flat `B`-algebras which is bijective on cohomology with the
almost coefficients is bijective on cohomology with the period coefficients, when `I` is radical and
flat and the Witt ideal `W(I)` contains an element that becomes invertible in `K`.

The two coefficients are connected through `(Λ ⊗ W(I)) ⊗ W(b)`. Its reduction modulo `p` is the
almost coefficients, so bijectivity passes to its `p`-adic completion
(`CategoryTheory.Functor.IsExtComparisonBijective.adicCompletion`). For `t ∈ W(I)`, multiplication
`Λ ⊗ W(I) → Λ` has the inverse `l ↦ l ⊗ t` up to `t`, so after base change to `K`, where `t` is a
unit, it identifies the completion of `(Λ ⊗ W(I)) ⊗ W(b)` with `P_Λ(b)`.

## Main results

* `CategoryTheory.Functor.IsExtComparisonBijective.periodCoeff_of_ideal`: the comparison for an
  ideal `I` as above.
* `CategoryTheory.Functor.IsExtComparisonBijective.periodCoeff`: the comparison for a period ring
  pair `(Λ, K)` over a valuation ring `B` and `I` its maximal ideal. The values of the functors are
  only assumed to be perfect without `ϖ`-torsion, for some `ϖ` for which `B` is separated.

## Provenance

Adapted from `New.Variety.CoeffCompBijective.periodAlg_of_almostCoeff` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`). The maximal ideal there is a radical flat ideal here.
-/

public section

open CategoryTheory TensorProduct TauCeti

universe t t' w v v' u u'

namespace WittVector

variable (p : ℕ) [Fact p.Prime] {B : Type*} [CommRing B] [Algebra (WittVector p B) B]
  (Λ : Type*) [CommRing Λ] [Algebra (WittVector p B) Λ] (I : Ideal B)
  (hcc : algebraMap (WittVector p B) B = constantCoeff)

/-- Reordering the factors: `(Λ ⊗ I) ⊗ A = A ⊗ (B ⊗ Λ) ⊗ I`, for a `B`-algebra `A`. -/
private noncomputable def tensorIdealRearrange
    (hs : Function.Surjective (algebraMap (WittVector p B) B)) (A : Type*) [CommRing A]
    [Algebra B A] [Module (WittVector p B) A] [IsScalarTower (WittVector p B) B A] :
    (Λ ⊗[WittVector p B] I) ⊗[WittVector p B] A ≃ₗ[WittVector p B]
      A ⊗[B] ((B ⊗[WittVector p B] Λ) ⊗[B] I) :=
  have : TensorProduct.CompatibleSMul (WittVector p B) B (B ⊗[WittVector p B] Λ) I :=
    .of_algebraMap_surjective _ _ hs
  TensorProduct.comm _ _ _ ≪≫ₗ
    ((AlgebraTensorModule.cancelBaseChange (WittVector p B) B B A
      (Λ ⊗[WittVector p B] I)).symm.restrictScalars (WittVector p B)) ≪≫ₗ
    (AlgebraTensorModule.congr (LinearEquiv.refl B A)
      ((AlgebraTensorModule.assoc (WittVector p B) (WittVector p B) B B Λ I).symm ≪≫ₗ
        (TensorProduct.equivOfCompatibleSMul (WittVector p B) B B
          (B ⊗[WittVector p B] Λ) I).symm)).restrictScalars (WittVector p B)

/-- `tensorIdealRearrange` sends `(l ⊗ i) ⊗ x` to `x ⊗ (1 ⊗ l) ⊗ i`. -/
private theorem tensorIdealRearrange_tmul
    (hs : Function.Surjective (algebraMap (WittVector p B) B)) (A : Type*) [CommRing A]
    [Algebra B A] [Module (WittVector p B) A] [IsScalarTower (WittVector p B) B A]
    (l : Λ) (i : I) (x : A) :
    tensorIdealRearrange p Λ I hs A ((l ⊗ₜ i) ⊗ₜ x) =
      x ⊗ₜ[B] ((1 ⊗ₜ[WittVector p B] l) ⊗ₜ[B] i) :=
  rfl

section Reduction

variable (A : Type*) [CommRing A] [Algebra B A] [Algebra (WittVector p B) (WittVector p A)]
  (hW : ∀ r, algebraMap (WittVector p B) (WittVector p A) r = map (algebraMap B A) r)

/-- Zeroth coordinates, `(Λ ⊗ W(I)) ⊗ W(A) → A ⊗ (B ⊗ Λ) ⊗ I`. -/
private noncomputable def almostReduction :
    (Λ ⊗[WittVector p B] ideal p I) ⊗[WittVector p B] WittVector p A →+
      A ⊗[B] ((B ⊗[WittVector p B] Λ) ⊗[B] I) :=
  letI : Algebra (WittVector p B) A := Algebra.compHom A (algebraMap (WittVector p B) B)
  haveI : IsScalarTower (WittVector p B) B A := .of_algebraMap_eq' rfl
  (tensorIdealRearrange p Λ I (hcc ▸ constantCoeff_surjective p) A).toAddMonoidHom.comp
    (idealTensorConstantCoeff (Λ := Λ) I hcc (coeff_zero_smul_of_algebraMap_eq_map p hW
      (congrArg ((algebraMap B A).comp ·) hcc))).toAddMonoidHom

/-- `almostReduction` sends `(l ⊗ i) ⊗ x` to `x₀ ⊗ (1 ⊗ l) ⊗ i₀`. -/
private theorem almostReduction_tmul (l : Λ) (i : ideal p I) (x : WittVector p A) :
    almostReduction p Λ I hcc A hW ((l ⊗ₜ i) ⊗ₜ x) =
      x.coeff 0 ⊗ₜ[B] ((1 ⊗ₜ[WittVector p B] l) ⊗ₜ[B] idealConstantCoeff p I i) := by
  let : Algebra (WittVector p B) A := Algebra.compHom A (algebraMap (WittVector p B) B)
  have : IsScalarTower (WittVector p B) B A := .of_algebraMap_eq' rfl
  exact (congrArg (tensorIdealRearrange p Λ I (hcc ▸ constantCoeff_surjective p) A)
    ((idealTensorConstantCoeff_tmul (Λ := Λ) I hcc _ _ _).trans <| by
      rw [LinearMap.baseChange_tmul, idealConstantCoeffLinearMap_apply])).trans
        (tensorIdealRearrange_tmul ..)

/-- The zeroth coordinates are natural in `A`. -/
private theorem almostReduction_map (A' : Type*) [CommRing A'] [Algebra B A']
    [Algebra (WittVector p B) (WittVector p A')]
    (hW' : ∀ r, algebraMap (WittVector p B) (WittVector p A') r = map (algebraMap B A') r)
    (f : A →ₗ[B] A') (F : WittVector p A →ₗ[WittVector p B] WittVector p A')
    (hF : ∀ x, (F x).coeff 0 = f (x.coeff 0))
    (z : (Λ ⊗[WittVector p B] ideal p I) ⊗[WittVector p B] WittVector p A) :
    almostReduction p Λ I hcc A' hW' (F.lTensor _ z) =
      f.rTensor _ (almostReduction p Λ I hcc A hW z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v x =>
    induction v with
    | add v w hv hw => simp only [add_tmul, map_add, hv, hw]
    | tmul l i =>
      rw [LinearMap.lTensor_tmul, almostReduction_tmul, almostReduction_tmul, hF,
        LinearMap.rTensor_tmul]

/-- For perfect `A`, the zeroth coordinates are a reduction modulo `p`. -/
private theorem isSMulReductionMod_almostReduction [CharP B p] [PerfectRing B p] [PerfectRing A p]
    (hI : I.IsRadical) : IsSMulReductionMod (p : Λ) (almostReduction p Λ I hcc A hW) := by
  let : Algebra (WittVector p B) A := Algebra.compHom A (algebraMap (WittVector p B) B)
  have : IsScalarTower (WittVector p B) B A := .of_algebraMap_eq' rfl
  let e := tensorIdealRearrange p Λ I (hcc ▸ constantCoeff_surjective p) A
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton (WittVector p A) := ⟨fun x y ↦ ext fun _ ↦ Subsingleton.elim _ _⟩
    exact (isSMulReductionMod_iff _ _).2 ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩,
      fun x ↦ ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩
  have : CharP A p := TauCeti.charP_of_ringHom_of_prime (algebraMap B A) p
  obtain ⟨hsurj, hexact⟩ := (isSMulReductionMod_iff _ _).1 <|
    isSMulReductionMod_idealTensorConstantCoeff (Λ := Λ) (surjective_frobenius B p)
      (surjective_frobenius A p) I hI hcc (coeff_zero_smul_of_algebraMap_eq_map p hW
        (congrArg ((algebraMap B A).comp ·) hcc))
  exact (isSMulReductionMod_iff _ _).2 ⟨e.surjective.comp hsurj,
    fun x ↦ (e.map_eq_zero_iff).trans (hexact x)⟩

omit [Algebra (WittVector p B) B] in
/-- `p` is regular on `(Λ ⊗ W(I)) ⊗ W(A)`. -/
private theorem isSMulRegular_p_tensor_ideal_tensor [CharP B p] [PerfectRing B p] [PerfectRing A p]
    [Module.Flat B A] (hI : I.IsRadical) [Module.Flat B I] (hΛ : IsSMulRegular Λ (p : Λ))
    (hW : ∀ r, algebraMap (WittVector p B) (WittVector p A) r = map (algebraMap B A) r) :
    IsSMulRegular ((Λ ⊗[WittVector p B] ideal p I) ⊗[WittVector p B] WittVector p A) (p : Λ) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : Subsingleton (WittVector p A) := ⟨fun x y ↦ ext fun _ ↦ Subsingleton.elim _ _⟩
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  have : CharP A p := TauCeti.charP_of_ringHom_of_prime (algebraMap B A) p
  rw [isSMulRegular_natCast_iff] at hΛ ⊢
  exact isSMulRegular_p_tensor p (RingHom.ext hW) (isSMulRegular_p_tensor_ideal p I hI hΛ)

end Reduction

end WittVector

section RTensor

variable {R S M N P Q : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- Maps on the two factors of a tensor product commute, over the larger ring. -/
private theorem rTensor_comp_lTensor' (f : M →ₗ[S] N) (g : P →ₗ[R] Q) :
    AlgebraTensorModule.rTensor R Q f ∘ₗ AlgebraTensorModule.lTensor S M g =
      AlgebraTensorModule.lTensor S N g ∘ₗ AlgebraTensorModule.rTensor R P f :=
  AlgebraTensorModule.ext fun _ _ ↦ rfl

/-- If `g ∘ f` is multiplication by `s`, so is `(g ⊗ P) ∘ (f ⊗ P)`. -/
private theorem rTensor_comp_rTensor_eq_smul_id {f : M →ₗ[S] N} {g : N →ₗ[S] M} {s : S}
    (h : g ∘ₗ f = s • LinearMap.id) :
    AlgebraTensorModule.rTensor R P g ∘ₗ AlgebraTensorModule.rTensor R P f = s • LinearMap.id := by
  refine AlgebraTensorModule.ext fun x y ↦ ?_
  simpa [smul_tmul'] using congrArg (· ⊗ₜ[R] y) (LinearMap.congr_fun h x)

end RTensor

namespace CommAlgCat

variable (p : ℕ) [Fact p.Prime] {B : Type w} [CommRing B]
  (Λ : Type w) [CommRing Λ] [Algebra (WittVector p B) Λ] (I : Ideal B)

/-- The coefficients `b ↦ (Λ ⊗ W(I)) ⊗ W(b)`. -/
private noncomputable def wittIdealCoeff : CommAlgCat.{w} B ⥤ ModuleCat.{w} Λ where
  obj b := ModuleCat.of Λ
    ((Λ ⊗[WittVector p B] WittVector.ideal p I) ⊗[WittVector p B] (wittVector p B).obj b)
  map f := ModuleCat.ofHom (AlgebraTensorModule.lTensor Λ
    (Λ ⊗[WittVector p B] WittVector.ideal p I) ((wittVector p B).map f).hom.toLinearMap)
  map_id _ := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

/-- The coefficients `b ↦ Λ ⊗ W(b)`. -/
private noncomputable abbrev wittCoeff : CommAlgCat.{w} B ⥤ ModuleCat.{w} Λ :=
  wittVector p B ⋙ extendScalars (WittVector p B) Λ ⋙
    forget₂ (CommAlgCat.{w} Λ) (AlgCat.{w} Λ) ⋙ forget₂ (AlgCat.{w} Λ) (ModuleCat.{w} Λ)

/-- The map `(Λ ⊗ W(I)) ⊗ W(b) → Λ ⊗ W(b)` that multiplies `Λ` by the elements of `W(I)`. -/
private noncomputable def wittIdealMul :
    wittIdealCoeff p Λ I ⟶ wittCoeff p Λ where
  app b := ModuleCat.ofHom (AlgebraTensorModule.rTensor (WittVector p B) ((wittVector p B).obj b)
    (AlgebraTensorModule.idealMul (WittVector p B) Λ Λ (WittVector.ideal p I)))
  naturality b b' f := by
    exact ModuleCat.hom_ext (rTensor_comp_lTensor' _ _)

variable {I} in
/-- For `t ∈ W(I)`, the map `Λ ⊗ W(b) → (Λ ⊗ W(I)) ⊗ W(b)`, `l ⊗ x ↦ (l ⊗ t) ⊗ x`. -/
private noncomputable def wittIdealSection {t : WittVector p B} (ht : t ∈ WittVector.ideal p I)
    (b : CommAlgCat.{w} B) :
    (wittCoeff p Λ).obj b ⟶ (wittIdealCoeff p Λ I).obj b :=
  ModuleCat.ofHom (AlgebraTensorModule.rTensor (WittVector p B) ((wittVector p B).obj b)
    (AlgebraTensorModule.idealSection (WittVector p B) Λ Λ ht))

variable {I} in
/-- `wittIdealMul` followed by `wittIdealSection` is multiplication by `t`. -/
private theorem wittIdealMul_comp_section {t : WittVector p B} (ht : t ∈ WittVector.ideal p I)
    (b : CommAlgCat.{w} B) :
    (wittIdealMul p Λ I).app b ≫ wittIdealSection p Λ ht b =
      algebraMap (WittVector p B) Λ t • 𝟙 ((wittIdealCoeff p Λ I).obj b) := by
  exact ModuleCat.hom_ext (rTensor_comp_rTensor_eq_smul_id
    (AlgebraTensorModule.idealSection_comp_idealMul _ Λ Λ ht))

variable {I} in
/-- `wittIdealSection` followed by `wittIdealMul` is multiplication by `t`. -/
private theorem section_comp_wittIdealMul {t : WittVector p B} (ht : t ∈ WittVector.ideal p I)
    (b : CommAlgCat.{w} B) :
    wittIdealSection p Λ ht b ≫ (wittIdealMul p Λ I).app b =
      algebraMap (WittVector p B) Λ t • 𝟙 ((wittCoeff p Λ).obj b) := by
  exact ModuleCat.hom_ext (rTensor_comp_rTensor_eq_smul_id
    (AlgebraTensorModule.idealMul_comp_idealSection _ Λ Λ ht))

variable [Algebra (WittVector p B) B]
  (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)

/-- The zeroth coordinates `(Λ ⊗ W(I)) ⊗ W(b) → b ⊗ (B ⊗ Λ) ⊗ I`, naturally in `b`. -/
private noncomputable def wittIdealReduction :
    wittIdealCoeff p Λ I ⋙ forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w} ⟶
      tensorModule B (ModuleCat.of B ((B ⊗[WittVector p B] Λ) ⊗[B] I)) ⋙
        forget₂ (ModuleCat.{w} B) AddCommGrpCat.{w} where
  app b := AddCommGrpCat.ofHom <|
    letI := WittVector.mapAlgebra p B b
    WittVector.almostReduction p Λ I hcc b (algebraMap_wittVector_obj p b)
  naturality b b' f := by
    let := WittVector.mapAlgebra p B b
    let := WittVector.mapAlgebra p B b'
    ext x
    exact WittVector.almostReduction_map p Λ I hcc b (algebraMap_wittVector_obj p b) b'
      (algebraMap_wittVector_obj p b') f.hom.toLinearMap ((wittVector p B).map f).hom.toLinearMap
      (fun y ↦ congrArg (fun z ↦ WittVector.coeff z 0) (wittVector_map_hom_apply p f y)) x

end CommAlgCat

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}} {φ : C' ⥤ C}
  {p : ℕ} [Fact p.Prime] {B : Type w} [CommRing B] [CharP B p] [PerfectRing B p]
  {Λ : Type w} [CommRing Λ] [Algebra (WittVector p B) Λ] {I : Ideal B}
  [Algebra (WittVector p B) B] {ψ : C ⥤ CommAlgCat.{w} B} {ψ' : C' ⥤ CommAlgCat.{w} B}
  {K : Type w} [CommRing K] [Algebra Λ K]

/-- The coefficients `b ↦ b ⊗_B (B ⊗_{W(B)} Λ) ⊗_B I`. -/
private noncomputable abbrev almostCoeff (p : ℕ) [Fact p.Prime] {B : Type w} [CommRing B]
    [Algebra (WittVector p B) B] (Λ : Type w) [CommRing Λ] [Algebra (WittVector p B) Λ]
    (I : Ideal B) : CommAlgCat.{w} B ⥤ ModuleCat.{w} B :=
  CommAlgCat.tensorModule B (ModuleCat.of B ((B ⊗[WittVector p B] Λ) ⊗[B] I))

/-- A comparison bijective for the almost coefficients `b ⊗ (B ⊗ Λ) ⊗ I` is bijective for the
`p`-adic completion of `(Λ ⊗ W(I)) ⊗ W(b)`, whose reduction modulo `p` they are. -/
private theorem IsExtComparisonBijective.adicCompletion_wittIdealCoeff
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)
    (hI : I.IsRadical) [Module.Flat B I] (hΛ : IsSMulRegular Λ (p : Λ))
    [∀ A, PerfectRing (ψ.obj A) p] [∀ A, Module.Flat B (ψ.obj A)]
    [∀ A, PerfectRing (ψ'.obj A) p] [∀ A, Module.Flat B (ψ'.obj A)]
    {β : φ ⋙ ψ ⟶ ψ'} {α : N' ⟶ φ ⋙ N}
    (h : IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (almostCoeff p Λ I)).inv ≫
        whiskerRight β (almostCoeff p Λ I))) α) :
    IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.wittIdealCoeff p Λ I ⋙
          ModuleCat.adicCompletion (Ideal.span {(p : Λ)}))).inv ≫
        whiskerRight β (CommAlgCat.wittIdealCoeff p Λ I ⋙
          ModuleCat.adicCompletion (Ideal.span {(p : Λ)})))) α := by
  have hreg (b : CommAlgCat.{w} B) [PerfectRing b p] [Module.Flat B b] :
      IsSMulRegular ((CommAlgCat.wittIdealCoeff p Λ I).obj b) (p : Λ) :=
    let := WittVector.mapAlgebra p B b
    WittVector.isSMulRegular_p_tensor_ideal_tensor p Λ I b hI hΛ
      (CommAlgCat.algebraMap_wittVector_obj p b)
  have hred (b : CommAlgCat.{w} B) [PerfectRing b p] :
      IsSMulReductionMod (p : Λ) fun x : (CommAlgCat.wittIdealCoeff p Λ I).obj b ↦
        (CommAlgCat.wittIdealReduction p Λ I hcc).app b x :=
    let := WittVector.mapAlgebra p B b
    WittVector.isSMulReductionMod_almostReduction p Λ I hcc b
      (CommAlgCat.algebraMap_wittVector_obj p b) hI
  refine IsExtComparisonBijective.adicCompletion (a := (p : Λ))
    (F := ψ ⋙ CommAlgCat.wittIdealCoeff p Λ I) (F' := ψ' ⋙ CommAlgCat.wittIdealCoeff p Λ I)
    (q := ψ.whiskerLeft (CommAlgCat.wittIdealReduction p Λ I hcc))
    (q' := ψ'.whiskerLeft (CommAlgCat.wittIdealReduction p Λ I hcc))
    (β := (Functor.associator φ ψ _).inv ≫ whiskerRight β (CommAlgCat.wittIdealCoeff p Λ I))
    (fun A ↦ hreg (ψ.obj A)) (fun A ↦ hreg (ψ'.obj A)) (fun A ↦ hred (ψ.obj A))
    (fun A ↦ hred (ψ'.obj A)) ?_ h
  ext A x
  exact ConcreteCategory.congr_hom ((CommAlgCat.wittIdealReduction p Λ I hcc).naturality
    (β.app A)) x

/-- **From almost coefficients to period coefficients, for an ideal.** Let `p` be regular in `Λ`,
let `K` be flat over `Λ`, and let `I` be a radical ideal of `B`, flat over `B`, such that some
`t ∈ W(I)` becomes a unit in `K`. Let `β : ψ ∘ φ → ψ'` be a map of functors to perfect flat
`B`-algebras. If the comparison along `α` is bijective for the coefficients
`b ↦ b ⊗ (B ⊗_{W(B)} Λ) ⊗ I`, it is bijective for the period coefficients `b ↦ K ⊗_Λ P_Λ(b)`. -/
theorem IsExtComparisonBijective.periodCoeff_of_ideal
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)
    (hI : I.IsRadical) [Module.Flat B I] (hΛ : IsSMulRegular Λ (p : Λ)) [Module.Flat Λ K]
    {t : WittVector p B} (ht : t ∈ WittVector.ideal p I)
    (hu : IsUnit (algebraMap Λ K (algebraMap (WittVector p B) Λ t)))
    [∀ A, PerfectRing (ψ.obj A) p] [∀ A, Module.Flat B (ψ.obj A)]
    [∀ A, PerfectRing (ψ'.obj A) p] [∀ A, Module.Flat B (ψ'.obj A)]
    {β : φ ⋙ ψ ⟶ ψ'} {α : N' ⟶ φ ⋙ N} (hN : HasFlatBaseChange.{t} N)
    (hN' : ∀ (G : CommAlgCat.{w} B ⥤ ModuleCat.{w} Λ) (n : ℕ),
      Function.Bijective (extBaseChange.{t'} K N' (ψ' ⋙ G) n))
    (h : IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.tensorModule B
          (ModuleCat.of B ((B ⊗[WittVector p B] Λ) ⊗[B] I)))).inv ≫
        whiskerRight β (CommAlgCat.tensorModule B
          (ModuleCat.of B ((B ⊗[WittVector p B] Λ) ⊗[B] I))))) α) :
    IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.periodCoeff p B Λ K)).inv ≫
        whiskerRight β (CommAlgCat.periodCoeff p B Λ K))) α := by
  let Q := ModuleCat.adicCompletion.{w, w} (Ideal.span {(p : Λ)})
  have hten := IsExtComparisonBijective.tensorLeft_of_comp_eq_smul_id (K := K) hu
    Q (CommAlgCat.wittIdealMul p Λ I)
    (CommAlgCat.wittIdealSection p Λ ht) (CommAlgCat.wittIdealMul_comp_section p Λ ht)
    (CommAlgCat.section_comp_wittIdealMul p Λ ht) (h.adicCompletion_wittIdealCoeff hcc hI hΛ)
    (hN.bijective Λ K _) (hN' _)
  have hext : IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ ((CommAlgCat.wittCoeff p Λ ⋙ Q) ⋙
          ModuleCat.extendScalars (algebraMap Λ K))).inv ≫
        whiskerRight β ((CommAlgCat.wittCoeff p Λ ⋙ Q) ⋙
          ModuleCat.extendScalars (algebraMap Λ K)))) α :=
    (isExtComparisonBijective_extendScalars_iff_tensorLeft K
      (β := (Functor.associator φ ψ _).inv ≫ whiskerRight β (CommAlgCat.wittCoeff p Λ ⋙ Q))).mpr
        hten
  exact (isExtComparisonBijective_whiskerRight_iff_of_iso
    (isoWhiskerRight (isoWhiskerRight (CommAlgCat.periodAlgModuleIso p B Λ)
      (ModuleCat.extendScalars (algebraMap Λ K)))
      (forget₂ (ModuleCat.{w} K) AddCommGrpCat.{w})) β α).mp hext

/-- **From almost coefficients to period coefficients.** Let `B` be a valuation ring with maximal
ideal `𝔪`, separated for the `ϖ`-adic topology, and `(Λ, K)` a period ring pair with `K` flat over
`Λ`. Let `β : ψ ∘ φ → ψ'` be a map of functors to perfect `B`-algebras without `ϖ`-torsion. If the
comparison along `α` is bijective for the coefficients `b ↦ b ⊗ (B ⊗_{W(B)} Λ) ⊗ 𝔪`, it is bijective
for the period coefficients `b ↦ K ⊗_Λ P_Λ(b)`. -/
theorem IsExtComparisonBijective.periodCoeff [IsDomain B] [ValuationRing B]
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)
    {ε ϖ : B} [IsHausdorff (Ideal.span {ϖ}) B]
    (hK : Perfectoid.IsPeriodRingPair ε Λ K) [Module.Flat Λ K]
    [∀ A, PerfectRing (ψ.obj A) p] (hψ : ∀ A, IsSMulRegular (ψ.obj A) ϖ)
    [∀ A, PerfectRing (ψ'.obj A) p] (hψ' : ∀ A, IsSMulRegular (ψ'.obj A) ϖ)
    {β : φ ⋙ ψ ⟶ ψ'} {α : N' ⟶ φ ⋙ N} (hN : HasFlatBaseChange.{t} N)
    (hN' : ∀ (G : CommAlgCat.{w} B ⥤ ModuleCat.{w} Λ) (n : ℕ),
      Function.Bijective (extBaseChange.{t'} K N' (ψ' ⋙ G) n))
    (h : IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.tensorModule B (ModuleCat.of B
          ((B ⊗[WittVector p B] Λ) ⊗[B] IsLocalRing.maximalIdeal B)))).inv ≫
        whiskerRight β (CommAlgCat.tensorModule B (ModuleCat.of B
          ((B ⊗[WittVector p B] Λ) ⊗[B] IsLocalRing.maximalIdeal B))))) α) :
    IsExtComparisonBijective.{t, t'} φ (moduleCoeffMap
      ((Functor.associator φ ψ (CommAlgCat.periodCoeff p B Λ K)).inv ≫
        whiskerRight β (CommAlgCat.periodCoeff p B Λ K))) α := by
  have hflat {b : CommAlgCat.{w} B} (hb : IsSMulRegular b ϖ) : Module.Flat B b :=
    have : Module.IsTorsionFree B b := ⟨fun _ ha ↦ hb.of_isHausdorff ha.ne_zero⟩
    Module.Flat.of_isBezout
  have (A : C) := hflat (hψ A)
  have (A : C') := hflat (hψ' A)
  have : Module.Flat B (IsLocalRing.maximalIdeal B) := Module.Flat.of_isBezout
  obtain ⟨t, ht, hu⟩ := hK.exists_mem_ideal_maximalIdeal_isUnit
  exact .periodCoeff_of_ideal hcc (IsLocalRing.maximalIdeal.isMaximal B).isPrime.isRadical
    hK.isRegular_natCast.left.isSMulRegular ht hu hN hN' h

end CategoryTheory.Functor
