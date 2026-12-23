/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FreeModule.Basic
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.PointsIso
import TauCeti.Algebra.Group.Prod
import TauCeti.LinearAlgebra.End.ScalarExtension.Equiv

/-!
# The product of the general linear group of a finite free module with `𝔾_m`

Let `V` be a finite free module over a commutative ring `R`. This file constructs the affine group
scheme `GL(V) × 𝔾_m`, whose points over a commutative `R`-algebra `A` are the pairs `(g, c)` of an
`A`-linear automorphism `g` of `A ⊗[R] V` and a unit `c` of `A`. It is the ambient group of the
similitude groups of forms on `V`, which consist of pairs `(g, c)` such that `g` multiplies the form
by `c`.

The comparisons with `GL(V)` in `TauCeti.GeneralLinear.FreeModule` extend to the product: a basis of
`V` identifies it with `GLₙ × 𝔾_m` (`TauCeti.ConstantFormSimilitude.ambientHopfAlgebra`), a linear
equivalence `V ≃ V'` acts by conjugation on the first component, and the base change along `R → K`
is `GL(K ⊗[R] V) × 𝔾_m`. All of them preserve the unit.

## Main declarations

* `TauCeti.GeneralLinear.FreeModule.ProdGm.coordinateHopfAlgebra` and
  `TauCeti.GeneralLinear.FreeModule.ProdGm.groupScheme`: the group scheme `GL(V) × 𝔾_m`, with the
  coordinate morphisms `inl` and `inr` of the two projections.
* `TauCeti.GeneralLinear.FreeModule.ProdGm.pointsMulEquiv`: its points.
* `TauCeti.GeneralLinear.FreeModule.ProdGm.isoOfBasis`,
  `TauCeti.GeneralLinear.FreeModule.ProdGm.congr` and
  `TauCeti.GeneralLinear.FreeModule.ProdGm.baseChangeIso`: the three comparisons, each with its
  value on points.
-/

public section

open CategoryTheory TensorProduct WithConv
open scoped LaurentPolynomial

namespace TauCeti.GeneralLinear.FreeModule.ProdGm

universe u v v' w t

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  {V' : Type v'} [AddCommGroup V'] [Module R V']

/-- Pairs over `B` that extend the same pair over `A` along `φ : A →ₐ[R] B` are equal. -/
private theorem eq_of_extends {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    {φ : A →ₐ[R] B} {p : ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ}
    {p₁ p₂ : ((B ⊗[R] V) ≃ₗ[B] (B ⊗[R] V)) × Bˣ}
    (h₁ : (∀ x, p₁.1 (φ.toLinearMap.rTensor V x) = φ.toLinearMap.rTensor V (p.1 x)) ∧
      p₁.2 = Units.map (φ : A →* B) p.2)
    (h₂ : (∀ x, p₂.1 (φ.toLinearMap.rTensor V x) = φ.toLinearMap.rTensor V (p.1 x)) ∧
      p₂.2 = Units.map (φ : A →* B) p.2) : p₁ = p₂ :=
  Prod.ext (LinearEquiv.eq_of_forall_apply_rTensor h₁.1 h₂.1) (h₁.2.trans h₂.2.symm)

/-! ### The points of `GLₙ × 𝔾_m` through a basis -/

section Basis

variable {n : ℕ} (b : Module.Basis (Fin n) R V)

/-- **The points of `GLₙ × 𝔾_m` through a basis of `V`**: a pair of a matrix and a unit is sent to
the pair of the automorphism of `A ⊗[R] V` with this matrix in the basis `b.baseChange A` and the
unit. -/
noncomputable def pointsMulEquivOfBasis (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := ConstantFormSimilitude.ambientHopfAlgebra R n)
        (CommAlgCat.of R A) ≃* ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ :=
  (ConstantFormSimilitude.ambientPointsMulEquiv R n A).trans
    ((b.baseChange A).matrixLinearEquiv.prodCongr (.refl Aˣ))

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The automorphism of a point of `GLₙ × 𝔾_m` is the action of its matrix through the basis. -/
theorem pointsMulEquivOfBasis_fst (p : HopfAlgebra.points (R := R)
      (H := ConstantFormSimilitude.ambientHopfAlgebra R n) (CommAlgCat.of R A)) :
    (pointsMulEquivOfBasis b A p).1 =
      (b.baseChange A).matrixLinearEquiv
        (ConstantFormSimilitude.ambientPointsMulEquiv R n A p).1 := by
  rw [pointsMulEquivOfBasis, MulEquiv.trans_apply, MulEquiv.prodCongr_apply]

/-- The unit of a point of `GLₙ × 𝔾_m`, read through a basis. -/
theorem pointsMulEquivOfBasis_snd (p : HopfAlgebra.points (R := R)
      (H := ConstantFormSimilitude.ambientHopfAlgebra R n) (CommAlgCat.of R A)) :
    (pointsMulEquivOfBasis b A p).2 = (ConstantFormSimilitude.ambientPointsMulEquiv R n A p).2 := by
  rw [pointsMulEquivOfBasis, MulEquiv.trans_apply, MulEquiv.prodCongr_apply, MulEquiv.refl_apply]

/-- **The points of `GLₙ × 𝔾_m` through a basis are natural in the value algebra**: the image of a
point along `φ : A →ₐ[R] B` extends its automorphism, and its unit is the image of the unit. -/
theorem pointsMulEquivOfBasis_mapValue {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := ConstantFormSimilitude.ambientHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    (∀ x, (pointsMulEquivOfBasis b B (AlgHom.mapValue
        (H := ConstantFormSimilitude.ambientHopfAlgebra R n) φ p)).1
          (φ.toLinearMap.rTensor V x) =
        φ.toLinearMap.rTensor V ((pointsMulEquivOfBasis b A p).1 x)) ∧
      (pointsMulEquivOfBasis b B (AlgHom.mapValue
        (H := ConstantFormSimilitude.ambientHopfAlgebra R n) φ p)).2 =
        Units.map (φ : A →* B) (pointsMulEquivOfBasis b A p).2 := by
  rw [pointsMulEquivOfBasis_fst, pointsMulEquivOfBasis_fst, pointsMulEquivOfBasis_snd,
    pointsMulEquivOfBasis_snd, ConstantFormSimilitude.ambientPointsMulEquiv_mapValue]
  exact ⟨fun x ↦ (b.rTensor_matrixLinearEquiv_baseChange φ _ x).symm, rfl⟩

end Basis

/-! ### The group `GL(V) × 𝔾_m` -/

variable [Module.Free R V] [Module.Finite R V] [Module.Free R V'] [Module.Finite R V']

variable (R V) in
/-- **The coordinate Hopf algebra `O(GL(V)) ⊗[R] R[T;T⁻¹]`** of `GL(V) × 𝔾_m`. -/
noncomputable def coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.of R (FreeModule.coordinateHopfAlgebra R V ⊗[R] R[T;T⁻¹])

variable (R V) in
/-- **The group scheme `GL(V) × 𝔾_m`** of a finite free module. -/
noncomputable abbrev groupScheme : Grp (Over (AlgebraicGeometry.Spec (CommRingCat.of R))) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (Opposite.op (coordinateHopfAlgebra R V))

variable (R V) in
/-- The coordinate morphism `x ↦ x ⊗ 1` of the projection `GL(V) × 𝔾_m → GL(V)`. On points it is
`(g, c) ↦ g` (`pointsMulEquiv_fst`). -/
noncomputable def inl : FreeModule.coordinateHopfAlgebra R V ⟶ coordinateHopfAlgebra R V :=
  _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.includeLeft (R := R) (H₂ := R[T;T⁻¹]))

variable (R V) in
/-- The coordinate morphism `y ↦ 1 ⊗ y` of the projection `GL(V) × 𝔾_m → 𝔾_m`. On points it is
`(g, c) ↦ c` (`pointsMulEquiv_snd`). -/
noncomputable def inr : _root_.CommHopfAlgCat.of R R[T;T⁻¹] ⟶ coordinateHopfAlgebra R V :=
  _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.includeRight (R := R)
    (H₁ := FreeModule.coordinateHopfAlgebra R V) (H₂ := R[T;T⁻¹]))

variable (R V) in
/-- **The points of `GL(V) × 𝔾_m`** over a commutative `R`-algebra `A` are the pairs of an
`A`-linear automorphism of `A ⊗[R] V` and a unit of `A`. -/
noncomputable def pointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A) ≃*
      ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ :=
  (AffineGroup.Product.pointsMulEquiv (H₁ := FreeModule.coordinateHopfAlgebra R V)
    (H₂ := R[T;T⁻¹]) (A := A)).trans
    ((FreeModule.pointsMulEquiv R V A).prodCongr MultiplicativeGroup.pointsMulEquiv)

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

/-- A point of `GL(V) × 𝔾_m` corresponds to the pair of its restrictions to the two factors. -/
private theorem pointsMulEquiv_apply
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    pointsMulEquiv R V A p =
      (FreeModule.pointsMulEquiv R V A (BialgHom.mapDomain (inl R V).hom p),
        MultiplicativeGroup.pointsMulEquiv (BialgHom.mapDomain (inr R V).hom p)) := by
  rw [pointsMulEquiv]
  -- `coordinateHopfAlgebra R V` is by definition the tensor product of the coordinate algebras of
  -- the factors, and `inl` and `inr` are its two inclusions.
  exact (congrArg (MulEquiv.prodCongr _ _) (AffineGroup.Product.pointsMulEquiv_apply p)).trans
    (MulEquiv.prodCongr_apply _ _ _)

/-- The automorphism of a point of `GL(V) × 𝔾_m` is that of its projection to `GL(V)`. -/
theorem pointsMulEquiv_fst
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    (pointsMulEquiv R V A p).1 = FreeModule.pointsMulEquiv R V A
      (toConv (p.ofConv.comp ((inl R V).hom :
        FreeModule.coordinateHopfAlgebra R V →ₐ[R] coordinateHopfAlgebra R V))) := by
  rw [pointsMulEquiv_apply, BialgHom.mapDomain_apply]

/-- The unit of a point of `GL(V) × 𝔾_m` is that of its projection to `𝔾_m`. -/
theorem pointsMulEquiv_snd
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    (pointsMulEquiv R V A p).2 = MultiplicativeGroup.pointsMulEquiv
      (toConv (p.ofConv.comp ((inr R V).hom : R[T;T⁻¹] →ₐ[R] coordinateHopfAlgebra R V))) := by
  rw [pointsMulEquiv_apply, BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]

/-- **The points of `GL(V) × 𝔾_m` are natural in the value algebra**: the image of a point along
`φ : A →ₐ[R] B` extends its automorphism, and its unit is the image of the unit. -/
theorem pointsMulEquiv_mapValue {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    (∀ x, (pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ p)).1
          (φ.toLinearMap.rTensor V x) =
        φ.toLinearMap.rTensor V ((pointsMulEquiv R V A p).1 x)) ∧
      (pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ p)).2 =
        Units.map (φ : A →* B) (pointsMulEquiv R V A p).2 := by
  have h := FreeModule.pointsMulEquiv_mapValue_rTensor φ (toConv (p.ofConv.comp
    ((inl R V).hom : FreeModule.coordinateHopfAlgebra R V →ₐ[R] coordinateHopfAlgebra R V)))
  have h' := MultiplicativeGroup.pointsMulEquiv_mapValue φ (toConv (p.ofConv.comp
    ((inr R V).hom : R[T;T⁻¹] →ₐ[R] coordinateHopfAlgebra R V)))
  rw [AlgHom.mapValue_apply, ofConv_toConv, ← AlgHom.comp_assoc] at h h'
  rw [pointsMulEquiv_fst, pointsMulEquiv_fst, pointsMulEquiv_snd, pointsMulEquiv_snd,
    AlgHom.mapValue_apply, ofConv_toConv]
  exact ⟨h, h'⟩

end Points

/-! ### Comparison with `GLₙ × 𝔾_m` -/

section IsoOfBasis

variable {n : ℕ} (b : Module.Basis (Fin n) R V)

/-- Points of `GL(V) × 𝔾_m` and of `GLₙ × 𝔾_m` with the same pair still have the same pair after
changing the value algebra. -/
private theorem pointsMulEquivOfBasis_mapValue_congr {A B : Type*} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A))
    (y : HopfAlgebra.points (R := R) (H := ConstantFormSimilitude.ambientHopfAlgebra R n)
      (CommAlgCat.of R A))
    (h : pointsMulEquiv R V A x = pointsMulEquivOfBasis b A y) :
    pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ x) =
      pointsMulEquivOfBasis b B (AlgHom.mapValue
        (H := ConstantFormSimilitude.ambientHopfAlgebra R n) φ y) :=
  eq_of_extends (pointsMulEquiv_mapValue φ x) (h ▸ pointsMulEquivOfBasis_mapValue b φ y)

/-- **`GL(V) × 𝔾_m` in a basis.** For every basis `b` of `V`, the coordinate Hopf algebra of
`GLₙ × 𝔾_m` is isomorphic to that of `GL(V) × 𝔾_m`. The isomorphism matches the points with the same
action on `A ⊗[R] V` and the same unit (`pointsMulEquivOfBasis_comp_isoOfBasis_hom`). -/
noncomputable def isoOfBasis :
    ConstantFormSimilitude.ambientHopfAlgebra R n ≅ coordinateHopfAlgebra R V :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ)
    (fun A ↦ pointsMulEquiv R V A) (fun A ↦ pointsMulEquivOfBasis b A)
    fun φ x y h ↦ pointsMulEquivOfBasis_mapValue_congr b φ.hom x y h

/-- **The comparison with `GLₙ × 𝔾_m` preserves the action on `A ⊗[R] V` and the unit.** -/
@[simp]
theorem pointsMulEquivOfBasis_comp_isoOfBasis_hom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    pointsMulEquivOfBasis b A (toConv (p.ofConv.comp ((isoOfBasis b).hom.hom :
        ConstantFormSimilitude.ambientHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R V))) =
      pointsMulEquiv R V A p := by
  unfold isoOfBasis
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (fun φ x y h ↦ pointsMulEquivOfBasis_mapValue_congr b φ.hom x y h) (CommAlgCat.of R A) p
    (pointsMulEquiv R V A) (pointsMulEquivOfBasis b A)
    fun y hy ↦ pointsMulEquivOfBasis_mapValue_congr b p.ofConv _ y hy

end IsoOfBasis

/-! ### Transport along linear equivalences -/

section Congr

variable (e : V ≃ₗ[R] V')

/-- The points of `GL(V) × 𝔾_m`, with the automorphism conjugated by `e`. -/
private noncomputable def congrPointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A) ≃*
      ((A ⊗[R] V') ≃ₗ[A] (A ⊗[R] V')) × Aˣ :=
  (pointsMulEquiv R V A).trans
    ((LinearEquiv.autCongr (e.baseChange R A V V')).prodCongr (.refl Aˣ))

omit [Module.Free R V'] [Module.Finite R V'] in
private theorem congrPointsMulEquiv_apply (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    congrPointsMulEquiv e A p =
      (LinearEquiv.autCongr (e.baseChange R A V V') (pointsMulEquiv R V A p).1,
        (pointsMulEquiv R V A p).2) := by
  rw [congrPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.prodCongr_apply, MulEquiv.refl_apply]

/-- Points of `GL(V') × 𝔾_m` and of `GL(V) × 𝔾_m` whose pairs correspond under conjugation by `e`
still have this property after changing the value algebra. -/
private theorem pointsMulEquiv_mapValue_congr {A B : Type*} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V') (CommAlgCat.of R A))
    (y : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A))
    (h : pointsMulEquiv R V' A x = congrPointsMulEquiv e A y) :
    pointsMulEquiv R V' B (AlgHom.mapValue (H := coordinateHopfAlgebra R V') φ x) =
      congrPointsMulEquiv e B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ y) := by
  rw [congrPointsMulEquiv_apply] at h ⊢
  refine eq_of_extends (pointsMulEquiv_mapValue φ x) ?_
  rw [h]
  exact ⟨LinearEquiv.autCongr_baseChange_apply_rTensor e (pointsMulEquiv_mapValue φ y).1,
    (pointsMulEquiv_mapValue φ y).2⟩

/-- **Transport of `GL(V) × 𝔾_m` along a linear equivalence** `V ≃ V'`, on coordinate Hopf algebras.
On points it is conjugation on the first component and the identity on the unit
(`pointsMulEquiv_comp_congr_hom`). -/
noncomputable def congr : coordinateHopfAlgebra R V ≅ coordinateHopfAlgebra R V' :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ ((A ⊗[R] V') ≃ₗ[A] (A ⊗[R] V')) × Aˣ)
    (fun A ↦ pointsMulEquiv R V' A) (fun A ↦ congrPointsMulEquiv e A)
    fun φ x y h ↦ pointsMulEquiv_mapValue_congr e φ.hom x y h

/-- **Transport along a linear equivalence is conjugation on points**: a point `(g, c)` of
`GL(V') × 𝔾_m` is `(e g₀ e⁻¹, c₀)` for the point `(g₀, c₀)` of `GL(V) × 𝔾_m` that it induces. -/
@[simp]
theorem pointsMulEquiv_comp_congr_hom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V') (CommAlgCat.of R A)) :
    (LinearEquiv.autCongr (e.baseChange R A V V') (pointsMulEquiv R V A
        (toConv (p.ofConv.comp ((congr e).hom.hom :
          coordinateHopfAlgebra R V →ₐ[R] coordinateHopfAlgebra R V')))).1,
      (pointsMulEquiv R V A (toConv (p.ofConv.comp ((congr e).hom.hom :
        coordinateHopfAlgebra R V →ₐ[R] coordinateHopfAlgebra R V')))).2) =
      pointsMulEquiv R V' A p := by
  rw [← congrPointsMulEquiv_apply]
  unfold congr
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (fun φ x y h ↦ pointsMulEquiv_mapValue_congr e φ.hom x y h) (CommAlgCat.of R A) p
    (pointsMulEquiv R V' A) (congrPointsMulEquiv e A)
    fun y hy ↦ pointsMulEquiv_mapValue_congr e p.ofConv _ y hy

end Congr

/-! ### Base change -/

section BaseChange

section Points

variable {K : Type t} [CommRing K] [Algebra R K]

variable (R V K) in
/-- **The points of the base change of `GL(V) × 𝔾_m`** along `R → K`, over a `K`-algebra `A`: the
points of `GL(V) × 𝔾_m` over `A`, with the automorphism read on `A ⊗[K] (K ⊗[R] V)` through the
canonical equivalence with `A ⊗[R] V`. -/
noncomputable def baseChangePointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] [Algebra K A]
    [IsScalarTower R K A] :
    HopfAlgebra.points (R := K)
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A) ≃*
      ((A ⊗[K] (K ⊗[R] V)) ≃ₗ[A] (A ⊗[K] (K ⊗[R] V))) × Aˣ :=
  (AlgHom.baseChangePointsMulEquiv (k := R) (K := K) (A := coordinateHopfAlgebra R V)
      (R := A)).symm.trans <|
    (pointsMulEquiv R V A).trans
      ((LinearEquiv.autCongr (AlgebraTensorModule.cancelBaseChange R K A A V).symm).prodCongr
        (.refl Aˣ))

variable {A : Type w} [CommRing A] [Algebra R A] [Algebra K A] [IsScalarTower R K A]

/-- The automorphism of a point of the base change of `GL(V) × 𝔾_m` is that of its restriction to
`GL(V) × 𝔾_m`, conjugated by the canonical equivalence. -/
theorem baseChangePointsMulEquiv_fst
    (p : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A)) :
    (baseChangePointsMulEquiv R V K A p).1 =
      LinearEquiv.autCongr (AlgebraTensorModule.cancelBaseChange R K A A V).symm
        (pointsMulEquiv R V A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
          (A := coordinateHopfAlgebra R V) (R := A)).symm p)).1 := by
  rw [baseChangePointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.prodCongr_apply]

/-- The unit of a point of the base change of `GL(V) × 𝔾_m` is that of its restriction to
`GL(V) × 𝔾_m`. -/
theorem baseChangePointsMulEquiv_snd
    (p : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A)) :
    (baseChangePointsMulEquiv R V K A p).2 =
      (pointsMulEquiv R V A ((AlgHom.baseChangePointsMulEquiv (k := R) (K := K)
        (A := coordinateHopfAlgebra R V) (R := A)).symm p)).2 := by
  rw [baseChangePointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.prodCongr_apply, MulEquiv.refl_apply]

/-- **The points of the base change of `GL(V) × 𝔾_m` are natural in the value algebra.** -/
theorem baseChangePointsMulEquiv_mapValue {B : Type*} [CommRing B] [Algebra R B]
    [Algebra K B] [IsScalarTower R K B] (φ : A →ₐ[K] B)
    (p : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) (CommAlgCat.of K A)) :
    (∀ x, (baseChangePointsMulEquiv R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ p)).1
          (φ.toLinearMap.rTensor (K ⊗[R] V) x) =
        φ.toLinearMap.rTensor (K ⊗[R] V) ((baseChangePointsMulEquiv R V K A p).1 x)) ∧
      (baseChangePointsMulEquiv R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ p)).2 =
        Units.map (φ : A →* B) (baseChangePointsMulEquiv R V K A p).2 := by
  rw [baseChangePointsMulEquiv_fst, baseChangePointsMulEquiv_fst, baseChangePointsMulEquiv_snd,
    baseChangePointsMulEquiv_snd, AlgHom.baseChangePointsMulEquiv_symm_mapValue]
  have h := pointsMulEquiv_mapValue (φ.restrictScalars R) ((AlgHom.baseChangePointsMulEquiv
    (k := R) (K := K) (A := coordinateHopfAlgebra R V) (R := A)).symm p)
  exact ⟨LinearEquiv.autCongr_cancelBaseChange_symm_apply_rTensor h.1, h.2⟩

end Points

variable (R V) (K : Type max u t) [CommRing K] [Algebra R K]

/-- The points of the base change of `GL(V) × 𝔾_m` over a `K`-algebra given as an object of
`CommAlgCat K`, with its scalars restricted to `R`. -/
private noncomputable def baseChangePointsMulEquivOf (A : CommAlgCat.{w} K) :
    HopfAlgebra.points (R := K)
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) A ≃*
      ((A ⊗[K] (K ⊗[R] V)) ≃ₗ[A] (A ⊗[K] (K ⊗[R] V))) × Aˣ :=
  letI : Algebra R A := Algebra.compHom A (algebraMap R K)
  letI : IsScalarTower R K A := .of_algebraMap_eq' rfl
  baseChangePointsMulEquiv R V K A

/-- Points of `GL(K ⊗[R] V) × 𝔾_m` and of the base change of `GL(V) × 𝔾_m` with the same pair still
have the same pair after changing the value algebra. -/
private theorem baseChangePointsMulEquivOf_mapValue_congr {A : CommAlgCat.{w} K} {B : Type*}
    [CommRing B] [Algebra R B] [Algebra K B] [IsScalarTower R K B] (φ : A →ₐ[K] B)
    (x : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K (K ⊗[R] V)) A)
    (y : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) A)
    (h : pointsMulEquiv K (K ⊗[R] V) A x = baseChangePointsMulEquivOf R V K A y) :
    pointsMulEquiv K (K ⊗[R] V) B
        (AlgHom.mapValue (H := coordinateHopfAlgebra K (K ⊗[R] V)) φ x) =
      baseChangePointsMulEquiv R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ y) :=
  letI : Algebra R A := Algebra.compHom A (algebraMap R K)
  letI : IsScalarTower R K A := .of_algebraMap_eq' rfl
  eq_of_extends (pointsMulEquiv_mapValue φ x) (h ▸ baseChangePointsMulEquiv_mapValue φ y)

/-- The version of `baseChangePointsMulEquivOf_mapValue_congr` for morphisms in `CommAlgCat K`. -/
private theorem baseChangePointsMulEquivOf_naturality {A B : CommAlgCat.{w} K} (φ : A ⟶ B)
    (x : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K (K ⊗[R] V)) A)
    (y : HopfAlgebra.points (R := K)
      (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) A)
    (h : pointsMulEquiv K (K ⊗[R] V) A x = baseChangePointsMulEquivOf R V K A y) :
    pointsMulEquiv K (K ⊗[R] V) B
        (AlgHom.mapValue (H := coordinateHopfAlgebra K (K ⊗[R] V)) φ.hom x) =
      baseChangePointsMulEquivOf R V K B (AlgHom.mapValue
        (H := CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V)) φ.hom y) :=
  letI : Algebra R B := Algebra.compHom B (algebraMap R K)
  letI : IsScalarTower R K B := .of_algebraMap_eq' rfl
  baseChangePointsMulEquivOf_mapValue_congr R V K φ.hom x y h

/-- **Base change of `GL(V) × 𝔾_m`**: the scalar extension along `R → K` of the coordinate Hopf
algebra of `GL(V) × 𝔾_m` is that of `GL(K ⊗[R] V) × 𝔾_m`. The isomorphism matches the points with
the same action and the same unit (`baseChangePointsMulEquiv_comp_baseChangeIso_hom`). -/
noncomputable def baseChangeIso :
    CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V) ≅
      coordinateHopfAlgebra K (K ⊗[R] V) :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ ((A ⊗[K] (K ⊗[R] V)) ≃ₗ[A] (A ⊗[K] (K ⊗[R] V))) × Aˣ)
    (fun A ↦ pointsMulEquiv K (K ⊗[R] V) A) (baseChangePointsMulEquivOf R V K)
    (baseChangePointsMulEquivOf_naturality R V K)

/-- **The base-change isomorphism preserves the action on `A ⊗[K] (K ⊗[R] V)` and the unit.** -/
@[simp]
theorem baseChangePointsMulEquiv_comp_baseChangeIso_hom (A : Type w) [CommRing A] [Algebra R A]
    [Algebra K A] [IsScalarTower R K A]
    (p : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra K (K ⊗[R] V))
      (CommAlgCat.of K A)) :
    baseChangePointsMulEquiv R V K A (toConv (p.ofConv.comp ((baseChangeIso R V K).hom.hom :
        CommHopfAlgCat.baseChange (K := K) (coordinateHopfAlgebra R V) →ₐ[K]
          coordinateHopfAlgebra K (K ⊗[R] V)))) =
      pointsMulEquiv K (K ⊗[R] V) A p := by
  unfold baseChangeIso
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (baseChangePointsMulEquivOf_naturality R V K) (CommAlgCat.of K A) p
    (pointsMulEquiv K (K ⊗[R] V) A) (baseChangePointsMulEquiv R V K A)
    fun y hy ↦ baseChangePointsMulEquivOf_mapValue_congr R V K
      (A := CommAlgCat.of K (coordinateHopfAlgebra K (K ⊗[R] V))) p.ofConv _ y hy

end BaseChange

section GroupSchemeBaseChange

variable (R V) (K : Type u) [CommRing K] [Algebra R K]

/-- **Base change of the group scheme `GL(V) × 𝔾_m`** along `R → K` is `GL(K ⊗[R] V) × 𝔾_m`. -/
noncomputable def groupSchemeBaseChangeIso :
    (Over.pullback (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj (groupScheme R V) ≅
      groupScheme K (K ⊗[R] V) :=
  AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra R V) ≪≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso (baseChangeIso.{u, v, u} R V K).symm.op

/-- The base-change isomorphism of group schemes is the comparison of spectra followed by the
spectrum of the base-change isomorphism of coordinate Hopf algebras. -/
theorem groupSchemeBaseChangeIso_def :
    groupSchemeBaseChangeIso R V K =
      AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (coordinateHopfAlgebra R V) ≪≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of K)).mapIso
          (baseChangeIso.{u, v, u} R V K).symm.op :=
  (rfl)

end GroupSchemeBaseChange

end TauCeti.GeneralLinear.FreeModule.ProdGm
