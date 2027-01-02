/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.ActionTwist
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.AbsoluteRootData
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.GraphAutomorphism
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Twist
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Adjoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RootGroups
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Twist
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The quasi-split unitary group

Let `k` be a perfect field and `ε` a continuous homomorphism from the absolute Galois group of `k`
to `{1, -1}`. If `ε` is not trivial, then it is the quadratic character of a separable quadratic
extension `E / k`. This file constructs the quasi-split unitary group `U` in `n + 1` variables of
`E / k` as the form of `GL_{n+1}` on which the Galois group acts through `ε` and the graph
automorphism `g ↦ Q (g⁻¹)ᵀ Q⁻¹`, where `Q` is the antidiagonal matrix with entries `1, -1, 1, …`
from the top row. If `ε` is trivial, then `U` is isomorphic to `GL_{n+1}`.

* The group `U(k)` consists of the matrices `g` over the algebraic closure which are fixed by all
  `σ` with `ε σ = 1`, so with coefficients in `E`, and which satisfy `g Q σ(g)ᵀ = Q` for all `σ`
  with `ε σ = -1`. This is the unitary group of the sesquilinear form with Gram matrix `Q`.
* The absolute root datum of `U` is that of `GL_{n+1}`, and `σ` acts on it through the opposition
  automorphism `(x_0, …, x_n) ↦ (-x_n, …, -x_0)` if `ε σ = -1`.
* `U` has a Borel subgroup over `k`.

The construction chooses a form with the given cocycle. Any two choices are isomorphic over `k`,
compatibly with the isomorphisms over the algebraic closure
(`TauCeti.GeneralLinear.exists_mapIso_eq_trans_symm_quasiSplitUnitaryIso`).

## Main definitions

* `TauCeti.GeneralLinear.quasiSplitUnitary`: the group, given by its coordinate Hopf algebra.
* `TauCeti.GeneralLinear.quasiSplitUnitaryIso`: the isomorphism with `GL_{n+1}` over the algebraic
  closure.
* `TauCeti.GeneralLinear.quasiSplitUnitaryAbsoluteRootData`: the absolute root datum.
* `TauCeti.GeneralLinear.quasiSplitUnitaryPointsMulEquiv` and
  `TauCeti.GeneralLinear.quasiSplitUnitaryRationalPointsHom`: the isomorphism of the points over the
  algebraic closure with matrices, and its restriction to `U(k)`.

## Main results

* `TauCeti.GeneralLinear.exists_mapIso_eq_trans_symm_quasiSplitUnitaryIso`: uniqueness of the group.
* `TauCeti.GeneralLinear.exists_mapIso_eq_quasiSplitUnitaryIso_one`: for trivial `ε` the group is
  `GL_{n+1}`.
* `TauCeti.GeneralLinear.galoisAction_quasiSplitUnitaryAbsoluteRootData`: the Galois action on the
  based root datum, and
  `TauCeti.GeneralLinear.galoisAction_quasiSplitUnitaryAbsoluteRootData_smul_apply`, its formula on
  weights.
* `TauCeti.GeneralLinear.exists_isBorel_quasiSplitUnitary`: the group is quasi-split.
* `TauCeti.GeneralLinear.mem_range_quasiSplitUnitaryRationalPointsHom_iff_mul_transpose_eq`: the
  equations of `U(k)`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Examples 7.1.5 and 7.1.10.
* A. Borel, *Automorphic L-functions*, §§1–2.
-/

public section

noncomputable section

open CategoryTheory RootPairing TauCeti.CommHopfAlgCat

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k] [PerfectField k] (n : ℕ)
  (ε : Field.absoluteGaloisGroup k →ₜ* ℤˣ)

private theorem exists_formCocycle_eq_typeAGraphAction :
    ∃ (H₁ : FiniteTypeCommHopfAlgCat.{u, u} k)
      (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁.obj ≅
        CommHopfAlgCat.baseChange (K := AlgebraicClosure k) (coordinateHopfAlgebra k (n + 1))),
      ∀ σ, e.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
        baseChangeAction (AlgebraicClosure k)
          ((typeAGraphAction k n).comp (ε : Field.absoluteGaloisGroup k →* ℤˣ)) σ :=
  FiniteTypeCommHopfAlgCat.exists_formCocycle_eq_baseChangeAction
    (H := .of k (coordinateHopfAlgebra k (n + 1))) _ <|
      MonoidHom.isOpen_ker_comp_left ((isOpen_discrete ({1} : Set ℤˣ)).preimage ε.continuous) _

/-- **The quasi-split unitary group** in `n + 1` variables for the sign `ε` of the absolute Galois
group: the form of `GL_{n+1}` whose cocycle is the action through `ε` and the graph automorphism. It
is given by its coordinate Hopf algebra. -/
def quasiSplitUnitary : FiniteTypeCommHopfAlgCat.{u, u} k :=
  (exists_formCocycle_eq_typeAGraphAction k n ε).choose

/-- The isomorphism of the quasi-split unitary group with `GL_{n+1}` over the algebraic closure, in
coordinates: from the coordinate algebra of the unitary group to that of `GL_{n+1}`. -/
def quasiSplitUnitaryIso :
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) (quasiSplitUnitary k n ε).obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) (coordinateHopfAlgebra k (n + 1)) :=
  (exists_formCocycle_eq_typeAGraphAction k n ε).choose_spec.choose

/-- **The cocycle of the quasi-split unitary group** is the action of the Galois group on `GL_{n+1}`
through `ε` and the graph automorphism. -/
theorem formCocycle_quasiSplitUnitaryIso (σ : Field.absoluteGaloisGroup k) :
    (quasiSplitUnitaryIso k n ε).formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
      baseChangeAction (AlgebraicClosure k)
        ((typeAGraphAction k n).comp (ε : Field.absoluteGaloisGroup k →* ℤˣ)) σ :=
  (exists_formCocycle_eq_typeAGraphAction k n ε).choose_spec.choose_spec σ

variable {k n ε} in
/-- **Uniqueness of the quasi-split unitary group**: every form of `GL_{n+1}` whose cocycle is the
action through `ε` and the graph automorphism is isomorphic to it over `k`, compatibly with the
isomorphisms with `GL_{n+1}` over the algebraic closure. -/
theorem exists_mapIso_eq_trans_symm_quasiSplitUnitaryIso {H₁ : _root_.CommHopfAlgCat.{u} k}
    {f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H₁ ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) (coordinateHopfAlgebra k (n + 1))}
    (hf : ∀ σ, f.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) =
      baseChangeAction (AlgebraicClosure k)
        ((typeAGraphAction k n).comp (ε : Field.absoluteGaloisGroup k →* ℤˣ)) σ) :
    ∃ i : H₁ ≅ (quasiSplitUnitary k n ε).obj,
      (baseChangeFunctor (K := AlgebraicClosure k)).mapIso i =
        f ≪≫ (quasiSplitUnitaryIso k n ε).symm := by
  refine Iso.exists_mapIso_eq_of_formCocycle_eq (NonabelianH1.Cocycle.ext fun σ ↦ ?_)
  obtain ⟨σ, rfl⟩ := (Field.absoluteGaloisGroup.toAlgEquiv (k := k)).surjective σ
  rw [hf, formCocycle_quasiSplitUnitaryIso]

/-- **For the trivial sign, the quasi-split unitary group is `GL_{n+1}`**: the isomorphism over the
algebraic closure is the base change of an isomorphism over `k`. -/
theorem exists_mapIso_eq_quasiSplitUnitaryIso_one :
    ∃ i : (quasiSplitUnitary k n 1).obj ≅ coordinateHopfAlgebra k (n + 1),
      (baseChangeFunctor (K := AlgebraicClosure k)).mapIso i = quasiSplitUnitaryIso k n 1 := by
  obtain ⟨i, hi⟩ := exists_mapIso_eq_trans_symm_quasiSplitUnitaryIso (k := k) (n := n) (ε := 1)
    (f := Iso.refl _) fun σ ↦ by
      rw [Iso.formCocycle_refl, NonabelianH1.Cocycle.one_apply,
        baseChangeAction_eq_one _ (by simp)]
  refine ⟨i.symm, ?_⟩
  rw [Functor.mapIso_symm, hi, Iso.refl_trans, Iso.symm_symm_eq]

/-- The cocycle of the quasi-split unitary group maps the diagonal torus into itself. -/
theorem formCocycle_hom_mem_baseChangeHopfIdeal_splitMaximalTorus
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    ∀ x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        (splitMaximalTorus k (n + 1)).definingIdeal,
      ((quasiSplitUnitaryIso k n ε).formCocycle σ).asIso.hom.hom x ∈
        CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
          (splitMaximalTorus k (n + 1)).definingIdeal :=
  (splitMaximalTorus k (n + 1)).formCocycle_hom_mem_baseChangeHopfIdeal
    (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
    (quasiSplitUnitaryIso k n ε) _ _ (formCocycle_quasiSplitUnitaryIso k n ε)
    (fun σ ↦ splitMaximalTorus_coordinateMap_comp_typeAGraphAction k n (ε σ)) σ

/-- **The absolute root datum of the quasi-split unitary group**, for the torus which comes from the
diagonal torus of `GL_{n+1}`, with the standard base. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
def quasiSplitUnitaryAbsoluteRootData :
    AbsoluteRootData (quasiSplitUnitary k n ε) (DiagonalRootIndex.{u} (n + 1))
      (ULift.{u} (Fin (n + 1)) →₀ ℤ) (ULift.{u} (Fin (n + 1)) → ℤ) :=
  .ofTwist (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1)))
    (absoluteRootData k n).reductive
    (splitMaximalTorus k (n + 1)) (diagonalRootDatum (n + 1)) (diagonalRootBase n)
    (by
      rw [splitMaximalTorus_coordinateMap]
      exact range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights)
    (by exact fun p _ ↦ (rootGroups k (n + 1)).exists_mem_weylGroup_reflection p)
    (quasiSplitUnitaryIso k n ε)
    (HopfIdeal.baseChangeHopfIdeal_twist _ _
      (formCocycle_hom_mem_baseChangeHopfIdeal_splitMaximalTorus k n ε))

/-- Over the algebraic closure, the torus of the absolute root datum corresponds to the diagonal
torus of `GL_{n+1}`. -/
theorem baseChangeHopfIdeal_torus_quasiSplitUnitaryAbsoluteRootData :
    CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        (quasiSplitUnitaryAbsoluteRootData k n ε).torus =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        (splitMaximalTorus k (n + 1)).definingIdeal).comapOfSurjective
          (quasiSplitUnitaryIso k n ε).hom.hom
            (ConcreteCategory.bijective_of_isIso (quasiSplitUnitaryIso k n ε).hom).2 := by
  rw [quasiSplitUnitaryAbsoluteRootData, AbsoluteRootData.torus_ofTwist]
  exact HopfIdeal.baseChangeHopfIdeal_twist ..

/-- The root datum of the quasi-split unitary group is the diagonal root datum of `GL_{n+1}`. -/
@[simp]
theorem rootDatum_quasiSplitUnitaryAbsoluteRootData :
    (quasiSplitUnitaryAbsoluteRootData k n ε).rootDatum = diagonalRootDatum (n + 1) :=
  AbsoluteRootData.rootDatum_ofTwist ..

/-- The base of the absolute root datum is the standard one. -/
@[simp]
theorem base_quasiSplitUnitaryAbsoluteRootData :
    (quasiSplitUnitaryAbsoluteRootData k n ε).base = diagonalRootBase n :=
  AbsoluteRootData.base_ofTwist ..

variable {k n ε} in
/-- **The characters of the torus of the quasi-split unitary group**: if a function `f` on the group
over the algebraic closure corresponds to a function on `GL_{n+1}` which restricts to the character
of `x` on the diagonal torus, then `f` restricts to the character of the weight `x`. -/
theorem baseChangeMap_mkQuotient_eq_val_characterEquiv_quasiSplitUnitaryAbsoluteRootData
    {x : ULift.{u} (Fin (n + 1)) →₀ ℤ}
    {f : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) (quasiSplitUnitary k n ε).obj}
    (hf : (baseChangeMap (CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k (n + 1))
        (splitMaximalTorus k (n + 1)).definingIdeal)).hom
      ((quasiSplitUnitaryIso k n ε).hom.hom f) =
        ((splitMaximalTorus k (n + 1)).characterEquiv
          (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (n + 1))) x).toMul.val) :
    (baseChangeMap (CommHopfAlgCat.mkQuotient (quasiSplitUnitary k n ε).obj
        (quasiSplitUnitaryAbsoluteRootData k n ε).torus)).hom f =
      ((quasiSplitUnitaryAbsoluteRootData k n ε).characterEquiv x).toMul.val :=
  AbsoluteRootData.baseChangeMap_mkQuotient_eq_val_characterEquiv_ofTwist (hf := hf) ..

/-- **The canonical comparison with the absolute root datum of `GL_{n+1}`**, through the isomorphism
over the algebraic closure, is the identity of the diagonal root datum. -/
@[simp]
theorem comparison_quasiSplitUnitaryAbsoluteRootData :
    (absoluteRootData k n).comparison (quasiSplitUnitaryAbsoluteRootData k n ε)
      (quasiSplitUnitaryIso k n ε) = RootPairing.Equiv.id (diagonalRootDatum (n + 1)) :=
  AbsoluteRootData.comparison_ofTwist ..

/-- The absolute Galois group acts on the characters of the torus through `ε` and the opposition
automorphism. -/
@[simp]
theorem torusGaloisAction_quasiSplitUnitaryAbsoluteRootData :
    (quasiSplitUnitaryAbsoluteRootData k n ε).torusGaloisAction =
      (diagonalRootBase.{u} n).basedAut.subtype.comp
        ((diagonalRootBase.{u} n).oppositionAction.comp (ε : Field.absoluteGaloisGroup k →* ℤˣ)) :=
  AbsoluteRootData.torusGaloisAction_ofTwist (he := formCocycle_quasiSplitUnitaryIso k n ε)
    (hρ := fun σ ↦ splitMaximalTorus_coordinateMap_comp_typeAGraphAction k n (ε σ)) ..

/-- **The absolute Galois group acts on the based root datum of the quasi-split unitary group**
through `ε` and the opposition automorphism. -/
@[simp]
theorem galoisAction_quasiSplitUnitaryAbsoluteRootData :
    (quasiSplitUnitaryAbsoluteRootData k n ε).galoisAction =
      (diagonalRootBase.{u} n).basedAut.subtype.comp
        ((diagonalRootBase.{u} n).oppositionAction.comp (ε : Field.absoluteGaloisGroup k →* ℤˣ)) :=
  AbsoluteRootData.galoisAction_ofTwist (he := formCocycle_quasiSplitUnitaryIso k n ε)
    (hρ := fun σ ↦ splitMaximalTorus_coordinateMap_comp_typeAGraphAction k n (ε σ))
    (hφ := fun _ ↦ Subtype.property _) ..

variable {k n ε} in
/-- **The Galois action on the weights of the quasi-split unitary group**: if `ε σ = -1`, then `σ`
acts by `(x_0, …, x_n) ↦ (-x_n, …, -x_0)`. -/
theorem galoisAction_quasiSplitUnitaryAbsoluteRootData_smul_apply {σ : Field.absoluteGaloisGroup k}
    (hσ : ε σ = -1) (x : ULift.{u} (Fin (n + 1)) →₀ ℤ) (a : ULift.{u} (Fin (n + 1))) :
    ((quasiSplitUnitaryAbsoluteRootData k n ε).galoisAction σ • x) a = -x ⟨a.down.rev⟩ := by
  have h : (diagonalRootBase.{u} n).basedAut.subtype
      ((diagonalRootBase.{u} n).oppositionAction (ε σ)) =
        oppositionAut (diagonalRootDatum (n + 1)) (diagonalRootBase n) := by
    rw [hσ, Base.oppositionAction_neg_one, Subgroup.subtype_apply]
  rw [(DFunLike.congr_fun (galoisAction_quasiSplitUnitaryAbsoluteRootData k n ε) σ).trans h]
  -- The action on `x` is that of the automorphisms of the root datum of the unitary group, which is
  -- the diagonal root datum by definition.
  exact oppositionAut_smul_apply x a

/-- The Galois action on the based root datum of the quasi-split unitary group, with values in the
based automorphisms, is the action through `ε` and the opposition automorphism. -/
@[simp]
theorem basedGaloisAction_quasiSplitUnitaryAbsoluteRootData :
    (quasiSplitUnitaryAbsoluteRootData k n ε).basedGaloisAction =
      (diagonalRootBase.{u} n).oppositionAction.comp (ε : Field.absoluteGaloisGroup k →* ℤˣ) :=
  MonoidHom.ext fun σ ↦ Subtype.ext <|
    (AbsoluteRootData.coe_basedGaloisAction_apply _ σ).trans <|
      DFunLike.congr_fun (galoisAction_quasiSplitUnitaryAbsoluteRootData k n ε) σ

/-- **The quasi-split unitary group has a Borel subgroup over `k`.** -/
theorem exists_isBorel_quasiSplitUnitary :
    ∃ B : HopfIdeal k (quasiSplitUnitary k n ε).obj, B.IsBorel k (quasiSplitUnitary k n ε).obj :=
  let L := unitaryPinnedAction k n (ε : Field.absoluteGaloisGroup k →* ℤˣ)
  (L.isPinnedTwist (e := quasiSplitUnitaryIso k n ε) fun σ ↦
    ⟨Field.absoluteGaloisGroup.toAlgEquiv.symm σ, by
      rw [unitaryPinnedAction_coordinate, ← formCocycle_quasiSplitUnitaryIso,
        MulEquiv.apply_symm_apply]⟩).exists_isBorel.imp fun _ ↦ And.left

/-- The points of the quasi-split unitary group over the algebraic closure are the invertible
matrices of size `n + 1`. -/
def quasiSplitUnitaryPointsMulEquiv :
    GaloisPoints k (quasiSplitUnitary k n ε).obj (AlgebraicClosure k) ≃*
      Matrix.GeneralLinearGroup (Fin (n + 1)) (AlgebraicClosure k) :=
  (GaloisPoints.mapOverEquiv (quasiSplitUnitaryIso k n ε).symm).trans <|
    (GaloisPoints.equiv k (coordinateHopfAlgebra k (n + 1)) (AlgebraicClosure k)).symm.trans
      (pointsMulEquiv (n + 1))

/-- The matrix of a point is the matrix of its image in `GL_{n+1}` under the isomorphism over the
algebraic closure. -/
theorem quasiSplitUnitaryPointsMulEquiv_apply
    (x : GaloisPoints k (quasiSplitUnitary k n ε).obj (AlgebraicClosure k)) :
    quasiSplitUnitaryPointsMulEquiv k n ε x =
      pointsMulEquiv (n + 1) ((GaloisPoints.equiv k (coordinateHopfAlgebra k (n + 1))
        (AlgebraicClosure k)).symm
          (GaloisPoints.mapOver (quasiSplitUnitaryIso k n ε).inv x)) := by
  rw [quasiSplitUnitaryPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    GaloisPoints.mapOverEquiv_apply, Iso.symm_hom]

omit [PerfectField k] in
/-- The twisted Galois action on the points of `GL_{n+1}` over the algebraic closure, in terms of
matrices. -/
private theorem pointsMulEquiv_pointsAction_equiv_symm_smul (σ : Field.absoluteGaloisGroup k)
    (y : GaloisPoints k (coordinateHopfAlgebra k (n + 1)) (AlgebraicClosure k)) :
    pointsMulEquiv (n + 1)
        (pointsAction ((typeAGraphAction k n).comp (ε : Field.absoluteGaloisGroup k →* ℤˣ))
          (AlgebraicClosure k) σ ((GaloisPoints.equiv k (coordinateHopfAlgebra k (n + 1))
            (AlgebraicClosure k)).symm (Field.absoluteGaloisGroup.toAlgEquiv σ • y))) =
      typeAGraphMulAut n (AlgebraicClosure k) (ε σ)
        (Matrix.GeneralLinearGroup.map
          (Field.absoluteGaloisGroup.toAlgEquiv σ : AlgebraicClosure k →+* AlgebraicClosure k)
          (pointsMulEquiv (n + 1) ((GaloisPoints.equiv k (coordinateHopfAlgebra k (n + 1))
            (AlgebraicClosure k)).symm y))) := by
  rw [pointsMulEquiv_pointsAction_typeAGraphAction_comp, GaloisPoints.equiv_symm_smul]
  exact congrArg _ (pointsMulEquiv_mapValue (n + 1) _ _)

/-- **The Galois action on the points of the quasi-split unitary group**: `σ` acts on a matrix
through its coefficients, followed by the graph automorphism if `ε σ = -1`. -/
theorem quasiSplitUnitaryPointsMulEquiv_smul (σ : Field.absoluteGaloisGroup k)
    (x : GaloisPoints k (quasiSplitUnitary k n ε).obj (AlgebraicClosure k)) :
    quasiSplitUnitaryPointsMulEquiv k n ε (Field.absoluteGaloisGroup.toAlgEquiv σ • x) =
      typeAGraphMulAut n (AlgebraicClosure k) (ε σ)
        (Matrix.GeneralLinearGroup.map
          (Field.absoluteGaloisGroup.toAlgEquiv σ : AlgebraicClosure k →+* AlgebraicClosure k)
          (quasiSplitUnitaryPointsMulEquiv k n ε x)) := by
  rw [quasiSplitUnitaryPointsMulEquiv_apply, quasiSplitUnitaryPointsMulEquiv_apply,
    GaloisPoints.equiv_symm_mapOver_inv_smul (formCocycle_quasiSplitUnitaryIso k n ε σ),
    pointsMulEquiv_pointsAction_equiv_symm_smul]

/-- The homomorphism from the rational points `U(k)` of the quasi-split unitary group to the
invertible matrices over the algebraic closure. -/
def quasiSplitUnitaryRationalPointsHom :
    WithConv ((quasiSplitUnitary k n ε).obj →ₐ[k] k) →*
      Matrix.GeneralLinearGroup (Fin (n + 1)) (AlgebraicClosure k) :=
  (quasiSplitUnitaryPointsMulEquiv k n ε).toMonoidHom.comp
    (GaloisPoints.ofRational k (quasiSplitUnitary k n ε).obj (AlgebraicClosure k))

/-- The matrix of a rational point is its matrix as a point over the algebraic closure. -/
@[simp]
theorem quasiSplitUnitaryRationalPointsHom_apply
    (x : WithConv ((quasiSplitUnitary k n ε).obj →ₐ[k] k)) :
    quasiSplitUnitaryRationalPointsHom k n ε x = quasiSplitUnitaryPointsMulEquiv k n ε
      (GaloisPoints.ofRational k (quasiSplitUnitary k n ε).obj (AlgebraicClosure k) x) :=
  (rfl)

/-- A rational point of the quasi-split unitary group is determined by its matrix. -/
theorem quasiSplitUnitaryRationalPointsHom_injective :
    Function.Injective (quasiSplitUnitaryRationalPointsHom k n ε) :=
  (quasiSplitUnitaryPointsMulEquiv k n ε).injective.comp
    (GaloisPoints.ofRational_injective k _ (AlgebraicClosure k))

variable {k n ε} in
/-- **The rational points of the quasi-split unitary group** are the matrices which are fixed by the
twisted Galois action. -/
theorem mem_range_quasiSplitUnitaryRationalPointsHom_iff
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) (AlgebraicClosure k)} :
    g ∈ (quasiSplitUnitaryRationalPointsHom k n ε).range ↔
      ∀ σ : Field.absoluteGaloisGroup k, typeAGraphMulAut n (AlgebraicClosure k) (ε σ)
        (Matrix.GeneralLinearGroup.map
          (Field.absoluteGaloisGroup.toAlgEquiv σ : AlgebraicClosure k →+* AlgebraicClosure k) g) =
            g := by
  let E := (GaloisPoints.equiv k (coordinateHopfAlgebra k (n + 1)) (AlgebraicClosure k)).symm.trans
    (pointsMulEquiv (n + 1))
  obtain ⟨y, rfl⟩ := E.surjective g
  have h : quasiSplitUnitaryRationalPointsHom k n ε = E.toMonoidHom.comp
      ((GaloisPoints.mapOver (quasiSplitUnitaryIso k n ε).inv).comp
        (GaloisPoints.ofRational k (quasiSplitUnitary k n ε).obj (AlgebraicClosure k))) :=
    MonoidHom.ext fun x ↦ (quasiSplitUnitaryRationalPointsHom_apply k n ε x).trans
      (quasiSplitUnitaryPointsMulEquiv_apply k n ε _)
  rw [h, MonoidHom.range_comp]
  refine (Subgroup.mem_map_iff_mem E.injective).trans <|
    (GaloisPoints.mem_range_mapOver_inv_comp_ofRational_iff
      (Field.absoluteGaloisGroup.toAlgEquiv (k := k)).surjective
        (formCocycle_quasiSplitUnitaryIso k n ε)).trans <| forall_congr' fun σ ↦ ?_
  rw [← (pointsMulEquiv (n + 1)).injective.eq_iff, pointsMulEquiv_pointsAction_equiv_symm_smul,
    MulEquiv.trans_apply]

variable {k n ε} in
/-- **The equations of the quasi-split unitary group**: its rational points are the matrices `g`
over the algebraic closure with `σ(g) = g` if `ε σ = 1`, and `g Q σ(g)ᵀ = Q` if `ε σ = -1`. -/
theorem mem_range_quasiSplitUnitaryRationalPointsHom_iff_mul_transpose_eq
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) (AlgebraicClosure k)} :
    g ∈ (quasiSplitUnitaryRationalPointsHom k n ε).range ↔
      ∀ σ : Field.absoluteGaloisGroup k,
        let gσ := Matrix.GeneralLinearGroup.map
          (Field.absoluteGaloisGroup.toAlgEquiv σ : AlgebraicClosure k →+* AlgebraicClosure k) g
        (ε σ = 1 → gσ = g) ∧ (ε σ = -1 →
          g.val * (typeAGraphConjugator n (AlgebraicClosure k)).val * gσ.val.transpose =
            (typeAGraphConjugator n (AlgebraicClosure k)).val) := by
  rw [mem_range_quasiSplitUnitaryRationalPointsHom_iff]
  refine forall_congr' fun σ ↦ ?_
  rcases Int.units_eq_one_or (ε σ) with h | h <;> simp [h]

end TauCeti.GeneralLinear
