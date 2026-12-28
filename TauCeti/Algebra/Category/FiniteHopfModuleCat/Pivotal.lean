/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.GroupLike
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Rigid
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.LeftDual

/-!
# Monoidal trivializations of the double dual of finite-dimensional Hopf modules

Let `H` be a Hopf algebra over a field `k` and let `g` be a unit of `H` implementing the square of
the antipode, `S²(a) = g a g⁻¹`. For every finite-dimensional `H`-module `M`, the map
`j_M : m ↦ (φ ↦ φ(g m))` is an isomorphism `M ≅ Mᘁᘁ` with the double right dual of
`instRightRigidCategory`, and these isomorphisms are natural in `M`. This is
`unitEvalNatIso g hg : 𝟭 _ ≅ doubleRightDualFunctor _`.

If `g` is moreover group-like, `Δg = g ⊗ g` and `ε(g) = 1`, then `j` is compatible with the tensor
and unit comparisons of the strong monoidal double right dual functor, so that it is a monoidal
natural isomorphism (`unitEvalNatIso_isMonoidal`). This is the datum of a pivotal structure on
finite-dimensional `H`-modules: Tau Ceti's `PivotalCategory` asks for exactly such a monoidal
natural isomorphism, for any rigid structure extending `instRightRigidCategory`. The bijectivity
of the antipode needed for left duals follows from the same hypothesis on `g`, by
`TauCeti.HopfAlgebra.antipode_bijective_of_antipode_antipode`, and `pivotalCategory` is the
resulting pivotal structure for the rigid structure `rigidCategory` whose left duals are the
inverse-antipode contragredients. For `U_q(sl₂)` the element `g = K⁻¹` satisfies both
hypotheses.

The comparison is described on elements, `(j_M m)(φ) = φ(g m)`
(`dualEquiv_unitEvalIso_hom_apply`), so that it can be computed against the element forms of
evaluation, transposition and the tensor product pairing from
`TauCeti.Algebra.Category.FiniteHopfModuleCat.RightRigid`.

## Main declarations

* `TauCeti.FiniteHopfModuleCat.unitEvalIso`: the isomorphism `M ≅ Mᘁᘁ`, `m ↦ (φ ↦ φ(g m))`.
* `TauCeti.FiniteHopfModuleCat.unitEvalNatIso`: these isomorphisms as a natural isomorphism
  `𝟭 _ ≅ doubleRightDualFunctor _`.
* `TauCeti.FiniteHopfModuleCat.unitEvalIso_unit_hom`,
  `TauCeti.FiniteHopfModuleCat.unitEvalIso_tensor_hom` and
  `TauCeti.FiniteHopfModuleCat.unitEvalNatIso_isMonoidal`: for group-like `g`, the natural
  isomorphism is monoidal.
* `TauCeti.FiniteHopfModuleCat.pivotalCategory`: for group-like `g`, the pivotal structure with
  pivotal isomorphism `unitEvalNatIso g hg`, and `pivotalIsoApp_pivotalCategory` for its
  components.
* `TauCeti.FiniteHopfModuleCat.unitLeftDualIsoDual`: the comparison between the
  inverse-antipode and antipode contragredients, `ψ ↦ (m ↦ ψ(g⁻¹ m))`.
* `TauCeti.FiniteHopfModuleCat.leftDualIsoRightDual_pivotalCategory`: for this pivotal structure,
  the canonical identification `leftDualIsoRightDual M : ᘁM ≅ Mᘁ` of the inverse-antipode and
  antipode contragredients is `unitLeftDualIsoDual`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter XIV, for duals and
  the double dual of modules over a Hopf algebra.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, Sections 2.10 and 4.7, for the pivotal structure on modules over a Hopf
  algebra given by a group-like element implementing `S²`.

The proofs of `unitEvalIso_unit_hom` and `unitEvalIso_tensor_hom` are modelled on Tau Ceti's
unit and tensor compatibility proofs for the Drinfeld isomorphism, `TauCeti.drinfeldIso_unit_hom`
and `TauCeti.braiding_hom_comp_braiding_hom_comp_drinfeldIso_tensor_hom` in
`TauCeti.CategoryTheory.Monoidal.Rigid.Drinfeld`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal

namespace TauCeti.FiniteHopfModuleCat

open BialgebraModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

variable (g : Hˣ) (hg : ∀ a : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k a) = g * a * ↑g⁻¹)

/-- If the unit `g` implements the square of the antipode, `m ↦ (φ ↦ φ(g m))` is an isomorphism
of a finite-dimensional module with its double right dual. -/
def unitEvalIso (M : FiniteHopfModuleCat k H) : M ≅ (Mᘁ)ᘁ :=
  (unitEvalEquiv k H M g hg).toFiniteHopfModuleCatIso

/-- The underlying map of the double dual comparison is the module-level comparison
`BialgebraModule.unitEvalEquiv`. -/
theorem unitEvalIso_hom_hom (M : FiniteHopfModuleCat k H) :
    (unitEvalIso g hg M).hom.hom.hom = (unitEvalEquiv k H M g hg).toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_hom_hom _

/-- The underlying map of the inverse double dual comparison is the inverse module-level
comparison. -/
theorem unitEvalIso_inv_hom (M : FiniteHopfModuleCat k H) :
    (unitEvalIso g hg M).inv.hom.hom = (unitEvalEquiv k H M g hg).symm.toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_inv_hom _

/-- The double dual comparison sends `m` to the functional `φ ↦ φ(g m)`. -/
@[simp]
theorem dualEquiv_unitEvalIso_hom_apply (M : FiniteHopfModuleCat k H) (m : M)
    (φ : (Mᘁ : FiniteHopfModuleCat k H)) :
    dualEquiv k H (Mᘁ : FiniteHopfModuleCat k H) ((unitEvalIso g hg M).hom.hom.hom m) φ =
      dualEquiv k H M φ ((g : H) • m) := by
  rw [unitEvalIso_hom_hom]
  exact dualEquiv_unitEvalEquiv_apply k H M g hg m φ

/-- The double dual comparison is natural: the double mate of `f` is its conjugate by the
comparison. -/
@[reassoc]
theorem unitEvalIso_hom_naturality {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    f ≫ (unitEvalIso g hg N).hom = (unitEvalIso g hg M).hom ≫ fᘁᘁ := by
  refine rightHom_ext (X := Nᘁ) ?_
  simp only [comp_whiskerRight, Category.assoc, rightAdjointMate_eq_rightMate (rightAdjointMate f),
    whiskerRight_rightMate_evaluation]
  ext m φ
  simp [f.hom.hom.map_smul]

/-- The double dual comparisons `m ↦ (φ ↦ φ(g m))` as a natural isomorphism from the identity
functor to the double right dual functor. -/
def unitEvalNatIso : 𝟭 (FiniteHopfModuleCat k H) ≅ doubleRightDualFunctor _ :=
  NatIso.ofComponents (unitEvalIso g hg) (unitEvalIso_hom_naturality g hg)

/-- The components of `unitEvalNatIso` are the double dual comparisons. -/
@[simp]
theorem unitEvalNatIso_hom_app (M : FiniteHopfModuleCat k H) :
    (unitEvalNatIso g hg).hom.app M = (unitEvalIso g hg M).hom :=
  (rfl)

/-- The inverse components of `unitEvalNatIso` are the inverse double dual comparisons. -/
@[simp]
theorem unitEvalNatIso_inv_app (M : FiniteHopfModuleCat k H) :
    (unitEvalNatIso g hg).inv.app M = (unitEvalIso g hg M).inv :=
  (rfl)

variable {g}

/-- For group-like `g`, the double dual comparison at the unit object is the unit comparison of
the double right dual functor. -/
theorem unitEvalIso_unit_hom (hg₁ : IsGroupLikeElem k (g : H)) :
    (unitEvalIso g hg (𝟙_ (FiniteHopfModuleCat k H))).hom =
      ε (doubleRightDualFunctor (FiniteHopfModuleCat k H)) := by
  refine Eq.trans ?_ (doubleRightDualFunctor_ε _).symm
  -- The right dual of the unit is the one chosen by the rigid structure.
  refine rightHom_ext
    (X := (RightRigidCategory.rightDual (𝟙_ (FiniteHopfModuleCat k H))).rightDual) ?_
  -- Both sides become maps `𝟙_ ⊗ (𝟙_)ᘁ ⟶ 𝟙_`; the right side is the left unitor followed by the
  -- identification `(𝟙_)ᘁ ≅ 𝟙_`.
  simp only [comp_whiskerRight, Category.assoc, whiskerRight_rightMate_evaluation]
  rw [rightDualIso_inv_whiskerRight_evaluation, ExactPairing.unit_evaluation, ← unitors_equal,
    leftUnitor_naturality]
  ext c ψ
  simp only [hom_hom_comp, LinearMap.comp_apply, whiskerRight_tmul, evaluation_tmul,
    dualEquiv_unitEvalIso_hom_apply, leftUnitor_hom_tmul]
  -- The identification `(𝟙_)ᘁ ≅ 𝟙_` evaluates a functional at the unit of `k`.
  have hu := whiskerRight_comp_tmul (rightDualIso_hom_whiskerRight_evaluation
      (RightRigidCategory.rightDual (𝟙_ (FiniteHopfModuleCat k H))).exact exactPairingUnit)
    ((trivialEquiv k H) c • ψ) ((trivialEquiv k H).symm 1)
  rw [ExactPairing.unit_evaluation, rightUnitor_hom_tmul, evaluation_tmul,
    LinearEquiv.apply_symm_apply, one_smul] at hu
  rw [hu]
  refine congrArg _ ?_
  -- `g` acts on the unit object by its counit, which is `1`.
  have hgc : (g : H) • c = (trivialEquiv k H) c • (trivialEquiv k H).symm 1 :=
    (trivialEquiv k H).injective <| by
      rw [trivialEquiv_smul, hg₁.counit_eq_one, one_mul, map_smul, LinearEquiv.apply_symm_apply,
        smul_eq_mul, mul_one]
  rw [hgc, map_smul]
  -- The scalar actions on `(𝟙_)ᘁ` and on the contragredient carrier agree definitionally.
  exact (LinearMap.congr_fun (map_smul (dualEquiv k H _) _ ψ) _).symm

/-- For group-like `g`, the double dual comparison of a tensor product is the tensor product of
the comparisons, followed by the tensor comparison of the double right dual functor. -/
theorem unitEvalIso_tensor_hom (hg₁ : IsGroupLikeElem k (g : H))
    (X Y : FiniteHopfModuleCat k H) :
    (unitEvalIso g hg (X ⊗ Y)).hom =
      ((unitEvalIso g hg X).hom ⊗ₘ (unitEvalIso g hg Y).hom) ≫
        μ (doubleRightDualFunctor _) X Y := by
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (doubleRightDualFunctor_μ _ X Y).symm)
  refine rightHom_ext (X := (X ⊗ Y)ᘁ) ?_
  -- Evaluate both sides against `(X ⊗ Y)ᘁ`. On the right, the comparison
  -- `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` moves to the front and the evaluation becomes that of the tensor product
  -- pairing of `(Yᘁ, Yᘁᘁ)` and `(Xᘁ, Xᘁᘁ)`.
  simp only [comp_whiskerRight, Category.assoc,
    rightAdjointMate_eq_rightMate (rightDualTensorIso X Y).hom, whiskerRight_rightMate_evaluation,
    rightDualTensorIso_inv_whiskerRight_evaluation]
  rw [← whisker_exchange_assoc]
  ext z ψ
  induction z using Tensor.inductionOn (R := k) (H := H) (M := X) (N := Y) with
  | hadd z z' hz hz' => rw [add_tmul, map_add, map_add, hz, hz']
  | htmul x y =>
    -- After the comparisons, the tensor product pairing of the double duals is the tensor product
    -- pairing of `(X, Xᘁ)` and `(Y, Yᘁ)` evaluated at `g x ⊗ g y`.
    have key (w : ↑((Yᘁ : FiniteHopfModuleCat k H) ⊗ (Xᘁ : FiniteHopfModuleCat k H))) :
        (ε_ ((Yᘁ : FiniteHopfModuleCat k H) ⊗ (Xᘁ : FiniteHopfModuleCat k H))
            (((Xᘁ : FiniteHopfModuleCat k H)ᘁ : FiniteHopfModuleCat k H) ⊗
              ((Yᘁ : FiniteHopfModuleCat k H)ᘁ : FiniteHopfModuleCat k H))).hom.hom
            (tmul k H (tmul k H ((unitEvalIso g hg X).hom.hom.hom x)
              ((unitEvalIso g hg Y).hom.hom.hom y)) w) =
          (ε_ (X ⊗ Y) ((Yᘁ : FiniteHopfModuleCat k H) ⊗ (Xᘁ : FiniteHopfModuleCat k H))).hom.hom
            (tmul k H w (tmul k H ((g : H) • x) ((g : H) • y) : ↑(X ⊗ Y))) := by
      induction w using Tensor.inductionOn (R := k) (H := H)
        (M := (Yᘁ : FiniteHopfModuleCat k H)) (N := (Xᘁ : FiniteHopfModuleCat k H)) with
      | hadd w w' hw hw' => rw [tmul_add, add_tmul, map_add, map_add, hw, hw']
      | htmul β α =>
        simp only [tensor_evaluation_tmul, dualEquiv_unitEvalIso_hom_apply, mul_comm]
    -- The comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` carries the tensor product pairing to the evaluation
    -- of `(X ⊗ Y, (X ⊗ Y)ᘁ)`.
    have hψ := whiskerRight_comp_tmul (rightDualTensorIso_hom_whiskerRight_evaluation X Y) ψ
      (tmul k H ((g : H) • x) ((g : H) • y))
    rw [evaluation_tmul] at hψ
    -- A group-like element acts diagonally on a tensor product.
    have hgxy : (g : H) • (tmul k H x y : ↑(X ⊗ Y)) = tmul k H ((g : H) • x) ((g : H) • y) :=
      (tensorEquiv k H X Y).injective <| by
        rw [tensorEquiv_smul_of_comul_eq_tmul hg₁.comul_eq_tmul_self]
        simp
    simp only [hom_hom_comp, LinearMap.comp_apply, whiskerRight_tmul, whiskerLeft_tmul,
      tensorHom_tmul, evaluation_tmul, dualEquiv_unitEvalIso_hom_apply, key, hψ, hgxy]

/-- For a group-like unit `g` implementing the square of the antipode, the double dual
comparisons `m ↦ (φ ↦ φ(g m))` form a monoidal natural isomorphism from the identity functor to
the double right dual functor. -/
theorem unitEvalNatIso_isMonoidal (hg₁ : IsGroupLikeElem k (g : H)) :
    NatTrans.IsMonoidal (unitEvalNatIso g hg).hom where
  -- The unit and tensor comparisons of the identity functor are identities.
  unit := (Category.id_comp _).trans (unitEvalIso_unit_hom hg hg₁)
  tensor X Y := (Category.id_comp _).trans (unitEvalIso_tensor_hom hg hg₁ X Y)

/-- For a group-like unit `g` implementing the square of the antipode, the double dual
comparisons `m ↦ (φ ↦ φ(g m))` form a pivotal structure on finite-dimensional `H`-modules. The
rigid structure is `rigidCategory`, whose left duals are the inverse-antipode contragredients;
the bijectivity of the antipode it needs is deduced from `hg`. This differs from
`pivotalCategoryOfRightRigid`, whose left duals are the right duals themselves. Not an instance,
since it depends on the choice of `g`. -/
@[instance_reducible]
def pivotalCategory (hg₁ : IsGroupLikeElem k (g : H)) :
    letI := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
    PivotalCategory (FiniteHopfModuleCat k H) :=
  letI := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
  { pivotalIso := unitEvalNatIso g hg
    pivotalIso_isMonoidal := unitEvalNatIso_isMonoidal hg hg₁ }

/-- The components of the pivotal structure `pivotalCategory` are the double dual
comparisons. -/
@[simp]
theorem pivotalIsoApp_pivotalCategory (hg₁ : IsGroupLikeElem k (g : H))
    (M : FiniteHopfModuleCat k H) :
    letI := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
    letI := pivotalCategory hg hg₁
    pivotalIsoApp M = unitEvalIso g hg M :=
  letI := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
  letI := pivotalCategory hg hg₁
  Iso.ext (pivotalIso_hom_app M).symm

/-! ### Left and right duals -/

section LeftDual


/-- The module-level comparison `unitLeftDualEquivDual` as an isomorphism from the
inverse-antipode contragredient to the contragredient of a finite-dimensional module. -/
def unitLeftDualIsoDual (M : FiniteHopfModuleCat k H) :
    leftDual (HopfAlgebra.antipode_bijective_of_antipode_antipode hg) M ≅ dual M :=
  (unitLeftDualEquivDual k H M (HopfAlgebra.antipode_bijective_of_antipode_antipode hg) g
    hg).toFiniteHopfModuleCatIso

/-- The underlying map of `unitLeftDualIsoDual` is `unitLeftDualEquivDual`. -/
theorem unitLeftDualIsoDual_hom_hom (M : FiniteHopfModuleCat k H) :
    (unitLeftDualIsoDual hg M).hom.hom.hom =
      (unitLeftDualEquivDual k H M (HopfAlgebra.antipode_bijective_of_antipode_antipode hg) g
        hg).toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_hom_hom _

/-- The underlying map of the inverse of `unitLeftDualIsoDual` is the inverse module-level
comparison. -/
theorem unitLeftDualIsoDual_inv_hom (M : FiniteHopfModuleCat k H) :
    (unitLeftDualIsoDual hg M).inv.hom.hom =
      (unitLeftDualEquivDual k H M (HopfAlgebra.antipode_bijective_of_antipode_antipode hg) g
        hg).symm.toLinearMap :=
  LinearEquiv.toFiniteHopfModuleCatIso_inv_hom _

/-- `unitLeftDualIsoDual` sends `ψ` to the functional `m ↦ ψ(g⁻¹ m)`. -/
@[simp]
theorem dualEquiv_unitLeftDualIsoDual_hom_apply (M : FiniteHopfModuleCat k H)
    (ψ : leftDual (HopfAlgebra.antipode_bijective_of_antipode_antipode hg) M) (m : M) :
    dualEquiv k H M ((unitLeftDualIsoDual hg M).hom.hom.hom ψ) m =
      leftDualEquiv k H M (HopfAlgebra.antipode_bijective_of_antipode_antipode hg) ψ
        ((↑g⁻¹ : H) • m) := by
  rw [unitLeftDualIsoDual_hom_hom]
  exact dualEquiv_unitLeftDualEquivDual_apply k H M _ g hg ψ m

/-- The inverse of `unitLeftDualIsoDual` sends `φ` to the functional `m ↦ φ(g m)`. -/
@[simp]
theorem leftDualEquiv_unitLeftDualIsoDual_inv_apply (M : FiniteHopfModuleCat k H)
    (φ : dual M) (m : M) :
    leftDualEquiv k H M (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
        ((unitLeftDualIsoDual hg M).inv.hom.hom φ) m =
      dualEquiv k H M φ ((g : H) • m) := by
  rw [unitLeftDualIsoDual_inv_hom]
  exact leftDualEquiv_unitLeftDualEquivDual_symm_apply k H M _ g hg φ m

/-- For the pivotal structure given by `g`, the canonical identification `ᘁM ≅ Mᘁ` of the two
duals is `unitLeftDualIsoDual`. -/
@[simp]
theorem leftDualIsoRightDual_pivotalCategory (hg₁ : IsGroupLikeElem k (g : H))
    (M : FiniteHopfModuleCat k H) :
    letI := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
    letI := pivotalCategory hg hg₁
    leftDualIsoRightDual M = unitLeftDualIsoDual hg M := by
  let := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
  let := pivotalCategory hg hg₁
  ext : 1
  refine @leftDualHom_ext _ _ _ Mᘁ M (ᘁM) (pivotalExactPairing M) _ _ ?_
  rw [pivotalExactPairing_evaluation, whiskerLeft_leftDualIsoRightDual_hom_comp_evaluation]
  ext m ψ
  simp only [hom_hom_comp, LinearMap.comp_apply, whiskerLeft_tmul, whiskerRight_tmul,
    evaluation_tmul, pivotalIsoApp_pivotalCategory, dualEquiv_unitEvalIso_hom_apply,
    rigidCategory_evaluation]
  rw [leftDualEvaluation_tmul]
  exact congrArg (trivialEquiv k H).symm (by
    rw [dualEquiv_unitLeftDualIsoDual_hom_apply, smul_smul, Units.inv_mul, one_smul])

/-- The canonical pivotal comparison precomposes a functional with the action of the inverse
pivot. -/
-- Match evaluation before rewriting the isomorphism underneath the dependent coercions.
@[simp↓]
theorem dualEquiv_leftDualIsoRightDual_pivotalCategory_hom_apply
    (hg₁ : IsGroupLikeElem k (g : H)) (M : FiniteHopfModuleCat k H)
    (ψ : leftDual (HopfAlgebra.antipode_bijective_of_antipode_antipode hg) M) (m : M) :
    letI := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
    letI := pivotalCategory hg hg₁
    dualEquiv k H M ((leftDualIsoRightDual M).hom.hom.hom ψ) m =
      leftDualEquiv k H M (HopfAlgebra.antipode_bijective_of_antipode_antipode hg) ψ
        ((↑g⁻¹ : H) • m) := by
  rw [leftDualIsoRightDual_pivotalCategory, dualEquiv_unitLeftDualIsoDual_hom_apply]

/-- The inverse canonical pivotal comparison precomposes a functional with the action of the
pivot. -/
@[simp↓]
theorem leftDualEquiv_leftDualIsoRightDual_pivotalCategory_inv_apply
    (hg₁ : IsGroupLikeElem k (g : H)) (M : FiniteHopfModuleCat k H)
    (φ : dual M) (m : M) :
    letI := rigidCategory (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
    letI := pivotalCategory hg hg₁
    leftDualEquiv k H M (HopfAlgebra.antipode_bijective_of_antipode_antipode hg)
        ((leftDualIsoRightDual M).inv.hom.hom φ) m =
      dualEquiv k H M φ ((g : H) • m) := by
  rw [leftDualIsoRightDual_pivotalCategory, leftDualEquiv_unitLeftDualIsoDual_inv_apply]

end LeftDual

end TauCeti.FiniteHopfModuleCat
