/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge.Invariants
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# Adjoint Hodge components for the Deligne torus

A homomorphism from the Deligne torus to a real affine algebraic group acts on the group's
Lie algebra through the adjoint representation. We form the Hodge components of this action.
Conjugating the homomorphism transports each component by the adjoint action of the
conjugating point. The differential of a homomorphism of target groups maps components into
components, and onto them when it is surjective. The Lie bracket adds Hodge types.

The real points of the Deligne torus act on the real Lie algebra itself. The vectors they fix form
a Lie subalgebra, which centralizes the homomorphism, and its complexification is the component of
type `(0,0)`. Both the action and this subalgebra are compatible with conjugation and with
homomorphisms of target groups.

## Main declarations

* `TauCeti.DeligneTorus.adjointHodgeComponent`: the Hodge components of the adjoint action.
* `TauCeti.DeligneTorus.lie_mem_adjointHodgeComponent`: the bracket adds Hodge types.
* `TauCeti.DeligneTorus.adjointRealAction`: the action of the real points on the Lie algebra.
* `TauCeti.DeligneTorus.centralizerLieSubalgebra`: the subalgebra fixed by that action; its
  complexification is computed by `TauCeti.DeligneTorus.baseChange_centralizerLieSubalgebra`.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

variable {H : CommHopfAlgCat ℝ} [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ H)]

local notation "𝔤" => Module.Dual ℝ (Bialgebra.CotangentSpace ℝ H)

/-- The `(p,q)` component of the complexified Lie algebra of the group with coordinate algebra
`H`, for the adjoint representation restricted along the Deligne torus homomorphism
represented by `h`. -/
noncomputable def adjointHodgeComponent (h : H ⟶ CommHopfAlgCat.of ℝ S) (p q : ℤ) :
    Submodule ℂ (ℂ ⊗[ℝ] 𝔤) :=
  letI := Derivation.adjointComodule (R := ℝ) (H := H)
  letI := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  hodgeComponent 𝔤 p q

/-- The adjoint Hodge component is the Hodge component for the restricted adjoint comodule. -/
theorem adjointHodgeComponent_def (h : H ⟶ CommHopfAlgCat.of ℝ S) (p q : ℤ) :
    adjointHodgeComponent h p q =
      (letI := Derivation.adjointComodule (R := ℝ) (H := H)
       letI := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
       hodgeComponent 𝔤 p q) :=
  (rfl)

/-- Complex conjugation exchanges the two indices of an adjoint Hodge component. -/
@[simp]
theorem map_conj_adjointHodgeComponent (h : H ⟶ CommHopfAlgCat.of ℝ S) (p q : ℤ) :
    (adjointHodgeComponent h p q).map (Hodge.complexificationConjugation 𝔤).toEquiv.toLinearMap =
      adjointHodgeComponent h q p := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  rw [adjointHodgeComponent_def, adjointHodgeComponent_def]
  exact map_conj_hodgeComponent p q

/-- Membership in an adjoint Hodge component is the eigenvector equation at the universal
point of the complex split torus. -/
theorem mem_adjointHodgeComponent_iff (h : H ⟶ CommHopfAlgCat.of ℝ S)
    {p q : ℤ} {v : ℂ ⊗[ℝ] 𝔤} :
    v ∈ adjointHodgeComponent h p q ↔
      (Derivation.adjointActionHom _ (h.mapPointsFunctor.app
          (CommAlgCat.of ℝ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))) splittingPoint)).val
          (LinearMap.rTensor 𝔤
            (IsScalarTower.toAlgHom ℝ ℂ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))).toLinearMap v) =
        MonoidAlgebra.single (Multiplicative.ofAdd (-p, -q)) (1 : ℂ) •
          LinearMap.rTensor 𝔤
            (IsScalarTower.toAlgHom ℝ ℂ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))).toLinearMap
            v := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  unfold adjointHodgeComponent
  rw [mem_hodgeComponent_iff]
  let A := CommAlgCat.of ℝ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  rw [Derivation.adjointComodule_endOfPoint_corestrict_eq_adjointActionHom h.hom A]

/-- **The bracket adds adjoint Hodge types**: the bracket of vectors of types `(p,q)` and `(r,s)`
has type `(p + r, q + s)`. -/
theorem lie_mem_adjointHodgeComponent {h : H ⟶ CommHopfAlgCat.of ℝ S} {p q r s : ℤ}
    {v w : ℂ ⊗[ℝ] 𝔤} (hv : v ∈ adjointHodgeComponent h p q)
    (hw : w ∈ adjointHodgeComponent h r s) :
    ⁅v, w⁆ ∈ adjointHodgeComponent h (p + r) (q + s) := by
  rw [mem_adjointHodgeComponent_iff] at hv hw ⊢
  let φ := IsScalarTower.toAlgHom ℝ ℂ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))
  -- Extension of scalars along `ℂ → ℂ[ℤ²]` is a homomorphism of Lie rings.
  have hφ (x y : ℂ ⊗[ℝ] 𝔤) : LinearMap.rTensor 𝔤 φ.toLinearMap ⁅x, y⁆ =
      ⁅LinearMap.rTensor 𝔤 φ.toLinearMap x, LinearMap.rTensor 𝔤 φ.toLinearMap y⁆ := by
    simpa only [LinearMap.rTensor_def] using LieAlgebra.ExtendScalars.tensorProduct_map_id_lie φ x y
  rw [hφ]
  -- `rw [smul_lie, lie_smul]` does not find the scalar action on an extension of `𝔤`.
  have hsmul (a b : MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))
      (x y : MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)) ⊗[ℝ] 𝔤) :
      ⁅a • x, b • y⁆ = (a * b) • ⁅x, y⁆ :=
    (smul_lie a x _).trans ((congrArg _ (lie_smul b x y)).trans (smul_smul _ _ _))
  refine (Derivation.adjointActionHom_bracket _ _ _ _).trans
    ((congrArg₂ Bracket.bracket hv hw).trans ((hsmul _ _ _ _).trans ?_))
  rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, Prod.mk_add_mk, neg_add, neg_add]

/-- A Deligne torus point acts on an adjoint Hodge vector by the split character
`(-p,-q)`, after extending scalars to the point's value algebra. -/
theorem adjointActionHom_of_mem_adjointHodgeComponent
    (h : H ⟶ CommHopfAlgCat.of ℝ S) {R : Type*} [CommRing R] [Algebra ℂ R]
    (s : WithConv (S →ₐ[ℝ] R)) {p q : ℤ} {v : ℂ ⊗[ℝ] 𝔤}
    (hv : v ∈ adjointHodgeComponent h p q) :
    (Derivation.adjointActionHom (CommAlgCat.of ℝ R)
        (h.mapPointsFunctor.app (CommAlgCat.of ℝ R) s)).val
        (LinearMap.rTensor 𝔤 (IsScalarTower.toAlgHom ℝ ℂ R).toLinearMap v) =
      (characterGroup R (.ofAdd (-p, -q)) s : R) •
        LinearMap.rTensor 𝔤 (IsScalarTower.toAlgHom ℝ ℂ R).toLinearMap v := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  unfold adjointHodgeComponent at hv
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    ← Derivation.adjointComodule_endOfPoint_corestrict_eq_adjointActionHom h.hom]
  exact endOfPoint_rTensor_of_mem_hodgeComponent s hv

/-- The adjoint Hodge components for a conjugated Deligne torus homomorphism are the images
of the original components under the adjoint action of the conjugating point. -/
theorem map_adjointHodgeComponent_innerConjugationIso (h : H ⟶ CommHopfAlgCat.of ℝ S)
    (g : HopfAlgebra.points (H := H) (CommAlgCat.of ℝ ℝ)) (p q : ℤ) :
    (adjointHodgeComponent h p q).map
        (Derivation.adjointActionHom (CommAlgCat.of ℝ ℂ)
          (HopfAlgebra.extendPoint H (CommAlgCat.of ℝ ℂ) g)).toLinearEquiv.toLinearMap =
      adjointHodgeComponent ((H.innerConjugationIso g).hom ≫ h) p q := by
  let A := CommAlgCat.of ℝ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))
  let C := CommAlgCat.of ℝ ℂ
  let φ := IsScalarTower.toAlgHom ℝ ℂ A
  let e := (Derivation.adjointActionHom C (HopfAlgebra.extendPoint H C g)).toLinearEquiv
  let t := HopfAlgebra.extendPoint H A g
  let x : HopfAlgebra.points (H := H) A := h.mapPointsFunctor.app A splittingPoint
  have hcomp :
      ((H.innerConjugationIso g).hom ≫ h).mapPointsFunctor.app A splittingPoint =
        t * x * t⁻¹ := by
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply,
      CommHopfAlgCat.mapPointsFunctor_innerConjugationIso_hom]
    exact HopfAlgebra.innerConjugationPointNatIso_hom_app_apply H g A x
  -- The conjugated point acts after transporting a vector by the extended conjugating point.
  have hcomm (w : A ⊗[ℝ] 𝔤) :
      (Derivation.adjointActionHom A (t * x * t⁻¹)).val
          ((Derivation.adjointActionHom A t).val w) =
        (Derivation.adjointActionHom A t).val ((Derivation.adjointActionHom A x).val w) := by
    have hmul : (t * x * t⁻¹) * t = t * x := by simp [mul_assoc]
    simpa only [map_mul, Units.val_mul, mul_apply_eq_comp] using
      DFunLike.congr_fun (congrArg Units.val (congrArg (Derivation.adjointActionHom A) hmul)) w
  have hnat (v : ℂ ⊗[ℝ] 𝔤) :
      φ.toLinearMap.rTensor 𝔤 (e v) =
        (Derivation.adjointActionHom A t).val (φ.toLinearMap.rTensor 𝔤 v) := by
    have hn := Derivation.rTensor_adjointActionHom φ (HopfAlgebra.extendPoint H C g) v
    rw [HopfAlgebra.mapValue_extendPoint H (A := C) (B := A) φ g] at hn
    simpa only [e, LinearMap.GeneralLinearGroup.coe_toLinearEquiv] using hn
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_adjointHodgeComponent_iff,
    mem_adjointHodgeComponent_iff]
  rw [hcomp, hnat, hcomm]
  rw [← (Derivation.adjointActionHom A t).val.map_smul]
  exact (Derivation.adjointActionHom A t).toLinearEquiv.injective.eq_iff.symm

/-- The complexified Lie algebra is the internal direct sum of its adjoint Hodge components. -/
theorem isInternal_adjointHodgeComponent (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    DirectSum.IsInternal (fun pq : ℤ × ℤ ↦ adjointHodgeComponent h pq.1 pq.2) := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  unfold adjointHodgeComponent
  exact isInternal_hodgeComponent 𝔤

/-- The adjoint action of `S(ℝ)` on the real Lie algebra `𝔤`, through `h : S → G`. -/
noncomputable def adjointRealAction (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    Representation ℝ (WithConv (S →ₐ[ℝ] ℝ)) 𝔤 :=
  letI := Derivation.adjointComodule (R := ℝ) (H := H)
  letI := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  Comodule.basePointsRepresentation (R := ℝ) (H := S) 𝔤

/-- The adjoint action of `S(ℝ)` is the action of real points on the restricted adjoint comodule. -/
theorem adjointRealAction_def (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    adjointRealAction h =
      (letI := Derivation.adjointComodule (R := ℝ) (H := H)
       letI := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
       Comodule.basePointsRepresentation (R := ℝ) (H := S) 𝔤) :=
  (rfl)

/-- A real point `z` of the Deligne torus acts on `𝔤` as `Ad (h z)`. -/
theorem adjointRealAction_apply (h : H ⟶ CommHopfAlgCat.of ℝ S) (z : WithConv (S →ₐ[ℝ] ℝ))
    (X : 𝔤) :
    adjointRealAction h z X =
      Derivation.basePointsAdjointLieEquiv (BialgHom.mapDomain h.hom z) X := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  rw [adjointRealAction_def, Derivation.basePointsAdjointLieEquiv_apply]
  exact LinearMap.congr_fun (Comodule.basePointsRepresentation_corestrict h.hom z) X

/-- The Deligne torus acts on `𝔤` by Lie algebra automorphisms. -/
theorem adjointRealAction_lie (h : H ⟶ CommHopfAlgCat.of ℝ S) (z : WithConv (S →ₐ[ℝ] ℝ))
    (X Y : 𝔤) :
    adjointRealAction h z ⁅X, Y⁆ = ⁅adjointRealAction h z X, adjointRealAction h z Y⁆ := by
  simp only [adjointRealAction_apply, LieEquiv.map_lie]

/-- On the adjoint Hodge component of type `(p, q)`, a real point `z` acts by
`z ^ (-p) * conj z ^ (-q)`. -/
theorem baseChange_adjointRealAction_of_mem_adjointHodgeComponent
    (h : H ⟶ CommHopfAlgCat.of ℝ S) (z : WithConv (S →ₐ[ℝ] ℝ)) {p q : ℤ} {v : ℂ ⊗[ℝ] 𝔤}
    (hv : v ∈ adjointHodgeComponent h p q) :
    (adjointRealAction h z).baseChange ℂ v =
      ((realPointsMulEquiv z ^ (-p) * star (realPointsMulEquiv z) ^ (-q) : ℂˣ) : ℂ) • v := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  rw [adjointRealAction_def]
  exact baseChange_basePointsRepresentation_of_mem_hodgeComponent z
    ((adjointHodgeComponent_def h p q).le hv)

/-- The character of type `(p, q)` takes the value `e^{πi/4}^(q - p)` at `eighthRootPoint`. -/
private theorem eighthRootPoint_character (p q : ℤ) :
    ((realPointsMulEquiv eighthRootPoint ^ (-p) *
      star (realPointsMulEquiv eighthRootPoint) ^ (-q) : ℂˣ) : ℂ) =
      Complex.exp (Real.pi / 4 * Complex.I) ^ (q - p) := by
  have hz : Complex.exp (Real.pi / 4 * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (by exact_mod_cast Complex.norm_exp_ofReal_mul_I (Real.pi / 4))
  rw [← neg_sub_neg, ← Complex.zpow_mul_conj_zpow_of_mem_sphere hz, map_zpow₀, starRingEnd_apply]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.coe_star,
    coe_realPointsMulEquiv_eighthRootPoint]

/-- The point `e^{πi/4}` acts on the adjoint Hodge component of type `(p, -p)` by `i^(-p)`. -/
theorem baseChange_adjointRealAction_eighthRootPoint_of_mem
    {h : H ⟶ CommHopfAlgCat.of ℝ S} {p : ℤ} {v : ℂ ⊗[ℝ] 𝔤}
    (hv : v ∈ adjointHodgeComponent h p (-p)) :
    (adjointRealAction h eighthRootPoint).baseChange ℂ v = Complex.I ^ (-p) • v := by
  rw [baseChange_adjointRealAction_of_mem_adjointHodgeComponent h _ hv, eighthRootPoint_character,
    show -p - p = 2 * -p by omega, zpow_mul, zpow_ofNat, ← Complex.exp_natCast_mul]
  rw [show ((2 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

/-- The Lie subalgebra `𝔨` of `𝔤` fixed by the adjoint action of `S(ℝ)` through `h`. It is the Lie
algebra centralizing `h`. -/
noncomputable def centralizerLieSubalgebra (h : H ⟶ CommHopfAlgCat.of ℝ S) : LieSubalgebra ℝ 𝔤 where
  __ := Representation.invariants (G := WithConv (S →ₐ[ℝ] ℝ)) (adjointRealAction h)
  lie_mem' {X Y} hX hY := (Representation.mem_invariants _ _).2 fun z ↦ by
    rw [adjointRealAction_lie, (Representation.mem_invariants _ _).1 hX z,
      (Representation.mem_invariants _ _).1 hY z]

/-- The underlying subspace of `centralizerLieSubalgebra h` is the space of invariants of the
adjoint action of `S(ℝ)`. -/
theorem centralizerLieSubalgebra_toSubmodule (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    (centralizerLieSubalgebra h).toSubmodule =
      Representation.invariants (G := WithConv (S →ₐ[ℝ] ℝ)) (adjointRealAction h) :=
  (rfl)

/-- An element is in `centralizerLieSubalgebra h` exactly when all real points of the
torus fix it. -/
@[simp]
theorem mem_centralizerLieSubalgebra_iff {h : H ⟶ CommHopfAlgCat.of ℝ S} {X : 𝔤} :
    X ∈ centralizerLieSubalgebra h ↔ ∀ z, adjointRealAction h z X = X := by
  rw [← LieSubalgebra.mem_toSubmodule, centralizerLieSubalgebra_toSubmodule,
    Representation.mem_invariants]

/-- An element is in `centralizerLieSubalgebra h` exactly when its complexification has
type `(0, 0)`. -/
theorem mem_centralizerLieSubalgebra_iff_one_tmul_mem {h : H ⟶ CommHopfAlgCat.of ℝ S} {X : 𝔤} :
    X ∈ centralizerLieSubalgebra h ↔ (1 : ℂ) ⊗ₜ[ℝ] X ∈ adjointHodgeComponent h 0 0 := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  rw [← LieSubalgebra.mem_toSubmodule, centralizerLieSubalgebra_toSubmodule,
    adjointRealAction_def, adjointHodgeComponent_def]
  exact mem_invariants_basePointsRepresentation_iff (V := 𝔤)

/-- The complexification of `centralizerLieSubalgebra h` is the adjoint Hodge component of type
`(0, 0)`. -/
theorem baseChange_centralizerLieSubalgebra (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    (centralizerLieSubalgebra h).toSubmodule.baseChange ℂ = adjointHodgeComponent h 0 0 := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Comodule.Corestrict (M := 𝔤) h.hom.toCoalgHom
  rw [centralizerLieSubalgebra_toSubmodule, adjointRealAction_def, adjointHodgeComponent_def]
  exact baseChange_invariants_basePointsRepresentation 𝔤

section Functoriality

variable {K : CommHopfAlgCat ℝ} [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K)]

/-- The complexified differential of a group homomorphism carries adjoint Hodge components for
`h` into those for the composite homomorphism. In coordinates the group homomorphism is `f`. -/
theorem baseChange_dualCotangentMap_mem_adjointHodgeComponent (f : K ⟶ H)
    (h : H ⟶ CommHopfAlgCat.of ℝ S) {p q : ℤ} {v : ℂ ⊗[ℝ] 𝔤}
    (hv : v ∈ adjointHodgeComponent h p q) :
    (Derivation.dualCotangentMap f.hom).baseChange ℂ v ∈ adjointHodgeComponent (f ≫ h) p q := by
  rw [mem_adjointHodgeComponent_iff] at hv ⊢
  let A := CommAlgCat.of ℝ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))
  let φ := (IsScalarTower.toAlgHom ℝ ℂ A).toLinearMap
  have hcomm : LinearMap.rTensor _ φ ((Derivation.dualCotangentMap f.hom).baseChange ℂ v) =
      (Derivation.dualCotangentMap f.hom).lTensor A (LinearMap.rTensor _ φ v) :=
    (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor _ φ (Derivation.dualCotangentMap f.hom))
      v).trans (LinearMap.congr_fun
        (LinearMap.lTensor_comp_rTensor _ φ (Derivation.dualCotangentMap f.hom)) v).symm
  have hequiv := f.hom.lTensor_dualCotangentMap_adjointAction A
    (h.mapPointsFunctor.app A splittingPoint) (LinearMap.rTensor _ φ v)
  simp only [Derivation.hom_adjointAction] at hequiv
  have hpoint := (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply f A
    (h.mapPointsFunctor.app A splittingPoint)).trans (BialgHom.mapDomain_apply f.hom _).symm
  rw [hcomm, CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply]
  refine (congrArg (fun y ↦ (Derivation.adjointActionHom A y).val _) hpoint).trans
    (hequiv.symm.trans ((congrArg _ hv).trans ?_))
  simp only [← LinearMap.baseChange_eq_lTensor]
  exact ((Derivation.dualCotangentMap f.hom).baseChange A).map_smul _ _

/-- A surjective differential maps each adjoint Hodge component for `h` onto the corresponding
component for the composite homomorphism. -/
theorem map_baseChange_dualCotangentMap_adjointHodgeComponent (f : K ⟶ H)
    (hf : Function.Surjective (Derivation.dualCotangentMap f.hom))
    (h : H ⟶ CommHopfAlgCat.of ℝ S) (p q : ℤ) :
    (adjointHodgeComponent h p q).map ((Derivation.dualCotangentMap f.hom).baseChange ℂ) =
      adjointHodgeComponent (f ≫ h) p q := by
  have hle : (fun pq : ℤ × ℤ ↦ (adjointHodgeComponent h pq.1 pq.2).map
      ((Derivation.dualCotangentMap f.hom).baseChange ℂ)) ≤
        fun pq ↦ adjointHodgeComponent (f ≫ h) pq.1 pq.2 := fun pq ↦
    Submodule.map_le_iff_le_comap.mpr fun v hv ↦
      baseChange_dualCotangentMap_mem_adjointHodgeComponent f h hv
  have htop : ⨆ pq : ℤ × ℤ, (adjointHodgeComponent h pq.1 pq.2).map
      ((Derivation.dualCotangentMap f.hom).baseChange ℂ) = ⊤ := by
    rw [← Submodule.map_iSup, (isInternal_adjointHodgeComponent h).submodule_iSup_eq_top,
      Submodule.map_top, LinearMap.range_eq_top]
    exact LinearMap.lTensor_surjective ℂ hf
  exact congrFun (((isInternal_adjointHodgeComponent
    (f ≫ h)).submodule_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp hle) (p, q)

/-- The differential of a group homomorphism commutes with the adjoint actions of the torus. -/
theorem dualCotangentMap_adjointRealAction (f : K ⟶ H) (h : H ⟶ CommHopfAlgCat.of ℝ S)
    (z : WithConv (S →ₐ[ℝ] ℝ)) (X : 𝔤) :
    Derivation.dualCotangentMap f.hom (adjointRealAction h z X) =
      adjointRealAction (f ≫ h) z (Derivation.dualCotangentMap f.hom X) := by
  let := Derivation.adjointComodule (R := ℝ) (H := H)
  let := Derivation.adjointComodule (R := ℝ) (H := K)
  rw [adjointRealAction_apply, adjointRealAction_apply, Derivation.basePointsAdjointLieEquiv_apply,
    Derivation.basePointsAdjointLieEquiv_apply,
    BialgHom.dualCotangentMap_basePointsRepresentation, CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- The differential of a group homomorphism preserves the centralizing subalgebras. -/
theorem dualCotangentMap_mem_centralizerLieSubalgebra (f : K ⟶ H)
    {h : H ⟶ CommHopfAlgCat.of ℝ S} {X : 𝔤} (hX : X ∈ centralizerLieSubalgebra h) :
    Derivation.dualCotangentMap f.hom X ∈ centralizerLieSubalgebra (f ≫ h) :=
  mem_centralizerLieSubalgebra_iff.2 fun z ↦ by
    rw [← dualCotangentMap_adjointRealAction, mem_centralizerLieSubalgebra_iff.1 hX z]

end Functoriality

section Conjugation

variable (g : HopfAlgebra.points (H := H) (CommAlgCat.of ℝ ℝ)) (h : H ⟶ CommHopfAlgCat.of ℝ S)

/-- `Ad g` intertwines the actions of the torus through `h` and through its conjugate by `g`. -/
theorem basePointsAdjointLieEquiv_adjointRealAction (z : WithConv (S →ₐ[ℝ] ℝ)) (X : 𝔤) :
    Derivation.basePointsAdjointLieEquiv g (adjointRealAction h z X) =
      adjointRealAction ((H.innerConjugationIso g).hom ≫ h) z
        (Derivation.basePointsAdjointLieEquiv g X) := by
  simpa only [CommHopfAlgCat.dualCotangentMap_innerConjugationIso, LieHom.coe_toLinearMap,
    LieEquiv.coe_toLieHom] using
    dualCotangentMap_adjointRealAction (H.innerConjugationIso g).hom h z X

/-- `Ad g` carries the subalgebra centralizing `h` to the one centralizing its conjugate by `g`. -/
theorem map_centralizerLieSubalgebra_innerConjugationIso :
    (centralizerLieSubalgebra h).map (Derivation.basePointsAdjointLieEquiv g).toLieHom =
      centralizerLieSubalgebra ((H.innerConjugationIso g).hom ≫ h) := by
  ext X
  obtain ⟨X, rfl⟩ := (Derivation.basePointsAdjointLieEquiv g).surjective X
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, mem_centralizerLieSubalgebra_iff,
    ← basePointsAdjointLieEquiv_adjointRealAction]

end Conjugation

/-- For a commutative target group, the entire complexified Lie algebra has type `(0,0)`. -/
@[simp]
theorem adjointHodgeComponent_zero_zero_eq_top_of_isCocomm
    [_root_.Coalgebra.IsCocomm ℝ H] (h : H ⟶ CommHopfAlgCat.of ℝ S) :
    adjointHodgeComponent h 0 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [mem_adjointHodgeComponent_iff]
  let A := CommAlgCat.of ℝ (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))
  let w := LinearMap.rTensor 𝔤 (IsScalarTower.toAlgHom ℝ ℂ A).toLinearMap v
  have ha := Derivation.tangentScalarExtensionEquiv_adjointActionHom A
    (h.mapPointsFunctor.app A splittingPoint) w
  rw [Derivation.adDerivation_eq_self_of_isCocomm] at ha
  have hχ : MonoidAlgebra.single (Multiplicative.ofAdd (-(0 : ℤ), -(0 : ℤ))) (1 : ℂ) = 1 := by
    rw [neg_zero]
    exact MonoidAlgebra.one_def.symm
  simpa only [hχ, one_smul] using
    (Derivation.tangentScalarExtensionEquiv (R := ℝ) (A := H)).injective ha

/-- For a commutative group the centralizing subalgebra is the whole Lie algebra. -/
@[simp]
theorem centralizerLieSubalgebra_eq_top_of_isCocomm [_root_.Coalgebra.IsCocomm ℝ H]
    (h : H ⟶ CommHopfAlgCat.of ℝ S) : centralizerLieSubalgebra h = ⊤ :=
  eq_top_iff.2 fun X _ ↦ mem_centralizerLieSubalgebra_iff_one_tmul_mem.2 <| by simp

end TauCeti.DeligneTorus
