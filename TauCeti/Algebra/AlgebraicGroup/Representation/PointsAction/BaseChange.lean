/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Point actions after base change

Along any scalar tower `k → K → R`, the `R`-valued action of a base-changed point on `K ⊗[k] M`
conjugates across `cancelBaseChange` to the original `R`-valued point action on `M`. Consequently,
the characteristic polynomial of a point and nilpotence after subtracting the identity are invariant
under base change of points, and for `R = K` the base-valued action on `K ⊗[k] M` agrees directly
with `endOfPoint M`.

## Main declarations

* `TauCeti.Comodule.cancelBaseChange_conjRingEquiv_endOfPoint_liftEquiv`: conjugating the
  scalar-extended action of a lifted point across `cancelBaseChange` recovers `endOfPoint M`;
  `TauCeti.Comodule.cancelBaseChange_endOfPoint_liftEquiv` is its pointwise form.
* `TauCeti.Comodule.endOfPoint_liftEquiv_one_tmul_eq_tmul_iff`: a lifted point acts on `1 ⊗ v` by a
  scalar exactly when the original point acts by it on the image of `v` in `R ⊗[k] M`.
* `TauCeti.Comodule.cancelBaseChange_comp_endOfPoint_regular_liftEquiv`: `cancelBaseChange`
  intertwines right translation by a lifted point on the regular comodule of `K ⊗[k] H` with right
  translation by the original point on the regular comodule of `H`.
* `TauCeti.Comodule.liftEquiv_matrixCoefficient`: the value of a matrix coefficient of `K ⊗[k] M`
  at the lift of a `K`-valued point.
* `TauCeti.Comodule.charpoly_endOfPoint_liftEquiv`: a lifted point acts on `K ⊗[k] M` with the
  characteristic polynomial of the original point on `M`.
* `TauCeti.Comodule.isNilpotent_endOfPoint_liftEquiv_sub_one_iff` and
  `TauCeti.Comodule.isNilpotent_endOfPoint_baseChangePointsMulEquiv_sub_one_iff`: nilpotence of a
  point action minus the identity is invariant under base change of points.
* `TauCeti.Comodule.basePointsRepresentation_baseChangePointsMulEquiv`: for `R = K`, the
  base-valued action on `K ⊗[k] M` agrees with `endOfPoint M`.
* `TauCeti.Comodule.basePointsRepresentation_pointsBaseChange`: the base change of a `k`-valued
  point acts on `K ⊗[k] M` by the scalar extension of the original action.
* `TauCeti.Comodule.smul_endOfPoint`: automorphisms of `K` over `k` act compatibly on points and
  on `K ⊗[k] M`.
* `TauCeti.Comodule.iterate_endOfPoint_smul`: the iterates of the semilinear map `x ↦ b (σ x)` of
  `K ⊗[k] M`, for a `K`-valued point `b`, are computed by the twisted norms of `b`.
* `TauCeti.HopfAlgebra.rightTranslationAlgHom_baseChangePointsMulEquiv`: on the regular comodule,
  the scalar-extended action of a point is right translation by the lifted point.
* `WithConv.ofConv_endOfPoint_regular`: the value of `g` at the translate of a function by
  `p` is the value of `g p` at the function.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w x y

section Coalgebra

variable {k : Type u} {H : Type v} {M : Type w} {K : Type x}
variable [CommSemiring k] [Semiring H] [Algebra k H] [Coalgebra k H] [CommSemiring K] [Algebra k K]
variable [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- Under the base-change adjunction `AlgHom.liftEquiv` along `k → K → R`, the scalar-extended
action of the lifted point on `K ⊗[k] M` conjugates across `cancelBaseChange` to the original
point's action on `M`. -/
@[simp]
theorem cancelBaseChange_conjRingEquiv_endOfPoint_liftEquiv
    {R : Type y} [CommSemiring R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
    (f : H →ₐ[k] R) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k K R R M).conjRingEquiv
        (endOfPoint (K ⊗[k] M) (AlgHom.liftEquiv k K H R f)) =
      endOfPoint M f := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  apply TensorProduct.AlgebraTensorModule.ext
  intro r m
  rw [LinearEquiv.conjRingEquiv_apply_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    endOfPoint_tmul, baseChange_coact, baseChangeCoact_tmul, endOfPoint_tmul]
  induction coact (R := k) (C := H) m with
  | add a b ha hb => simp_all only [TensorProduct.tmul_add, map_add, smul_add]
  | tmul n h => simp [TensorProduct.smul_tmul', smul_eq_mul]

/-- Pointwise form of `cancelBaseChange_conjRingEquiv_endOfPoint_liftEquiv`: cancelling the base
change after the scalar-extended action of the lifted point on `K ⊗[k] M` is the original point's
action on `M` after cancelling the base change. -/
@[simp]
theorem cancelBaseChange_endOfPoint_liftEquiv
    {R : Type y} [CommSemiring R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
    (f : H →ₐ[k] R) (y : R ⊗[K] (K ⊗[k] M)) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    TensorProduct.AlgebraTensorModule.cancelBaseChange k K R R M
        (endOfPoint (K ⊗[k] M) (AlgHom.liftEquiv k K H R f) y) =
      endOfPoint M f (TensorProduct.AlgebraTensorModule.cancelBaseChange k K R R M y) := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  have h := LinearMap.congr_fun (cancelBaseChange_conjRingEquiv_endOfPoint_liftEquiv (K := K) f)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k K R R M y)
  rwa [LinearEquiv.conjRingEquiv_apply_apply, LinearEquiv.symm_apply_apply] at h

/-- The lifted point acts on `1 ⊗ v` in `R ⊗[K] (K ⊗[k] M)` as multiplication by `c` exactly when
the original point acts by `c` on the image of `v` in `R ⊗[k] M`. -/
theorem endOfPoint_liftEquiv_one_tmul_eq_tmul_iff
    {R : Type y} [CommSemiring R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
    (f : H →ₐ[k] R) (c : R) (v : K ⊗[k] M) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    endOfPoint (K ⊗[k] M) (AlgHom.liftEquiv k K H R f) (1 ⊗ₜ v) = c ⊗ₜ v ↔
      endOfPoint M f ((IsScalarTower.toAlgHom k K R).toLinearMap.rTensor M v) =
        c • (IsScalarTower.toAlgHom k K R).toLinearMap.rTensor M v := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  rw [← (TensorProduct.AlgebraTensorModule.cancelBaseChange k K R R M).injective.eq_iff,
    cancelBaseChange_endOfPoint_liftEquiv,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul]

/-- Cancelling the base change intertwines the actions on the regular comodules: right translation
by the lifted point on `K ⊗[k] H`, the regular comodule of the base-changed coalgebra, corresponds
to right translation by the original point on `H`. -/
theorem cancelBaseChange_comp_endOfPoint_regular_liftEquiv
    {R : Type y} [CommSemiring R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
    (f : H →ₐ[k] R) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange k K R R H).toLinearMap ∘ₗ
        endOfPoint (K ⊗[k] H) (AlgHom.liftEquiv k K H R f) =
      endOfPoint H f ∘ₗ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange k K R R H).toLinearMap := by
  -- `K ⊗[k] H` carries two comodule structures, the base change of the regular comodule of `H` and
  -- its own regular comodule. The general lemma is about the first and the statement about the
  -- second; `baseChange_self` says that they are equal.
  have h := cancelBaseChange_endOfPoint_liftEquiv (K := K) (M := H) f
  rw [baseChange_self] at h
  exact LinearMap.ext h

/-- The lifted point acts on `K ⊗[k] M` with the same characteristic polynomial as the original
point on `M`. -/
@[simp]
theorem charpoly_endOfPoint_liftEquiv [Module.Free k M] [Module.Finite k M]
    {R : Type y} [CommRing R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
    (f : H →ₐ[k] R) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    (endOfPoint (K ⊗[k] M) (AlgHom.liftEquiv k K H R f)).charpoly = (endOfPoint M f).charpoly := by
  rw [← cancelBaseChange_conjRingEquiv_endOfPoint_liftEquiv (K := K) f,
    LinearEquiv.conjRingEquiv_apply_eq_conj, LinearEquiv.charpoly_conj]

/-- Under `AlgHom.liftEquiv` along `k → K → R`, subtracting the identity from the scalar-extended
action on `K ⊗[k] M` is nilpotent if and only if subtracting the identity from the original action
on `M` is nilpotent. -/
@[simp]
theorem isNilpotent_endOfPoint_liftEquiv_sub_one_iff
    {R : Type y} [CommRing R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
    (f : H →ₐ[k] R) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    IsNilpotent (endOfPoint (K ⊗[k] M) (AlgHom.liftEquiv k K H R f) - 1) ↔
      IsNilpotent (endOfPoint M f - 1) := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  let e := (TensorProduct.AlgebraTensorModule.cancelBaseChange k K R R M).conjRingEquiv
  rw [← IsNilpotent.map_iff (f := e) e.injective, map_sub e, map_one e]
  simp [e]

/-- Evaluating a matrix coefficient of the scalar extension `K ⊗[k] M` at the lift of a `K`-valued
point `f` pairs the functional with the scalar-extended action of `f`. -/
theorem liftEquiv_matrixCoefficient (f : H →ₐ[k] K) (φ : Module.Dual K (K ⊗[k] M))
    (x : K ⊗[k] M) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    AlgHom.liftEquiv k K H K f (matrixCoefficient (C := K ⊗[k] H) φ x) = φ (endOfPoint M f x) := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  rw [matrixCoefficient_def, baseChange_coact]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    rw [baseChangeCoact_tmul, endOfPoint_tmul]
    induction coact (R := k) (C := H) m with
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, smul_add, ha, hb]
    | tmul n h =>
      -- Both sides are `s * f h * φ (1 ⊗ n)`.
      have hφ (a : K) : φ (a ⊗ₜ n) = a * φ (1 ⊗ₜ n) := by
        rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp [TensorProduct.smul_tmul', hφ (s * f h), hφ s, mul_assoc, mul_comm, mul_left_comm]

end Coalgebra

section Bialgebra

variable {k : Type u} {H : Type v} {M : Type w} {K : Type x}
variable [CommSemiring k] [Semiring H] [Bialgebra k H] [CommSemiring K] [Algebra k K]
variable [AddCommMonoid M] [Module k M] [Comodule k H M]

-- Not `@[simp]`: `AlgHom.baseChangePointsMulEquiv_apply_ofConv` simplifies the left-hand side to
-- `isNilpotent_endOfPoint_liftEquiv_sub_one_iff`; kept for direct rewriting on `WithConv` points.
/-- Under `AlgHom.baseChangePointsMulEquiv` along `k → K → R`, subtracting the identity from the
scalar-extended action on `K ⊗[k] M` is nilpotent if and only if subtracting the identity from the
original action on `M` is nilpotent. -/
theorem isNilpotent_endOfPoint_baseChangePointsMulEquiv_sub_one_iff
    {R : Type y} [CommRing R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]
    (g : WithConv (H →ₐ[k] R)) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    IsNilpotent
        (endOfPoint (K ⊗[k] M) (AlgHom.baseChangePointsMulEquiv (K := K) g).ofConv - 1) ↔
      IsNilpotent (endOfPoint M g.ofConv - 1) := by
  rw [AlgHom.baseChangePointsMulEquiv_apply_ofConv, isNilpotent_endOfPoint_liftEquiv_sub_one_iff]

/-- Acting by a point `g` and then by an automorphism `σ` of the value algebra is acting by `σ` and
then by the point `σ g`. -/
theorem smul_endOfPoint (σ : K ≃ₐ[k] K) (g : WithConv (H →ₐ[k] K)) (x : K ⊗[k] M) :
    σ • endOfPoint M g.ofConv x =
      endOfPoint M (AlgHom.mapValue (σ : K →ₐ[k] K) g).ofConv (σ • x) := by
  have h := LinearMap.congr_fun (rTensor_comp_endOfPoint M (σ : K →ₐ[k] K) g.ofConv) x
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    ScalarAut.rTensor_toLinearMap_eq_smul, AlgHom.mapValue_apply, ofConv_toConv] using h

/-- **Iterates of a twisted Frobenius.** The `n`-th iterate of the `σ`-semilinear map `x ↦ b (σ x)`
of `K ⊗[k] M` is `x ↦ N_n(b) (σ ^ n x)`, where `N_n(b) = b σ(b) ⋯ σ^(n-1)(b)` is the twisted norm of
the point `b`. -/
theorem iterate_endOfPoint_smul (σ : K ≃ₐ[k] K) (b : WithConv (H →ₐ[k] K)) (n : ℕ)
    (x : K ⊗[k] M) :
    (fun y ↦ endOfPoint M b.ofConv (σ • y))^[n] x = endOfPoint M
      ((AlgHom.mapValue (σ : K →ₐ[k] K)).twistedNorm n b).ofConv ((σ ^ n) • x) := by
  let _ : MulAction (WithConv (H →ₐ[k] K)) (K ⊗[k] M) :=
    MulAction.compHom _ (pointsRepresentation M)
  have hact (g : WithConv (H →ₐ[k] K)) (y : K ⊗[k] M) : g • y = endOfPoint M g.ofConv y := by
    rw [MulAction.compHom_smul_def, Module.End.smul_def, pointsRepresentation_apply]
  have h := (AlgHom.mapValue (σ : K →ₐ[k] K)).iterate_smul_apply_eq_twistedNorm_smul
    (φ := (σ • · : K ⊗[k] M → K ⊗[k] M))
    (fun g y ↦ by simpa only [hact] using smul_endOfPoint σ g y) b n x
  have hσ : (σ • · : K ⊗[k] M → K ⊗[k] M)^[n] x = σ ^ n • x := smul_iterate_apply σ n x
  simpa only [Pi.smul_def, hact, hσ] using h

end Bialgebra

section HopfAlgebra

variable {k : Type u} {H : Type v} {M : Type w} {K : Type x}
variable [CommSemiring k] [Semiring H] [HopfAlgebra k H] [CommSemiring K] [Algebra k K]
variable [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- The action of the base-changed point on the base-changed comodule is the original point's
scalar-extended action. -/
@[simp]
theorem basePointsRepresentation_baseChangePointsMulEquiv
    (g : WithConv (H →ₐ[k] K)) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    basePointsRepresentation (H := K ⊗[k] H) (K ⊗[k] M)
        (AlgHom.baseChangePointsMulEquiv (K := K) g) = endOfPoint M g.ofConv := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  apply TensorProduct.AlgebraTensorModule.ext
  intro s m
  rw [basePointsRepresentation_apply, endOfPoint_tmul, one_smul,
    baseChange_coact, baseChangeCoact_tmul, endOfPoint_tmul]
  induction coact (R := k) (C := H) m with
  | add a b ha hb => simp_all only [TensorProduct.tmul_add, map_add, smul_add]
  | tmul n h => simp [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]

/-- The base change of a `k`-valued point `g` acts on the base-changed comodule `K ⊗[k] M` by the
scalar extension of the action of `g` on `M`. -/
@[simp]
theorem basePointsRepresentation_pointsBaseChange (g : WithConv (H →ₐ[k] k)) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) K
    basePointsRepresentation (H := K ⊗[k] H) (K ⊗[k] M) (AlgHom.pointsBaseChange K g) =
      (basePointsRepresentation (H := H) M g).baseChange K := by
  rw [AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    basePointsRepresentation_baseChangePointsMulEquiv, endOfPoint_mapValue_algebraOfId]

end HopfAlgebra

section Regular

variable {k : Type u} {H : Type v} {K : Type x}
variable [CommSemiring k] [CommSemiring H] [HopfAlgebra k H] [CommSemiring K] [Algebra k K]

/-- **The scalar-extended regular action is right translation.** A `K`-valued point `g` of `H` acts
on `K ⊗[k] H`, through the regular coaction of `H`, as right translation by the corresponding
rational point of `K ⊗[k] H`. For `K = k` this is `TauCeti.Comodule.lid_endOfPoint_regular`. -/
theorem _root_.TauCeti.HopfAlgebra.rightTranslationAlgHom_baseChangePointsMulEquiv
    (g : WithConv (H →ₐ[k] K)) (x : K ⊗[k] H) :
    HopfAlgebra.rightTranslationAlgHom (AlgHom.baseChangePointsMulEquiv (K := K) g) x =
      endOfPoint H g.ofConv x := by
  have h := basePointsRepresentation_baseChangePointsMulEquiv (M := H) g
  rw [baseChange_self] at h
  rw [← lid_endOfPoint_regular, ← basePointsRepresentation_apply, h]

end Regular

/-- The value of a point `g` of `K ⊗[k] H` at the translate of a function `x` by a `K`-valued point
`p` of `H` is the value of `g p` at `x`. -/
@[simp]
theorem _root_.WithConv.ofConv_endOfPoint_regular {k : Type u} {H : Type v} {K : Type x}
    [CommSemiring k] [Semiring H] [Bialgebra k H] [CommSemiring K] [Algebra k K]
    (g : WithConv (K ⊗[k] H →ₐ[K] K)) (p : WithConv (H →ₐ[k] K)) (x : K ⊗[k] H) :
    g.ofConv (endOfPoint H p.ofConv x) = (g * AlgHom.baseChangePointsMulEquiv p).ofConv x := by
  obtain ⟨g, rfl⟩ := AlgHom.baseChangePointsMulEquiv.surjective g
  rw [← map_mul]
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s h =>
    rw [endOfPoint_tmul, map_smul, instSelf_coact, AlgHom.baseChangePointsMulEquiv_apply_ofConv,
      AlgHom.baseChangePointsMulEquiv_apply_ofConv, AlgHom.liftEquiv_tmul, AlgHom.convMul_apply]
    congr 1
    induction Coalgebra.comul (R := k) h with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [mul_comm]

end TauCeti.Comodule
