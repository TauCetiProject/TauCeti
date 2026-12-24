/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle.FourierUnit
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.LinearLoop
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Monoid
public import TauCeti.RingTheory.GrothendieckRing
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic
public import TauCeti.Topology.ContinuousMap.Algebra
-- `RealTopologicalVectorSpace.contractibleSpace` makes the coefficient algebras connected, as the
-- commutative group structure of `StableComponentGroup` requires.
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.LoopLinearization
import TauCeti.Topology.Instances.Matrix

/-!
# Loops of idempotents in the stable component group

Let `B` be a complex topological algebra and let `z = fourier 1` be the standard loop on the circle
`ℝ / Tℤ`. An idempotent matrix `e` over `B` gives the loop `1 + (z - 1) e = (1 - e) + z e` of
invertible matrices, whose inverse is `(1 - e) + z⁻¹ e`. Its class in the stable component group
`π₀GL_∞(C(ℝ / Tℤ, B))` depends only on the equivalence class of `e` and is additive in `e`, so it
defines the **loop homomorphism** from the Grothendieck group of idempotent matrices over `B`
(`TauCeti.StableComponentGroup.idempotentLoopHom`).

If `B` is a Banach algebra, the constant loops and the loops of idempotents generate
`π₀GL_∞(C(ℝ / Tℤ, B))`
(`TauCeti.StableComponentGroup.exists_eq_map_constRingHom_mul_idempotentLoopHom`). Indeed every
class is represented by an invertible linear loop `a + z b`, up to a power of `z`. This loop is
`c (1 + (z - 1) y)` for the constant `c = a + b`, and `1 + (z - 1) y` is homotopic to the loop of
the spectral projection of `y` for the half plane `1 / 2 < re μ`. This is the surjectivity half of
the Bott periodicity theorem.

## Main definitions

* `Matrix.linearLoop T y`: the matrix of loops `1 + (z - 1) y`.
* `TauCeti.StableComponentGroup.idempotentLoopHom B T`: the loop homomorphism.

## Main statements

* `Matrix.isUnit_linearLoop_iff`, `IsIdempotentElem.isUnit_linearLoop`: invertibility of linear
  loops, in particular of the loops of idempotents.
* `TauCeti.StableComponentGroup.map_idempotentLoopHom`: naturality of the loop homomorphism.
* `TauCeti.StableComponentGroup.map_evalRingHom_idempotentLoopHom`: the loops of idempotents are
  trivial at the base point.
* `TauCeti.StableComponentGroup.mk_scalar_fourierUnit`: the class of the scalar loop `zᴺ`.
* `TauCeti.StableComponentGroup.mk_eq_map_constRingHom_mul_idempotentLoopHom`: the class of an
  invertible linear loop.
* `TauCeti.StableComponentGroup.exists_eq_map_constRingHom_mul_idempotentLoopHom`: every class is
  the product of a constant class and the class of a loop of idempotents.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta
  Mathematica 112 (1964), 229–247.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Section 2.2.
-/

public section

noncomputable section

open Matrix unitInterval
open Algebra (GrothendieckAddGroup)

namespace Matrix

/-! ## Linear loops of matrices -/

section LinearLoop

variable {B : Type*} [Ring B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra ℂ B]
  [ContinuousSMul ℂ B] {m n : Type*} [DecidableEq m] [DecidableEq n] (T : ℝ)

/-- The **linear loop** `1 + (z - 1) y` of a square matrix `y` over `B`, with `z = fourier 1`, as a
matrix of loops in `B`. For an idempotent `e` it is the loop `(1 - e) + z e`. -/
def linearLoop (y : Matrix n n B) : Matrix n n C(AddCircle T, B) :=
  1 + (AddCircle.fourier 1 - 1 : C(AddCircle T, ℂ)) • y.map (ContinuousMap.const (AddCircle T))

variable {T}

/-- The value of the linear loop of `y` at a point of the circle. -/
@[simp]
theorem linearLoop_map_evalRingHom (y : Matrix n n B) (x : AddCircle T) :
    (linearLoop T y).map (FunLike.evalRingHom _ x) = 1 + (AddCircle.fourier 1 x - 1) • y := by
  ext i j
  by_cases h : i = j <;> simp [linearLoop, h]

/-- The entries of the linear loop of `y`. -/
@[simp]
theorem linearLoop_apply_apply (y : Matrix n n B) (i j : n) (x : AddCircle T) :
    linearLoop T y i j x = (1 + (AddCircle.fourier 1 x - 1) • y) i j := by
  simpa only [Matrix.map_apply, FunLike.evalRingHom_apply] using
    congr_fun₂ (linearLoop_map_evalRingHom y x) i j

variable (T) in
/-- The linear loop of the zero matrix is constant, equal to the identity. -/
@[simp]
theorem linearLoop_zero : linearLoop T (0 : Matrix n n B) = 1 := by
  ext i j x
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

variable (T) in
/-- The linear loop of the identity matrix is the scalar loop `z`. -/
@[simp]
theorem linearLoop_one :
    linearLoop T (1 : Matrix n n B) = diagonal fun _ ↦ (AddCircle.fourierUnit B 1).val := by
  ext i j x
  by_cases h : i = j <;> simp [h, sub_smul]

/-- Linear loops commute with relabelling the indices. -/
@[simp]
theorem linearLoop_submatrix (f : m ≃ n) (y : Matrix n n B) :
    linearLoop T (y.submatrix f f) = (linearLoop T y).submatrix f f := by
  ext i j x
  simp [Matrix.one_apply]

/-- The linear loop of a block diagonal matrix is block diagonal. -/
@[simp]
theorem linearLoop_fromBlocks (y : Matrix m m B) (y' : Matrix n n B) :
    linearLoop T (fromBlocks y 0 0 y') = fromBlocks (linearLoop T y) 0 0 (linearLoop T y') := by
  ext (i | i) (j | j) x <;> simp [Matrix.one_apply]

/-- Linear loops are natural for continuous homomorphisms of the coefficients. -/
theorem linearLoop_map {C : Type*} [Ring C] [TopologicalSpace C] [IsTopologicalRing C]
    [Algebra ℂ C] [ContinuousSMul ℂ C] (φ : B →ₐ[ℂ] C) (hφ : Continuous (φ : B →+* C))
    (y : Matrix n n B) :
    (linearLoop T y).map ((φ : B →+* C).compLeftContinuous (AddCircle T) hφ) =
      linearLoop T (y.map φ) := by
  ext i j x
  rw [linearLoop_apply_apply, Matrix.map_apply, RingHom.compLeftContinuous_apply_apply]
  by_cases h : i = j <;> simp [h]

/-- The linear loop of `y` depends continuously on `y`. -/
@[fun_prop]
theorem continuous_linearLoop :
    Continuous (linearLoop T : Matrix n n B → Matrix n n C(AddCircle T, B)) :=
  continuous_matrix fun i j ↦ ContinuousMap.continuous_of_continuous_uncurry _ <| by
    simp only [Function.uncurry_def, linearLoop_apply_apply]
    fun_prop

/-- The linear loop of a conjugate matrix is the conjugate by constant loops. -/
theorem linearLoop_units_conj [Fintype n] (u : GL n B) (y : Matrix n n B) :
    linearLoop T (u.val * y * u⁻¹.val) =
      (ContinuousMap.constRingHom (AddCircle T) B).mapMatrix u.val * linearLoop T y *
        (ContinuousMap.constRingHom (AddCircle T) B).mapMatrix u⁻¹.val := by
  refine ext_map_evalRingHom fun x ↦ ?_
  have hconst (N : Matrix n n B) : ((ContinuousMap.constRingHom (AddCircle T) B).mapMatrix N).map
      (FunLike.evalRingHom _ x) = N := by ext; simp
  simp only [Matrix.map_mul, hconst, linearLoop_map_evalRingHom]
  rw [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc]

variable (T) in
/-- The loop `(1 - e) + z e` of an idempotent matrix `e` is invertible. -/
theorem _root_.IsIdempotentElem.isUnit_linearLoop [Fintype n] {e : Matrix n n B}
    (he : IsIdempotentElem e) : IsUnit (linearLoop T e) := by
  -- With `p` the constant matrix `e` and `z` the scalar loop, this is `p * z + 1 - p`.
  have hz : IsUnit (scalar n (AddCircle.fourierUnit (T := T) B 1).val) :=
    (Units.isUnit _).map (scalar n)
  have hc := scalar_commute (AddCircle.fourierUnit (T := T) B 1).val
    (fun f ↦ ContinuousMap.ext fun x ↦ by simp)
    ((ContinuousMap.constRingHom (AddCircle T) B).mapMatrix e)
  convert (he.map (ContinuousMap.constRingHom (AddCircle T) B).mapMatrix).isUnit_mul_add_one_sub
    hz hc.symm using 1
  refine ext_map_evalRingHom fun x ↦ ?_
  rw [linearLoop_map_evalRingHom]
  ext i j
  obtain rfl | h := eq_or_ne i j
  · simp [sub_smul]
    abel
  · simp [h, sub_smul]

end LinearLoop

section Seminormed

variable {B : Type*} [SeminormedRing B] [NormedAlgebra ℂ B] {n : Type*} [Fintype n] [DecidableEq n]
  {T : ℝ}

/-- The linear loop of `y` is invertible exactly when `1 + (z - 1) y` is invertible for every
complex number `z` of modulus one. -/
theorem isUnit_linearLoop_iff (hT : T ≠ 0) {y : Matrix n n B} :
    IsUnit (linearLoop T y) ↔ ∀ z : ℂ, ‖z‖ = 1 → IsUnit (1 + (z - 1) • y) := by
  simp only [isUnit_continuousMap_iff_forall_isUnit, linearLoop_map_evalRingHom]
  refine ⟨fun h z hz ↦ ?_, fun h x ↦ h _ (by simp [AddCircle.fourier_apply])⟩
  obtain ⟨x, rfl⟩ := TauCeti.exists_fourier_one_apply_eq hT hz
  exact h x

end Seminormed

section Normed

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] {n : Type*} [Fintype n] [DecidableEq n]
  {T : ℝ}

/-- **Spectral separation for loops of matrices**: for the `L∞` operator norm on matrices, an
invertible linear loop `1 + (z - 1) y` is joined by a path of invertible matrices of loops to
the loop of the idempotent `TauCeti.linearLoopIdempotent y`. -/
theorem joined_linearLoop_linearLoopIdempotent [CompleteSpace B] [Fact (0 < T)]
    {y : Matrix n n B} {u v : GL n C(AddCircle T, B)}
    (hu : u.val = linearLoop T y)
    (hv : open scoped Matrix.Norms.Operator in
      v.val = linearLoop T (TauCeti.linearLoopIdempotent y)) : Joined u v := by
  open scoped Matrix.Norms.Operator in
  have hy := TauCeti.forall_isUnit_one_add_sub_one_smul_iff.1
    ((isUnit_linearLoop_iff (Fact.out : 0 < T).ne').1 (hu ▸ u.isUnit))
  open scoped Matrix.Norms.Operator in
  let γ (t : I) : Matrix n n B := (1 - (t : ℝ)) • y + (t : ℝ) • TauCeti.linearLoopIdempotent y
  have hγ (t : I) : IsUnit (linearLoop T (γ t)) :=
    (isUnit_linearLoop_iff (Fact.out : 0 < T).ne').2 fun z hz ↦
      TauCeti.isUnit_one_add_sub_one_smul_segment hy t.property hz
  have hc : Continuous γ := by fun_prop
  refine ⟨⟨⟨fun t ↦ (hγ t).unit, ?_⟩, Units.ext ?_, Units.ext ?_⟩⟩
  · exact (IsOpenUnits.isOpenEmbedding_unitsVal.isInducing.continuous_iff).2
      (continuous_linearLoop.comp hc)
  · simp [γ, hu]
  · simp [γ, hv]

end Normed

end Matrix

namespace TauCeti

namespace StableComponentGroup

/-! ## The homomorphism from idempotents to loops -/

private theorem isIdempotentElem_reindex_fromBlocks {B : Type*} [Ring B] {k l : ℕ}
    {e : Matrix (Fin k) (Fin k) B} {f : Matrix (Fin l) (Fin l) B} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    IsIdempotentElem ((fromBlocks e 0 0 f).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) :=
  (idempotentEquivalent_submatrix (he.fromBlocks_zero₁₂_zero₂₁ hf) _).isIdempotentElem_right

section Topological

variable {B : Type*} [Ring B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra ℂ B]
  [ContinuousSMul ℂ B] (T : ℝ)

/-- The class of the loop `(1 - e) + z e` of an idempotent matrix `e`. -/
private def loopClass {k : ℕ} (e : Matrix (Fin k) (Fin k) B) (he : IsIdempotentElem e) :
    StableComponentGroup C(AddCircle T, B) :=
  mk _ k (he.isUnit_linearLoop T).unit

private theorem mk_eq_loopClass {k : ℕ} {e : Matrix (Fin k) (Fin k) B} (he : IsIdempotentElem e)
    {u : GL (Fin k) C(AddCircle T, B)} (hu : u.val = linearLoop T e) :
    mk _ k u = loopClass T e he :=
  congrArg _ (Units.ext hu)

private theorem loopClass_zero (k : ℕ) :
    loopClass T (0 : Matrix (Fin k) (Fin k) B) .zero = 1 := by
  rw [← mk_eq_loopClass T .zero (u := 1) (by simp), map_one]

/-- The class of the loop of a block sum is the product of the classes. -/
private theorem loopClass_fromBlocks {k l : ℕ} {e : Matrix (Fin k) (Fin k) B}
    {f : Matrix (Fin l) (Fin l) B} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    loopClass T _ (isIdempotentElem_reindex_fromBlocks he hf) =
      loopClass T e he * loopClass T f hf := by
  rw [← mk_eq_loopClass T (isIdempotentElem_reindex_fromBlocks he hf) (u := blockSumGL _
    ((he.isUnit_linearLoop T).unit, (hf.isUnit_linearLoop T).unit)) (by simp [coe_blockSumGL]),
    mk_blockSumGL, loopClass, loopClass]

/-- Conjugate idempotents have loops with the same class. -/
private theorem loopClass_conj {k : ℕ} {e f : Matrix (Fin k) (Fin k) B} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (u : GL (Fin k) B) (hu : u.val * e * u⁻¹.val = f) :
    loopClass T e he = loopClass T f hf := by
  let c := Units.map
    ((ContinuousMap.constRingHom (AddCircle T) B).mapMatrix (m := Fin k)).toMonoidHom u
  have h : loopClass T f hf = mk _ k (c * (he.isUnit_linearLoop T).unit * c⁻¹) :=
    (mk_eq_loopClass T hf (by subst hu; simp [c, linearLoop_units_conj])).symm
  rw [h, map_mul, map_mul, map_inv, mul_comm (mk _ k c), mul_inv_cancel_right, loopClass]

/-- **Equivalent idempotents have loops with the same class**: they are conjugate after adding zero
blocks. -/
private theorem loopClass_eq_of_idempotentEquivalent {k l : ℕ} {e : Matrix (Fin k) (Fin k) B}
    {f : Matrix (Fin l) (Fin l) B} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : IdempotentEquivalent e f) : loopClass T e he = loopClass T f hf := by
  obtain ⟨u, hu⟩ := h.exists_units_conj_fromBlocks_zero
  have key := loopClass_conj T
    (isIdempotentElem_reindex_fromBlocks he (.zero (M₀ := Matrix (Fin l) (Fin l) B)))
    (isIdempotentElem_reindex_fromBlocks .zero hf) (finSumFinEquiv.reindexGL B u) (by
      simp only [← map_inv, Equiv.coe_reindexGL, submatrix_mul_equiv, hu])
  simpa only [loopClass_fromBlocks T he .zero, loopClass_fromBlocks T .zero hf, loopClass_zero,
    mul_one, one_mul] using key

/-- The function `[e] ↦ [(1 - e) + z e]` on the monoid of classes of idempotents. -/
private def loopFun (x : IdempotentMonoid B) : StableComponentGroup C(AddCircle T, B) :=
  IdempotentMonoid.lift (fun e he ↦ loopClass T e he)
    (fun _ _ he hf h ↦ loopClass_eq_of_idempotentEquivalent T he hf h) x

private theorem loopFun_mk {k : ℕ} {e : Matrix (Fin k) (Fin k) B} (he : IsIdempotentElem e) :
    loopFun T (.mk e he) = loopClass T e he :=
  IdempotentMonoid.lift_mk _ _

private theorem loopFun_add (x y : IdempotentMonoid B) :
    loopFun T (x + y) = loopFun T x * loopFun T y := by
  induction x using IdempotentMonoid.ind with | mk k e he => ?_
  induction y using IdempotentMonoid.ind with | mk l f hf => ?_
  rw [IdempotentMonoid.mk_add_mk, ← IdempotentMonoid.mk_submatrix_equiv _ _ finSumFinEquiv.symm]
  simp only [loopFun_mk, loopClass_fromBlocks T he hf]

variable (B) in
/-- **The loop homomorphism.** The homomorphism from the Grothendieck group of idempotent matrices
over a complex topological algebra `B` to the stable component group of the algebra of loops in `B`,
sending the class of an idempotent `e` to the class of the loop `(1 - e) + z e`. -/
def idempotentLoopHom : GrothendieckAddGroup (IdempotentMonoid B) →+
    Additive (StableComponentGroup C(AddCircle T, B)) :=
  GrothendieckAddGroup.lift
    { toFun (x : IdempotentMonoid B) := Additive.ofMul (loopFun T x)
      map_zero' := by
        rw [← IdempotentMonoid.mk_zero (ι := Fin 0), loopFun_mk, loopClass_zero, ofMul_one]
      map_add' x y := by rw [loopFun_add, ofMul_mul] }

variable {T}

/-- The loop homomorphism sends the class of an idempotent matrix `e` to the class of any
invertible matrix `u` of loops with values `(1 - e) + z e`. -/
theorem idempotentLoopHom_of_mk {k : ℕ} {e : Matrix (Fin k) (Fin k) B} (he : IsIdempotentElem e)
    {u : GL (Fin k) C(AddCircle T, B)} (hu : u.val = linearLoop T e) :
    idempotentLoopHom B T (GrothendieckAddGroup.of (IdempotentMonoid.mk e he)) =
      Additive.ofMul (mk _ k u) := by
  rw [idempotentLoopHom, GrothendieckAddGroup.lift_apply_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    loopFun_mk, mk_eq_loopClass T he hu]

/-- **Naturality of the loop homomorphism** in the topological algebra. -/
theorem map_idempotentLoopHom {C : Type*} [Ring C] [TopologicalSpace C] [IsTopologicalRing C]
    [Algebra ℂ C] [ContinuousSMul ℂ C] (φ : B →ₐ[ℂ] C) (hφ : Continuous (φ : B →+* C))
    (x : GrothendieckAddGroup (IdempotentMonoid B)) :
    map ((φ : B →+* C).compLeftContinuous (AddCircle T) hφ)
        (RingHom.continuous_compLeftContinuous _ _ hφ) (idempotentLoopHom B T x).toMul =
      (idempotentLoopHom C T (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp
        (IdempotentMonoid.map (φ : B →+* C).toNonUnitalRingHom)) x)).toMul := by
  suffices h : (MonoidHom.toAdditive (map ((φ : B →+* C).compLeftContinuous (AddCircle T) hφ)
      (RingHom.continuous_compLeftContinuous _ _ hφ))).comp (idempotentLoopHom B T) =
      (idempotentLoopHom C T).comp (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp
        (IdempotentMonoid.map (φ : B →+* C).toNonUnitalRingHom))) from
    congrArg Additive.toMul (DFunLike.congr_fun h x)
  refine GrothendieckAddGroup.addHom_ext (G := Additive (StableComponentGroup C(AddCircle T, C)))
    fun y ↦ ?_
  induction y using IdempotentMonoid.ind with | mk k e he => ?_
  -- Mathlib has no lemma for this coercion.
  have hcoe : ⇑(φ : B →+* C).toNonUnitalRingHom = φ := rfl
  have hu : (Units.map (((φ : B →+* C).compLeftContinuous (AddCircle T) hφ).mapMatrix
      (m := Fin k)).toMonoidHom (he.isUnit_linearLoop T).unit).val =
        linearLoop T (e.map (φ : B →+* C).toNonUnitalRingHom) := by
    simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      RingHom.mapMatrix_apply, IsUnit.unit_spec, hcoe] using linearLoop_map φ hφ e
  simp only [AddMonoidHom.comp_apply, GrothendieckAddGroup.lift_apply_of, IdempotentMonoid.map_mk]
  rw [idempotentLoopHom_of_mk he (he.isUnit_linearLoop T).unit_spec,
    idempotentLoopHom_of_mk _ hu]
  simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, map_mk]

/-- The loops of idempotents have the value `1` at the base point, so their classes vanish under
evaluation at the base point. -/
@[simp]
theorem map_evalRingHom_idempotentLoopHom (x : GrothendieckAddGroup (IdempotentMonoid B)) :
    map (FunLike.evalRingHom C(AddCircle T, B) 0) (ContinuousMap.continuous_evalRingHom 0)
      (idempotentLoopHom B T x).toMul = 1 := by
  suffices h : (MonoidHom.toAdditive (map (FunLike.evalRingHom C(AddCircle T, B) 0)
      (ContinuousMap.continuous_evalRingHom 0))).comp (idempotentLoopHom B T) = 0 from
    congrArg Additive.toMul (DFunLike.congr_fun h x)
  refine GrothendieckAddGroup.addHom_ext (G := Additive (StableComponentGroup B)) fun y ↦ ?_
  induction y using IdempotentMonoid.ind with | mk k e he => ?_
  rw [AddMonoidHom.comp_apply, idempotentLoopHom_of_mk he (he.isUnit_linearLoop T).unit_spec]
  simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, map_mk, zero_apply]
  rw [← ofMul_one, ← map_one (mk B k)]
  refine congrArg _ (congrArg _ (Units.ext ?_))
  simp

/-- The class of the scalar loop `zᴺ` of size `m`, for an integer `N`, is the image of `N • [1ₘ]`
under the loop homomorphism. -/
theorem mk_scalar_fourierUnit (m : ℕ) (N : ℤ) :
    mk _ m (GeneralLinearGroup.scalar (Fin m) (AddCircle.fourierUnit B N)) =
      (idempotentLoopHom B T (N • GrothendieckAddGroup.of
        (IdempotentMonoid.mk (1 : Matrix (Fin m) (Fin m) B) .one))).toMul := by
  have h1 : (GeneralLinearGroup.scalar (Fin m) (AddCircle.fourierUnit B 1)).val =
      linearLoop T 1 := by
    rw [linearLoop_one, GeneralLinearGroup.coe_scalar, scalar_apply]
  rw [map_zsmul, idempotentLoopHom_of_mk .one h1]
  simp only [toMul_zsmul, toMul_ofMul, ← map_zpow, AddCircle.fourierUnit_one_zpow]

/-- A matrix of loops joined to the loop of an idempotent `e` has the image of `[e]` as its
class. -/
private theorem mk_eq_idempotentLoopHom_of_joined {n : ℕ} {e : Matrix (Fin n) (Fin n) B}
    (he : IsIdempotentElem e) {u : GL (Fin n) C(AddCircle T, B)}
    (hu : ∀ v : GL (Fin n) C(AddCircle T, B), v.val = linearLoop T e → Joined u v) :
    mk _ n u =
      (idempotentLoopHom B T (GrothendieckAddGroup.of (IdempotentMonoid.mk e he))).toMul := by
  have hv := (he.isUnit_linearLoop T).unit_spec
  rw [idempotentLoopHom_of_mk he hv, toMul_ofMul, mk_eq_mk_of_joined (hu _ hv)]

end Topological

section Banach

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] {T : ℝ} [Fact (0 < T)]

open scoped Matrix.Norms.Operator in
/-- **The class of an invertible linear loop** `c (1 + (z - 1) y)`, for `c` an invertible matrix
over `B`: it is the product of the class of the constant loop `c` and of the class of the loop of
the idempotent `TauCeti.linearLoopIdempotent y`. -/
theorem mk_eq_map_constRingHom_mul_idempotentLoopHom {n : ℕ} {P : GL (Fin n) C(AddCircle T, B)}
    {c : GL (Fin n) B} {y : Matrix (Fin n) (Fin n) B}
    (hP : ∀ x, P.val.map (FunLike.evalRingHom _ x) =
      c.val * (1 + (AddCircle.fourier 1 x - 1) • y)) :
    mk _ n P =
      map (ContinuousMap.constRingHom (AddCircle T) B) ContinuousMap.continuous_constRingHom
          (mk B n c) *
        (idempotentLoopHom B T (GrothendieckAddGroup.of
          (IdempotentMonoid.mk _ (isIdempotentElem_linearLoopIdempotent y)))).toMul := by
  let κ := Units.map
    ((ContinuousMap.constRingHom (AddCircle T) B).mapMatrix (m := Fin n)).toMonoidHom
  have hy : (κ c⁻¹ * P).val = linearLoop T y := by
    refine ext_map_evalRingHom fun x ↦ ?_
    have hκ : (κ c⁻¹).val.map (FunLike.evalRingHom _ x) = c⁻¹.val := by ext; simp [κ]
    rw [Units.val_mul, Matrix.map_mul, hκ, hP, linearLoop_map_evalRingHom,
      Units.inv_mul_cancel_left]
  rw [← mk_eq_idempotentLoopHom_of_joined (isIdempotentElem_linearLoopIdempotent y)
    fun v hv ↦ joined_linearLoop_linearLoopIdempotent hy hv, map_mk, ← map_mul]
  simp [κ]

/-- **Every class of loops is the product of a constant class and the class of a loop of
idempotents.** -/
theorem exists_eq_map_constRingHom_mul_idempotentLoopHom
    (x : StableComponentGroup C(AddCircle T, B)) :
    ∃ (c : StableComponentGroup B) (k : GrothendieckAddGroup (IdempotentMonoid B)),
      x = map (ContinuousMap.constRingHom (AddCircle T) B) ContinuousMap.continuous_constRingHom c *
        (idempotentLoopHom B T k).toMul := by
  obtain ⟨m, N, n, a, b, P, hP, hPx⟩ := exists_mk_scalar_fourierUnit_mul_eq_mk_linear x
  -- Divide the linear loop `a + z b` by its value `a + b` at the base point.
  let ev : C(AddCircle T, B) →+* B := FunLike.evalRingHom (β := fun _ ↦ B) C(AddCircle T, B) 0
  let c : GL (Fin n) B := Units.map (ev.mapMatrix (m := Fin n)).toMonoidHom P
  have hc : (c : Matrix (Fin n) (Fin n) B) = a + b := by ext i j; simp [c, ev, hP]
  have hP' (x : AddCircle T) : P.val.map (FunLike.evalRingHom _ x) =
      c.val * (1 + (AddCircle.fourier 1 x - 1) • (c⁻¹.val * b)) := by
    rw [mul_add, mul_one, mul_smul_comm, Units.mul_inv_cancel_left]
    ext i j
    simp [hc, hP, sub_smul]
  obtain ⟨k, hk⟩ : ∃ k, mk _ n P =
      map (ContinuousMap.constRingHom (AddCircle T) B) ContinuousMap.continuous_constRingHom
        (mk B n c) * (idempotentLoopHom B T k).toMul :=
    ⟨_, mk_eq_map_constRingHom_mul_idempotentLoopHom hP'⟩
  refine ⟨mk B n c, k - N • GrothendieckAddGroup.of
    (IdempotentMonoid.mk (1 : Matrix (Fin m) (Fin m) B) .one), ?_⟩
  rw [map_sub, toMul_sub, ← natCast_zsmul, ← mk_scalar_fourierUnit, ← mul_div_assoc,
    eq_div_iff_mul_eq', mul_comm x, hPx, hk]

end Banach

end StableComponentGroup

end TauCeti
