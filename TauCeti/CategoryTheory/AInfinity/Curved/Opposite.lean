/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Curved.Opposite
public import TauCeti.CategoryTheory.AInfinity.Curved.Basic
public import TauCeti.CategoryTheory.AInfinity.Opposite

/-!
# The opposite of a curved A-infinity category

The **opposite** of a curved `A∞` category `𝒞` on a graded linear quiver `C` is the curved `A∞`
category on the opposite quiver `Cᵒᵖ`, whose morphisms `op X ⟶ op Y` are the morphisms `Y ⟶ X`
of `𝒞`, whose operations read their inputs in the reverse order, and whose curvature at `op X` is
the negative `-m₀(X)` of the curvature of `X`. On a composable string of homogeneous morphisms of
degrees `d₀, …, dₙ₋₁` of `Cᵒᵖ`, `n ≥ 1`,

`mₙᵒᵖ(x₀, …, xₙ₋₁) = (-1) ^ (∑_{i < j} dᵢ dⱼ + (n - 1).choose 2) • mₙ(xₙ₋₁, …, x₀)`,

as for the opposite `TauCeti.AInfinityCategory.op` of an uncurved `A∞` category. The sign of the
curvature is forced by the arity-one identity: for `a : X ⟶ Y`, read as `op Y ⟶ op X`, the
identity `m₁(m₁(a)) = m₂(a, m₀(X)) - m₂(m₀(Y), a)` of `𝒞` becomes
`m₁ᵒᵖ(m₁ᵒᵖ(a)) = m₂ᵒᵖ(a, -m₀(Y)) - m₂ᵒᵖ(-m₀(X), a)` in the opposite. This is the many-object form
of the opposite of a curved `A∞` algebra (`TauCeti.CurvedAInfinityAlgebra.op`).

The curved Stasheff identities of the opposite are checked on the total module of morphisms of
`C`: there the operations of positive arity are the opposite operations
`TauCeti.AInfinity.opOperation`, whose Stasheff sums and curvature insertions on a composable
string of `Cᵒᵖ` are, up to a sign, those of `𝒞` on the reversed string, which is composable in
`C` (`TauCeti.AInfinity.stasheffSum_opOperation`,
`TauCeti.AInfinity.curvatureInsertionSum_opOperation`).

## Main definitions

* `TauCeti.CurvedAInfinityCategory.op`: the opposite of a curved `A∞` category.

## Main results

* `TauCeti.CurvedAInfinityCategory.curvature_op`: the curvature of the opposite at `op X` is
  `-m₀(X)`.
* `TauCeti.CurvedAInfinityCategory.op_m_apply`: the operations of the opposite on homogeneous
  morphisms are the reversed operations of `𝒞`, with the opposite sign.
* `TauCeti.CurvedAInfinityCategory.op_m_one_apply`: the opposite has the same unary operation.
* `TauCeti.CurvedAInfinityCategory.endAlgebra_op`: the endomorphism algebra of `op X` in the
  opposite is the opposite of the endomorphism algebra of `X`.
* `TauCeti.AInfinityCategory.toCurvedAInfinityCategory_op`: on uncurved `A∞` categories, the
  curved opposite is the uncurved one.

## References

* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Section 3.2, for curved
  (filtered) `A∞` algebras.
* B. Keller, *Introduction to A-infinity algebras and modules*, Sections 3.1 and 7.1, for the
  operations and signs of `A∞` categories.
-/

public section

open Opposite

namespace TauCeti

universe u v w

open GradedLinearQuiver AInfinity

namespace CurvedAInfinityCategory

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]
  (𝒞 : CurvedAInfinityCategory R C)

/-- The operations of the opposite: the opposite operations of `𝒞` on the total module of
morphisms of `C`, transported to that of `Cᵒᵖ`. -/
private noncomputable def opOperation (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R Cᵒᵖ) (TotalHom R Cᵒᵖ) :=
  (opTotalHomEquiv R C).toLinearMap.compMultilinearMap
    ((AInfinity.opOperation (totalGrading R C) 𝒞.m n).compLinearMap
      fun _ ↦ (opTotalHomEquiv R C).symm.toLinearMap)

/-- On the total module of morphisms of `C`, the operations of the opposite are the opposite
operations of `𝒞`. -/
private theorem symm_opOperation_apply {n : ℕ} (x : Fin n → TotalHom R Cᵒᵖ) :
    (opTotalHomEquiv R C).symm (𝒞.opOperation n x) =
      AInfinity.opOperation (totalGrading R C) 𝒞.m n fun i ↦ (opTotalHomEquiv R C).symm (x i) := by
  simp [opOperation]

/-- The operations of the opposite on homogeneous inputs. -/
private theorem opOperation_apply {n : ℕ} (d : ℕ → ℤ) (x : Fin n → TotalHom R Cᵒᵖ)
    (hx : ∀ i : Fin n, x i ∈ (totalGrading R Cᵒᵖ).piece (d i)) :
    𝒞.opOperation n x = negOnePowCast R (AInfinity.opExp n d) • reverseOperation (𝒞.m n) x := by
  rw [← (opTotalHomEquiv R C).symm.injective.eq_iff, symm_opOperation_apply,
    AInfinity.opOperation_apply d _ fun i ↦ ?_, reverseOperation_apply, map_smul,
    LinearEquiv.symm_apply_apply]
  rw [← opTotalHomEquiv_mem_totalGrading_piece_iff, LinearEquiv.apply_symm_apply]
  exact hx i

/-- The curved Stasheff identities of the opposite on a homogeneous composable string of `Cᵒᵖ`.
On the total module of morphisms of `C`, its Stasheff sum and curvature insertions are, up to the
opposite sign of the word, those of `𝒞` on the reversed string, which is composable in `C`, with
the curvature `-(-m₀(X)) = m₀(X)` inserted. -/
private theorem stasheff_opOperation (n : ℕ) (X : ℕ → Cᵒᵖ) (d : ℕ → ℤ)
    (x : ℕ → TotalHom R Cᵒᵖ)
    (hX : ∀ i < n, x i ∈ LinearMap.range (homInclusion (R := R) (X (i + 1)) (X i)))
    (hd : ∀ i < n, x i ∈ (totalGrading R Cᵒᵖ).piece (d i)) :
    stasheffSum 𝒞.opOperation d x n +
        curvatureInsertionSum 𝒞.opOperation x
          (fun p ↦ homInclusion (X p) (X p) (-𝒞.curvature (unop (X p)))) n = 0 := by
  let e := (opTotalHomEquiv R C).symm
  have he (k : ℕ) (y : Fin k → TotalHom R Cᵒᵖ) :
      e.toLinearMap (𝒞.opOperation k y) =
        AInfinity.opOperation (totalGrading R C) 𝒞.m k fun i ↦ e.toLinearMap (y i) :=
    𝒞.symm_opOperation_apply y
  apply e.injective
  rw [map_add, map_zero, ← LinearEquiv.coe_coe, map_stasheffSum _ _ _ e.toLinearMap _ he,
    map_curvatureInsertionSum _ _ e.toLinearMap _ he]
  simp only [LinearEquiv.coe_coe, e, opTotalHomEquiv_symm_homInclusion, map_neg]
  -- The inputs, on the total module of morphisms of `C`.
  have hy : ∀ i < n, e (x i) ∈ (totalGrading R C).piece (d i) := fun i hi ↦ by
    rw [← opTotalHomEquiv_mem_totalGrading_piece_iff, LinearEquiv.apply_symm_apply]
    exact hd i hi
  have hc (p : ℕ) : -homInclusion (unop (X p)) (unop (X p)) (𝒞.curvature (unop (X p))) ∈
      (totalGrading R C).piece 2 :=
    neg_mem ((homInclusion_mem_totalGrading_piece_iff _ _).2 (𝒞.curvature_mem _))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- Arity zero: `m₁(-m₀(X)) = 0`.
    let w := homInclusion (unop (X 0)) (unop (X 0)) (𝒞.curvature (unop (X 0)))
    have h : (fun i : Fin 1 ↦ ![-w] i.rev) = Function.update ![w] 0 ((-1 : R) • w) := by
      ext i
      fin_cases i
      simp
    rw [stasheffSum_zero, curvatureInsertionSum_zero, zero_add,
      AInfinity.opOperation_apply (fun _ ↦ 2) ![-w] fun i ↦ by fin_cases i; exact hc 0, h,
      MultilinearMap.map_update_smul]
    have hw : Function.update ![w] 0 w = ![w] := by
      ext i
      fin_cases i
      rfl
    simp [hw, w]
  rw [AInfinity.stasheffSum_opOperation 𝒞.m_degree n d _ hy,
    AInfinity.curvatureInsertionSum_opOperation hn d _ hy _ fun p _ ↦ hc p, ← smul_add]
  -- The reversed string is a composable string of `C`.
  have h := 𝒞.stasheff n (fun i ↦ unop (X (n - i))) (fun i ↦ d (n - 1 - i))
    (fun i ↦ e (x (n - 1 - i))) (fun i hi ↦ ?_) fun i hi ↦ hy _ (by omega)
  · simp only [neg_neg]
    rw [h, smul_zero]
  · rw [show n - (i + 1) = n - 1 - i by omega, show n - i = n - 1 - i + 1 by omega]
    obtain ⟨f, hf⟩ := hX (n - 1 - i) (by omega)
    exact ⟨f, by rw [← hf, opTotalHomEquiv_symm_homInclusion]⟩

/-- The **opposite** of a curved `A∞` category: the curved `A∞` category on the opposite quiver
`Cᵒᵖ` whose curvature at `op X` is `-m₀(X)`, and whose operation of positive arity `n` on
homogeneous inputs of degrees `d` is `(-1) ^ opExp n d` times the operation of `𝒞` on the
reversed inputs. -/
noncomputable def op : CurvedAInfinityCategory R Cᵒᵖ where
  m := 𝒞.opOperation
  m_zero := MultilinearMap.ext fun x ↦ (opTotalHomEquiv R C).symm.injective <| by
    rw [symm_opOperation_apply, AInfinity.opOperation_zero, 𝒞.m_zero]
    simp
  m_degree n hn := by
    refine MultilinearMap.isHomogeneous_def.2 fun d x hx ↦ ?_
    have h := (AInfinity.isHomogeneous_opOperation (𝒞.m_degree n hn)).map_mem d
      (fun i ↦ (opTotalHomEquiv R C).symm (x i)) fun i ↦ by
        rw [← opTotalHomEquiv_mem_totalGrading_piece_iff, LinearEquiv.apply_symm_apply]
        exact hx i
    rwa [← symm_opOperation_apply, ← opTotalHomEquiv_mem_totalGrading_piece_iff,
      LinearEquiv.apply_symm_apply] at h
  isPathCompatible_m_of_pos n _ := by
    have hr := (𝒞.isPathCompatible_m n).reverse
    refine isPathCompatible_of_homogeneous (fun X x d hx ↦ ?_) fun s t x d hx i j hij hne ↦ ?_
    · rw [𝒞.opOperation_apply (fun k ↦ if h : k < n then d ⟨k, h⟩ else 0) _
        fun i ↦ by simpa using hx i]
      exact Submodule.smul_mem _ _ (hr.mem_range_homInclusion X x)
    · rw [𝒞.opOperation_apply (fun k ↦ if h : k < n then d ⟨k, h⟩ else 0) _
        fun i ↦ by simpa using hx i, hr.eq_zero_of_ne s t x i j hij hne, smul_zero]
  curvature X := -𝒞.curvature (unop X)
  curvature_mem X := neg_mem (𝒞.curvature_mem (unop X))
  stasheff := 𝒞.stasheff_opOperation

/-- **The curvature of the opposite** at `op X` is the negative `-m₀(X)` of the curvature of
`X`. -/
@[simp]
theorem curvature_op (X : C) : 𝒞.op.curvature (Opposite.op X) = -𝒞.curvature X := (rfl)

/-- **The operations of the opposite** on homogeneous morphisms of degrees `d`: the operation of
`𝒞` on the reversed inputs, with the sign `(-1) ^ opExp n d`. -/
theorem op_m_apply {n : ℕ} (d : ℕ → ℤ) (x : Fin n → TotalHom R Cᵒᵖ)
    (hx : ∀ i : Fin n, x i ∈ (totalGrading R Cᵒᵖ).piece (d i)) :
    𝒞.op.m n x = negOnePowCast R (AInfinity.opExp n d) •
      opTotalHomEquiv R C (𝒞.m n fun i ↦ (opTotalHomEquiv R C).symm (x i.rev)) := by
  rw [← reverseOperation_apply]
  exact 𝒞.opOperation_apply d x hx

/-- **The opposite has the same unary operation**, along the identification of the total modules
of morphisms. -/
theorem op_m_one_apply (x : Fin 1 → TotalHom R Cᵒᵖ) :
    𝒞.op.m 1 x = opTotalHomEquiv R C (𝒞.m 1 fun i ↦ (opTotalHomEquiv R C).symm (x i)) := by
  refine MultilinearMap.congr_fun (InternalGrading.multilinearMap_ext_nat (totalGrading R Cᵒᵖ)
    (g := (opTotalHomEquiv R C).toLinearMap.compMultilinearMap
      ((𝒞.m 1).compLinearMap fun _ ↦ (opTotalHomEquiv R C).symm.toLinearMap))
    fun d y hy ↦ ?_) x
  rw [op_m_apply 𝒞 d y hy, opExp_one, negOnePowCast_zero, one_smul]
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
    LinearEquiv.coe_coe]
  congr 2
  funext i
  rw [Subsingleton.elim i.rev i]

/-- The endomorphism algebra of `op X` in the opposite is the opposite of the endomorphism algebra
of `X`: the morphisms `op X ⟶ op X` are the morphisms `X ⟶ X`. -/
@[simp]
theorem endAlgebra_op (X : C) : 𝒞.op.endAlgebra (Opposite.op X) = (𝒞.endAlgebra X).op := by
  refine CurvedAInfinityAlgebra.ext (by simp) (funext fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext y
    simp
  refine InternalGrading.multilinearMap_ext_nat (grading (R := R) X X) fun d y hy ↦ ?_
  apply homInclusion_injective X X
  -- Both sides are the reversed operation of `𝒞` on the included endomorphisms of `X`.
  have hl := 𝒞.op.homInclusion_endAlgebra_m (Opposite.op X) hn y
  rw [op_m_apply 𝒞 d _ fun i ↦ (homInclusion_mem_totalGrading_piece_iff _ _).2 (hy i)] at hl
  have hr := congrArg (homInclusion X X)
    ((𝒞.endAlgebra X).op_m_apply hn.ne' d y (by simpa using hy))
  rw [map_smul, 𝒞.homInclusion_endAlgebra_m X hn] at hr
  have hinc (z : homModule (R := R) X X) : homInclusion X X z =
      (opTotalHomEquiv R C).symm (homInclusion (Opposite.op X) (Opposite.op X) z) :=
    (opTotalHomEquiv_symm_homInclusion _ _ _).symm
  rw [hr, hinc, hl, map_smul, LinearEquiv.symm_apply_apply]
  simp only [opTotalHomEquiv_symm_homInclusion]

end CurvedAInfinityCategory

namespace AInfinityCategory

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]

/-- **The curved opposite extends the uncurved one**: the opposite of an uncurved `A∞` category,
regarded as a curved one of zero curvature, is its opposite as a curved `A∞` category. -/
@[simp]
theorem toCurvedAInfinityCategory_op (𝒞 : AInfinityCategory R C) :
    𝒞.op.toCurvedAInfinityCategory = 𝒞.toCurvedAInfinityCategory.op := by
  refine CurvedAInfinityCategory.ext (funext fun n ↦ ?_) (funext fun X ↦ ?_)
  · refine InternalGrading.multilinearMap_ext_nat (totalGrading R Cᵒᵖ) fun d x hx ↦ ?_
    rw [toCurvedAInfinityCategory_m, op_m_apply 𝒞 d x hx,
      CurvedAInfinityCategory.op_m_apply _ d x hx, toCurvedAInfinityCategory_m]
  · rw [curvature_toCurvedAInfinityCategory, ← Opposite.op_unop X,
      CurvedAInfinityCategory.curvature_op, curvature_toCurvedAInfinityCategory, neg_zero]

end AInfinityCategory

end TauCeti
