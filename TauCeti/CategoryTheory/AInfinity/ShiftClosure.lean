/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AInfinity.Induced
public import TauCeti.CategoryTheory.Graded.ShiftClosure

/-!
# Formal shifts of an A-infinity category

First regrade each object by an integer `σ X`. On raw maps the operation of arity `n` ending
at `Y` acquires the sign `(-1)^(n * σ Y)`: moving the target shift past the operation of degree
`2 - n` gives this parity. In the Stasheff relation, the inner target shift cancels against
the change of Koszul sign on the prefix. This leaves the same sign on every term.

Applying this construction to the category induced along `C × ℤ → C` gives Keller's
shift closure. Distinct formal shifts remain distinct objects even when they have the same
underlying object. Let `f : X[r] ⟶ Y[s]` have shifted degree `p` and `g : Y[s] ⟶ Z[t]`
have shifted degree `q`. On normalized representatives, the differential of `f` carries
`(-1)^(s - r)` and the composite `g ∘ f` in Keller's order carries `(-1)^((s - r) * q)`.
In Mathlib's order, braiding the inputs changes the composition sign to
`(-1)^((t - s) * (p + s - r))`.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, §7.6.
* The normalization and its transport laws follow the DG formulas
  `TauCeti.DGShiftClosure.shiftCochainEquiv_v`, `TauCeti.DGShiftClosure.dgHomEquiv_dgDifferential`,
  `TauCeti.DGShiftClosure.dgHomEquiv_negOnePow_smul_dgComp` and
  `TauCeti.DGShiftClosure.dgHomEquiv_dgComp`.
-/

public section

namespace TauCeti

universe u v w

open GradedLinearQuiver AInfinity
open _root_.MultilinearMap (evalNat evalNat_def evalNat_replaceBlock_smul)

variable {C : Type u}

namespace GradedLinearQuiver.RegradedQuiver

variable (σ : C → ℤ) {R : Type w} [CommRing R] [GradedLinearQuiver.{u, v, w} R C]

variable (𝒞 : AInfinityCategory R C)

private noncomputable def operation (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) (TotalHom R C) :=
  (targetSign σ R n).compMultilinearMap (𝒞.m n)

private theorem operation_zero : operation σ 𝒞 0 = 0 := by
  rw [operation, 𝒞.m_zero, LinearMap.compMultilinearMap_zero]

private theorem isPathCompatible_operation (n : ℕ) :
    IsPathCompatible (id : C → C) (operation σ 𝒞 n) := by
  refine ⟨fun X x ↦ ?_, fun s t x i j hij hne ↦ ?_⟩
  · have h := (𝒞.isPathCompatible_m n).mem_range_homInclusion X x
    rw [operation, LinearMap.compMultilinearMap_apply, targetSign_apply σ n h]
    exact Submodule.smul_mem _ _ h
  · rw [operation, LinearMap.compMultilinearMap_apply,
      (𝒞.isPathCompatible_m n).eq_zero_of_ne s t x i j hij hne, map_zero]

private noncomputable def shiftedOperation (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R (RegradedQuiver σ))
      (TotalHom R (RegradedQuiver σ)) :=
  (totalHomEquiv σ R).symm.toLinearMap.compMultilinearMap
    ((operation σ 𝒞 n).compLinearMap fun _ ↦ (totalHomEquiv σ R).toLinearMap)

private theorem totalHomEquiv_shiftedOperation (n : ℕ)
    (x : Fin n → TotalHom R (RegradedQuiver σ)) :
    totalHomEquiv σ R (shiftedOperation σ 𝒞 n x) =
      operation σ 𝒞 n (fun i ↦ totalHomEquiv σ R (x i)) := by
  simp [shiftedOperation]

private theorem shiftedOperation_zero : shiftedOperation σ 𝒞 0 = 0 := by
  refine MultilinearMap.ext fun x ↦ (totalHomEquiv σ R).injective ?_
  simp only [totalHomEquiv_shiftedOperation, operation_zero, _root_.zero_apply, map_zero]

private theorem isPathCompatible_shiftedOperation (n : ℕ) :
    IsPathCompatible (id : RegradedQuiver σ → RegradedQuiver σ) (shiftedOperation σ 𝒞 n) := by
  -- After transporting the inclusions, we can reuse the same paths and inputs.
  -- The object synonym changes neither the vertices nor the raw hom modules.
  constructor
  · intro X x
    rw [← totalHomEquiv_mem_range_homInclusion_iff, totalHomEquiv_shiftedOperation]
    simp only [totalHomEquiv_homInclusion]
    exact (isPathCompatible_operation σ 𝒞 n).mem_range_homInclusion X x
  · intro s t x i j hij hne
    apply (totalHomEquiv σ R).injective
    simp only [totalHomEquiv_shiftedOperation, totalHomEquiv_homInclusion, map_zero]
    exact (isPathCompatible_operation σ 𝒞 n).eq_zero_of_ne s t x i j hij hne

private theorem isHomogeneous_shiftedOperation (n : ℕ) :
    MultilinearMap.IsHomogeneous (shiftedOperation σ 𝒞 n)
      (fun _ ↦ (totalGrading R (RegradedQuiver σ)).piece)
      (totalGrading R (RegradedQuiver σ)).piece (2 - n) := by
  rcases n with _ | n
  · rw [shiftedOperation_zero]
    exact MultilinearMap.isHomogeneous_def.2 fun _ _ _ ↦ zero_mem _
  refine MultilinearMap.isHomogeneous_def.2 fun d y hy ↦
    multilinearMap_apply_mem_of_mem_totalGrading_piece (C := RegradedQuiver σ)
      (fun s t x hx ↦ ?_) hy
  simp only [grading_piece] at hx
  have hc := isPathCompatible_shiftedOperation σ 𝒞 (n + 1)
  by_cases h : ∀ j : Fin n, t j.succ = s j.castSucc
  · have hm := (𝒞.isPathCompatible_m _).mem_range_homInclusion_of_chain s t x h rfl rfl
    rw [mem_totalGrading_piece_iff σ (hc.mem_range_homInclusion_of_chain s t x h rfl rfl),
      totalHomEquiv_shiftedOperation]
    simp only [totalHomEquiv_homInclusion, id_eq]
    rw [operation, LinearMap.compMultilinearMap_apply, targetSign_apply σ _ hm]
    refine Submodule.smul_mem _ _ ?_
    have he : ∑ i, (d i + (σ (t i) - σ (s i))) =
        ∑ i, d i + (σ (t 0) - σ (s (Fin.last n))) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Fin.sum_univ_succ (fun i ↦ σ (t i)), Fin.sum_univ_castSucc (fun i ↦ σ (s i))]
      simp_rw [h]
      abel
    have hd := 𝒞.m_mem_totalGrading_piece (fun i ↦ d i + (σ (t i) - σ (s i)))
      (fun i ↦ homInclusion (C := C) (s i) (t i) (x i))
      fun i ↦ (homInclusion_mem_totalGrading_piece_iff _ _).2 (hx i)
    rw [he, add_right_comm] at hd
    exact hd
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [hc.eq_zero_of_ne s t x j.castSucc j.succ rfl hj]
    exact zero_mem _

private theorem eval_operation {k : ℕ} {a b : ℕ → C} {x : ℕ → TotalHom R C}
    (hx : ∀ i < k, x i ∈ LinearMap.range (homInclusion (R := R) (a i) (b i))) :
    evalNat (operation σ 𝒞 k) x = negOnePowCast R (k * σ (b 0)) • evalNat (𝒞.m k) x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [operation_zero, 𝒞.m_zero, evalNat_def, _root_.zero_apply, smul_zero]
  have h := targetSign_apply σ k
    ((𝒞.isPathCompatible_m k).evalNat_mem_range_homInclusion_of_pos hk hx)
  simpa only [id_eq, evalNat_def, operation, LinearMap.compMultilinearMap_apply] using h

-- For prefix degree d and target shifts u (outer) and v (inner), the two
-- exponents differ by twice the difference of the shifts.
private theorem even_stasheffExponent_sub (p s t d u v : ℤ) :
    Even ((p + s * t + (2 - s) * d + ((p + 1 + t) * u + s * v)) -
      ((p + s + t + 1) * u + (p + s * t + (2 - s) * (d + (u - v))))) :=
  ⟨v - u, by ring⟩

private theorem stasheffTerm_operation (X : ℕ → C) (d : ℕ → ℤ) (x : ℕ → TotalHom R C) {n p s : ℕ}
    (hx : ∀ i < n, x i ∈ LinearMap.range (homInclusion (R := R) (X (i + 1)) (X i)))
    (hps : p + s ≤ n) :
    stasheffTerm (operation σ 𝒞) d x p s (n - p - s) =
      negOnePowCast R (((n : ℤ) + 1) * σ (X 0)) •
        stasheffTerm 𝒞.m (fun i ↦ d i + (σ (X i) - σ (X (i + 1)))) x p s (n - p - s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [stasheffTerm_eq_zero_of_inner_eq_zero _ _ _ (operation_zero σ 𝒞),
      stasheffTerm_eq_zero_of_inner_eq_zero _ _ _ 𝒞.m_zero, smul_zero]
  have hb (j : ℕ) (hj : j < s) := hx (p + j) (by omega)
  have hi := (isPathCompatible_operation σ 𝒞 s).evalNat_mem_range_homInclusion_of_pos
    (z := fun j ↦ x (p + j)) (a := fun j ↦ X (p + j + 1)) (b := fun j ↦ X (p + j)) hs hb
  rw [show p + (s - 1) = p + s - 1 by omega, add_zero] at hi
  have ho := eval_operation σ 𝒞 (replaceBlock_mem_range_homInclusion
    (a := fun i ↦ X (i + 1)) (b := X) hx hi hps)
  have hj := eval_operation σ 𝒞 (a := fun j ↦ X (p + j + 1)) (b := fun j ↦ X (p + j)) hb
  rw [replaceBlock_zero] at ho
  rw [add_zero] at hj
  rw [stasheffTerm_def, stasheffTerm_def, ho, hj, evalNat_replaceBlock_smul _ _ _ (by omega)]
  -- The change of degree on the prefix telescopes from the outer to the inner target.
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun i ↦ σ (X i))]
  simp only [smul_smul, ← negOnePowCast_add]
  congr 1
  apply negOnePowCast_eq_of_even_sub
  rw [show (n : ℤ) = (p : ℤ) + s + ((n - p - s : ℕ) : ℤ) by omega]
  simp only [Nat.cast_add, Nat.cast_one]
  exact even_stasheffExponent_sub _ _ _ _ _ _

private theorem stasheffSum_operation (X : ℕ → C) (d : ℕ → ℤ) (x : ℕ → TotalHom R C) {n : ℕ}
    (hx : ∀ i < n, x i ∈ LinearMap.range (homInclusion (R := R) (X (i + 1)) (X i))) :
    stasheffSum (operation σ 𝒞) d x n =
      negOnePowCast R (((n : ℤ) + 1) * σ (X 0)) •
        stasheffSum 𝒞.m (fun i ↦ d i + (σ (X i) - σ (X (i + 1)))) x n := by
  simp only [stasheffSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hp
  rw [Finset.mem_Icc] at hs
  exact stasheffTerm_operation σ 𝒞 X d x hx (by omega)

private theorem stasheffSum_shiftedOperation (n : ℕ) (d : ℕ → ℤ)
    (x : ℕ → TotalHom R (RegradedQuiver σ))
    (hx : ∀ i < n, x i ∈ (totalGrading R (RegradedQuiver σ)).piece (d i)) :
    stasheffSum (shiftedOperation σ 𝒞) d x n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact stasheffSum_zero _ _ _
  refine stasheffSum_eq_zero_of_isPathCompatible (C := RegradedQuiver σ)
    (fun k _ ↦ isHomogeneous_shiftedOperation σ 𝒞 k)
    (fun k _ ↦ isPathCompatible_shiftedOperation σ 𝒞 k) hn ?_ d x hx
  intro X e y hy he
  let E := totalHomEquiv σ R
  have hy' (i : ℕ) (hi : i < n) :
      E (y i) ∈ LinearMap.range (homInclusion (R := R) (C := C) (X (i + 1)) (X i)) :=
    (totalHomEquiv_mem_range_homInclusion_iff σ _ _ _).2 (hy i hi)
  have h := 𝒞.stasheff n (fun i ↦ e i + (σ (X i) - σ (X (i + 1))))
    (fun i ↦ E (y i)) fun i hi ↦ by
      rw [𝒞.grading_eq]
      exact (mem_totalGrading_piece_iff σ (hy i hi)).1 (he i hi)
  apply E.injective
  rw [← LinearEquiv.coe_toLinearMap, map_stasheffSum _ e y E.toLinearMap (operation σ 𝒞)
    (totalHomEquiv_shiftedOperation σ 𝒞), map_zero, LinearEquiv.coe_toLinearMap]
  rw [stasheffSum_operation σ 𝒞 X e _ hy', h, smul_zero]

private noncomputable def algebra : AInfinityAlgebra R (TotalHom R (RegradedQuiver σ)) :=
  AInfinityAlgebra.ofStasheff (totalGrading R (RegradedQuiver σ)) (shiftedOperation σ 𝒞)
    (shiftedOperation_zero σ 𝒞) (fun n _ ↦ isHomogeneous_shiftedOperation σ 𝒞 n) _
    (isSuspension_suspensionTaylor _ _) (fun n _ ↦ stasheffSum_shiftedOperation σ 𝒞 n)

end GradedLinearQuiver.RegradedQuiver

namespace AInfinityCategory

open RegradedQuiver

variable {R : Type w} [CommRing R] [GradedLinearQuiver.{u, v, w} R C]
  (𝒞 : AInfinityCategory R C) (σ : C → ℤ)

/-- Regrade an A-infinity category by shifting each object by the specified integer. -/
noncomputable def regrade : AInfinityCategory R (RegradedQuiver σ) where
  toAInfinityAlgebra := algebra σ 𝒞
  grading_eq := AInfinityAlgebra.ofStasheff_grading _ _ _ _ _ _ _
  isPathCompatible_m_of_pos n _ := by
    rw [algebra, AInfinityAlgebra.ofStasheff_m]
    exact isPathCompatible_shiftedOperation σ 𝒞 n

private theorem regrade_m : (𝒞.regrade σ).m = shiftedOperation σ 𝒞 :=
  AInfinityAlgebra.ofStasheff_m _ _ _ _ _ _ _

private theorem totalHomEquiv_regrade_m (n : ℕ) (x : Fin n → TotalHom R (RegradedQuiver σ)) :
    totalHomEquiv σ R ((𝒞.regrade σ).m n x) =
      targetSign σ R n (𝒞.m n fun i ↦ totalHomEquiv σ R (x i)) := by
  rw [regrade_m, totalHomEquiv_shiftedOperation, operation, LinearMap.compMultilinearMap_apply]

/-- On each output summand, the regraded operation carries the sign of the target shift.
The inputs can be arbitrary total morphisms. -/
theorem homProjection_regrade_m (n : ℕ) (X Y : RegradedQuiver σ)
    (x : Fin n → TotalHom R (RegradedQuiver σ)) :
    homProjection X Y ((𝒞.regrade σ).m n x) =
      negOnePowCast R (n * σ Y) •
        homProjection (C := C) X Y (𝒞.m n fun i ↦ totalHomEquiv σ R (x i)) := by
  rw [← homProjection_totalHomEquiv, totalHomEquiv_regrade_m]
  exact homProjection_targetSign σ n X Y _

/-- On a composable string only the shift of the final object enters the sign. -/
theorem regrade_m_homInclusion {n : ℕ} (X : Fin (n + 1) → RegradedQuiver σ)
    (x : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    (𝒞.regrade σ).m n (fun i ↦ homInclusion (X i.rev.castSucc) (X i.rev.succ) (x i)) =
      negOnePowCast R (n * σ (X (Fin.last n))) •
        homInclusion (C := RegradedQuiver σ) (R := R) (X 0) (X (Fin.last n))
          (homProjection (C := C) (R := R) (X 0) (X (Fin.last n))
            (𝒞.m n fun i ↦ homInclusion (C := C) (X i.rev.castSucc) (X i.rev.succ) (x i))) := by
  apply (totalHomEquiv σ R).injective
  simp only [totalHomEquiv_regrade_m, totalHomEquiv_homInclusion, map_smul]
  have hm := (𝒞.isPathCompatible_m n).mem_range_homInclusion X x
  rw [targetSign_apply σ n hm]
  exact congrArg (negOnePowCast R (n * σ (X (Fin.last n))) • ·)
    (homInclusion_homProjection_of_mem_range hm).symm

/-- On homogeneous inputs the degrees translate edge by edge and the sign uses the target. -/
@[simp]
theorem coe_pathOperation_regrade_apply {n : ℕ} (X : Fin (n + 1) → RegradedQuiver σ)
    (d : Fin n → ℤ) (x : ∀ i, grHom R (X i.rev.castSucc) (X i.rev.succ) (d i)) :
    ((𝒞.regrade σ).pathOperation X d x : homModule (R := R) (X 0) (X (Fin.last n))) =
      negOnePowCast R (n * σ (X (Fin.last n))) •
        (𝒞.pathOperation X (fun i ↦ d i + (σ (X i.rev.succ) - σ (X i.rev.castSucc)))
          (fun i ↦ grHomEquiv σ R _ _ _ (x i)) :
          homModule (R := R) (C := C) (X 0) (X (Fin.last n))) := by
  rw [coe_pathOperation_apply, regrade_m_homInclusion, map_smul, homProjection_homInclusion]
  have h := 𝒞.coe_pathOperation_apply X
    (fun i ↦ d i + (σ (X i.rev.succ) - σ (X i.rev.castSucc)))
    (fun i ↦ grHomEquiv σ R _ _ _ (x i))
  simp only [val_grHomEquiv_apply] at h
  rw [h]

/-- On raw shifted maps the differential carries the sign of the target shift. -/
@[simp]
theorem homDifferential_regrade (X Y : RegradedQuiver σ) (f : homModule (R := R) X Y) :
    (𝒞.regrade σ).homDifferential X Y f = negOnePowCast R (σ Y) • 𝒞.homDifferential X Y f := by
  have he : (fun i : Fin 1 ↦ totalHomEquiv σ R (![homInclusion X Y f] i)) =
      ![homInclusion (R := R) (C := C) X Y f] := by
    funext i
    fin_cases i
    simp
  rw [homDifferential_apply, homProjection_regrade_m, he, Nat.cast_one, one_mul]
  exact congrArg (negOnePowCast R (σ Y) • ·) (𝒞.homDifferential_apply X Y f).symm

/-- Raw maps compose without an additional sign. -/
@[simp]
theorem comp_regrade (X Y Z : RegradedQuiver σ) (g : homModule (R := R) Y Z)
    (f : homModule (R := R) X Y) :
    (𝒞.regrade σ).comp X Y Z g f = 𝒞.comp X Y Z g f := by
  have he : (fun i : Fin 2 ↦ totalHomEquiv σ R (![homInclusion Y Z g, homInclusion X Y f] i)) =
      ![homInclusion (R := R) (C := C) Y Z g, homInclusion (R := R) (C := C) X Y f] := by
    funext i
    fin_cases i <;> simp
  rw [comp_apply, homProjection_regrade_m, he, Nat.cast_ofNat, negOnePowCast_two_mul, one_smul]
  exact (𝒞.comp_apply X Y Z g f).symm

/-- Regrading preserves a specified family of strict identities. -/
theorem StrictUnit.regrade {𝒞 : AInfinityCategory R C}
    {e : ∀ X : C, homModule (R := R) X X} (h : 𝒞.StrictUnit e) (σ : C → ℤ) :
    (𝒞.regrade σ).StrictUnit e where
  degree_zero X := by
    rw [grading_piece, sub_self, add_zero]
    exact h.degree_zero X
  binary_left X Y f := (𝒞.comp_regrade σ X Y Y (e Y) f).trans (h.binary_left X Y f)
  binary_right X Y f := (𝒞.comp_regrade σ X X Y f (e X)).trans (h.binary_right X Y f)
  higher n hn x hx := by
    obtain ⟨i, X, hi⟩ := hx
    have hu := congrArg (totalHomEquiv σ R) hi
    rw [totalHomEquiv_homInclusion] at hu
    apply (totalHomEquiv σ R).injective
    rw [totalHomEquiv_regrade_m,
      h.m_eq_zero_of_eq_unit hn (fun j ↦ totalHomEquiv σ R (x j)) hu, map_zero, map_zero]

/-- Regrading preserves strict unitality. -/
theorem StrictlyUnital.regrade {𝒞 : AInfinityCategory R C} (h : 𝒞.StrictlyUnital) (σ : C → ℤ) :
    (𝒞.regrade σ).StrictlyUnital := by
  obtain ⟨e, he⟩ := h
  exact ⟨_, he.regrade σ⟩

/-- Keller's shift closure `ℤ𝒞`, with one object for each pair `(X, r)`. -/
noncomputable def shiftClosure : AInfinityCategory R (ShiftClosure C) :=
  (𝒞.induced (Prod.fst : C × ℤ → C)).regrade (fun X ↦ X.obj.2)

/-- The shift closure regrades the category induced along the projection to the objects. -/
theorem shiftClosure_def :
    𝒞.shiftClosure =
      (𝒞.induced (Prod.fst : C × ℤ → C)).regrade (fun X ↦ X.obj.2) := (rfl)

open ShiftClosure (obj shift normalizedGrHomEquiv)

/-- On a path of formal shifts the higher operation is the original operation between
the underlying objects, multiplied by the arity-dependent target sign. -/
theorem shiftClosure_m_homInclusion {n : ℕ} (X : Fin (n + 1) → ShiftClosure C)
    (x : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    𝒞.shiftClosure.m n (fun i ↦ homInclusion (X i.rev.castSucc) (X i.rev.succ) (x i)) =
      negOnePowCast R (n * shift (X (Fin.last n))) •
        homInclusion (X 0) (X (Fin.last n))
          (homProjection (R := R) (obj (X 0)) (obj (X (Fin.last n)))
            (𝒞.m n fun i ↦ homInclusion (obj (X i.rev.castSucc)) (obj (X i.rev.succ)) (x i))) := by
  let F : C × ℤ → C := Prod.fst
  -- The object synonym leaves the path of induced pairs unchanged. Only the
  -- operations require transport, first by regrading and then by induction.
  let Y : Fin (n + 1) → InducedQuiver C F := X
  have h := (𝒞.induced F).regrade_m_homInclusion (fun Z ↦ Z.obj.2) Y x
  rw [𝒞.induced_m_homInclusion F Y x, homProjection_homInclusion] at h
  rw [shiftClosure_def]
  unfold obj shift
  exact h

/-- The homogeneous higher operations between arbitrary formal shifts. -/
@[simp]
theorem coe_pathOperation_shiftClosure_apply {n : ℕ} (X : Fin (n + 1) → ShiftClosure C)
    (d : Fin n → ℤ) (x : ∀ i, grHom R (X i.rev.castSucc) (X i.rev.succ) (d i)) :
    (𝒞.shiftClosure.pathOperation X d x : homModule (R := R) (X 0) (X (Fin.last n))) =
      negOnePowCast R (n * shift (X (Fin.last n))) •
        (𝒞.pathOperation (fun i ↦ obj (X i))
          (fun i ↦ d i + (shift (X i.rev.succ) - shift (X i.rev.castSucc)))
          (fun i ↦ ShiftClosure.grHomEquiv R _ _ _ (x i)) :
          homModule (R := R) (obj (X 0)) (obj (X (Fin.last n)))) := by
  let F : C × ℤ → C := Prod.fst
  let Y : Fin (n + 1) → InducedQuiver C F := X
  have h := (𝒞.induced F).coe_pathOperation_regrade_apply (fun Z ↦ Z.obj.2) Y d x
  rw [𝒞.coe_pathOperation_induced_apply F Y] at h
  simp only [shiftClosure_def, ShiftClosure.grHomEquiv_def]
  exact h

/-- On raw maps the differential carries the sign of the target's formal shift. -/
@[simp]
theorem homDifferential_shiftClosure (X Y : ShiftClosure C) (f : homModule (R := R) X Y) :
    𝒞.shiftClosure.homDifferential X Y f =
      negOnePowCast R (shift Y) • 𝒞.homDifferential (obj X) (obj Y) f := by
  let F : C × ℤ → C := Prod.fst
  rw [shiftClosure_def]
  unfold obj shift
  exact ((𝒞.induced F).homDifferential_regrade (fun Z ↦ Z.obj.2) X Y f).trans
    (congrArg (negOnePowCast R (shift Y) • ·) (𝒞.homDifferential_induced F X Y f))

/-- Binary composition in the shift closure on raw maps. -/
@[simp]
theorem comp_shiftClosure (X Y Z : ShiftClosure C) (g : homModule (R := R) Y Z)
    (f : homModule (R := R) X Y) :
    𝒞.shiftClosure.comp X Y Z g f = 𝒞.comp (obj X) (obj Y) (obj Z) g f := by
  let F : C × ℤ → C := Prod.fst
  rw [shiftClosure_def]
  unfold obj
  exact ((𝒞.induced F).comp_regrade (fun Z ↦ Z.obj.2) X Y Z g f).trans
    (𝒞.comp_induced F X Y Z g f)

/-- Normalizing the differential on maps from `X[r]` to `Y[s]` gives the original
hom differential on normalized inputs multiplied by `(-1)^(s - r)`. -/
theorem val_normalizedGrHomEquiv_homDifferential_shiftClosure (X Y : ShiftClosure C) (p : ℤ)
    (f : grHom R X Y p) :
    (normalizedGrHomEquiv R X Y (p + 1)
      ⟨𝒞.shiftClosure.homDifferential X Y f,
        𝒞.shiftClosure.homDifferential_mem_piece f.property⟩).val =
      negOnePowCast R (shift Y - shift X) •
        𝒞.homDifferential (obj X) (obj Y) (normalizedGrHomEquiv R X Y p f) := by
  simp only [ShiftClosure.val_normalizedGrHomEquiv_apply, homDifferential_shiftClosure,
    map_smul, smul_smul, ← negOnePowCast_add]
  congr 1
  apply negOnePowCast_eq_of_even_sub
  exact ⟨shift X, by ring⟩

/-- Normalizing `g ∘ f` in Keller's order introduces `(-1)^((s - r) * q)` for
`f : X[r] ⟶ Y[s]` and `g : Y[s] ⟶ Z[t]` of shifted degree `q`. -/
theorem val_normalizedGrHomEquiv_comp_shiftClosure (X Y Z : ShiftClosure C) {p q : ℤ}
    (g : grHom R Y Z q) (f : grHom R X Y p) :
    (normalizedGrHomEquiv R X Z (q + p)
      ⟨𝒞.shiftClosure.comp X Y Z g f,
        𝒞.shiftClosure.comp_mem_piece g.property f.property⟩).val =
      negOnePowCast R ((shift Y - shift X) * q) • 𝒞.comp (obj X) (obj Y) (obj Z)
        (normalizedGrHomEquiv R Y Z q g) (normalizedGrHomEquiv R X Y p f) := by
  simp only [ShiftClosure.val_normalizedGrHomEquiv_apply, comp_shiftClosure,
    map_smul, LinearMap.smul_apply, smul_smul, ← negOnePowCast_add]
  congr 1
  apply negOnePowCast_eq_of_even_sub
  exact ⟨-((shift Y - shift X) * q), by ring⟩

/-- Mathlib's composition order braids the two inputs. The shifted degrees `p` and `q`
therefore contribute `(-1)^(p * q)`, and the corresponding unshifted degrees give the
braiding sign on the right. The remaining shift factor is `(-1)^((t - s) * (p + s - r))`. -/
theorem val_normalizedGrHomEquiv_negOnePowCast_smul_comp_shiftClosure
    (X Y Z : ShiftClosure C) {p q : ℤ} (f : grHom R X Y p) (g : grHom R Y Z q) :
    (normalizedGrHomEquiv R X Z (q + p)
      (negOnePowCast R (p * q) • (⟨𝒞.shiftClosure.comp X Y Z g f,
        𝒞.shiftClosure.comp_mem_piece g.property f.property⟩ : grHom R X Z (q + p)))).val =
      negOnePowCast R ((shift Z - shift Y) * (p + (shift Y - shift X))) •
        negOnePowCast R ((p + (shift Y - shift X)) * (q + (shift Z - shift Y))) •
          𝒞.comp (obj X) (obj Y) (obj Z)
            (normalizedGrHomEquiv R Y Z q g) (normalizedGrHomEquiv R X Y p f) := by
  rw [map_smul, Submodule.coe_smul, val_normalizedGrHomEquiv_comp_shiftClosure,
    smul_smul, smul_smul, ← negOnePowCast_add, ← negOnePowCast_add]
  congr 1
  apply negOnePowCast_eq_of_even_sub
  exact ⟨-((shift Z - shift Y) * (p + (shift Y - shift X))), by ring⟩

/-- The identity on a formal shift is the given identity on its underlying object. -/
theorem StrictUnit.shiftClosure {𝒞 : AInfinityCategory R C}
    {e : ∀ X : C, homModule (R := R) X X} (h : 𝒞.StrictUnit e) :
    𝒞.shiftClosure.StrictUnit (fun Z ↦ e (obj Z)) := by
  rw [shiftClosure_def]
  unfold obj
  exact (h.induced (Prod.fst : C × ℤ → C)).regrade (fun X ↦ X.obj.2)

/-- The shift closure of a strictly unital category is strictly unital. -/
theorem StrictlyUnital.shiftClosure {𝒞 : AInfinityCategory R C} (h : 𝒞.StrictlyUnital) :
    𝒞.shiftClosure.StrictlyUnital := by
  rw [shiftClosure_def]
  exact (h.induced (Prod.fst : C × ℤ → C)).regrade (fun X ↦ X.obj.2)

end AInfinityCategory

end TauCeti
