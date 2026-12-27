/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AInfinity.Induced
public import TauCeti.CategoryTheory.Graded.RegradedQuiver

/-!
# Formal shifts of an A-infinity category

First regrade each object by an integer `σ X`. On raw maps the operation of arity `n` ending
at `Y` acquires the sign `(-1)^(n * σ Y)`: moving the target shift past the operation of degree
`2 - n` gives this parity. In the Stasheff relation, the inner target shift cancels against
the change of Koszul sign on the prefix. This leaves the same sign on every term.

Applying this construction to the category induced along `C × ℤ → C` gives Keller's
shift closure. Distinct formal shifts remain distinct objects even when they have the same
underlying object.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, §7.6.
-/

public section

namespace TauCeti

universe u v w

open GradedLinearQuiver AInfinity
open _root_.MultilinearMap (evalNat evalNat_def evalNat_replaceBlock_smul)

variable {C : Type u}

namespace GradedLinearQuiver.RegradedQuiver

variable (σ : C → ℤ) {R : Type w} [CommRing R] [GradedLinearQuiver.{u, v, w} R C]

variable (R) in
private noncomputable def targetSign (n : ℕ) : Module.End R (TotalHom R C) := by
  classical
  exact DirectSum.toModule R _ _ fun p ↦
    negOnePowCast R (n * σ p.2) • homInclusion (R := R) p.1 p.2

private theorem targetSign_apply (n : ℕ) {X Y : C} {x : TotalHom R C}
    (hx : x ∈ LinearMap.range (homInclusion (R := R) X Y)) :
    targetSign σ R n x = negOnePowCast R (n * σ Y) • x := by
  classical
  obtain ⟨f, rfl⟩ := hx
  rw [targetSign, homInclusion_eq_lof]
  rw [DirectSum.toModule_lof, LinearMap.smul_apply, homInclusion_eq_lof]

variable (𝒞 : AInfinityCategory R C)

private noncomputable def operation (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R C) (TotalHom R C) :=
  (targetSign σ R n).compMultilinearMap (𝒞.m n)

private theorem isPathCompatible_operation (n : ℕ) :
    IsPathCompatible (id : C → C) (operation σ 𝒞 n) := by
  refine ⟨fun X x ↦ ?_, fun s t x i j hij hne ↦ ?_⟩
  · have h := (𝒞.isPathCompatible_m n).mem_range_homInclusion X x
    rw [operation, LinearMap.compMultilinearMap_apply, targetSign_apply σ n h]
    exact Submodule.smul_mem _ _ h
  · rw [operation, LinearMap.compMultilinearMap_apply,
      (𝒞.isPathCompatible_m n).eq_zero_of_ne s t x i j hij hne, map_zero]

private theorem mem_totalGrading_piece_iff {X Y : C} {x : TotalHom R C} {p : ℤ}
    (hx : x ∈ LinearMap.range (homInclusion (R := R) X Y)) :
    x ∈ (totalGrading R (RegradedQuiver σ)).piece p ↔
      x ∈ (totalGrading R C).piece (p + (σ Y - σ X)) := by
  obtain ⟨f, rfl⟩ := hx
  have h := homInclusion_mem_totalGrading_piece_iff (R := R) (C := RegradedQuiver σ)
    (X := X) (Y := Y) p (show homModule (R := R) (C := RegradedQuiver σ) X Y from f)
  -- Compare membership after identifying the raw hom modules across the synonym.
  erw [homInclusion_eq σ X Y, grading_piece] at h
  exact h.trans (homInclusion_mem_totalGrading_piece_iff _ _).symm

-- Give the very same multilinear map its shifted type for the grading and path lemmas.
private noncomputable def shiftedOperation (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R (RegradedQuiver σ))
      (TotalHom R (RegradedQuiver σ)) :=
  operation (C := C) σ 𝒞 n

-- Regrading changes the type of the direct sum definitionally. Evaluate on the
-- original raw module before applying the sign, independently of any path condition.
private theorem shiftedOperation_apply (n : ℕ) (x : Fin n → TotalHom R (RegradedQuiver σ)) :
    shiftedOperation σ 𝒞 n x = targetSign σ R n (𝒞.m n x) :=
  by erw [shiftedOperation, operation, LinearMap.compMultilinearMap_apply]

private theorem isPathCompatible_shiftedOperation (n : ℕ) :
    IsPathCompatible (id : RegradedQuiver σ → RegradedQuiver σ) (shiftedOperation σ 𝒞 n) := by
  constructor
  · intro X x
    simp only [homInclusion_eq]
    exact (isPathCompatible_operation σ 𝒞 n).mem_range_homInclusion X x
  · intro s t x i j hij hne
    simp only [homInclusion_eq]
    exact (isPathCompatible_operation σ 𝒞 n).eq_zero_of_ne s t x i j hij hne

private theorem isHomogeneous_shiftedOperation (n : ℕ) (hn : 0 < n) :
    MultilinearMap.IsHomogeneous (shiftedOperation σ 𝒞 n)
      (fun _ ↦ (totalGrading R (RegradedQuiver σ)).piece)
      (totalGrading R (RegradedQuiver σ)).piece (2 - n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  refine MultilinearMap.isHomogeneous_def.2 fun d y hy ↦
    multilinearMap_apply_mem_of_mem_totalGrading_piece (C := RegradedQuiver σ)
      (fun s t x hx ↦ ?_) hy
  simp only [homInclusion_eq]
  simp only [grading_piece] at hx
  by_cases h : ∀ j : Fin n, t j.succ = s j.castSucc
  · have hm := (𝒞.isPathCompatible_m _).mem_range_homInclusion_of_chain s t x h rfl rfl
    -- The range witness uses the original direct sum, with the same raw inputs.
    erw [shiftedOperation_apply, targetSign_apply σ _ hm]
    refine Submodule.smul_mem _ _ ((mem_totalGrading_piece_iff σ hm).2 ?_)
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
  · push Not at h
    obtain ⟨j, hj⟩ := h
    -- Use path compatibility on the original direct sum.
    erw [shiftedOperation,
      (isPathCompatible_operation σ 𝒞 _).eq_zero_of_ne s t x j.castSucc j.succ rfl hj]
    exact zero_mem _

private theorem eval_operation {k : ℕ} (hk : 0 < k) {a b : ℕ → C} {x : ℕ → TotalHom R C}
    (hx : ∀ i < k, x i ∈ LinearMap.range (homInclusion (R := R) (a i) (b i))) :
    evalNat (operation σ 𝒞 k) x = negOnePowCast R (k * σ (b 0)) • evalNat (𝒞.m k) x := by
  have h := targetSign_apply σ k
    ((𝒞.isPathCompatible_m k).evalNat_mem_range_homInclusion_of_pos hk hx)
  simpa only [id_eq, evalNat_def, operation, LinearMap.compMultilinearMap_apply] using h

-- The degree change along the prefix telescopes from the outer to the inner target.
-- After the two operation signs are included, the discrepancy is twice their difference.
private theorem stasheffTerm_operation (X : ℕ → C) (d : ℕ → ℤ) (x : ℕ → TotalHom R C) {n p s : ℕ}
    (hx : ∀ i < n, x i ∈ LinearMap.range (homInclusion (R := R) (X (i + 1)) (X i)))
    (hs : 1 ≤ s) (hps : p + s ≤ n) :
    stasheffTerm (operation σ 𝒞) d x p s (n - p - s) =
      negOnePowCast R (((n : ℤ) + 1) * σ (X 0)) •
        stasheffTerm 𝒞.m (fun i ↦ d i + (σ (X i) - σ (X (i + 1)))) x p s (n - p - s) := by
  have hb (j : ℕ) (hj : j < s) := hx (p + j) (by omega)
  have hi := (isPathCompatible_operation σ 𝒞 s).evalNat_mem_range_homInclusion_of_pos
    (z := fun j ↦ x (p + j)) (a := fun j ↦ X (p + j + 1)) (b := fun j ↦ X (p + j)) hs hb
  rw [show p + (s - 1) = p + s - 1 by omega, add_zero] at hi
  have hsum : ∑ i ∈ Finset.range p, (σ (X i) - σ (X (i + 1))) = σ (X 0) - σ (X p) :=
    Finset.sum_range_sub' (fun i ↦ σ (X i)) p
  rw [stasheffTerm_def, stasheffTerm_def,
    eval_operation σ 𝒞 (by omega) (replaceBlock_mem_range_homInclusion
      (a := fun i ↦ X (i + 1)) (b := X) hx hi hps), replaceBlock_zero,
    eval_operation σ 𝒞 (a := fun j ↦ X (p + j + 1)) (b := fun j ↦ X (p + j)) hs hb,
    add_zero, evalNat_replaceBlock_smul _ _ _ (by omega), Finset.sum_add_distrib, hsum,
    smul_smul, smul_smul, smul_smul, ← negOnePowCast_add, ← negOnePowCast_add,
    ← negOnePowCast_add]
  congr 1
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : s ≤ n - p),
    Nat.cast_sub (by omega : p ≤ n)]
  exact negOnePowCast_eq_of_even_sub ⟨σ (X p) - σ (X 0), by ring⟩

private theorem stasheffSum_shiftedOperation (n : ℕ) (hn : 0 < n) (d : ℕ → ℤ)
    (x : ℕ → TotalHom R (RegradedQuiver σ))
    (hx : ∀ i < n, x i ∈ (totalGrading R (RegradedQuiver σ)).piece (d i)) :
    stasheffSum (shiftedOperation σ 𝒞) d x n = 0 := by
  refine stasheffSum_eq_zero_of_isPathCompatible (C := RegradedQuiver σ)
    (isHomogeneous_shiftedOperation σ 𝒞)
    (fun k _ ↦ isPathCompatible_shiftedOperation σ 𝒞 k) hn ?_ d x hx
  intro X e y hy he
  simp only [homInclusion_eq] at hy
  have h := 𝒞.stasheff n (fun i ↦ e i + (σ (X i) - σ (X (i + 1)))) y fun i hi ↦ by
    rw [𝒞.grading_eq]
    exact (mem_totalGrading_piece_iff σ (hy i hi)).1 (he i hi)
  -- Retype the sum on the original direct sum so that the unshifted Stasheff
  -- identity matches. The operations coincide by definition across the synonym.
  change stasheffSum (operation σ 𝒞) e y n = (0 : TotalHom R C)
  erw [← smul_zero (negOnePowCast R (((n : ℤ) + 1) * σ (X 0))), ← h,
    stasheffSum_def, stasheffSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hp
  rw [Finset.mem_Icc] at hs
  exact stasheffTerm_operation σ 𝒞 X e y hy hs.1 (by omega)

private noncomputable def algebra : AInfinityAlgebra R (TotalHom R (RegradedQuiver σ)) :=
  AInfinityAlgebra.ofStasheff (totalGrading R (RegradedQuiver σ)) (shiftedOperation σ 𝒞)
    (by
      apply MultilinearMap.ext
      intro x
      erw [shiftedOperation_apply, AInfinityAlgebra.m_zero, _root_.zero_apply, map_zero])
    (isHomogeneous_shiftedOperation σ 𝒞) _
    (isSuspension_suspensionTaylor _ _) (stasheffSum_shiftedOperation σ 𝒞)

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

private theorem regrade_m_apply (n : ℕ) (x : Fin n → TotalHom R (RegradedQuiver σ)) :
    (𝒞.regrade σ).m n x = targetSign σ R n (𝒞.m n x) := by
  rw [regrade_m]
  exact shiftedOperation_apply σ 𝒞 n x

-- Compute first in the original direct sum. The two inclusions have definitionally
-- equal types only after unfolding RegradedQuiver, hence the extended rewrites.
private theorem regrade_m_raw {n : ℕ} (X : Fin (n + 1) → C)
    (x : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    (𝒞.regrade σ).m n (fun i ↦ homInclusion _ _ (x i)) =
      negOnePowCast R (n * σ (X (Fin.last n))) •
        𝒞.m n (fun i ↦ homInclusion _ _ (x i)) := by
  rw [regrade_m_apply]
  have he : (fun i : Fin n ↦ homInclusion (C := RegradedQuiver σ) (R := R) (X i.rev.castSucc)
      (X i.rev.succ) (x i)) = (fun i ↦ homInclusion (R := R) (X i.rev.castSucc)
      (X i.rev.succ) (x i)) := by
    funext i
    erw [homInclusion_eq σ (X i.rev.castSucc) (X i.rev.succ)]
    rfl
  erw [he]
  exact targetSign_apply σ n ((𝒞.isPathCompatible_m n).mem_range_homInclusion X x)

/-- On a composable string only the shift of the final object enters the sign. -/
theorem regrade_m_homInclusion {n : ℕ} (X : Fin (n + 1) → RegradedQuiver σ)
    (x : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    (𝒞.regrade σ).m n (fun i ↦ homInclusion (X i.rev.castSucc) (X i.rev.succ) (x i)) =
      negOnePowCast R (n * σ (X (Fin.last n))) •
        homInclusion (C := RegradedQuiver σ) (R := R) (X 0) (X (Fin.last n))
          (homProjection (C := C) (R := R) (X 0) (X (Fin.last n))
            (𝒞.m n fun i ↦ homInclusion (C := C) (X i.rev.castSucc) (X i.rev.succ) (x i))) := by
  -- Move just the output inclusion across the object synonym.
  rw [homInclusion_eq σ (X 0) (X (Fin.last n))]
  erw [homInclusion_homProjection_of_mem_range
    ((𝒞.isPathCompatible_m n).mem_range_homInclusion X x)]
  exact regrade_m_raw 𝒞 σ X x

/-- On homogeneous inputs the degrees translate edge by edge and the sign uses the target. -/
@[simp]
theorem coe_pathOperation_regrade_apply {n : ℕ} (X : Fin (n + 1) → RegradedQuiver σ)
    (d : Fin n → ℤ) (x : ∀ i, grHom R (X i.rev.castSucc) (X i.rev.succ) (d i)) :
    ((𝒞.regrade σ).pathOperation X d x : homModule (R := R) (X 0) (X (Fin.last n))) =
      negOnePowCast R (n * σ (X (Fin.last n))) •
        (𝒞.pathOperation X (fun i ↦ d i + (σ (X i.rev.succ) - σ (X i.rev.castSucc)))
          (fun i ↦ unshiftHom σ (x i)) : homModule (R := R) (C := C) (X 0) (X (Fin.last n))) := by
  rw [coe_pathOperation_apply, regrade_m_homInclusion, map_smul,
    homProjection_homInclusion]
  exact congrArg (negOnePowCast R (n * σ (X (Fin.last n))) • ·)
    (𝒞.coe_pathOperation_apply X (fun i ↦ d i + (σ (X i.rev.succ) - σ (X i.rev.castSucc)))
      (fun i ↦ unshiftHom σ (x i))).symm

/-- On raw shifted maps the differential carries the sign of the target shift. -/
@[simp]
theorem homDifferential_regrade (X Y : C) (f : homModule (R := R) X Y) :
    (𝒞.regrade σ).homDifferential X Y f = negOnePowCast R (σ Y) • 𝒞.homDifferential X Y f := by
  have h : 𝒞.m 1 ![homInclusion X Y f] ∈ LinearMap.range (homInclusion (R := R) X Y) := by
    rw [← AInfinityAlgebra.differential_apply, ← homInclusion_homDifferential]
    exact LinearMap.mem_range_self _ _
  -- Compare the two projections on the same raw module across the synonym.
  erw [homDifferential_apply 𝒞, homDifferential_apply, regrade_m_apply,
    homInclusion_eq σ X Y, homProjection_eq σ X Y,
    targetSign_apply σ 1 (X := X) (Y := Y) h, map_smul]
  simp
  rfl

/-- Raw maps compose without an additional sign. -/
@[simp]
theorem comp_regrade (X Y Z : C) (g : homModule (R := R) Y Z) (f : homModule (R := R) X Y) :
    (𝒞.regrade σ).comp X Y Z g f = 𝒞.comp X Y Z g f := by
  have h : 𝒞.m 2 ![homInclusion Y Z g, homInclusion X Y f] ∈
      LinearMap.range (homInclusion (R := R) X Z) := by
    rw [← homInclusion_comp]
    exact LinearMap.mem_range_self _ _
  -- Cross the object synonym on the two inputs and the output.
  erw [comp_apply 𝒞, comp_apply, regrade_m_apply,
    homInclusion_eq σ Y Z, homInclusion_eq σ X Y, homProjection_eq σ X Z,
    targetSign_apply σ 2 h]
  simp [negOnePowCast_two_mul]
  rfl

/-- Regrading preserves a specified family of strict identities. -/
theorem StrictUnit.regrade {𝒞 : AInfinityCategory R C}
    {e : ∀ X : C, homModule (R := R) X X} (h : 𝒞.StrictUnit e) (σ : C → ℤ) :
    (𝒞.regrade σ).StrictUnit e where
  degree_zero X := by
    rw [grading_piece, sub_self, add_zero]
    exact h.degree_zero X
  -- The binary laws of h are indexed by C, definitionally the regraded objects.
  binary_left X Y f := by erw [comp_regrade, h.binary_left]
  binary_right X Y f := by erw [comp_regrade, h.binary_right]
  higher n hn x hx := by
    obtain ⟨i, X, hi⟩ := hx
    rw [homInclusion_eq] at hi
    -- The unit equation uses the original total module.
    erw [regrade_m_apply, h.m_eq_zero_of_eq_unit hn x hi, map_zero]
    rfl

end AInfinityCategory

/-- Objects `X[r]` of the formal shift closure, with the shifted hom grading. -/
abbrev AInfinityShiftClosure (C : Type u) :=
  RegradedQuiver (fun X : InducedQuiver C (Prod.fst : C × ℤ → C) ↦ X.obj.2)

/-- The formal shift of `X` by `r`. -/
@[expose]
def AInfinityShiftClosure.mk (X : C) (r : ℤ) : AInfinityShiftClosure C :=
  (⟨(X, r)⟩ : InducedQuiver C (Prod.fst : C × ℤ → C))

namespace AInfinityShiftClosure

/-- Forget the formal shift. -/
@[expose]
def underlying (Z : AInfinityShiftClosure C) : C :=
  (show InducedQuiver C (Prod.fst : C × ℤ → C) from Z).obj.1

/-- The integer attached to a formal shift. -/
@[expose]
def shift (Z : AInfinityShiftClosure C) : ℤ :=
  (show InducedQuiver C (Prod.fst : C × ℤ → C) from Z).obj.2

@[simp]
theorem underlying_mk (X : C) (r : ℤ) : underlying (mk X r) = X := rfl

@[simp]
theorem shift_mk (X : C) (r : ℤ) : shift (mk X r) = r := rfl

/-- Recover any formal shift from its two projections. -/
@[simp]
theorem mk_underlying_shift (Z : AInfinityShiftClosure C) :
    mk (underlying Z) (shift Z) = Z := rfl

/-- Formal shifts agree precisely when both coordinates agree. -/
@[ext]
theorem ext {X Y : AInfinityShiftClosure C}
    (h : underlying X = underlying Y) (k : shift X = shift Y) : X = Y :=
  congrArg₂ mk h k

variable {R : Type w} [Ring R] [GradedLinearQuiver.{u, v, w} R C] in
/-- The grading on morphisms between formal shifts. -/
theorem grading_piece (X Y : C) (r s p : ℤ) :
    (grading (R := R) (AInfinityShiftClosure.mk X r) (AInfinityShiftClosure.mk Y s)).piece p =
      (grading (R := R) X Y).piece (p + (s - r)) :=
  RegradedQuiver.grading_piece (fun Z : InducedQuiver C (Prod.fst : C × ℤ → C) ↦ Z.obj.2)
    (AInfinityShiftClosure.mk X r) (AInfinityShiftClosure.mk Y s) p

end AInfinityShiftClosure

namespace AInfinityCategory

open RegradedQuiver

variable {R : Type w} [CommRing R] [GradedLinearQuiver.{u, v, w} R C]
  (𝒞 : AInfinityCategory R C)

/-- Keller's shift closure `ℤ𝒞`, with one object for each pair `(X, r)`. -/
noncomputable def shiftClosure : AInfinityCategory R (AInfinityShiftClosure C) :=
  (𝒞.induced (Prod.fst : C × ℤ → C)).regrade (fun X ↦ X.obj.2)

/-- On a path of formal shifts the higher operation is the original operation between
the underlying objects, multiplied by the arity-dependent target sign. -/
theorem shiftClosure_m_homInclusion {n : ℕ} (X : Fin (n + 1) → C) (r : Fin (n + 1) → ℤ)
    (x : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    𝒞.shiftClosure.m n (fun i ↦ homInclusion (AInfinityShiftClosure.mk (X i.rev.castSucc)
      (r i.rev.castSucc)) (AInfinityShiftClosure.mk (X i.rev.succ) (r i.rev.succ)) (x i)) =
      negOnePowCast R (n * r (Fin.last n)) •
        homInclusion (AInfinityShiftClosure.mk (X 0) (r 0))
          (AInfinityShiftClosure.mk (X (Fin.last n)) (r (Fin.last n)))
          (homProjection (R := R) (X 0) (X (Fin.last n))
            (𝒞.m n fun i ↦ homInclusion _ _ (x i))) := by
  let F : C × ℤ → C := Prod.fst
  let Y : Fin (n + 1) → InducedQuiver C F := fun j ↦ ⟨(X j, r j)⟩
  -- Unfold the formal pairs to identify their raw maps with those in the induced quiver.
  erw [shiftClosure, regrade_m_raw (𝒞.induced F) (fun Z ↦ Z.obj.2) Y x,
    induced_m_homInclusion 𝒞 F Y x, homInclusion_eq]
  rfl

open AInfinityShiftClosure (underlying shift)

/-- The homogeneous higher operations between arbitrary formal shifts. -/
@[simp]
theorem coe_pathOperation_shiftClosure_apply {n : ℕ} (X : Fin (n + 1) → AInfinityShiftClosure C)
    (d : Fin n → ℤ) (x : ∀ i, grHom R (X i.rev.castSucc) (X i.rev.succ) (d i)) :
    (𝒞.shiftClosure.pathOperation X d x : homModule (R := R) (X 0) (X (Fin.last n))) =
      negOnePowCast R (n * shift (X (Fin.last n))) •
        (𝒞.pathOperation (fun i ↦ underlying (X i))
          (fun i ↦ d i + (shift (X i.rev.succ) - shift (X i.rev.castSucc)))
          (fun i ↦ unshiftHom (fun Z : InducedQuiver C (Prod.fst : C × ℤ → C) ↦ Z.obj.2)
            (x i)) :
          homModule (R := R) (underlying (X 0)) (underlying (X (Fin.last n)))) := by
  -- The induced objects are pairs. Their projections reduce to underlying and shift.
  erw [shiftClosure, coe_pathOperation_regrade_apply]
  exact congrArg (negOnePowCast R (n * shift (X (Fin.last n))) • ·)
    (𝒞.coe_pathOperation_induced_apply (Prod.fst : C × ℤ → C) X
      (fun i ↦ d i + (shift (X i.rev.succ) - shift (X i.rev.castSucc)))
          (fun i ↦ unshiftHom (fun Z : InducedQuiver C (Prod.fst : C × ℤ → C) ↦ Z.obj.2)
            (x i)))

/-- The differential from `X[r]` to `Y[s]` on raw maps. -/
@[simp]
theorem homDifferential_shiftClosure (X Y : C) (r s : ℤ) (f : homModule (R := R) X Y) :
    𝒞.shiftClosure.homDifferential (AInfinityShiftClosure.mk X r) (AInfinityShiftClosure.mk Y s) f =
      negOnePowCast R s • 𝒞.homDifferential X Y f := by
  -- Identify the raw hom modules by unfolding the formal pairs.
  erw [shiftClosure, homDifferential_regrade, homDifferential_induced]
  rfl

/-- Binary composition in the shift closure on raw maps. -/
@[simp]
theorem comp_shiftClosure (X Y Z : C) (r s t : ℤ) (g : homModule (R := R) Y Z)
    (f : homModule (R := R) X Y) :
    𝒞.shiftClosure.comp (AInfinityShiftClosure.mk X r) (AInfinityShiftClosure.mk Y s)
      (AInfinityShiftClosure.mk Z t) g f = 𝒞.comp X Y Z g f := by
  -- Identify the raw hom modules by unfolding the formal pairs.
  erw [shiftClosure, comp_regrade, comp_induced]
  rfl

/-- The identity on a formal shift is the given identity on its underlying object. -/
theorem StrictUnit.shiftClosure {𝒞 : AInfinityCategory R C}
    {e : ∀ X : C, homModule (R := R) X X} (h : 𝒞.StrictUnit e) :
    𝒞.shiftClosure.StrictUnit (fun Z ↦ e (underlying Z)) :=
  (h.induced (Prod.fst : C × ℤ → C)).regrade (fun X ↦ X.obj.2)

/-- The shift closure of a strictly unital category is strictly unital. -/
theorem StrictlyUnital.shiftClosure {𝒞 : AInfinityCategory R C} (h : 𝒞.StrictlyUnital) :
    𝒞.shiftClosure.StrictlyUnital := by
  obtain ⟨e, he⟩ := h
  exact ⟨_, he.shiftClosure⟩

end AInfinityCategory

end TauCeti
