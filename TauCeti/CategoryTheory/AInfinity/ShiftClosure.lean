/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AInfinity.Induced
public import TauCeti.CategoryTheory.AInfinity.Unit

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

/-- The objects of `C` with their hom gradings translated by differences of shifts. -/
@[expose]
def RegradedQuiver (_σ : C → ℤ) := C

namespace RegradedQuiver

section Ring

variable (σ : C → ℤ) {R : Type w} [Ring R] [GradedLinearQuiver.{u, v, w} R C]

instance : GradedLinearQuiver.{u, v, w} R (RegradedQuiver σ) where
  homModule X Y := homModule (R := R) (C := C) X Y
  grading X Y := (grading (R := R) (C := C) X Y).shift (σ Y - σ X)

/-- Degree `p` on raw maps from `X` to `Y` corresponds to degree `p + σ Y - σ X`. -/
theorem grading_piece (X Y : RegradedQuiver σ) (p : ℤ) :
    (grading (R := R) X Y).piece p =
      (grading (R := R) (C := C) X Y).piece (p + (σ Y - σ X)) :=
  InternalGrading.shift_piece _ _ _

private theorem incl (X Y : RegradedQuiver σ) :
    homInclusion (R := R) X Y = homInclusion (R := R) (C := C) X Y := by
  classical
  erw [homInclusion_eq_lof, homInclusion_eq_lof]
  rfl

private theorem proj (X Y : RegradedQuiver σ) :
    homProjection (R := R) X Y = homProjection (R := R) (C := C) X Y := by
  apply LinearMap.ext
  intro x
  erw [homProjection_apply, homProjection_apply]
  rfl

end Ring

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

private theorem compatible (n : ℕ) : IsPathCompatible (id : C → C) (operation σ 𝒞 n) := by
  refine ⟨fun X x ↦ ?_, fun s t x i j hij hne ↦ ?_⟩
  · have h := (𝒞.isPathCompatible_m n).mem_range_homInclusion X x
    rw [operation, LinearMap.compMultilinearMap_apply, targetSign_apply σ n h]
    exact Submodule.smul_mem _ _ h
  · rw [operation, LinearMap.compMultilinearMap_apply,
      (𝒞.isPathCompatible_m n).eq_zero_of_ne s t x i j hij hne, map_zero]

private theorem mem_piece {X Y : C} {x : TotalHom R C} {p : ℤ}
    (hx : x ∈ LinearMap.range (homInclusion (R := R) X Y)) :
    x ∈ (totalGrading R (RegradedQuiver σ)).piece p ↔
      x ∈ (totalGrading R C).piece (p + (σ Y - σ X)) := by
  obtain ⟨f, rfl⟩ := hx
  have h := homInclusion_mem_totalGrading_piece_iff (R := R) (C := RegradedQuiver σ)
    (X := X) (Y := Y) p (show homModule (R := R) (C := RegradedQuiver σ) X Y from f)
  erw [incl σ X Y, grading_piece] at h
  exact h.trans (homInclusion_mem_totalGrading_piece_iff _ _).symm

-- Give the very same multilinear map its shifted type for the grading and path lemmas.
private noncomputable def shiftedOperation (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ TotalHom R (RegradedQuiver σ))
      (TotalHom R (RegradedQuiver σ)) :=
  operation (C := C) σ 𝒞 n

private theorem shiftedCompatible (n : ℕ) :
    IsPathCompatible (id : RegradedQuiver σ → RegradedQuiver σ) (shiftedOperation σ 𝒞 n) := by
  constructor
  · intro X x
    simp only [incl]
    exact (compatible σ 𝒞 n).mem_range_homInclusion X x
  · intro s t x i j hij hne
    simp only [incl]
    exact (compatible σ 𝒞 n).eq_zero_of_ne s t x i j hij hne

private theorem homogeneous (n : ℕ) (hn : 0 < n) :
    MultilinearMap.IsHomogeneous (shiftedOperation σ 𝒞 n)
      (fun _ ↦ (totalGrading R (RegradedQuiver σ)).piece)
      (totalGrading R (RegradedQuiver σ)).piece (2 - n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  refine MultilinearMap.isHomogeneous_def.2 fun d y hy ↦
    multilinearMap_apply_mem_of_mem_totalGrading_piece (C := RegradedQuiver σ)
      (fun s t x hx ↦ ?_) hy
  simp only [incl, shiftedOperation]
  simp only [grading_piece] at hx
  by_cases h : ∀ j : Fin n, t j.succ = s j.castSucc
  · have hm := (𝒞.isPathCompatible_m _).mem_range_homInclusion_of_chain s t x h rfl rfl
    erw [operation, LinearMap.compMultilinearMap_apply, targetSign_apply σ _ hm]
    refine Submodule.smul_mem _ _ ((mem_piece σ hm).2 ?_)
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
    erw [(compatible σ 𝒞 _).eq_zero_of_ne s t x j.castSucc j.succ rfl hj]
    exact zero_mem _

private theorem eval_operation {k : ℕ} (hk : 0 < k) {a b : ℕ → C} {x : ℕ → TotalHom R C}
    (hx : ∀ i < k, x i ∈ LinearMap.range (homInclusion (R := R) (a i) (b i))) :
    evalNat (operation σ 𝒞 k) x = negOnePowCast R (k * σ (b 0)) • evalNat (𝒞.m k) x := by
  have h := targetSign_apply σ k
    ((𝒞.isPathCompatible_m k).evalNat_mem_range_homInclusion_of_pos hk hx)
  simpa only [id_eq, evalNat_def, operation, LinearMap.compMultilinearMap_apply] using h

-- The degree change along the prefix telescopes from the outer to the inner target.
-- After the two operation signs are included, the discrepancy is twice their difference.
private theorem term (X : ℕ → C) (d : ℕ → ℤ) (x : ℕ → TotalHom R C) {n p s : ℕ}
    (hx : ∀ i < n, x i ∈ LinearMap.range (homInclusion (R := R) (X (i + 1)) (X i)))
    (hs : 1 ≤ s) (hps : p + s ≤ n) :
    stasheffTerm (operation σ 𝒞) d x p s (n - p - s) =
      negOnePowCast R (((n : ℤ) + 1) * σ (X 0)) •
        stasheffTerm 𝒞.m (fun i ↦ d i + (σ (X i) - σ (X (i + 1)))) x p s (n - p - s) := by
  have hb (j : ℕ) (hj : j < s) := hx (p + j) (by omega)
  have hi := (compatible σ 𝒞 s).evalNat_mem_range_homInclusion_of_pos
    (z := fun j ↦ x (p + j)) (a := fun j ↦ X (p + j + 1)) (b := fun j ↦ X (p + j)) hs hb
  rw [show p + (s - 1) = p + s - 1 by omega, add_zero] at hi
  have hzero : replaceBlock X p s (X p) 0 = X 0 := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact replaceBlock_self _ _ _ _
    · exact replaceBlock_of_lt _ _ _ _ hp
  have hsum : ∑ i ∈ Finset.range p, (σ (X i) - σ (X (i + 1))) = σ (X 0) - σ (X p) :=
    Finset.sum_range_sub' (fun i ↦ σ (X i)) p
  rw [stasheffTerm_def, stasheffTerm_def,
    eval_operation σ 𝒞 (by omega) (replaceBlock_mem_range_homInclusion
      (a := fun i ↦ X (i + 1)) (b := X) hx hi hps), hzero,
    eval_operation σ 𝒞 (a := fun j ↦ X (p + j + 1)) (b := fun j ↦ X (p + j)) hs hb,
    add_zero, evalNat_replaceBlock_smul _ _ _ (by omega), Finset.sum_add_distrib, hsum,
    smul_smul, smul_smul, smul_smul, ← negOnePowCast_add, ← negOnePowCast_add,
    ← negOnePowCast_add]
  congr 1
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : s ≤ n - p),
    Nat.cast_sub (by omega : p ≤ n)]
  conv_rhs => rw [← mul_one (negOnePowCast R _),
    ← negOnePowCast_two_mul (R := R) (σ (X p) - σ (X 0)),
    ← negOnePowCast_add]
  congr 1
  ring

private theorem stasheff (n : ℕ) (hn : 0 < n) (d : ℕ → ℤ) (x : ℕ → TotalHom R (RegradedQuiver σ))
    (hx : ∀ i < n, x i ∈ (totalGrading R (RegradedQuiver σ)).piece (d i)) :
    stasheffSum (shiftedOperation σ 𝒞) d x n = 0 := by
  refine stasheffSum_eq_zero_of_isPathCompatible (C := RegradedQuiver σ)
    (homogeneous σ 𝒞) (fun k _ ↦ shiftedCompatible σ 𝒞 k) hn ?_ d x hx
  intro X e y hy he
  simp only [incl] at hy
  have h := 𝒞.stasheff n (fun i ↦ e i + (σ (X i) - σ (X (i + 1)))) y fun i hi ↦ by
    rw [𝒞.grading_eq]
    exact (mem_piece σ (hy i hi)).1 (he i hi)
  change stasheffSum (operation σ 𝒞) e y n = (0 : TotalHom R C)
  erw [← smul_zero (negOnePowCast R (((n : ℤ) + 1) * σ (X 0))), ← h,
    stasheffSum_def, stasheffSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hp
  rw [Finset.mem_Icc] at hs
  exact term σ 𝒞 X e y hy hs.1 (by omega)

private noncomputable def algebra : AInfinityAlgebra R (TotalHom R (RegradedQuiver σ)) :=
  AInfinityAlgebra.ofStasheff (totalGrading R (RegradedQuiver σ)) (shiftedOperation σ 𝒞)
    (by
      apply MultilinearMap.ext
      intro x
      erw [shiftedOperation, operation, LinearMap.compMultilinearMap_apply,
        AInfinityAlgebra.m_zero, _root_.zero_apply, map_zero]) (homogeneous σ 𝒞) _
    (isSuspension_suspensionTaylor _ _) (stasheff σ 𝒞)

end RegradedQuiver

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
    exact shiftedCompatible σ 𝒞 n

private theorem regrade_m : (𝒞.regrade σ).m = shiftedOperation σ 𝒞 :=
  AInfinityAlgebra.ofStasheff_m _ _ _ _ _ _ _

/-- On a composable string only the shift of the final object enters the sign. -/
theorem regrade_m_homInclusion {n : ℕ} (X : Fin (n + 1) → C)
    (x : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    (𝒞.regrade σ).m n (fun i ↦ homInclusion _ _ (x i)) =
      negOnePowCast R (n * σ (X (Fin.last n))) •
        𝒞.m n (fun i ↦ homInclusion _ _ (x i)) := by
  erw [regrade_m, shiftedOperation, operation, LinearMap.compMultilinearMap_apply]
  have he : (fun i : Fin n ↦ homInclusion (C := RegradedQuiver σ) (R := R) (X i.rev.castSucc)
      (X i.rev.succ) (x i)) = (fun i ↦ homInclusion (R := R) (X i.rev.castSucc)
      (X i.rev.succ) (x i)) := by
    funext i
    erw [incl σ (X i.rev.castSucc) (X i.rev.succ)]
    rfl
  erw [he]
  exact targetSign_apply σ n ((𝒞.isPathCompatible_m n).mem_range_homInclusion X x)

/-- On raw shifted maps the differential carries the sign of the target shift. -/
@[simp]
theorem homDifferential_regrade (X Y : C) (f : homModule (R := R) X Y) :
    (𝒞.regrade σ).homDifferential X Y f = negOnePowCast R (σ Y) • 𝒞.homDifferential X Y f := by
  have h : 𝒞.m 1 ![homInclusion X Y f] ∈ LinearMap.range (homInclusion (R := R) X Y) := by
    rw [← AInfinityAlgebra.differential_apply, ← homInclusion_homDifferential]
    exact LinearMap.mem_range_self _ _
  erw [homDifferential_apply 𝒞, homDifferential_apply, regrade_m, shiftedOperation, operation,
    LinearMap.compMultilinearMap_apply, incl σ X Y, proj σ X Y,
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
  erw [comp_apply 𝒞, comp_apply, regrade_m, shiftedOperation, operation,
    LinearMap.compMultilinearMap_apply, incl σ Y Z, incl σ X Y, proj σ X Z,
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
  binary_left X Y f := by erw [comp_regrade, h.binary_left]
  binary_right X Y f := by erw [comp_regrade, h.binary_right]
  higher n hn x hx := by
    obtain ⟨i, X, hi⟩ := hx
    rw [incl] at hi
    erw [regrade_m, shiftedOperation, operation, LinearMap.compMultilinearMap_apply,
      h.m_eq_zero_of_eq_unit hn x hi, map_zero]
    rfl

end AInfinityCategory

/-- Objects `X[r]` of the formal shift closure, with the shifted hom grading. -/
abbrev AInfinityShiftClosure (C : Type u) :=
  RegradedQuiver (fun X : InducedQuiver C (Prod.fst : C × ℤ → C) ↦ X.obj.2)

/-- The formal shift of `X` by `r`. -/
@[expose]
def AInfinityShiftClosure.mk (X : C) (r : ℤ) : AInfinityShiftClosure C :=
  (⟨(X, r)⟩ : InducedQuiver C (Prod.fst : C × ℤ → C))

namespace AInfinityCategory

open RegradedQuiver

variable {R : Type w} [Ring R] [GradedLinearQuiver.{u, v, w} R C] in
/-- The grading on morphisms between formal shifts. -/
theorem grading_piece_shiftClosure (X Y : C) (r s p : ℤ) :
    (grading (R := R) (AInfinityShiftClosure.mk X r) (AInfinityShiftClosure.mk Y s)).piece p =
      (grading (R := R) X Y).piece (p + (s - r)) :=
  grading_piece (fun Z : InducedQuiver C (Prod.fst : C × ℤ → C) ↦ Z.obj.2)
    (AInfinityShiftClosure.mk X r) (AInfinityShiftClosure.mk Y s) p

variable {R : Type w} [CommRing R] [GradedLinearQuiver.{u, v, w} R C]
  (𝒞 : AInfinityCategory R C)

/-- Keller's shift closure `ℤ𝒞`, with one object for each pair `(X, r)`. -/
@[expose]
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
  erw [shiftClosure, regrade_m_homInclusion (𝒞.induced F) (fun Z ↦ Z.obj.2) Y x,
    induced_m_homInclusion 𝒞 F Y x, incl]
  rfl

/-- The differential from `X[r]` to `Y[s]` on raw maps. -/
@[simp]
theorem homDifferential_shiftClosure (X Y : C) (r s : ℤ) (f : homModule (R := R) X Y) :
    𝒞.shiftClosure.homDifferential (AInfinityShiftClosure.mk X r) (AInfinityShiftClosure.mk Y s) f =
      negOnePowCast R s • 𝒞.homDifferential X Y f := by
  erw [shiftClosure, homDifferential_regrade, homDifferential_induced]
  rfl

/-- Binary composition in the shift closure on raw maps. -/
@[simp]
theorem comp_shiftClosure (X Y Z : C) (r s t : ℤ) (g : homModule (R := R) Y Z)
    (f : homModule (R := R) X Y) :
    𝒞.shiftClosure.comp (AInfinityShiftClosure.mk X r) (AInfinityShiftClosure.mk Y s)
      (AInfinityShiftClosure.mk Z t) g f = 𝒞.comp X Y Z g f := by
  erw [shiftClosure, comp_regrade, comp_induced]
  rfl

open InducedQuiver

/-- Strict identities pull back along any object map, including maps with repeated objects. -/
theorem StrictUnit.induced {D : Type*} {𝒞 : AInfinityCategory R C}
    {e : ∀ X : C, homModule (R := R) X X} (h : 𝒞.StrictUnit e) (F : D → C) :
    (𝒞.induced F).StrictUnit (fun X ↦ e (F X.obj)) where
  degree_zero X := h.degree_zero _
  binary_left X Y f := by rw [comp_induced, h.binary_left]
  binary_right X Y f := by rw [comp_induced, h.binary_right]
  higher n hn x hx := by
    classical
    obtain ⟨i, X, hi⟩ := hx
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have he : x = fun j ↦ ∑ p ∈ (x j).support,
          homInclusion p.1 p.2 (homProjection p.1 p.2 (x j)) :=
        funext fun j ↦ by
          simp only [homProjection_apply, homInclusion_eq_lof, DirectSum.lof_eq_of,
            DirectSum.sum_support_of]
      rw [he, MultilinearMap.map_sum_finset]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      let y := fun j ↦ homInclusion (p j).1 (p j).2 (homProjection (p j).1 (p j).2 (x j))
      have hc := (𝒞.induced F).isPathCompatible_m (n + 1)
      by_cases hp : ∀ j : Fin n, (p j.succ).2 = (p j.castSucc).1
      · have hm := hc.mem_range_homInclusion_of_chain (fun j ↦ (p j).1) (fun j ↦ (p j).2)
          (fun j ↦ homProjection (p j).1 (p j).2 (x j)) hp rfl rfl
        have hy : totalHomMap R F ((𝒞.induced F).m (n + 1) y) = 0 := by
          rw [totalHomMap_induced_m_of_chain 𝒞 F (fun j ↦ (p j).1) (fun j ↦ (p j).2)
            (fun j ↦ LinearMap.mem_range_self _ _) (fun j k hjk ↦ by
              obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last (show j ≠ Fin.last n by
                intro hj; subst j; simp at hjk; omega)
              rw [show k = l.succ from Fin.ext hjk]
              exact hp l)]
          by_cases hpi : (X, X) = p i
          · refine h.m_eq_zero_of_eq_unit hn _ (i := i) (X := F X.obj) ?_
            rw [← hpi, hi, homProjection_homInclusion, totalHomMap_homInclusion]
          · apply MultilinearMap.map_coord_zero _ i
            simp [hi, homProjection_homInclusion_of_ne hpi]
        obtain ⟨g, hg⟩ := hm
        unfold y at hy
        rw [← hg, totalHomMap_homInclusion] at hy
        rw [← hg, (homInclusion_injective _ _).eq_iff.1 (hy.trans (map_zero _).symm), map_zero]
      · obtain ⟨j, hj⟩ := not_forall.1 hp
        exact hc.eq_zero_of_ne (fun j ↦ (p j).1) (fun j ↦ (p j).2)
          (fun j ↦ homProjection (p j).1 (p j).2 (x j)) j.castSucc j.succ rfl hj

/-- The shift closure of a strictly unital category is strictly unital. -/
theorem StrictlyUnital.shiftClosure {𝒞 : AInfinityCategory R C} (h : 𝒞.StrictlyUnital) :
    𝒞.shiftClosure.StrictlyUnital := by
  obtain ⟨e, he⟩ := h
  exact ⟨_, (he.induced (Prod.fst : C × ℤ → C)).regrade (fun X ↦ X.obj.2)⟩

end AInfinityCategory

end TauCeti
