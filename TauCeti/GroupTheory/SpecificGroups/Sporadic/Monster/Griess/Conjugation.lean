/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.Griess.Even
public import TauCeti.RepresentationTheory.InvariantForm

/-!
# The action of Conway's group `Q_x` on the even part of the Griess algebra

Conway's construction of the Monster realizes the centralizer `G_x0` of an involution, of shape
`2^{1+24}.Co₁`, on the Griess algebra `300_x ⊕ 98280_x ⊕ 98304_x`. Its normal subgroup is the
extraspecial group `Q_x` of order `2 ^ 25`, the diagonal extension
`TauCeti.BinaryCode.CodeLoop.DiagonalExtension` of the Parker loop. This file constructs the
action of `Q_x` on the even part `300_x ⊕ 98280_x` of the Griess algebra
(`TauCeti.BinaryGolay.GriessEven`) and proves that it is an action by automorphisms of the
algebra preserving its form.

An element `y` of `Q_x` acts trivially on `300_x`. On `98280_x`, the module of the odd functions
on the short elements of `Q_x`, it acts through the inner automorphism `x ↦ y * x * y⁻¹`
(`TauCeti.BinaryGolay.shortRep`): it carries Conway's vector `X_r` of a short element `r` to
`X_{y r y⁻¹}`, which is `X_r` when `y` commutes with `r` and `X_{x_{-1} r} = -X_r` otherwise.
The products of the Griess algebra are compatible with this action because conjugate elements of
`Q_x` have the same image in the Leech lattice modulo two, and hence the same operator
`λ_r ⊗ λ_r` (`TauCeti.BinaryGolay.shortOperator_mul_mul_inv`).

The action permutes the axes of the Griess algebra: the axis of the short element `r` is carried
to the axis of `y * r * y⁻¹`. So the orbit of the axis of `r` consists of the axes of `r` and
`x_{-1} * r`, and the elements of `Q_x` fixing the axis of `r` are the elements commuting with
`r`, which form a subgroup of order `2 ^ 24`. In the computation of the order of the Monster by
Höhn and Seysen this subgroup is the kernel of the homomorphism from the stabilizer of two axes
onto the second Conway group.

The vectors fixed by `Q_x` are the vectors of `300_x`. The elements acting trivially are the
central elements `1` and `x_{-1}`, because the short elements generate `Q_x`
(`TauCeti.BinaryGolay.closure_shortElements`); so the Leech lattice modulo two, the quotient of
`Q_x` by its centre, acts faithfully, and every element acts as an involution or as the identity.

## Main definitions

* `TauCeti.BinaryGolay.griessEvenConjRep`: the representation of `Q_x` on `300_x ⊕ 98280_x`.

## Main results

* `TauCeti.BinaryGolay.griessEvenMul_griessEvenConjRep`: the elements of `Q_x` act by
  automorphisms of the algebra.
* `TauCeti.BinaryGolay.isInvariantForm_griessEvenConjRep`: the form of the algebra is invariant.
* `TauCeti.BinaryGolay.griessEvenConjRep_griessAxis`: the element `y` carries the axis of `r` to
  the axis of `y * r * y⁻¹`.
* `TauCeti.BinaryGolay.griessEvenConjRep_griessAxis_eq_self_iff`,
  `TauCeti.BinaryGolay.ncard_setOf_griessEvenConjRep_griessAxis_eq_self`: the elements fixing the
  axis of `r` are the elements commuting with `r`, and there are `2 ^ 24` of them.
* `TauCeti.BinaryGolay.range_griessEvenConjRep_griessAxis`: the orbit of the axis of `r` consists
  of the axes of `r` and `x_{-1} * r`.
* `TauCeti.BinaryGolay.forall_griessEvenConjRep_apply_eq_iff_snd_eq_zero`: the vectors fixed by
  `Q_x` are the vectors of `300_x`.
* `TauCeti.BinaryGolay.ker_griessEvenConjRep`, `TauCeti.BinaryGolay.griessEvenConjRep_mul_self`:
  the kernel of the action is the centre of `Q_x`, and every element acts as an involution or as
  the identity.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540, §12.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §§2.1 and 3.
-/

public section

noncomputable section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop Sporadic

variable {θ : LoopFactorSet code}

variable (θ) in
/-- **The action of Conway's group `Q_x` on the even part `300_x ⊕ 98280_x` of the Griess
algebra**: an element `y` acts trivially on `300_x`, and on `98280_x` through the inner
automorphism `x ↦ y * x * y⁻¹` of `Q_x`, so that it carries Conway's vector `X_r` to
`X_{y r y⁻¹}`. -/
def griessEvenConjRep : Representation ℚ (DiagonalExtension θ) (GriessEven θ) :=
  (Representation.trivial ℚ (DiagonalExtension θ) leechLattice.form.selfAdjointSubmodule).prod
    ((shortRep ℚ θ).comp (MulAut.conj.codRestrict (shortAut θ) (conj_mem_shortAut θ)))

/-- An element `y` of `Q_x` carries the vector `(A, f)` of the even part of the Griess algebra to
`(A, y • f)`, for the action of the inner automorphism of `y` on `98280_x`. -/
theorem griessEvenConjRep_apply (y : DiagonalExtension θ) (a : GriessEven θ) :
    griessEvenConjRep θ y a =
      (a.1, shortRep ℚ θ ⟨MulAut.conj y, conj_mem_shortAut θ y⟩ a.2) := by
  simp [griessEvenConjRep]

/-- An element of `Q_x` fixes the component in `300_x` of a vector of the even part of the
Griess algebra. -/
@[simp]
theorem fst_griessEvenConjRep_apply (y : DiagonalExtension θ) (a : GriessEven θ) :
    (griessEvenConjRep θ y a).1 = a.1 := by
  rw [griessEvenConjRep_apply]

/-- An element `y` of `Q_x` acts on the component in `98280_x` of a vector of the even part of
the Griess algebra through the inner automorphism of `y`. -/
@[simp]
theorem snd_griessEvenConjRep_apply (y : DiagonalExtension θ) (a : GriessEven θ) :
    (griessEvenConjRep θ y a).2 = shortRep ℚ θ ⟨MulAut.conj y, conj_mem_shortAut θ y⟩ a.2 := by
  rw [griessEvenConjRep_apply]

/-- The action of `y` on a function `f` of `98280_x` is the function `x ↦ f (y⁻¹ * x * y)`. -/
theorem snd_griessEvenConjRep_apply_apply (y : DiagonalExtension θ) (a : GriessEven θ)
    (x : DiagonalExtension θ) :
    ((griessEvenConjRep θ y a).2 : DiagonalExtension θ → ℚ) x =
      (a.2 : DiagonalExtension θ → ℚ) (y⁻¹ * x * y) := by
  simp

/-- **The elements of `Q_x` act on the even part of the Griess algebra by automorphisms of the
algebra.** -/
theorem griessEvenMul_griessEvenConjRep (y : DiagonalExtension θ) (a b : GriessEven θ) :
    griessEvenMul θ (griessEvenConjRep θ y a) (griessEvenConjRep θ y b) =
      griessEvenConjRep θ y (griessEvenMul θ a b) := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun t ↦ ?_))
  · rw [fst_griessEvenConjRep_apply, coe_fst_griessEvenMul, coe_fst_griessEvenMul]
    simp only [fst_griessEvenConjRep_apply, snd_griessEvenConjRep_apply_apply]
    congr 2
    exact Fintype.sum_equiv (MulAut.conj y⁻¹).toEquiv _ _ fun s ↦ by simp
  · rw [snd_griessEvenConjRep_apply_apply, snd_griessEvenMul_apply, snd_griessEvenMul_apply]
    simp only [fst_griessEvenConjRep_apply, snd_griessEvenConjRep_apply_apply,
      shortOperator_inv_mul_mul]
    congr 2
    by_cases h : t ∈ shortElements θ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (inv_mul_mul_mem_shortElements_iff.mpr h)]
      exact Fintype.sum_equiv (MulAut.conj y⁻¹).toEquiv _ _ fun s ↦ by simp [mul_assoc]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (inv_mul_mul_mem_shortElements_iff.not.mpr h)]

/-- **The form of the even part of the Griess algebra is invariant under `Q_x`.** -/
theorem isInvariantForm_griessEvenConjRep :
    Representation.IsInvariantForm (griessEvenConjRep θ) (griessEvenForm θ) := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  refine Representation.isInvariantForm_iff.mpr fun y a b ↦ ?_
  rw [griessEvenForm_apply, griessEvenForm_apply]
  simp only [fst_griessEvenConjRep_apply, snd_griessEvenConjRep_apply_apply]
  congr 2
  exact Fintype.sum_equiv (MulAut.conj y⁻¹).toEquiv _ _ fun s ↦ by simp

/-- The elements of `Q_x` fix the identity of the Griess algebra. -/
@[simp]
theorem griessEvenConjRep_griessEvenOne (y : DiagonalExtension θ) :
    griessEvenConjRep θ y (griessEvenOne θ) = griessEvenOne θ :=
  Prod.ext (fst_griessEvenConjRep_apply y _) <| by simp

/-! ### The action on the axes -/

/-- **An element `y` of `Q_x` carries the axis of a short element `r` to the axis of
`y * r * y⁻¹`.** -/
@[simp]
theorem griessEvenConjRep_griessAxis (y : DiagonalExtension θ) (r : shortElements θ) :
    griessEvenConjRep θ y (griessAxis θ r) =
      griessAxis θ ⟨y * r * y⁻¹, mul_mul_inv_mem_shortElements_iff.mpr r.property⟩ :=
  Prod.ext (by simp) <| by simp

/-- **The elements of `Q_x` fixing the axis of a short element `r` are the elements commuting
with `r`.** -/
theorem griessEvenConjRep_griessAxis_eq_self_iff {y : DiagonalExtension θ}
    {r : shortElements θ} :
    griessEvenConjRep θ y (griessAxis θ r) = griessAxis θ r ↔
      Commute y (r : DiagonalExtension θ) := by
  rw [griessEvenConjRep_griessAxis, griessAxis_inj, Subtype.ext_iff, mul_inv_eq_iff_eq_mul,
    commute_iff_eq]

/-- An element of `Q_x` that does not commute with a short element `r` carries the axis of `r` to
the axis of `x_{-1} * r`. -/
theorem griessEvenConjRep_griessAxis_of_not_commute {y : DiagonalExtension θ}
    {r : shortElements θ} (h : ¬Commute y (r : DiagonalExtension θ)) :
    griessEvenConjRep θ y (griessAxis θ r) =
      griessAxis θ ⟨DiagonalExtension.ofLoop (-1) * (r : DiagonalExtension θ),
        ofLoop_neg_one_mul_mem_shortElements_iff.mpr r.property⟩ := by
  rw [griessEvenConjRep_griessAxis, griessAxis_inj, Subtype.ext_iff]
  exact DiagonalExtension.mul_mul_inv_eq_ofLoop_neg_one_mul_iff.mpr h

/-- **The orbit of an axis of the Griess algebra under `Q_x`** consists of the axes of the short
elements `r` and `x_{-1} * r`. -/
theorem range_griessEvenConjRep_griessAxis (r : shortElements θ) :
    Set.range (fun y ↦ griessEvenConjRep θ y (griessAxis θ r)) =
      {griessAxis θ r, griessAxis θ ⟨DiagonalExtension.ofLoop (-1) * (r : DiagonalExtension θ),
        ofLoop_neg_one_mul_mem_shortElements_iff.mpr r.property⟩} := by
  refine Set.ext fun v ↦ ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    by_cases h : Commute y (r : DiagonalExtension θ)
    · exact Or.inl (griessEvenConjRep_griessAxis_eq_self_iff.mpr h)
    · exact Or.inr (griessEvenConjRep_griessAxis_of_not_commute h)
  · rintro (rfl | rfl)
    · exact ⟨1, griessEvenConjRep_griessAxis_eq_self_iff.mpr (Commute.one_left _)⟩
    · -- The short element `r` is not central, so it is conjugate to `x_{-1} * r`.
      obtain ⟨y, hy⟩ := DiagonalExtension.exists_mul_mul_inv_eq_ofLoop_neg_one_mul
        (notMem_center_of_mem_shortElements r.property)
      exact ⟨y, griessEvenConjRep_griessAxis_of_not_commute
        (DiagonalExtension.mul_mul_inv_eq_ofLoop_neg_one_mul_iff.mp hy)⟩

/-- **The elements of `Q_x` fixing a given axis of the Griess algebra form a subgroup of order
`2 ^ 24`**, the centralizer of the short element of the axis. -/
theorem ncard_setOf_griessEvenConjRep_griessAxis_eq_self (r : shortElements θ) :
    {y | griessEvenConjRep θ y (griessAxis θ r) = griessAxis θ r}.ncard = 16777216 := by
  have h : {y | griessEvenConjRep θ y (griessAxis θ r) = griessAxis θ r} =
      (Subgroup.centralizer {(r : DiagonalExtension θ)} : Set (DiagonalExtension θ)) :=
    Set.ext fun y ↦ griessEvenConjRep_griessAxis_eq_self_iff.trans <| by
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm]
  rw [h, ← Nat.card_coe_set_eq]
  exact natCard_centralizer_singleton_diagonalExtension_codeLoop
    (notMem_center_of_mem_shortElements r.property)

/-! ### The fixed vectors and the kernel of the action -/

/-- **The vectors of the even part of the Griess algebra fixed by `Q_x` are the vectors of
`300_x`**: a vector is fixed by every element of `Q_x` exactly when its component in `98280_x` is
zero. -/
theorem forall_griessEvenConjRep_apply_eq_iff_snd_eq_zero {a : GriessEven θ} :
    (∀ y, griessEvenConjRep θ y a = a) ↔ a.2 = 0 := by
  refine ⟨fun h ↦ Subtype.ext (funext fun x ↦ ?_), fun h y ↦
    Prod.ext (fst_griessEvenConjRep_apply y a) <| by rw [snd_griessEvenConjRep_apply, h, map_zero]⟩
  rw [Submodule.coe_zero, Pi.zero_apply]
  by_cases hx : x ∈ shortElements θ
  · -- Some element `y` conjugates the short element `x` to `x_{-1} * x`, and the value of the
    -- function at `x_{-1} * x` is the negative of its value at `x`.
    obtain ⟨y, hy⟩ := DiagonalExtension.exists_mul_mul_inv_eq_ofLoop_neg_one_mul
      (notMem_center_of_mem_shortElements hx)
    have h1 := congrArg (fun b : GriessEven θ ↦ (b.2 : DiagonalExtension θ → ℚ) x) (h y⁻¹)
    simp only [snd_griessEvenConjRep_apply_apply, inv_inv, hy] at h1
    have h2 := apply_map_of_mem_oddSupported a.2.property x
    linarith
  · exact apply_eq_zero_of_mem_oddSupported a.2.property hx

/-- **The elements of `Q_x` acting trivially on the even part of the Griess algebra are the
central elements `1` and `x_{-1}`.** -/
theorem ker_griessEvenConjRep :
    (griessEvenConjRep θ).ker = Subgroup.center (DiagonalExtension θ) := by
  ext y
  rw [MonoidHom.mem_ker]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [← centralizer_shortElements, Subgroup.mem_centralizer_iff]
    intro r hr
    have h := griessEvenConjRep_griessAxis_eq_self_iff (y := y) (r := ⟨r, hr⟩)
    rw [hy, one_apply_eq_self] at h
    exact (h.mp rfl).eq.symm
  · refine LinearMap.ext fun a ↦ Prod.ext (fst_griessEvenConjRep_apply y a)
      (Subtype.ext (funext fun x ↦ ?_))
    rw [snd_griessEvenConjRep_apply_apply, mul_assoc, Subgroup.mem_center_iff.mp hy,
      inv_mul_cancel_left, one_apply_eq_self]

/-- The central element `x_{-1}` of `Q_x` acts trivially on the even part of the Griess
algebra. -/
@[simp]
theorem griessEvenConjRep_ofLoop_neg_one :
    griessEvenConjRep θ (DiagonalExtension.ofLoop (-1)) = 1 :=
  MonoidHom.mem_ker.mp <| by
    rw [ker_griessEvenConjRep]
    exact DiagonalExtension.ofLoop_neg_one_mem_center

/-- **Every element of `Q_x` acts on the even part of the Griess algebra as an involution or as
the identity.** -/
theorem griessEvenConjRep_mul_self (y : DiagonalExtension θ) :
    griessEvenConjRep θ y * griessEvenConjRep θ y = 1 := by
  rw [← map_mul, ← MonoidHom.mem_ker, ker_griessEvenConjRep, ← sq]
  exact (isExtraspecial_diagonalExtension_codeLoop θ).pow_mem_center y

end TauCeti.BinaryGolay
