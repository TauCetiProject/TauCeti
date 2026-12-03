/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.Basic
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent
import TauCeti.Analysis.Matrix.Normed

/-!
# Continuity of `K₁` along C⋆-inductive limits

Let `(A i, f i j)` be a directed system of C⋆-algebras, possibly without unit and with connecting
maps that need not be injective, and `L = CStarInductiveLimit A f` its C⋆-inductive limit with
canonical maps `of i : A i → L`. The stable component group `π₀GL_∞(L⁺)` of the unitization, which
is the nonunital `K₁(L)` (`TauCeti.UnitizationKOne.eq_top`), is the colimit of those of the
stages:

* every invertible matrix over `L⁺` has the class of the image of an invertible matrix over some
  `(A i)⁺` (`TauCeti.CStarInductiveLimit.exists_stableComponentGroup_map_of_eq`);
* an invertible matrix over `(A i)⁺` whose image has trivial class over `L⁺` already has trivial
  class over some later `(A j)⁺`
  (`TauCeti.CStarInductiveLimit.exists_stableComponentGroup_map_f_eq_one`).

The same statements for `TauCeti.UnitizationKOne` are
`TauCeti.CStarInductiveLimit.exists_unitizationKOne_map_of_eq` and
`TauCeti.CStarInductiveLimit.exists_unitizationKOne_map_f_eq_one`.

The proofs perturb, for the `L∞` operator norm on matrices. Every element of `L` is approximated
by images of elements of a stage, and an element of `(A i)⁺` whose image in `L⁺` is small has small
images in the later stages (`TauCeti.CStarInductiveLimit.norm_of`), since its scalar part is
bounded by the norm of its image. For the surjectivity, an invertible `u` and its inverse are
approximated by images of matrices `x`, `y` over a stage; in a later stage `x y` and `y x` are
within `1` of the identity, so `x` is invertible there, and its image is within `‖u⁻¹‖⁻¹` of `u`,
hence in the component of `u`. For the injectivity, an invertible matrix in the identity component
over `L⁺` is a finite product of exponentials; approximating the exponents from a stage gives a
matrix `w` in the identity component of that stage whose image is close to the given one, and the
quotient becomes within `1` of the identity in a later stage.

## Main definitions

* `TauCeti.CStarInductiveLimit.unitizedOf`, `TauCeti.CStarInductiveLimit.unitizedF`: the canonical
  and connecting maps on unitizations, as ring homomorphisms.

## Main statements

* `TauCeti.CStarInductiveLimit.exists_mk_units_map_unitizedOf_eq`
* `TauCeti.CStarInductiveLimit.exists_stableComponentGroup_map_of_eq`
* `TauCeti.CStarInductiveLimit.exists_stableComponentGroup_map_f_eq_one`
* `TauCeti.CStarInductiveLimit.exists_unitizationKOne_map_of_eq`
* `TauCeti.CStarInductiveLimit.exists_unitizationKOne_map_f_eq_one`

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  8.1.5.
-/

public section

noncomputable section

open Matrix NormedSpace

namespace TauCeti

namespace CStarInductiveLimit

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {A : ι → Type*}
  [∀ i, NonUnitalCStarAlgebra (A i)] {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {f : ∀ _ _ h, T h}
  [∀ i j (h : i ≤ j), FunLike (T h) (A i) (A j)]
  [∀ i j (h : i ≤ j), NonUnitalAlgHomClass (T h) ℂ (A i) (A j)]
  [∀ i j (h : i ≤ j), StarHomClass (T h) (A i) (A j)] [DirectedSystem A (f · · ·)]

/-! ### Unitized canonical and connecting maps -/

variable (A f) in
/-- The canonical map `(A i)⁺ → L⁺` on unitizations, as a ring homomorphism. -/
def unitizedOf (i : ι) : Unitization ℂ (A i) →+* Unitization ℂ (CStarInductiveLimit A f) :=
  (Unitization.starMap (of A f i) : Unitization ℂ (A i) →⋆ₐ[ℂ] _)

variable (A f) in
/-- The connecting map `(A i)⁺ → (A j)⁺` on unitizations, as a ring homomorphism. -/
def unitizedF {i j : ι} (h : i ≤ j) : Unitization ℂ (A i) →+* Unitization ℂ (A j) :=
  (Unitization.starMap (NonUnitalStarAlgHom.ofClass (f i j h)) : Unitization ℂ (A i) →⋆ₐ[ℂ] _)

theorem unitizedOf_def (i : ι) :
    unitizedOf A f i =
      (Unitization.starMap (of A f i) : Unitization ℂ (A i) →⋆ₐ[ℂ] _) := (rfl)

omit [IsDirectedOrder ι] [Nonempty ι] [DirectedSystem A (f · · ·)] in
theorem unitizedF_def {i j : ι} (h : i ≤ j) :
    unitizedF A f h =
      (Unitization.starMap (NonUnitalStarAlgHom.ofClass (f i j h)) :
        Unitization ℂ (A i) →⋆ₐ[ℂ] _) := (rfl)

theorem unitizedOf_apply (i : ι) (x : Unitization ℂ (A i)) :
    unitizedOf A f i x = Unitization.inl x.fst + (of A f i x.snd : Unitization ℂ _) := by
  conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
  rw [map_add, unitizedOf_def]
  simp [Unitization.algebraMap_eq_inl]

omit [IsDirectedOrder ι] [Nonempty ι] [DirectedSystem A (f · · ·)] in
theorem unitizedF_apply {i j : ι} (h : i ≤ j) (x : Unitization ℂ (A i)) :
    unitizedF A f h x = Unitization.inl x.fst + (f i j h x.snd : Unitization ℂ (A j)) := by
  conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
  rw [map_add, unitizedF_def]
  simp [Unitization.algebraMap_eq_inl]

theorem continuous_unitizedOf (i : ι) : Continuous (unitizedOf A f i) :=
  Unitization.continuous_starMap _

omit [IsDirectedOrder ι] [Nonempty ι] [DirectedSystem A (f · · ·)] in
theorem continuous_unitizedF {i j : ι} (h : i ≤ j) : Continuous (unitizedF A f h) :=
  Unitization.continuous_starMap _

@[simp] theorem unitizedOf_unitizedF {i j : ι} (h : i ≤ j) (x : Unitization ℂ (A i)) :
    unitizedOf A f j (unitizedF A f h x) = unitizedOf A f i x := by
  simp [unitizedOf_apply, unitizedF_apply, of_f]

omit [IsDirectedOrder ι] [Nonempty ι] in
@[simp] theorem unitizedF_unitizedF {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k)
    (x : Unitization ℂ (A i)) :
    unitizedF A f hjk (unitizedF A f hij x) = unitizedF A f (hij.trans hjk) x := by
  simp [unitizedF_apply, DirectedSystem.map_map (f := (f · · ·))]

/-! ### Estimates -/

private theorem norm_inl_eq {B : Type*} [NonUnitalCStarAlgebra B] (c : ℂ) :
    ‖(Unitization.inl c : Unitization ℂ B)‖ = ‖c‖ := by
  rw [← Unitization.algebraMap_eq_inl, norm_algebraMap']

private theorem norm_fst_le {B : Type*} [NonUnitalCStarAlgebra B] (x : Unitization ℂ B) :
    ‖x.fst‖ ≤ ‖x‖ := by
  rw [Unitization.norm_eq_sup]
  exact le_sup_left

private theorem norm_le_norm_fst_add {B : Type*} [NonUnitalCStarAlgebra B]
    (x : Unitization ℂ B) : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
  exact (norm_add_le _ _).trans_eq (by rw [norm_inl_eq, Unitization.norm_inr])

/-- If finitely many elements of `(A i)⁺` have images of norm `< δ` in `L⁺`, their images in some
later stage all have norm `< 3 δ`. -/
private theorem exists_forall_norm_unitizedF_lt {β : Type*} [Finite β] {i : ι}
    (z : β → Unitization ℂ (A i)) {δ : ℝ} (h : ∀ b, ‖unitizedOf A f i (z b)‖ < δ) :
    ∃ j, ∃ hij : i ≤ j, ∀ b, ‖unitizedF A f hij (z b)‖ < 3 * δ := by
  have hfst (b : β) : ‖(z b).fst‖ ≤ ‖unitizedOf A f i (z b)‖ := by
    simpa [unitizedOf_apply] using norm_fst_le (unitizedOf A f i (z b))
  have hsnd (b : β) : ‖of A f i (z b).snd‖ < 2 * δ := by
    have e : (of A f i (z b).snd : Unitization ℂ (CStarInductiveLimit A f)) =
        unitizedOf A f i (z b) - Unitization.inl (z b).fst := by
      rw [unitizedOf_apply]; abel
    calc ‖of A f i (z b).snd‖
        = ‖(of A f i (z b).snd : Unitization ℂ (CStarInductiveLimit A f))‖ :=
          (Unitization.norm_inr _).symm
      _ ≤ ‖unitizedOf A f i (z b)‖ + ‖(z b).fst‖ := by
          rw [e]; exact (norm_sub_le _ _).trans_eq (by rw [norm_inl_eq])
      _ < 2 * δ := by linarith [h b, hfst b]
  obtain ⟨j, hij, hj⟩ := exists_forall_norm_lt (fun b ↦ (z b).snd) hsnd
  refine ⟨j, hij, fun b ↦ ?_⟩
  calc ‖unitizedF A f hij (z b)‖ ≤ ‖(z b).fst‖ + ‖f i j hij (z b).snd‖ := by
        simpa [unitizedF_apply] using norm_le_norm_fst_add (unitizedF A f hij (z b))
    _ < 3 * δ := by linarith [h b, hfst b, hj b]

open scoped Matrix.Norms.Operator in
/-- A matrix whose entries have norm at most `c` has `L∞` operator norm at most `k c`. -/
private theorem norm_le_of_forall_norm_apply_le {R : Type*} [NormedRing R] {k : ℕ}
    {N : Matrix (Fin k) (Fin k) R} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a b, ‖N a b‖ ≤ c) :
    ‖N‖ ≤ k * c := by
  have hsum (a : Fin k) : ∑ b, ‖N a b‖₊ ≤ (k : NNReal) * c.toNNReal := by
    calc ∑ b, ‖N a b‖₊ ≤ ∑ _b : Fin k, c.toNNReal :=
          Finset.sum_le_sum fun b _ ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hc]; exact h a b
      _ = (k : NNReal) * c.toNNReal := by simp
  rw [linfty_opNorm_def]
  exact (NNReal.coe_le_coe.mpr (Finset.sup_le fun a _ ↦ hsum a)).trans_eq
    (by rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hc])

open scoped Matrix.Norms.Operator in
/-- If finitely many matrices over `(A i)⁺` have images of norm `< δ` over `L⁺`, their images over
some later stage all have norm at most `3 k δ`. -/
private theorem exists_forall_norm_mapMatrix_unitizedF_le {β : Type*} [Finite β] {k : ℕ}
    {i : ι} (M : β → Matrix (Fin k) (Fin k) (Unitization ℂ (A i))) {δ : ℝ}
    (h : ∀ b, ‖(unitizedOf A f i).mapMatrix (M b)‖ < δ) :
    ∃ j, ∃ hij : i ≤ j, ∀ b, ‖(unitizedF A f hij).mapMatrix (M b)‖ ≤ k * (3 * δ) := by
  obtain ⟨j, hij, hj⟩ := exists_forall_norm_unitizedF_lt (A := A) (f := f)
    (fun p : β × Fin k × Fin k ↦ M p.1 p.2.1 p.2.2) fun p ↦
      (norm_apply_le_linfty_opNorm ((unitizedOf A f i).mapMatrix (M p.1)) p.2.1 p.2.2).trans_lt
        (h p.1)
  refine ⟨j, hij, fun b ↦ ?_⟩
  have hδ : 0 ≤ 3 * δ := by
    have := h b
    linarith [norm_nonneg ((unitizedOf A f i).mapMatrix (M b))]
  exact norm_le_of_forall_norm_apply_le hδ fun a c ↦ (hj (b, a, c)).le

/-- An element `x` of a complete normed ring is invertible if `x y` and `y x` are within `1` of the
identity. -/
private theorem isUnit_of_norm_mul_sub_one_lt {S : Type*} [NormedRing S] [HasSummableGeomSeries S]
    {x y : S} (h₁ : ‖x * y - 1‖ < 1) (h₂ : ‖y * x - 1‖ < 1) : IsUnit x := by
  have hu (p : S) (hp : ‖p - 1‖ < 1) : IsUnit p := by
    have := (Units.oneSub (1 - p) (by rwa [norm_sub_rev])).isUnit
    rwa [Units.val_oneSub, sub_sub_cancel] at this
  obtain ⟨p, hp⟩ := hu _ h₁
  obtain ⟨q, hq⟩ := hu _ h₂
  refine isUnit_iff_exists_and_exists.mpr ⟨⟨y * ↑p⁻¹, ?_⟩, ⟨↑q⁻¹ * y, ?_⟩⟩
  · rw [← mul_assoc, ← hp, Units.mul_inv]
  · rw [mul_assoc, ← hq, Units.inv_mul]

/-- The `L∞` operator-norm ball of radius one about `1` lies in the identity component. -/
private theorem mem_connectedComponentOfOne_of_norm_sub_one_lt {R : Type*} [NormedRing R]
    [NormedSpace ℝ R] [CompleteSpace R] {k : ℕ} {g : GL (Fin k) R}
    (hg : letI := Matrix.linftyOpNormedRing (n := Fin k) (α := R); ‖g.val - 1‖ < 1) :
    g ∈ Subgroup.connectedComponentOfOne (GL (Fin k) R) := by
  rw [← Matrix.GeneralLinearGroup.closure_setOf_norm_sub_one_lt_eq_connectedComponentOfOne]
  exact Subgroup.subset_closure hg

/-- If `‖P - U‖ ≤ η` and `‖Q - V‖ ≤ η` with `U V = 1` and `η ≤ 1`, then
`‖P Q - 1‖ ≤ η (‖U‖ + ‖V‖ + 1)`. -/
private theorem norm_mul_sub_one_le {S : Type*} [NormedRing S] {U V P Q : S} (hUV : U * V = 1)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hP : ‖P - U‖ ≤ η) (hQ : ‖Q - V‖ ≤ η) :
    ‖P * Q - 1‖ ≤ η * (‖U‖ + ‖V‖ + 1) := by
  have hQ' : ‖Q‖ ≤ ‖V‖ + η := by
    have := norm_add_le (Q - V) V; rw [sub_add_cancel] at this; linarith
  have e : P * Q - 1 = (P - U) * Q + U * (Q - V) := by
    rw [sub_mul, mul_sub, hUV]; abel
  rw [e]
  calc ‖(P - U) * Q + U * (Q - V)‖ ≤ ‖P - U‖ * ‖Q‖ + ‖U‖ * ‖Q - V‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ η * (‖V‖ + η) + ‖U‖ * η := by gcongr
    _ ≤ η * (‖U‖ + ‖V‖ + 1) := by nlinarith [norm_nonneg U, norm_nonneg V]

/-- The entries of the difference between the image of a lift of `M` and `M`. -/
private theorem mapMatrix_unitizedOf_lift_sub_apply {k : ℕ} {j : ι}
    (M : Matrix (Fin k) (Fin k) (Unitization ℂ (CStarInductiveLimit A f)))
    (a : Fin k → Fin k → A j) (r s : Fin k) :
    ((unitizedOf A f j).mapMatrix
      (fun r s ↦ Unitization.inl (M r s).fst + (a r s : Unitization ℂ (A j))) - M) r s =
      ((of A f j (a r s) - (M r s).snd : CStarInductiveLimit A f) :
        Unitization ℂ (CStarInductiveLimit A f)) := by
  rw [Matrix.sub_apply]
  change unitizedOf A f j (Unitization.inl (M r s).fst + (a r s : Unitization ℂ (A j))) -
    M r s = _
  rw [unitizedOf_apply]
  ext <;> simp

open scoped Matrix.Norms.Operator in
/-- **Uniform approximation of matrices.** Finitely many matrices over `L⁺` are within `k ε` of
images of matrices over a common stage `(A j)⁺`, with `j` above any given index. -/
private theorem exists_forall_norm_mapMatrix_unitizedOf_sub_le {β : Type*} [Finite β] {k : ℕ}
    (M : β → Matrix (Fin k) (Fin k) (Unitization ℂ (CStarInductiveLimit A f))) (i₀ : ι) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ j, i₀ ≤ j ∧ ∃ X : β → Matrix (Fin k) (Fin k) (Unitization ℂ (A j)),
      ∀ b, ‖(unitizedOf A f j).mapMatrix (X b) - M b‖ ≤ k * ε := by
  obtain ⟨j, hj, a, ha⟩ := exists_forall_norm_of_sub_lt (A := A) (f := f)
    (fun p : β × Fin k × Fin k ↦ (M p.1 p.2.1 p.2.2).snd) i₀ hε
  refine ⟨j, hj, fun b r s ↦ Unitization.inl (M b r s).fst + (a (b, r, s) : Unitization ℂ _),
    fun b ↦ norm_le_of_forall_norm_apply_le hε.le fun r s ↦ ?_⟩
  rw [mapMatrix_unitizedOf_lift_sub_apply (A := A) (f := f) (M b) (fun r s ↦ a (b, r, s)),
    Unitization.norm_inr]
  exact (ha (b, r, s)).le

open scoped Matrix.Norms.Operator in
/-- **Invertibility in a later stage.** If the images over `L⁺` of `x y - 1` and `y x - 1` are
small, then `x` becomes invertible over some later stage. -/
private theorem exists_isUnit_mapMatrix_unitizedF {k : ℕ} {i : ι}
    {X Y : Matrix (Fin k) (Fin k) (Unitization ℂ (A i))}
    (hXY : ‖(unitizedOf A f i).mapMatrix (X * Y - 1)‖ < 1 / (3 * (k + 1)))
    (hYX : ‖(unitizedOf A f i).mapMatrix (Y * X - 1)‖ < 1 / (3 * (k + 1))) :
    ∃ j, ∃ hij : i ≤ j, IsUnit ((unitizedF A f hij).mapMatrix X) := by
  obtain ⟨j, hij, hj⟩ := exists_forall_norm_mapMatrix_unitizedF_le (A := A) (f := f)
    (fun b : Bool ↦ if b then X * Y - 1 else Y * X - 1)
    fun b ↦ by cases b <;> [exact hYX; exact hXY]
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hsmall : (k : ℝ) * (3 * (1 / (3 * (k + 1)))) < 1 := by
    have : (k : ℝ) * (3 * (1 / (3 * (k + 1)))) = k / (k + 1) := by field_simp
    rw [this, div_lt_one hk]
    linarith
  refine ⟨j, hij, isUnit_of_norm_mul_sub_one_lt
    (y := (unitizedF A f hij).mapMatrix Y) ?_ ?_⟩
  · have := hj true
    simp only [↓reduceIte, map_sub, map_mul, map_one] at this
    exact this.trans_lt hsmall
  · have := hj false
    simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_mul, map_one] at this
    exact this.trans_lt hsmall

/-- The canonical map of a later stage after the connecting map is the canonical map, on
matrices. -/
private theorem mapMatrix_unitizedOf_mapMatrix_unitizedF {k : ℕ} {i j : ι} (hij : i ≤ j)
    (X : Matrix (Fin k) (Fin k) (Unitization ℂ (A i))) :
    (unitizedOf A f j).mapMatrix ((unitizedF A f hij).mapMatrix X) =
      (unitizedOf A f i).mapMatrix X := by
  exact Matrix.ext fun r s ↦ by simp [RingHom.mapMatrix_apply, Matrix.map_apply]

/-! ### Surjectivity -/

open scoped Matrix.Norms.Operator in
/-- **Every invertible matrix over `L⁺` comes from a stage up to the identity component.** For an
invertible matrix `u` over `L⁺` there is an invertible matrix `v` over some `(A i)⁺` whose image
has the class of `u` in `π₀GL_∞(L⁺)`. -/
theorem exists_mk_units_map_unitizedOf_eq (n : ℕ)
    (u : GL (Fin n) (Unitization ℂ (CStarInductiveLimit A f))) :
    ∃ i, ∃ v : GL (Fin n) (Unitization ℂ (A i)),
      StableComponentGroup.mk _ n (Units.map (unitizedOf A f i).mapMatrix.toMonoidHom v) =
        StableComponentGroup.mk _ n u := by
  set C : ℝ := ‖u.val‖ + ‖u⁻¹.val‖ + 1 with hC
  have hC1 : 1 ≤ C := by have := norm_nonneg u.val; have := norm_nonneg u⁻¹.val; linarith
  have hk : (0 : ℝ) < n + 1 := by positivity
  set η : ℝ := 1 / (6 * (n + 1) * C) with hη_def
  have hη : 0 < η := by positivity
  have hηC : η * C < 1 / (3 * (n + 1)) := by
    rw [hη_def, div_mul_eq_mul_div, one_mul, mul_comm (6 * _) C, ← div_div,
      div_self (by positivity)]
    gcongr; linarith
  have hθ1 : (1 : ℝ) / (3 * (n + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hη1 : η ≤ 1 := by nlinarith
  obtain ⟨i, -, XY, hXY⟩ := exists_forall_norm_mapMatrix_unitizedOf_sub_le (A := A) (f := f)
    (fun b : Bool ↦ if b then u⁻¹.val else u.val) (Classical.arbitrary ι)
    (show 0 < η / (n + 1) by positivity)
  have hnε : (n : ℝ) * (η / (n + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ hk]; nlinarith
  have hX := (hXY false).trans hnε
  have hY := (hXY true).trans hnε
  simp only [Bool.false_eq_true, ↓reduceIte] at hX hY
  obtain ⟨j, hij, hunit⟩ := exists_isUnit_mapMatrix_unitizedF (A := A) (f := f)
    (X := XY false) (Y := XY true)
    (by rw [map_sub, map_mul, map_one]
        exact (norm_mul_sub_one_le u.mul_inv hη.le hη1 hX hY).trans_lt hηC)
    (by rw [map_sub, map_mul, map_one]
        exact ((norm_mul_sub_one_le u.inv_mul hη.le hη1 hY hX).trans_eq
          (by rw [hC]; ring)).trans_lt hηC)
  refine ⟨j, hunit.unit, ?_⟩
  have hc : u⁻¹ * Units.map (unitizedOf A f j).mapMatrix.toMonoidHom hunit.unit ∈
      Subgroup.connectedComponentOfOne _ := by
    refine mem_connectedComponentOfOne_of_norm_sub_one_lt ?_
    rw [Units.val_mul, Units.coe_map]
    change ‖u⁻¹.val * (unitizedOf A f j).mapMatrix hunit.unit.val - 1‖ < 1
    rw [IsUnit.unit_spec, mapMatrix_unitizedOf_mapMatrix_unitizedF]
    calc ‖u⁻¹.val * (unitizedOf A f i).mapMatrix (XY false) - 1‖
        = ‖u⁻¹.val * ((unitizedOf A f i).mapMatrix (XY false) - u.val)‖ := by
          rw [mul_sub, u.inv_mul]
      _ ≤ ‖u⁻¹.val‖ * η := (norm_mul_le _ _).trans (by gcongr)
      _ ≤ η * C := by rw [mul_comm, hC]; gcongr; linarith [norm_nonneg u.val]
      _ < 1 := hηC.trans_le hθ1
  have := StableComponentGroup.mk_eq_one_of_mem_connectedComponentOfOne hc
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm

/-- **Every class of `π₀GL_∞(L⁺)` comes from a stage.** -/
theorem exists_stableComponentGroup_map_of_eq
    (x : StableComponentGroup (Unitization ℂ (CStarInductiveLimit A f))) :
    ∃ i, ∃ y : StableComponentGroup (Unitization ℂ (A i)),
      StableComponentGroup.map (unitizedOf A f i) (continuous_unitizedOf i) y = x := by
  obtain ⟨n, u, rfl⟩ := StableComponentGroup.exists_mk x
  obtain ⟨i, v, hv⟩ := exists_mk_units_map_unitizedOf_eq n u
  exact ⟨i, StableComponentGroup.mk _ n v, by rw [StableComponentGroup.map_mk, hv]⟩

/-! ### Injectivity -/

section Injectivity

attribute [local instance] normedAlgebraRatOfReal

private theorem nat_mul_three_mul_lt_one (k : ℕ) : (k : ℝ) * (3 * (1 / (3 * (k + 1)))) < 1 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have : (k : ℝ) * (3 * (1 / (3 * (k + 1)))) = k / (k + 1) := by field_simp
  rw [this, div_lt_one hk]
  linarith

private theorem units_map_unitizedOf_units_map_unitizedF {k : ℕ} {i j : ι} (hij : i ≤ j)
    (g : GL (Fin k) (Unitization ℂ (A i))) :
    Units.map (unitizedOf A f j).mapMatrix.toMonoidHom
        (Units.map (unitizedF A f hij).mapMatrix.toMonoidHom g) =
      Units.map (unitizedOf A f i).mapMatrix.toMonoidHom g :=
  Units.ext (mapMatrix_unitizedOf_mapMatrix_unitizedF hij g.val)

omit [IsDirectedOrder ι] [Nonempty ι] in
private theorem units_map_unitizedF_units_map_unitizedF {k : ℕ} {i j l : ι} (hij : i ≤ j)
    (hjl : j ≤ l) (g : GL (Fin k) (Unitization ℂ (A i))) :
    Units.map (unitizedF A f hjl).mapMatrix.toMonoidHom
        (Units.map (unitizedF A f hij).mapMatrix.toMonoidHom g) =
      Units.map (unitizedF A f (hij.trans hjl)).mapMatrix.toMonoidHom g :=
  Units.ext (Matrix.ext fun r s ↦ by simp [RingHom.mapMatrix_apply, Matrix.map_apply])

open scoped Matrix.Norms.Operator in
/-- **Triviality descends to a stage.** An invertible matrix over `(A i)⁺` whose image lies in the
identity component over `L⁺` lies in the identity component over some later stage. -/
private theorem exists_units_map_unitizedF_mem_connectedComponentOfOne {k : ℕ} {i : ι}
    (g : GL (Fin k) (Unitization ℂ (A i)))
    (hg : Units.map (unitizedOf A f i).mapMatrix.toMonoidHom g ∈
      Subgroup.connectedComponentOfOne (GL (Fin k) (Unitization ℂ (CStarInductiveLimit A f)))) :
    ∃ j, ∃ hij : i ≤ j, Units.map (unitizedF A f hij).mapMatrix.toMonoidHom g ∈
      Subgroup.connectedComponentOfOne (GL (Fin k) (Unitization ℂ (A j))) := by
  set G := Units.map (unitizedOf A f i).mapMatrix.toMonoidHom g
  obtain ⟨l, hl⟩ := mem_connectedComponentOfOne_iff_exists_prod_expUnit.mp hg
  set θ : ℝ := 1 / (3 * (k + 1))
  have hθ : 0 < θ := by positivity
  let Φ : (Fin l.length → Matrix (Fin k) (Fin k) (Unitization ℂ (CStarInductiveLimit A f))) →
      GL (Fin k) (Unitization ℂ (CStarInductiveLimit A f)) :=
    fun d ↦ (List.ofFn fun r ↦ expUnit (d r)).prod
  have hΦ : Continuous Φ := by
    simp only [Φ, List.ofFn_eq_map]
    exact continuous_list_prod _ fun r _ ↦ continuous_expUnit.comp (continuous_apply r)
  have hΦc : Φ l.get = G := by
    simp only [Φ]
    rw [← hl]
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  set W : Set (GL (Fin k) (Unitization ℂ (CStarInductiveLimit A f))) :=
    {h | ‖(G⁻¹ * h).val - 1‖ < θ}
  have hW : IsOpen W :=
    isOpen_lt (continuous_norm.comp ((Units.continuous_val.comp
      (continuous_const.mul continuous_id)).sub continuous_const)) continuous_const
  have hGW : Φ l.get ∈ W := by simp [W, hΦc, hθ]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hW.preimage hΦ) l.get hGW
  have hk : (0 : ℝ) < k + 1 := by positivity
  obtain ⟨j, hij, D, hD⟩ := exists_forall_norm_mapMatrix_unitizedOf_sub_le (A := A) (f := f)
    l.get i (show 0 < δ / (k + 1) by positivity)
  have hkδ : (k : ℝ) * (δ / (k + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ hk]; nlinarith
  have hmem : (fun r ↦ (unitizedOf A f j).mapMatrix (D r)) ∈ Metric.ball l.get δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro r
    rw [dist_eq_norm]
    exact (hD r).trans_lt hkδ
  have hΦW := hball hmem
  set w : GL (Fin k) (Unitization ℂ (A j)) := (List.ofFn fun r ↦ expUnit (D r)).prod
  have hw : w ∈ Subgroup.connectedComponentOfOne (GL (Fin k) (Unitization ℂ (A j))) := by
    have := list_prod_map_expUnit_mem_connectedComponentOfOne (List.ofFn D)
    rwa [List.map_ofFn] at this
  have hρw : Units.map (unitizedOf A f j).mapMatrix.toMonoidHom w =
      Φ fun r ↦ (unitizedOf A f j).mapMatrix (D r) := by
    simp only [w, Φ, map_list_prod, List.map_ofFn]
    congr 1
    refine List.ofFn_inj.mpr (funext fun r ↦ Units.ext ?_)
    simp only [Function.comp_apply, Units.coe_map, expUnit_coe]
    exact map_exp (unitizedOf A f j).mapMatrix (continuous_id.matrix_map (continuous_unitizedOf j))
      (D r)
  set z := (Units.map (unitizedF A f hij).mapMatrix.toMonoidHom g)⁻¹ * w
  have hz : ‖(unitizedOf A f j).mapMatrix (z.val - 1)‖ < θ := by
    have e : Units.map (unitizedOf A f j).mapMatrix.toMonoidHom z =
        G⁻¹ * Φ fun r ↦ (unitizedOf A f j).mapMatrix (D r) := by
      simp only [z, map_mul, map_inv, units_map_unitizedOf_units_map_unitizedF, hρw, G]
    rw [map_sub, map_one]
    have h2 : ‖(G⁻¹ * Φ fun r ↦ (unitizedOf A f j).mapMatrix (D r)).val - 1‖ < θ := hΦW
    rw [← e] at h2
    exact h2
  obtain ⟨j', hjj', hj'⟩ := exists_forall_norm_mapMatrix_unitizedF_le (A := A) (f := f)
    (β := Unit) (fun _ ↦ z.val - 1) fun _ ↦ hz
  refine ⟨j', hij.trans hjj', ?_⟩
  have hz' : Units.map (unitizedF A f hjj').mapMatrix.toMonoidHom z ∈
      Subgroup.connectedComponentOfOne (GL (Fin k) (Unitization ℂ (A j'))) := by
    refine mem_connectedComponentOfOne_of_norm_sub_one_lt ?_
    have := hj' ()
    rw [map_sub, map_one] at this
    exact this.trans_lt (nat_mul_three_mul_lt_one k)
  have hw' : Units.map (unitizedF A f hjj').mapMatrix.toMonoidHom w ∈
      Subgroup.connectedComponentOfOne (GL (Fin k) (Unitization ℂ (A j'))) :=
    Subgroup.map_connectedComponentOfOne_le
      (Units.continuous_map (continuous_id.matrix_map (continuous_unitizedF hjj'))) ⟨w, hw, rfl⟩
  have e : Units.map (unitizedF A f (hij.trans hjj')).mapMatrix.toMonoidHom g =
      Units.map (unitizedF A f hjj').mapMatrix.toMonoidHom w *
        (Units.map (unitizedF A f hjj').mapMatrix.toMonoidHom z)⁻¹ := by
    simp only [z, map_mul, map_inv, _root_.mul_inv_rev, inv_inv,
      units_map_unitizedF_units_map_unitizedF, mul_inv_cancel_left]
  rw [e]
  exact mul_mem hw' (inv_mem hz')

/-- **A class trivial in the limit is trivial in a stage.** -/
theorem exists_stableComponentGroup_map_f_eq_one {i : ι}
    {y : StableComponentGroup (Unitization ℂ (A i))}
    (h : StableComponentGroup.map (unitizedOf A f i) (continuous_unitizedOf i) y = 1) :
    ∃ j, ∃ hij : i ≤ j,
      StableComponentGroup.map (unitizedF A f hij) (continuous_unitizedF hij) y = 1 := by
  obtain ⟨n, v, rfl⟩ := StableComponentGroup.exists_mk y
  rw [StableComponentGroup.map_mk, StableComponentGroup.mk_eq_one_iff] at h
  obtain ⟨k, hk, hc⟩ := h
  rw [stabilizeGL_map] at hc
  obtain ⟨j, hij, hj⟩ := exists_units_map_unitizedF_mem_connectedComponentOfOne _ hc
  refine ⟨j, hij, ?_⟩
  rw [StableComponentGroup.map_mk, StableComponentGroup.mk_eq_one_iff]
  exact ⟨k, hk, by rw [stabilizeGL_map]; exact hj⟩

end Injectivity

/-! ### Nonunital `K₁` -/

/-- **Every class of `K₁(L)` comes from a stage.** -/
theorem exists_unitizationKOne_map_of_eq (x : UnitizationKOne ℂ (CStarInductiveLimit A f)) :
    ∃ i, ∃ y : UnitizationKOne ℂ (A i), UnitizationKOne.map (of A f i) y = x := by
  obtain ⟨i, y, hy⟩ := exists_stableComponentGroup_map_of_eq (A := A) (f := f) x.val
  exact ⟨i, ⟨y, by rw [UnitizationKOne.eq_top]; trivial⟩,
    Subtype.ext (by rw [UnitizationKOne.coe_map]; exact hy)⟩

/-- **A class of `K₁(A i)` trivial in `K₁(L)` is trivial in a later stage.** -/
theorem exists_unitizationKOne_map_f_eq_one {i : ι} {y : UnitizationKOne ℂ (A i)}
    (h : UnitizationKOne.map (of A f i) y = 1) :
    ∃ j, ∃ hij : i ≤ j, UnitizationKOne.map (NonUnitalStarAlgHom.ofClass (f i j hij)) y = 1 := by
  have h' := congrArg Subtype.val h
  rw [UnitizationKOne.coe_map] at h'
  obtain ⟨j, hij, hj⟩ := exists_stableComponentGroup_map_f_eq_one (A := A) (f := f) h'
  exact ⟨j, hij, Subtype.ext (by rw [UnitizationKOne.coe_map]; exact hj)⟩

end CStarInductiveLimit

end TauCeti
