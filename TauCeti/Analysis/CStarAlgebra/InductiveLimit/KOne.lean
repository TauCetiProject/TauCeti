/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Colimit.DirectLimit
public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.Basic
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Unitization.Continuity
import TauCeti.Analysis.Normed.Ring.Units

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
  (`TauCeti.CStarInductiveLimit.exists_stableComponentGroup_map_f_eq_one_of_map_of_eq_one`).

The same statements for `TauCeti.UnitizationKOne` are
`TauCeti.CStarInductiveLimit.exists_unitizationKOne_map_of_eq` and
`TauCeti.CStarInductiveLimit.exists_unitizationKOne_map_f_eq_one_of_map_of_eq_one`. The maps
induced by the canonical maps are compatible with those induced by the connecting maps, on
matrices, invertible matrices, `π₀GL_∞` and `TauCeti.UnitizationKOne`
(`TauCeti.CStarInductiveLimit.unitizationKOne_map_of_map_f` and its companions).

Together these say that the `K₁`-groups of the stages form a directed system of abelian groups
along the induced maps (`TauCeti.CStarInductiveLimit.unitizationKOneSystem`), and that the maps
induced by the canonical maps `of i : A i → L` assemble to an isomorphism from its direct limit

`TauCeti.CStarInductiveLimit.unitizationKOneDirectLimitEquiv :
  DirectLimit (fun i ↦ UnitizationKOne ℂ (A i)) _ ≃* UnitizationKOne ℂ L`,

sending the class of `y : K₁(A i)` to the image of `y` under `of i`. Since `K₁` is written
multiplicatively, the direct limit is Mathlib's generic `DirectLimit` with its group structure.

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
* `TauCeti.CStarInductiveLimit.unitizationKOneSystem`: the directed system of `K₁`-groups.
* `TauCeti.CStarInductiveLimit.unitizationKOneDirectLimitEquiv`: `lim K₁(A i) ≃* K₁(L)`.

## Main statements

* `TauCeti.CStarInductiveLimit.exists_mk_units_map_unitizedOf_eq`
* `TauCeti.CStarInductiveLimit.exists_stableComponentGroup_map_of_eq`
* `TauCeti.CStarInductiveLimit.exists_stableComponentGroup_map_f_eq_one_of_map_of_eq_one`
* `TauCeti.CStarInductiveLimit.exists_unitizationKOne_map_of_eq`
* `TauCeti.CStarInductiveLimit.exists_unitizationKOne_map_f_eq_one_of_map_of_eq_one`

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

@[simp] theorem unitizedOf_inl (i : ι) (c : ℂ) :
    unitizedOf A f i (Unitization.inl c) = Unitization.inl c := by
  simp [unitizedOf_apply]

@[simp] theorem unitizedOf_inr (i : ι) (a : A i) :
    unitizedOf A f i (a : Unitization ℂ (A i)) = (of A f i a : Unitization ℂ _) := by
  simp [unitizedOf_apply]

omit [IsDirectedOrder ι] [Nonempty ι] [DirectedSystem A (f · · ·)] in
@[simp] theorem unitizedF_inl {i j : ι} (h : i ≤ j) (c : ℂ) :
    unitizedF A f h (Unitization.inl c) = Unitization.inl c := by
  simp [unitizedF_apply]

omit [IsDirectedOrder ι] [Nonempty ι] [DirectedSystem A (f · · ·)] in
@[simp] theorem unitizedF_inr {i j : ι} (h : i ≤ j) (a : A i) :
    unitizedF A f h (a : Unitization ℂ (A i)) = (f i j h a : Unitization ℂ (A j)) := by
  simp [unitizedF_apply]

omit [IsDirectedOrder ι] [Nonempty ι] in
@[simp] theorem unitizedF_self {i : ι} (x : Unitization ℂ (A i)) :
    unitizedF A f (le_refl i) x = x := by
  simp [unitizedF_apply, DirectedSystem.map_self' f, Unitization.inl_fst_add_inr_snd_eq]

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

@[simp] theorem unitizedOf_comp_unitizedF {i j : ι} (h : i ≤ j) :
    (unitizedOf A f j).comp (unitizedF A f h) = unitizedOf A f i :=
  RingHom.ext (unitizedOf_unitizedF h)

omit [IsDirectedOrder ι] [Nonempty ι] in
@[simp] theorem unitizedF_comp_unitizedF {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) :
    (unitizedF A f hjk).comp (unitizedF A f hij) = unitizedF A f (hij.trans hjk) :=
  RingHom.ext (unitizedF_unitizedF hij hjk)

/-! ### Compatibility with the connecting maps -/

section Compatibility

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The canonical maps on matrices over the unitizations are compatible with the connecting
maps. -/
theorem mapMatrix_unitizedOf_mapMatrix_unitizedF {i j : ι} (hij : i ≤ j)
    (X : Matrix m m (Unitization ℂ (A i))) :
    (unitizedOf A f j).mapMatrix ((unitizedF A f hij).mapMatrix X) =
      (unitizedOf A f i).mapMatrix X :=
  Matrix.ext fun r s ↦ by simp [RingHom.mapMatrix_apply, Matrix.map_apply]

omit [IsDirectedOrder ι] [Nonempty ι] in
/-- The connecting maps on matrices over the unitizations compose. -/
theorem mapMatrix_unitizedF_mapMatrix_unitizedF {i j l : ι} (hij : i ≤ j) (hjl : j ≤ l)
    (X : Matrix m m (Unitization ℂ (A i))) :
    (unitizedF A f hjl).mapMatrix ((unitizedF A f hij).mapMatrix X) =
      (unitizedF A f (hij.trans hjl)).mapMatrix X :=
  Matrix.ext fun r s ↦ by simp [RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The canonical maps on invertible matrices over the unitizations are compatible with the
connecting maps. -/
@[simp]
theorem units_map_unitizedOf_units_map_unitizedF {i j : ι} (hij : i ≤ j)
    (g : GL m (Unitization ℂ (A i))) :
    Units.map ((unitizedOf A f j).mapMatrix (m := m) :
        Matrix m m _ →* Matrix m m (Unitization ℂ (CStarInductiveLimit A f)))
        (Units.map ((unitizedF A f hij).mapMatrix (m := m) :
          Matrix m m _ →* Matrix m m (Unitization ℂ (A j))) g) =
      Units.map ((unitizedOf A f i).mapMatrix (m := m) :
        Matrix m m _ →* Matrix m m (Unitization ℂ (CStarInductiveLimit A f))) g :=
  Units.ext (mapMatrix_unitizedOf_mapMatrix_unitizedF hij g.val)

omit [IsDirectedOrder ι] [Nonempty ι] in
/-- The connecting maps on invertible matrices over the unitizations compose. -/
@[simp]
theorem units_map_unitizedF_units_map_unitizedF {i j l : ι} (hij : i ≤ j) (hjl : j ≤ l)
    (g : GL m (Unitization ℂ (A i))) :
    Units.map ((unitizedF A f hjl).mapMatrix (m := m) :
        Matrix m m _ →* Matrix m m (Unitization ℂ (A l)))
        (Units.map ((unitizedF A f hij).mapMatrix (m := m) :
          Matrix m m _ →* Matrix m m (Unitization ℂ (A j))) g) =
      Units.map ((unitizedF A f (hij.trans hjl)).mapMatrix (m := m) :
        Matrix m m _ →* Matrix m m (Unitization ℂ (A l))) g :=
  Units.ext (mapMatrix_unitizedF_mapMatrix_unitizedF hij hjl g.val)

end Compatibility

/-- The maps induced on `π₀GL_∞` of the unitizations by the canonical maps are compatible with the
connecting maps. -/
theorem stableComponentGroup_map_unitizedOf_map_unitizedF {i j : ι} (hij : i ≤ j)
    (y : StableComponentGroup (Unitization ℂ (A i))) :
    StableComponentGroup.map (unitizedOf A f j) (continuous_unitizedOf j)
        (StableComponentGroup.map (unitizedF A f hij) (continuous_unitizedF hij) y) =
      StableComponentGroup.map (unitizedOf A f i) (continuous_unitizedOf i) y := by
  simp

omit [IsDirectedOrder ι] [Nonempty ι] in
/-- The maps induced on `π₀GL_∞` of the unitizations by the connecting maps compose. -/
theorem stableComponentGroup_map_unitizedF_map_unitizedF {i j l : ι} (hij : i ≤ j) (hjl : j ≤ l)
    (y : StableComponentGroup (Unitization ℂ (A i))) :
    StableComponentGroup.map (unitizedF A f hjl) (continuous_unitizedF hjl)
        (StableComponentGroup.map (unitizedF A f hij) (continuous_unitizedF hij) y) =
      StableComponentGroup.map (unitizedF A f (hij.trans hjl)) (continuous_unitizedF _) y := by
  simp

open NonUnitalStarAlgHom (ofClass) in
/-- The maps induced on `K₁` by the canonical maps are compatible with the connecting maps. -/
@[simp]
theorem unitizationKOne_map_of_map_f {i j : ι} (hij : i ≤ j) (y : UnitizationKOne ℂ (A i)) :
    UnitizationKOne.map (of A f j) (UnitizationKOne.map (ofClass (f i j hij)) y) =
      UnitizationKOne.map (of A f i) y := by
  have h : (of A f j).comp (ofClass (f i j hij)) = of A f i :=
    NonUnitalStarAlgHom.ext (of_f hij)
  rw [← MonoidHom.comp_apply, ← UnitizationKOne.map_comp, h]

omit [IsDirectedOrder ι] [Nonempty ι] in
open NonUnitalStarAlgHom (ofClass) in
/-- The maps induced on `K₁` by the connecting maps compose. -/
@[simp]
theorem unitizationKOne_map_f_map_f {i j l : ι} (hij : i ≤ j) (hjl : j ≤ l)
    (y : UnitizationKOne ℂ (A i)) :
    UnitizationKOne.map (ofClass (f j l hjl)) (UnitizationKOne.map (ofClass (f i j hij)) y) =
      UnitizationKOne.map (ofClass (f i l (hij.trans hjl))) y := by
  have h : (ofClass (f j l hjl)).comp (ofClass (f i j hij)) = ofClass (f i l (hij.trans hjl)) :=
    NonUnitalStarAlgHom.ext (DirectedSystem.map_map' f hij hjl)
  rw [← MonoidHom.comp_apply, ← UnitizationKOne.map_comp, h]

/-! ### Estimates -/

/-- If finitely many elements of `(A i)⁺` have images of norm `< δ` in `L⁺`, their images in some
later stage all have norm `< 3 δ`. -/
private theorem exists_forall_norm_unitizedF_lt {β : Type*} [Finite β] {i : ι}
    (z : β → Unitization ℂ (A i)) {δ : ℝ} (h : ∀ b, ‖unitizedOf A f i (z b)‖ < δ) :
    ∃ j, ∃ hij : i ≤ j, ∀ b, ‖unitizedF A f hij (z b)‖ < 3 * δ := by
  have hfst (b : β) : ‖(z b).fst‖ ≤ ‖unitizedOf A f i (z b)‖ := by
    simpa [unitizedOf_apply] using Unitization.norm_fst_le (unitizedOf A f i (z b))
  have hsnd (b : β) : ‖of A f i (z b).snd‖ < 2 * δ := by
    have e : (of A f i (z b).snd : Unitization ℂ (CStarInductiveLimit A f)) =
        unitizedOf A f i (z b) - Unitization.inl (z b).fst := by
      rw [unitizedOf_apply]; abel
    calc ‖of A f i (z b).snd‖
        = ‖(of A f i (z b).snd : Unitization ℂ (CStarInductiveLimit A f))‖ :=
          (Unitization.norm_inr _).symm
      _ ≤ ‖unitizedOf A f i (z b)‖ + ‖(z b).fst‖ := by
          rw [e]; exact (norm_sub_le _ _).trans_eq (by rw [Unitization.norm_inl])
      _ < 2 * δ := by linarith [h b, hfst b]
  obtain ⟨j, hij, hj⟩ := exists_forall_norm_lt (fun b ↦ (z b).snd) hsnd
  refine ⟨j, hij, fun b ↦ ?_⟩
  calc ‖unitizedF A f hij (z b)‖ ≤ ‖(z b).fst‖ + ‖f i j hij (z b).snd‖ := by
        simpa [unitizedF_apply] using
          Unitization.norm_le_norm_fst_add_norm_snd (unitizedF A f hij (z b))
    _ < 3 * δ := by linarith [h b, hfst b, hj b]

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
  simpa only [Fintype.card_fin] using linfty_opNorm_le_card_mul_of_norm_apply_le
    (A := (unitizedF A f hij).mapMatrix (M b)) hδ fun a c ↦ (hj (b, a, c)).le

/-- The entries of the difference between the image of a lift of `M` and `M`. -/
private theorem mapMatrix_unitizedOf_lift_sub_apply {k : ℕ} {j : ι}
    (M : Matrix (Fin k) (Fin k) (Unitization ℂ (CStarInductiveLimit A f)))
    (a : Fin k → Fin k → A j) (r s : Fin k) :
    ((unitizedOf A f j).mapMatrix
      (Matrix.of fun r s ↦ Unitization.inl (M r s).fst + (a r s : Unitization ℂ (A j))) - M) r s =
      ((of A f j (a r s) - (M r s).snd : CStarInductiveLimit A f) :
        Unitization ℂ (CStarInductiveLimit A f)) := by
  rw [Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    unitizedOf_apply]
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
  refine ⟨j, hj, fun b ↦ Matrix.of fun r s ↦
      Unitization.inl (M b r s).fst + (a (b, r, s) : Unitization ℂ _),
    fun b ↦ le_of_le_of_eq (linfty_opNorm_le_card_mul_of_norm_apply_le hε.le fun r s ↦ ?_)
      (by rw [Fintype.card_fin])⟩
  rw [mapMatrix_unitizedOf_lift_sub_apply (A := A) (f := f) (M b) (fun r s ↦ a (b, r, s)),
    Unitization.norm_inr]
  exact (ha (b, r, s)).le

private theorem nat_mul_three_mul_lt_one (k : ℕ) : (k : ℝ) * (3 * (1 / (3 * (k + 1)))) < 1 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have : (k : ℝ) * (3 * (1 / (3 * (k + 1)))) = k / (k + 1) := by field_simp
  rw [this, div_lt_one hk]
  linarith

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
  refine ⟨j, hij, NormedRing.isUnit_of_norm_mul_sub_one_lt
    (y := (unitizedF A f hij).mapMatrix Y) ?_ ?_⟩
  · have := hj true
    simp only [↓reduceIte, map_sub, map_mul, map_one] at this
    exact this.trans_lt (nat_mul_three_mul_lt_one k)
  · have := hj false
    simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_mul, map_one] at this
    exact this.trans_lt (nat_mul_three_mul_lt_one k)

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
        exact ((NormedRing.norm_mul_sub_one_le_of_mul_eq_one u.mul_inv hX hY).trans
          (mul_le_mul_of_nonneg_left (by linarith) hη.le)).trans_lt hηC)
    (by rw [map_sub, map_mul, map_one]
        exact ((NormedRing.norm_mul_sub_one_le_of_mul_eq_one u.inv_mul hY hX).trans
          (mul_le_mul_of_nonneg_left (by linarith) hη.le)).trans_lt hηC)
  refine ⟨j, hunit.unit, ?_⟩
  have hc : u⁻¹ * Units.map (unitizedOf A f j).mapMatrix.toMonoidHom hunit.unit ∈
      Subgroup.connectedComponentOfOne _ := by
    refine GeneralLinearGroup.mem_connectedComponentOfOne_of_norm_sub_one_lt ?_
    rw [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      IsUnit.unit_spec, mapMatrix_unitizedOf_mapMatrix_unitizedF]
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

open scoped Matrix.Norms.Operator in
/-- **The identity component over `L⁺` is approximated from the stages.** Every neighbourhood of an
invertible matrix in the identity component over `L⁺` contains the image of an invertible matrix in
the identity component over some stage `(A j)⁺`, with `j` above any given index. -/
private theorem exists_units_map_unitizedOf_mem_of_mem_connectedComponentOfOne {k : ℕ}
    {G : GL (Fin k) (Unitization ℂ (CStarInductiveLimit A f))}
    (hG : G ∈ Subgroup.connectedComponentOfOne _)
    {W : Set (GL (Fin k) (Unitization ℂ (CStarInductiveLimit A f)))} (hW : W ∈ nhds G) (i : ι) :
    ∃ j, i ≤ j ∧ ∃ w ∈ Subgroup.connectedComponentOfOne (GL (Fin k) (Unitization ℂ (A j))),
      Units.map (unitizedOf A f j).mapMatrix.toMonoidHom w ∈ W := by
  -- `G` is a finite product of exponentials, and the product depends continuously on the
  -- exponents.
  obtain ⟨l, hl⟩ := mem_connectedComponentOfOne_iff_exists_prod_expUnit.mp hG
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
  rw [← hΦc] at hW
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hΦ.continuousAt.preimage_mem_nhds hW)
  -- Approximate the exponents from a stage `j`.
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
  -- The product of the exponentials of the approximations is the required matrix.
  refine ⟨j, hij, (List.ofFn fun r ↦ expUnit (D r)).prod, ?_, ?_⟩
  · have := list_prod_map_expUnit_mem_connectedComponentOfOne (List.ofFn D)
    rwa [List.map_ofFn] at this
  · have hρw : Units.map (unitizedOf A f j).mapMatrix.toMonoidHom
        (List.ofFn fun r ↦ expUnit (D r)).prod = Φ fun r ↦ (unitizedOf A f j).mapMatrix (D r) := by
      simp only [Φ, map_list_prod, List.map_ofFn]
      congr 1
      refine List.ofFn_inj.mpr (funext fun r ↦ Units.ext ?_)
      simp only [Function.comp_apply, Units.coe_map, expUnit_coe]
      exact map_exp (unitizedOf A f j).mapMatrix
        (continuous_id.matrix_map (continuous_unitizedOf j)) (D r)
    rw [hρw]
    exact hball hmem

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
  set θ : ℝ := 1 / (3 * (k + 1))
  have hθ : 0 < θ := by positivity
  -- Some `w` in the identity component over a stage `(A j)⁺` has image within `θ` of `G`.
  have hW : IsOpen {h : GL (Fin k) (Unitization ℂ (CStarInductiveLimit A f)) |
      ‖(G⁻¹ * h).val - 1‖ < θ} :=
    isOpen_lt (continuous_norm.comp ((Units.continuous_val.comp
      (continuous_const.mul continuous_id)).sub continuous_const)) continuous_const
  obtain ⟨j, hij, w, hw, hwW⟩ :=
    exists_units_map_unitizedOf_mem_of_mem_connectedComponentOfOne hg
      (hW.mem_nhds (by simp [hθ])) i
  rw [Set.mem_ofPred_eq] at hwW
  -- The image over `L⁺` of the quotient `z` of the images of `g` and `w` over `(A j)⁺` is within
  -- `θ` of the identity, so `z` is within `1` of the identity over a later stage `(A j')⁺`.
  set z := (Units.map (unitizedF A f hij).mapMatrix.toMonoidHom g)⁻¹ * w
  have hz : ‖(unitizedOf A f j).mapMatrix (z.val - 1)‖ < θ := by
    have e : Units.map (unitizedOf A f j).mapMatrix.toMonoidHom z =
        G⁻¹ * Units.map (unitizedOf A f j).mapMatrix.toMonoidHom w := by
      simp only [z, G, map_mul, map_inv, RingHom.toMonoidHom_eq_coe,
        units_map_unitizedOf_units_map_unitizedF]
    rw [← e, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at hwW
    rwa [map_sub, map_one]
  obtain ⟨j', hjj', hj'⟩ := exists_forall_norm_mapMatrix_unitizedF_le (A := A) (f := f)
    (β := Unit) (fun _ ↦ z.val - 1) fun _ ↦ hz
  refine ⟨j', hij.trans hjj', ?_⟩
  have hz' : Units.map (unitizedF A f hjj').mapMatrix.toMonoidHom z ∈
      Subgroup.connectedComponentOfOne (GL (Fin k) (Unitization ℂ (A j'))) := by
    refine GeneralLinearGroup.mem_connectedComponentOfOne_of_norm_sub_one_lt ?_
    have := hj' ()
    rw [map_sub, map_one] at this
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    exact this.trans_lt (nat_mul_three_mul_lt_one k)
  -- Hence the image of `g` over `(A j')⁺` is that of `w z⁻¹`, in the identity component.
  have hw' : Units.map (unitizedF A f hjj').mapMatrix.toMonoidHom w ∈
      Subgroup.connectedComponentOfOne (GL (Fin k) (Unitization ℂ (A j'))) :=
    Subgroup.map_connectedComponentOfOne_le
      (Units.continuous_map (continuous_id.matrix_map (continuous_unitizedF hjj'))) ⟨w, hw, rfl⟩
  have e : Units.map (unitizedF A f (hij.trans hjj')).mapMatrix.toMonoidHom g =
      Units.map (unitizedF A f hjj').mapMatrix.toMonoidHom w *
        (Units.map (unitizedF A f hjj').mapMatrix.toMonoidHom z)⁻¹ := by
    simp only [z, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, RingHom.toMonoidHom_eq_coe,
      units_map_unitizedF_units_map_unitizedF, mul_inv_cancel_left]
  rw [e]
  exact mul_mem hw' (inv_mem hz')

/-- **A class trivial in the limit is trivial in a stage.** -/
theorem exists_stableComponentGroup_map_f_eq_one_of_map_of_eq_one {i : ι}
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
theorem exists_unitizationKOne_map_f_eq_one_of_map_of_eq_one {i : ι} {y : UnitizationKOne ℂ (A i)}
    (h : UnitizationKOne.map (of A f i) y = 1) :
    ∃ j, ∃ hij : i ≤ j, UnitizationKOne.map (NonUnitalStarAlgHom.ofClass (f i j hij)) y = 1 := by
  have h' := congrArg Subtype.val h
  rw [UnitizationKOne.coe_map] at h'
  obtain ⟨j, hij, hj⟩ :=
    exists_stableComponentGroup_map_f_eq_one_of_map_of_eq_one (A := A) (f := f) h'
  exact ⟨j, hij, Subtype.ext (by rw [UnitizationKOne.coe_map]; exact hj)⟩

/-! ### The continuity isomorphism -/

section DirectLimit

open NonUnitalStarAlgHom (ofClass)

omit [IsDirectedOrder ι] [Nonempty ι] [DirectedSystem A (f · · ·)] in
variable (A f) in
/-- The directed system of `K₁`-groups of a directed system of C⋆-algebras, along the maps induced
by the connecting maps. -/
def unitizationKOneSystem (i j : ι) (h : i ≤ j) :
    UnitizationKOne ℂ (A i) →* UnitizationKOne ℂ (A j) :=
  UnitizationKOne.map (ofClass (f i j h))

omit [IsDirectedOrder ι] [Nonempty ι] [DirectedSystem A (f · · ·)] in
theorem unitizationKOneSystem_apply {i j : ι} (h : i ≤ j) (y : UnitizationKOne ℂ (A i)) :
    unitizationKOneSystem A f i j h y = UnitizationKOne.map (ofClass (f i j h)) y :=
  (rfl)

omit [IsDirectedOrder ι] [Nonempty ι] in
/-- The `K₁`-groups of a directed system of C⋆-algebras form a directed system. -/
instance directedSystem_unitizationKOneSystem :
    DirectedSystem (fun i ↦ UnitizationKOne ℂ (A i)) (unitizationKOneSystem A f · · ·) where
  map_self i y := by
    have h : ofClass (f i i le_rfl) = NonUnitalStarAlgHom.id ℂ (A i) :=
      NonUnitalStarAlgHom.ext fun a ↦ DirectedSystem.map_self' f a
    rw [unitizationKOneSystem_apply, h, UnitizationKOne.map_id, MonoidHom.id_apply]
  map_map {i j k} hij hjk y := by
    rw [unitizationKOneSystem_apply, unitizationKOneSystem_apply, unitizationKOneSystem_apply,
      unitizationKOne_map_f_map_f]

variable (A f) in
/-- The homomorphism `lim K₁(A i) → K₁(L)` induced by the canonical maps `of i : A i → L`. -/
def unitizationKOneDirectLimitHom :
    DirectLimit (fun i ↦ UnitizationKOne ℂ (A i)) (unitizationKOneSystem A f) →*
      UnitizationKOne ℂ (CStarInductiveLimit A f) :=
  DirectLimit.Monoid.lift _ _ (fun i ↦ UnitizationKOne.map (of A f i))
    fun _ _ hij y ↦ by rw [unitizationKOneSystem_apply, unitizationKOne_map_of_map_f]

/-- The homomorphism `lim K₁(A i) → K₁(L)` sends the class of `y : K₁(A i)` to its image under
`of i`. -/
@[simp]
theorem unitizationKOneDirectLimitHom_mk (i : ι) (y : UnitizationKOne ℂ (A i)) :
    unitizationKOneDirectLimitHom A f ⟦⟨i, y⟩⟧ = UnitizationKOne.map (of A f i) y := by
  rw [unitizationKOneDirectLimitHom, DirectLimit.Monoid.lift_mk]

/-- Every class of `K₁(L)` comes from a stage. -/
theorem unitizationKOneDirectLimitHom_surjective :
    Function.Surjective (unitizationKOneDirectLimitHom A f) := fun x ↦ by
  obtain ⟨i, y, rfl⟩ := exists_unitizationKOne_map_of_eq x
  exact ⟨_, unitizationKOneDirectLimitHom_mk i y⟩

/-- A class of a stage that is trivial in `K₁(L)` is trivial at a later stage. -/
theorem unitizationKOneDirectLimitHom_injective :
    Function.Injective (unitizationKOneDirectLimitHom A f) := by
  refine (injective_iff_map_eq_one _).2 fun z hz ↦ ?_
  induction z using DirectLimit.induction with | _ i y
  rw [unitizationKOneDirectLimitHom_mk] at hz
  obtain ⟨j, hij, hj⟩ := exists_unitizationKOne_map_f_eq_one_of_map_of_eq_one hz
  rw [DirectLimit.eq_of_le (f := unitizationKOneSystem A f) ⟨i, y⟩ j hij,
    unitizationKOneSystem_apply, hj]
  exact (DirectLimit.one_def j).symm

variable (A f) in
/-- **Continuity of `K₁`.** For a directed system of possibly nonunital C⋆-algebras, with connecting
maps that need not be injective, and its C⋆-inductive limit `L`, the maps induced by the canonical
maps `of i : A i → L` give an isomorphism `lim K₁(A i) ≃* K₁(L)` from the direct limit of the
`K₁`-groups of the stages. -/
def unitizationKOneDirectLimitEquiv :
    DirectLimit (fun i ↦ UnitizationKOne ℂ (A i)) (unitizationKOneSystem A f) ≃*
      UnitizationKOne ℂ (CStarInductiveLimit A f) :=
  MulEquiv.ofBijective (unitizationKOneDirectLimitHom A f)
    ⟨unitizationKOneDirectLimitHom_injective, unitizationKOneDirectLimitHom_surjective⟩

/-- The isomorphism `lim K₁(A i) ≃* K₁(L)` sends the class of `y : K₁(A i)` to its image under
`of i`. -/
@[simp]
theorem unitizationKOneDirectLimitEquiv_mk (i : ι) (y : UnitizationKOne ℂ (A i)) :
    unitizationKOneDirectLimitEquiv A f ⟦⟨i, y⟩⟧ = UnitizationKOne.map (of A f i) y :=
  unitizationKOneDirectLimitHom_mk i y

/-- The inverse isomorphism sends the image of `y : K₁(A i)` to the class of `y`. -/
@[simp]
theorem unitizationKOneDirectLimitEquiv_symm_map_of (i : ι) (y : UnitizationKOne ℂ (A i)) :
    (unitizationKOneDirectLimitEquiv A f).symm (UnitizationKOne.map (of A f i) y) = ⟦⟨i, y⟩⟧ :=
  (unitizationKOneDirectLimitEquiv A f).symm_apply_eq.2
    (unitizationKOneDirectLimitEquiv_mk i y).symm

end DirectLimit

end CStarInductiveLimit

end TauCeti
