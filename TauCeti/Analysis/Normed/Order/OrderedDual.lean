/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
public import TauCeti.Analysis.Normed.Order.PositiveDual
import Mathlib.Tactic.Linarith

/-!
# The lattice order on the strong dual

The usual order on continuous real functionals is determined by their values on the
positive cone. The Riesz–Kantorovich positive part defines a lattice structure, and
the operator norm is solid for this order.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, §2.1, Definition 2.2.
* The author's Apache-2.0 Lean formalization:
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>.
-/

public section

open Set

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real strong dual equipped with the lattice order induced by the positive cone of `E`. -/
@[expose] def OrderedDual : Type _ := StrongDual ℝ E

namespace OrderedDual

noncomputable instance : NormedAddCommGroup (OrderedDual E) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ E))
noncomputable instance : NormedSpace ℝ (OrderedDual E) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ E))
instance : CompleteSpace (OrderedDual E) := inferInstanceAs (CompleteSpace (StrongDual ℝ E))
noncomputable instance : FunLike (OrderedDual E) E ℝ :=
  inferInstanceAs (FunLike (StrongDual ℝ E) E ℝ)
noncomputable instance : ContinuousLinearMapClass (OrderedDual E) ℝ E ℝ :=
  inferInstanceAs (ContinuousLinearMapClass (StrongDual ℝ E) ℝ E ℝ)

variable {E}

/-- The identification with the dual. -/
@[expose] def toStrongDual (f : OrderedDual E) : StrongDual ℝ E := f
/-- The identification with the dual. -/
@[expose] def ofStrongDual (f : StrongDual ℝ E) : OrderedDual E := f

@[simp] theorem toStrongDual_apply (f : OrderedDual E) (x : E) : toStrongDual f x = f x := (rfl)
@[simp] theorem ofStrongDual_apply (f : StrongDual ℝ E) (x : E) : ofStrongDual f x = f x := (rfl)
@[simp] theorem toStrongDual_ofStrongDual (f : StrongDual ℝ E) :
    toStrongDual (ofStrongDual f) = f := (rfl)
@[simp] theorem ofStrongDual_toStrongDual (f : OrderedDual E) :
    ofStrongDual (toStrongDual f) = f := (rfl)
theorem norm_toStrongDual (f : OrderedDual E) : ‖toStrongDual f‖ = ‖f‖ := (rfl)
theorem norm_ofStrongDual (f : StrongDual ℝ E) : ‖ofStrongDual f‖ = ‖f‖ := (rfl)

@[ext] theorem ext {f g : OrderedDual E} (h : ∀ x, f x = g x) : f = g :=
  ContinuousLinearMap.ext (f := toStrongDual f) (g := toStrongDual g) h

@[simp] theorem add_apply (f g : OrderedDual E) (x : E) : (f + g) x = f x + g x := (rfl)
@[simp] theorem sub_apply (f g : OrderedDual E) (x : E) : (f - g) x = f x - g x := (rfl)
@[simp] theorem neg_apply (f : OrderedDual E) (x : E) : (-f) x = -f x := (rfl)
@[simp] theorem zero_apply (x : E) : (0 : OrderedDual E) x = 0 := (rfl)
@[simp] theorem smul_apply (c : ℝ) (f : OrderedDual E) (x : E) : (c • f) x = c * f x := (rfl)

variable [Lattice E] [IsOrderedAddMonoid E]

/-- Two functionals agreeing on the positive cone are equal. -/
theorem ext_of_nonneg {f g : OrderedDual E} (h : ∀ x, 0 ≤ x → f x = g x) : f = g := by
  ext x
  rw [← posPart_sub_negPart x, map_sub, map_sub, h _ (posPart_nonneg x), h _ (negPart_nonneg x)]

/-! ### The order and the lattice operations -/

instance instPartialOrder : PartialOrder (OrderedDual E) where
  le f g := ∀ x, 0 ≤ x → f x ≤ g x
  le_refl f x _ := le_rfl
  le_trans f g h hfg hgh x hx := (hfg x hx).trans (hgh x hx)
  le_antisymm f g hfg hgf := ext_of_nonneg fun x hx => le_antisymm (hfg x hx) (hgf x hx)

theorem le_def {f g : OrderedDual E} : f ≤ g ↔ ∀ x, 0 ≤ x → f x ≤ g x := Iff.rfl

/-- The order on the dual is evaluated on nonnegative elements. -/
theorem nonneg_iff {f : OrderedDual E} : 0 ≤ f ↔ ∀ x, 0 ≤ x → 0 ≤ f x := by
  simp only [le_def, zero_apply]

theorem apply_mono {φ : OrderedDual E} (hφ : 0 ≤ φ) {a b : E} (h : a ≤ b) : φ a ≤ φ b := by
  have := nonneg_iff.1 hφ (b - a) (sub_nonneg.2 h)
  rw [map_sub] at this
  exact sub_nonneg.1 this

theorem apply_nonneg {φ : OrderedDual E} (hφ : 0 ≤ φ) {a : E} (h : 0 ≤ a) : 0 ≤ φ a := by
  simpa using apply_mono hφ h

instance instPosSMulMono : PosSMulMono ℝ (OrderedDual E) where
  smul_le_smul_of_nonneg_left c hc f g hfg := le_def.2 fun x hx => by
    simpa only [smul_apply] using mul_le_mul_of_nonneg_left (le_def.1 hfg x hx) hc

instance instSMulPosMono : SMulPosMono ℝ (OrderedDual E) where
  smul_le_smul_of_nonneg_right f hf a b hab := le_def.2 fun x hx => by
    simpa only [smul_apply] using mul_le_mul_of_nonneg_right hab (apply_nonneg hf hx)

variable [HasSolidNorm E]

/-- The positive part as a continuous functional. -/
noncomputable def pos (φ : OrderedDual E) : OrderedDual E :=
  ofStrongDual (toStrongDual φ).posPart.toContinuousLinearMap

theorem pos_apply (φ : OrderedDual E) {x : E} (hx : 0 ≤ x) :
    pos φ x = StrongDual.posPartSupOn (toStrongDual φ) ⊤ x := by
  rw [pos, ofStrongDual_apply, PositiveContinuousLinearMap.coe_toContinuousLinearMap,
    StrongDual.posPart_apply_of_nonneg _ hx]

theorem le_pos_apply (φ : OrderedDual E) {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) :
    φ y ≤ pos φ x := by
  rw [pos_apply φ (hy.trans hyx)]
  exact StrongDual.le_posPartSupOn hy hyx (AddSubmonoid.mem_top y)

theorem pos_apply_nonneg (φ : OrderedDual E) {x : E} (hx : 0 ≤ x) : 0 ≤ pos φ x := by
  rw [pos_apply φ hx]
  exact StrongDual.posPartSupOn_nonneg hx

theorem pos_apply_le (φ : OrderedDual E) {x : E} (hx : 0 ≤ x) {B : ℝ}
    (h : ∀ y, 0 ≤ y → y ≤ x → φ y ≤ B) : pos φ x ≤ B := by
  rw [pos_apply φ hx]
  exact AddMonoidHom.posPartSupOn_le (φ := (toStrongDual φ).toAddMonoidHom) hx
    fun y hy hyx _ ↦ h y hy hyx

private theorem pos_apply_le_of {φ h : OrderedDual E} (hpos : ∀ x, 0 ≤ x → 0 ≤ h x)
    (hle : ∀ x, 0 ≤ x → φ x ≤ h x) {x : E} (hx : 0 ≤ x) : pos φ x ≤ h x :=
  pos_apply_le φ hx fun y hy hyx ↦ (hle y hy).trans (by
    have := hpos (x - y) (sub_nonneg.2 hyx)
    rw [map_sub] at this
    linarith)

noncomputable instance instLattice : Lattice (OrderedDual E) where
  sup f g := g + pos (f - g)
  le_sup_left f g x hx := by
    have := le_pos_apply (f - g) hx le_rfl
    simp only [sub_apply] at this
    simp only [add_apply]; linarith
  le_sup_right f g x hx := by
    simp only [add_apply]; linarith [pos_apply_nonneg (f - g) hx]
  sup_le f g h hf hg x hx := by
    have := pos_apply_le_of (φ := f - g) (h := h - g)
      (fun y hy => by simp only [sub_apply, sub_nonneg]; exact hg y hy)
      (fun y hy => by simp only [sub_apply]; linarith [hf y hy]) hx
    simp only [sub_apply] at this
    simp only [add_apply]; linarith
  inf f g := f - pos (f - g)
  inf_le_left f g x hx := by
    simp only [sub_apply]; linarith [pos_apply_nonneg (f - g) hx]
  inf_le_right f g x hx := by
    have := le_pos_apply (f - g) hx le_rfl
    simp only [sub_apply] at this ⊢; linarith
  le_inf h f g hf hg x hx := by
    have := pos_apply_le_of (φ := f - g) (h := f - h)
      (fun y hy => by simp only [sub_apply, sub_nonneg]; exact hf y hy)
      (fun y hy => by simp only [sub_apply]; linarith [hg y hy]) hx
    simp only [sub_apply] at this ⊢; linarith

theorem sup_def (f g : OrderedDual E) : f ⊔ g = g + pos (f - g) := (rfl)
theorem inf_def (f g : OrderedDual E) : f ⊓ g = f - pos (f - g) := (rfl)

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (OrderedDual E) where
  add_le_add_left a b h c x hx := by
    have := h x hx
    simp only [add_apply]; linarith

/-! ### The solid norm -/

/-- `|f y| ≤ |f|(|y|)`. -/
theorem abs_apply_le (f : OrderedDual E) (y : E) : |f y| ≤ |f| |y| := by
  have hp : ∀ x, 0 ≤ x → f x ≤ |f| x := fun x hx => (le_abs_self f) x hx
  have hn : ∀ x, 0 ≤ x → -f x ≤ |f| x := fun x hx => (neg_le_abs f) x hx
  have hy : |f| |y| = |f| y⁺ + |f| y⁻ := by rw [← map_add, posPart_add_negPart]
  have hfy : f y = f y⁺ - f y⁻ := by rw [← map_sub, posPart_sub_negPart]
  have h1 := hp _ (posPart_nonneg y)
  have h2 := hn _ (negPart_nonneg y)
  have h3 := hn _ (posPart_nonneg y)
  have h4 := hp _ (negPart_nonneg y)
  rw [abs_le]; constructor <;> linarith

/-- `|f|(x) ≤ ‖f‖ ‖x‖` for `x ≥ 0`. -/
theorem abs_apply_le_norm (f : OrderedDual E) {x : E} (hx : 0 ≤ x) : |f| x ≤ ‖f‖ * ‖x‖ := by
  have habs : |f| = -f + pos (f - -f) := (rfl)
  rw [habs, add_apply, neg_apply]
  have : pos (f - -f) x ≤ ‖f‖ * ‖x‖ + f x := pos_apply_le _ hx fun y hy hyx => by
    have h2 : |2 • y - x| ≤ x := by
      refine abs_le'.2 ⟨?_, ?_⟩
      · rw [sub_le_iff_le_add, two_nsmul]; exact add_le_add hyx hyx
      · have : 0 ≤ 2 • y := by rw [two_nsmul]; exact add_nonneg hy hy
        rw [neg_sub, sub_le_self_iff]; exact this
    have h3 : ‖2 • y - x‖ ≤ ‖x‖ := norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hx])
    have h4 : f (2 • y - x) ≤ ‖f‖ * ‖x‖ :=
      (le_abs_self _).trans (((toStrongDual f).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
    rw [map_sub, map_nsmul, two_nsmul] at h4
    simp only [sub_apply, neg_apply]
    linarith
  linarith

instance instHasSolidNorm : HasSolidNorm (OrderedDual E) where
  solid f g h := by
    refine (toStrongDual f).opNorm_le_bound (norm_nonneg g) fun y => ?_
    rw [Real.norm_eq_abs, toStrongDual_apply]
    calc |f y| ≤ |f| |y| := abs_apply_le f y
      _ ≤ |g| |y| := h _ (abs_nonneg y)
      _ ≤ ‖g‖ * ‖|y|‖ := abs_apply_le_norm g (abs_nonneg y)
      _ = ‖g‖ * ‖y‖ := by rw [norm_abs_eq_norm]

end OrderedDual
end TauCeti
