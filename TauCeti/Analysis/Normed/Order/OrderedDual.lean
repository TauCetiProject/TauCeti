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

/-- A type synonym for the real strong dual. An ordered lattice `E` induces a cone order on this
type. A solid norm on `E` gives the Riesz–Kantorovich lattice structure. -/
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
@[simp] theorem norm_toStrongDual (f : OrderedDual E) : ‖toStrongDual f‖ = ‖f‖ := (rfl)
@[simp] theorem norm_ofStrongDual (f : StrongDual ℝ E) : ‖ofStrongDual f‖ = ‖f‖ := (rfl)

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

/-- The order compares functional values at every nonnegative vector. -/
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

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (OrderedDual E) where
  add_le_add_left a b h c := le_def.2 fun x hx ↦ by
    simpa only [add_apply] using add_le_add_left (le_def.1 h x hx) (c x)

variable [HasSolidNorm E]

/-- The Riesz–Kantorovich positive part. On a nonnegative vector `x` it is the supremum of
`φ y` over `0 ≤ y ≤ x`. It agrees with the lattice positive part by `posPart_eq_posPart`. -/
noncomputable def posPart (φ : OrderedDual E) : OrderedDual E :=
  ofStrongDual (toStrongDual φ).posPart.toContinuousLinearMap

private theorem coe_posPart (f : OrderedDual E) (x : E) :
    (toStrongDual f).posPart x = posPart f x := by
  rw [posPart, ofStrongDual_apply, PositiveContinuousLinearMap.coe_toContinuousLinearMap]

theorem posPart_apply_of_nonneg (φ : OrderedDual E) {x : E} (hx : 0 ≤ x) :
    posPart φ x = StrongDual.posPartSupOn (toStrongDual φ) ⊤ x := by
  rw [posPart, ofStrongDual_apply, PositiveContinuousLinearMap.coe_toContinuousLinearMap,
    StrongDual.posPart_apply_of_nonneg _ hx]

theorem le_posPart_apply (φ : OrderedDual E) {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) :
    φ y ≤ posPart φ x := by
  rw [posPart_apply_of_nonneg φ (hy.trans hyx)]
  exact StrongDual.le_posPartSupOn hy hyx (AddSubmonoid.mem_top y)

theorem posPart_apply_nonneg (φ : OrderedDual E) {x : E} (hx : 0 ≤ x) : 0 ≤ posPart φ x := by
  rw [posPart, ofStrongDual_apply, PositiveContinuousLinearMap.coe_toContinuousLinearMap]
  exact (toStrongDual φ).posPart.map_nonneg hx

theorem posPart_apply_le (φ : OrderedDual E) {x : E} (hx : 0 ≤ x) {B : ℝ}
    (h : ∀ y, 0 ≤ y → y ≤ x → φ y ≤ B) : posPart φ x ≤ B := by
  rw [posPart_apply_of_nonneg φ hx]
  exact AddMonoidHom.posPartSupOn_le (φ := (toStrongDual φ).toAddMonoidHom) hx
    fun y hy hyx _ ↦ h y hy hyx

/-- The Riesz–Kantorovich lattice operations. At `x ≥ 0` they take the supremum and infimum
of `f y + g (x - y)` over `0 ≤ y ≤ x`. -/
noncomputable instance instLattice : Lattice (OrderedDual E) where
  sup f g := g + posPart (f - g)
  le_sup_left f g x hx := by
    have := le_posPart_apply (f - g) hx le_rfl
    simp only [sub_apply] at this
    simp only [add_apply]; linarith
  le_sup_right f g x hx := by
    simp only [add_apply]; linarith [posPart_apply_nonneg (f - g) hx]
  sup_le f g h hf hg x hx := by
    let p := PositiveContinuousLinearMap.mk₀ (toStrongDual (h - g)) (fun y hy ↦ by
      simpa only [toStrongDual_apply, sub_apply, sub_nonneg] using hg y hy)
    have hbound := (toStrongDual (f - g)).posPart_apply_le_of_le p (fun y hy ↦ by
      dsimp only [p]
      rw [PositiveContinuousLinearMap.mk₀_apply, toStrongDual_apply, toStrongDual_apply,
        sub_apply, sub_apply]
      exact sub_le_sub_right (hf y hy) _) hx
    have := hbound
    rw [coe_posPart, PositiveContinuousLinearMap.mk₀_apply, toStrongDual_apply] at this
    simp only [sub_apply] at this
    simp only [add_apply]; linarith
  inf f g := f - posPart (f - g)
  inf_le_left f g x hx := by
    simp only [sub_apply]; linarith [posPart_apply_nonneg (f - g) hx]
  inf_le_right f g x hx := by
    have := le_posPart_apply (f - g) hx le_rfl
    simp only [sub_apply] at this ⊢; linarith
  le_inf h f g hf hg x hx := by
    let p := PositiveContinuousLinearMap.mk₀ (toStrongDual (f - h)) (fun y hy ↦ by
      simpa only [toStrongDual_apply, sub_apply, sub_nonneg] using hf y hy)
    have hbound := (toStrongDual (f - g)).posPart_apply_le_of_le p (fun y hy ↦ by
      dsimp only [p]
      rw [PositiveContinuousLinearMap.mk₀_apply, toStrongDual_apply, toStrongDual_apply,
        sub_apply, sub_apply]
      exact sub_le_sub_left (hg y hy) _) hx
    have := hbound
    rw [coe_posPart, PositiveContinuousLinearMap.mk₀_apply, toStrongDual_apply] at this
    simp only [sub_apply] at this ⊢; linarith

theorem sup_def (f g : OrderedDual E) : f ⊔ g = g + posPart (f - g) := (rfl)
theorem inf_def (f g : OrderedDual E) : f ⊓ g = f - posPart (f - g) := (rfl)

/-- The lattice positive part agrees with the Riesz–Kantorovich construction. -/
theorem posPart_eq_posPart (f : OrderedDual E) : f⁺ = posPart f := by
  rw [posPart_def, sup_def, sub_zero, zero_add]

/-- At nonnegative vectors, the Riesz–Kantorovich positive part is an interval supremum. -/
theorem posPart_apply_eq_sSup (f : OrderedDual E) {x : E} (hx : 0 ≤ x) :
    posPart f x = sSup (f '' Icc 0 x) := by
  rw [posPart_apply_of_nonneg f hx]
  unfold StrongDual.posPartSupOn
  rw [AddMonoidHom.posPartSupOn_top_eq_sSup_image_Icc]
  apply congrArg sSup
  apply Set.image_congr
  intro y _
  rw [LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe, toStrongDual_apply]

/-- The Riesz–Kantorovich formula for the supremum at a nonnegative vector. -/
theorem sup_apply_of_nonneg (f g : OrderedDual E) {x : E} (hx : 0 ≤ x) :
    (f ⊔ g) x = sSup ((fun y ↦ f y + g (x - y)) '' Icc 0 x) := by
  have hn := (nonempty_Icc.2 hx).image (⇑(f - g))
  have hb : BddAbove ((⇑(f - g)) '' Icc 0 x) :=
    StrongDual.bddAbove_image_Icc (toStrongDual (f - g)) x
  rw [sup_def, add_apply, posPart_apply_eq_sSup _ hx]
  calc
    _ = sSup ((OrderIso.addLeft (g x)) '' ((⇑(f - g)) '' Icc 0 x)) :=
      (OrderIso.addLeft (g x)).map_csSup' hn hb
    _ = _ := by
      rw [Set.image_image]
      apply congrArg sSup
      apply Set.image_congr
      intro y _
      simp only [OrderIso.addLeft_apply, sub_apply, map_sub]
      ring

/-- The Riesz–Kantorovich formula for the infimum at a nonnegative vector. -/
theorem inf_apply_of_nonneg (f g : OrderedDual E) {x : E} (hx : 0 ≤ x) :
    (f ⊓ g) x = sInf ((fun y ↦ f y + g (x - y)) '' Icc 0 x) := by
  rw [inf_comm, inf_def, sub_apply, posPart_apply_eq_sSup _ hx]
  have hn := (nonempty_Icc.2 hx).image (⇑(g - f))
  have hb : BddAbove ((⇑(g - f)) '' Icc 0 x) :=
    StrongDual.bddAbove_image_Icc (toStrongDual (g - f)) x
  let e := OrderIso.subLeft (g x)
  have he := e.map_csSup' hn hb
  -- The supremum in the real order dual is the infimum in the real order.
  change g x - sSup ((⇑(g - f)) '' Icc 0 x) =
    sInf ((fun y : ℝ ↦ g x - y) '' ((⇑(g - f)) '' Icc 0 x)) at he
  rw [he, Set.image_image]
  apply congrArg sInf
  apply Set.image_congr
  intro y _
  simp only [sub_apply, map_sub]
  ring

/-- The dual modulus expressed through the Riesz–Kantorovich positive part. -/
theorem abs_apply_eq (f : OrderedDual E) (x : E) :
    |f| x = -f x + posPart (f + f) x := by
  -- In the lattice, the modulus is the supremum of the functional and its negation.
  change (f ⊔ -f) x = _
  rw [sup_def, add_apply, neg_apply, sub_neg_eq_add]

/-! ### The solid norm -/

/-- `|f y| ≤ |f|(|y|)`. -/
theorem abs_apply_le (f : OrderedDual E) (y : E) : |f y| ≤ |f| |y| := by
  have hp : ∀ x, 0 ≤ x → f x ≤ |f| x := fun x hx ↦ le_def.1 (le_abs_self f) x hx
  have hn : ∀ x, 0 ≤ x → -f x ≤ |f| x := fun x hx ↦ by
    rw [← neg_apply]
    exact le_def.1 (neg_le_abs f) x hx
  have hy : |f| |y| = |f| y⁺ + |f| y⁻ := by rw [← map_add, posPart_add_negPart]
  have hfy : f y = f y⁺ - f y⁻ := by rw [← map_sub, posPart_sub_negPart]
  have h1 := hp _ (posPart_nonneg y)
  have h2 := hn _ (negPart_nonneg y)
  have h3 := hn _ (posPart_nonneg y)
  have h4 := hp _ (negPart_nonneg y)
  rw [abs_le]; constructor <;> linarith

omit [HasSolidNorm E] [NormedSpace ℝ E] in
private theorem abs_two_nsmul_sub_le {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) :
    |2 • y - x| ≤ x := by
  refine abs_le'.2 ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add, two_nsmul]
    exact add_le_add hyx hyx
  · rw [neg_sub, sub_le_self_iff, two_nsmul]
    exact add_nonneg hy hy

private theorem apply_le_norm_mul_norm_of_abs_le (f : OrderedDual E) {x y : E}
    (hx : 0 ≤ x) (h : |y| ≤ x) : f y ≤ ‖f‖ * ‖x‖ := by
  have hnorm := norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hx] : |y| ≤ |x|)
  have hop := (toStrongDual f).le_opNorm y
  rw [Real.norm_eq_abs, norm_toStrongDual, toStrongDual_apply] at hop
  exact (le_abs_self _).trans (hop.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))

/-- `|f|(x) ≤ ‖f‖ ‖x‖` for `x ≥ 0`. -/
theorem abs_apply_le_norm_mul_norm (f : OrderedDual E) {x : E} (hx : 0 ≤ x) :
    |f| x ≤ ‖f‖ * ‖x‖ := by
  rw [abs_apply_eq f x]
  have hpos : posPart (f + f) x ≤ ‖f‖ * ‖x‖ + f x :=
    posPart_apply_le _ hx fun y hy hyx ↦ by
      have h := apply_le_norm_mul_norm_of_abs_le f hx (abs_two_nsmul_sub_le hy hyx)
      rw [map_sub, map_nsmul, two_nsmul] at h
      rw [add_apply]
      linarith
  linarith

/-- The operator norm on the real dual of a solid-norm lattice is solid for the dual order. -/
instance instHasSolidNorm : HasSolidNorm (OrderedDual E) where
  solid f g h := by
    refine (toStrongDual f).opNorm_le_bound (norm_nonneg g) fun y => ?_
    rw [Real.norm_eq_abs, toStrongDual_apply]
    calc |f y| ≤ |f| |y| := abs_apply_le f y
      _ ≤ |g| |y| := le_def.1 h _ (abs_nonneg y)
      _ ≤ ‖g‖ * ‖|y|‖ := abs_apply_le_norm_mul_norm g (abs_nonneg y)
      _ = ‖g‖ * ‖y‖ := by rw [norm_abs_eq_norm]

end OrderedDual
end TauCeti
