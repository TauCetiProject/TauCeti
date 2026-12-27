/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
import TauCeti.Algebra.Order.Group.Lattice
public import TauCeti.Analysis.Normed.Order.PositiveDual
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The lattice order on the strong dual

The usual order on continuous real functionals is determined by their values on the
positive cone. The Riesz–Kantorovich positive part defines a lattice structure, and
the operator norm is solid for this order. The real strong dual becomes a Banach lattice,
even when the domain is incomplete, and can be used for dual and bidual order estimates.

## Main definitions and results

* `LatticeDual`: the type carrying the cone order.
* `LatticeDual.instLattice`: the Riesz–Kantorovich lattice operations.
* `LatticeDual.sup_apply_of_nonneg` and `LatticeDual.inf_apply_of_nonneg`: evaluation formulas.
* `LatticeDual.exists_add_lt_of_inf_eq_zero`: small splittings for functionals with zero infimum.
* `LatticeDual.abs_apply_le_norm_mul_norm`: the operator-norm bound for the modulus.
* `LatticeDual.instHasSolidNorm`: solidity of the dual norm.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, §2.1, Definition 2.2.
* The author's Apache-2.0 Lean formalization:
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>.
-/

public section

open Set
open scoped Pointwise

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A type synonym for the real strong dual. An ordered lattice `E` induces a cone order on this
type. A solid norm on `E` gives the Riesz–Kantorovich lattice structure. -/
@[expose] def LatticeDual : Type _ := StrongDual ℝ E

namespace LatticeDual

noncomputable instance : NormedAddCommGroup (LatticeDual E) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ E))
noncomputable instance : NormedSpace ℝ (LatticeDual E) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ E))
instance : CompleteSpace (LatticeDual E) := inferInstanceAs (CompleteSpace (StrongDual ℝ E))
noncomputable instance : FunLike (LatticeDual E) E ℝ :=
  inferInstanceAs (FunLike (StrongDual ℝ E) E ℝ)
noncomputable instance : ContinuousLinearMapClass (LatticeDual E) ℝ E ℝ :=
  inferInstanceAs (ContinuousLinearMapClass (StrongDual ℝ E) ℝ E ℝ)

variable {E}

/-- The linear isometric identification of an ordered functional with the underlying strong
dual functional. Use its inverse to equip a strong dual functional with the cone order. -/
noncomputable def toStrongDual : LatticeDual E ≃ₗᵢ[ℝ] StrongDual ℝ E :=
  LinearIsometryEquiv.refl ℝ (StrongDual ℝ E)

@[simp] theorem toStrongDual_apply (f : LatticeDual E) (x : E) : toStrongDual f x = f x := by
  rw [toStrongDual]
  rfl

@[simp] theorem toStrongDual_symm_apply (f : StrongDual ℝ E) (x : E) :
    toStrongDual.symm f x = f x := by
  rw [toStrongDual]
  rfl

@[ext] theorem ext {f g : LatticeDual E} (h : ∀ x, f x = g x) : f = g :=
  ContinuousLinearMap.ext (f := toStrongDual f) (g := toStrongDual g) h

@[simp] theorem add_apply (f g : LatticeDual E) (x : E) : (f + g) x = f x + g x := (rfl)
@[simp] theorem sub_apply (f g : LatticeDual E) (x : E) : (f - g) x = f x - g x := (rfl)
@[simp] theorem neg_apply (f : LatticeDual E) (x : E) : (-f) x = -f x := (rfl)
@[simp] theorem zero_apply (x : E) : (0 : LatticeDual E) x = 0 := (rfl)
@[simp] theorem smul_apply (c : ℝ) (f : LatticeDual E) (x : E) : (c • f) x = c * f x := (rfl)

variable [Lattice E] [IsOrderedAddMonoid E]

/-- Two functionals agreeing on the positive cone are equal. -/
theorem ext_of_nonneg {f g : LatticeDual E} (h : ∀ x, 0 ≤ x → f x = g x) : f = g := by
  ext x
  rw [← posPart_sub_negPart x, map_sub, map_sub, h _ (posPart_nonneg x), h _ (negPart_nonneg x)]

/-! ### The order and the lattice operations -/

/-- The order compares functional values at every nonnegative vector. -/
instance instPartialOrder : PartialOrder (LatticeDual E) where
  le f g := ∀ x, 0 ≤ x → f x ≤ g x
  le_refl f x _ := le_rfl
  le_trans f g h hfg hgh x hx := (hfg x hx).trans (hgh x hx)
  le_antisymm f g hfg hgf := ext_of_nonneg fun x hx => le_antisymm (hfg x hx) (hgf x hx)

theorem le_def {f g : LatticeDual E} : f ≤ g ↔ ∀ x, 0 ≤ x → f x ≤ g x := Iff.rfl

/-- The order on the dual is evaluated on nonnegative elements. -/
theorem nonneg_iff {f : LatticeDual E} : 0 ≤ f ↔ ∀ x, 0 ≤ x → 0 ≤ f x := by
  simp only [le_def, zero_apply]

theorem apply_mono {φ : LatticeDual E} (hφ : 0 ≤ φ) {a b : E} (h : a ≤ b) : φ a ≤ φ b := by
  have := nonneg_iff.1 hφ (b - a) (sub_nonneg.2 h)
  rw [map_sub] at this
  exact sub_nonneg.1 this

theorem apply_nonneg {φ : LatticeDual E} (hφ : 0 ≤ φ) {a : E} (h : 0 ≤ a) : 0 ≤ φ a := by
  simpa using apply_mono hφ h

instance instPosSMulMono : PosSMulMono ℝ (LatticeDual E) where
  smul_le_smul_of_nonneg_left c hc f g hfg := le_def.2 fun x hx => by
    simpa only [smul_apply] using mul_le_mul_of_nonneg_left (le_def.1 hfg x hx) hc

instance instSMulPosMono : SMulPosMono ℝ (LatticeDual E) where
  smul_le_smul_of_nonneg_right f hf a b hab := le_def.2 fun x hx => by
    simpa only [smul_apply] using mul_le_mul_of_nonneg_right hab (apply_nonneg hf hx)

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (LatticeDual E) where
  add_le_add_left a b h c := le_def.2 fun x hx ↦ by
    simpa only [add_apply] using add_le_add_left (le_def.1 h x hx) (c x)

variable [HasSolidNorm E]

/-- The Riesz–Kantorovich positive part. On a nonnegative vector `x` it is the supremum of
`φ y` over `0 ≤ y ≤ x`. It computes the lattice positive part. -/
private noncomputable def rkPosPart (φ : LatticeDual E) : LatticeDual E :=
  toStrongDual.symm (toStrongDual φ).posPart.toContinuousLinearMap

private theorem rkPosPart_eq (f : LatticeDual E) :
    rkPosPart f = toStrongDual.symm (toStrongDual f).posPart.toContinuousLinearMap := rfl

private theorem coe_posPart (f : LatticeDual E) (x : E) :
    (toStrongDual f).posPart x = rkPosPart f x := by
  rw [rkPosPart, toStrongDual_symm_apply, PositiveContinuousLinearMap.coe_toContinuousLinearMap]

private theorem rkPosPart_apply (φ : LatticeDual E) {x : E} (hx : 0 ≤ x) :
    rkPosPart φ x = StrongDual.posPartSupOn (toStrongDual φ) ⊤ x := by
  rw [← coe_posPart, StrongDual.posPart_apply_of_nonneg _ hx]

private theorem le_rkPosPart_apply (φ : LatticeDual E) {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) :
    φ y ≤ rkPosPart φ x := by
  rw [rkPosPart_apply φ (hy.trans hyx)]
  exact StrongDual.le_posPartSupOn hy hyx (AddSubmonoid.mem_top y)

private theorem rkPosPart_apply_nonneg (φ : LatticeDual E) {x : E} (hx : 0 ≤ x) :
    0 ≤ rkPosPart φ x := by
  rw [← coe_posPart]
  exact (toStrongDual φ).posPart.map_nonneg hx

private theorem rkPosPart_apply_le (φ : LatticeDual E) {x : E} (hx : 0 ≤ x) {B : ℝ}
    (h : ∀ y, 0 ≤ y → y ≤ x → φ y ≤ B) : rkPosPart φ x ≤ B := by
  rw [rkPosPart_apply φ hx]
  exact AddMonoidHom.posPartSupOn_le (φ := (toStrongDual φ).toAddMonoidHom) hx
    fun y hy hyx _ ↦ h y hy hyx

private theorem rkPosPart_apply_le_of_le {f h : LatticeDual E}
    (hh : 0 ≤ h) (hfh : f ≤ h) {x : E} (hx : 0 ≤ x) : rkPosPart f x ≤ h x := by
  let p := PositiveContinuousLinearMap.mk₀ (toStrongDual h)
    (fun y hy ↦ by simpa only [toStrongDual_apply] using apply_nonneg hh hy)
  have hp (y : E) : p y = h y := by
    simp only [p, PositiveContinuousLinearMap.mk₀_apply, toStrongDual_apply]
  rw [← coe_posPart, ← hp]
  exact (toStrongDual f).posPart_apply_le_of_le p
    (fun y hy ↦ by simpa only [toStrongDual_apply, hp] using le_def.1 hfh y hy) hx

/-- The Riesz–Kantorovich lattice operations. At `x ≥ 0` they take the supremum and infimum
of `f y + g (x - y)` over `0 ≤ y ≤ x`. -/
noncomputable instance instLattice : Lattice (LatticeDual E) where
  -- Public instance data must use the public strong-dual construction. The proof fields
  -- fold it back to the private abbreviation to reuse the positive-part estimates.
  sup f g := g + toStrongDual.symm (toStrongDual (f - g)).posPart.toContinuousLinearMap
  le_sup_left f g x hx := by
    have h := le_rkPosPart_apply (f - g) hx le_rfl
    simp only [sub_apply] at h
    simp only [← rkPosPart_eq, add_apply]
    linarith
  le_sup_right f g x hx := by
    simp only [← rkPosPart_eq, add_apply]
    linarith [rkPosPart_apply_nonneg (f - g) hx]
  sup_le f g h hf hg x hx := by
    have hb := rkPosPart_apply_le_of_le (sub_nonneg.2 hg)
      (sub_le_sub_right hf g) hx
    simp only [sub_apply] at hb
    simp only [← rkPosPart_eq, add_apply]
    linarith
  inf f g := f - toStrongDual.symm (toStrongDual (f - g)).posPart.toContinuousLinearMap
  inf_le_left f g x hx := by
    simp only [← rkPosPart_eq, sub_apply]
    linarith [rkPosPart_apply_nonneg (f - g) hx]
  inf_le_right f g x hx := by
    have h := le_rkPosPart_apply (f - g) hx le_rfl
    simp only [← rkPosPart_eq, sub_apply] at h ⊢
    linarith
  le_inf h f g hf hg x hx := by
    have hb := rkPosPart_apply_le_of_le (sub_nonneg.2 hf)
      (sub_le_sub_left hg f) hx
    simp only [← rkPosPart_eq, sub_apply] at hb ⊢
    linarith

private theorem sup_eq_add_rkPosPart (f g : LatticeDual E) :
    f ⊔ g = g + rkPosPart (f - g) := rfl

private theorem inf_eq_sub_rkPosPart (f g : LatticeDual E) :
    f ⊓ g = f - rkPosPart (f - g) := rfl

private theorem posPart_eq_rkPosPart (f : LatticeDual E) : f⁺ = rkPosPart f := by
  rw [posPart_def, sup_eq_add_rkPosPart, sub_zero, zero_add]

/-- The ordered dual positive part corresponds to the strong-dual positive part. -/
@[simp] theorem toStrongDual_posPart (f : LatticeDual E) :
    toStrongDual f⁺ = (toStrongDual f).posPart.toContinuousLinearMap := by
  rw [posPart_eq_rkPosPart, rkPosPart, LinearIsometryEquiv.apply_symm_apply]

/-- The ordered dual negative part corresponds to the strong-dual negative part. -/
@[simp] theorem toStrongDual_negPart (f : LatticeDual E) :
    toStrongDual f⁻ = (toStrongDual f).negPart.toContinuousLinearMap := by
  rw [negPart_def, ← posPart_def, toStrongDual_posPart, map_neg, StrongDual.negPart_eq_posPart_neg]

/-- Every admissible evaluation is bounded by the lattice positive part. -/
theorem le_posPart_apply (f : LatticeDual E) {x y : E} (hy : 0 ≤ y) (hyx : y ≤ x) :
    f y ≤ f⁺ x := by
  rw [posPart_eq_rkPosPart]
  exact le_rkPosPart_apply f hy hyx

/-- The lattice positive part takes nonnegative values on nonnegative vectors. -/
theorem posPart_apply_nonneg (f : LatticeDual E) {x : E} (hx : 0 ≤ x) : 0 ≤ f⁺ x :=
  apply_nonneg (posPart_nonneg f) hx

/-- A bound for every admissible evaluation also bounds the lattice positive part. -/
theorem posPart_apply_le (f : LatticeDual E) {x : E} (hx : 0 ≤ x) {B : ℝ}
    (h : ∀ y, 0 ≤ y → y ≤ x → f y ≤ B) : f⁺ x ≤ B := by
  rw [posPart_eq_rkPosPart]
  exact rkPosPart_apply_le f hx h

/-- A nonnegative functional dominating `f` also dominates its positive part. -/
theorem posPart_apply_le_of_le {f h : LatticeDual E}
    (hh : 0 ≤ h) (hfh : f ≤ h) {x : E} (hx : 0 ≤ x) : f⁺ x ≤ h x := by
  rw [posPart_eq_rkPosPart]
  exact rkPosPart_apply_le_of_le hh hfh hx

/-- At nonnegative vectors, the Riesz–Kantorovich positive part is an interval supremum. -/
theorem posPart_apply_eq_sSup (f : LatticeDual E) {x : E} (hx : 0 ≤ x) :
    f⁺ x = sSup (f '' Icc 0 x) := by
  rw [posPart_eq_rkPosPart, rkPosPart_apply f hx]
  rw [StrongDual.posPartSupOn_top_eq_sSup_image_Icc]
  apply congrArg sSup
  exact Set.image_congr fun y _ ↦ toStrongDual_apply f y

/-- The Riesz–Kantorovich formula for the supremum at a nonnegative vector. -/
theorem sup_apply_of_nonneg (f g : LatticeDual E) {x : E} (hx : 0 ≤ x) :
    (f ⊔ g) x = sSup ((fun y ↦ f y + g (x - y)) '' Icc 0 x) := by
  have hn := (nonempty_Icc.2 hx).image (⇑(f - g))
  have hb : BddAbove ((⇑(f - g)) '' Icc 0 x) :=
    StrongDual.bddAbove_image_Icc (toStrongDual (f - g)) x
  rw [sup_eq_add_rkPosPart, add_apply, ← posPart_eq_rkPosPart, posPart_apply_eq_sSup _ hx]
  calc
    _ = sSup ((OrderIso.addLeft (g x)) '' ((⇑(f - g)) '' Icc 0 x)) := by
      simpa only [OrderIso.addLeft_apply] using (OrderIso.addLeft (g x)).map_csSup' hn hb
    _ = _ := by
      rw [Set.image_image]
      apply congrArg sSup
      apply Set.image_congr
      intro y _
      simp only [OrderIso.addLeft_apply, sub_apply, map_sub]
      ring

/-- The Riesz–Kantorovich formula for the infimum at a nonnegative vector. -/
theorem inf_apply_of_nonneg (f g : LatticeDual E) {x : E} (hx : 0 ≤ x) :
    (f ⊓ g) x = sInf ((fun y ↦ f y + g (x - y)) '' Icc 0 x) := by
  rw [inf_comm, inf_eq_sub_rkPosPart, sub_apply, ← posPart_eq_rkPosPart, posPart_apply_eq_sSup _ hx]
  have hn := (nonempty_Icc.2 hx).image (⇑(g - f))
  have hb : BddAbove ((⇑(g - f)) '' Icc 0 x) :=
    StrongDual.bddAbove_image_Icc (toStrongDual (g - f)) x
  have he := (OrderIso.addLeft (g x)).map_csInf' hn.neg hb.neg
  rw [Real.sInf_neg, OrderIso.addLeft_apply] at he
  rw [sub_eq_add_neg, he, ← Set.image_neg_eq_neg, Set.image_image, Set.image_image]
  apply congrArg sInf
  apply Set.image_congr
  intro y _
  simp only [OrderIso.addLeft_apply, sub_apply, map_sub]
  ring

/-- If two functionals have zero infimum, every nonnegative vector splits into two nonnegative
parts on which they have arbitrarily small total value. -/
theorem exists_add_lt_of_inf_eq_zero {f g : LatticeDual E} (h : f ⊓ g = 0) {x : E} (hx : 0 ≤ x)
    {r : ℝ} (hr : 0 < r) : ∃ y ∈ Icc 0 x, f y + g (x - y) < r := by
  have hinf := inf_apply_of_nonneg f g hx
  rw [h, zero_apply] at hinf
  obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt ((nonempty_Icc.2 hx).image _) (hinf.symm.trans_lt hr)
  exact ⟨y, hy, hlt⟩

/-- The dual modulus is the interval supremum of the signed split evaluations. -/
theorem abs_apply_of_nonneg (f : LatticeDual E) {x : E} (hx : 0 ≤ x) :
    |f| x = sSup ((fun y ↦ f y - f (x - y)) '' Icc 0 x) := by
  rw [abs]
  simpa only [neg_apply, sub_eq_add_neg] using sup_apply_of_nonneg f (-f) hx

/-! ### The solid norm -/

/-- `|f y| ≤ |f|(|y|)`. -/
theorem abs_apply_le_abs_apply_abs (f : LatticeDual E) (y : E) : |f y| ≤ |f| |y| := by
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

private theorem apply_le_norm_mul_norm_of_abs_le (f : LatticeDual E) {x y : E}
    (hx : 0 ≤ x) (h : |y| ≤ x) : f y ≤ ‖f‖ * ‖x‖ := by
  have hnorm := norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hx] : |y| ≤ |x|)
  have hop := (toStrongDual f).le_opNorm y
  rw [Real.norm_eq_abs, LinearIsometryEquiv.norm_map, toStrongDual_apply] at hop
  exact (le_abs_self _).trans (hop.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))

/-- `|f|(x) ≤ ‖f‖ ‖x‖` for `x ≥ 0`. -/
theorem abs_apply_le_norm_mul_norm (f : LatticeDual E) {x : E} (hx : 0 ≤ x) :
    |f| x ≤ ‖f‖ * ‖x‖ := by
  rw [abs_apply_of_nonneg f hx]
  refine csSup_le ((nonempty_Icc.2 hx).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have he : y - (x - y) = 2 • y - x := by
    abel
  dsimp only
  rw [← map_sub, he]
  exact apply_le_norm_mul_norm_of_abs_le f hx (TauCeti.abs_two_nsmul_sub_le hy.1 hy.2)

/-- The operator norm on the real dual of a solid-norm lattice is solid for the dual order. -/
instance instHasSolidNorm : HasSolidNorm (LatticeDual E) where
  solid f g h := by
    refine (toStrongDual f).opNorm_le_bound (norm_nonneg g) fun y => ?_
    rw [Real.norm_eq_abs, toStrongDual_apply]
    calc |f y| ≤ |f| |y| := abs_apply_le_abs_apply_abs f y
      _ ≤ |g| |y| := le_def.1 h _ (abs_nonneg y)
      _ ≤ ‖g‖ * ‖|y|‖ := abs_apply_le_norm_mul_norm g (abs_nonneg y)
      _ = ‖g‖ * ‖y‖ := by rw [norm_abs_eq_norm]

end LatticeDual
end TauCeti
