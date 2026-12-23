/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Crossed cocycles with values in a coinduced group

Let `H` be a subgroup of a group `W`, and let `H` act on a group `A`, not necessarily commutative,
through `α : H →* MulAut A`. The **coinduced group** consists of the maps `b : W → A` with
`b (h * x) = α h (b x)` for `h ∈ H`, with pointwise multiplication, and `W` acts on it by
`(w • b) x = b (x * w)`. Evaluation at `1` is an `H`-equivariant homomorphism to `A`.

Restriction to `H` followed by evaluation at `1` sends crossed cocycles of `W` in the coinduced
group to crossed cocycles of `H` in `A`. This file proves the algebraic part of Shapiro's lemma for
this map: every gauge between two image cocycles lifts uniquely, and every crossed cocycle of `H`
extends to `W`. The extension depends on a map `r : W → H` with `r (h * x) = h * r x`, that is, on
the choice of a representative `(r x)⁻¹ * x` in each right coset `H x`; the choice is normalized
when `r 1 = 1`, and then the extension restricts to the given crossed cocycle.

For the action on the dual group, this is the comparison of the parameters of a Weil restriction
with the parameters of the original group. The statement for groupoids of continuous crossed
cocycles is in `TauCeti/GroupTheory/CrossedCocycle/Shapiro.lean`.

## Main definitions

* `TauCeti.coinducedSubgroup α`: the coinduced group, as a subgroup of `W → A`.
* `TauCeti.coinducedAction α`: its action of `W` by right translation.
* `TauCeti.coinducedEval α`: evaluation at `1`.
* `TauCeti.coinducedLift α r hr`: the homomorphism `a ↦ (x ↦ α (r x) a)` to the coinduced group.
* `TauCeti.CrossedCocycle.shapiro`: restriction to `H` followed by evaluation at `1`.
* `TauCeti.CrossedCocycle.coinducedExtend`: the extension of a crossed cocycle of `H` to `W`.
* `TauCeti.CrossedCocycle.coinducedExtendGauge`: the gauge between the extensions for two choices of
  representatives.

## Main results

* `TauCeti.CrossedCocycle.existsUnique_smul_eq_of_smul_shapiro_eq`: a gauge between the images of
  two crossed cocycles lifts to a unique gauge between them.
* `TauCeti.CrossedCocycle.shapiro_coinducedExtend`: for a normalized choice of representatives, the
  extension restricts to the given crossed cocycle.
* `TauCeti.CrossedCocycle.coinducedExtend_smul`: the extension is compatible with gauge along
  `TauCeti.coinducedLift`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition IX.6.3.
-/

public section

namespace TauCeti

variable {W A : Type*} [Group W] [Group A] {H : Subgroup W} (α : H →* MulAut A)

/-! ### The coinduced group -/

/-- The **coinduced group** of an action `α` of a subgroup `H` of `W` on a group `A`: the maps
`b : W → A` with `b (h * x) = α h (b x)` for all `h` in `H`, with pointwise multiplication. -/
def coinducedSubgroup : Subgroup (W → A) where
  carrier := {b | ∀ (h : H) (x : W), b (h * x) = α h (b x)}
  mul_mem' hb hb' h x := by simp [hb h x, hb' h x]
  one_mem' h x := by simp
  inv_mem' hb h x := by simp [hb h x]

variable {α} in
@[simp]
theorem mem_coinducedSubgroup {b : W → A} :
    b ∈ coinducedSubgroup α ↔ ∀ (h : H) (x : W), b (h * x) = α h (b x) :=
  Iff.rfl

variable {α} in
/-- The equivariance of an element of the coinduced group. -/
theorem coinducedSubgroup.apply_mul (b : coinducedSubgroup α) (h : H) (x : W) :
    (b : W → A) (h * x) = α h ((b : W → A) x) :=
  mem_coinducedSubgroup.1 b.property h x

variable {α} in
/-- The value on `H` of an element of the coinduced group is determined by its value at `1`. -/
theorem coinducedSubgroup_apply_coe (b : coinducedSubgroup α) (h : H) :
    (b : W → A) h = α h ((b : W → A) 1) := by
  simpa using coinducedSubgroup.apply_mul b h 1

/-- The action of `W` on the coinduced group by right translation, `(w • b) x = b (x * w)`. -/
def coinducedAction : W →* MulAut (coinducedSubgroup α) where
  toFun w :=
    { toFun b := ⟨fun x ↦ (b : W → A) (x * w), fun h x ↦ by
        simp only [mul_assoc, coinducedSubgroup.apply_mul]⟩
      invFun b := ⟨fun x ↦ (b : W → A) (x * w⁻¹), fun h x ↦ by
        simp only [mul_assoc, coinducedSubgroup.apply_mul]⟩
      left_inv b := by ext x; simp
      right_inv b := by ext x; simp
      map_mul' b b' := by ext x; simp }
  map_one' := by ext b x; simp
  map_mul' w w' := by ext b x; simp [mul_assoc]

@[simp]
theorem coinducedAction_apply_coe (w : W) (b : coinducedSubgroup α) (x : W) :
    (coinducedAction α w b : W → A) x = (b : W → A) (x * w) :=
  (rfl)

/-- Evaluation at `1`, as a homomorphism from the coinduced group to `A`. -/
def coinducedEval : coinducedSubgroup α →* A :=
  (Pi.evalMonoidHom (fun _ : W ↦ A) 1).comp (coinducedSubgroup α).subtype

@[simp]
theorem coinducedEval_apply (b : coinducedSubgroup α) : coinducedEval α b = (b : W → A) 1 :=
  (rfl)

/-- Evaluation at `1` is `H`-equivariant. -/
theorem coinducedEval_coinducedAction (h : H) (b : coinducedSubgroup α) :
    coinducedEval α (coinducedAction α h b) = α h (coinducedEval α b) := by
  simp [coinducedSubgroup_apply_coe]

/-- For a map `r : W → H` with `r (h * x) = h * r x`, the homomorphism from `A` to the coinduced
group that sends `a` to `x ↦ α (r x) a`. -/
def coinducedLift (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x) :
    A →* coinducedSubgroup α where
  toFun a := ⟨fun x ↦ α (r x) a, fun h x ↦ by simp [hr]⟩
  map_one' := by ext x; simp
  map_mul' a a' := by ext x; simp

@[simp]
theorem coinducedLift_apply_coe (r : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
    (a : A) (x : W) : (coinducedLift α r hr a : W → A) x = α (r x) a :=
  (rfl)

/-- For a normalized `r`, evaluation at `1` is a left inverse of `TauCeti.coinducedLift`. -/
theorem coinducedEval_comp_coinducedLift (r : W → H)
    (hr : ∀ (h : H) (x : W), r (h * x) = h * r x) (hr₁ : r 1 = 1) :
    (coinducedEval α).comp (coinducedLift α r hr) = MonoidHom.id A := by
  ext a
  simp [hr₁]

namespace CrossedCocycle

/-! ### Restriction and evaluation -/

variable {α}

/-- The **Shapiro map** on crossed cocycles: restriction to the subgroup `H`, followed by
evaluation at `1`. -/
def shapiro (c : CrossedCocycle (coinducedAction α)) : CrossedCocycle α :=
  (c.comap H.subtype).map (coinducedEval α) fun h b ↦ by
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, coinducedEval_coinducedAction]

@[simp]
theorem shapiro_apply (c : CrossedCocycle (coinducedAction α)) (h : H) :
    c.shapiro h = (c h : W → A) 1 := by
  simp [shapiro]

/-- The Shapiro map is compatible with gauge along evaluation at `1`. -/
@[simp]
theorem shapiro_smul (b : coinducedSubgroup α) (c : CrossedCocycle (coinducedAction α)) :
    (b • c).shapiro = (b : W → A) 1 • c.shapiro :=
  ext fun h ↦ by simp [coinducedSubgroup_apply_coe]

/-- The value of a crossed cocycle in the coinduced group at `w * w'`, evaluated at a point. -/
theorem apply_mul_coe (c : CrossedCocycle (coinducedAction α)) (w w' x : W) :
    (c (w * w') : W → A) x = (c w : W → A) x * (c w' : W → A) (x * w) := by
  simp [c.apply_mul]

/-- A crossed cocycle in the coinduced group is determined by the evaluations of its values
at `1`. -/
theorem coe_apply_eq_inv_mul (c : CrossedCocycle (coinducedAction α)) (w x : W) :
    (c w : W → A) x = ((c x : W → A) 1)⁻¹ * (c (x * w) : W → A) 1 := by
  simp [apply_mul_coe c x w 1]

/-- The evaluation at `1` of a crossed cocycle in the coinduced group on a right coset of `H`. -/
theorem apply_subgroup_mul_coe_one (c : CrossedCocycle (coinducedAction α)) (h : H) (x : W) :
    (c (h * x) : W → A) 1 = c.shapiro h * α h ((c x : W → A) 1) := by
  simp [apply_mul_coe, coinducedSubgroup_apply_coe]

/-- **Gauges lift uniquely along the Shapiro map.** If `a` is a gauge from the image of `c` to the
image of `c'`, then exactly one gauge from `c` to `c'` has the value `a` at `1`. -/
theorem existsUnique_smul_eq_of_smul_shapiro_eq {c c' : CrossedCocycle (coinducedAction α)}
    {a : A} (h : a • c.shapiro = c'.shapiro) :
    ∃! b : coinducedSubgroup α, (b : W → A) 1 = a ∧ b • c = c' := by
  have key (g : H) : α g a = (c'.shapiro g)⁻¹ * a * c.shapiro g := by
    rw [← h, smul_apply]
    simp [mul_assoc]
  refine ⟨⟨fun x ↦ ((c' x : W → A) 1)⁻¹ * a * (c x : W → A) 1, fun g x ↦ ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [apply_subgroup_mul_coe_one, _root_.map_mul, _root_.map_inv, key]
    simp [mul_assoc]
  · simp
  · ext w x
    simp only [smul_apply, Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply,
      coinducedAction_apply_coe]
    rw [coe_apply_eq_inv_mul c w x, coe_apply_eq_inv_mul c' w x]
    simp [mul_assoc]
  · rintro b ⟨rfl, rfl⟩
    ext x
    simp [mul_assoc]

/-- Two crossed cocycles in the coinduced group are gauge equivalent exactly when their images under
the Shapiro map are. -/
theorem exists_smul_shapiro_eq_iff {c c' : CrossedCocycle (coinducedAction α)} :
    (∃ a : A, a • c.shapiro = c'.shapiro) ↔ ∃ b : coinducedSubgroup α, b • c = c' := by
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨b, ⟨-, hb⟩, -⟩ := existsUnique_smul_eq_of_smul_shapiro_eq h
    exact ⟨b, hb⟩
  · rintro ⟨b, rfl⟩
    exact ⟨(b : W → A) 1, (shapiro_smul b c).symm⟩

/-! ### Extension from the subgroup -/

section Extend

variable (r r' : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
  (hr' : ∀ (h : H) (x : W), r' (h * x) = h * r' x)

/-- The extension of a crossed cocycle `c` of `H` in `A` to a crossed cocycle of `W` in the
coinduced group, for a map `r : W → H` with `r (h * x) = h * r x`. Its value at `w` is
`x ↦ (c (r x))⁻¹ * c (r (x * w))`. -/
def coinducedExtend (c : CrossedCocycle α) : CrossedCocycle (coinducedAction α) where
  toFun w := ⟨fun x ↦ (c (r x))⁻¹ * c (r (x * w)), fun h x ↦ by
    simp [mul_assoc, hr, c.apply_mul]⟩
  map_mul' w w' := by
    ext x
    simp [mul_assoc]

@[simp]
theorem coinducedExtend_apply_coe (c : CrossedCocycle α) (w x : W) :
    (c.coinducedExtend r hr w : W → A) x = (c (r x))⁻¹ * c (r (x * w)) :=
  (rfl)

/-- The extension is compatible with gauge along `TauCeti.coinducedLift`. -/
theorem coinducedExtend_smul (a : A) (c : CrossedCocycle α) :
    (a • c).coinducedExtend r hr = coinducedLift α r hr a • c.coinducedExtend r hr := by
  ext w x
  simp [mul_assoc]

/-- For a normalized choice of representatives, the extension of `c` restricts to `c`. -/
theorem shapiro_coinducedExtend (hr₁ : r 1 = 1) (c : CrossedCocycle α) :
    (c.coinducedExtend r hr).shapiro = c := by
  ext h
  have hh : r h = h := by simpa [hr₁] using hr h 1
  simp [hr₁, hh]

/-- The gauge `x ↦ (c (r' x))⁻¹ * c (r x)` from the extension of `c` for `r` to the extension of `c`
for `r'`. -/
def coinducedExtendGauge (c : CrossedCocycle α) : coinducedSubgroup α :=
  ⟨fun x ↦ (c (r' x))⁻¹ * c (r x), fun h x ↦ by simp [mul_assoc, hr, hr', c.apply_mul]⟩

@[simp]
theorem coinducedExtendGauge_apply_coe (c : CrossedCocycle α) (x : W) :
    (c.coinducedExtendGauge r r' hr hr' : W → A) x = (c (r' x))⁻¹ * c (r x) :=
  (rfl)

/-- The extensions for two choices of representatives are gauge equivalent. -/
@[simp]
theorem coinducedExtendGauge_smul (c : CrossedCocycle α) :
    c.coinducedExtendGauge r r' hr hr' • c.coinducedExtend r hr = c.coinducedExtend r' hr' := by
  ext w x
  simp [mul_assoc]

end Extend

end CrossedCocycle

end TauCeti
