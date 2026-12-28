/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.GroupTheory.GroupAction.Coinduced

/-!
# Crossed cocycles with values in a coinduced group

Let `H` be a subgroup of a group `W`, and let `H` act on a group `A`, not necessarily commutative,
through `α : H →* MulAut A`. The coinduced group `MonoidHom.coindSubgroup α` consists of the
maps `b : W → A` with `b (h * x) = α h (b x)` for `h ∈ H`, and `W` acts on it by right translation.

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

* `TauCeti.CrossedCocycle.shapiro`: restriction to `H` followed by evaluation at `1`.
* `TauCeti.CrossedCocycle.coindExtend`: the extension of a crossed cocycle of `H` to `W`.
* `TauCeti.CrossedCocycle.coindExtendGauge`: the gauge between the extensions for two choices of
  representatives.

## Main results

* `TauCeti.CrossedCocycle.existsUnique_apply_one_eq_and_smul_eq_of_smul_shapiro_eq`: a gauge
  between the images of two crossed cocycles lifts to a unique gauge between them.
* `TauCeti.CrossedCocycle.coind_coe_eq_of_smul_eq`: a gauge in the coinduced group is determined
  by its value at `1`.
* `TauCeti.CrossedCocycle.shapiro_coindExtend_eq_smul`: the image of the extension of `c` under
  the Shapiro map is `(c (r 1))⁻¹ • c`, which is `c` when `r 1 = 1`.
* `TauCeti.CrossedCocycle.coindExtend_smul`: the extension is compatible with gauge along
  `MonoidHom.coindSection`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition IX.6.3.
-/

public section

namespace TauCeti

variable {W A : Type*} [Group W] [Group A] {H : Subgroup W} {α : H →* MulAut A}

namespace CrossedCocycle

/-! ### Restriction and evaluation -/

/-- The **Shapiro map** on crossed cocycles: restriction to the subgroup `H`, followed by
evaluation at `1`. -/
def shapiro (c : CrossedCocycle α.coindAction) : CrossedCocycle α :=
  (c.comap H.subtype).map α.coindEval fun h b ↦ by
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, MonoidHom.coindEval_coindAction]

/-- The Shapiro map is restriction along the inclusion of `H`, followed by the change of
coefficients along evaluation at `1`. -/
theorem shapiro_eq_map_comap (c : CrossedCocycle α.coindAction) :
    c.shapiro = (c.comap H.subtype).map α.coindEval fun h b ↦ by
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply, MonoidHom.coindEval_coindAction] :=
  (rfl)

@[simp]
theorem shapiro_apply (c : CrossedCocycle α.coindAction) (h : H) :
    c.shapiro h = (c h : W → A) 1 := by
  simp [shapiro_eq_map_comap]

/-- The Shapiro map sends the trivial crossed cocycle to the trivial crossed cocycle. -/
@[simp]
theorem shapiro_one : (1 : CrossedCocycle α.coindAction).shapiro = 1 := by
  ext h
  simp

/-- The Shapiro map is compatible with gauge along evaluation at `1`. -/
@[simp]
theorem shapiro_smul (b : α.coindSubgroup) (c : CrossedCocycle α.coindAction) :
    (b • c).shapiro = (b : W → A) 1 • c.shapiro :=
  ext fun h ↦ by simp

/-- The value of a crossed cocycle in the coinduced group at `w * w'`, evaluated at a point. -/
theorem coind_apply_mul_coe (c : CrossedCocycle α.coindAction) (w w' x : W) :
    (c (w * w') : W → A) x = (c w : W → A) x * (c w' : W → A) (x * w) := by
  simp [c.apply_mul]

/-- A crossed cocycle in the coinduced group is determined by the evaluations of its values
at `1`. -/
theorem coind_coe_apply_eq_inv_mul (c : CrossedCocycle α.coindAction) (w x : W) :
    (c w : W → A) x = ((c x : W → A) 1)⁻¹ * (c (x * w) : W → A) 1 := by
  simp [coind_apply_mul_coe c x w 1]

/-- The evaluation at `1` of a crossed cocycle in the coinduced group on a right coset of `H`. -/
theorem coind_apply_subgroup_mul_coe_one (c : CrossedCocycle α.coindAction) (h : H)
    (x : W) :
    (c (h * x) : W → A) 1 = c.shapiro h * α h ((c x : W → A) 1) := by
  simp [coind_apply_mul_coe]

/-- A gauge between two crossed cocycles in the coinduced group is determined by its value
at `1`. -/
theorem coind_coe_eq_of_smul_eq {b : α.coindSubgroup}
    {c c' : CrossedCocycle α.coindAction} (h : b • c = c') (x : W) :
    (b : W → A) x = ((c' x : W → A) 1)⁻¹ * (b : W → A) 1 * (c x : W → A) 1 := by
  subst h
  simp [mul_assoc]

/-- **Gauges lift uniquely along the Shapiro map.** If `a` is a gauge from the image of `c` to the
image of `c'`, then exactly one gauge from `c` to `c'` has the value `a` at `1`. -/
theorem existsUnique_apply_one_eq_and_smul_eq_of_smul_shapiro_eq
    {c c' : CrossedCocycle α.coindAction}
    {a : A} (h : a • c.shapiro = c'.shapiro) :
    ∃! b : α.coindSubgroup, (b : W → A) 1 = a ∧ b • c = c' := by
  have key (g : H) : α g a = (c'.shapiro g)⁻¹ * a * c.shapiro g := by
    rw [← h, smul_apply]
    simp [mul_assoc]
  refine ⟨⟨fun x ↦ ((c' x : W → A) 1)⁻¹ * a * (c x : W → A) 1,
    MonoidHom.mem_coindSubgroup.2 fun g x ↦ ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [coind_apply_subgroup_mul_coe_one, _root_.map_mul, _root_.map_inv, key]
    simp [mul_assoc]
  · simp
  · ext w x
    simp only [smul_apply, Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply,
      MonoidHom.coindAction_apply_coe]
    rw [coind_coe_apply_eq_inv_mul c w x, coind_coe_apply_eq_inv_mul c' w x]
    simp [mul_assoc]
  · rintro b ⟨rfl, hb⟩
    ext x
    exact coind_coe_eq_of_smul_eq hb x

/-! ### Extension from the subgroup -/

section Extend

variable (r r' r'' : W → H) (hr : ∀ (h : H) (x : W), r (h * x) = h * r x)
  (hr' : ∀ (h : H) (x : W), r' (h * x) = h * r' x)
  (hr'' : ∀ (h : H) (x : W), r'' (h * x) = h * r'' x)

/-- The extension of a crossed cocycle `c` of `H` in `A` to a crossed cocycle of `W` in the
coinduced group, for a map `r : W → H` with `r (h * x) = h * r x`. Its value at `w` is
`x ↦ (c (r x))⁻¹ * c (r (x * w))`. -/
def coindExtend (c : CrossedCocycle α) : CrossedCocycle α.coindAction where
  toFun w := ⟨fun x ↦ (c (r x))⁻¹ * c (r (x * w)), MonoidHom.mem_coindSubgroup.2 fun h x ↦ by
    simp [mul_assoc, hr, c.apply_mul]⟩
  map_mul' w w' := by
    ext x
    simp [mul_assoc]

@[simp]
theorem coindExtend_apply_coe (c : CrossedCocycle α) (w x : W) :
    (c.coindExtend r hr w : W → A) x = (c (r x))⁻¹ * c (r (x * w)) :=
  (rfl)

/-- The extension of the trivial crossed cocycle is trivial. -/
@[simp]
theorem coindExtend_one : (1 : CrossedCocycle α).coindExtend r hr = 1 := by
  ext w x
  simp

/-- The extension is compatible with gauge along `MonoidHom.coindSection`. -/
@[simp]
theorem coindExtend_smul (a : A) (c : CrossedCocycle α) :
    (a • c).coindExtend r hr = α.coindSection r hr a • c.coindExtend r hr := by
  ext w x
  simp [mul_assoc]

/-- The image of the extension of `c` under the Shapiro map differs from `c` by the gauge
`(c (r 1))⁻¹`. In particular, it is `c` when `r 1 = 1`. -/
@[simp]
theorem shapiro_coindExtend_eq_smul (c : CrossedCocycle α) :
    (c.coindExtend r hr).shapiro = (c (r 1))⁻¹ • c := by
  ext h
  have hh : r h = h * r 1 := by simpa using hr h 1
  simp [hh, c.apply_mul, mul_assoc]

/-- The gauge `x ↦ (c (r' x))⁻¹ * c (r x)` from the extension of `c` for `r` to the extension of `c`
for `r'`. -/
def coindExtendGauge (c : CrossedCocycle α) : α.coindSubgroup :=
  ⟨fun x ↦ (c (r' x))⁻¹ * c (r x), MonoidHom.mem_coindSubgroup.2 fun h x ↦ by
    simp [mul_assoc, hr, hr', c.apply_mul]⟩

@[simp]
theorem coindExtendGauge_apply_coe (c : CrossedCocycle α) (x : W) :
    (c.coindExtendGauge r r' hr hr' : W → A) x = (c (r' x))⁻¹ * c (r x) :=
  (rfl)

/-- The gauge between the extensions of the trivial crossed cocycle is `1`. -/
@[simp]
theorem coindExtendGauge_one :
    (1 : CrossedCocycle α).coindExtendGauge r r' hr hr' = 1 := by
  ext x
  simp

/-- The extensions for two choices of representatives are gauge equivalent. -/
@[simp]
theorem coindExtendGauge_smul_coindExtend (c : CrossedCocycle α) :
    c.coindExtendGauge r r' hr hr' • c.coindExtend r hr = c.coindExtend r' hr' := by
  ext w x
  simp [mul_assoc]

/-- The gauge between the extension of `c` for `r` and itself is `1`. -/
@[simp]
theorem coindExtendGauge_self (c : CrossedCocycle α) :
    c.coindExtendGauge r r hr hr = 1 := by
  ext x
  simp

/-- The gauges between the extensions of `c` for three choices of representatives compose. -/
@[simp]
theorem coindExtendGauge_mul_coindExtendGauge (c : CrossedCocycle α) :
    c.coindExtendGauge r' r'' hr' hr'' * c.coindExtendGauge r r' hr hr' =
      c.coindExtendGauge r r'' hr hr'' := by
  ext x
  simp [mul_assoc]

/-- The inverse of the gauge between two extensions of `c` is the gauge in the other direction. -/
@[simp]
theorem coindExtendGauge_inv (c : CrossedCocycle α) :
    (c.coindExtendGauge r r' hr hr')⁻¹ = c.coindExtendGauge r' r hr' hr := by
  ext x
  simp

/-- The gauges between the extensions for two choices of representatives are compatible with gauge
of the crossed cocycle along `MonoidHom.coindSection`. -/
theorem coindExtendGauge_smul_mul_coindSection (a : A) (c : CrossedCocycle α) :
    (a • c).coindExtendGauge r r' hr hr' * α.coindSection r hr a =
      α.coindSection r' hr' a * c.coindExtendGauge r r' hr hr' := by
  ext x
  simp [mul_assoc]

end Extend

end CrossedCocycle

end TauCeti
