/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The pseudo-Euclidean motion group `ISO(1,1)`

The Lorentz boost of rapidity `s` is the linear map
`Λ_s (x, y) = (x cosh s + y sinh s, x sinh s + y cosh s)` of the plane. It preserves the form
`[p, q] = p₁ q₁ - p₂ q₂`, and `Λ_{s + t} = Λ_s Λ_t`. The group `ISO(1,1) = ℝ² ⋊ SO₀(1,1)` consists
of the pairs `(a, s)` of a translation and a rapidity, with the law
`(a, s) (b, t) = (a + Λ_s b, s + t)` and the topology of `ℝ² × ℝ`.

## Main definitions

* `TauCeti.lorentzBoost s`: the boost `Λ_s` of the plane.
* `TauCeti.ISO11`: the group `ISO(1,1)`, a topological group.
* `TauCeti.ISO11.coordsHomeomorph`: the coordinates `ISO(1,1) ≃ₜ ℝ² × ℝ`.
* `TauCeti.ISO11.rapidityHom`: the projection `(a, s) ↦ s` as a homomorphism.

## Main results

* `TauCeti.lorentzBoost_add`: boosts of added rapidities compose.
* `TauCeti.lorentzBoost_fst_mul_fst_sub_snd_mul_snd`: boosts preserve the form `[p, q]`.
* `TauCeti.lorentzBoost_cosh_sinh`: `Λ_s` moves the point `(cosh θ, sinh θ)` of the hyperbola to
  `(cosh (θ + s), sinh (θ + s))`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §§4.2.1–4.2.3, pp. 171–175.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie Groups and Special Functions*, §2.9,
  pp. 166–167.

The definitions of `lorentzBoost` and `ISO11` are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/MotionGroups/Basic/Group.lean`.
-/

public section

noncomputable section

namespace TauCeti

/-! ### Lorentz boosts of the plane -/

/-- The Lorentz boost `Λ_s (x, y) = (x cosh s + y sinh s, x sinh s + y cosh s)` of rapidity `s`. -/
def lorentzBoost (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cosh s + p.2 * Real.sinh s, p.1 * Real.sinh s + p.2 * Real.cosh s)

/-- The coordinates of a boosted vector. -/
theorem lorentzBoost_def (s : ℝ) (p : ℝ × ℝ) :
    lorentzBoost s p =
      (p.1 * Real.cosh s + p.2 * Real.sinh s, p.1 * Real.sinh s + p.2 * Real.cosh s) := (rfl)

/-- The boost of rapidity zero is the identity. -/
@[simp]
theorem lorentzBoost_zero (p : ℝ × ℝ) : lorentzBoost 0 p = p := by
  simp [lorentzBoost_def]

/-- Boosts of added rapidities act by composition. -/
theorem lorentzBoost_add (s t : ℝ) (p : ℝ × ℝ) :
    lorentzBoost (s + t) p = lorentzBoost s (lorentzBoost t p) := by
  simp only [lorentzBoost_def, Real.cosh_add, Real.sinh_add, Prod.mk.injEq]
  constructor <;> ring

/-- A boost fixes the origin. -/
@[simp]
theorem lorentzBoost_apply_zero (s : ℝ) : lorentzBoost s 0 = 0 := by
  simp [lorentzBoost_def]

/-- A boost is additive in the vector. -/
theorem lorentzBoost_apply_add (s : ℝ) (p q : ℝ × ℝ) :
    lorentzBoost s (p + q) = lorentzBoost s p + lorentzBoost s q := by
  simp only [lorentzBoost_def, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

/-- Boosts preserve the form `[p, q] = p₁ q₁ - p₂ q₂`. -/
theorem lorentzBoost_fst_mul_fst_sub_snd_mul_snd (s : ℝ) (p q : ℝ × ℝ) :
    (lorentzBoost s p).1 * (lorentzBoost s q).1 - (lorentzBoost s p).2 * (lorentzBoost s q).2 =
      p.1 * q.1 - p.2 * q.2 := by
  simp only [lorentzBoost_def]
  linear_combination (p.1 * q.1 - p.2 * q.2) * Real.cosh_sq_sub_sinh_sq s

/-- The boost of rapidity `s` moves the point of parameter `θ` on the hyperbola to the point of
parameter `θ + s`. -/
theorem lorentzBoost_cosh_sinh (s θ : ℝ) :
    lorentzBoost s (Real.cosh θ, Real.sinh θ) = (Real.cosh (θ + s), Real.sinh (θ + s)) := by
  simp only [lorentzBoost_def, Real.cosh_add, Real.sinh_add, Prod.mk.injEq, true_and]
  ring

/-- The boosted vector depends continuously on the rapidity and the vector together. -/
@[fun_prop]
theorem _root_.Continuous.lorentzBoost {X : Type*} [TopologicalSpace X] {s : X → ℝ}
    {p : X → ℝ × ℝ} (hs : Continuous s) (hp : Continuous p) :
    Continuous fun x ↦ lorentzBoost (s x) (p x) := by
  simp only [lorentzBoost_def]
  fun_prop

/-! ### The group `ISO(1,1)` -/

/-- The pseudo-Euclidean motion group `ISO(1,1) = ℝ² ⋊ SO₀(1,1)`: pairs `(a, s)` of a translation
and a rapidity, with `(a, s) (b, t) = (a + Λ_s b, s + t)`. -/
@[ext]
structure ISO11 where
  /-- The translation. -/
  a : ℝ × ℝ
  /-- The rapidity of the boost. -/
  s : ℝ

namespace ISO11

instance : Mul ISO11 := ⟨fun g h ↦ ⟨g.a + lorentzBoost g.s h.a, g.s + h.s⟩⟩

instance : One ISO11 := ⟨⟨0, 0⟩⟩

instance : Inv ISO11 := ⟨fun g ↦ ⟨-lorentzBoost (-g.s) g.a, -g.s⟩⟩

/-- The translation of a product. -/
@[simp] theorem mul_a (g h : ISO11) : (g * h).a = g.a + lorentzBoost g.s h.a := (rfl)

/-- The rapidity of a product. -/
@[simp] theorem mul_s (g h : ISO11) : (g * h).s = g.s + h.s := (rfl)

/-- The translation of the identity. -/
@[simp] theorem one_a : (1 : ISO11).a = 0 := (rfl)

/-- The rapidity of the identity. -/
@[simp] theorem one_s : (1 : ISO11).s = 0 := (rfl)

/-- The translation of an inverse. -/
@[simp] theorem inv_a (g : ISO11) : g⁻¹.a = -lorentzBoost (-g.s) g.a := (rfl)

/-- The rapidity of an inverse. -/
@[simp] theorem inv_s (g : ISO11) : g⁻¹.s = -g.s := (rfl)

instance : Group ISO11 where
  mul_assoc g h l := by
    ext1
    · simp only [mul_a, mul_s, lorentzBoost_add, lorentzBoost_apply_add, add_assoc]
    · simp only [mul_s, add_assoc]
  one_mul g := by ext1 <;> simp
  mul_one g := by ext1 <;> simp
  inv_mul_cancel g := by ext1 <;> simp

/-- Every motion is a boost followed by a translation. -/
theorem mk_zero_mul_zero_mk (a : ℝ × ℝ) (s : ℝ) : (⟨a, 0⟩ * ⟨0, s⟩ : ISO11) = ⟨a, s⟩ := by
  ext1 <;> simp

/-- The projection of a motion to its rapidity, as a homomorphism. -/
def rapidityHom : ISO11 →* Multiplicative ℝ where
  toFun g := .ofAdd g.s
  map_one' := by rw [one_s, ofAdd_zero]
  map_mul' g h := by rw [mul_s, ofAdd_add]

/-- The value of `rapidityHom` at a motion. -/
@[simp]
theorem rapidityHom_apply (g : ISO11) : rapidityHom g = .ofAdd g.s := (rfl)

/-- The topology of the coordinates `(a, s)` in `ℝ² × ℝ`. -/
instance : TopologicalSpace ISO11 := .induced (fun g ↦ (g.a, g.s)) inferInstance

/-- The coordinates `(a, s)` identify `ISO(1,1)` with `ℝ² × ℝ` as a topological space. -/
def coordsHomeomorph : ISO11 ≃ₜ (ℝ × ℝ) × ℝ :=
  Equiv.toHomeomorphOfIsInducing
    { toFun g := (g.a, g.s)
      invFun p := ⟨p.1, p.2⟩ } ⟨rfl⟩

/-- The coordinates of a motion. -/
@[simp]
theorem coordsHomeomorph_apply (g : ISO11) : coordsHomeomorph g = (g.a, g.s) := (rfl)

/-- The motion with given coordinates. -/
@[simp]
theorem coordsHomeomorph_symm_apply (p : (ℝ × ℝ) × ℝ) : coordsHomeomorph.symm p = ⟨p.1, p.2⟩ :=
  (rfl)

/-- The translation depends continuously on the motion. -/
@[fun_prop]
theorem continuous_a : Continuous a := coordsHomeomorph.continuous.fst

/-- The rapidity depends continuously on the motion. -/
@[fun_prop]
theorem continuous_s : Continuous s := coordsHomeomorph.continuous.snd

/-- A family of motions is continuous exactly when both coordinates are continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → ISO11} :
    Continuous f ↔ Continuous (fun x ↦ (f x).a) ∧ Continuous fun x ↦ (f x).s := by
  rw [← coordsHomeomorph.comp_continuous_iff]
  exact continuous_prodMk

instance : SecondCountableTopology ISO11 := coordsHomeomorph.secondCountableTopology

instance : IsTopologicalGroup ISO11 where
  continuous_mul := by
    simp only [continuous_iff, mul_a, mul_s]
    constructor <;> fun_prop
  continuous_inv := by
    simp only [continuous_iff, inv_a, inv_s]
    constructor <;> fun_prop

end ISO11

end TauCeti
