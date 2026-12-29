/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Boost
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.TransferInstance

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
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie Groups and Special Functions*, in
  A. A. Kirillov (ed.), *Representation Theory and Noncommutative Harmonic Analysis II*,
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, Part II, Ch. 1, §2.9, pp. 166–167.

The definitions of `lorentzBoost` and `ISO11` are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), `SFVK/MotionGroups/Basic/Group.lean`.
-/

public section

noncomputable section

namespace TauCeti

open Matrix RealHyperbolic

/-! ### Lorentz boosts of the plane -/

/-- The Lorentz boost `Λ_s (x, y) = (x cosh s + y sinh s, x sinh s + y cosh s)` of rapidity `s`. -/
def lorentzBoost (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  LinearEquiv.finTwoArrow ℝ ℝ (boostMatrix 0 s *ᵥ (LinearEquiv.finTwoArrow ℝ ℝ).symm p)

/-- The coordinates of a boosted vector. -/
theorem lorentzBoost_def (s : ℝ) (p : ℝ × ℝ) :
    lorentzBoost s p =
      (p.1 * Real.cosh s + p.2 * Real.sinh s, p.1 * Real.sinh s + p.2 * Real.cosh s) := by
  simp [lorentzBoost, boostMatrix_mulVec, mul_comm]

/-- The boost of rapidity zero is the identity. -/
@[simp]
theorem lorentzBoost_zero (p : ℝ × ℝ) : lorentzBoost 0 p = p := by
  simp [lorentzBoost]

/-- Boosts of added rapidities act by composition. -/
theorem lorentzBoost_add (s t : ℝ) (p : ℝ × ℝ) :
    lorentzBoost (s + t) p = lorentzBoost s (lorentzBoost t p) := by
  simp only [lorentzBoost, boostMatrix_add, mulVec_mulVec, LinearEquiv.symm_apply_apply]

/-- A boost fixes the origin. -/
@[simp]
theorem lorentzBoost_apply_zero (s : ℝ) : lorentzBoost s 0 = 0 := by
  simp only [lorentzBoost, map_zero, mulVec_zero]

/-- A boost is additive in the vector. -/
@[simp]
theorem lorentzBoost_apply_add (s : ℝ) (p q : ℝ × ℝ) :
    lorentzBoost s (p + q) = lorentzBoost s p + lorentzBoost s q := by
  simp only [lorentzBoost, map_add, mulVec_add]

/-- A boost commutes with negation. -/
@[simp]
theorem lorentzBoost_apply_neg (s : ℝ) (p : ℝ × ℝ) :
    lorentzBoost s (-p) = -lorentzBoost s p := by
  simp only [lorentzBoost, map_neg, mulVec_neg]

/-- A boost preserves differences of vectors. -/
@[simp]
theorem lorentzBoost_apply_sub (s : ℝ) (p q : ℝ × ℝ) :
    lorentzBoost s (p - q) = lorentzBoost s p - lorentzBoost s q := by
  simp only [lorentzBoost, map_sub, mulVec_sub]

/-- A boost commutes with real scalar multiplication. -/
@[simp]
theorem lorentzBoost_apply_smul (s r : ℝ) (p : ℝ × ℝ) :
    lorentzBoost s (r • p) = r • lorentzBoost s p := by
  simp only [lorentzBoost, map_smul, mulVec_smul]

/-- The boost of rapidity `-s` undoes the boost of rapidity `s`. -/
@[simp]
theorem lorentzBoost_neg_apply_apply (s : ℝ) (p : ℝ × ℝ) :
    lorentzBoost (-s) (lorentzBoost s p) = p := by
  rw [← lorentzBoost_add, neg_add_cancel, lorentzBoost_zero]

/-- The boost of rapidity `s` undoes the boost of rapidity `-s`. -/
@[simp]
theorem lorentzBoost_apply_neg_apply (s : ℝ) (p : ℝ × ℝ) :
    lorentzBoost s (lorentzBoost (-s) p) = p := by
  rw [← lorentzBoost_add, add_neg_cancel, lorentzBoost_zero]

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
  rw [lorentzBoost_def, Real.cosh_add, Real.sinh_add]
  ext <;> ring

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

/-- The boost action on the translation group. -/
private def boostHom : Multiplicative ℝ →* MulAut (Multiplicative (ℝ × ℝ)) where
  toFun s := AddEquiv.toMultiplicative
    { toFun := lorentzBoost s.toAdd
      invFun := lorentzBoost (-s.toAdd)
      left_inv := lorentzBoost_neg_apply_apply _
      right_inv := lorentzBoost_apply_neg_apply _
      map_add' := lorentzBoost_apply_add _ }
  map_one' := MulEquiv.ext fun p ↦ congrArg Multiplicative.ofAdd (lorentzBoost_zero p.toAdd)
  map_mul' s t := MulEquiv.ext fun p ↦
    congrArg Multiplicative.ofAdd (lorentzBoost_add s.toAdd t.toAdd p.toAdd)

/-- The coordinate identification with the semidirect product of translations and boosts. -/
private def equivSemidirect : ISO11 ≃ Multiplicative (ℝ × ℝ) ⋊[boostHom] Multiplicative ℝ where
  toFun g := ⟨.ofAdd g.a, .ofAdd g.s⟩
  invFun g := ⟨g.left.toAdd, g.right.toAdd⟩

@[no_expose] instance : Group ISO11 := equivSemidirect.group

/-- The translation of a product. -/
@[simp] theorem mul_a (g h : ISO11) : (g * h).a = g.a + lorentzBoost g.s h.a := (rfl)

/-- The rapidity of a product. -/
@[simp] theorem mul_s (g h : ISO11) : (g * h).s = g.s + h.s := (rfl)

/-- The translation of the identity. -/
@[simp] theorem one_a : (1 : ISO11).a = 0 := (rfl)

/-- The rapidity of the identity. -/
@[simp] theorem one_s : (1 : ISO11).s = 0 := (rfl)

/-- The rapidity of an inverse. -/
@[simp] theorem inv_s (g : ISO11) : g⁻¹.s = -g.s := (rfl)

/-- The translation of an inverse. -/
@[simp] theorem inv_a (g : ISO11) : g⁻¹.a = -lorentzBoost (-g.s) g.a := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [mul_a, inv_s, one_a] using congrArg ISO11.a (inv_mul_cancel g)

/-- Every motion is a boost followed by a translation. -/
@[simp]
theorem mk_zero_mul_zero_mk (a : ℝ × ℝ) (s : ℝ) : (⟨a, 0⟩ * ⟨0, s⟩ : ISO11) = ⟨a, s⟩ := by
  ext <;> simp

/-- The projection of a motion to its rapidity, as a homomorphism. -/
def rapidityHom : ISO11 →* Multiplicative ℝ :=
  SemidirectProduct.rightHom.comp equivSemidirect.mulEquiv.toMonoidHom

/-- The value of `rapidityHom` at a motion. -/
@[simp]
theorem rapidityHom_apply (g : ISO11) : rapidityHom g = .ofAdd g.s := (rfl)

/-- The topology of the coordinates `(a, s)` in `ℝ² × ℝ`. -/
instance : TopologicalSpace ISO11 := .induced (fun g ↦ (g.a, g.s)) inferInstance

/-- The coordinates `(a, s)` identify `ISO(1,1)` with `ℝ² × ℝ` as a topological space. -/
def coordsHomeomorph : ISO11 ≃ₜ (ℝ × ℝ) × ℝ :=
  Equiv.toHomeomorphOfIsInducing
    { toFun g := (g.a, g.s)
      invFun p := ⟨p.1, p.2⟩
      left_inv _ := rfl
      right_inv _ := rfl } ⟨rfl⟩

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

instance : T2Space ISO11 := coordsHomeomorph.symm.t2Space

instance : LocallyCompactSpace ISO11 := coordsHomeomorph.isOpenEmbedding.locallyCompactSpace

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
