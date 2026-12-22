/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic

/-!
# The tame part of a descent pair at the chosen places

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`) with chosen places `𝒞_O`, tame part
`(ψ_w)` and space `W` with basis indexed by `r`. The group `G_O = ∏_{w ∈ 𝒞_O} GL_r(k_w)`, with
`k_w` the residue field at `w`, is finite, and the scalar by which `g ∈ G_O` acts on the forms of
the pair, besides the right translation, is `∏_{w ∈ 𝒞_O} ψ_w(det g_w)`. This file shows that this
number is a root of unity.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.chosenTamePart`: the tame part `ψ_w` at a chosen place `w`.
* `TauCeti.ThetaLift.DescentPair.chosenDetChar`: the character `g ↦ ∏_{w ∈ 𝒞_O} ψ_w(det g_w)` of
  `G_O`.

## Main results

* `TauCeti.ThetaLift.DescentPair.isOfFinOrder_chosenDetChar`: `∏_{w ∈ 𝒞_O} ψ_w(det g_w)` is a root
  of unity, in `Circle`.
* `TauCeti.ThetaLift.DescentPair.isOfFinOrder_coe_chosenDetChar`: the same in `ℂ`.
* `TauCeti.ThetaLift.DescentPair.norm_map_chosenDetChar`: its image under any ring endomorphism of
  `ℂ` has absolute value `1`.

## Attribution

Adapted from `New.DescentPair.isOfFinOrder_prod_tamePart_det` in
`src/New/OneLift/TestedForms.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0).
-/

@[expose] public section

open IsDedekindDomain NumberField

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The residue field of `E` at a finite place `w`. -/
local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The tame part `ψ_w` of `μ` at a chosen place `w`. -/
def chosenTamePart (w : O.chosen) : (𝔽 w.val)ˣ →* Circle :=
  O.tamePart ⟨w.val, Finset.mem_disjUnion.mpr (.inl w.prop)⟩

/-- `ψ_w` at a chosen place is the tame part at `w` as a level place. -/
theorem chosenTamePart_def (w : O.chosen) :
    O.chosenTamePart w = O.tamePart ⟨w.val, Finset.mem_disjUnion.mpr (.inl w.prop)⟩ :=
  (rfl)

/-- The character `g ↦ ∏_{w ∈ 𝒞_O} ψ_w(det g_w)` of `G_O = ∏_{w ∈ 𝒞_O} GL_r(k_w)`. -/
noncomputable def chosenDetChar : ((w : O.chosen) → GL r (𝔽 w.val)) →* Circle where
  toFun g := ∏ w, O.chosenTamePart w (g w).det
  map_one' := by simp
  map_mul' g h := by simp [Finset.prod_mul_distrib]

/-- The value of `chosenDetChar` at `g` is `∏_{w ∈ 𝒞_O} ψ_w(det g_w)`. -/
@[simp]
theorem chosenDetChar_apply (g : (w : O.chosen) → GL r (𝔽 w.val)) :
    O.chosenDetChar g = ∏ w, O.chosenTamePart w (g w).det :=
  (rfl)

/-- For `g ∈ G_O`, the number `∏_{w ∈ 𝒞_O} ψ_w(det g_w)` is a root of unity: the residue fields
are finite, so every `ψ_w` takes values of finite order. -/
theorem isOfFinOrder_chosenDetChar (g : (w : O.chosen) → GL r (𝔽 w.val)) :
    IsOfFinOrder (O.chosenDetChar g) :=
  (CommMonoid.torsion Circle).prod_mem fun w _ ↦
    (O.chosenTamePart w).isOfFinOrder (isOfFinOrder_of_finite _)

/-- For `g ∈ G_O`, the complex number `∏_{w ∈ 𝒞_O} ψ_w(det g_w)` is a root of unity. -/
theorem isOfFinOrder_coe_chosenDetChar (g : (w : O.chosen) → GL r (𝔽 w.val)) :
    IsOfFinOrder (O.chosenDetChar g : ℂ) :=
  Circle.coeHom.isOfFinOrder (O.isOfFinOrder_chosenDetChar g)

/-- For `g ∈ G_O` and a ring endomorphism `σ` of `ℂ`, such as an automorphism, the number
`σ(∏_{w ∈ 𝒞_O} ψ_w(det g_w))` has absolute value `1`, being a root of unity. -/
theorem norm_map_chosenDetChar (σ : ℂ →+* ℂ) (g : (w : O.chosen) → GL r (𝔽 w.val)) :
    ‖σ (O.chosenDetChar g)‖ = 1 :=
  (σ.toMonoidHom.isOfFinOrder (O.isOfFinOrder_coe_chosenDetChar g)).norm_eq_one

end DescentPair

end TauCeti.ThetaLift
