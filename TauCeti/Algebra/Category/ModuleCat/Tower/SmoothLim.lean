/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Ring

/-!
# The completion of a ring acting on limits of smooth modules

Let `A` be a ring, which need not be commutative, `J₀ ⊇ J₁ ⊇ J₂ ⊇ ⋯` a decreasing family of left
ideals of `A`, and `Â = lim A ⧸ Jₙ` its completion. A point of `Â` acts on every `A`-module which
is smooth for `J` (`TauCeti.ModuleTower.limSmul`). This file extends this action to the limit of a
tower `M₀ ← M₁ ← M₂ ← ⋯` of `A`-modules each of which is smooth, coordinatewise:

`(x • m)ₖ = x • mₖ`

(`TauCeti.ModuleTower.limSmulLim`). The limit itself need not be smooth: a point of the limit can
have coordinates which no single `Jₙ` kills. The coordinatewise action is compatible with the
transitions, because the action on smooth modules commutes with `A`-linear maps. It extends the
action of `A`, it is biadditive, and under the right-shift estimate `∀ b n, ∃ m, Jₘ b ⊆ Jₙ` the
action of a product is the composite of the actions. So the limit is a module over the ring `Â` of
`TauCeti.ModuleTower.limRing` (`TauCeti.ModuleTower.limModuleLim`).

The main example is the completion `lim A ⧸ J'ₖ` of `A` along a second decreasing family of left
ideals `J'ₖ` which is coarser in the sense that `∀ b k, ∃ m, Jₘ b ⊆ J'ₖ`. Then every quotient
`A ⧸ J'ₖ` is smooth for `J` (`TauCeti.ModuleTower.smoothModules_quotients_obj_of_forall_mul_mem`),
so `Â` acts on `lim A ⧸ J'ₖ`. For `J' = J` this action is the multiplication of `Â`.

## Main definitions

* `TauCeti.ModuleTower.limSmulLim`: the coordinatewise action of `Â` on the limit of a tower of
  smooth modules.
* `TauCeti.ModuleTower.limModuleLim`: the resulting module structure over the ring `Â`.

## Main results

* `TauCeti.ModuleTower.limπ_limSmulLim`: the coordinates of the action.
* `TauCeti.ModuleTower.limSmulLim_toLimQuotients`: the action extends the action of `A`.
* `TauCeti.ModuleTower.limSmulLim_limMul`: the action of a product is the composite of the actions.
* `TauCeti.ModuleTower.smoothModules_quotients_obj_of_forall_mul_mem`: the quotients along a
  coarser family of left ideals are smooth.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §2.1.2 and §8.1.4, for completions of
  enveloping algebras along left ideals and their actions.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

open CategoryTheory Opposite

universe u w

variable {A : Type u} [Ring A] {J : ℕ → Submodule A A} {hJ : Antitone J}

/-! ### Quotients along a coarser family of left ideals -/

/-- **Quotients along a coarser family are smooth.** If `J'` is a decreasing family of left ideals
such that for every `b ∈ A` and every `k` some `Jₘ b` lies in `J'ₖ`, then every quotient `A ⧸ J'ₖ`
is smooth for `J`. For `J' = J` this is `TauCeti.ModuleTower.smoothModules_quotients_obj`. -/
theorem smoothModules_quotients_obj_of_forall_mul_mem {J' : ℕ → Submodule A A} (hJ' : Antitone J')
    (hJJ' : ∀ (b : A) (k : ℕ), ∃ m, ∀ c ∈ J m, c * b ∈ J' k) (k : ℕ) :
    smoothModules J ((quotients J' hJ').obj (op k)) := by
  refine smoothModules_iff.2 fun q ↦ ?_
  obtain ⟨b, rfl⟩ := quotientsπ_surjective J' hJ' k q
  obtain ⟨m, hm⟩ := hJJ' b k
  exact ⟨m, fun c hc ↦ by rw [← map_smul, smul_eq_mul, quotientsπ_eq_zero_iff]; exact hm c hc⟩

/-! ### The coordinatewise action -/

variable (F : ModuleTower.{w} A) (hF : ∀ k, smoothModules J (F.obj (op k)))

/-- **The action of the completion `lim A ⧸ Jₙ` on the limit of a tower of smooth modules**,
coordinatewise: the `k`-th coordinate of `x • m` is `x • mₖ`, for the action
`TauCeti.ModuleTower.limSmul` of the completion on the smooth module `Mₖ`. -/
def limSmulLim (x : (quotients J hJ).lim) (m : F.lim) : F.lim :=
  ⟨fun k ↦ limSmul (hF k) x (F.limπ k m), F.mem_lim.2 fun k ↦ by
    rw [map_limSmul _ (hF k), ← LinearMap.comp_apply, transition_comp_limπ]⟩

/-- The coordinates of the action: `(x • m)ₖ = x • mₖ`. -/
theorem limπ_limSmulLim (x : (quotients J hJ).lim) (m : F.lim) (k : ℕ) :
    F.limπ k (limSmulLim F hF x m) = limSmul (hF k) x (F.limπ k m) := by
  rw [limπ_apply, limSmulLim]

/-- **The action extends the action of `A`.** -/
@[simp]
theorem limSmulLim_toLimQuotients (a : A) (m : F.lim) :
    limSmulLim F hF (toLimQuotients J hJ a) m = a • m :=
  lim_ext _ fun k ↦ by rw [limπ_limSmulLim, limSmul_toLimQuotients, map_smul]

@[simp]
theorem limSmulLim_add (x : (quotients J hJ).lim) (m m' : F.lim) :
    limSmulLim F hF x (m + m') = limSmulLim F hF x m + limSmulLim F hF x m' :=
  lim_ext _ fun k ↦ by simp only [limπ_limSmulLim, map_add, limSmul_add]

@[simp]
theorem limSmulLim_zero (x : (quotients J hJ).lim) : limSmulLim F hF x 0 = 0 :=
  lim_ext _ fun k ↦ by rw [limπ_limSmulLim, map_zero, limSmul_zero]

@[simp]
theorem add_limSmulLim (x y : (quotients J hJ).lim) (m : F.lim) :
    limSmulLim F hF (x + y) m = limSmulLim F hF x m + limSmulLim F hF y m :=
  lim_ext _ fun k ↦ by simp only [limπ_limSmulLim, map_add, add_limSmul]

@[simp]
theorem zero_limSmulLim (m : F.lim) : limSmulLim F hF (0 : (quotients J hJ).lim) m = 0 :=
  lim_ext _ fun k ↦ by rw [limπ_limSmulLim, zero_limSmul, map_zero]

/-- **The action commutes with morphisms of towers** of smooth modules. -/
theorem limMap_limSmulLim {G : ModuleTower.{w} A} (hG : ∀ k, smoothModules J (G.obj (op k)))
    (f : F ⟶ G) (x : (quotients J hJ).lim) (m : F.lim) :
    limMap f (limSmulLim F hF x m) = limSmulLim G hG x (limMap f m) :=
  lim_ext _ fun k ↦ by
    have h (y : F.lim) : G.limπ k (limMap f y) = (f.app (op k)).hom (F.limπ k y) :=
      LinearMap.congr_fun (limπ_comp_limMap f k) y
    rw [h, limπ_limSmulLim, limπ_limSmulLim, h, map_limSmul (hF k) (hG k)]

section Mul

variable (hJr : ∀ (b : A) (n : ℕ), ∃ m, ∀ c ∈ J m, c * b ∈ J n)
include hJr

/-- **The action of a product is the composite of the actions**, for the multiplication
`TauCeti.ModuleTower.limMul` given by the right-shift estimate. -/
theorem limSmulLim_limMul (x y : (quotients J hJ).lim) (m : F.lim) :
    limSmulLim F hF (limMul hJr x y) m = limSmulLim F hF x (limSmulLim F hF y m) :=
  lim_ext _ fun k ↦ by simp only [limπ_limSmulLim, limSmul_limMul hJr]

/-- **The limit of a tower of smooth modules is a module over the completion** `lim A ⧸ Jₙ`, for
the ring structure `TauCeti.ModuleTower.limRing`, through the coordinatewise action
`TauCeti.ModuleTower.limSmulLim`. -/
abbrev limModuleLim :
    letI := limRing (hJ := hJ) hJr
    Module (quotients J hJ).lim F.lim :=
  letI := limRing (hJ := hJ) hJr
  { smul := limSmulLim F hF
    one_smul m := (limSmulLim_toLimQuotients F hF 1 m).trans (one_smul A m)
    mul_smul := limSmulLim_limMul F hF hJr
    smul_zero := limSmulLim_zero F hF
    smul_add := limSmulLim_add F hF
    add_smul := add_limSmulLim F hF
    zero_smul := zero_limSmulLim F hF }

/-- The action of the completion on the limit is `TauCeti.ModuleTower.limSmulLim`. -/
theorem limModuleLim_smul (x : (quotients J hJ).lim) (m : F.lim) :
    letI := limRing (hJ := hJ) hJr
    letI := limModuleLim F hF hJr
    x • m = limSmulLim F hF x m :=
  rfl

end Mul

end TauCeti.ModuleTower
