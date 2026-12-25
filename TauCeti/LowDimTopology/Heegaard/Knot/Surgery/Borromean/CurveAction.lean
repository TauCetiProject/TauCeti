/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import TauCeti.LowDimTopology.Heegaard.Knot.Surgery.Borromean.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two

/-!
# The action of the curves of the surface on the surgery cone of the Borromean knots

The knot complex of the Borromean knot `B_g ⊆ #²ᵍ (S¹ × S²)` is
`Λ^* H¹(Σ) ⊗ ℤ[U, U⁻¹]` for a surface `Σ` of genus `g`, and Ozsváth and Szabó compute the action of
`γ ∈ H₁(Σ) = H₁(#²ᵍ (S¹ × S²))` on it: it is `D_γ ω = ι_γ ω + U PD(γ) ∧ ω`, with `ι_γ` the
contraction. This file constructs the action of the curves of a symplectic basis on the completed
surgery mapping cone of `B_g` (`TauCeti.borromeanSurgeryConeMap`).

On the monomial basis `x_S`, for `S` a set of the basis elements `a_i`, `b_i` of `H¹(Σ)`, the curve
dual to a basis element `e` acts over `𝔽₂` by removing `e`, or by adding the symplectic partner `ē`
of `e` with a factor `U`:

`D_e x_S = [e ∈ S] x_{S ∖ e} + [ē ∉ S] U x_{S ∪ ē}`

(`TauCeti.borromeanCurveAction`, on the completed minus complex `𝔅_s`). The action preserves the
subcomplexes `A_s = C{max(i, j - s) ≤ 0}`. In terms of the generators `U ^ max(A(S) - s, 0) x_S` of
`A_s`, the factor of the first term is `U` if `s < A(S)` and `1` otherwise, and that of the second
term is `U` if `A(S) < s` and `1` otherwise (`TauCeti.borromeanSurgeryCurveAction`).

The vertical maps commute with these actions, and so do the horizontal maps, because the flip
`x_S ↦ U ^ (-A(S)) x_{S*}` does: `e ∈ S` if and only if `ē ∉ S*`. So every curve acts on the surgery
mapping cone by a chain map
(`TauCeti.borromeanSurgeryConeMap_comp_piMap_borromeanSurgeryCurveAction`). In characteristic two
the operators square to zero and commute with each other, on `𝔅_s` and on `𝔄_s`, so they generate
an action of the exterior algebra of `H₁(Σ; 𝔽₂)`.

As for the complexes themselves (see `TauCeti.borromeanSurgeryConeMap`), the model is valid only
over `𝔽₂`: the operators model the action for `R = 𝔽₂`, and are not claimed to model it over `ℤ`,
even up to sign.

## Main definitions

* `TauCeti.borromeanCurveAction R e`: the operator `D_e` on `𝔅_s`.
* `TauCeti.borromeanSurgeryCurveAction R s e`: the operator `D_e` on `𝔄_s`.

## Main results

* `TauCeti.borromeanVerticalMap_comp_borromeanSurgeryCurveAction` and
  `TauCeti.borromeanHorizontalMap_comp_borromeanSurgeryCurveAction`: `v_s` and `h_s` are
  equivariant.
* `TauCeti.borromeanSurgeryConeMap_comp_piMap_borromeanSurgeryCurveAction`: `𝔻` is equivariant.
* `TauCeti.borromeanCurveAction_comp_self`, `TauCeti.borromeanCurveAction_comp_comm` and
  `TauCeti.borromeanSurgeryCurveAction_comp_self`, `TauCeti.borromeanSurgeryCurveAction_comp_comm`:
  the operators square to zero and commute in characteristic two.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  58–116, [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), Section 9 (the action `D_γ`).
* P. Ozsváth and Z. Szabó, *Knot Floer homology and integer surgeries*, Algebr. Geom. Topol. **8**
  (2008), 101–153, [arXiv:math/0410300](https://arxiv.org/abs/math/0410300), Section 5.2 (the
  equivariance of the flip).
-/

public section

open PowerSeries

namespace TauCeti

variable (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The operators -/

omit [Fintype ι] in
/-- The action of the curve dual to the basis element `e` of `H¹(Σ)` on the completed minus complex
`𝔅_s` of `#²ᵍ (S¹ × S²)`: it sends `x_S` to `x_{S ∖ e}` if `e ∈ S`, plus `U x_{S ∪ ē}` if the
symplectic partner `ē = e.swap` is not in `S`. -/
noncomputable def borromeanCurveAction (e : ι ⊕ ι) :
    (Finset (ι ⊕ ι) → R⟦X⟧) →ₗ[R⟦X⟧] Finset (ι ⊕ ι) → R⟦X⟧ :=
  LinearMap.pi fun S =>
    (if e ∈ S then 0 else LinearMap.proj (R := R⟦X⟧) (φ := fun _ => R⟦X⟧) (insert e S)) +
    if e.swap ∈ S then
      (X : R⟦X⟧) • LinearMap.proj (R := R⟦X⟧) (φ := fun _ => R⟦X⟧) (S.erase e.swap)
    else 0

/-- The action of the curve dual to the basis element `e` of `H¹(Σ)` on the complex `𝔄_s` of the
Borromean knot. The coordinate at `S` is that of `S ∪ e`, times `U` if `s ≤ A(S)`, when `e ∉ S`,
plus that of `S ∖ ē`, times `U` if `A(S) ≤ s`, when `ē = e.swap ∈ S`. -/
noncomputable def borromeanSurgeryCurveAction (s : ℤ) (e : ι ⊕ ι) :
    (Finset (ι ⊕ ι) → R⟦X⟧) →ₗ[R⟦X⟧] Finset (ι ⊕ ι) → R⟦X⟧ :=
  LinearMap.pi fun S =>
    (if e ∈ S then 0 else
      (X : R⟦X⟧) ^ (if s ≤ borromeanAlexander S then 1 else 0) •
        LinearMap.proj (R := R⟦X⟧) (φ := fun _ => R⟦X⟧) (insert e S)) +
    if e.swap ∈ S then
      (X : R⟦X⟧) ^ (if borromeanAlexander S ≤ s then 1 else 0) •
        LinearMap.proj (R := R⟦X⟧) (φ := fun _ => R⟦X⟧) (S.erase e.swap)
    else 0

variable {R}

omit [Fintype ι] in
@[simp]
theorem borromeanCurveAction_apply (e : ι ⊕ ι) (a : Finset (ι ⊕ ι) → R⟦X⟧) (S : Finset (ι ⊕ ι)) :
    borromeanCurveAction R e a S =
      (if e ∈ S then 0 else a (insert e S)) +
        if e.swap ∈ S then X * a (S.erase e.swap) else 0 := by
  simp only [borromeanCurveAction, LinearMap.pi_apply, LinearMap.add_apply]
  split_ifs <;> simp

@[simp]
theorem borromeanSurgeryCurveAction_apply (s : ℤ) (e : ι ⊕ ι) (a : Finset (ι ⊕ ι) → R⟦X⟧)
    (S : Finset (ι ⊕ ι)) :
    borromeanSurgeryCurveAction R s e a S =
      (if e ∈ S then 0 else
        X ^ (if s ≤ borromeanAlexander S then 1 else 0) * a (insert e S)) +
      if e.swap ∈ S then
        X ^ (if borromeanAlexander S ≤ s then 1 else 0) * a (S.erase e.swap)
      else 0 := by
  simp only [borromeanSurgeryCurveAction, LinearMap.pi_apply, LinearMap.add_apply]
  split_ifs <;> simp

/-! ### Equivariance -/

/-- **The vertical maps commute with the action of the curves.** -/
theorem borromeanVerticalMap_comp_borromeanSurgeryCurveAction (s : ℤ) (e : ι ⊕ ι) :
    borromeanVerticalMap R s ∘ₗ borromeanSurgeryCurveAction R s e =
      borromeanCurveAction R e ∘ₗ borromeanVerticalMap R s := by
  refine LinearMap.ext fun a => funext fun S => ?_
  simp only [LinearMap.comp_apply, borromeanVerticalMap_apply, borromeanSurgeryCurveAction_apply,
    borromeanCurveAction_apply, mul_add]
  congr 1
  · split_ifs with he <;> first
      | (rw [borromeanAlexander_insert he, ← mul_assoc, ← pow_add]; congr 2; omega)
      | simp
  · split_ifs with he <;> first
      | (rw [borromeanAlexander_erase he, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_succ']
         congr 2; omega)
      | simp

/-- **The horizontal maps commute with the action of the curves**: the flip exchanges the removal
of `e` with the addition of its symplectic partner. -/
theorem borromeanHorizontalMap_comp_borromeanSurgeryCurveAction (s : ℤ) (e : ι ⊕ ι) :
    borromeanHorizontalMap R s ∘ₗ borromeanSurgeryCurveAction R s e =
      borromeanCurveAction R e ∘ₗ borromeanHorizontalMap R s := by
  refine LinearMap.ext fun a => funext fun S => ?_
  simp only [LinearMap.comp_apply, borromeanHorizontalMap_apply, borromeanSurgeryCurveAction_apply,
    borromeanCurveAction_apply, mul_add, mem_borromeanFlip, borromeanAlexander_borromeanFlip,
    Sum.swap_swap]
  rw [add_comm]
  congr 1
  · by_cases he : e ∈ S
    · simp [he]
    · simp only [he, not_false_eq_true, ite_true, ite_false]
      rw [borromeanAlexander_insert he, borromeanFlip_insert, ← mul_assoc, ← pow_add]
      congr 2
      split_ifs <;> omega
  · by_cases he : e.swap ∈ S
    · simp only [he, not_true_eq_false, ite_true, ite_false]
      rw [borromeanAlexander_erase he, borromeanFlip_erase, Sum.swap_swap, ← mul_assoc,
        ← mul_assoc, ← pow_add, ← pow_succ']
      congr 2
      split_ifs <;> omega
    · simp [he]

/-- **The curves of the surface act on the surgery mapping cone of the Borromean knot by chain
maps**: the map `𝔻` intertwines their actions on `∏_s 𝔄_s` and on `∏_s 𝔅_s`. -/
theorem borromeanSurgeryConeMap_comp_piMap_borromeanSurgeryCurveAction (n : ℤ) (e : ι ⊕ ι) :
    borromeanSurgeryConeMap R ι n ∘ₗ
        LinearMap.piMap (fun s : ℤ => borromeanSurgeryCurveAction R s e) =
      LinearMap.piMap (fun _ : ℤ => borromeanCurveAction R e) ∘ₗ
        borromeanSurgeryConeMap R ι n := by
  refine LinearMap.ext fun a => funext fun t => ?_
  have hv := LinearMap.congr_fun
    (borromeanVerticalMap_comp_borromeanSurgeryCurveAction (R := R) t e) (a t)
  have hh := LinearMap.congr_fun
    (borromeanHorizontalMap_comp_borromeanSurgeryCurveAction (R := R) (t - n) e) (a (t - n))
  simp only [LinearMap.comp_apply] at hv hh
  simp only [LinearMap.comp_apply, borromeanSurgeryConeMap_eq_add, LinearMap.coe_piMap,
    Pi.map_apply, map_add, hv, hh]

/-! ### The exterior algebra relations -/

/-- The vertical map intertwines the composite of two curve actions on `𝔄_s` with the composite
of the corresponding actions on `𝔅_s`. -/
private theorem borromeanVerticalMap_comp_borromeanSurgeryCurveAction_comp (s : ℤ)
    (e f : ι ⊕ ι) :
    borromeanVerticalMap R s ∘ₗ
        (borromeanSurgeryCurveAction R s e ∘ₗ borromeanSurgeryCurveAction R s f) =
      (borromeanCurveAction R e ∘ₗ borromeanCurveAction R f) ∘ₗ borromeanVerticalMap R s := by
  rw [← LinearMap.comp_assoc, borromeanVerticalMap_comp_borromeanSurgeryCurveAction,
    LinearMap.comp_assoc, borromeanVerticalMap_comp_borromeanSurgeryCurveAction,
    ← LinearMap.comp_assoc]

section CharTwo

variable [CharP R 2]

omit [Fintype ι] in
/-- In characteristic two the action of a curve on `𝔅_s` squares to zero. -/
theorem borromeanCurveAction_comp_self (e : ι ⊕ ι) :
    borromeanCurveAction R e ∘ₗ borromeanCurveAction R e = 0 := by
  have := charP_of_injective_ringHom (PowerSeries.C_injective (R := R)) 2
  have hne : e ≠ e.swap := by cases e <;> simp
  refine LinearMap.ext fun a => funext fun S => ?_
  simp only [LinearMap.comp_apply, borromeanCurveAction_apply, LinearMap.zero_apply, Pi.zero_apply]
  by_cases h1 : e ∈ S <;> by_cases h2 : e.swap ∈ S <;>
    simp [h1, h2, hne, hne.symm, Finset.erase_insert_of_ne, CharTwo.add_self_eq_zero]

omit [Fintype ι] in
/-- In characteristic two the actions of two curves on `𝔅_s` commute. -/
theorem borromeanCurveAction_comp_comm (e f : ι ⊕ ι) :
    borromeanCurveAction R e ∘ₗ borromeanCurveAction R f =
      borromeanCurveAction R f ∘ₗ borromeanCurveAction R e := by
  have := charP_of_injective_ringHom (PowerSeries.C_injective (R := R)) 2
  rcases eq_or_ne e f with rfl | hef
  · rfl
  have hef' : e.swap ≠ f.swap := (Equiv.sumComm ι ι).injective.ne hef
  have hne (x : ι ⊕ ι) : x ≠ x.swap := by cases x <;> simp
  refine LinearMap.ext fun a => funext fun S => ?_
  simp only [LinearMap.comp_apply, borromeanCurveAction_apply]
  rcases eq_or_ne f e.swap with rfl | hfe
  · by_cases h1 : e ∈ S <;> by_cases h2 : e.swap ∈ S <;>
      simp [h1, h2, hne e, (hne e).symm, CharTwo.add_self_eq_zero, add_comm,
        Finset.insert_comm e.swap e, Finset.erase_right_comm (a := e.swap)]
  · have hfe' : f.swap ≠ e := fun h => hfe (by rw [← h, Sum.swap_swap])
    by_cases h1 : e ∈ S <;> by_cases h2 : e.swap ∈ S <;> by_cases h3 : f ∈ S <;>
      by_cases h4 : f.swap ∈ S <;>
      simp [h1, h2, h3, h4, hef, hef.symm, hef', hef'.symm, hfe, hfe.symm, hfe', hfe'.symm,
        Finset.erase_insert_of_ne, Finset.insert_comm e f, Finset.erase_right_comm (a := e.swap),
        add_comm, add_left_comm, add_assoc, mul_add]

/-- In characteristic two the action of a curve on `𝔄_s` squares to zero. -/
theorem borromeanSurgeryCurveAction_comp_self (s : ℤ) (e : ι ⊕ ι) :
    borromeanSurgeryCurveAction R s e ∘ₗ borromeanSurgeryCurveAction R s e = 0 := by
  refine (LinearMap.cancel_left (borromeanVerticalMap_injective s)).1 ?_
  rw [borromeanVerticalMap_comp_borromeanSurgeryCurveAction_comp, borromeanCurveAction_comp_self,
    LinearMap.zero_comp, LinearMap.comp_zero]

/-- In characteristic two the actions of two curves on `𝔄_s` commute. -/
theorem borromeanSurgeryCurveAction_comp_comm (s : ℤ) (e f : ι ⊕ ι) :
    borromeanSurgeryCurveAction R s e ∘ₗ borromeanSurgeryCurveAction R s f =
      borromeanSurgeryCurveAction R s f ∘ₗ borromeanSurgeryCurveAction R s e := by
  refine (LinearMap.cancel_left (borromeanVerticalMap_injective s)).1 ?_
  rw [borromeanVerticalMap_comp_borromeanSurgeryCurveAction_comp,
    borromeanVerticalMap_comp_borromeanSurgeryCurveAction_comp, borromeanCurveAction_comp_comm]

end CharTwo

end TauCeti
