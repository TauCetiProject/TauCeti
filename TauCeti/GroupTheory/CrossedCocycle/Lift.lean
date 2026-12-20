/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Inflation
public import TauCeti.GroupTheory.CrossedCocycle.Twist
import Mathlib.Tactic.Group

/-!
# Lifts and deformations of crossed cocycles

Let a group `Γ` act on a group `H`, and let `c` be a crossed cocycle. Division by `c` on the right,
`c' ↦ (γ ↦ c' γ * (c γ)⁻¹)`, is a bijection from the crossed cocycles for the original action onto
the crossed cocycles for the action twisted by `c`. It sends `c` to the unit cocycle and commutes
with gauge. So the crossed cocycles near `c` are described by the twisted action.

Let `f : H → H'` be an equivariant homomorphism. The crossed cocycles with the same image as `c`
correspond to the crossed cocycles for the twisted action with values in the kernel of `f`. When `f`
is the reduction modulo an ideal of square zero, the kernel is the Lie algebra with the adjoint
action of the parameter, and this is the description of the first order deformations of a parameter
by one-cocycles.

Finally let `P` be a normal subgroup of `Γ` that acts trivially, and let `d` be a crossed cocycle on
`Γ ⧸ P` with values in `H'`. Suppose that a crossed cocycle `c` on `Γ` with values in `H` is a lift
of the inflation of `d`. Then `d` lifts to a crossed cocycle on `Γ ⧸ P` exactly when there is a
crossed cocycle for the twisted action with values in the kernel that is equal to the inverse of `c`
on `P`. When `Γ` is a free group, `c` always exists, and the condition on `P` is the obstruction.

## Main declarations

* `TauCeti.CrossedCocycle.divEquiv`: division by a crossed cocycle.
* `TauCeti.CrossedCocycle.divEquiv_smul`: it commutes with gauge.
* `TauCeti.CrossedCocycle.liftEquiv`: the crossed cocycles with a given image.
* `TauCeti.CrossedCocycle.exists_map_eq_iff`: the obstruction to a lift on a quotient group.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.3 and I.5.4.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3 and Proposition VIII.2.1.
-/

public section

namespace TauCeti.CrossedCocycle

variable {Γ H H' : Type*} [Group Γ] [Group H] [Group H'] {α : Γ →* MulAut H} {α' : Γ →* MulAut H'}

/-- **Division by a crossed cocycle.** The map `c' ↦ (γ ↦ c' γ * (c γ)⁻¹)` is a bijection from the
crossed cocycles for `α` onto the crossed cocycles for the action twisted by `c`. -/
def divEquiv (c : CrossedCocycle α) : CrossedCocycle α ≃ CrossedCocycle c.twistAction where
  toFun c' := ⟨fun γ ↦ c' γ * (c γ)⁻¹, fun γ δ ↦ by
    rw [c'.apply_mul, c.apply_mul, twistAction_apply, _root_.map_mul, _root_.map_inv]
    group⟩
  invFun n := ⟨fun γ ↦ n γ * c γ, fun γ δ ↦ by
    rw [n.apply_mul, c.apply_mul, twistAction_apply, _root_.map_mul]
    group⟩
  left_inv c' := ext fun γ ↦ by simp
  right_inv n := ext fun γ ↦ by simp

@[simp]
theorem divEquiv_apply_apply (c c' : CrossedCocycle α) (γ : Γ) :
    c.divEquiv c' γ = c' γ * (c γ)⁻¹ :=
  (rfl)

@[simp]
theorem divEquiv_symm_apply_apply (c : CrossedCocycle α) (n : CrossedCocycle c.twistAction)
    (γ : Γ) : c.divEquiv.symm n γ = n γ * c γ :=
  (rfl)

/-- Division of a crossed cocycle by itself is the unit cocycle. -/
@[simp]
theorem divEquiv_self (c : CrossedCocycle α) : c.divEquiv c = 1 :=
  ext fun γ ↦ by simp

/-- **Division commutes with gauge.** -/
@[simp]
theorem divEquiv_smul (c c' : CrossedCocycle α) (h : H) :
    c.divEquiv (h • c') = h • c.divEquiv c' :=
  ext fun γ ↦ by simp [mul_assoc]

/-- Two crossed cocycles have the same image exactly when their quotient has values in the
kernel. -/
theorem map_eq_map_iff_divEquiv_mem_ker (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (c c' : CrossedCocycle α) :
    c'.map f hf = c.map f hf ↔ ∀ γ, c.divEquiv c' γ ∈ f.ker := by
  simp only [divEquiv_apply_apply, MonoidHom.mem_ker, _root_.map_mul, _root_.map_inv,
    mul_inv_eq_one]
  exact ⟨fun h γ ↦ by simpa using congrArg (fun d : CrossedCocycle α' ↦ d γ) h,
    fun h ↦ ext fun γ ↦ by simpa using h γ⟩

/-- **Lifts of a crossed cocycle.** The crossed cocycles with the same image as `c` under an
equivariant homomorphism correspond to the crossed cocycles for the action twisted by `c` with
values in the kernel. -/
def liftEquiv (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (c : CrossedCocycle α) :
    {c' : CrossedCocycle α // c'.map f hf = c.map f hf} ≃
      {n : CrossedCocycle c.twistAction // ∀ γ, n γ ∈ f.ker} :=
  c.divEquiv.subtypeEquiv fun c' ↦ map_eq_map_iff_divEquiv_mem_ker f hf c c'

@[simp]
theorem coe_liftEquiv_apply (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (c : CrossedCocycle α) (c' : {c' : CrossedCocycle α // c'.map f hf = c.map f hf}) :
    (liftEquiv f hf c c' : CrossedCocycle c.twistAction) = c.divEquiv c' :=
  (rfl)

section Obstruction

variable {P : Subgroup Γ} [P.Normal] {β : Γ ⧸ P →* MulAut H} {β' : Γ ⧸ P →* MulAut H'}

/-- **The obstruction to a lift.** Let `d` be a crossed cocycle on `Γ ⧸ P` with values in `H'`, and
let `c` be a crossed cocycle on `Γ` whose image in `H'` is the inflation of `d`. Then `d` has a lift
on `Γ ⧸ P` exactly when there is a crossed cocycle for the action twisted by `c` with values in the
kernel that is the inverse of `c` on `P`. -/
theorem exists_map_eq_iff (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x))
    (hfβ : ∀ γ x, f (β γ x) = β' γ (f x)) (hα : ∀ γ : Γ, β γ = α γ) (hα' : ∀ γ : Γ, β' γ = α' γ)
    (d : CrossedCocycle β') (c : CrossedCocycle α) (hc : c.map f hf = d.inflate hα') :
    (∃ e : CrossedCocycle β, e.map f hfβ = d) ↔
      ∃ n : CrossedCocycle c.twistAction, (∀ γ, n γ ∈ f.ker) ∧ ∀ p ∈ P, n p = (c p)⁻¹ := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨c.divEquiv (e.inflate hα), (map_eq_map_iff_divEquiv_mem_ker f hf c _).mp ?_,
      fun p hp ↦ ?_⟩
    · rw [hc]
      exact ext fun γ ↦ by simp
    · rw [divEquiv_apply_apply, e.inflate_apply_of_mem hα hp, one_mul]
  · rintro ⟨n, hn, hp⟩
    have h : ∀ p ∈ P, c.divEquiv.symm n p = 1 := fun p h ↦ by
      rw [divEquiv_symm_apply_apply, hp p h, inv_mul_cancel]
    refine ⟨(c.divEquiv.symm n).descend hα h, inflate_injective hα' (ext fun γ ↦ ?_)⟩
    have hd : f (c γ) = d γ := by
      simpa using congrArg (fun x : CrossedCocycle α' ↦ x γ) hc
    simp [MonoidHom.mem_ker.mp (hn γ), hd]

end Obstruction

end TauCeti.CrossedCocycle
