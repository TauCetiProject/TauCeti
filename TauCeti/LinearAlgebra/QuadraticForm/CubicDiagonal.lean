/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Cubic functions over `𝔽₂` as diagonals

Let `V` be a vector space over `𝔽₂` and `c : V → 𝔽₂` a function. Its polarizations are
`β(d, e) = c(d + e) + c(d) + c(e)` and
`T(d, e, f) = c(d + e + f) + c(d + e) + c(d + f) + c(e + f) + c(d) + c(e) + c(f)`, and a function
`c` with `c(0) = 0` has degree at most three exactly when `T` is trilinear. Just as a quadratic
form over `𝔽₂` is the diagonal `d ↦ B(d, d)` of a bilinear form that need not be symmetric, such
a cubic function is the diagonal `d ↦ θ(d)(d)` of a map `θ : V → V*` that is quadratic in its
argument, with polar form `T`, and whose symmetrization `θ(d)(e) + θ(e)(d)` is `β`.

This is the linear algebra behind the factor sets of code loops: for a doubly even binary code
`c` is a quarter of the weight, `β` is half the size of the intersection of two supports, `T` is
the parity of the intersection of three supports, and `(d, e) ↦ θ(d)(e)` is a factor set of the
loop.

## Main results

* `LinearMap.exists_map_add_eq_add_add`: on a free module over a ring of characteristic two, a
  trilinear form `T` that vanishes whenever its first two arguments agree is the polar form of
  some `θ : V → V*`, that is `θ(d + e) = θ(d) + θ(e) + T(d, e)`.
* `TauCeti.exists_map_add_eq_and_apply_self_eq`: if `T` is the third polarization of `c`, then
  `θ` can be chosen with `θ(d)(d) = c(d)` and `θ(d)(e) + θ(e)(d) = c(d + e) + c(d) + c(e)`.

## References

* R. L. Griess, *Code loops*, J. Algebra 100 (1986), 224–234, for the factor sets of code loops.
* T. Hsu, *Explicit constructions of code loops as centrally twisted products*, Math. Proc.
  Cambridge Philos. Soc. 128 (2000), 223–232, for the construction of code loops from functions
  of degree three.
-/

public section

/-- **In characteristic two a trilinear form vanishing on equal first arguments is a polar
form.** Let `V` be a free module over a commutative ring of characteristic two and `T` a
trilinear form on `V` with `T(d, d, f) = 0` for all `d` and `f`. Then there is a map `θ` from `V`
to its dual with `θ(d + e) = θ(d) + θ(e) + T(d, e)`. -/
theorem LinearMap.exists_map_add_eq_add_add {R V : Type*} [CommRing R] [CharP R 2]
    [AddCommGroup V] [Module R V] [Module.Free R V] (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] R)
    (hT : ∀ d, T d d = 0) : ∃ θ : V → V →ₗ[R] R, ∀ d e, θ (d + e) = θ d + θ e + T d e := by
  let b := Module.Free.chooseBasis R V
  -- On each vector `b i` of a basis, `θ(d)` is the diagonal value `A(d, d)` of a bilinear form
  -- `A` whose alternation `A(d, e) - A(e, d)` is `T(d, e)` evaluated at `b i`.
  have halt (i) : LinearMap.BilinForm.IsAlt (T.compr₂ (LinearMap.applyₗ (b i))) :=
    fun d ↦ by simp [hT]
  choose A hA using fun i ↦ LinearMap.BilinForm.IsAlt.exists_sub_flip_eq (halt i)
  refine ⟨fun d ↦ b.constr ℕ fun i ↦ A i d d, fun d e ↦ b.ext fun i ↦ ?_⟩
  have h := LinearMap.congr_fun₂ (hA i) d e
  simp only [LinearMap.sub_apply, LinearMap.BilinForm.flip_apply, LinearMap.compr₂_apply,
    LinearMap.applyₗ_apply_apply] at h
  simp only [Module.Basis.constr_basis, LinearMap.add_apply, map_add]
  linear_combination h + CharTwo.add_self_eq_zero (A i e d)

namespace TauCeti

open QuadraticMap

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- **A cubic function over `𝔽₂` is the diagonal of a map that is quadratic in one variable and
linear in the other.** Let `c : V → 𝔽₂` be a function whose third polarization
`c(d + e + f) + c(d + e) + c(d + f) + c(e + f) + c(d) + c(e) + c(f)` is a trilinear form `T`. Then
there is a map `θ` from `V` to its dual such that `θ(d + e) = θ(d) + θ(e) + T(d, e)`,
`θ(d)(d) = c(d)` and `θ(d)(e) + θ(e)(d) = c(d + e) + c(d) + c(e)`. -/
theorem exists_map_add_eq_and_apply_self_eq (c : V → ZMod 2)
    (T : V →ₗ[ZMod 2] V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (hT : ∀ d e f, T d e f =
      c (d + e + f) + c (d + e) + c (d + f) + c (e + f) + c d + c e + c f) :
    ∃ θ : V → V →ₗ[ZMod 2] ZMod 2, (∀ d e, θ (d + e) = θ d + θ e + T d e) ∧
      (∀ d, θ d d = c d) ∧ ∀ d e, θ d e + θ e d = c (d + e) + c d + c e := by
  have hc0 : c 0 = 0 := by have := hT 0 0 0; simp at this; grind
  have hTself (d e : V) : T d d e = 0 := by
    rw [hT, ZModModule.add_self, zero_add, hc0]; grind
  have hTswap (d e : V) : T d e d = 0 := by
    rw [hT, add_right_comm d e d, ZModModule.add_self, zero_add, hc0, add_comm e d]; grind
  obtain ⟨θ₀, hθ₀⟩ := T.exists_map_add_eq_add_add fun d ↦ LinearMap.ext (hTself d)
  have hθ₀0 : θ₀ 0 = 0 := by simpa using hθ₀ 0 0
  -- `q(d) = θ₀(d)(d) + c(d)` is a quadratic form: its polarization is bilinear.
  have hpolar (d e : V) : polar (fun x ↦ θ₀ x x + c x) d e =
      θ₀ d e + θ₀ e d + (c (d + e) + c d + c e) := by
    have h1 := hTswap d e
    have h2 := hTself e d
    have h3 := hT e e d
    simp only [polar, hθ₀, LinearMap.add_apply, map_add] at *
    grind
  let Q : QuadraticMap (ZMod 2) V (ZMod 2) := .ofPolar (fun x ↦ θ₀ x x + c x)
    (fun a x ↦ by
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      · simp [hθ₀0, hc0]
      · simp)
    (fun x x' y ↦ by
      have h := hT x x' y
      simp only [hpolar, hθ₀, LinearMap.add_apply, map_add] at *
      grind)
    (fun a x y ↦ by
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      · simp [hpolar, hθ₀0, hc0, CharTwo.add_self_eq_zero]
      · simp)
  -- so `q` is the diagonal of a bilinear form `L`, and `θ = θ₀ + L` has diagonal `c`.
  obtain ⟨L, hL⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
  have hLself (d : V) : L d d = θ₀ d d + c d := by
    simpa [Q] using congr($hL d)
  have hLpolar (d e : V) : L d e + L e d = θ₀ d e + θ₀ e d + (c (d + e) + c d + c e) := by
    -- The function underlying `Q` is `x ↦ θ₀(x)(x) + c(x)` by definition.
    rw [← hpolar, ← LinearMap.BilinMap.polar_toQuadraticMap, hL]; rfl
  refine ⟨fun d ↦ θ₀ d + L d, fun d e ↦ ?_, fun d ↦ ?_, fun d e ↦ ?_⟩
  · simp only [hθ₀, map_add]; abel
  · rw [LinearMap.add_apply, hLself]; grind
  · have := hLpolar d e
    simp only [LinearMap.add_apply]; grind

end TauCeti
