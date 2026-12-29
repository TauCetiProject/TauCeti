/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
public import TauCeti.FieldTheory.Galois.CompatibleRoots

/-!
# Galois conjugacy of points of the slope protorus

Evaluations of `K[ℚ]` sending the monomial `[1]` to `a` correspond to compatible roots
of `a` via `TauCeti.SlopeProtorus.pointsMulEquiv`. Irreducibility of all `X ^ n - a` makes
these evaluations conjugate over `K` in an algebraically closed target. For `a = c ^ d`
with `c` nonzero in `K` and `d > 1`, the relation `[1 / d] = c` distinguishes two
evaluations when the target has divisible units and a primitive `d`-th root of unity.
-/

public section

open Multiplicative WithConv
open Polynomial (X C)

namespace TauCeti.SlopeProtorus

variable {K Ω : Type*} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]

/-- Evaluations sending `[1]` to `a` are conjugate over `K` if all positive-degree
binomials `X ^ n - a` are irreducible over `K`. -/
theorem exists_algEquiv_comp_eq_of_forall_irreducible {a : K}
    (h : ∀ n : ℕ+, Irreducible (X ^ (n : ℕ) - C a))
    {f g : CoordinateRing K →ₐ[K] Ω}
    (hf : f (MonoidAlgebra.single (ofAdd 1) 1) = algebraMap K Ω a)
    (hg : g (MonoidAlgebra.single (ofAdd 1) 1) = algebraMap K Ω a) :
    ∃ σ : Ω ≃ₐ[K] Ω, σ.toAlgHom.comp f = g := by
  obtain ⟨σ, hσ⟩ := compatibleRoots.exists_algEquiv_of_forall_irreducible h
    (s := pointsMulEquiv K Ω (toConv f)) (t := pointsMulEquiv K Ω (toConv g))
    (by simpa using hf) (by simpa using hg)
  have he : AlgHom.mapValue σ.toAlgHom (toConv f) = toConv g := by
    apply (pointsMulEquiv K Ω).injective
    refine Subtype.ext (funext fun n ↦ Units.ext ?_)
    rw [val_pointsMulEquiv_mapValue]
    exact hσ n
  exact ⟨σ, by simpa using congrArg ofConv he⟩

variable (Ω) in
omit [IsAlgClosed Ω] in
/-- At a nonzero `d`-th power with `d > 1`, two evaluations can disagree on an equality
if the target has divisible units and a primitive `d`-th root of unity. -/
theorem exists_apply_eq_and_apply_ne_of_apply_single_eq_pow [IsRootableBy Ωˣ ℕ]
    {c : K} (hc : c ≠ 0) {d : ℕ+} (hd : 1 < (d : ℕ)) [HasEnoughRootsOfUnity Ω (d : ℕ)] :
    ∃ f g : CoordinateRing K →ₐ[K] Ω,
      f (MonoidAlgebra.single (ofAdd 1) 1) = algebraMap K Ω c ^ (d : ℕ) ∧
      g (MonoidAlgebra.single (ofAdd 1) 1) = algebraMap K Ω c ^ (d : ℕ) ∧
      ∃ x y, f x = f y ∧ g x ≠ g y := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (d : ℕ)
  have hc' : algebraMap K Ω c ≠ 0 := (map_ne_zero _).mpr hc
  obtain ⟨f, hf, hfx⟩ := (exists_algHom_apply_single_inv_natCast_iff K d
    (algebraMap K Ω c ^ (d : ℕ)) (algebraMap K Ω c)).mpr ⟨isUnit_iff_ne_zero.mpr hc', rfl⟩
  obtain ⟨g, hg, hgx⟩ := (exists_algHom_apply_single_inv_natCast_iff K d
    (algebraMap K Ω c ^ (d : ℕ)) (ζ * algebraMap K Ω c)).mpr
    ⟨isUnit_iff_ne_zero.mpr (mul_ne_zero (hζ.ne_zero d.ne_zero) hc'),
      by rw [mul_pow, hζ.pow_eq_one, one_mul]⟩
  refine ⟨f, g, hf, hg, MonoidAlgebra.single (ofAdd ((d : ℕ) : ℚ)⁻¹) 1,
    algebraMap K (CoordinateRing K) c, ?_, ?_⟩
  · rw [hfx, f.commutes]
  · rw [hgx, g.commutes, ne_eq, mul_eq_right₀ hc']
    exact hζ.ne_one hd

end TauCeti.SlopeProtorus
