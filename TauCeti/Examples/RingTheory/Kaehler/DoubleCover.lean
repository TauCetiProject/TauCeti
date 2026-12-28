/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.CharP.Two

/-!
# The first map of the cotangent sequence of a double cover

Let `k` be a nontrivial commutative ring and let `B = k[x]` be an algebra over `A = k[t]` by
`t ↦ x ^ 2`. This is the double cover of the line, ramified where `2 x` vanishes: only at the origin
if `2` is invertible in `k`, and everywhere in characteristic `2`. It is not smooth.
The map `B ⊗[A] Ω[A⁄k] → Ω[B⁄k]` sends `1 ⊗ dt` to `2 x dx`. It has no linear retraction, and in
characteristic `2` it is not injective. If `B` were smooth over `A`, it would be a split injection.
-/

namespace TauCeti.Examples.DoubleCover

open _root_.KaehlerDifferential _root_.Polynomial TensorProduct

variable (k : Type*) [CommRing k]

/-- The polynomial ring `k[t]`, with `t = X 0`. -/
public abbrev BaseRing : Type _ := MvPolynomial (Fin 1) k

variable [Algebra (BaseRing k) k[X]]

/-- There is a linear form on `k[x] ⊗ Ω[k[t]⁄k]` with value `1` at `1 ⊗ dt`. -/
private theorem exists_form : ∃ φ : k[X] ⊗[BaseRing k] Ω[BaseRing k⁄k] →ₗ[k[X]] k[X],
    φ (1 ⊗ₜ D k (BaseRing k) (.X 0)) = 1 :=
  ⟨(Algebra.linearMap (BaseRing k) k[X] ∘ₗ
    (MvPolynomial.pderiv 0).liftKaehlerDifferential).liftBaseChange k[X], by simp⟩

variable {k} [IsScalarTower k (BaseRing k) k[X]] (h : algebraMap (BaseRing k) k[X] (.X 0) = X ^ 2)
include h

/-- The map `k[x] ⊗ Ω[k[t]⁄k] → Ω[k[x]⁄k]` sends `1 ⊗ dt` to `2 x dx`. -/
public theorem mapBaseChange_one_tmul :
    mapBaseChange k (BaseRing k) k[X] (1 ⊗ₜ D k (BaseRing k) (.X 0)) =
      (2 * X : k[X]) • D k k[X] X := by
  simp [mapBaseChange_tmul, h, Derivation.leibniz_pow, mul_smul, two_smul]

/-- The map `k[x] ⊗ Ω[k[t]⁄k] → Ω[k[x]⁄k]` has no linear retraction. -/
public theorem not_exists_retraction_mapBaseChange [Nontrivial k] : ¬ ∃ r : Ω[k[X]⁄k] →ₗ[k[X]]
    k[X] ⊗[BaseRing k] Ω[BaseRing k⁄k], r ∘ₗ mapBaseChange k (BaseRing k) k[X] = LinearMap.id := by
  rintro ⟨r, hr⟩
  obtain ⟨φ, hφ⟩ := exists_form k
  have h1 := LinearMap.congr_fun hr (1 ⊗ₜ D k (BaseRing k) (.X 0))
  rw [LinearMap.comp_apply, mapBaseChange_one_tmul h, map_smul, LinearMap.id_apply] at h1
  have h2 := congrArg φ h1
  rw [map_smul, hφ, smul_eq_mul] at h2
  simpa [mul_assoc] using congrArg (fun f ↦ f.coeff 0) h2

/-- In characteristic `2` the map `k[x] ⊗ Ω[k[t]⁄k] → Ω[k[x]⁄k]` is not injective. -/
public theorem not_injective_mapBaseChange [CharP k 2] :
    ¬ Function.Injective (mapBaseChange k (BaseRing k) k[X]) := by
  have := CharP.nontrivial_of_char_ne_one (R := k) (show 2 ≠ 1 by decide)
  intro hinj
  obtain ⟨φ, hφ⟩ := exists_form k
  have h0 : (1 : k[X]) ⊗ₜ[BaseRing k] D k (BaseRing k) (.X 0) = 0 :=
    hinj (by rw [mapBaseChange_one_tmul h, CharTwo.two_eq_zero, zero_mul, zero_smul, map_zero])
  rw [h0, map_zero] at hφ
  exact zero_ne_one hφ

end TauCeti.Examples.DoubleCover
