/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Hyperbolic
import TauCeti.Analysis.Normed.Operator.BoundedOrbit
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus.Lift

/-!
# Topological conjugacies of hyperbolic toral endomorphisms are affine

Let `A` and `B` be square integer matrices and `f_A = TauCeti.toralEndomorphism A`, `f_B` the
endomorphisms of the torus `UnitAddTorus ι = (ℝ / ℤ)^ι` that they induce. Suppose that `B` is
hyperbolic, that is no complex eigenvalue of `B` has modulus `1`, and that `f_A` is surjective (for
instance `det A ≠ 0`). Then every continuous map `h` of the torus with `h ∘ f_A = f_B ∘ h` is
affine: there is an integer matrix `C` with `C A = B C` and `h x = f_C x + h 0`
(`TauCeti.exists_eq_toralEndomorphism_add_of_semiconj`). If `h` is a homeomorphism and
`det B ≠ 0`, then `f_A = h⁻¹ ∘ f_B ∘ h` is surjective and `det C = ±1`
(`TauCeti.exists_eq_toralEndomorphism_add_of_comp_eq`); this is the theorem of Adler and Palais.
Their paper is about automorphisms, while here `f_A` and `f_B` need not be invertible: `A = B = (2)`
gives the doubling map of the circle.

The proof lifts `h` to a continuous map `H` of `ι → ℝ` with `H (y + v) = H y + C v` for integer
vectors `v` (`TauCeti.UnitAddTorus.exists_continuous_lift_add_mulVec`). The conjugacy relation
lifts to `H (A y) = B (H y) + w` for a constant integer vector `w`, and translating `y` by integer
vectors gives `C A = B C`. The difference `Ψ y = H y - C y - H 0` is `ℤ^ι`-periodic, so it is
bounded and descends to a continuous map `ψ` of the torus, and `ψ (f_A x) = B (ψ x)`. A bounded
map intertwining a surjection with the hyperbolic linear map `B` vanishes
(`LinearMap.eq_zero_of_semiconj_of_hyperbolic`), so `H y = C y + H 0`.

Both hypotheses on `B` are needed for homeomorphisms. For the identity matrices every
homeomorphism of the torus commutes with `f_A = f_B = id`. For `A = B = 0` in dimension one, every
homeomorphism of the circle fixing `0` satisfies `h ∘ f_A = f_B ∘ h`.

## Main results

* `TauCeti.exists_eq_toralEndomorphism_add_of_semiconj`: a continuous semiconjugacy from a
  surjective toral endomorphism `f_A` to `f_B`, with `B` hyperbolic, is `x ↦ f_C x + h 0` with
  `C A = B C`.
* `TauCeti.exists_eq_toralEndomorphism_add_of_comp_eq`: a topological conjugacy from `f_A` to
  `f_B`, with `B` hyperbolic and `det B ≠ 0`, is `x ↦ f_C x + h 0` with `det C = ±1` and
  `C A = B C`.

## References

* R. L. Adler and R. Palais, *Homeomorphic conjugacy of automorphisms on the torus*,
  Proc. Amer. Math. Soc. 16 (1965), 1222–1225.
-/

public section

open Function Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The lift of a semiconjugacy commutes with the matrices: if `H (y + v) = H y + C v` for integer
vectors `v` and `H (A y) = B (H y) + w` for a constant integer vector `w`, then `C A = B C`. -/
private theorem mul_eq_mul_of_lift {A B C : Matrix ι ι ℤ} {H : (ι → ℝ) → ι → ℝ} {w : ι → ℤ}
    (hC : ∀ (y : ι → ℝ) (v : ι → ℤ),
      H (y + fun j ↦ (v j : ℝ)) = H y + fun i ↦ ((C *ᵥ v) i : ℝ))
    (hw : ∀ y, H (A.map ((↑) : ℤ → ℝ) *ᵥ y) = B.map ((↑) : ℤ → ℝ) *ᵥ H y + fun i ↦ (w i : ℝ)) :
    C * A = B * C := by
  rw [ext_iff_mulVec]
  intro v
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have h0 := hw 0
  have h1 := hw fun j ↦ (v j : ℝ)
  have h2 := hC 0 v
  have h3 := hC 0 (A *ᵥ v)
  rw [mulVec_zero] at h0
  rw [zero_add] at h2 h3
  rw [map_intCast_mulVec, h3, h2, mulVec_add, map_intCast_mulVec] at h1
  funext i
  have h0i := congr_fun h0 i
  have h1i := congr_fun h1 i
  simp only [Pi.add_apply] at h0i h1i
  exact_mod_cast (by linarith : ((C *ᵥ A *ᵥ v) i : ℝ) = ((B *ᵥ C *ᵥ v) i : ℝ))

/-- The lift of a semiconjugacy is affine: under the hypotheses of
`TauCeti.exists_eq_toralEndomorphism_add_of_semiconj`, a continuous lift `H` with
`H (y + v) = H y + C v` and `H (A y) = B (H y) + w` is `y ↦ C y + H 0`. The difference
`H y - C y - H 0` descends to a bounded map of the torus intertwining `f_A` with `B`. -/
private theorem lift_eq_mulVec_add {A B C : Matrix ι ι ℤ}
    (hA : Surjective (toralEndomorphism A))
    (hBh : B.IsSpectrallyHyperbolic) (hCAB : C * A = B * C) {H : (ι → ℝ) → ι → ℝ}
    (hH : Continuous H) {w : ι → ℤ}
    (hC : ∀ (y : ι → ℝ) (v : ι → ℤ),
      H (y + fun j ↦ (v j : ℝ)) = H y + fun i ↦ ((C *ᵥ v) i : ℝ))
    (hw : ∀ y, H (A.map ((↑) : ℤ → ℝ) *ᵥ y) = B.map ((↑) : ℤ → ℝ) *ᵥ H y + fun i ↦ (w i : ℝ))
    (y : ι → ℝ) : H y = C.map ((↑) : ℤ → ℝ) *ᵥ y + H 0 := by
  -- `Ψ y = H y - C y - H 0` is continuous and `ℤ^ι`-periodic, so it descends to the torus.
  let Ψ : (ι → ℝ) → ι → ℝ := fun y ↦ H y - C.map ((↑) : ℤ → ℝ) *ᵥ y - H 0
  have hΨc : Continuous Ψ :=
    (hH.sub (C.map ((↑) : ℤ → ℝ)).mulVecLin.continuous_of_finiteDimensional).sub continuous_const
  have hΨper (v : ι → ℤ) : Periodic Ψ fun j ↦ (v j : ℝ) := fun y ↦ by
    simp only [Ψ, hC, mulVec_add, map_intCast_mulVec]
    abel
  obtain ⟨ψ, hψc, hψ⟩ := UnitAddTorus.exists_continuous_comp_coe_eq hΨc hΨper
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hψc.continuousOn
  -- `Ψ (A y) = B (Ψ y)`, using `C A = B C` and `H 0 = B (H 0) + w`.
  have hΨA (y : ι → ℝ) : Ψ (A.map ((↑) : ℤ → ℝ) *ᵥ y) = B.map ((↑) : ℤ → ℝ) *ᵥ Ψ y := by
    have h0 := hw 0
    rw [mulVec_zero] at h0
    have hCA : C.map ((↑) : ℤ → ℝ) *ᵥ A.map ((↑) : ℤ → ℝ) *ᵥ y =
        B.map ((↑) : ℤ → ℝ) *ᵥ C.map ((↑) : ℤ → ℝ) *ᵥ y := by
      rw [mulVec_mulVec, mulVec_mulVec, ← Int.coe_castRingHom, ← Matrix.map_mul,
        ← Matrix.map_mul, hCAB]
    simp only [Ψ, hw, hCA, mulVec_sub]
    conv_lhs => rw [h0]
    abel
  -- So `ψ` intertwines `f_A` with `B`, and it vanishes.
  have hsemi : Semiconj ψ (toralEndomorphism A) (B.map ((↑) : ℤ → ℝ)).mulVecLin := fun x ↦ by
    obtain ⟨t, rfl⟩ := UnitAddTorus.surjective_coe x
    rw [toralEndomorphism_coe_pi, hψ, hψ, mulVecLin_apply, hΨA]
  have hψ0 := LinearMap.eq_zero_of_semiconj_of_hyperbolic (f := (B.map ((↑) : ℤ → ℝ)).mulVecLin) hA
    (isSpectrallyHyperbolic_iff_mulVecLin.1 (isSpectrallyHyperbolic_map_intCast.2 hBh)) hsemi
    fun x ↦ hM x trivial
  have hy : Ψ y = 0 := by rw [← hψ, hψ0, Pi.zero_apply]
  exact sub_eq_iff_eq_add'.1 (sub_eq_zero.1 hy)

/-- **Continuous semiconjugacies of hyperbolic toral endomorphisms are affine.** Let `A` and `B`
be square integer matrices with `f_A` surjective (for instance `det A ≠ 0`) and no complex
eigenvalue of `B` of modulus `1`. If a continuous map `h` of the torus satisfies
`h ∘ f_A = f_B ∘ h`, then there is an integer matrix `C` with `C A = B C` and
`h x = f_C x + h 0` for every `x`. -/
theorem exists_eq_toralEndomorphism_add_of_semiconj {A B : Matrix ι ι ℤ}
    (hA : Surjective (toralEndomorphism A))
    (hBh : B.IsSpectrallyHyperbolic) {h : UnitAddTorus ι → UnitAddTorus ι}
    (hh : Continuous h) (hconj : Semiconj h (toralEndomorphism A) (toralEndomorphism B)) :
    ∃ C : Matrix ι ι ℤ, C * A = B * C ∧ ∀ x, h x = toralEndomorphism C x + h 0 := by
  obtain ⟨H, C, hHc, hH, hC⟩ := UnitAddTorus.exists_continuous_lift_add_mulVec hh
  -- The conjugacy relation lifts to `H (A y) = B (H y) + w` for a constant integer vector `w`.
  obtain ⟨w, hw⟩ := UnitAddTorus.exists_forall_eq_add_intCast_of_lift
    (hHc.comp (A.map ((↑) : ℤ → ℝ)).mulVecLin.continuous_of_finiteDimensional)
    ((B.map ((↑) : ℤ → ℝ)).mulVecLin.continuous_of_finiteDimensional.comp hHc) fun y ↦ by
      simp only [Function.comp_apply, mulVecLin_apply]
      rw [hH, ← toralEndomorphism_coe_pi, hconj, ← hH, toralEndomorphism_coe_pi]
  have hCAB := mul_eq_mul_of_lift hC hw
  refine ⟨C, hCAB, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := UnitAddTorus.surjective_coe x
  have h0 : ((fun i ↦ ((0 : ι → ℝ) i : UnitAddCircle)) : UnitAddTorus ι) = 0 := by
    ext
    simp
  rw [← h0, ← hH, ← hH, lift_eq_mulVec_add hA hBh hCAB hHc hC hw y, toralEndomorphism_coe_pi]
  ext i
  simp

/-- **Topological conjugacies of hyperbolic toral endomorphisms are affine** (Adler–Palais, whose
paper is about automorphisms; here `f_A` and `f_B` need not be invertible). Let
`A` and `B` be square integer matrices with `det B ≠ 0` and no complex eigenvalue of `B` of modulus
`1`. If a homeomorphism `h` of the torus satisfies `h ∘ f_A = f_B ∘ h`, then there is an integer
matrix `C` with `det C = ±1` and `C A = B C` such that `h x = f_C x + h 0` for every `x`. -/
theorem exists_eq_toralEndomorphism_add_of_comp_eq {A B : Matrix ι ι ℤ} (hB : B.det ≠ 0)
    (hBh : B.IsSpectrallyHyperbolic) (h : UnitAddTorus ι ≃ₜ UnitAddTorus ι)
    (hconj : h ∘ toralEndomorphism A = toralEndomorphism B ∘ h) :
    ∃ C : Matrix ι ι ℤ, IsUnit C.det ∧ C * A = B * C ∧
      ∀ x, h x = toralEndomorphism C x + h 0 := by
  have hsemi : Semiconj h (toralEndomorphism A) (toralEndomorphism B) := fun x ↦
    congr_fun hconj x
  -- `f_A = h⁻¹ ∘ f_B ∘ h` is surjective because `f_B` is.
  have hA : Surjective (toralEndomorphism A) := fun x ↦ by
    obtain ⟨u, hu⟩ := toralEndomorphism_surjective hB (h x)
    exact ⟨h.symm u, h.injective (by rw [hsemi, h.apply_symm_apply, hu])⟩
  obtain ⟨C, hCAB, hC⟩ := exists_eq_toralEndomorphism_add_of_semiconj hA hBh h.continuous hsemi
  refine ⟨C, ?_, hCAB, hC⟩
  -- `f_C` is injective because `h` is, so its kernel, of order `|det C|`, is trivial.
  have hinj : Injective (toralEndomorphism C) := fun x y hxy ↦
    h.injective (by rw [hC x, hC y, hxy])
  have hker : (toralEndomorphism C : UnitAddTorus ι →+ UnitAddTorus ι).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).2 hinj
  have hcard := natCard_ker_toralEndomorphism C
  rw [hker, Nat.card_unique] at hcard
  exact Int.isUnit_iff_natAbs_eq.2 hcard.symm

end TauCeti
