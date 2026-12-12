/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
The conditional finite positive-coefficient key from
`PrincipalPartsOfVectorValuedModularForms`, sections 4.1--4.3.

This is pure linear algebra. It does not construct a modular-form carrier,
coefficient dictionary, or finite-kernel instance.
-/

@[expose] public section

namespace TauCeti

/-- A finite principal kernel and separation by all positive coefficients give
some finite cutoff separating any two vectors with the same principal data.
This asserts existence, without a computed cutoff or an actual coefficient
dictionary. The ambient space need not be finite-dimensional. -/
theorem exists_positive_coefficient_cutoff
    {𝕜 V U : Type*} [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup U] [Module 𝕜 U]
    (d : ℕ) (P : V →ₗ[𝕜] U)
    [FiniteDimensional 𝕜 (LinearMap.ker P)]
    (C : Fin d → ℕ → V →ₗ[𝕜] 𝕜)
    (hsep : ∀ F : V, P F = 0 →
      (∀ (j : Fin d) (n : ℕ), 0 < n → C j n F = 0) → F = 0) :
    ∃ L : ℕ, ∀ F G : V, P F = P G →
      (∀ (j : Fin d) (n : ℕ), 0 < n → n ≤ L → C j n F = C j n G) →
      F = G := by
  classical
  let K := LinearMap.ker P
  let I := Fin d × {n : ℕ // 0 < n}
  let coeff : I → Module.Dual 𝕜 K := fun i ↦
    (C i.fst i.snd.val).domRestrict K
  have hcoeff_sep : ∀ x : K, (∀ i, coeff i x = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    exact hsep x x.property fun j n hn ↦ by
      simpa [coeff] using hx (j, ⟨n, hn⟩)
  have hker : ⨅ i, LinearMap.ker (coeff i) = ⊥ := by
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_bot]
      exact hcoeff_sep x fun i ↦
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i)
    · exact bot_le
  obtain ⟨c, hc⟩ :=
    Module.Dual.exists_bijective_pi_of_iInf_ker_eq_bot coeff hker
  let L := Finset.univ.sup fun i ↦ (c i).snd.val
  refine ⟨L, fun F G hP hC ↦ ?_⟩
  let x : K := ⟨F - G, by simp [K, hP]⟩
  have hpi : LinearMap.pi (coeff ∘ c) x = 0 := by
    ext i
    change C (c i).fst (c i).snd.val (F - G) = 0
    rw [map_sub, hC (c i).fst (c i).snd.val (c i).snd.property
      (Finset.le_sup (f := fun j ↦ (c j).snd.val) (Finset.mem_univ i)), sub_self]
  have hx0 : x = 0 := hc.injective (by simpa using hpi)
  exact sub_eq_zero.mp (congrArg Subtype.val hx0)

end TauCeti
