/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule

/-!
# Checks for duals of lattices under projection and intersection

Two checks on the hypotheses of the duality statements for lattices of a sesquilinear form
(`LinearMap.dualSubmodule`, `LinearMap.dualSubmodule_map_projectionOnto_orthogonalBilin`,
`LinearMap.dualSubmodule_comap_subtype`).

* **Skew-symmetric is not alternating in characteristic two.** Over `R = 𝔽₂⟦t⟧` with fraction
  field `K = 𝔽₂⸨t⸩`, the form `H(x, y) = x y` on `V = K` satisfies `H(y, x) = -H(x, y)` and is
  nondegenerate, but `H(1, 1) = 1`, so it is not alternating. The duality statements, stated for
  every `ε`-hermitian form, apply to it; for instance the dual of the lattice `R ⊂ K` is `R`.
* **The projection needs a nondegenerate subspace.** For the form
  `H(x, y) = σ(x₀) y₀ - σ(x₁) y₁` on `K²` and the isotropic line `Z = K (1, 1)`, `Z ⊆ Z^⊥`, so
  `Z` and `Z^⊥` are not complementary and there is no projection onto `Z` along `Z^⊥`.
-/

public section

open LaurentSeries PowerSeries

namespace TauCeti.DualLatticeExamples

/-! ### A skew-symmetric form in characteristic two that is not alternating -/

section CharTwo

local notation "R" => PowerSeries (ZMod 2)
local notation "K" => LaurentSeries (ZMod 2)

/-- The form `H(x, y) = x y` on `𝔽₂⸨t⸩`. -/
noncomputable abbrev mulForm : K →ₗ[K] K →ₗ[K] K := LinearMap.mul K K

/-- `-1 = 1` in `𝔽₂⸨t⸩`. -/
theorem neg_one_eq_one : (-1 : K) = 1 := by
  have h : (-1 : ZMod 2) = 1 := by decide
  have h' := congrArg (algebraMap (ZMod 2) K) h
  rwa [map_neg, map_one] at h'

/-- `H(x, y) = x y` is skew-symmetric, `H(y, x) = -H(x, y)`, in the form of the duality
statements with `ε = -1` and `σ = id`. -/
theorem mulForm_skew (v w : K) : mulForm w v = ((-1 : ℤˣ) • RingHom.id K (mulForm v w)) := by
  simp only [mulForm, LinearMap.mul_apply', RingHom.id_apply, Units.neg_smul, one_smul]
  rw [neg_eq_neg_one_mul, neg_one_eq_one, one_mul, mul_comm]

/-- `H(x, y) = x y` is nondegenerate. -/
theorem mulForm_separatingLeft : (mulForm : K →ₗ[K] K →ₗ[K] K).SeparatingLeft := fun x hx ↦ by
  simpa using hx 1

/-- `H(1, 1) = 1`, so `H` is not alternating. -/
theorem not_isAlt_mulForm : ¬ (mulForm : K →ₗ[K] K →ₗ[K] K).IsAlt := fun h ↦ by
  simpa using h 1

/-- The coefficient ring `𝔽₂⟦t⟧` is mapped into itself by `σ = id`. -/
theorem mem_one_id (r : R) : RingHom.id K (algebraMap R K r) ∈ (1 : Submodule R K) :=
  Submodule.mem_one.2 ⟨r, rfl⟩

/-- The dual of the lattice `𝔽₂⟦t⟧ ⊂ 𝔽₂⸨t⸩` for `H(x, y) = x y` is `𝔽₂⟦t⟧`. -/
theorem dualSubmodule_one :
    LinearMap.dualSubmodule (mulForm : K →ₗ[K] K →ₗ[K] K) mem_one_id (1 : Submodule R K) = 1 := by
  ext x
  rw [LinearMap.mem_dualSubmodule]
  refine ⟨fun hx ↦ by simpa using hx 1 (Submodule.one_le.mp le_rfl), fun hx y hy ↦ ?_⟩
  have := Submodule.mul_mem_mul hx hy
  rwa [one_mul] at this

end CharTwo

/-! ### An isotropic line has no orthogonal projection -/

section Isotropic

variable {K : Type*} [Field K] (σ : K →+* K)

/-- The form `H(x, y) = σ(x₀) y₀ - σ(x₁) y₁` on `K²`, `σ`-semilinear in `x`. -/
noncomputable def diagForm : (Fin 2 → K) →ₛₗ[σ] (Fin 2 → K) →ₗ[K] K :=
  LinearMap.mk₂'ₛₗ σ (RingHom.id K) (fun x y ↦ σ (x 0) * y 0 - σ (x 1) * y 1)
    (fun x x' y ↦ by simp only [Pi.add_apply, map_add]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring)
    (fun x y y' ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

/-- Evaluation of `diagForm`. -/
@[simp]
theorem diagForm_apply (x y : Fin 2 → K) :
    diagForm σ x y = σ (x 0) * y 0 - σ (x 1) * y 1 :=
  (rfl)

/-- The isotropic line `Z = K (1, 1)` lies in its own orthogonal. -/
theorem span_le_orthogonalBilin :
    (K ∙ ![1, 1]) ≤ (K ∙ (![1, 1] : Fin 2 → K)).orthogonalBilin (diagForm σ) := by
  intro y hy x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp

/-- The isotropic line `Z = K (1, 1)` and its orthogonal are not complementary, so there is no
projection onto `Z` along `Z^⊥`. -/
theorem not_isCompl_orthogonalBilin :
    ¬ IsCompl (K ∙ (![1, 1] : Fin 2 → K))
      ((K ∙ (![1, 1] : Fin 2 → K)).orthogonalBilin (diagForm σ)) := fun h ↦ by
  have h0 := h.disjoint.eq_bot_of_le (span_le_orthogonalBilin σ)
  have : (![1, 1] : Fin 2 → K) ∈ (⊥ : Submodule K (Fin 2 → K)) :=
    h0 ▸ Submodule.mem_span_singleton_self _
  simpa using congrFun ((Submodule.mem_bot K).mp this) 0

end Isotropic

end TauCeti.DualLatticeExamples
