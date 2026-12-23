/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.ComplexContraction.Basic
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.AlternatingForm

/-!
# Commutators of the Lefschetz operators with wedge and contraction

Let `V` be a finite-dimensional real inner product space with an orthogonal almost complex
structure `J`, Kähler two-vector `ω`, Lefschetz operator `L = ω ∧ ·` and dual Lefschetz operator
`Λ = L*` (`TauCeti.AlmostComplexStructure.lefschetz`,
`TauCeti.AlmostComplexStructure.dualLefschetz`). For a vector `u` let `ε_u = u ∧ ·` be exterior
multiplication and `ι_u = ε_u*` the contraction by `⟪u, ·⟫`. This file proves the commutation
relations

  `[L, ι_u] = -ε_{J u}`  and  `[Λ, ε_u] = ι_{J u}`,

on the exterior powers `⋀ᵏ V`, on alternating forms `V [⋀^Fin k]→L[ℝ] ℝ` (where `ε_u` is the wedge
with the covector `⟪u, ·⟫` and `ι_u` the interior product by `u`), and on the complexified exterior
powers `ℂ ⊗[ℝ] ⋀ᵏ V`. The first is the degree-wise form of the exterior-algebra identity
`ι_u (ω ∧ x) = J u ∧ x + ω ∧ ι_u x`
(`TauCeti.AlmostComplexStructure.contractLeft_kahlerForm_mul`); the second is its adjoint.

On `ℂ ⊗[ℝ] ⋀ᵏ V` a complex vector `θ` acts by the wedge `e_θ` and its Hermitian adjoint, the
contraction `i_θ` (`TauCeti.complexWedgeLeft`, `TauCeti.complexContraction`), and `L`, `Λ` act by
their complexifications. Then `[Λ, e_θ] = i_{J θbar}` and `[L, i_θ] = -e_{J θbar}`, with `J`
complexified and `θbar` the conjugate of `θ`. For the `(1,0)`-part `v^(1,0)` and the `(0,1)`-part
`v^(0,1)` of a real vector `v`, the eigenvectors of `J` for `i` and `-i`, this reads

  `[Λ, e_{v^(1,0)}] = i i_{v^(0,1)}`  and  `[Λ, e_{v^(0,1)}] = -i i_{v^(1,0)}`,

and dually `[L, i_{v^(1,0)}] = i e_{v^(0,1)}` and `[L, i_{v^(0,1)}] = -i e_{v^(1,0)}`. Read
through the metric, a complexified vector of type `(1,0)` is a covector of type `(0,1)`, and
conversely (`TauCeti.isOfType_complexAlternatingFormEquiv_iff`). These commutators are the
pointwise algebra used to derive the Kähler identities `[Λ, ∂bar] = -i ∂*` and `[Λ, ∂] = i ∂bar*`
on a Kähler manifold.

## Main results

In the namespace `TauCeti.AlmostComplexStructure`, for an orthogonal `J`:

* `lefschetz_comp_koszulDifferential_sub`: `[L, ι_u] = -ε_{J u}` on `⋀ᵏ⁺¹ V`, and
  `koszulDifferential_comp_lefschetz_zero`: `ι_u L = ε_{J u}` on `⋀⁰ V`.
* `dualLefschetz_comp_wedgeLeft_sub`: `[Λ, ε_u] = ι_{J u}` on `⋀ᵏ⁺² V`, and
  `dualLefschetz_zero_comp_wedgeLeft`: `Λ ε_u = ι_{J u}` on `⋀¹ V`.
* `formLefschetz_curryLeft_sub_curryLeft_formLefschetz`,
  `formDualLefschetz_wedgeCovector_sub_wedgeCovector_formDualLefschetz`, with the low-degree
  forms `curryLeft_formLefschetz_zero` and `formDualLefschetz_zero_wedgeCovector`: the same
  relations on alternating forms.
* `baseChange_lefschetz_comp_complexContraction_sub`: `[L, i_θ] = -e_{J θbar}`, and
  `baseChange_dualLefschetz_comp_complexWedgeLeft_sub`: `[Λ, e_θ] = i_{J θbar}` on the complexified
  exterior powers, with the low-degree forms `complexContraction_comp_baseChange_lefschetz_zero`
  (`i_θ L = e_{J θbar}` on `ℂ ⊗[ℝ] ⋀⁰ V`) and
  `baseChange_dualLefschetz_zero_comp_complexWedgeLeft` (`Λ e_θ = i_{J θbar}` on `ℂ ⊗[ℝ] ⋀¹ V`).
* `baseChange_dualLefschetz_comp_complexWedgeLeft_sub_holomorphicPart`,
  `baseChange_dualLefschetz_comp_complexWedgeLeft_sub_antiholomorphicPart`,
  `baseChange_lefschetz_comp_complexContraction_sub_holomorphicPart`,
  `baseChange_lefschetz_comp_complexContraction_sub_antiholomorphicPart`: the same for the parts of
  type `(1,0)` and `(0,1)` of a real vector, and likewise the low-degree forms
  `baseChange_dualLefschetz_zero_comp_complexWedgeLeft_holomorphicPart`, `..._antiholomorphicPart`,
  `complexContraction_comp_baseChange_lefschetz_zero_holomorphicPart` and `..._antiholomorphicPart`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, the Kähler
  identities (6.4), p. 305.
* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §3.1.
-/

public section

noncomputable section

open scoped RealInnerProductSpace TensorProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti.AlmostComplexStructure

variable {J : AlmostComplexStructure V} (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
include hJ

/-! ### Multivectors -/

/-- **`[L, ι_u] = -ε_{J u}`** on `⋀ᵏ⁺¹ V` for an orthogonal `J`: `ω ∧ ι_u x - ι_u (ω ∧ x) =
-(J u ∧ x)`, where `ι_u` is the contraction by `⟪u, ·⟫`. -/
theorem lefschetz_comp_koszulDifferential_sub (u : V) (k : ℕ) :
    J.lefschetz k ∘ₗ koszulDifferential (innerₗ V u) k -
        koszulDifferential (innerₗ V u) (k + 2) ∘ₗ J.lefschetz (k + 1) =
      -ExteriorAlgebra.wedgeLeft (J u) (k + 1) :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp [contractLeft_kahlerForm_mul hJ]

/-- On `⋀⁰ V`, where the contraction `ι_u` is zero so that the commutator `[L, ι_u]` is `-ι_u L`,
`ι_u (ω ∧ x) = J u ∧ x` for an orthogonal `J`. -/
theorem koszulDifferential_comp_lefschetz_zero (u : V) :
    koszulDifferential (innerₗ V u) 1 ∘ₗ J.lefschetz 0 = ExteriorAlgebra.wedgeLeft (J u) 0 :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simp [contractLeft_kahlerForm_mul hJ,
      ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _ x.property]

/-- **`[Λ, ε_u] = ι_{J u}`** on `⋀ᵏ⁺² V` for an orthogonal `J`: `Λ (u ∧ x) - u ∧ Λ x = ι_{J u} x`,
where `ι_{J u}` is the contraction by `⟪J u, ·⟫`. It is the adjoint of
`[L, ι_u] = -ε_{J u}`. -/
theorem dualLefschetz_comp_wedgeLeft_sub (u : V) (k : ℕ) :
    J.dualLefschetz (k + 1) ∘ₗ ExteriorAlgebra.wedgeLeft u (k + 2) -
        ExteriorAlgebra.wedgeLeft u k ∘ₗ J.dualLefschetz k =
      koszulDifferential (innerₗ V (J u)) (k + 1) := by
  have h := congrArg LinearMap.adjoint (lefschetz_comp_koszulDifferential_sub hJ u k)
  simp only [map_sub, map_neg, LinearMap.adjoint_comp, adjoint_koszulDifferential,
    adjoint_lefschetz, adjoint_wedgeLeft] at h
  rw [← neg_sub, h, neg_neg]

/-- On `⋀¹ V`, where `Λ` is zero so that the commutator `[Λ, ε_u]` is `Λ ε_u`,
`Λ (u ∧ x) = ι_{J u} x` for an orthogonal `J`. -/
theorem dualLefschetz_zero_comp_wedgeLeft (u : V) :
    J.dualLefschetz 0 ∘ₗ ExteriorAlgebra.wedgeLeft u 1 =
      koszulDifferential (innerₗ V (J u)) 0 := by
  have h := congrArg LinearMap.adjoint (koszulDifferential_comp_lefschetz_zero hJ u)
  simpa only [LinearMap.adjoint_comp, adjoint_koszulDifferential, adjoint_lefschetz,
    adjoint_wedgeLeft] using h

/-! ### Alternating forms -/

/-- **`[L, ι_u] = -ε_{J u}`** on `(k + 1)`-forms for an orthogonal `J`:
`ι_u α ∧ ω - ι_u (α ∧ ω) = -(⟪J u, ·⟫ ∧ α)`, where `ι_u` is the interior product by `u`. -/
theorem formLefschetz_curryLeft_sub_curryLeft_formLefschetz (u : V) (k : ℕ)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    J.formLefschetz k (α.curryLeft u) - (J.formLefschetz (k + 1) α).curryLeft u =
      -wedgeCovector (J u) (k + 1) α := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (k + 1)).surjective α
  have h := congrArg (alternatingFormEquiv V (k + 2))
    (LinearMap.congr_fun (lefschetz_comp_koszulDifferential_sub hJ u k) x)
  simpa only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, map_sub, map_neg,
    ← alternatingFormEquiv_koszulDifferential, formLefschetz_alternatingFormEquiv,
    wedgeCovector_alternatingFormEquiv] using h

/-- On functions, where the interior product `ι_u` is zero so that the commutator `[L, ι_u]` is
`-ι_u L`, `ι_u (α ∧ ω) = ⟪J u, ·⟫ ∧ α` for an orthogonal `J`. -/
theorem curryLeft_formLefschetz_zero (u : V) (α : V [⋀^Fin 0]→L[ℝ] ℝ) :
    (J.formLefschetz 0 α).curryLeft u = wedgeCovector (J u) 0 α := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V 0).surjective α
  simpa only [LinearMap.comp_apply, ← alternatingFormEquiv_koszulDifferential,
    formLefschetz_alternatingFormEquiv, wedgeCovector_alternatingFormEquiv] using
    congrArg (alternatingFormEquiv V 1) (LinearMap.congr_fun
      (koszulDifferential_comp_lefschetz_zero hJ u) x)

/-- **`[Λ, ε_u] = ι_{J u}`** on `(k + 2)`-forms for an orthogonal `J`:
`Λ (⟪u, ·⟫ ∧ α) - ⟪u, ·⟫ ∧ Λ α = ι_{J u} α`, where `ι_{J u}` is the interior product by `J u`. -/
theorem formDualLefschetz_wedgeCovector_sub_wedgeCovector_formDualLefschetz (u : V) (k : ℕ)
    (α : V [⋀^Fin (k + 2)]→L[ℝ] ℝ) :
    J.formDualLefschetz (k + 1) (wedgeCovector u (k + 2) α) -
        wedgeCovector u k (J.formDualLefschetz k α) = α.curryLeft (J u) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (k + 2)).surjective α
  have h := congrArg (alternatingFormEquiv V (k + 1))
    (LinearMap.congr_fun (dualLefschetz_comp_wedgeLeft_sub hJ u k) x)
  simpa only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
    alternatingFormEquiv_koszulDifferential, formDualLefschetz_alternatingFormEquiv,
    wedgeCovector_alternatingFormEquiv] using h

/-- On one-forms, where `Λ` is zero so that the commutator `[Λ, ε_u]` is `Λ ε_u`,
`Λ (⟪u, ·⟫ ∧ α) = ι_{J u} α` for an orthogonal `J`, where `ι_{J u}` is the interior product by
`J u`. -/
theorem formDualLefschetz_zero_wedgeCovector (u : V) (α : V [⋀^Fin 1]→L[ℝ] ℝ) :
    J.formDualLefschetz 0 (wedgeCovector u 1 α) = α.curryLeft (J u) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V 1).surjective α
  simpa only [LinearMap.comp_apply, alternatingFormEquiv_koszulDifferential,
    formDualLefschetz_alternatingFormEquiv, wedgeCovector_alternatingFormEquiv] using
    congrArg (alternatingFormEquiv V 0) (LinearMap.congr_fun
      (dualLefschetz_zero_comp_wedgeLeft hJ u) x)

/-! ### Complexified multivectors -/

/-- **`[L, i_θ] = -e_{J θbar}`** on `ℂ ⊗[ℝ] ⋀ᵏ⁺¹ V` for an orthogonal `J`, where `L` acts by its
complexification, `i_θ` is the contraction by the complex vector `θ`, `e` is exterior
multiplication and `J θbar` is the complexified `J` applied to the conjugate of `θ`. -/
theorem baseChange_lefschetz_comp_complexContraction_sub (θ : ℂ ⊗[ℝ] V) (k : ℕ) :
    (J.lefschetz k).baseChange ℂ ∘ₗ complexContraction k θ -
        complexContraction (k + 2) θ ∘ₗ (J.lefschetz (k + 1)).baseChange ℂ =
      -complexWedgeLeft (k + 1) (J.toLinearMap.baseChange ℂ (tmulConj V θ)) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' =>
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, neg_add, ← h, ← h']
    abel
  | tmul c u =>
    refine LinearMap.ext fun x ↦ ?_
    have key := LinearMap.congr_fun
      (congrArg (LinearMap.baseChange ℂ) (lefschetz_comp_koszulDifferential_sub hJ u k)) x
    simp only [LinearMap.baseChange_sub, LinearMap.baseChange_comp, LinearMap.baseChange_neg,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at key
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      complexContraction_tmul, LinearMap.smul_apply, map_smul, tmulConj_tmul,
      LinearMap.baseChange_tmul, complexWedgeLeft_tmul]
    rw [← smul_sub, key, smul_neg]

/-- **`[Λ, e_θ] = i_{J θbar}`** on `ℂ ⊗[ℝ] ⋀ᵏ⁺² V` for an orthogonal `J`, where `Λ` acts by its
complexification, `e_θ` is exterior multiplication by the complex vector `θ`, `i` is contraction
and `J θbar` is the complexified `J` applied to the conjugate of `θ`. -/
theorem baseChange_dualLefschetz_comp_complexWedgeLeft_sub (θ : ℂ ⊗[ℝ] V) (k : ℕ) :
    (J.dualLefschetz (k + 1)).baseChange ℂ ∘ₗ complexWedgeLeft (k + 2) θ -
        complexWedgeLeft k θ ∘ₗ (J.dualLefschetz k).baseChange ℂ =
      complexContraction (k + 1) (J.toLinearMap.baseChange ℂ (tmulConj V θ)) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' =>
    simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ← h, ← h']
    abel
  | tmul c u =>
    refine LinearMap.ext fun x ↦ ?_
    have key := LinearMap.congr_fun
      (congrArg (LinearMap.baseChange ℂ) (dualLefschetz_comp_wedgeLeft_sub hJ u k)) x
    simp only [LinearMap.baseChange_sub, LinearMap.baseChange_comp, LinearMap.sub_apply,
      LinearMap.comp_apply] at key
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, complexWedgeLeft_tmul,
      LinearMap.smul_apply, map_smul, tmulConj_tmul, LinearMap.baseChange_tmul,
      complexContraction_tmul, Complex.conj_conj]
    rw [← smul_sub, key]

/-- On `ℂ ⊗[ℝ] ⋀⁰ V`, where the contraction `i_θ` is zero so that the commutator `[L, i_θ]` is
`-i_θ L`, `i_θ (L x) = e_{J θbar} x` for an orthogonal `J`. -/
theorem complexContraction_comp_baseChange_lefschetz_zero (θ : ℂ ⊗[ℝ] V) :
    complexContraction 1 θ ∘ₗ (J.lefschetz 0).baseChange ℂ =
      complexWedgeLeft 0 (J.toLinearMap.baseChange ℂ (tmulConj V θ)) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' =>
    simp only [map_add, LinearMap.add_comp, h, h']
  | tmul c u =>
    refine LinearMap.ext fun x ↦ ?_
    have key := LinearMap.congr_fun
      (congrArg (LinearMap.baseChange ℂ) (koszulDifferential_comp_lefschetz_zero hJ u)) x
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at key
    simp only [LinearMap.comp_apply, complexContraction_tmul, LinearMap.smul_apply,
      tmulConj_tmul, LinearMap.baseChange_tmul, complexWedgeLeft_tmul, key]

/-- On `ℂ ⊗[ℝ] ⋀¹ V`, where `Λ` is zero so that the commutator `[Λ, e_θ]` is `Λ e_θ`,
`Λ (e_θ x) = i_{J θbar} x` for an orthogonal `J`. -/
theorem baseChange_dualLefschetz_zero_comp_complexWedgeLeft (θ : ℂ ⊗[ℝ] V) :
    (J.dualLefschetz 0).baseChange ℂ ∘ₗ complexWedgeLeft 1 θ =
      complexContraction 0 (J.toLinearMap.baseChange ℂ (tmulConj V θ)) := by
  induction θ using TensorProduct.inductionOn with
  | add θ θ' h h' =>
    simp only [map_add, LinearMap.comp_add, h, h']
  | tmul c u =>
    refine LinearMap.ext fun x ↦ ?_
    have key := LinearMap.congr_fun
      (congrArg (LinearMap.baseChange ℂ) (dualLefschetz_zero_comp_wedgeLeft hJ u)) x
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at key
    simp only [LinearMap.comp_apply, complexWedgeLeft_tmul, LinearMap.smul_apply, map_smul,
      tmulConj_tmul, LinearMap.baseChange_tmul, complexContraction_tmul, Complex.conj_conj, key]

/-- **`[Λ, e_{v^(1,0)}] = i i_{v^(0,1)}`** on `ℂ ⊗[ℝ] ⋀ᵏ⁺² V` for an orthogonal `J`: the
commutator of `Λ` with exterior multiplication by the `(1,0)`-part of a real vector `v` is `i`
times the contraction by its `(0,1)`-part. -/
theorem baseChange_dualLefschetz_comp_complexWedgeLeft_sub_holomorphicPart (v : V) (k : ℕ) :
    (J.dualLefschetz (k + 1)).baseChange ℂ ∘ₗ complexWedgeLeft (k + 2) (J.holomorphicPart v) -
        complexWedgeLeft k (J.holomorphicPart v) ∘ₗ (J.dualLefschetz k).baseChange ℂ =
      Complex.I • complexContraction (k + 1) (J.antiholomorphicPart v) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.congr_fun (baseChange_dualLefschetz_comp_complexWedgeLeft_sub hJ _ k) x,
    tmulConj_holomorphicPart, baseChange_antiholomorphicPart, antiholomorphicPart_apply_apply]
  simp [Complex.conj_I]

/-- **`[Λ, e_{v^(0,1)}] = -i i_{v^(1,0)}`** on `ℂ ⊗[ℝ] ⋀ᵏ⁺² V` for an orthogonal `J`: the
commutator of `Λ` with exterior multiplication by the `(0,1)`-part of a real vector `v` is `-i`
times the contraction by its `(1,0)`-part. -/
theorem baseChange_dualLefschetz_comp_complexWedgeLeft_sub_antiholomorphicPart (v : V) (k : ℕ) :
    (J.dualLefschetz (k + 1)).baseChange ℂ ∘ₗ
          complexWedgeLeft (k + 2) (J.antiholomorphicPart v) -
        complexWedgeLeft k (J.antiholomorphicPart v) ∘ₗ (J.dualLefschetz k).baseChange ℂ =
      -Complex.I • complexContraction (k + 1) (J.holomorphicPart v) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.congr_fun (baseChange_dualLefschetz_comp_complexWedgeLeft_sub hJ _ k) x,
    tmulConj_antiholomorphicPart, baseChange_holomorphicPart, holomorphicPart_apply_apply]
  simp [Complex.conj_I]

/-- **`[L, i_{v^(1,0)}] = i e_{v^(0,1)}`** on `ℂ ⊗[ℝ] ⋀ᵏ⁺¹ V` for an orthogonal `J`: the commutator
of `L` with the contraction by the `(1,0)`-part of a real vector `v` is `i` times exterior
multiplication by its `(0,1)`-part. -/
theorem baseChange_lefschetz_comp_complexContraction_sub_holomorphicPart (v : V) (k : ℕ) :
    (J.lefschetz k).baseChange ℂ ∘ₗ complexContraction k (J.holomorphicPart v) -
        complexContraction (k + 2) (J.holomorphicPart v) ∘ₗ (J.lefschetz (k + 1)).baseChange ℂ =
      Complex.I • complexWedgeLeft (k + 1) (J.antiholomorphicPart v) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.congr_fun (baseChange_lefschetz_comp_complexContraction_sub hJ _ k) x,
    tmulConj_holomorphicPart, baseChange_antiholomorphicPart, antiholomorphicPart_apply_apply]
  simp

/-- **`[L, i_{v^(0,1)}] = -i e_{v^(1,0)}`** on `ℂ ⊗[ℝ] ⋀ᵏ⁺¹ V` for an orthogonal `J`: the
commutator of `L` with the contraction by the `(0,1)`-part of a real vector `v` is `-i` times
exterior multiplication by its `(1,0)`-part. -/
theorem baseChange_lefschetz_comp_complexContraction_sub_antiholomorphicPart (v : V) (k : ℕ) :
    (J.lefschetz k).baseChange ℂ ∘ₗ complexContraction k (J.antiholomorphicPart v) -
        complexContraction (k + 2) (J.antiholomorphicPart v) ∘ₗ
          (J.lefschetz (k + 1)).baseChange ℂ =
      -Complex.I • complexWedgeLeft (k + 1) (J.holomorphicPart v) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.congr_fun (baseChange_lefschetz_comp_complexContraction_sub hJ _ k) x,
    tmulConj_antiholomorphicPart, baseChange_holomorphicPart, holomorphicPart_apply_apply]
  simp

/-- On `ℂ ⊗[ℝ] ⋀¹ V`, `Λ (e_{v^(1,0)} x) = i i_{v^(0,1)} x` for an orthogonal `J`: the commutator
`[Λ, e_{v^(1,0)}]` is `Λ e_{v^(1,0)}`, since `Λ` is zero on `ℂ ⊗[ℝ] ⋀¹ V`. -/
theorem baseChange_dualLefschetz_zero_comp_complexWedgeLeft_holomorphicPart (v : V) :
    (J.dualLefschetz 0).baseChange ℂ ∘ₗ complexWedgeLeft 1 (J.holomorphicPart v) =
      Complex.I • complexContraction 0 (J.antiholomorphicPart v) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.congr_fun (baseChange_dualLefschetz_zero_comp_complexWedgeLeft hJ _) x,
    tmulConj_holomorphicPart, baseChange_antiholomorphicPart, antiholomorphicPart_apply_apply]
  simp [Complex.conj_I]

/-- On `ℂ ⊗[ℝ] ⋀¹ V`, `Λ (e_{v^(0,1)} x) = -i i_{v^(1,0)} x` for an orthogonal `J`: the commutator
`[Λ, e_{v^(0,1)}]` is `Λ e_{v^(0,1)}`, since `Λ` is zero on `ℂ ⊗[ℝ] ⋀¹ V`. -/
theorem baseChange_dualLefschetz_zero_comp_complexWedgeLeft_antiholomorphicPart (v : V) :
    (J.dualLefschetz 0).baseChange ℂ ∘ₗ complexWedgeLeft 1 (J.antiholomorphicPart v) =
      -Complex.I • complexContraction 0 (J.holomorphicPart v) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.congr_fun (baseChange_dualLefschetz_zero_comp_complexWedgeLeft hJ _) x,
    tmulConj_antiholomorphicPart, baseChange_holomorphicPart, holomorphicPart_apply_apply]
  simp [Complex.conj_I]

/-- On `ℂ ⊗[ℝ] ⋀⁰ V`, `i_{v^(1,0)} (L x) = -i e_{v^(0,1)} x` for an orthogonal `J`: the commutator
`[L, i_{v^(1,0)}]` is `-i_{v^(1,0)} L`, since `i_{v^(1,0)}` is zero on `ℂ ⊗[ℝ] ⋀⁰ V`. -/
theorem complexContraction_comp_baseChange_lefschetz_zero_holomorphicPart (v : V) :
    complexContraction 1 (J.holomorphicPart v) ∘ₗ (J.lefschetz 0).baseChange ℂ =
      -Complex.I • complexWedgeLeft 0 (J.antiholomorphicPart v) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.congr_fun (complexContraction_comp_baseChange_lefschetz_zero hJ _) x,
    tmulConj_holomorphicPart, baseChange_antiholomorphicPart, antiholomorphicPart_apply_apply]
  simp

/-- On `ℂ ⊗[ℝ] ⋀⁰ V`, `i_{v^(0,1)} (L x) = i e_{v^(1,0)} x` for an orthogonal `J`: the commutator
`[L, i_{v^(0,1)}]` is `-i_{v^(0,1)} L`, since `i_{v^(0,1)}` is zero on `ℂ ⊗[ℝ] ⋀⁰ V`. -/
theorem complexContraction_comp_baseChange_lefschetz_zero_antiholomorphicPart (v : V) :
    complexContraction 1 (J.antiholomorphicPart v) ∘ₗ (J.lefschetz 0).baseChange ℂ =
      Complex.I • complexWedgeLeft 0 (J.holomorphicPart v) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.congr_fun (complexContraction_comp_baseChange_lefschetz_zero hJ _) x,
    tmulConj_antiholomorphicPart, baseChange_holomorphicPart, holomorphicPart_apply_apply]
  simp

end TauCeti.AlmostComplexStructure
