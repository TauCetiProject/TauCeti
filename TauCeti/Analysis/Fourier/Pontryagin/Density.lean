/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.Fourier.CompactAbelian

/-!
# Density of the evaluation characters on a compact Pontryagin dual

The Pontryagin dual `PontryaginDual G` of a discrete abelian group `G` is compact, and the
evaluation characters `χ ↦ χ g`, `g ∈ G`, separate its points and are closed under conjugation.
By the Stone–Weierstrass theorem they therefore span a dense subspace of
`C(PontryaginDual G, ℂ)`. Consequently a closed subspace of `C(PontryaginDual G, ℂ)` containing
every evaluation character is everything, and a star homomorphism out of
`C(PontryaginDual G, ℂ)` into a C⋆-algebra is determined by its values on the evaluation
characters. This is the uniqueness statement for the spectral calculus of a unitary
representation of `G`.

## Main declarations

* `PontryaginDual.dense_span_evalBoundedContinuous`: the evaluation characters span a dense
  subspace of `C(PontryaginDual G, ℂ)`.
* `PontryaginDual.mem_of_isClosed_of_forall_evalBoundedContinuous_mem`: a closed subspace
  containing every evaluation character is everything.
* `PontryaginDual.starAlgHom_ext`: star homomorphisms out of `C(PontryaginDual G, ℂ)` into a
  C⋆-algebra agreeing on the evaluation characters are equal.
-/

public section

open scoped CStarAlgebra

namespace PontryaginDual

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- On the compact Pontryagin dual of a discrete abelian group, the evaluation characters span a
dense subspace of the continuous functions, by the Stone–Weierstrass theorem. -/
theorem dense_span_evalBoundedContinuous :
    Dense (Submodule.span ℂ (Set.range fun g : G => (evalBoundedContinuous g).toContinuousMap) :
      Set C(PontryaginDual (Multiplicative G), ℂ)) := by
  let A := Additive (_root_.PontryaginDual (Multiplicative G))
  let evalChar (g : G) : AddChar A Circle :=
    { toFun := fun ψ ↦ (Additive.toMul ψ) (Multiplicative.ofAdd g)
      map_zero_eq_one' := by simp [toMul_zero]
      map_add_eq_mul' := fun ψ₁ ψ₂ ↦ by rw [toMul_add]; exact (rfl) }
  have heval (g : G) (ψ : A) : evalChar g ψ = (Additive.toMul ψ) (Multiplicative.ofAdd g) := (rfl)
  let χ : AddChar G (AddChar A Circle) :=
    { toFun := evalChar
      map_zero_eq_one' := by ext ψ; simp [heval]
      map_add_eq_mul' := fun g₁ g₂ ↦ by ext ψ; simp [heval, ofAdd_add, _root_.map_mul] }
  have hcont (g : G) : Continuous (χ g) :=
    continuous_induced_rng.2 (TauCeti.PontryaginDual.continuous_coe_eval_const
      (Multiplicative.ofAdd g))
  have hsep : ∀ ψ : A, (∀ g : G, χ g ψ = 1) → ψ = 0 := fun ψ hψ ↦ by
    apply Additive.toMul.injective
    ext x
    exact congrArg Subtype.val (hψ (Multiplicative.toAdd x))
  -- `Additive` carries the identical topology as `PontryaginDual (Multiplicative G)`.
  let e : C(_root_.PontryaginDual (Multiplicative G), A) := ⟨Additive.ofMul, continuous_id⟩
  let Φ : C(A, ℂ) →ₗ[ℂ] C(_root_.PontryaginDual (Multiplicative G), ℂ) :=
    { toFun := fun f ↦ f.comp e
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hΦ_apply (f : C(A, ℂ)) (ψ : _root_.PontryaginDual (Multiplicative G)) :
      Φ f ψ = f (Additive.ofMul ψ) := (rfl)
  have hΦ_cont : Continuous Φ := ContinuousMap.continuous_precomp e
  have hΦ_surj : Function.Surjective Φ := fun f ↦ ⟨f.comp ⟨Additive.toMul, continuous_id⟩, rfl⟩
  have hdense := hΦ_surj.denseRange.dense_image hΦ_cont
    (TauCeti.dense_span_range_addCharContinuousMap χ hcont hsep)
  refine hdense.mono ?_
  rw [← Submodule.map_coe, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  refine ⟨g, ?_⟩
  ext ψ
  simp [hΦ_apply, χ, heval]

/-- A closed subspace of the continuous functions on the compact Pontryagin dual of a discrete
abelian group which contains every evaluation character is the whole space. -/
theorem mem_of_isClosed_of_forall_evalBoundedContinuous_mem
    {M : Submodule ℂ C(PontryaginDual (Multiplicative G), ℂ)}
    (hM : IsClosed (M : Set C(PontryaginDual (Multiplicative G), ℂ)))
    (h : ∀ g : G, (evalBoundedContinuous g).toContinuousMap ∈ M)
    (f : C(PontryaginDual (Multiplicative G), ℂ)) : f ∈ M := by
  have hle : closure (Submodule.span ℂ (Set.range fun g : G =>
      (evalBoundedContinuous g).toContinuousMap) : Set C(PontryaginDual (Multiplicative G), ℂ)) ⊆
      M :=
    closure_minimal (SetLike.coe_subset_coe.2 (Submodule.span_le.2 (Set.range_subset_iff.2 h))) hM
  exact hle ((dense_span_evalBoundedContinuous (G := G)).closure_eq ▸ Set.mem_univ f)

/-- A unital star homomorphism from the continuous functions on the compact Pontryagin dual of a
discrete abelian group into a C⋆-algebra is determined by its values on the evaluation
characters. -/
theorem starAlgHom_ext {A : Type*} [CStarAlgebra A]
    {φ ψ : C(PontryaginDual (Multiplicative G), ℂ) →⋆ₐ[ℂ] A}
    (h : ∀ g : G, φ (evalBoundedContinuous g).toContinuousMap =
      ψ (evalBoundedContinuous g).toContinuousMap) : φ = ψ :=
  StarAlgHom.ext <| mem_of_isClosed_of_forall_evalBoundedContinuous_mem
    (M := (StarAlgHom.equalizer φ ψ).toSubalgebra.toSubmodule)
    (isClosed_eq (map_continuous φ) (map_continuous ψ)) h

end PontryaginDual

