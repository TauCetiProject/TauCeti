/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Decomposition
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Star
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import TauCeti.Algebra.TypeAHeckeAlgebra.Star.InnerProduct

/-!
# Orthogonal Young decomposition of a symmetric Hecke representation

For a split type-A Hecke algebra with self-adjoint parameter, the central Young idempotents
act as orthogonal projections whenever the generators act symmetrically. Their ranges give
an orthogonal sum isometric to the carrier, with zero summands optionally omitted.
-/

public section

open scoped InnerProductSpace

namespace TauCeti.TypeAHeckeAlgebra

variable {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜ˣ} {n : ℕ}

section Seminormed

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {ρ : TypeAHeckeAlgebra 𝕜 q n →ₐ[𝕜] Module.End 𝕜 V}

/-- In a representation with symmetric generators, a central Young idempotent acts
as the orthogonal projection onto its range. -/
theorem isSymmetricProjection_rep_seminormalCentralIdempotent
    [Fact (IsSelfAdjoint (q : 𝕜))]
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : 𝕜) ^ 2) d ≠ 0)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric) (Λ : (n).Partition) :
    (ρ (seminormalCentralIdempotent hn Λ)).IsSymmetricProjection := by
  classical
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, seminormalCentralIdempotent_mul, ite_eq_left rfl]
  intro f g
  simpa only [star_seminormalCentralIdempotent] using inner_rep_star hρ
    (seminormalCentralIdempotent hn Λ) f g

/-- Distinct central Young projectors in a symmetric representation have orthogonal ranges. -/
theorem orthogonalFamily_range_rep_seminormalCentralIdempotent
    [Fact (IsSelfAdjoint (q : 𝕜))]
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : 𝕜) ^ 2) d ≠ 0)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric) :
    OrthogonalFamily 𝕜
      (fun Λ => LinearMap.range (ρ (seminormalCentralIdempotent hn Λ)))
      (fun Λ => Submodule.subtypeₗᵢ _) := by
  classical
  rintro Λ Μ hΛΜ ⟨_, ⟨f, rfl⟩⟩ ⟨_, ⟨g, rfl⟩⟩
  change ⟪ρ (seminormalCentralIdempotent hn Λ) f, ρ (seminormalCentralIdempotent hn Μ) g⟫_𝕜 = 0
  rw [(isSymmetricProjection_rep_seminormalCentralIdempotent hn hρ Λ).isSymmetric,
    ← mul_apply_eq_comp, ← map_mul, seminormalCentralIdempotent_mul, ite_eq_right hΛΜ,
    map_zero, LinearMap.zero_apply, inner_zero_right]

end Seminormed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {ρ : TypeAHeckeAlgebra 𝕜 q n →ₐ[𝕜] Module.End 𝕜 V}

open scoped Classical in
/-- The map taking a vector to its Young projections is an isometry onto the `PiLp 2`
sum of their ranges. Any projector that acts by zero may be omitted. -/
theorem exists_linearIsometryEquiv_piLp_range_rep_seminormalCentralIdempotent
    [Fact (IsSelfAdjoint (q : 𝕜))]
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : 𝕜) ^ 2) d ≠ 0)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric) (p : n.Partition → Prop)
    (hp : ∀ μ, ¬ p μ → ρ (seminormalCentralIdempotent hn μ) = 0) :
    ∃ E : V ≃ₗᵢ[𝕜] (PiLp 2 fun μ : {μ // p μ} =>
      LinearMap.range (ρ (seminormalCentralIdempotent hn μ.val))),
      ∀ v μ, (E v μ).val = ρ (seminormalCentralIdempotent hn μ.val) v := by
  classical
  let P (μ : {μ // p μ}) := ρ (seminormalCentralIdempotent hn μ.val)
  have hI := isInternal_range_rep_seminormalCentralIdempotent hn ρ p hp
  have ho : OrthogonalFamily 𝕜 (fun μ : {μ // p μ} => LinearMap.range (P μ))
      (fun _ => Submodule.subtypeₗᵢ _) :=
    (orthogonalFamily_range_rep_seminormalCentralIdempotent hn hρ).comp
      Subtype.val_injective
  let E := hI.isometryL2OfOrthogonalFamily ho
  have hcoord (f) : E f = WithLp.toLp 2 (fun Λ =>
      ⟨P Λ f, LinearMap.mem_range_self _ f⟩) := by
    apply E.symm.injective
    rw [E.symm_apply_apply,
      DirectSum.IsInternal.isometryL2OfOrthogonalFamily_symm_apply]
    exact (sum_rep_seminormalCentralIdempotent hn ρ p hp f).symm
  exact ⟨E, fun f Λ => by rw [hcoord]⟩

end TauCeti.TypeAHeckeAlgebra
