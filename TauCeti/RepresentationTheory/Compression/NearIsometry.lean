/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.MonoidAlgebra.Star
public import TauCeti.Analysis.InnerProductSpace.NearIsometry.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Convolution
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Compression.Equivariance
import TauCeti.RepresentationTheory.ProjectionLoss
import TauCeti.RepresentationTheory.Unitary

/-!
# Near isometries from the second moment of a compression residual

Let `ρ` be a unitary representation of a group `G` on `T`, let `σ` be a unitary representation of
a subgroup `H` on `S`, and let `P : S → T` intertwine them: `ρ(h) P = P σ(h)` for `h ∈ H`. Extend
`σ` by zero to `G`. The *residual* of the compressions `P† ρ(g) P` is
`D(g) = P† ρ(g) P - σ(g)`. It vanishes when `P` is an isometry and the translates of its range by
different cosets of `H` are orthogonal to each other, and it satisfies `D(h g) = σ(h) D(g)`.

By this covariance, a bound for the second moment `∑ ‖D(g)‖²` over a finite region `Ω ⊇ H` gives a
bound with `#H` in the denominator at the identity. We draw two conclusions, in the Frobenius
(Hilbert–Schmidt) seminorm:

* `P† P - 1 = D(1)` is small, so `P` is a near isometry;
* if `e` is a self-adjoint idempotent of the group algebra of a finite group mapping to `G` and `Ω`
  is stable under right translation by that group, then `∑ e_t D(t)` is small. So `ρ(1 - e) P` is
  small as soon as the model trace `∑ (1 - e)_t tr σ(t)` is.

For two such idempotents, for finite groups with commuting images in `G`, it follows that
`ρ(e₀) ρ(e₁) P` is a near isometry with error `5ε`.

## Main results

* `Representation.card_mul_sq_frobenius_adjoint_comp_self_sub_one_le`: the bound for `P† P - 1`.
* `Representation.sq_frobenius_one_sub_asAlgebraHom_comp_le`: the bound for `(1 - ρ(e)) P`.
* `Representation.isNearIsometry_asAlgebraHom_comp_asAlgebraHom_comp`: the near isometry.

## References

This is the argument of `New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sub_one_sq_le`,
`New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le` and
`New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp` in
[`New/Spanning/Unfolding/Moments.lean`][moments] of lsernau/grh-lean, where `G` is a product of two
finite groups, `σ` is the action of a unipotent character and `ε = b⁻⁴`.

[moments]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean
-/

public section

open LinearMap Module TauCeti.UnitarilyInvariantSeminorm
open scoped InnerProductSpace

namespace Representation

variable {𝕜 G S T : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [FiniteDimensional 𝕜 S]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T] [FiniteDimensional 𝕜 T]
  {ρ : Representation 𝕜 G T} {H : Subgroup G} {σ : Representation 𝕜 H S} {P : S →ₗ[𝕜] T}

/-- If `P` intertwines a unitary representation `σ` of `H` with a representation `ρ` of `G`, then
`#H` times `‖P† P - 1‖²` is at most the second moment of the residual `P† ρ(g) P - σ(g)` over any
finite set that contains `H`. Here `σ` is extended by zero to `G`. The representation `ρ` need not
be unitary. -/
theorem card_mul_sq_frobenius_adjoint_comp_self_sub_one_le
    (hσ : ∀ h x, ‖σ h x‖ = ‖x‖) (hP : ∀ h : H, ρ h ∘ₗ P = P ∘ₗ σ h) {Ω : Finset G}
    (hH : (H : Set G) ⊆ Ω) :
    Nat.card H * frobenius 𝕜 S S (P.adjoint ∘ₗ P - 1) ^ 2 ≤
      ∑ g ∈ Ω, frobenius 𝕜 S S
        (P.adjoint ∘ₗ ρ g ∘ₗ P - Function.extend ((↑) : H → G) σ 0 g) ^ 2 := by
  have : Finite H := (Ω.finite_toSet.subset hH).to_subtype
  cases nonempty_fintype H
  -- At `h ∈ H` the residual is `(P† P - 1) σ(h)`, and `σ(h)` preserves the seminorm.
  have h_res (h : H) : frobenius 𝕜 S S
      (P.adjoint ∘ₗ ρ h ∘ₗ P - Function.extend ((↑) : H → G) σ 0 h) =
        frobenius 𝕜 S S (P.adjoint ∘ₗ P - 1) := by
    have h_factor : P.adjoint ∘ₗ ρ h ∘ₗ P - Function.extend ((↑) : H → G) σ 0 h =
        (P.adjoint ∘ₗ P - 1) ∘ₗ σ h := by
      rw [Subtype.coe_injective.extend_apply, hP, sub_comp, comp_assoc, End.one_eq_id, id_comp]
    rw [h_factor, ← frobenius_adjoint, adjoint_comp, σ.adjoint_eq_inv (hσ h),
      ← frobenius_adjoint (P.adjoint ∘ₗ P - 1)]
    exact frobenius_linearIsometry_comp ⟨σ h⁻¹, hσ h⁻¹⟩ _
  let incl : H ↪ G := ⟨(↑), Subtype.coe_injective⟩
  calc (Nat.card H : ℝ) * frobenius 𝕜 S S (P.adjoint ∘ₗ P - 1) ^ 2
    _ = ∑ h : H, frobenius 𝕜 S S
        (P.adjoint ∘ₗ ρ h ∘ₗ P - Function.extend ((↑) : H → G) σ 0 h) ^ 2 := by
      simp only [h_res, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = ∑ g ∈ Finset.univ.map incl, frobenius 𝕜 S S
        (P.adjoint ∘ₗ ρ g ∘ₗ P - Function.extend ((↑) : H → G) σ 0 g) ^ 2 := by
      rw [Finset.sum_map]
      simp only [incl, Function.Embedding.coeFn_mk]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun g hg ↦ by
        obtain ⟨h, -, rfl⟩ := Finset.mem_map.1 hg
        exact hH h.property) fun _ _ _ ↦ sq_nonneg _

/-- If the second moment of the residual over `Ω ⊇ H` is at most `#H ε² dim S`, then `P` is a near
isometry with error `ε`. -/
theorem isNearIsometry_of_sum_sq_frobenius_sub_extend_le
    (hσ : ∀ h x, ‖σ h x‖ = ‖x‖) (hP : ∀ h : H, ρ h ∘ₗ P = P ∘ₗ σ h) {Ω : Finset G}
    (hH : (H : Set G) ⊆ Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (h_moment : ∑ g ∈ Ω, frobenius 𝕜 S S
        (P.adjoint ∘ₗ ρ g ∘ₗ P - Function.extend ((↑) : H → G) σ 0 g) ^ 2 ≤
      Nat.card H * (ε ^ 2 * finrank 𝕜 S)) :
    P.IsNearIsometry ε := by
  have : Finite H := (Ω.finite_toSet.subset hH).to_subtype
  exact isNearIsometry_of_sq_frobenius_le hε <| le_of_mul_le_mul_left
    ((card_mul_sq_frobenius_adjoint_comp_self_sub_one_le hσ hP hH).trans h_moment)
    (Nat.cast_pos.2 Nat.card_pos)

/-- Let `e` be a self-adjoint idempotent of the group algebra of a finite group `K` with a
homomorphism `φ : K → G`, and let `Ω ⊇ H` be a finite set stable under right translation by `φ`.
Suppose that the second moment of the residual over `Ω` is at most `#H ε² dim S` and that the model
trace `∑ (1 - e)_t tr σ(φ t)` has real part at most `ε dim S`. Then `P` loses at most
`2 ε dim S` under the projection `ρ(e)`. -/
theorem sq_frobenius_one_sub_asAlgebraHom_comp_le {K : Type*} [Group K] [Fintype K]
    (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖) (hσ : ∀ h x, ‖σ h x‖ = ‖x‖)
    (hP : ∀ h : H, ρ h ∘ₗ P = P ∘ₗ σ h) (φ : K →* G) {e : MonoidAlgebra 𝕜 K}
    (he : IsStarProjection e) {Ω : Finset G} (hH : (H : Set G) ⊆ Ω)
    (hΩ : ∀ g ∈ Ω, ∀ t, g * φ t ∈ Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (h_moment : ∑ g ∈ Ω, frobenius 𝕜 S S
        (P.adjoint ∘ₗ ρ g ∘ₗ P - Function.extend ((↑) : H → G) σ 0 g) ^ 2 ≤
      Nat.card H * (ε ^ 2 * finrank 𝕜 S))
    (h_trace : RCLike.re (∑ t, (1 - e).coeff t *
        trace 𝕜 S (Function.extend ((↑) : H → G) σ 0 (φ t))) ≤ ε * finrank 𝕜 S) :
    frobenius 𝕜 S T ((1 - asAlgebraHom (ρ.comp φ) e) ∘ₗ P) ^ 2 ≤ 2 * ε * finrank 𝕜 S := by
  have : Finite H := (Ω.finite_toSet.subset hH).to_subtype
  have h_res := (he.one_sub.card_mul_sq_frobenius_sum_smul_le φ σ hσ hH hΩ fun h t ↦
    ρ.adjoint_comp_comp_sub_extend_mul_eq_of_intertwines H σ h (hρ _) (hσ _) P (hP h⁻¹)
      (φ t)).trans h_moment
  have h_loss := sq_frobenius_asAlgebraHom_comp_le_two_mul_of_weighted_residual (ρ.comp φ)
    (fun t v w ↦ (⟨ρ (φ t), hρ _⟩ : T →ₗᵢ[𝕜] T).inner_map_map v w) he.one_sub P
    (fun t ↦ Function.extend ((↑) : H → G) σ 0 (φ t)) hε h_trace
    (le_of_mul_le_mul_left h_res (Nat.cast_pos.2 Nat.card_pos))
  simpa only [map_sub, map_one] using h_loss

/-- Let `P` intertwine the unitary representations `σ` of `H` and `ρ` of `G`, and let `e₀`, `e₁` be
self-adjoint idempotents of the group algebras of two finite groups whose images in `G` commute.
Suppose that for `i = 0, 1` the second moment of the residual `P† ρ(g) P - σ(g)` over a finite set
`Ω i ⊇ H`, stable under right translation by the `i`-th group, is at most `#H ε² dim S`, and that
the model trace `∑ (1 - e i)_t tr σ(t)` has real part at most `ε dim S`. Then `ρ(e₀) ρ(e₁) P` is a
near isometry with error `5ε`: the map `P` contributes `ε` and each idempotent `2ε`. -/
theorem isNearIsometry_asAlgebraHom_comp_asAlgebraHom_comp {K : Fin 2 → Type*} [∀ i, Group (K i)]
    [∀ i, Fintype (K i)] (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖) (hσ : ∀ h x, ‖σ h x‖ = ‖x‖)
    (hP : ∀ h : H, ρ h ∘ₗ P = P ∘ₗ σ h) (φ : ∀ i, K i →* G)
    (hφ : ∀ s t, Commute (φ 0 s) (φ 1 t)) {e : ∀ i, MonoidAlgebra 𝕜 (K i)}
    (he : ∀ i, IsStarProjection (e i)) {Ω : Fin 2 → Finset G} (hH : ∀ i, (H : Set G) ⊆ Ω i)
    (hΩ : ∀ i, ∀ g ∈ Ω i, ∀ t, g * φ i t ∈ Ω i) {ε : ℝ} (hε : 0 ≤ ε)
    (h_moment : ∀ i, ∑ g ∈ Ω i, frobenius 𝕜 S S
        (P.adjoint ∘ₗ ρ g ∘ₗ P - Function.extend ((↑) : H → G) σ 0 g) ^ 2 ≤
      Nat.card H * (ε ^ 2 * finrank 𝕜 S))
    (h_trace : ∀ i, RCLike.re (∑ t, (1 - e i).coeff t *
        trace 𝕜 S (Function.extend ((↑) : H → G) σ 0 (φ i t))) ≤ ε * finrank 𝕜 S) :
    (asAlgebraHom (ρ.comp (φ 0)) (e 0) ∘ₗ asAlgebraHom (ρ.comp (φ 1)) (e 1) ∘ₗ
      P).IsNearIsometry (5 * ε) := by
  let p (i : Fin 2) : End 𝕜 T := asAlgebraHom (ρ.comp (φ i)) (e i)
  have hp (i : Fin 2) : (p i).IsSymmetricProjection :=
    isSymmetricProjection_asAlgebraHom _
      (fun t v w ↦ (⟨ρ (φ i t), hρ _⟩ : T →ₗᵢ[𝕜] T).inner_map_map v w)
      (MonoidAlgebra.coeff_inv_of_isSelfAdjoint (he i).isSelfAdjoint) (he i).isIdempotentElem
  have h_comm : Commute (p 0) (p 1) := by
    refine commute_asAlgebraHom_of_forall_commute _ (fun t ↦ ?_) _
    refine (commute_asAlgebraHom_of_forall_commute _ (fun s ↦ ?_) _).symm
    exact ((hφ s t).map ρ).symm
  have h_proj : (p 0 * p 1).IsSymmetricProjection :=
    ⟨IsIdempotentElem.mul_of_commute h_comm (hp 0).isIdempotentElem (hp 1).isIdempotentElem,
      (hp 0).isSymmetric.mul_of_commute (hp 1).isSymmetric h_comm⟩
  have h_loss (i : Fin 2) : frobenius 𝕜 S T ((1 - p i) ∘ₗ P) ^ 2 ≤ 2 * ε * finrank 𝕜 S :=
    sq_frobenius_one_sub_asAlgebraHom_comp_le hρ hσ hP (φ i) (he i) (hH i) (hΩ i) hε
      (h_moment i) (h_trace i)
  refine ((isNearIsometry_of_sum_sq_frobenius_sub_extend_le hσ hP (hH 0) hε
    (h_moment 0)).comp_of_isSymmetricProjection h_proj (δ := 4 * ε) ?_).mono (by linarith)
  linarith [sq_frobenius_one_sub_mul_comp_le (hp 0) (p 1) P, h_loss 0, h_loss 1]

end Representation
