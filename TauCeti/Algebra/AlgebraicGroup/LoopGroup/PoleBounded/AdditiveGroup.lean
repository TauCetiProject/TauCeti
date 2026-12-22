/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.PoleBounded.IndAffine
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Pole-bounded loops of the additive group

For `𝔾ₐ = Spec k[x]`, with `k[x] = SymmetricAlgebra k k` and `x = ι k k 1`, a loop is a Laurent
series `f = g (x)` (`TauCeti.AdditiveGroup.gaPointsMulEquiv`), and its inverse is `-f`. This
file computes the pieces of pole-bounded loops for two presentations, and compares these.

* For the generator `x`, the piece `LG_(≤N)(R)` is the lattice `X^(-N) R⟦X⟧`.
* For the generators `x, x²`, a loop lies in the piece of level `1` exactly when
  `f = a₋₁ X⁻¹ + a₀ + a₁ X + ⋯` with `a₋₁² = 0`: the piece is `Spec k[a₋₁, a₀, a₁, …] ⧸ (a₋₁²)`.
  Its representing algebra `poleBoundedAlgebra k ![x, x²] 1` is therefore not reduced when `k` is
  nonzero, although `𝔾ₐ` is smooth: the pieces of an ind-affine presentation need not be reduced,
  and depend on the presentation.
* The piece of level `N` for `x` lies in the piece of level `2 * N` for `x, x²`, and the piece of
  level `N` for `x, x²` lies in the piece of level `N` for `x`. The first shift is needed: over a
  nonzero ring, the loop `X^(-N)` lies in the piece of level `M` for `x, x²` only if `2 * N ≤ M`.
  So the pieces differ at each level `N > 0`, but the two presentations have the same colimit, and
  the comparison of the colimits preserves the underlying loop.

## Main results

* `TauCeti.AdditiveGroup.poleBoundedLoopsEquivLattice`: `LG_(≤N)(R) ≃ X^(-N) R⟦X⟧` for the
  generator `x`.
* `TauCeti.AdditiveGroup.mem_poleBoundedLoops_ι_sq_iff`: the piece of level `1` for `x, x²`.
* `TauCeti.AdditiveGroup.not_isReduced_poleBoundedAlgebra_ι_sq`: its representing algebra is not
  reduced.
* `TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_single_mem_poleBoundedLoops_ι_iff` and
  `TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_single_mem_poleBoundedLoops_ι_sq_iff`: the levels of
  the loop `X^(-N)` in the two presentations.
* `TauCeti.AdditiveGroup.not_poleBoundedLoops_ι_subset_ι_sq`: the pieces of level `N > 0` differ.
* `CategoryTheory.Limits.IsColimit.poleBoundedColimitComparison_ι_ι_sq_hom_app`: the comparison
  of the colimits of the two presentations.
-/

public section

open HahnSeries WithConv TauCeti.LaurentSeries TauCeti.HopfAlgebra SymmetricAlgebra
open scoped LaurentSeries PowerSeries DualNumber

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

namespace AdditiveGroup

section Generators

variable {k : Type*} [CommSemiring k]

/-- The generator `x` generates `k[x]`. -/
theorem adjoin_range_ι : Algebra.adjoin k (Set.range ![ι k k 1]) = ⊤ :=
  adjoin_eq_top_of_ι_one_mem ⟨0, rfl⟩

/-- The generators `x, x²` generate `k[x]`. -/
theorem adjoin_range_ι_sq : Algebra.adjoin k (Set.range ![ι k k 1, ι k k 1 ^ 2]) = ⊤ :=
  adjoin_eq_top_of_ι_one_mem ⟨0, rfl⟩

end Generators

variable {k : Type*} [CommRing k]

variable {R : Type*} [CommRing R] [Algebra k R]

/-- The inverse of a loop `f` of `𝔾ₐ` is `-f`. -/
private theorem inv_ofConv_ι_one (g : WithConv (SymmetricAlgebra k k →ₐ[k] R⸨X⸩)) :
    g⁻¹.ofConv (ι k k 1) = -g.ofConv (ι k k 1) := by
  rw [← toAdd_gaPointsMulEquiv, ← toAdd_gaPointsMulEquiv, toAdd_gaPointsMulEquiv_inv]

/-- For the generator `x` of `𝔾ₐ`, a loop lies in `LG_(≤N)(R)` exactly when it sends `x` into
`X^(-N) R⟦X⟧`. -/
theorem mem_poleBoundedLoops_ι_iff {N : ℕ} {g : WithConv (SymmetricAlgebra k k →ₐ[k] R⸨X⸩)} :
    g ∈ poleBoundedLoops k ![ι k k 1] R N ↔ g.ofConv (ι k k 1) ∈ lattice R R (-N) := by
  simp only [mem_poleBoundedLoops_iff, Fin.forall_fin_one, Matrix.cons_val_zero,
    inv_ofConv_ι_one, neg_mem_iff, and_self]

variable (k R) in
/-- For the generator `x` of `𝔾ₐ`, the piece `LG_(≤N)(R)` is the lattice `X^(-N) R⟦X⟧`, through
the value of a loop at `x`. -/
noncomputable def poleBoundedLoopsEquivLattice (N : ℕ) :
    poleBoundedLoops k ![ι k k 1] R N ≃ lattice R R (-N) :=
  (gaPointsMulEquiv.toEquiv.trans Multiplicative.toAdd).subtypeEquiv fun g ↦ by
    rw [mem_poleBoundedLoops_ι_iff, Equiv.trans_apply, MulEquiv.toEquiv_eq_coe,
      MulEquiv.coe_toEquiv, toAdd_gaPointsMulEquiv]

@[simp]
theorem coe_poleBoundedLoopsEquivLattice_apply {N : ℕ} (g : poleBoundedLoops k ![ι k k 1] R N) :
    (poleBoundedLoopsEquivLattice k R N g : R⸨X⸩) = g.val.ofConv (ι k k 1) := by
  simp [poleBoundedLoopsEquivLattice]

/-- For the generators `x, x²` of `𝔾ₐ`, a loop `f` lies in `LG_(≤N)(R)` exactly when `f` and `f²`
lie in `X^(-N) R⟦X⟧`. -/
theorem mem_poleBoundedLoops_ι_sq_iff_mem_and_sq_mem {N : ℕ}
    {g : WithConv (SymmetricAlgebra k k →ₐ[k] R⸨X⸩)} :
    g ∈ poleBoundedLoops k ![ι k k 1, ι k k 1 ^ 2] R N ↔
      g.ofConv (ι k k 1) ∈ lattice R R (-N) ∧ g.ofConv (ι k k 1) ^ 2 ∈ lattice R R (-N) := by
  simp only [mem_poleBoundedLoops_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_pow, inv_ofConv_ι_one, neg_mem_iff, neg_sq, and_self]

/-- **The piece of level `1` for the generators `x, x²` of `𝔾ₐ`.** A loop `f` lies in it exactly
when `f = a₋₁ X⁻¹ + a₀ + a₁ X + ⋯` with `a₋₁² = 0`. -/
theorem mem_poleBoundedLoops_ι_sq_iff {g : WithConv (SymmetricAlgebra k k →ₐ[k] R⸨X⸩)} :
    g ∈ poleBoundedLoops k ![ι k k 1, ι k k 1 ^ 2] R 1 ↔
      g.ofConv (ι k k 1) ∈ lattice R R (-1) ∧ (g.ofConv (ι k k 1)).coeff (-1) ^ 2 = 0 := by
  rw [mem_poleBoundedLoops_ι_sq_iff_mem_and_sq_mem, Nat.cast_one]
  -- A series `f ∈ X⁻¹ R⟦X⟧` has `f² ∈ X⁻¹ R⟦X⟧` exactly when its coefficient of `X⁻¹` squares
  -- to `0`.
  exact and_congr_right fun hf ↦ by
    simpa only [sq, Int.reduceNeg, Int.reduceAdd] using mul_mem_lattice_add_one_iff hf hf

variable (k R) in
/-- The piece of level `N` of `𝔾ₐ` for the generators `x, x²` lies in the piece of level `N` for
the generator `x`. -/
theorem poleBoundedLoops_ι_sq_subset_ι (N : ℕ) :
    poleBoundedLoops k ![ι k k 1, ι k k 1 ^ 2] R N ⊆ poleBoundedLoops k ![ι k k 1] R N :=
  fun _ hg ↦ mem_poleBoundedLoops_ι_iff.2 (mem_poleBoundedLoops_ι_sq_iff_mem_and_sq_mem.1 hg).1

variable (k R) in
/-- The piece of level `N` of `𝔾ₐ` for the generator `x` lies in the piece of level `2 * N` for the
generators `x, x²`. -/
theorem poleBoundedLoops_ι_subset_ι_sq (N : ℕ) :
    poleBoundedLoops k ![ι k k 1] R N ⊆ poleBoundedLoops k ![ι k k 1, ι k k 1 ^ 2] R (2 * N) := by
  intro g hg
  rw [mem_poleBoundedLoops_ι_iff] at hg
  refine mem_poleBoundedLoops_ι_sq_iff_mem_and_sq_mem.2 ⟨lattice_antitone (by omega) hg, ?_⟩
  rw [sq]
  exact lattice_antitone (by omega) (mul_mem_lattice hg hg)

/-- Over a nonzero ring `R`, the loop `X^(-N)` of `𝔾ₐ` lies in the piece of level `M` for the
generator `x` exactly when `N ≤ M`. -/
theorem gaPointsMulEquiv_symm_single_mem_poleBoundedLoops_ι_iff [Nontrivial R] {N M : ℕ} :
    (gaPointsMulEquiv (R := k)).symm (Multiplicative.ofAdd (single (-(N : ℤ)) (1 : R))) ∈
      poleBoundedLoops k ![ι k k 1] R M ↔ N ≤ M := by
  rw [mem_poleBoundedLoops_ι_iff, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd,
    single_mem_lattice_iff]
  simp

/-- Over a nonzero ring `R`, the loop `X^(-N)` of `𝔾ₐ` lies in the piece of level `M` for the
generators `x, x²` exactly when `2 * N ≤ M`. So for `N > 0` it lies in the piece of level `2 * N`,
but not in the piece of level `N`, which contains it for the generator `x`. -/
theorem gaPointsMulEquiv_symm_single_mem_poleBoundedLoops_ι_sq_iff [Nontrivial R] {N M : ℕ} :
    (gaPointsMulEquiv (R := k)).symm (Multiplicative.ofAdd (single (-(N : ℤ)) (1 : R))) ∈
      poleBoundedLoops k ![ι k k 1, ι k k 1 ^ 2] R M ↔ 2 * N ≤ M := by
  rw [mem_poleBoundedLoops_ι_sq_iff_mem_and_sq_mem, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd, sq,
    single_mul_single, one_mul, single_mem_lattice_iff, single_mem_lattice_iff]
  simp only [one_ne_zero, false_or]
  omega

/-- For `N > 0`, the pieces of level `N` for the generator `x` and for the generators `x, x²` of
`𝔾ₐ` differ over every nonzero ring `R`: the loop `X^(-N)` lies in the first only. -/
theorem not_poleBoundedLoops_ι_subset_ι_sq [Nontrivial R] {N : ℕ} (hN : 0 < N) :
    ¬ poleBoundedLoops k ![ι k k 1] R N ⊆ poleBoundedLoops k ![ι k k 1, ι k k 1 ^ 2] R N := by
  intro h
  have := gaPointsMulEquiv_symm_single_mem_poleBoundedLoops_ι_sq_iff.1
    (h (gaPointsMulEquiv_symm_single_mem_poleBoundedLoops_ι_iff.2 le_rfl))
  omega

/-- **The piece of level `1` for `x, x²` is not reduced.** Over a nonzero ring `k`, the algebra
representing the pole-bounded loops of level `1` of `𝔾ₐ` for the generators `x, x²` is not
reduced: the coefficient `a₋₁` of the universal loop is a nonzero element with `a₋₁² = 0`. It is
nonzero because the loop `ε X⁻¹` over the dual numbers `k[ε]` lies in the piece. -/
theorem not_isReduced_poleBoundedAlgebra_ι_sq [Nontrivial k] :
    ¬ IsReduced (poleBoundedAlgebra k ![ι k k 1, ι k k 1 ^ 2] 1) := by
  intro hred
  have hx := adjoin_range_ι_sq (k := k)
  -- The universal loop has nilpotent, hence zero, coefficient `a₋₁`.
  have h0 : ((poleBoundedEquiv _ hx _ 1 (AlgHom.id k _)).val.ofConv (ι k k 1)).coeff (-1) = 0 :=
    IsReduced.eq_zero _
      ⟨2, (mem_poleBoundedLoops_ι_sq_iff.1 (poleBoundedEquiv _ hx _ 1 (AlgHom.id k _)).property).2⟩
  -- The loop `ε X⁻¹` over `k[ε]` lies in the piece.
  let g : WithConv (SymmetricAlgebra k k →ₐ[k] (k[ε])⸨X⸩) :=
    (gaPointsMulEquiv (R := k)).symm (Multiplicative.ofAdd (single (-1) (DualNumber.eps : k[ε])))
  have hgι : g.ofConv (ι k k 1) = single (-1) (DualNumber.eps : k[ε]) :=
    gaPointsMulEquiv_symm_apply_ι _
  have hg : g ∈ poleBoundedLoops k ![ι k k 1, ι k k 1 ^ 2] (k[ε]) 1 := by
    rw [mem_poleBoundedLoops_ι_sq_iff, hgι, coeff_single_same, sq, DualNumber.eps_mul_eps]
    exact ⟨single_mem_lattice (by norm_num) _, rfl⟩
  -- By naturality, its classifying map sends `a₋₁` to `ε`; it also sends it to `0`.
  have hφ := poleBoundedEquiv_comp_apply _ hx
    ((poleBoundedEquiv _ hx (k[ε]) 1).symm ⟨g, hg⟩) (AlgHom.id k _) (ι k k 1)
  rw [AlgHom.comp_id, Equiv.apply_symm_apply, hgι] at hφ
  have hε := congrArg (fun f ↦ f.coeff (-1)) hφ
  simp only [coeff_single_same, map_coeff, h0, map_zero] at hε
  simpa using congrArg TrivSqZeroExt.snd hε

end AdditiveGroup

end TauCeti

namespace CategoryTheory.Limits.IsColimit

open TauCeti.AdditiveGroup

universe u

variable {k : Type u} [CommRing k]

/-- **The ind-affine presentations of the loop group of `𝔾ₐ` for `x` and for `x, x²`.** The
comparison of the colimits of the two presentations sends the class of a loop `g` at level `N` for
`x` to the class of `g` at level `2 * N` for `x, x²`. In general the class at level `N` does not
exist for `x, x²`: see `not_poleBoundedLoops_ι_subset_ι_sq`. -/
theorem poleBoundedColimitComparison_ι_ι_sq_hom_app
    {c : Cocone (poleBoundedSchemePoints ![ι k k 1] adjoin_range_ι)} (hc : IsColimit c)
    {d : Cocone (poleBoundedSchemePoints ![ι k k 1, ι k k 1 ^ 2] adjoin_range_ι_sq)}
    (hd : IsColimit d) (N : ℕ) (R : CommAlgCat.{u} k)
    (g : WithConv (SymmetricAlgebra k k →ₐ[k] R⸨X⸩))
    (hg : g ∈ poleBoundedLoops k ![ι k k 1] R N) :
    (poleBoundedColimitComparison hc hd).hom.app R ((c.ι.app N).app R
        (((poleBoundedSchemePointsIso ![ι k k 1] adjoin_range_ι).inv.app N).app R ⟨g, hg⟩)) =
      (d.ι.app (2 * N)).app R
        (((poleBoundedSchemePointsIso ![ι k k 1, ι k k 1 ^ 2] adjoin_range_ι_sq).inv.app
          (2 * N)).app R ⟨g, poleBoundedLoops_ι_subset_ι_sq k R N hg⟩) :=
  poleBoundedColimitComparison_hom_app_inv_apply hc hd hg _

end CategoryTheory.Limits.IsColimit
