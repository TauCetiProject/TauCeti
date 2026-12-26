/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Analysis.Normed.Field.ZPowers
import TauCeti.Topology.Algebra.PointTopology.Bounded

/-!
# Relatively compact powers of a point of a diagonalizable group

Let `G = Spec H` be an affine group over a commutative ring `k`, and let `E` be a
commutative `k`-algebra such that `E ⊗[k] H` is spanned by its group-like elements: `G` becomes
diagonalizable over `E`, as a group of multiplicative type does over an algebraic closure or a
splitting field. Let `K` be a proper normed field over `k`, such as `ℝ` or `ℚ_[p]`, and let
`ι : E →ₐ[k] Ω` be a `k`-algebra map to a normed division algebra `Ω` over `K`, such as `ℂ` or an
algebraic closure of `ℚ_[p]`.

For a `k`-point `γ` of `G`, this file proves that the powers `γⁿ`, `n ∈ ℤ`, have compact closure in
the group `G(K)` with its point topology exactly when every character `χ` of `G_E` takes a value
`χ(γ) ∈ Eˣ` with `‖ι (χ(γ))‖ = 1`
(`TauCeti.HopfAlgebra.isCompact_closure_zpowers_mapValue_iff_forall_norm_characterValue`).

Writing a coordinate function `f ∈ H` as a combination `1 ⊗ f = ∑ c_χ χ` of characters gives
`f(γⁿ) = ∑ c_χ χ(γ)ⁿ` after applying `ι`, which is bounded in `n` when every `χ(γ)` has norm one.
Conversely each character is a finite sum `χ = ∑ a_j ⊗ h_j`, so `χ(γ)ⁿ = ∑ a_j h_j(γⁿ)` is bounded
in `n ∈ ℤ` when the powers are relatively compact, and this forces `‖ι (χ(γ))‖ = 1`. Both steps
go through the criterion that a set of points is relatively compact exactly when every coordinate
function is bounded on it (`TauCeti.PointTopology.isCompact_closure_withConv_iff_forall_isBounded`).

Over `ℚ_[v]` this is the local half of the description of `l`-units of a torus by the valuations of
its character values.

## Main declarations

* `TauCeti.HopfAlgebra.isCompact_closure_zpowers_mapValue_iff_forall_norm_characterValue`: the
  powers of a rational point are relatively compact in `G(K)` exactly when all of its character
  values over `E` have norm one in `Ω`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), §2.2.3.
-/

public section

open WithConv TauCeti.PointTopology Bornology
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

variable {k H E K Ω : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing E] [Algebra k E] [NormedField K] [Algebra k K]
  [NormedDivisionRing Ω] [NormedAlgebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]

/-- Through a `k`-algebra map `ι : E →ₐ[k] Ω`, the values of a `k`-point `δ`, read in `K` and in the
base change to `E`, agree in `Ω`: for `f ∈ H`, `f(δ)` taken in `K` is `ι` of the value of `1 ⊗ f`
at the `E`-point of the base change. -/
private theorem algebraMap_ofConv_mapValue (ι : E →ₐ[k] Ω) (δ : WithConv (H →ₐ[k] k)) (f : H) :
    algebraMap K Ω ((AlgHom.mapValue (Algebra.ofId k K) δ).ofConv f) =
      ι ((AlgHom.baseChangePointsMulEquiv (K := E)
        (AlgHom.mapValue (Algebra.ofId k E) δ)).ofConv (1 ⊗ₜ[k] f)) := by
  rw [AlgHom.baseChangePointsMulEquiv_apply_ofConv, AlgHom.liftEquiv_tmul, one_smul]
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, Algebra.ofId_apply,
    AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

/-- The values of the `n`-th power of a `k`-point `γ`, read in `K`, are `ι` of the values at the
`n`-th power of the `E`-point of the base change. -/
private theorem algebraMap_ofConv_zpow_mapValue (ι : E →ₐ[k] Ω) (γ : WithConv (H →ₐ[k] k))
    (n : ℤ) (f : H) :
    algebraMap K Ω ((AlgHom.mapValue (Algebra.ofId k K) γ ^ n).ofConv f) =
      ι ((AlgHom.baseChangePointsMulEquiv (K := E)
        (AlgHom.mapValue (Algebra.ofId k E) γ) ^ n).ofConv (1 ⊗ₜ[k] f)) := by
  have hg : AlgHom.baseChangePointsMulEquiv (K := E) (AlgHom.mapValue (Algebra.ofId k E) γ) ^ n =
      AlgHom.baseChangePointsMulEquiv (K := E) (AlgHom.mapValue (Algebra.ofId k E) (γ ^ n)) := by
    rw [map_zpow, map_zpow]
  rw [hg, ← algebraMap_ofConv_mapValue (K := K), map_zpow]

/-- At a character `χ`, the `n`-th power of an `E`-point `g` takes the value `χ(g) ^ n`. -/
private theorem map_ofConv_zpow_groupLike (ι : E →ₐ[k] Ω) (g : WithConv (E ⊗[k] H →ₐ[E] E))
    (χ : GroupLike E (E ⊗[k] H)) (n : ℤ) :
    ι ((g ^ n).ofConv χ) = ι (χ.characterValue E g : E) ^ n := by
  rw [← GroupLike.val_characterValue, map_zpow]
  have h := congrArg Units.val (map_zpow (Units.map (ι : E →* Ω)) (χ.characterValue E g) n)
  rwa [Units.coe_map, Units.val_zpow_eq_zpow_val, Units.coe_map] at h

/-- If every coordinate function is bounded on the powers of `γ` in `G(K)`, every character value
of `γ` has norm one under `ι`: writing `χ = ∑ a_j ⊗ h_j`, the norms `‖ι (χ(γ))‖ ^ n` are bounded
uniformly in `n ∈ ℤ`. -/
private theorem norm_characterValue_eq_one_of_forall_isBounded (ι : E →ₐ[k] Ω)
    (γ : WithConv (H →ₐ[k] k))
    (hb : ∀ h : H, IsBounded ((fun x : WithConv (H →ₐ[k] K) ↦ x.ofConv h) ''
      (Subgroup.zpowers (AlgHom.mapValue (Algebra.ofId k K) γ) : Set (WithConv (H →ₐ[k] K)))))
    (χ : GroupLike E (E ⊗[k] H)) :
    ‖ι (χ.characterValue E (AlgHom.baseChangePointsMulEquiv
      (AlgHom.mapValue (Algebra.ofId k E) γ)) : E)‖ = 1 := by
  set g := AlgHom.baseChangePointsMulEquiv (K := E) (AlgHom.mapValue (Algebra.ofId k E) γ)
  have hbound (x : E ⊗[k] H) : ∃ C : ℝ, ∀ n : ℤ, ‖ι ((g ^ n).ofConv x)‖ ≤ C := by
    induction x using TensorProduct.inductionOn with
    | tmul a h =>
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hb h)
      refine ⟨‖ι a‖ * C, fun n ↦ ?_⟩
      have ha : a ⊗ₜ[k] h = a • ((1 : E) ⊗ₜ[k] h) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ha, map_smul, smul_eq_mul, map_mul, ← algebraMap_ofConv_zpow_mapValue (K := K), norm_mul,
        norm_algebraMap']
      exact mul_le_mul_of_nonneg_left (hC _ ⟨_, Subgroup.zpow_mem_zpowers _ n, rfl⟩)
        (norm_nonneg _)
    | add x y hx hy =>
      obtain ⟨C, hC⟩ := hx
      obtain ⟨D, hD⟩ := hy
      exact ⟨C + D, fun n ↦ by
        rw [map_add, map_add]
        exact (norm_add_le _ _).trans (add_le_add (hC n) (hD n))⟩
  obtain ⟨C, hC⟩ := hbound χ
  refine norm_eq_one_of_forall_norm_zpow_le (C := C)
    ((χ.characterValue E g).isUnit.map ι).ne_zero fun n ↦ ?_
  rw [← map_ofConv_zpow_groupLike]
  exact hC n

/-- If `E ⊗[k] H` is spanned by characters and every character value of `γ` has norm one under
`ι`, every coordinate function is bounded on the powers of `γ` in `G(K)`: writing
`1 ⊗ f = ∑ c_χ χ`, the norm of `f(γⁿ)` is at most `∑ ‖ι c_χ‖`. -/
private theorem isBounded_of_forall_norm_characterValue_eq_one
    (hH : Subcoalgebra.groupLikeSetSpan (R := E) (C := E ⊗[k] H) Set.univ = ⊤)
    (ι : E →ₐ[k] Ω) (γ : WithConv (H →ₐ[k] k))
    (hχ : ∀ χ : GroupLike E (E ⊗[k] H), ‖ι (χ.characterValue E (AlgHom.baseChangePointsMulEquiv
      (AlgHom.mapValue (Algebra.ofId k E) γ)) : E)‖ = 1) (f : H) :
    IsBounded ((fun x : WithConv (H →ₐ[k] K) ↦ x.ofConv f) ''
      (Subgroup.zpowers (AlgHom.mapValue (Algebra.ofId k K) γ) : Set (WithConv (H →ₐ[k] K)))) := by
  have hspan := (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top (R := E)
    (C := E ⊗[k] H)).mp hH
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hspan ▸ Submodule.mem_top : (1 : E) ⊗ₜ[k] f ∈ Submodule.span E _)
  refine isBounded_iff_forall_norm_le.mpr ⟨c.sum fun _ a ↦ ‖ι a‖, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  rw [← norm_algebraMap' Ω, algebraMap_ofConv_zpow_mapValue ι γ n f, ← hc, Finsupp.sum, map_sum,
    map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
  rw [map_smul, smul_eq_mul, map_mul, map_ofConv_zpow_groupLike, norm_mul, norm_zpow, hχ χ,
    one_zpow, mul_one]

/-- **Relatively compact powers by character values.** Let `G = Spec H` be an affine group over
`k` that becomes diagonalizable over `E`, that is, `E ⊗[k] H` is spanned by its group-like
elements, the characters of `G_E`. Let `K` be a proper normed field over `k` and `ι : E →ₐ[k] Ω`
a `k`-algebra map to a normed division algebra over `K`. The powers of a `k`-point `γ` have
compact closure in `G(K)` exactly when every character value `χ(γ) ∈ Eˣ` satisfies
`‖ι (χ(γ))‖ = 1`. -/
theorem isCompact_closure_zpowers_mapValue_iff_forall_norm_characterValue [ProperSpace K]
    (hH : Subcoalgebra.groupLikeSetSpan (R := E) (C := E ⊗[k] H) Set.univ = ⊤)
    (ι : E →ₐ[k] Ω) (γ : WithConv (H →ₐ[k] k)) :
    IsCompact (closure (Subgroup.zpowers (AlgHom.mapValue (Algebra.ofId k K) γ) :
        Set (WithConv (H →ₐ[k] K)))) ↔
      ∀ χ : GroupLike E (E ⊗[k] H), ‖ι (χ.characterValue E (AlgHom.baseChangePointsMulEquiv
        (AlgHom.mapValue (Algebra.ofId k E) γ)) : E)‖ = 1 := by
  rw [isCompact_closure_withConv_iff_forall_isBounded]
  exact ⟨norm_characterValue_eq_one_of_forall_isBounded ι γ,
    isBounded_of_forall_norm_characterValue_eq_one hH ι γ⟩

end TauCeti.HopfAlgebra
