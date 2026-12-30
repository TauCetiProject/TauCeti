/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.SubgroupWeights
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Functional

/-!
# Lines stabilized by a subgroup without invariant functions

Let `N` be a closed subgroup of an affine group `G` over a field such that every function on `G`
invariant under right translation by `N` is constant, for instance a subgroup containing a Borel
subgroup of a reduced connected group. If `N` acts on a vector `v` of a representation of `G`
through a character `θ`, and some power `θ ^ n` with `n ≠ 0` extends to a character `χ` of `G`, then
`G` stabilizes the line spanned by `v`.

Indeed, let `d(g) = φ(g v)` for a linear functional `φ` with `φ(v) ≠ 0`. For every functional `ψ`,
the function `c(g) = ψ(g v)` transforms by `θ` under `N`, so `c * d ^ (n - 1) * χ⁻¹` is invariant
under `N`, hence constant. For `ψ = φ` the constant is not zero, so `d ^ (n - 1) * χ⁻¹` is a unit.
If `ψ(v) = 0`, the constant is zero, so `c = 0`.

For `θ = 1` this says that a vector fixed by `N` spans a line stable under `G`.

## Main declarations

* `Submodule.stabilizerHopfIdeal_span_singleton_eq_bot`: the stabilizer of the line is `G`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§5.1 and 11.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §§11 and 21.
-/

public section

open scoped TensorProduct
open TauCeti

universe u v w

namespace Submodule

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}
  {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M]

/-- Let `v` be a vector on which `N` acts through `θ`, let `χ` be a character of `G` extending
`θ ^ (m + 1)`, and suppose that `O(G)^N = k`. For linear functionals `ψ` and `φ` write
`c(g) = ψ(g v)` and `d(g) = φ(g v)`. Then `c * d ^ m * χ⁻¹` is the constant `ψ(v) * φ(v) ^ m`. -/
private theorem matrixCoefficient_mul_pow_mul_inv_eq_algebraMap {I : HopfIdeal k H}
    (hI : I.coinvariants = ⊥) {v : M} {θ : GroupLike k (H ⧸ I.toIdeal)}
    (hv : v ∈ I.weightSpace M θ) {m : ℕ} {χ : GroupLike k H}
    (hχ : (Bialgebra.Quotient.mkBialgHom I.toIdeal).mapGroupLike χ = θ ^ (m + 1))
    (ψ φ : Module.Dual k M) :
    Comodule.matrixCoefficient (R := k) (C := H) ψ v *
        (Comodule.matrixCoefficient (R := k) (C := H) φ v ^ m * (χ⁻¹).val) =
      algebraMap k H (ψ v * φ v ^ m) := by
  -- The coaction of `N` by right translation is an algebra map `Φ`. The tensor product of algebra
  -- maps is by definition that of the underlying linear maps, so `hΦ` holds by `rfl`.
  let Φ := (Algebra.TensorProduct.map (AlgHom.id k H) (Ideal.Quotient.mkₐ k I.toIdeal)).comp
    (Bialgebra.comulAlgHom k H)
  have hΦ (x : H) : Φ x =
      (Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap.lTensor H (Coalgebra.comul (R := k) x) := rfl
  have hc (ψ : Module.Dual k M) : Φ (Comodule.matrixCoefficient ψ v) =
      Comodule.matrixCoefficient ψ v ⊗ₜ[k] θ.val :=
    LinearMap.lTensor_comul_matrixCoefficient
      (LinearMap.mem_semiInvariants.mpr (HopfIdeal.mem_weightSpace.mp hv)) ψ
  have hχθ : Ideal.Quotient.mkₐ k I.toIdeal (χ⁻¹).val = (θ⁻¹ ^ (m + 1)).val := by
    rw [inv_pow, ← hχ, ← map_inv, BialgHom.val_mapGroupLike]
    exact (Bialgebra.Quotient.mkBialgHom_apply _ _).symm
  have hθ : θ.val * (θ.val ^ m * (θ⁻¹ ^ (m + 1)).val) = 1 := by
    rw [← mul_assoc, ← pow_succ', ← GroupLike.val_pow, ← GroupLike.val_mul, inv_pow,
      mul_inv_cancel, GroupLike.val_one]
  -- So the product is invariant under `N`, hence constant, with its value at the identity.
  have hinv : Comodule.matrixCoefficient (R := k) (C := H) ψ v *
      (Comodule.matrixCoefficient (R := k) (C := H) φ v ^ m * (χ⁻¹).val) ∈ I.coinvariants := by
    rw [HopfIdeal.coinvariants_eq_rightInvariants, AlgHom.mem_rightInvariants, ← hΦ, map_mul,
      map_mul, map_pow, hc, hc, hΦ, (χ⁻¹).isGroupLikeElem_val.comul_eq_tmul_self,
      LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, hχθ, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hθ]
  rw [hI] at hinv
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hinv
  have h := congrArg (Bialgebra.counitAlgHom k H) ha
  simp only [map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self_apply,
    Bialgebra.counitAlgHom_apply, Comodule.counit_matrixCoefficient,
    (χ⁻¹).isGroupLikeElem_val.counit_eq_one, mul_one] at h
  rw [← ha, h]

/-- **A line on which a subgroup without invariant functions acts through a character is stable.**
Let `I` cut out a closed subgroup `N` of an affine group `G` such that `O(G)^N = k`, and let `N` act
on the vector `v` of a representation of `G` through the character `θ`. If `θ ^ n` is the
restriction of a character `χ` of `G` for some `n ≠ 0`, then `G` stabilizes the line `k ∙ v`. -/
theorem stabilizerHopfIdeal_span_singleton_eq_bot {I : HopfIdeal k H} (hI : I.coinvariants = ⊥)
    {v : M} {θ : GroupLike k (H ⧸ I.toIdeal)} (hv : v ∈ I.weightSpace M θ) {n : ℕ} (hn : n ≠ 0)
    {χ : GroupLike k H} (hχ : (Bialgebra.Quotient.mkBialgHom I.toIdeal).mapGroupLike χ = θ ^ n) :
    (k ∙ v).stabilizerHopfIdeal H = ⊥ := by
  refine le_antisymm ((stabilizerHopfIdeal_le_iff _ ⊥).mpr fun ψ w hw ↦ ?_) bot_le
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hw
  rw [HopfIdeal.mem_bot]
  obtain rfl | hv0 := eq_or_ne v 0
  · rw [smul_zero, Comodule.matrixCoefficient_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨φ, hφ⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff k v).mp hv0)
  have hu : IsUnit (Comodule.matrixCoefficient (R := k) (C := H) φ v ^ m * (χ⁻¹).val) :=
    isUnit_of_mul_isUnit_right (x := Comodule.matrixCoefficient φ v) <| by
      rw [matrixCoefficient_mul_pow_mul_inv_eq_algebraMap hI hv hχ]
      exact (mul_ne_zero hφ (pow_ne_zero m hφ)).isUnit.map _
  have h0 := matrixCoefficient_mul_pow_mul_inv_eq_algebraMap hI hv hχ (ψ ∘ₗ (k ∙ v).mkQ) φ
  rw [LinearMap.comp_apply, mkQ_apply, (Quotient.mk_eq_zero _).mpr (mem_span_singleton_self v),
    map_zero, zero_mul, map_zero, hu.mul_left_eq_zero] at h0
  rw [Comodule.matrixCoefficient_smul, h0, smul_zero]

end Submodule
