/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Decomposition
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.Algebra.Lie.CartanInvolution.DualBasis
import TauCeti.Algebra.Lie.UniversalEnveloping.Casimir
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Vectors finite under the enveloping centre and the twisted Casimir operator

Let `𝔤` be a Lie algebra over `K` spanned by a Lie algebra `L` over a subfield `k`, such as the
complexification of a real Lie algebra `L`. Let `θ` be an involution of `L` with fixed subalgebra
`𝔨`, let `B` be a nondegenerate form on `L` invariant under `θ` and `ad`, and let
`Δ = ∑ᵢ xᵢ zᵢ ∈ U(𝔤)` for a basis `x` of `L` and its dual basis `z` under the twisted form `B_θ`.

A finite-dimensional `𝔨`-stable space `W` of vectors finite under the centre `Z` of `U(𝔤)`, in any
`𝔤`-module, lies in a finite-dimensional space stable under `Δ`, namely `Z W`: up to a factor `2`,
`Δ` is a central element plus an element of `U(𝔨)`. For a real reductive group, `Δ` acts by an
elliptic operator, so this is the algebraic half of the regularity theorem for functions finite
under a maximal compact subgroup and under `Z`. In characteristic two the factor `2` cannot be
removed, but there `U(𝔤)` is finite over `Z`, so `W` generates a finite-dimensional module.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.exists_finiteDimensional_forall_sum_lie_lie_mem`.

## References

* Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), §8.
* A. Borel, *Automorphic Forms on SL₂(ℝ)*, Cambridge Tracts in Mathematics 130, 1997, §2.13.
-/

public section

open Finset Module Submodule

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra

variable {k K L 𝔤 M κ : Type*} [Field k] [Field K] [LieRing L] [LieAlgebra k L]
  [LieRing 𝔤] [LieAlgebra K 𝔤] [Module k 𝔤]
  [AddCommGroup M] [Module K M] [LieRingModule 𝔤 M] [LieModule K 𝔤 M]
  [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm k L} {θ : L ≃ₗ⁅k⁆ L}

/-- If `W` is stable under the fixed subalgebra of `θ`, then `Z W` is stable under the Casimir
element of the twisted form. -/
private theorem representation_sum_mul_dualBasis_mem_map₂ [Algebra k K] [IsScalarTower k K 𝔤]
    [NeZero (2 : K)] (hθ : Function.Involutive θ) (hBθ : ∀ x y, B (θ x) (θ y) = B x y)
    (hinv : B.lieInvariant L) (hQ : (θ.twistedForm B).Nondegenerate) (b : Basis κ k L)
    {j : L →ₗ[k] 𝔤} (hj : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆) (hspan : span K (Set.range j) = ⊤)
    {W : Submodule K M}
    (hW : ∀ x ∈ θ.toLieHom.fixedSubalgebra, ∀ w ∈ W, ⁅j x, w⁆ ∈ W) {v : M}
    (hv : v ∈ Submodule.map₂ (centralAction K 𝔤 M).toLinearMap ⊤ W) :
    representation K 𝔤 M (∑ i, ι K (j (b i)) * ι K (j ((θ.twistedForm B).dualBasis hQ b i))) v ∈
      Submodule.map₂ (centralAction K 𝔤 M).toLinearMap ⊤ W := by
  set c := (centralAction K 𝔤 M).toLinearMap
  set δ := ∑ i, ι K (j (b i)) * ι K (j ((θ.twistedForm B).dualBasis hQ b i))
  let S := ∑ i, ι K (j (b i + θ (b i))) * ι K (j ((θ.twistedForm B).dualBasis hQ b i +
    θ ((θ.twistedForm B).dualBasis hQ b i)))
  have hB : B.Nondegenerate := LieEquiv.nondegenerate_twistedForm_iff.1 hQ
  have hΩ := hinv.sum_ι_mul_ι_dualBasis_mem_center hB hj hspan b
  have hδ : (2 : K) • δ = (2 : K) • ∑ i, ι K (j (b i)) * ι K (j (B.dualBasis hB b i)) + S := by
    -- The identity holds in `𝔤 ⊗ 𝔤`, on which `k` acts, and is mapped to `U(𝔤)` by multiplication.
    let m : 𝔤 ⊗[K] 𝔤 →ₗ[K] _root_.UniversalEnvelopingAlgebra K 𝔤 := TensorProduct.lift
      ((LinearMap.mul K _).compl₁₂ (ι K : 𝔤 →ₗ⁅K⁆ _).toLinearMap (ι K : 𝔤 →ₗ⁅K⁆ _).toLinearMap)
    have hm (x y : 𝔤) : m (x ⊗ₜ y) = ι K x * ι K y := by simp [m]
    have h := congrArg m (LieEquiv.two_smul_sum_apply_dualBasis_twistedForm hθ hBθ hB
      (((TensorProduct.mk K 𝔤 𝔤).restrictScalars₁₂ k k).compl₁₂ j j) b)
    simpa only [m.map_add, map_nsmul, map_sum, LinearMap.compl₁₂_apply,
      LinearMap.restrictScalars₁₂_apply_apply, TensorProduct.mk_apply, hm,
      ofNat_smul_eq_nsmul K] using h
  have hS {w : M} (hw : w ∈ W) : representation K 𝔤 M S w ∈ W := by
    rw [map_sum, LinearMap.sum_apply]
    refine sum_mem fun i _ ↦ ?_
    rw [map_mul, mul_apply_eq_comp, representation_ι_apply, representation_ι_apply]
    exact hW _ (LieEquiv.add_apply_mem_fixedSubalgebra hθ _) _
      (hW _ (LieEquiv.add_apply_mem_fixedSubalgebra hθ _) _ hw)
  suffices h : Submodule.map₂ c ⊤ W ≤
      (Submodule.map₂ c ⊤ W).comap (representation K 𝔤 M δ) from h hv
  refine Submodule.map₂_le.2 fun z _ w hw ↦ ?_
  -- `2 δ (z w) = z (2 Ω) w + z (S w)`, with `z` and `Ω` central and `S w ∈ W`.
  have h2 : (2 : K) • representation K 𝔤 M δ (c z w) =
      c (z * (2 : K) • ⟨_, hΩ⟩) w + c z (representation K 𝔤 M S w) := by
    have hz : representation K 𝔤 M δ (c z w) = c z (representation K 𝔤 M δ w) := by
      simpa [c] using congr($(Commute.map (Subalgebra.mem_center_iff.1 z.property δ)
        (representation K 𝔤 M)) w)
    calc (2 : K) • representation K 𝔤 M δ (c z w)
        = c z (representation K 𝔤 M ((2 : K) • δ) w) := by simp only [hz, map_smul,
          LinearMap.smul_apply]
      _ = _ := by rw [hδ]; simp [c]
  refine Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ (two_ne_zero (α := K))).1 ?_)
  rw [h2]
  exact add_mem (Submodule.apply_mem_map₂ c Submodule.mem_top hw)
    (Submodule.apply_mem_map₂ c Submodule.mem_top (hS hw))

/-- Let `W` be a finite-dimensional space of vectors finite under the centre of `U(𝔤)`, stable under
the fixed subalgebra of the involution `θ` of a `k`-form `j : L → 𝔤`. Then `W` lies in a
finite-dimensional space stable under the Casimir operator `∑ᵢ xᵢ zᵢ` of the twisted form `B_θ`. -/
theorem exists_finiteDimensional_forall_sum_lie_lie_mem [Algebra k K] [IsScalarTower k K 𝔤]
    (hθ : Function.Involutive θ) (hBθ : ∀ x y, B (θ x) (θ y) = B x y)
    (hinv : B.lieInvariant L) (hQ : (θ.twistedForm B).Nondegenerate) (b : Basis κ k L)
    {j : L →ₗ[k] 𝔤} (hj : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆) (hspan : span K (Set.range j) = ⊤)
    {W : Submodule K M} [FiniteDimensional K W]
    (hW : ∀ x ∈ θ.toLieHom.fixedSubalgebra, ∀ w ∈ W, ⁅j x, w⁆ ∈ W)
    (hWc : ∀ w ∈ W, IsCenterFinite K 𝔤 w) :
    ∃ V : Submodule K M, FiniteDimensional K V ∧ W ≤ V ∧ ∀ v ∈ V,
      ∑ i, ⁅j (b i), ⁅j ((θ.twistedForm B).dualBasis hQ b i), v⁆⁆ ∈ V := by
  by_cases h2 : (2 : K) = 0
  · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : FiniteDimensional k L := .of_basis b
    have : FiniteDimensional K 𝔤 := .of_surjective (j.liftBaseChange K)
      (LinearMap.range_eq_top.1
        (by rw [LinearMap.range_liftBaseChange, LinearMap.coe_range, hspan]))
    refine ⟨LieSubmodule.lieSpan K 𝔤 (W : Set M),
      IsCenterFinite.finiteDimensional_lieSpan_of_charP 2 hWc, LieSubmodule.subset_lieSpan,
      fun v hv ↦ sum_mem fun i _ ↦ LieSubmodule.lie_mem _ (LieSubmodule.lie_mem _ hv)⟩
  have : NeZero (2 : K) := ⟨h2⟩
  refine ⟨Submodule.map₂ (centralAction K 𝔤 M).toLinearMap ⊤ W, Module.Finite.iff_fg.2
    (IsCenterFinite.fg_map₂_centralAction (Module.Finite.iff_fg.1 inferInstance) hWc),
    fun w hw ↦ ?_, fun v hv ↦ ?_⟩
  · simpa using Submodule.apply_mem_map₂ (centralAction K 𝔤 M).toLinearMap
      (Submodule.mem_top (x := 1)) hw
  · simpa [LinearMap.sum_apply] using
      representation_sum_mul_dualBasis_mem_map₂ hθ hBθ hinv hQ b hj hspan hW hv

end TauCeti.UniversalEnvelopingAlgebra
