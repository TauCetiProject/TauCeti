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
import TauCeti.Algebra.Lie.InvariantForm.DualBasis
import TauCeti.Algebra.Lie.UniversalEnveloping.CenterFinite
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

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

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra

variable {k K L 𝔤 M κ : Type*} [Field k] [Field K] [LieRing L] [LieAlgebra k L]
  [LieRing 𝔤] [LieAlgebra K 𝔤] [Module k 𝔤]
  [AddCommGroup M] [Module K M] [LieRingModule 𝔤 M] [LieModule K 𝔤 M]
  [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm k L} {θ : L ≃ₗ⁅k⁆ L}

section Generators

variable [Algebra k (_root_.UniversalEnvelopingAlgebra K 𝔤)]
  {φ : L →ₗ⁅k⁆ _root_.UniversalEnvelopingAlgebra K 𝔤} {j : L →ₗ[k] 𝔤}

/-- The Casimir element of an invariant form on a `k`-form `L` of `𝔤` is central in `U(𝔤)`. -/
private theorem sum_mul_dualBasis_mem_center (hφ : ∀ x, φ x = ι K (j x))
    (hspan : span K (Set.range j) = ⊤) (hB : B.Nondegenerate) (hinv : B.lieInvariant L)
    (b : Basis κ k L) :
    ∑ i, φ (b i) * φ (B.dualBasis hB b i) ∈
      Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K 𝔤) := by
  refine (mem_center_iff_forall_lie_ι K _).2 fun x ↦ ?_
  have hx : x ∈ span K (Set.range j) := hspan ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    rw [← hφ, commute_iff_lie_eq.1 (hinv.commute_sum_map_mul_map_dualBasis hB φ b x).symm]
  | zero => rw [map_zero, lie_zero]
  | add x y _ _ hx hy => rw [map_add, lie_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, lie_smul, hx, smul_zero]

/-- If `W` is stable under the fixed subalgebra of `θ`, then `Z W` is stable under the Casimir
element of the twisted form. -/
private theorem representation_sum_mul_dualBasis_mem_map₂ [NeZero (2 : K)]
    (hφ : ∀ x, φ x = ι K (j x)) (hθ : Function.Involutive θ)
    (hBθ : ∀ x y, B (θ x) (θ y) = B x y) (hB : B.Nondegenerate)
    (hQ : (θ.twistedForm B).Nondegenerate) (b : Basis κ k L)
    (hΩ : ∑ i, φ (b i) * φ (B.dualBasis hB b i) ∈
      Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K 𝔤)) {W : Submodule K M}
    (hW : ∀ x ∈ θ.toLieHom.fixedSubalgebra, ∀ w ∈ W, ⁅j x, w⁆ ∈ W) {v : M}
    (hv : v ∈ Submodule.map₂ (centralAction K 𝔤 M).toLinearMap ⊤ W) :
    representation K 𝔤 M (∑ i, φ (b i) * φ ((θ.twistedForm B).dualBasis hQ b i)) v ∈
      Submodule.map₂ (centralAction K 𝔤 M).toLinearMap ⊤ W := by
  set c := (centralAction K 𝔤 M).toLinearMap
  set δ := ∑ i, φ (b i) * φ ((θ.twistedForm B).dualBasis hQ b i)
  let S := ∑ i, φ (b i + θ (b i)) * φ ((θ.twistedForm B).dualBasis hQ b i +
    θ ((θ.twistedForm B).dualBasis hQ b i))
  have hδ : 2 • δ = 2 • ∑ i, φ (b i) * φ (B.dualBasis hB b i) + S := by
    let f : L →ₗ[k] L →ₗ[k] _root_.UniversalEnvelopingAlgebra K 𝔤 :=
      (LinearMap.mul k _).compl₁₂ (φ : L →ₗ[k] _) (φ : L →ₗ[k] _)
    exact LieEquiv.two_smul_sum_apply_dualBasis_twistedForm hθ hBθ hB f b
  have hS {w : M} (hw : w ∈ W) : representation K 𝔤 M S w ∈ W := by
    rw [map_sum, LinearMap.sum_apply]
    refine sum_mem fun i _ ↦ ?_
    rw [map_mul, mul_apply_eq_comp, hφ, hφ, representation_ι_apply, representation_ι_apply]
    exact hW _ (LieEquiv.add_apply_mem_fixedSubalgebra hθ _) _
      (hW _ (LieEquiv.add_apply_mem_fixedSubalgebra hθ _) _ hw)
  suffices h : Submodule.map₂ c ⊤ W ≤
      (Submodule.map₂ c ⊤ W).comap (representation K 𝔤 M δ) from h hv
  refine Submodule.map₂_le.2 fun z _ w hw ↦ ?_
  -- `2 δ (z w) = z (2 Ω) w + z (S w)`, with `z` and `Ω` central and `S w ∈ W`.
  have h2 : (2 : K) • representation K 𝔤 M δ (c z w) =
      c (z * 2 • ⟨_, hΩ⟩) w + c z (representation K 𝔤 M S w) := by
    have hz : Commute (representation K 𝔤 M δ) (representation K 𝔤 M z) :=
      Commute.map (Subalgebra.mem_center_iff.1 z.property δ) (representation K 𝔤 M)
    have h1 : c z w = representation K 𝔤 M z w := by simp [c]
    rw [h1, ← mul_apply_eq_comp, hz.eq, mul_apply_eq_comp, ← map_smul, two_smul,
      ← two_nsmul, ← LinearMap.smul_apply, ← map_nsmul, hδ]
    simp [c]
  refine Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ (two_ne_zero (α := K))).1 ?_)
  rw [h2]
  exact add_mem (Submodule.apply_mem_map₂ c Submodule.mem_top hw)
    (Submodule.apply_mem_map₂ c Submodule.mem_top (hS hw))

end Generators

/-- In positive characteristic, `U(𝔤)` is finite over its centre, so a finite-dimensional space of
vectors finite under the centre lies in a finite-dimensional submodule. -/
private theorem exists_finiteDimensional_forall_lie_mem_of_charP [FiniteDimensional K 𝔤] (p : ℕ)
    [Fact p.Prime] [CharP K p] {W : Submodule K M} [FiniteDimensional K W]
    (hWc : ∀ w ∈ W, IsCenterFinite K 𝔤 w) :
    ∃ V : Submodule K M, FiniteDimensional K V ∧ W ≤ V ∧ ∀ x : 𝔤, ∀ v ∈ V, ⁅x, v⁆ ∈ V := by
  let r := (representation K 𝔤 M).toLinearMap
  let c := (centralAction K 𝔤 M).toLinearMap
  have hWfg : W.FG := Module.Finite.iff_fg.1 inferInstance
  obtain ⟨s, hs⟩ := (moduleFinite_over_center K 𝔤 p).fg_top
  have hWle : W ≤ Submodule.map₂ c ⊤ W := fun w hw ↦ by
    simpa [c] using Submodule.apply_mem_map₂ c (Submodule.mem_top (x := 1)) hw
  -- `U(𝔤) W` is contained in the span of the finitely many translates `s (Z W)`.
  have hle : Submodule.map₂ r ⊤ W ≤ Submodule.map₂ r (span K s) (Submodule.map₂ c ⊤ W) := by
    refine Submodule.map₂_le.2 fun u hu' w hw ↦ ?_
    clear hu'
    replace hw := hWle hw
    have hu : u ∈ span (Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K 𝔤))
      (s : Set (_root_.UniversalEnvelopingAlgebra K 𝔤)) := hs ▸ Submodule.mem_top
    induction hu using Submodule.span_induction generalizing w with
    | mem u hu => exact Submodule.apply_mem_map₂ r (Submodule.subset_span hu) hw
    | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
    | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply]; exact add_mem (hu w hw) (hv w hw)
    | smul z u _ hu =>
      have hz : r (z • u) w = r u (c z w) := by
        simp [r, c, Subalgebra.smul_def, ← mul_apply_eq_comp, ← map_mul,
          Subalgebra.mem_center_iff.1 z.property u]
      have hzw : Submodule.map₂ c ⊤ W ≤ (Submodule.map₂ c ⊤ W).comap (c z) :=
        Submodule.map₂_le.2 fun z' _ w hw ↦ by
          simpa [c] using Submodule.apply_mem_map₂ c (Submodule.mem_top (x := z * z')) hw
      exact hz ▸ hu _ (hzw hw)
  refine ⟨Submodule.map₂ r ⊤ W, ?_, fun w hw ↦ ?_, fun x v hv ↦ ?_⟩
  · have : FiniteDimensional K (Submodule.map₂ r (span K s) (Submodule.map₂ c ⊤ W)) :=
      Module.Finite.iff_fg.2 ((Submodule.fg_span s.finite_toSet).map₂ r
        (IsCenterFinite.fg_map₂_centralAction hWfg hWc))
    exact Submodule.finiteDimensional_of_le hle
  · simpa [r] using Submodule.apply_mem_map₂ r (Submodule.mem_top (x := 1)) hw
  · have h : Submodule.map₂ r ⊤ W ≤ (Submodule.map₂ r ⊤ W).comap (LieModule.toEnd K 𝔤 M x) :=
      Submodule.map₂_le.2 fun u _ w hw ↦ by
        simpa [r] using Submodule.apply_mem_map₂ r (Submodule.mem_top (x := ι K x * u)) hw
    exact h hv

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
    have : FiniteDimensional K 𝔤 := by
      refine ⟨hspan ▸ Submodule.fg_def.2 ⟨Set.range (j ∘ b),
        Set.finite_range _, (Submodule.span_mono (Set.range_comp_subset_range _ _)).antisymm
          (Submodule.span_le.2 ?_)⟩⟩
      rintro _ ⟨x, rfl⟩
      rw [← b.sum_repr x, map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨V, hV, hWV, h⟩ := exists_finiteDimensional_forall_lie_mem_of_charP 2 hWc
    exact ⟨V, hV, hWV, fun v hv ↦ sum_mem fun i _ ↦ h _ _ (h _ _ hv)⟩
  have : NeZero (2 : K) := ⟨h2⟩
  have hB : B.Nondegenerate := LieEquiv.nondegenerate_twistedForm_iff.1 hQ
  let _ : Algebra k (_root_.UniversalEnvelopingAlgebra K 𝔤) :=
    Algebra.compHom _ (algebraMap k K)
  have : IsScalarTower k K (_root_.UniversalEnvelopingAlgebra K 𝔤) :=
    .of_algebraMap_eq' rfl
  let φ : L →ₗ⁅k⁆ _root_.UniversalEnvelopingAlgebra K 𝔤 :=
    { (ι K : 𝔤 →ₗ⁅K⁆ _).toLinearMap.restrictScalars k ∘ₗ j with
      map_lie' {x y} := by simp [hj] }
  have hφ (x : L) : φ x = ι K (j x) := rfl
  refine ⟨Submodule.map₂ (centralAction K 𝔤 M).toLinearMap ⊤ W, Module.Finite.iff_fg.2
    (IsCenterFinite.fg_map₂_centralAction (Module.Finite.iff_fg.1 inferInstance) hWc),
    fun w hw ↦ ?_, fun v hv ↦ ?_⟩
  · simpa using Submodule.apply_mem_map₂ (centralAction K 𝔤 M).toLinearMap
      (Submodule.mem_top (x := 1)) hw
  · simpa [hφ, LinearMap.sum_apply] using
      representation_sum_mul_dualBasis_mem_map₂ hφ hθ hBθ hB hQ b
        (sum_mul_dualBasis_mem_center hφ hspan hB hinv b) hW hv

end TauCeti.UniversalEnvelopingAlgebra
