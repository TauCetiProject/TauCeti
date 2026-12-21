/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.LocallyAnalyticRepresentations.CharacterSpace
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Pi

/-!
# Parabolic character directions on a diagonal torus

Write a continuous additive character of the diagonal torus as a tuple of characters of `Kˣ`
using `TauCeti.continuousAddHomPiEquiv`. For a block map `b`, Ding's space
`Hom_{P,g′}(T(K), E)` consists of the characters that are smooth up to a character of the
block determinants. We use the tuple model of `TauCeti.parabolicAddHom` and prove its
equivalence with this condition on functions on the torus. Over a finite extension of `ℚ_p`
the test is equality of the logarithmic derivatives within each block.

For the maximal parabolic at `j`, the two block determinants give exactly the tuples in
the range of `TauCeti.blockTuple`. These directions belong to the parabolic character space
and are fixed by permutations within the two blocks. Thus they can be used unchanged when
moving a refinement to an endpoint in Ding's comparison argument.

## References

* Yiwen Ding, *p-adic Hodge parameters in the crystabelline representations of GL_n*,
  Publ. Math. IHÉS 142 (2025), Corollary 2.15, (2.21) and proof of Theorem 3.21, pp. 49–50.
-/

public section

namespace TauCeti

open Set

variable {ι κ : Type*}

section Characters

variable (G R M : Type*) [CommMonoid G] [TopologicalSpace G] [Semiring R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M]

/-- Additive characters which are smooth up to twists by the block determinants. The fibres
of `b` index the coordinates in each block. For `G = Kˣ` and `R = M = E` this is the tuple
description of `Hom_{P,g′}(T(K), E)`. -/
def parabolicAddHom (b : ι → κ) : Submodule R (ι → continuousAddHom (Additive G) R M) :=
  Submodule.pi univ (fun _ ↦ (locallyConstantAddHom (Additive G) R M).comap
    (continuousAddHom (Additive G) R M).subtype) ⊔
      LinearMap.range (LinearMap.funLeft R (continuousAddHom (Additive G) R M) b)

/-- The parabolic space is the sum of the smooth tuples and the block-constant tuples. -/
theorem parabolicAddHom_def (b : ι → κ) :
    parabolicAddHom G R M b =
      Submodule.pi univ (fun _ ↦ (locallyConstantAddHom (Additive G) R M).comap
        (continuousAddHom (Additive G) R M).subtype) ⊔
          LinearMap.range (LinearMap.funLeft R (continuousAddHom (Additive G) R M) b) :=
  (rfl)

variable {G R M}

/-- Reindexing by a map preserving every block preserves the parabolic character space.
In particular this applies to the Weyl group of the Levi. -/
theorem funLeft_mem_parabolicAddHom {b : ι → κ} {f : ι → ι} (hf : b ∘ f = b)
    {ψ : ι → continuousAddHom (Additive G) R M} (hψ : ψ ∈ parabolicAddHom G R M b) :
    LinearMap.funLeft R _ f ψ ∈ parabolicAddHom G R M b := by
  rw [parabolicAddHom_def] at hψ ⊢
  simpa only [hf] using Submodule.funLeft_mem_pi_sup_range_funLeft _ b f hψ

/-- A character given by a block tuple evaluates on the two block determinants. The
formula includes the empty blocks at either end. -/
theorem continuousAddHomPiEquiv_symm_blockTuple_apply {n j : ℕ}
    (a c : continuousAddHom (Additive G) R M) (t : Fin n → G) :
    ((continuousAddHomPiEquiv (fun _ : Fin n ↦ Additive G) R M).symm
        (blockTuple R _ n j (a, c))).val (fun i ↦ Additive.ofMul (t i)) =
      a.val (Additive.ofMul (∏ i with i.val < j, t i)) +
        c.val (Additive.ofMul (∏ i with j ≤ i.val, t i)) := by
  rw [continuousAddHomPiEquiv_symm_apply, ofMul_prod, ofMul_prod, map_sum, map_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < j)]
  simp only [not_lt]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i hi ↦ by rw [blockTuple_apply_of_lt _ (Finset.mem_filter.mp hi).2])
    (Finset.sum_congr rfl fun i hi ↦ by rw [blockTuple_apply_of_le _ (Finset.mem_filter.mp hi).2])

/-- The character directions `H_j` are contained in the parabolic space for the two blocks
before and from `j`, including the boundary cases when one block is empty. -/
theorem range_blockTuple_le_parabolicAddHom (n j : ℕ) :
    LinearMap.range (blockTuple R (continuousAddHom (Additive G) R M) n j) ≤
      parabolicAddHom G R M (fun i : Fin n ↦ decide (i.val < j)) := by
  rw [parabolicAddHom_def, range_blockTuple_eq_range_funLeft]
  exact le_sup_right

/-- The character of the full torus belongs to the parabolic space precisely when it differs
from a continuous character of the block determinants by a locally constant function. -/
theorem mem_parabolicAddHom_iff [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
    (b : ι → κ) (ψ : ι → continuousAddHom (Additive G) R M) :
    ψ ∈ parabolicAddHom G R M b ↔
      ∃ χ : continuousAddHom (κ → Additive G) R M, IsLocallyConstant fun t : ι → Additive G ↦
        ((continuousAddHomPiEquiv (fun _ : ι ↦ Additive G) R M).symm ψ).val t -
          χ.val (fun k ↦ Additive.ofMul (∏ i with b i = k, (t i).toMul)) := by
  let _ := Fintype.ofFinite κ
  rw [parabolicAddHom_def,
    (continuousAddHomPiEquiv (fun _ : κ ↦ Additive G) R M).symm.surjective.exists]
  simp only [ofMul_prod, ofMul_toMul, ← continuousAddHomPiEquiv_symm_funLeft_apply,
    ← Pi.sub_def, ← FunLike.coe_sub]
  constructor
  · intro hψ
    obtain ⟨s, hs, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hψ
    refine ⟨u, ?_⟩
    rw [map_add, Submodule.coe_add, add_sub_cancel_right,
      isLocallyConstant_continuousAddHomPiEquiv_symm_iff]
    exact fun i ↦ mem_locallyConstantAddHom.mp (hs i trivial)
  · rintro ⟨u, hu⟩
    -- The difference is continuous by local constancy, even without continuous negation.
    let e := continuousAddHomPiEquiv (fun _ : ι ↦ Additive G) R M
    let s : continuousAddHom (ι → Additive G) R M :=
      ⟨(e.symm ψ).val - (e.symm (LinearMap.funLeft R _ b u)).val,
        mem_continuousAddHom.mpr hu.continuous⟩
    refine Submodule.mem_sup.mpr ⟨e s, ?_, _, LinearMap.mem_range_self _ u, ?_⟩
    · have hs := (isLocallyConstant_continuousAddHomPiEquiv_symm_iff (e s)).mp
        (by rw [e.symm_apply_apply]; exact hu)
      exact fun i _ ↦ mem_locallyConstantAddHom.mpr (hs i)
    · apply e.symm.injective
      rw [map_add, e.symm_apply_apply]
      exact Subtype.ext (sub_add_cancel _ _)

end Characters

section Padic

variable (p : ℕ) [Fact p.Prime]
  (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]
  (E : Type*) [Field E] [Algebra ℚ_[p] E] [TopologicalSpace E] [IsTopologicalRing E]
  [ContinuousSMul ℚ_[p] E] [T2Space E]

/-- Over a finite extension of `ℚ_p`, the smooth summand is the coordinatewise kernel of
the logarithmic derivative. This identifies the space with the one in the dimension formula
`finrank_pi_ker_addLogDeriv_sup_range_funLeft`. -/
theorem parabolicAddHom_units_eq (b : ι → κ) :
    parabolicAddHom Kˣ E E b =
      Submodule.pi univ (fun _ ↦ LinearMap.ker (addLogDeriv p K E)) ⊔
        LinearMap.range (LinearMap.funLeft E (continuousAddHom (Additive Kˣ) E E) b) := by
  rw [parabolicAddHom_def, ker_addLogDeriv]

/-- A torus character is smooth up to block determinant twists if and only if its logarithmic
derivatives agree within every block. -/
theorem mem_parabolicAddHom_units_iff (b : ι → κ) (ψ : ι → continuousAddHom (Additive Kˣ) E E) :
    ψ ∈ parabolicAddHom Kˣ E E b ↔
      ∀ i j, b i = b j → addLogDeriv p K E (ψ i) = addLogDeriv p K E (ψ j) := by
  rw [parabolicAddHom_units_eq p, Submodule.mem_pi_sup_range_funLeft_iff]
  simp only [LinearMap.mem_ker, map_sub, sub_eq_zero]

end Padic

end TauCeti
