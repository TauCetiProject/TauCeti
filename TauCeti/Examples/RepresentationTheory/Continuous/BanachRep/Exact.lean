/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RepresentationTheory.Continuous.BanachRep.Exact
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Diagonal

/-!
# The strict exact structure on Banach representations: a monomorphism that is not an inflation

Checks for `TauCeti.BanachRep.exactStructure`, whose inflations are the injective morphisms with
closed range (`TauCeti.BanachRep.exactStructure_isInflation_iff`).

On the Banach space `c₀ = C₀(I, 𝕜)` of null families over an infinite discrete index type, with
the trivial action of a monoid `G`, the diagonal operator `T` of a null family `d` with nonzero
entries is an injective morphism, hence a monomorphism, but it is not an inflation. Its range
is dense, since it contains every unit vector
(`ZeroAtInftyContinuousMap.denseRange_diagonalCLM`), and it is not closed, since it misses `d`
itself: the only family `x` with `x i * d i = d i` for all `i` is the constant family `1`, which
is not null. So the sequence `0 → c₀ → c₀ → c₀ / T(c₀) → 0` is not a conflation: an exact structure
whose inflations were all the monomorphisms would admit it, and the algebraic quotient
`c₀ / T(c₀)` is not even Hausdorff.

The standard instance is `I = ℕ` and `d n = c ^ n` for a scalar `c` with `0 < ‖c‖ < 1`, for
instance `T(x)_n = p ^ n x_n` over `ℚ_p`.

## Main declarations

* `TauCeti.BanachRepExactChecks.mono_and_not_isInflation_of_hom_eq_diagonalCLM`: the diagonal
  operator of a null family with nonzero entries on an infinite index type is a monomorphism of
  trivial Banach representations that is not an inflation.
* `TauCeti.BanachRepExactChecks.exists_mono_not_isInflation`: over every complete nontrivially
  normed field and for every topological monoid, some monomorphism of Banach representations is
  not an inflation.

## References

* J.-M. Fontaine, *Presque `C_p`-représentations*, Documenta Mathematica, Extra Volume Kato
  (2003), 285–385, §1.2.
* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), §2.1.
-/

public noncomputable section

open CategoryTheory Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace TauCeti.BanachRepExactChecks

open BanachRep

universe u

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (G : Type*) [Monoid G]
  [TopologicalSpace G] {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

/-- **A dense injection on `c₀` is not an inflation.** On an infinite discrete index type `I`,
the diagonal operator of a null family `d` with nonzero entries, acting on `C₀(I, 𝕜)` with the
trivial action of `G`, is a monomorphism of Banach representations but not an inflation of
`TauCeti.BanachRep.exactStructure`: its range is not closed. -/
theorem mono_and_not_isInflation_of_hom_eq_diagonalCLM [Infinite I] {d : C₀(I, 𝕜)}
    (hd : ∀ i, d i ≠ 0)
    {f : BanachRep.of (ContinuousRep.trivial G 𝕜 C₀(I, 𝕜)) ⟶
      BanachRep.of (ContinuousRep.trivial G 𝕜 C₀(I, 𝕜))}
    (hf : f.hom = diagonalCLM d.toBCF) : Mono f ∧ ¬exactStructure.IsInflation f := by
  have hreg (i : I) : IsRightRegular (d i) := (IsRegular.of_ne_zero (hd i)).right
  refine ⟨mono_of_injective _ (hf ▸ diagonalCLM_injective hreg), fun h ↦ ?_⟩
  rw [exactStructure_isInflation_iff, hf] at h
  exact not_isClosed_range_diagonalCLM_toBCF hreg h.2

/-- **Monomorphisms need not be inflations.** Over every complete nontrivially normed field and
for every topological monoid `G`, the trivial representation of `G` on `c₀ = C₀(ℕ, 𝕜)` has an
endomorphism that is a monomorphism but not an inflation: the diagonal operator
`T(x)_n = c ^ n x_n` for any `c` with `0 < ‖c‖ < 1`. -/
theorem exists_mono_not_isInflation :
    ∃ (X : BanachRep.{u} 𝕜 G) (f : X ⟶ X), Mono f ∧ ¬exactStructure.IsInflation f := by
  obtain ⟨c, hc₀, hc₁⟩ := NormedField.exists_norm_lt_one 𝕜
  have hd : Tendsto (fun n : ℕ ↦ c ^ n) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc₁
  let d : C₀(ℕ, 𝕜) := mkOfDiscrete (fun n ↦ c ^ n) hd
  exact ⟨BanachRep.of (ContinuousRep.trivial G 𝕜 C₀(ℕ, 𝕜)),
    ⟨diagonalCLM d.toBCF, fun _ _ ↦ by simp⟩,
    mono_and_not_isInflation_of_hom_eq_diagonalCLM G
      (fun n ↦ by
        rw [show d n = c ^ n from congrFun (coe_mkOfDiscrete _ hd) n]
        exact pow_ne_zero n (norm_pos_iff.1 hc₀)) rfl⟩

/-- Over `ℚ_p`, the operator `T(x)_n = p ^ n x_n` on `c₀` with the trivial action is not an
inflation. -/
example (p : ℕ) [Fact p.Prime] {d : C₀(ℕ, ℚ_[p])} (hd : ∀ n, d n = (p : ℚ_[p]) ^ n)
    {f : BanachRep.of (ContinuousRep.trivial G ℚ_[p] C₀(ℕ, ℚ_[p])) ⟶
      BanachRep.of (ContinuousRep.trivial G ℚ_[p] C₀(ℕ, ℚ_[p]))}
    (hf : f.hom = diagonalCLM d.toBCF) : ¬exactStructure.IsInflation f :=
  (mono_and_not_isInflation_of_hom_eq_diagonalCLM G (fun n ↦ by
    rw [hd]
    exact pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) hf).2

end TauCeti.BanachRepExactChecks
