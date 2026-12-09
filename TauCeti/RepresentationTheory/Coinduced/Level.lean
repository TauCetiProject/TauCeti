/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import Mathlib.GroupTheory.DoubleCoset

/-!
# Evaluation on character levels in coinduced representations

Let `φ : H →* G` and let `ρ` be a representation of `H` on `V`. A coinduced function satisfies
`f (φ h * g) = ρ h (f g)`. In the character weight space for a subgroup `K` it also satisfies
`f (g * k) = χ k • f g`. Thus its values at representatives of `φ(H) \ G / K` determine it.
Evaluation gives a linear injection into one copy of `V` for each double coset.
Conversely, `Representation.sum_apply_mem_coindV` builds coinduced functions from `V`: if
`h ∈ S g` exactly when `g⁻¹ * (φ h * r) ∈ K`, then `g ↦ ∑ h ∈ S g, ρ h v` lies in `coindV φ ρ`.
The finite-dimensional consequences are in
`TauCeti.RepresentationTheory.Coinduced.FiniteLevel`.

No topology, finiteness of stabilizers, or injectivity of `φ` is required. In particular the
result applies before imposing smoothness on coinduced functions, and hence to spaces of smooth
algebraic modular forms of character level.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6.
* [ShortProof]: grh-lean, https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`,
  `grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean`
  (`New.finite_levelSpace_smoothFormRep`). The finiteness statement follows this source;
  the proof here uses Mathlib's coinduction and the existing character weight spaces.
* `Representation.sum_apply_mem_coindV` is ported from a helper of `New.trace_eq_weighted_sum`
  in `src/Lib/Shimura/TraceFormula/DefiniteTrace.lean` of the community Riemann hypothesis
  repository (https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`,
  Apache 2.0, descending from grh-lean).
-/

public section

namespace Representation

section Evaluation

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G]
  [AddCommMonoid V] [Module R V]
  (ρ : Representation R H V) (φ : H →* G) {K : Subgroup G} (χ : K →* R)
  (c : DoubleCoset.Quotient (φ.range : Set G) K → G)

/-- Evaluation of a coinduced function of character level at a family of double coset
representatives. This is injective when `c` represents every class. -/
def weightSpaceCoindEval :
    weightSpace ((coind φ ρ).comp K.subtype) χ →ₗ[R]
      (DoubleCoset.Quotient (φ.range : Set G) K → V) :=
  LinearMap.pi fun q ↦ (LinearMap.proj (c q)).comp
    ((coindV φ ρ).subtype.comp
      (weightSpace ((coind φ ρ).comp K.subtype) χ).subtype)

/-- Evaluation at `q` is the value of the underlying function at `c q`. -/
-- Evaluate before `MonoidHom.coe_range` normalizes the dependent double coset index type.
@[simp↓]
theorem weightSpaceCoindEval_apply
    (f : weightSpace ((coind φ ρ).comp K.subtype) χ)
    (q : DoubleCoset.Quotient (φ.range : Set G) K) :
    weightSpaceCoindEval ρ φ χ c f q = f.val.val (c q) := (rfl)

/-- Two coinduced functions of the same character level agree if they agree at representatives
of every double coset. -/
theorem weightSpace_coind_ext
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q)
    {f g : weightSpace ((coind φ ρ).comp K.subtype) χ}
    (hfg : ∀ q, f.val.val (c q) = g.val.val (c q)) : f = g := by
  have hf := mem_weightSpace_coind_comp_subtype_iff.mp f.property
  have hg := mem_weightSpace_coind_comp_subtype_iff.mp g.property
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨a, ⟨h, rfl⟩, k, hk, hx⟩ :=
    DoubleCoset.eq.mp (hc (DoubleCoset.mk φ.range K x))
  rw [hx, hf ⟨k, hk⟩, hg ⟨k, hk⟩]
  rw [f.val.property, g.val.property, hfg]

/-- Evaluation on double coset representatives is injective on the character level of a
coinduced representation. -/
theorem weightSpaceCoindEval_injective
    (hc : ∀ q, DoubleCoset.mk φ.range K (c q) = q) :
    Function.Injective (weightSpaceCoindEval ρ φ χ c) := by
  intro f g hfg
  exact weightSpace_coind_ext ρ φ χ c hc fun q ↦ congrFun hfg q

end Evaluation

section Sum

variable {R H G V : Type*} [CommSemiring R] [Group H] [Group G] [AddCommMonoid V] [Module R V]
  {φ : H →* G} {ρ : Representation R H V} {K : Subgroup G}

/-- Let `S g` be finite sets of elements of `H` with `h ∈ S g ↔ g⁻¹ * (φ h * r) ∈ K`. Then for
every `v ∈ V` the function `g ↦ ∑ h ∈ S g, ρ h v` is equivariant along `φ`. -/
theorem sum_apply_mem_coindV (r : G) (S : G → Finset H)
    (h_mem_S : ∀ (g : G) (h : H), h ∈ S g ↔ g⁻¹ * (φ h * r) ∈ K) (v : V) :
    (fun g ↦ ∑ h ∈ S g, ρ h v) ∈ coindV φ ρ := by
  intro h g
  rw [map_sum]
  -- left multiplication by `h⁻¹` matches `S (φ h * g)` with `S g`
  refine Finset.sum_equiv (.mulLeft h⁻¹) (fun δ ↦ ?_) (fun δ _ ↦ ?_)
  · simp only [Equiv.coe_mulLeft, h_mem_S, map_mul, map_inv, mul_inv_rev, mul_assoc]
  · rw [Equiv.coe_mulLeft, map_mul, mul_apply_eq_comp, self_inv_apply]

end Sum

end Representation
