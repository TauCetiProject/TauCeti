/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.RepresentationTheory.Coinduced.Level
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite character levels in coinduced representations

Let `φ : H →* G` and let `ρ` be a representation of `H` on `V`. A coinduced function satisfies
`f (φ h * g) = ρ h (f g)`. In the character weight space for a subgroup `K` it also satisfies
`f (g * k) = χ k • f g`. Thus its values at representatives of `φ(H) \ G / K` determine it.
Evaluation gives a linear injection into one copy of `V` for each double coset. When the class
set is finite and `V` is a noetherian module over a commutative ring `A`, the character weight
space and `K`-invariants are noetherian (and hence finitely generated) over `A`. Over a field
with finite-dimensional `V`, the dimension is at most the number of classes times `dim V`.

More generally, `Representation.isNoetherian_of_forall_notMem_exists_mul_mem` shows that a module
`M` embedded in the functions `G → V` that are coinduced, vanish on a set `D` and are right
`K`-invariant is noetherian when every `g ∉ D` lies in one of finitely many double cosets
`φ(H) * r i * K`, and `Representation.isNoetherian_of_finite_image_compl` states this when the
complement of `D` meets finitely many double cosets `φ(H) g K`.

If the image of `φ` has finite index, the whole coinduced module is noetherian
(`Representation.isNoetherian_coindV`).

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
* `Representation.isNoetherian_of_forall_notMem_exists_mul_mem` and
  `Representation.isNoetherian_of_finite_image_compl` generalize the finiteness step
  of `New.trace_eq_weighted_sum` in `src/Lib/Shimura/TraceFormula/DefiniteTrace.lean` of the
  community Riemann hypothesis repository
  (https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`,
  Apache 2.0, descending from grh-lean).
-/

public section

namespace Representation

section Noetherian

variable {A H G V : Type*} [CommRing A] [Group H] [Group G] [AddCommGroup V] [Module A V]
  (ρ : Representation A H V) (φ : H →* G)

/-- A character weight space of `coind φ ρ` at level `K` is noetherian (hence finitely generated)
whenever `φ(H) \ G / K` is finite and `V` is a noetherian `A`-module. -/
instance isNoetherian_weightSpace_coind (K : Subgroup G) (χ : K →* A)
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [IsNoetherian A V] :
    IsNoetherian A (weightSpace ((coind φ ρ).comp K.subtype) χ) := by
  classical
  have : Fintype (DoubleCoset.Quotient (φ.range : Set G) K) := Fintype.ofFinite _
  exact isNoetherian_of_injective
    (weightSpaceCoindEval ρ φ χ (fun q ↦ q.out))
    (weightSpaceCoindEval_injective ρ φ χ (fun q ↦ q.out) DoubleCoset.out_eq')

/-- The `K`-invariants of `coind φ ρ` are noetherian (hence finitely generated) whenever
`φ(H) \ G / K` is finite and `V` is a noetherian `A`-module. -/
instance isNoetherian_invariants_coind (K : Subgroup G)
    [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [IsNoetherian A V] :
    IsNoetherian A (invariants ((coind φ ρ).comp K.subtype)) := by
  rw [← weightSpace_one]
  infer_instance

end Noetherian

section Separating

open Function LinearMap

variable {A H G V M I : Type*} [CommRing A] [Group H] [Group G] [AddCommGroup V] [Module A V]
  [AddCommMonoid M] [Module A M] {φ : H →* G} {ρ : Representation A H V} {K : Subgroup G}
  {D : Set G}

/-- Let `ι : M → (G → V)` be injective, with every `ι ψ` equivariant along `φ`, zero on `D` and
right `K`-invariant, and let `V` be a noetherian `A`-module. If every `g ∉ D` lies in one of
finitely many double cosets `φ(H) * r i * K`, then `M` is noetherian (hence finitely
generated). -/
theorem isNoetherian_of_forall_notMem_exists_mul_mem [Finite I] [IsNoetherian A V]
    (ι : M →ₗ[A] G → V) (hι_injective : Injective ι)
    (hι : ∀ ψ : M,
      ι ψ ∈ coindV φ ρ ∧ (∀ g ∈ D, ι ψ g = 0) ∧ ∀ g, ∀ k ∈ K, ι ψ (g * k) = ι ψ g)
    (r : I → G) (hr : ∀ g ∉ D, ∃ (i : I) (h : H), g⁻¹ * (φ h * r i) ∈ K) :
    IsNoetherian A M := by
  -- `ψ` is determined by its values at the points `r i`
  refine isNoetherian_of_injective (LinearMap.pi fun i ↦ proj (r i) ∘ₗ ι)
    fun ψ₁ ψ₂ hψ ↦ hι_injective (funext fun g ↦ ?_)
  by_cases hg : g ∈ D
  · rw [(hι ψ₁).2.1 g hg, (hι ψ₂).2.1 g hg]
  obtain ⟨i, h, hk⟩ := hr g hg
  -- with `k := g⁻¹ * (φ h * r i) ∈ K`, the value at `g = (φ h * r i) * k⁻¹` comes from `r i`
  have h_eval (ψ : M) : ι ψ g = ρ h (ι ψ (r i)) := by
    obtain ⟨equivariant, -, invariant⟩ := hι ψ
    rw [← invariant g _ hk, mul_inv_cancel_left, equivariant]
  have h_ri : ι ψ₁ (r i) = ι ψ₂ (r i) := by simpa using congrFun hψ i
  rw [h_eval, h_eval, h_ri]

/-- **Noetherian spaces of equivariant functions.** Let `ι : M → (G → V)` be injective, with every
`ι ψ` equivariant along `φ`, zero on `D` and right `K`-invariant, and let `V` be a noetherian
`A`-module. If the complement of `D` meets finitely many double cosets `φ(H) g K`, then `M` is
noetherian. -/
theorem isNoetherian_of_finite_image_compl [IsNoetherian A V]
    (ι : M →ₗ[A] G → V) (hι_injective : Injective ι)
    (hι : ∀ ψ : M,
      ι ψ ∈ coindV φ ρ ∧ (∀ g ∈ D, ι ψ g = 0) ∧ ∀ g, ∀ k ∈ K, ι ψ (g * k) = ι ψ g)
    (h_fin : (DoubleCoset.mk φ.range K '' Dᶜ).Finite) : IsNoetherian A M := by
  have := h_fin.to_subtype
  -- every `g ∉ D` is `φ(h) x_c k` for the chosen representative `x_c` of its double coset `c`
  refine isNoetherian_of_forall_notMem_exists_mul_mem ι hι_injective hι
    (fun c : DoubleCoset.mk φ.range K '' Dᶜ ↦ c.val.out) fun g hg ↦ ?_
  obtain ⟨_, ⟨h, rfl⟩, k, hk, h_out⟩ := DoubleCoset.mk_out_eq_mul φ.range K g
  exact ⟨⟨_, g, hg, rfl⟩, h⁻¹, by simpa [h_out, mul_assoc] using hk⟩

/-- Coinduction along a homomorphism whose image has finite index preserves noetherian modules, and
in particular finite-dimensional representations over a field. -/
instance isNoetherian_coindV [φ.range.FiniteIndex] [IsNoetherian A V] :
    IsNoetherian A (coindV φ ρ) := by
  have : Finite (Quotient (QuotientGroup.rightRel φ.range)) :=
    .of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel φ.range).symm
  -- The representatives of the right cosets of the image meet every double coset of the trivial
  -- subgroup.
  refine isNoetherian_of_forall_notMem_exists_mul_mem (φ := φ) (ρ := ρ) (K := ⊥) (D := ∅)
    (coindV φ ρ).subtype Subtype.val_injective (fun ψ ↦ ⟨ψ.property, by simp, by simp⟩)
    (Quotient.out : Quotient (QuotientGroup.rightRel φ.range) → G) fun g _ ↦ ?_
  obtain ⟨h, hh⟩ : g * (Quotient.mk'' g : Quotient (QuotientGroup.rightRel φ.range)).out⁻¹ ∈
      φ.range :=
    QuotientGroup.rightRel_apply.mp (Quotient.eq''.mp (Quotient.out_eq' _))
  exact ⟨Quotient.mk'' g, h, by simp [hh]⟩

end Separating

section Dimension

variable {k H G V : Type*} [Field k] [Group H] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k H V) (φ : H →* G) (K : Subgroup G) (χ : K →* k)
  [Finite (DoubleCoset.Quotient (φ.range : Set G) K)] [FiniteDimensional k V]

/-- The dimension of a character level is at most the number of double cosets times the
coefficient dimension. -/
theorem finrank_weightSpace_coind_le :
    Module.finrank k (weightSpace ((coind φ ρ).comp K.subtype) χ) ≤
      Nat.card (DoubleCoset.Quotient (φ.range : Set G) K) * Module.finrank k V := by
  classical
  let := Fintype.ofFinite (DoubleCoset.Quotient (φ.range : Set G) K)
  have h := LinearMap.finrank_le_finrank_of_injective
    (weightSpaceCoindEval_injective ρ φ χ (fun q ↦ q.out) DoubleCoset.out_eq')
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.card_eq_fintype_card] using h

end Dimension

end Representation
