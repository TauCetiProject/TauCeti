/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Induction
public import TauCeti.RingTheory.Morita.Corner.Induction.BaseModule

/-!
# Graded dimensions of induced modules

Let `φ : A → eBe` be a degree-preserving homomorphism into the corner of an idempotent `e` of
degree zero, and suppose that `Be` is free as a right `A`-module on a finite basis `(bᵤ)`. Then
`Be ⊗_A N` is a direct sum of copies `bᵤ ⊗ N` of `N`. The basis vectors need not be homogeneous.
If `c ∈ B` has degree zero and there are `fᵤ ∈ A` such that `c bᵤ = bᵤ φ(fᵤ)` is homogeneous of
degree `dᵤ`, then

`c (Be ⊗_A N) = ⨁ᵤ bᵤ ⊗ fᵤN`,

and `bᵤ ⊗ fᵤn = c (bᵤ ⊗ n)` has degree `dᵤ + |n|`. Hence over a field, for a finite-dimensional
graded module `N`,

`gdim c (Be ⊗_A N) = ∑ᵤ q^(dᵤ) gdim fᵤN`, where `gdim fᵤN = ∑ₚ dim(fᵤNₚ) qᵖ`.

This computes the character of an induced module for quiver Hecke algebras, where `c` and the
`fᵤ` are idempotents of sequences and the basis consists of shuffle crossings.

## Main results

* `IsIdempotentElem.finite_gradedInductionObj`: the graded induced module `Be ⊗_A N` is finite
  over the base ring if `N` is and `Be` is a finite right `A`-module.
* `IsIdempotentElem.smulGradedDimension_gradedInductionObj`: the formula above.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, where this argument computes characters of induced modules.
-/

public section

noncomputable section

open MulOpposite LaurentPolynomial TauCeti TauCeti.GradedModuleCat
open scoped Pointwise

universe v

namespace IsIdempotentElem

open Induction

attribute [local instance] Induction.baseModule Induction.baseModule_isScalarTower

section CommRing

variable {k A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {e : B} (he : IsIdempotentElem e) (he₀ : e ∈ ℬ 0)
  (φ : A →ₐ[k] he.Corner) (hφ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → φ a ∈ he.grading ℬ i)

/-- The graded induced module `Be ⊗_A N` is finite over the base ring if `N` is and `Be` is a
finite right `A`-module. -/
instance finite_gradedInductionObj (N : GradedModuleCat.{v} 𝒜)
    [Module.Finite Aᵐᵒᵖ (he.InductionBimodule (RingHomClass.toRingHom φ))] [Module.Finite k N] :
    Module.Finite k (he.gradedInductionObj he₀ φ hφ N) :=
  Induction.finite_baseModule

/-- Insertion `n ↦ be ⊗ n` of an element `b` of degree `s` raises degrees by `s`. -/
private theorem isHomogeneous_tmulLinearMap (N : GradedModuleCat.{v} 𝒜) {x : B} {s : ℤ}
    (hx : x ∈ ℬ s) :
    LinearMap.IsHomogeneous (tmulLinearMap (k := k) (N := N) he φ x) N.grading.piece
      (he.gradedInductionObj he₀ φ hφ N).grading.piece s :=
  LinearMap.isHomogeneous_def.2 fun p n hn ↦ by
    rw [tmulLinearMap_apply, add_comm]
    exact he.tmul_mem_gradedInductionObj_piece he₀ φ hφ N hx hn

variable {κ : Type*} [Fintype κ] (x : κ → he.InductionBimodule (RingHomClass.toRingHom φ))
  {c : B} {f : κ → A} {d : κ → ℤ} (N : GradedModuleCat.{v} 𝒜)
  (hcx : ∀ u, c * (x u).val = (x u).val * (φ (f u)).val)
  (hd : ∀ u, (x u).val * (φ (f u)).val ∈ ℬ (d u))

include hcx hd in
/-- The degree-`p` component of `c (∑ᵤ xᵤ ⊗ nᵤ)` is `∑ᵤ xᵤ ⊗ fᵤ(nᵤ)_(p - dᵤ)`. -/
private theorem decompose_smul_sumTmul (n : κ → N) (p : ℤ) :
    (DirectSum.decompose (he.gradedInductionObj he₀ φ hφ N).grading.piece
        (c • sumTmul (k := k) he φ x n) p : he.gradedInductionObj he₀ φ hφ N) =
      sumTmul (k := k) he φ x fun u ↦
        f u • (DirectSum.decompose N.grading.piece (n u) (p - d u) : N) := by
  rw [smul_sumTmul x hcx]
  have hx (u : κ) (n : N) : tmul he (RingHomClass.toRingHom φ) (x u).val (f u • n) =
      tmulLinearMap (k := k) he φ ((x u).val * (φ (f u)).val) n := by
    rw [tmul_smul, RingHom.coe_coe, tmulLinearMap_apply]
  simp only [sumTmul_apply, hx, DirectSum.coe_decompose_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [(isHomogeneous_tmulLinearMap he he₀ φ hφ N (hd u)).map_decompose, sub_add_cancel]

end CommRing

section Field

variable {k A B : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {e : B} (he : IsIdempotentElem e) (he₀ : e ∈ ℬ 0)
  (φ : A →ₐ[k] he.Corner) (hφ : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → φ a ∈ he.grading ℬ i)
  {κ : Type*} [Fintype κ]
  (b : Module.Basis κ Aᵐᵒᵖ (he.InductionBimodule (RingHomClass.toRingHom φ)))
  {c : B} {f : κ → A} {d : κ → ℤ} (N : GradedModuleCat.{v} 𝒜)
  (hc₀ : c ∈ ℬ 0) (hcb : ∀ u, c * (b u).val = (b u).val * (φ (f u)).val)
  (hd : ∀ u, (b u).val * (φ (f u)).val ∈ ℬ (d u))

include hc₀ hcb hd in
/-- The dimension of the image under `c` of the degree-`p` piece of `Be ⊗_A N` is the sum of the
dimensions of the spaces `fᵤN_(p - dᵤ)`. -/
private theorem finrank_smul_gradedInductionObj_piece [Module.Finite k N] (p : ℤ) :
    Module.finrank k ↥(c • (he.gradedInductionObj he₀ φ hφ N).grading.piece p) =
      ∑ u, Module.finrank k ↥(f u • N.grading.piece (p - d u)) := by
  let M := he.gradedInductionObj he₀ φ hφ N
  rw [← Module.finrank_pi_fintype k]
  let Ψ : (∀ u, ↥(f u • N.grading.piece (p - d u))) →ₗ[k] M :=
    sumTmul he φ b ∘ₗ LinearMap.piMap fun u ↦ (f u • N.grading.piece (p - d u)).subtype
  have hΨ_apply (n : ∀ u, ↥(f u • N.grading.piece (p - d u))) :
      Ψ n = sumTmul (k := k) he φ b fun u ↦ (n u : N) := by
    simp only [Ψ, LinearMap.comp_apply, LinearMap.coe_piMap]
    -- `Pi.map` evaluates coordinatewise, here to the inclusions of the spaces `fᵤN_(p - dᵤ)`.
    rfl
  have hΨ : Function.Injective Ψ := fun n n' h ↦ by
    rw [hΨ_apply, hΨ_apply] at h
    exact funext fun u ↦ Subtype.ext (congrFun (sumTmul_injective b h) u)
  have hrange : LinearMap.range Ψ = c • M.grading.piece p := by
    refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨n, rfl⟩
      choose m hm hmn using fun u ↦ (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (n u).property
      have h := (decompose_smul_sumTmul he he₀ φ hφ b N hcb hd m p).symm.trans
        (smul_coe_decompose hc₀ M _ p).symm
      simp only [DirectSum.decompose_of_mem_same _ (hm _), hmn] at h
      rw [hΨ_apply, h]
      exact Submodule.smul_mem_pointwise_smul _ _ _ (SetLike.coe_mem _)
    · obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
      obtain ⟨n, hn⟩ := sumTmul_surjective (k := k) (N := N) b b.span_eq z
      refine ⟨fun u ↦ ⟨f u • (DirectSum.decompose N.grading.piece (n u) (p - d u) : N),
        Submodule.smul_mem_pointwise_smul _ _ _ (SetLike.coe_mem _)⟩, ?_⟩
      rw [hΨ_apply, ← decompose_smul_sumTmul he he₀ φ hφ b N hcb hd n p, hn,
        ← smul_coe_decompose hc₀ M, DirectSum.decompose_of_mem_same _ hz]
  rw [← hrange, LinearMap.finrank_range_of_inj hΨ]

include hc₀ hcb hd in
/-- **The graded dimension of an induced module.** Let `(bᵤ)` be a finite basis of `Be` as a right
`A`-module, let `c ∈ B` have degree zero, and let `fᵤ ∈ A` be such that `c bᵤ = bᵤ φ(fᵤ)` is
homogeneous of degree `dᵤ`. Then `gdim c (Be ⊗_A N) = ∑ᵤ q^(dᵤ) gdim fᵤN` for every
finite-dimensional graded `A`-module `N`. Here `gdim fᵤN` counts the dimension of `fᵤNₚ` in
degree `p`, also when `fᵤ` is not homogeneous. -/
theorem smulGradedDimension_gradedInductionObj [Module.Finite k N] :
    haveI := Module.Finite.of_basis b
    (he.gradedInductionObj he₀ φ hφ N).smulGradedDimension c =
      ∑ u, T (d u) * N.smulGradedDimension (f u) := by
  have := Module.Finite.of_basis b
  ext p
  rw [coeff_smulGradedDimension,
    finrank_smul_gradedInductionObj_piece he he₀ φ hφ b N hc₀ hcb hd p]
  simp only [← smulGradedDimension_shiftObj, AddMonoidAlgebra.coeff_sum, _root_.sum_apply,
    coeff_smulGradedDimension, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [InternalGrading.shift_piece, sub_eq_add_neg]

end Field

end IsIdempotentElem
