/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Module.PseudoCoherent.ProjectiveResolution

import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Pseudocoherence of the cohomology of a complex of finite projective modules

Let `K` be a bounded above cochain complex of finitely generated projective modules over a ring
`R`, exact in every degree except `n`. Then its cohomology module `Hⁿ(K)` is pseudocoherent
(`TauCeti.Huber.IsPseudoCoherentOver.homology`). This is the algebraic half of the statement that a
module sheaf which, placed in one degree, is a pseudo-coherent complex is a pseudo-coherent module
sheaf (`TauCeti.AlgebraicGeometry.PseudoCoherence.isPseudoCoherentComplex_singleFunctor_obj_iff`).
If `K` is only known to be exact in degrees above `n`, then `Hⁿ(K)` is still finitely generated
(`TauCeti.Huber.IsPseudoCoherentOver.finite_homology`).

The proof splits `Hⁿ(K)` as the cokernel of the boundaries `Bⁿ ⊆ Zⁿ` in the cycles.

* The cycles `Zⁿ` are pseudocoherent by descending induction: above the top degree of `K` they are
  the whole term, and exactness in degree `i + 1 > n` makes `0 → Zⁱ → Kⁱ → Zⁱ⁺¹ → 0` exact, so
  `TauCeti.Huber.IsPseudoCoherentOver.kernel` passes pseudocoherence from `Zⁱ⁺¹` to `Zⁱ`
  (`TauCeti.Huber.IsPseudoCoherentOver.ker_d`, which needs exactness only above `n`).
* The boundaries `Bⁿ` have the resolution `⋯ → Kⁿ⁻² → Kⁿ⁻¹ → Bⁿ → 0` by finitely generated
  projective modules, exact because `K` is exact below `n`, so they are pseudocoherent by
  `TauCeti.Huber.IsPseudoCoherentOver.of_exact`.

`TauCeti.Huber.IsPseudoCoherentOver.cokernel` then shows that `Hⁿ(K) = Zⁿ / Bⁿ` is pseudocoherent.

## References

* The Stacks Project, Section 15.66, pseudo-coherent modules and complexes.
-/

public section

open CategoryTheory Limits LinearMap

namespace TauCeti.Huber.IsPseudoCoherentOver

universe u v

variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{v} R) ℤ)

/-- The boundaries `Bᵃ⁺¹`, the range of `Kᵃ → Kᵃ⁺¹`, are pseudocoherent when the terms `Kⁱ` with
`i ≤ a` are finitely generated and projective and `K` is exact in every degree `i ≤ a`: they are
resolved by `⋯ → Kᵃ⁻¹ → Kᵃ → Bᵃ⁺¹ → 0`. -/
private theorem range_d (a : ℤ) (hfin : ∀ i ≤ a, Module.Finite R (K.X i))
    (hproj : ∀ i ≤ a, Module.Projective R (K.X i)) (hK : ∀ i ≤ a, K.ExactAt i) :
    IsPseudoCoherentOver R (range (K.d a (a + 1)).hom) ⊤ := by
  have h := of_exact (m := ⊤) (P := fun j : ℕ ↦ K.X (a - j))
    (M := range (K.d (a - ((0 : ℕ) : ℤ)) (a + 1)).hom)
    (fun j ↦ (K.d (a - ((j + 1 : ℕ) : ℤ)) (a - j)).hom)
    (K.d (a - ((0 : ℕ) : ℤ)) (a + 1)).hom.rangeRestrict (fun j _ ↦ hfin _ (by lia))
    (fun j _ ↦ hproj _ (by lia)) (surjective_rangeRestrict _) (fun _ ↦ ?_) (fun j _ ↦ ?_)
  · rwa [Nat.cast_zero, sub_zero] at h
  · simp only [exact_iff, ker_rangeRestrict]
    exact exact_iff.1 ((hK _ (by lia)).function_exact
      (by simp only [CochainComplex.prev]; lia) (by simp only [CochainComplex.next]; lia))
  · exact (hK _ (by lia)).function_exact (by simp only [CochainComplex.prev]; lia)
      (by simp only [CochainComplex.next]; lia)

/-- The cycles `Zⁱ`, the kernel of `Kⁱ → Kⁱ⁺¹`, are pseudocoherent in every degree `i ≥ n` when
`K` is bounded above, its terms `Kⁱ` with `i ≥ n` are pseudocoherent, and `K` is exact in every
degree above `n`. -/
theorem ker_d (N n : ℤ) [K.IsStrictlyLE N]
    (hK : ∀ i, n ≤ i → IsPseudoCoherentOver R (K.X i) ⊤) (hex : ∀ i, n < i → K.ExactAt i)
    (i : ℤ) (hi : n ≤ i) : IsPseudoCoherentOver R (ker (K.d i (i + 1)).hom) ⊤ := by
  suffices h : ∀ k : ℕ, ∀ i, n ≤ i → N ≤ i + k →
      IsPseudoCoherentOver R (ker (K.d i (i + 1)).hom) ⊤ from h (N - i).toNat i hi (by lia)
  intro k
  induction k with
  | zero =>
    -- above the top degree, the differential vanishes and the cycles are the whole term
    intro i hni hi
    rw [(K.isZero_of_isStrictlyLE N (i + 1) (by lia)).eq_of_tgt (K.d i (i + 1)) 0,
      ModuleCat.hom_zero, ker_zero]
    exact (hK i hni).of_equiv Submodule.topEquiv.symm
  | succ k ih =>
    -- `0 → Zⁱ → Kⁱ → Zⁱ⁺¹ → 0` is exact, because `K` is exact in degree `i + 1`
    intro i hni hi
    have hd : Function.Exact (K.d i (i + 1)).hom (K.d (i + 1) (i + 1 + 1)).hom :=
      (hex (i + 1) (by lia)).function_exact (by simp) (by simp)
    let g : K.X i →ₗ[R] ker (K.d (i + 1) (i + 1 + 1)).hom :=
      (K.d i (i + 1)).hom.codRestrict _ fun x ↦ hd.apply_apply_eq_zero x
    have hg : Function.Surjective g := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := (hd y).1 hy
      exact ⟨x, rfl⟩
    have hfg : Function.Exact (ker (K.d i (i + 1)).hom).subtype g :=
      exact_iff.2 ((ker_codRestrict _ _ _).trans (Submodule.range_subtype _).symm)
    exact kernel (Submodule.injective_subtype _) hfg hg (hK i hni)
      (by simpa using ih (i + 1) (by lia) (by lia))

/-- Let `K` be a bounded above cochain complex, exact in every degree above `n`, whose terms `Kⁱ`
with `i ≥ n` are pseudocoherent. Then `Hⁿ(K)`, a quotient of the cycles `Zⁿ`, is finitely
generated. -/
theorem finite_homology (N n : ℤ) [K.IsStrictlyLE N]
    (hK : ∀ i, n ≤ i → IsPseudoCoherentOver R (K.X i) ⊤) (hex : ∀ i, n < i → K.ExactAt i) :
    Module.Finite R (K.homology n) :=
  have := (ker_d K N n hK hex n le_rfl).finite
  Module.Finite.of_surjective _
    (K.moduleCatKerHomologyClass_surjective (n := n) (m := n + 1) (by simp))

/-- **The cohomology of a bounded above complex of finite projective modules, exact outside one
degree, is pseudocoherent.** Let `K` be a bounded above cochain complex of finitely generated
projective `R`-modules that is exact in every degree except `n`. Then `Hⁿ(K)` is pseudocoherent
(compare Stacks, Section 15.66). -/
theorem homology (N n : ℤ) [K.IsStrictlyLE N] (hfin : ∀ i, Module.Finite R (K.X i))
    (hproj : ∀ i, Module.Projective R (K.X i)) (hK : ∀ i ≠ n, K.ExactAt i) :
    IsPseudoCoherentOver R (K.homology n) ⊤ := by
  let S := K.sc' (n - 1) n (n + 1)
  let e : K.homology n ≅ S.moduleCatLeftHomologyData.H :=
    K.homologyIsoSc' (n - 1) n (n + 1) (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
  refine IsPseudoCoherentOver.of_equiv e.symm.toLinearEquiv ?_
  -- `Hⁿ(K)` is the cokernel of the boundaries `Bⁿ ⊆ Zⁿ`
  refine cokernel (Submodule.injective_subtype _) (exact_subtype_mkQ _)
    (Submodule.mkQ_surjective _) (fun _ ↦ ?_)
    (ker_d K N n (fun i _ ↦ have := hfin i; have := hproj i; of_projective)
      (fun i hi ↦ hK i (by lia)) n le_rfl)
  have hB := range_d K (n - 1) (fun i _ ↦ hfin i) (fun i _ ↦ hproj i) (fun i hi ↦ hK i (by lia))
  rw [sub_add_cancel] at hB
  rw [ENat.top_sub_one]
  -- the boundaries, viewed inside the cycles
  refine hB.of_equiv (LinearEquiv.ofEq _ _ ?_ ≪≫ₗ
    (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).symm)
  rw [← range_comp, ShortComplex.moduleCatToCycles, subtype_comp_codRestrict]
  -- Unfold `sc'` and `moduleCatLeftHomologyData`: `S.f` is `K.d (n - 1) n`, and its
  -- cycles are the kernel of `(K.d n (n + 1)).hom`.
  rfl

end TauCeti.Huber.IsPseudoCoherentOver
