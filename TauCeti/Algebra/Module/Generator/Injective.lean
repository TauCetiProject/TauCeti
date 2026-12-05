/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import TauCeti.Algebra.Module.Generator
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Generators that are injective over their endomorphism ring

Let `M` be a generator over a ring `A`, with endomorphism ring `Γ = Module.End A M`. By the double
centralizer property, `A ≅ Module.End Γ M`. If moreover `M` is injective over `Γ`, then for every
finitely generated `A`-module `K`, every `Γ`-linear map `Hom_A(K, M) → M` is evaluation at an
element of `K` (`TauCeti.Module.IsGenerator.exists_forall_eq_apply`). This is the step in
Müller's theorem that identifies the `Γ`-linear maps out of `Hom_A(K, M)`.

## Main results

* `TauCeti.Module.IsGenerator.exists_forall_eq_apply`: for a generator `M` that is injective over
  its endomorphism ring `Γ`, every `Γ`-linear map `Hom_A(K, M) → M` with `K` finitely generated
  is evaluation at an element of `K`.

## References

* B. J. Müller, *The classification of algebras by dominant dimension*, Canad. J. Math. 20 (1968),
  398–409, Lemma 3, pp. 401–402.
-/

public section

universe u v w

namespace TauCeti

section Evaluation

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

/-- **Every map into `M` is an evaluation.** Let `M` be a generator over `A` that is injective over
its endomorphism ring `Γ`, and let `K` be a finitely generated `A`-module. Then every `Γ`-linear
map `Hom_A(K, M) → M` is evaluation at an element of `K`. The elements of `K` arise from the double
centralizer property `A ≅ Module.End Γ M` of a generator. -/
theorem Module.IsGenerator.exists_forall_eq_apply [Module.IsGenerator A M]
    [Module.Injective (Module.End A M) M] {K : Type w} [AddCommGroup K] [Module A K]
    [Module.Finite A K] (h : (K →ₗ[A] M) →ₗ[Module.End A M] M) :
    ∃ z : K, ∀ f : K →ₗ[A] M, h f = f z := by
  -- Choose a surjection `q : Aᵃ → K`. By injectivity of `M` over `Γ`, `h` extends to `h'` along
  -- the restriction `Hom_A(K, M) → Hom_A(Aᵃ, M) ≅ Mᵃ`. Each coordinate of `h'` is a `Γ`-linear
  -- endomorphism of `M`, hence multiplication by an element of `A` by the double centralizer
  -- property, so `h'` is evaluation at some `c ∈ Aᵃ`, and `h` is evaluation at `q c`.
  obtain ⟨a, q, hq⟩ := Module.Finite.exists_fin' A K
  let e := LinearEquiv.piRing A M (Fin a) (Module.End A M)
  obtain ⟨h', hh'⟩ := Module.Injective.extension_property (Module.End A M) M _ _
    (LinearMap.lcomp (Module.End A M) M q) (LinearMap.lcomp_injective_of_surjective q hq) h
  let c : Fin a → A := fun j ↦ (ringEquivEndEndOfIsGenerator A M).symm
    (h' ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.single (Module.End A M) (fun _ ↦ M) j)
  -- `h'` is evaluation at `c`: check it on `e.symm x`, a sum of maps supported on one coordinate.
  have key (g : (Fin a → A) →ₗ[A] M) : h' g = g c := by
    obtain ⟨x, rfl⟩ := e.symm.surjective g
    have hsum : h' (e.symm x) = ∑ j, c j • x j := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      simp [map_sum, c, ringEquivEndEndOfIsGenerator_symm_smul]
    rw [hsum, LinearEquiv.piRing_symm_apply]
  refine ⟨q c, fun f ↦ ?_⟩
  rw [← LinearMap.congr_fun hh' f]
  exact key (f ∘ₗ q)

end Evaluation

end TauCeti
