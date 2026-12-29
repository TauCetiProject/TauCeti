/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.RingTheory.Flat.Amitsur.LinearMap

/-!
# Faithfully flat descent of comodules

Let `S` be a faithfully flat commutative `R`-algebra and `H` an `R`-coalgebra. For an `R`-module
`M`, the scalar extension `S ⊗[R] M` has the canonical descent datum `s ⊗ m ↦ s ⊗ (1 ⊗ m)`. This
file describes the comodules over `S ⊗[R] H` on `S ⊗[R] M` which come from a comodule over `H` on
`M`: they are those whose coaction is a morphism of descent data. The same criterion holds for the
morphisms of comodules. So the scalar extension from comodules over `H` to comodules over
`S ⊗[R] H` with a compatible descent datum is fully faithful, and each comodule whose underlying
module with descent datum is `S ⊗[R] M` descends to `M`.

The coalgebra `H` is not assumed flat. For the coordinate ring `H` of an affine group scheme `G`
this is the descent of representations of `G`. The algebra `S` can be an inseparable or an infinite
field extension.

## Main results

* `TauCeti.Comodule.exists_baseChange_eq_iff`: descent of the coaction.
* `TauCeti.Comodule.Hom.exists_baseChange_eq_iff`: descent of the morphisms.

Uniqueness is given by `TauCeti.Comodule.baseChange_injective` and
`TauCeti.Comodule.Hom.baseChange_injective`.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 17.
* The Stacks Project, Chapter *Descent*, Section *Descent for modules*.
-/

public section

open scoped TensorProduct

open TensorProduct.AlgebraTensorModule (distribBaseChange)

namespace TauCeti.Comodule

variable {R S H M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
  [AddCommMonoid H] [Module R H] [Coalgebra R H] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- **Descent of a coaction.** For `S` faithfully flat over `R`, a comodule over `S ⊗[R] H` on
`S ⊗[R] M` is the scalar extension of a comodule over `H` on `M` exactly when its coaction, as a
map to `S ⊗[R] (M ⊗[R] H)`, is compatible with the canonical descent data. -/
theorem exists_baseChange_eq_iff {c : Comodule S (S ⊗[R] H) (S ⊗[R] M)} :
    (∃ c₀ : Comodule R H M, (letI := c₀; baseChange (R := R) (H := H) (M := M) S) = c) ↔
      ∀ m : M, (TensorProduct.mk R S (M ⊗[R] H) 1).lTensor S
          ((distribBaseChange R S M H).symm (c.coact (1 ⊗ₜ m))) =
        1 ⊗ₜ (distribBaseChange R S M H).symm (c.coact (1 ⊗ₜ m)) := by
  refine Iff.trans ⟨?_, ?_⟩ (LinearMap.exists_baseChange_eq_iff
    (g := (distribBaseChange R S M H).symm.toLinearMap ∘ₗ c.coact))
  · rintro ⟨c₀, rfl⟩
    refine ⟨c₀.coact, (LinearEquiv.eq_toLinearMap_symm_comp _ _).2 ?_⟩
    rw [baseChange_coact, baseChangeCoact_def]
  · rintro ⟨ρ, hρ⟩
    have h := (LinearEquiv.eq_toLinearMap_symm_comp _ _).1 hρ
    exact ⟨ofBaseChange c ρ h, baseChange_ofBaseChange c ρ h⟩

namespace Hom

variable [Comodule R H M] [Comodule R H N]

/-- **Descent of a morphism of comodules.** For `S` faithfully flat over `R`, a morphism between
scalar extensions of comodules over `H` is a scalar extension exactly when it is compatible with
the canonical descent data. -/
theorem exists_baseChange_eq_iff :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) S
    letI := Comodule.baseChange (R := R) (H := H) (M := N) S
    ∀ {φ : Hom S (S ⊗[R] H) (S ⊗[R] M) (S ⊗[R] N)}, (∃ f : Hom R H M N, baseChange S f = φ) ↔
      ∀ m : M, (TensorProduct.mk R S N 1).lTensor S (φ (1 ⊗ₜ m)) = 1 ⊗ₜ φ (1 ⊗ₜ m) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) S
  let := Comodule.baseChange (R := R) (H := H) (M := N) S
  intro φ
  refine Iff.trans ⟨?_, ?_⟩ (LinearMap.exists_baseChange_eq_iff (g := φ.toLinearMap))
  · rintro ⟨f, rfl⟩
    exact ⟨f.toLinearMap, (baseChange_toLinearMap S f).symm⟩
  · rintro ⟨f, hf⟩
    refine ⟨⟨f, f.map_coact_of_baseChange (S := S) ?_⟩, toLinearMap_injective ?_⟩
    · rw [hf, ← baseChange_coact, ← baseChange_coact]
      exact φ.map_coact
    · rw [baseChange_toLinearMap]
      exact hf

end Hom

end TauCeti.Comodule
