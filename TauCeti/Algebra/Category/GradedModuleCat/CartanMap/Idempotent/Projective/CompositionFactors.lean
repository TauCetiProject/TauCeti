/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.CompositionFactors
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Projective.SimplePairing

/-!
# Composition factors of the graded projectives of primitive idempotents

Let `A` be a finite-dimensional nonnegatively graded algebra over a field `k` whose degree-zero
part is a semisimple ring, and let `eᵢ` be a complete family of orthogonal primitive idempotents of
degree zero whose left ideals `A eᵢ` are pairwise nonisomorphic, with graded heads
`Sᵢ = A eᵢ / A₊eᵢ`. This file identifies the two graded multiplicities attached to this data with
numbers of factors in graded composition series:

* the pairing `TauCeti.gradedProjectiveSimplePairing` of `[A eᵢ]` with `[M]` has as coefficient of
  `qᵈ` the number of composition factors of `M` isomorphic to `Sᵢ{d}`;
* the `(i, j)` entry of the graded Cartan matrix in the bases `[A eⱼ]` and `[Sᵢ]` has as
  coefficient of `qᵈ` the number of composition factors of `A eⱼ` isomorphic to `Sᵢ{d}`.

The field need not split the simple modules.

## Main results

* `TauCeti.coeff_gradedProjectiveSimplePairing_of_left_eq_card`: the graded multiplicity pairing
  counts composition factors.
* `TauCeti.coeff_gradedCartanMatrix_gradedIdempotentProjectiveBasisOfPrimitive_eq_card`: the graded
  Cartan matrix of the graded projectives `A eⱼ` counts their composition factors.

## References

* Z. Dancso and A. Licata, "Koszul algebras and flow lattices", Section 2.2, for the graded
  Grothendieck groups and the convention `[M{d}] = qᵈ [M]`.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe uk uA uI

-- With this instance, whose universe `max w v` does not unify with `uA`, the search for the order
-- structure on `Subobject M` tries the complete lattice of subobjects and leaves universe
-- metavariables unsolved.
attribute [-instance] GradedModuleCat.instHasCoproducts

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A] [Module.Finite k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] [IsSemisimpleRing (𝒜 0)]
  {I : Type uI} [Fintype I] {e : I → A}
  (hneg : ∀ p < 0, 𝒜 p = ⊥) (he : CompleteOrthogonalIdempotents e) (he₀ : ∀ i, e i ∈ 𝒜 0)
  (hprim : ∀ i, IsPrimitiveIdempotent (e i))
  (hnoniso : Pairwise fun i j =>
    IsEmpty ((Ideal.span {e i} : Ideal A) ≃ₗ[A] (Ideal.span {e j} : Ideal A)))

/-- The basis `[A eᵢ]` of `K₀^gr(proj A)`. -/
local notation "bP" => gradedIdempotentProjectiveBasisOfPrimitive he
  (fun i ↦ Ideal.isHomogeneous_span_singleton 𝒜
    (SetLike.isHomogeneousElem_coe (Subtype.mk (e i) (he₀ i) : 𝒜 0)))
  hprim hnoniso

/-- The basis `[Sᵢ]` of `G₀^gr(mod A)`. -/
local notation "bS" => gradedIdempotentHeadBasisOfPrimitive hneg he he₀ hprim hnoniso

/-- The graded projective `A eᵢ`, as an object of finite graded projectives. -/
local notation "P" => (fun i : I ↦
  (ObjectProperty.FullSubcategory.mk (GradedModuleCat.ofIdeal 𝒜 (Ideal.span {e i})
      (Ideal.isHomogeneous_span_singleton 𝒜
        (SetLike.isHomogeneousElem_coe (Subtype.mk (e i) (he₀ i) : 𝒜 0))))
    (gradedFiniteProjectiveModules_ofIdeal_span_singleton (he.idem i)
      (Ideal.isHomogeneous_span_singleton 𝒜
        (SetLike.isHomogeneousElem_coe (Subtype.mk (e i) (he₀ i) : 𝒜 0)))) :
        ObjectProperty.FullSubcategory (gradedFiniteProjectiveModules 𝒜)))

/-- The graded head `Sᵢ = A eᵢ / A₊eᵢ`, as an object of finite graded modules. -/
local notation "S" => (fun i : I ↦
  (ObjectProperty.FullSubcategory.mk (gradedPositiveMulQuotient 𝒜 (he₀ i))
    (gradedFiniteModules_gradedPositiveMulQuotient 𝒜 (he₀ i)) :
      ObjectProperty.FullSubcategory (gradedFiniteModules 𝒜)))

/-- **The graded multiplicity pairing counts composition factors**: for every graded composition
series `s` of a finite graded module `M` from `⊥` to `⊤`, the coefficient of `qᵈ` in `⟨[A eᵢ], [M]⟩`
is the number of factors of `s` isomorphic to `Sᵢ{d}`. -/
theorem coeff_gradedProjectiveSimplePairing_of_left_eq_card
    (M : (gradedFiniteModules 𝒜).FullSubcategory)
    (s : CompositionSeries (Subobject M.obj)) (h₀ : s.head = ⊥) (h₁ : s.last = ⊤) (i : I) (d : ℤ) :
    (gradedProjectiveSimplePairing hneg he he₀ hprim hnoniso (LaurentK0.of.{uA} _ (P i))
        (LaurentK0.of.{uA} _ M)).coeff d =
      Nat.card {l : Fin s.length // Nonempty
        (cokernel (Subobject.ofLE (s l.castSucc) (s l.succ) (s.step l).le) ≅
          (S i).obj.shiftObj d)} := by
  rw [gradedProjectiveSimplePairing_of_left]
  exact coeff_repr_laurentK0_of_eq_card
    (isExhaustiveGradedSimpleFamily_gradedPositiveMulQuotient_of_isPrimitiveIdempotent hneg he he₀
      hprim) (bS) (gradedIdempotentHeadBasisOfPrimitive_apply hneg he he₀ hprim hnoniso)
    M s h₀ h₁ i d

/-- **The graded Cartan matrix of the `A eⱼ` counts composition factors**: for every graded
composition series `s` of `A eⱼ` from `⊥` to `⊤`, the coefficient of `qᵈ` in the `(i, j)` entry of
the graded Cartan matrix in the bases `[A eⱼ]` and `[Sᵢ]` is the number of factors of `s` isomorphic
to `Sᵢ{d}`. -/
theorem coeff_gradedCartanMatrix_gradedIdempotentProjectiveBasisOfPrimitive_eq_card (j : I)
    (s : CompositionSeries (Subobject (P j).obj)) (h₀ : s.head = ⊥) (h₁ : s.last = ⊤) (i : I)
    (d : ℤ) :
    (gradedCartanMatrix 𝒜 (bP) (bS) i j).coeff d =
      Nat.card {l : Fin s.length // Nonempty
        (cokernel (Subobject.ofLE (s l.castSucc) (s l.succ) (s.step l).le) ≅
          (S i).obj.shiftObj d)} :=
  coeff_gradedCartanMatrix_eq_card
    (isExhaustiveGradedSimpleFamily_gradedPositiveMulQuotient_of_isPrimitiveIdempotent hneg he he₀
      hprim) (bP) (bS) (gradedIdempotentHeadBasisOfPrimitive_apply hneg he he₀ hprim hnoniso)
    j (P j) (gradedIdempotentProjectiveBasisOfPrimitive_apply _ _ _ _ j) s h₀ h₁ i d

end TauCeti
