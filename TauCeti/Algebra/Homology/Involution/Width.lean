/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.Algebra.Homology.Involution.DualComplex
public import TauCeti.CategoryTheory.ObjectProperty.Stably
import TauCeti.Algebra.Homology.ModuleCat.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.ProjectiveWidth

/-!
# Complexes of bounded width and the coefficient dual

Let `J` be an invertible module with involution on `M` over a ring `R`, let `K` be a bounded chain
complex of finitely generated projective `R`-modules and let `DK` be its dual complex with
coefficients in `M`, with `(DK)_p = Hom_R(K_(-p), M)`. This file shows that `K` is homotopy
equivalent to a complex `0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` of finitely generated projective modules if and only
if `K` is exact in degrees `< k` and `DK` is exact in degrees `< -l`. So the width of a complex, on
which the bounds on Poincaré complexes and on their Lagrangians depend, is read off from the
connectivity of `K` and of `DK`.

For the dual `Hom(K, R)` this is `ChainComplex.exists_homotopyEquiv_finite_projective_iff`. The
complex `DK` is exact in degree `p` if and only if `Hom(K, R)` is exact in degree `-p`, since `M` is
a direct summand of a finite power of `R`, and `R` is one of a finite power of `M`
(`TauCeti.ModuleWithInvolution.IsInvertible.exactAt_formDualComplex_iff_linearYonedaObj_self`).

As for `Hom(K, R)`, the terms of the model can be chosen in any class of modules which is closed
under isomorphisms and cancellation of summands and contains the terms of `K`. In particular, if the
terms of `K` are stably in a class `𝒞` of finitely generated projective modules closed under binary
products, then so are those of the model. The class `𝒞` need not be closed under the duality.

## Main results

* `TauCeti.ModuleWithInvolution.IsInvertible.exactAt_formDualComplex_iff_linearYonedaObj_self`:
  for an invertible coefficient, `DK` is exact in degree `p` if and only if `Hom(K, R)` is exact in
  degree `-p`.
* `TauCeti.ModuleWithInvolution.IsInvertible.exists_homotopyEquiv_prop_iff`: the width criterion for
  models with terms in a class closed under isomorphisms and cancellation.
* `TauCeti.ModuleWithInvolution.IsInvertible.exists_homotopyEquiv_finite_projective_iff` and
  `TauCeti.ModuleWithInvolution.IsInvertible.exists_homotopyEquiv_stably_iff`: the cases of
  finitely generated projective modules and of the modules stably in a class `𝒞`.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of rings*,
  arXiv:2009.07225v4, Lemma 1.1.6 and Remarks 1.1.7–1.1.8.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe u

namespace TauCeti.ModuleWithInvolution.IsInvertible

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M} (hJ : J.IsInvertible)

include hJ

/-- For an invertible coefficient, the dual complex `DK` is exact in degree `p` if and only if the
dual complex `Hom(K, R)` is exact in degree `-p`. -/
theorem exactAt_formDualComplex_iff_linearYonedaObj_self (K : ChainComplex (ModuleCat.{u} R) ℤ)
    (p : ℤ) :
    (J.formDualComplex K).ExactAt p ↔
      (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt (-p) := by
  have := hJ.finite
  have := hJ.projective
  rw [J.exactAt_formDualComplex_iff K p]
  have := hJ.isGenerator
  exact ⟨ChainComplex.exactAt_linearYonedaObj_of_isGenerator (Y := .of R M) (Z := .of R R),
    ChainComplex.exactAt_linearYonedaObj_of_isGenerator (Y := .of R R) (Z := .of R M)⟩

/-- For an invertible coefficient, `DK` is exact in degrees `< -l` if and only if `Hom(K, R)` is
exact in degrees `> l`. -/
theorem forall_exactAt_formDualComplex_iff_linearYonedaObj_self
    (K : ChainComplex (ModuleCat.{u} R) ℤ) (l : ℤ) :
    (∀ p < -l, (J.formDualComplex K).ExactAt p) ↔
      ∀ i, l < i → (K.linearYonedaObj ℤ (ModuleCat.of R R)).ExactAt i := by
  simp only [hJ.exactAt_formDualComplex_iff_linearYonedaObj_self]
  exact ⟨fun h i hi ↦ neg_neg i ▸ h (-i) (by lia), fun h p hp ↦ h (-p) (by lia)⟩

variable (K : ChainComplex (ModuleCat.{u} R) ℤ) {a b : ℤ} (ha : ∀ i < a, IsZero (K.X i))
  (hb : ∀ i, b < i → IsZero (K.X i)) (k l : ℤ)

include ha hb

/-- **Models of bounded width within a class.** Let `P` be a class of modules closed under
isomorphisms and under cancellation of summands. A bounded complex `K` of finitely generated
projective modules in `P` is homotopy equivalent to a complex `0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` of modules in
`P` if and only if `K` is exact in degrees `< k` and its dual complex `DK`, with coefficients in an
invertible module with involution, is exact in degrees `< -l`. -/
theorem exists_homotopyEquiv_prop_iff (P : ObjectProperty (ModuleCat.{u} R))
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderCancellation] [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] (hP : ∀ i, P (K.X i)) :
    (∃ L : ChainComplex (ModuleCat.{u} R) ℤ, (∀ i, i < k ∨ l < i → IsZero (L.X i)) ∧
      (∀ i, P (L.X i)) ∧ Nonempty (HomotopyEquiv L K)) ↔
      (∀ i < k, K.ExactAt i) ∧ ∀ p < -l, (J.formDualComplex K).ExactAt p := by
  rw [hJ.forall_exactAt_formDualComplex_iff_linearYonedaObj_self]
  exact ChainComplex.exists_homotopyEquiv_prop_iff P K ha hb k l hP

/-- **Finitely generated projective models of bounded width.** A bounded complex `K` of finitely
generated projective modules is homotopy equivalent to a complex `0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` of finitely
generated projective modules if and only if `K` is exact in degrees `< k` and its dual complex `DK`,
with coefficients in an invertible module with involution, is exact in degrees `< -l`. -/
theorem exists_homotopyEquiv_finite_projective_iff [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] :
    (∃ L : ChainComplex (ModuleCat.{u} R) ℤ, (∀ i, i < k ∨ l < i → IsZero (L.X i)) ∧
      (∀ i, Module.Finite R (L.X i) ∧ Module.Projective R (L.X i)) ∧
        Nonempty (HomotopyEquiv L K)) ↔
      (∀ i < k, K.ExactAt i) ∧ ∀ p < -l, (J.formDualComplex K).ExactAt p := by
  rw [hJ.forall_exactAt_formDualComplex_iff_linearYonedaObj_self,
    K.exists_homotopyEquiv_finite_projective_iff ha hb]

/-- **Models of bounded width stably in a class.** Let `𝒞` be a class of finitely generated
projective modules closed under binary products, and let `K` be a bounded complex whose terms are
stably in `𝒞`, for instance in `𝒞`. Then `K` is homotopy equivalent to a complex
`0 ⟶ Lₗ ⟶ ⋯ ⟶ Lₖ ⟶ 0` with terms stably in `𝒞` if and only if `K` is exact in degrees `< k` and its
dual complex `DK`, with coefficients in an invertible module with involution, is exact in degrees
`< -l`. -/
theorem exists_homotopyEquiv_stably_iff (𝒞 : ObjectProperty (ModuleCat.{u} R))
    [𝒞.IsClosedUnderBinaryProducts] (h𝒞 : 𝒞 ≤ finiteProjectiveModules R)
    (hK : ∀ i, 𝒞.stably (K.X i)) :
    (∃ L : ChainComplex (ModuleCat.{u} R) ℤ, (∀ i, i < k ∨ l < i → IsZero (L.X i)) ∧
      (∀ i, 𝒞.stably (L.X i)) ∧ Nonempty (HomotopyEquiv L K)) ↔
      (∀ i < k, K.ExactAt i) ∧ ∀ p < -l, (J.formDualComplex K).ExactAt p := by
  rw [hJ.forall_exactAt_formDualComplex_iff_linearYonedaObj_self]
  exact ChainComplex.exists_homotopyEquiv_stably_iff 𝒞 h𝒞 K hK ha hb k l

end TauCeti.ModuleWithInvolution.IsInvertible
