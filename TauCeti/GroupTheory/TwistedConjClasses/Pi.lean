/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Hom
public import TauCeti.GroupTheory.TwistedConjClasses
import Mathlib.Order.Setoid.Basic
import TauCeti.Data.Setoid.Basic

/-!
# Twisted conjugacy classes of a family of groups

For a componentwise endomorphism of a product, a twisted conjugator is precisely a family of
twisted conjugators. This gives the indexed version of `MonoidHom.TwistedConjClasses.prodEquiv`,
used for the blocks of a Levi subgroup.
-/

public section

namespace MonoidHom.TwistedConjClasses

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (σ : ∀ i, G i →* G i)

/-- Twisted conjugacy classes of a product with componentwise endomorphism are families of
twisted conjugacy classes of the factors. -/
noncomputable def piEquiv :
    (piMap σ).TwistedConjClasses ≃ ∀ i, (σ i).TwistedConjClasses := by
  refine (Quotient.congrRight (fun a b ↦ ?_)).trans (Setoid.piQuotientEquiv _).symm
  rw [← Quotient.eq, quotientMk_eq_mk, quotientMk_eq_mk, mk_eq_mk_iff]
  refine ⟨fun ⟨x, hx⟩ i ↦ Quotient.exact ?_, fun h ↦ ?_⟩
  · rw [quotientMk_eq_mk, quotientMk_eq_mk]
    exact mk_eq_mk_iff.mpr ⟨x i, congrFun hx i⟩
  · have hi (i : ι) := (mk_eq_mk_iff (σ := σ i) (a := a i) (b := b i)).mp
      (by simpa only [quotientMk_eq_mk] using Quotient.sound (h i))
    choose x hx using hi
    exact ⟨x, funext hx⟩

/-- Projection to the classes of the coordinates. -/
@[simp]
theorem piEquiv_mk (g : ∀ i, G i) :
    piEquiv σ (mk (piMap σ) g) = fun i ↦ mk (σ i) (g i) := by
  funext i
  simp only [← quotientMk_eq_mk, piEquiv, Equiv.trans_apply, Quotient.congrRight_mk,
    Setoid.piQuotientEquiv_symm_apply, Quotient.liftOn'_mk'']

/-- Each coordinate of the product equivalence is induced by evaluation at that index. -/
theorem piEquiv_apply (c : (piMap σ).TwistedConjClasses) (i : ι) :
    piEquiv σ c i = map (τ := σ i) (Pi.evalMonoidHom G i) (ext fun _ ↦ rfl) c := by
  obtain ⟨g, rfl⟩ := mk_surjective _ c
  rw [piEquiv_mk, map_mk, Pi.coe_evalMonoidHom]

/-- Assemble a family of representatives into a representative in the product. -/
@[simp]
theorem piEquiv_symm_mk (g : ∀ i, G i) :
    (piEquiv σ).symm (fun i ↦ mk (σ i) (g i)) = mk (piMap σ) g := by
  rw [Equiv.symm_apply_eq, piEquiv_mk]

end MonoidHom.TwistedConjClasses
