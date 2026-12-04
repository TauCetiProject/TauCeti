/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Trivial conjugation on an abelian compositum

`IntermediateField.commutator_sup_restrictScalars_eq_one` uses
`IntermediateField.restrictNormalHomSupProd_injective` to show that the relative automorphisms
over one factor of a compositum are central when the other factor has commutative automorphisms.
-/

public section

namespace IntermediateField
open scoped commutatorElement

/-- If `L/F` and `A/F` are normal and `Gal(A/F)` is commutative, each automorphism of `L ⊔ A`
over `L` commutes with every automorphism of `L ⊔ A` over `F`. Thus in the Galois setting any
lift of an element of `Gal(L/F)` acts trivially by conjugation on `Gal(L ⊔ A / L)`.
See Fakhruddin–Khare–Patrikis, *Lifting and automorphy of reducible mod p Galois representations
over global fields*, Lemma 2.1 (arXiv:2008.12593v5). -/
theorem commutator_sup_restrictScalars_eq_one {F E : Type*} [Field F] [Field E]
    [Algebra F E] (L A : IntermediateField F E) [Normal F L] [Normal F A]
    [IsMulCommutative Gal(A/F)] (σ : Gal(↑(L ⊔ A)/F))
    (τ : Gal(↑(L ⊔ A)/↥(L.restrict (le_sup_left : L ≤ L ⊔ A)))) :
    ⁅σ, τ.restrictScalars F⁆ = 1 := by
  let : Algebra L ↑(L ⊔ A) := (inclusion le_sup_left).toAlgebra
  have : IsScalarTower F L ↑(L ⊔ A) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      ((inclusion le_sup_left : L →ₐ[F] ↑(L ⊔ A)).commutes x).symm
  have hL : (restrictNormalHomSupProd L A (τ.restrictScalars F)).1 = 1 := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap L ↑(L ⊔ A)).injective
    simp only [restrictNormalHomSupProd_apply, AlgEquiv.one_apply]
    exact (AlgEquiv.restrictNormal_commutes (τ.restrictScalars F) L x).trans
      (τ.commutes ⟨inclusion le_sup_left x, ⟨x, rfl⟩⟩)
  apply restrictNormalHomSupProd_injective L A
  rw [map_commutatorElement, map_one, commutatorElement_eq_one_iff_mul_comm]
  exact Prod.ext (by simp only [Prod.fst_mul, hL, mul_one, one_mul])
    (by simpa only [Prod.snd_mul] using mul_comm' _ _)

end IntermediateField
