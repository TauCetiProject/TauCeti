/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Conjugation

/-!
# Scalar transport of isomorphisms induced by conjugation

An automorphism of the scalar extension acts on the coefficients of each group algebra.
The two coordinate maps can also relabel the characters, independently on the two sides.
Transporting the conjugating point then gives the induced isomorphism in the new labels.
-/

public section

open TauCeti
open scoped TensorProduct

namespace BialgHom

universe u

variable {k L H : Type u} [CommRing k] [CommRing L] [Algebra k L] [CommRing H] [HopfAlgebra k H]
  {X X' Y Y' : Type*} [CommMonoid X] [CommMonoid X'] [CommMonoid Y] [CommMonoid Y']

/-- If the two restriction maps intertwine a scalar automorphism up to relabelling by
`a` and `b`, the isomorphism induced by the transported point is `b ∘ u ∘ a⁻¹`. -/
theorem IsConjugationEquiv.map_of_semilinear
    {π : L ⊗[k] H →ₐc[L] MonoidAlgebra L X} {π' : L ⊗[k] H →ₐc[L] MonoidAlgebra L X'}
    {ρ : L ⊗[k] H →ₐc[L] MonoidAlgebra L Y} {ρ' : L ⊗[k] H →ₐc[L] MonoidAlgebra L Y'}
    {u : X ≃* Y} (h : π.IsConjugationEquiv ρ u) (σ : L ≃ₐ[k] L)
    (a : X ≃* X') (b : Y ≃* Y')
    (ha : ∀ x, π' (σ • x) = MonoidAlgebra.domCongr L L a
      (MonoidAlgebra.mapAlgHom _ (σ : L →ₐ[k] L) (π x)))
    (hb : ∀ x, ρ' (σ • x) = MonoidAlgebra.domCongr L L b
      (MonoidAlgebra.mapAlgHom _ (σ : L →ₐ[k] L) (ρ x))) :
    π'.IsConjugationEquiv ρ' ((a.symm.trans u).trans b) := by
  rw [isConjugationEquiv_iff] at h ⊢
  obtain ⟨g, hg⟩ := h
  refine ⟨(SemilinearAut.standard H σ).toPointsAut g, AlgHom.ext fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := MulAction.surjective σ z
  have hc := TauCeti.CommHopfAlgCat.scalarConjIso_innerConjugationIso
    (H := CommHopfAlgCat.of k H) σ g
  have he := congrArg (fun i ↦ i.hom.hom) hc
  rw [TauCeti.CommHopfAlgCat.scalarConjIso_hom, CommHopfAlgCat.hom_ofHom] at he
  have hx := AlgHom.congr_fun hg x
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, coe_toAlgHom] at hx ⊢
  rw [← CommHopfAlgCat.innerConjugationIso_hom_toAlgHom
    (TauCeti.CommHopfAlgCat.baseChange (K := L) (CommHopfAlgCat.of k H)), coe_toAlgHom,
    ← he, scalarConj_apply, inv_smul_smul σ x, hb, ha, ← coe_toAlgHom
      ((TauCeti.CommHopfAlgCat.baseChange (K := L)
        (CommHopfAlgCat.of k H)).innerConjugationIso g).hom.hom,
    CommHopfAlgCat.innerConjugationIso_hom_toAlgHom, hx]
  generalize π x = y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single χ c => simp [MonoidAlgebra.domCongr_single]

end BialgHom
