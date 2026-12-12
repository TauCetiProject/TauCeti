/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.OrthogonalSum
public import TauCeti.Analysis.HeisenbergModel.SelfDualLattice
import TauCeti.Topology.Algebra.Group.Quotient.CompactProd

/-!
# Self-dual lattices of an orthogonal sum

Let `φ : W₁ × W₂ ≃ W` be an orthogonal sum of Heisenberg data with vacua
(`TauCeti.HeisenbergDatum.OrthogonalSum`), and let `φ₁ : I₁ →+ W₁`, `φ₂ : I₂ →+ W₂` be lattices of
the two summands. Their *product lattice* is the lattice `(γ₁, γ₂) ↦ φ (φ₁ γ₁, φ₂ γ₂)` of `W`. It
is self-dual when `φ₁` and `φ₂` are, and, when `W₁` and `W₂` have separately continuous addition,
the quotient of `W` by it is compact when those of `W₁` and `W₂` are.

Self-duality and compactness of the quotient are the hypotheses on the lattice in
`TauCeti.ReproducingModel.exists_isThetaFunctional`. So once that theorem's other hypotheses, on
`W`, the reproducing model and the measure on the quotient, are in place, it applies to the product
lattice of self-dual lattices with compact quotients.

## Main definitions

* `TauCeti.HeisenbergDatum.OrthogonalSum.prodLattice`: the product of lattices of the two summands.

## Main results

* `TauCeti.HeisenbergDatum.OrthogonalSum.isSelfDualLattice_prodLattice`: the product of self-dual
  lattices is self-dual.
* `TauCeti.HeisenbergDatum.OrthogonalSum.compactSpace_quotient_prodLattice`: if the summands have
  separately continuous addition, the quotient by the product lattice is compact when those of the
  summands are.

## Attribution

The product lattice is the lattice used in `New.exists_isThetaFunctional_signedSpace` in
`src/Lib/Weil/Construction/AdelicRepresentation.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), there for the orthogonal sum of hermitian spaces of
rank one over a CM field. Here it is stated for any orthogonal sum of Heisenberg data, and proved
independently.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

namespace TauCeti

namespace HeisenbergDatum

namespace OrthogonalSum

variable {W W₁ W₂ : Type*} [AddCommGroup W] [TopologicalSpace W] [AddCommGroup W₁]
  [TopologicalSpace W₁] [AddCommGroup W₂] [TopologicalSpace W₂] {I₁ I₂ : Type*} [AddCommGroup I₁]
  [AddCommGroup I₂] {β : HeisenbergDatum W} {β₁ : HeisenbergDatum W₁} {β₂ : HeisenbergDatum W₂}
  {e : W → ℂ} {e₁ : W₁ → ℂ} {e₂ : W₂ → ℂ} (S : β.OrthogonalSum β₁ β₂ e e₁ e₂)

/-- The **product lattice** of lattices `φ₁ : I₁ →+ W₁` and `φ₂ : I₂ →+ W₂` of the two summands of
an orthogonal sum `φ : W₁ × W₂ ≃ W`: the lattice `(γ₁, γ₂) ↦ φ (φ₁ γ₁, φ₂ γ₂)` of `W`, the image of
`φ₁(I₁) × φ₂(I₂)` under `φ`. -/
def prodLattice (φ₁ : I₁ →+ W₁) (φ₂ : I₂ →+ W₂) : I₁ × I₂ →+ W :=
  S.equiv.toAddEquiv.toAddMonoidHom.comp (φ₁.prodMap φ₂)

/-- The vector of the product lattice at `(γ₁, γ₂)` is `φ (φ₁ γ₁, φ₂ γ₂)`. -/
@[simp]
theorem prodLattice_apply (φ₁ : I₁ →+ W₁) (φ₂ : I₂ →+ W₂) (γ : I₁ × I₂) :
    S.prodLattice φ₁ φ₂ γ = S.equiv (φ₁ γ.1, φ₂ γ.2) :=
  (rfl)

variable {φ₁ : I₁ →+ W₁} {φ₂ : I₂ →+ W₂}

/-- **The product of self-dual lattices is self-dual**: if `φ₁` and `φ₂` are self-dual lattices of
the summands of an orthogonal sum, then `(γ₁, γ₂) ↦ φ (φ₁ γ₁, φ₂ γ₂)` is a self-dual lattice of the
sum. -/
theorem isSelfDualLattice_prodLattice (hφ₁ : β₁.IsSelfDualLattice φ₁)
    (hφ₂ : β₂.IsSelfDualLattice φ₂) : β.IsSelfDualLattice (S.prodLattice φ₁ φ₂) where
  apply_eq_one a b := by
    simp [S.apply_equiv_equiv, hφ₁.apply_eq_one, hφ₂.apply_eq_one]
  mem_range_of_forall x hx := by
    -- Testing against the lattice vectors of one summand at a time.
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := S.equiv.surjective x
    obtain ⟨a, rfl⟩ := hφ₁.mem_range_of_forall y₁ fun γ ↦ by
      simpa [S.apply_equiv_equiv, β₂.zero_apply] using hx (γ, 0)
    obtain ⟨b, rfl⟩ := hφ₂.mem_range_of_forall y₂ fun γ ↦ by
      simpa [S.apply_equiv_equiv, β₁.zero_apply] using hx (0, γ)
    exact AddMonoidHom.mem_range.2 ⟨(a, b), S.prodLattice_apply φ₁ φ₂ (a, b)⟩
  eq_zero_of_forall γ hγ := Prod.ext
    (hφ₁.eq_zero_of_forall γ.1 fun x ↦ by
      simpa [S.apply_equiv_equiv, β₂.apply_zero] using hγ (S.equiv (x, 0)))
    (hφ₂.eq_zero_of_forall γ.2 fun x ↦ by
      simpa [S.apply_equiv_equiv, β₁.apply_zero] using hγ (S.equiv (0, x)))
  finite_preimage K hK := by
    -- The preimage lies in the product of the preimages of the two projections of `φ⁻¹ K`.
    have hK' := hK.image S.equiv.symm.continuous
    refine ((hφ₁.finite_preimage _ (hK'.image continuous_fst)).prod
      (hφ₂.finite_preimage _ (hK'.image continuous_snd))).subset ?_
    rintro ⟨a, b⟩ h
    rw [Set.mem_preimage, prodLattice_apply] at h
    have h' : (φ₁ a, φ₂ b) ∈ S.equiv.symm '' K := ⟨_, h, S.equiv.symm_apply_apply (φ₁ a, φ₂ b)⟩
    exact ⟨⟨_, h', rfl⟩, ⟨_, h', rfl⟩⟩

/-- **The quotient by the product lattice is compact** when the summands have separately continuous
addition and their quotients by their lattices are compact. -/
theorem compactSpace_quotient_prodLattice [SeparatelyContinuousAdd W₁]
    [SeparatelyContinuousAdd W₂] [CompactSpace (W₁ ⧸ φ₁.range)] [CompactSpace (W₂ ⧸ φ₂.range)] :
    CompactSpace (W ⧸ (S.prodLattice φ₁ φ₂).range) := by
  rw [prodLattice, AddMonoidHom.range_comp, AddMonoidHom.range_prodMap]
  have hc : ⇑S.equiv.toAddEquiv.toAddMonoidHom = ⇑S.equiv := by
    rw [AddEquiv.coe_toAddMonoidHom, ContinuousAddEquiv.toAddEquiv_eq_coe, AddEquiv.coe_toAddEquiv]
  exact AddSubgroup.compactSpace_quotient_map_prod _ _ (hc ▸ S.equiv.continuous)
    (hc ▸ S.equiv.surjective)

end OrthogonalSum

end HeisenbergDatum

end TauCeti
