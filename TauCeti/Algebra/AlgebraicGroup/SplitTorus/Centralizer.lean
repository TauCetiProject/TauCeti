/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Tangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Data.Matrix.DotProduct

/-!
# The centralizer of a split torus as the centralizer of a cocharacter

Let `T` be a split torus of finite rank with a homomorphism to an affine group `G` of finite type
over a field, for instance a split subtorus. The nontrivial weights of `T` on the Lie algebra of `G`
are finite in number, so some cocharacter of `T` pairs nontrivially with all of them. The
centralizer of `T` and the centralizer of such a cocharacter have the same Lie algebra. If `G` is
connected and the characteristic is zero, then the centralizer of a cocharacter is connected, so the
two centralizers are equal.

## Main results

* `BialgHom.exists_cocharacter_forall_ne_one`: a cocharacter that pairs nontrivially with every
  nontrivial adjoint weight.
* `BialgHom.exists_centralizerHopfIdeal_eq_leviDefiningHopfIdeal`: the centralizer of `T` is the
  centralizer of a cocharacter.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 21.
* T. A. Springer, *Linear Algebraic Groups* (second edition), Section 7.6.
-/

public section

open CategoryTheory TauCeti

namespace BialgHom

universe u v w

/-- **A cocharacter that is trivial on no root.** Let `π` be the coordinate map of a homomorphism
from a split torus of finite rank to an affine group over a commutative ring whose cotangent space
at the identity is finite projective, for instance a group of finite type over a field. The torus
has a cocharacter, here a homomorphism `ψ` from the characters to `ℤ`, that does not vanish on any
nontrivial weight of the adjoint representation. -/
theorem exists_cocharacter_forall_ne_one {R : Type u} {H : Type v} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {σ : Type w} [Finite σ]
    (π : H →ₐc[R] MonoidAlgebra R (SplitTorus.characterGroup σ)) :
    ∃ ψ : Multiplicative (σ →₀ ℤ) →* Multiplicative ℤ,
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, ψ χ ≠ 1 := by
  classical
  have := Fintype.ofFinite σ
  have hfin := Derivation.finite_nontrivialAdjointWeights π
  let m (χ : Multiplicative (σ →₀ ℤ)) : σ → ℤ := χ.toAdd
  obtain ⟨c, hc⟩ := (hfin.toFinset.image m).exists_forall_dotProduct_ne_zero fun v hv ↦ by
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hv
    have h1 := (Derivation.mem_nontrivialAdjointWeights.mp (hfin.mem_toFinset.mp hχ)).1
    exact fun h0 ↦ h1 (toAdd_eq_zero.mp (DFunLike.coe_injective h0))
  refine ⟨SplitTorus.cocharEquiv.symm c, fun χ hχ h ↦
    hc _ (Finset.mem_image_of_mem m (hfin.mem_toFinset.mpr hχ)) ?_⟩
  rw [dotProduct_comm, dotProduct, ← SplitTorus.pairing_ofAdd_cocharEquiv_symm,
    DiagonalizableGroup.pairing_def, ofAdd_toAdd, h, toAdd_one]

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {σ : Type u} [Finite σ]

/-- **The centralizer of a split torus of a connected group is the centralizer of a cocharacter** in
characteristic zero. The torus is given by the coordinate map `π` of a homomorphism to the group,
which need not be a closed immersion. -/
theorem exists_centralizerHopfIdeal_eq_leviDefiningHopfIdeal [CharZero k]
    [ConnectedSpace (PrimeSpectrum H)]
    (π : H →ₐc[k] MonoidAlgebra k (SplitTorus.characterGroup σ)) :
    ∃ l : H →ₐc[k] LaurentPolynomial k,
      BialgHom.centralizerHopfIdeal π = Cocharacter.leviDefiningHopfIdeal l := by
  have : Algebra.Smooth k H :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k H.obj)
  obtain ⟨ψ, hψ⟩ := π.exists_cocharacter_forall_ne_one
  refine ⟨π.cocharacter ψ, le_antisymm ?_ ?_⟩
  · refine HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected
      (BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _) ?_
    rw [← LieSubalgebra.toSubmodule_le_toSubmodule,
      BialgHom.lieSubalgebra_leviDefiningHopfIdeal_toSubmodule,
      BialgHom.lieSubalgebra_centralizerHopfIdeal_toSubmodule,
      BialgHom.toMultiplicativeBialgEquiv_comp_cocharacter,
      Derivation.adjointWeightSpace_mapDomainBialgHom_comp]
    refine Submodule.map_mono (iSup₂_le fun χ hχ ↦ ?_)
    by_cases h1 : χ = 1
    · rw [h1]
    · rw [Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights h1
        fun hmem ↦ hψ χ hmem hχ]
      exact bot_le
  · rw [BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal,
      BialgHom.toMultiplicativeBialgEquiv_comp_cocharacter]
    exact BialgHom.centralizerHopfIdeal_comp_le _ _

end BialgHom
