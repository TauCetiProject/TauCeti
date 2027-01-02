/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Enriques.NumericalLattice
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Basic
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.SmallRankUnimodular
import TauCeti.NumberTheory.IntegralLattice.Unimodular.Indefinite

/-!
# The Enriques integral normal form

An even unimodular lattice of signature `(1, 0, 9)` is integrally isometric to
`U ⊕ E₈(-1)`. Being indefinite, such a lattice has a rational isotropic vector
(`TauCeti.IntegralLattice.IsUnimodular.not_anisotropic_norm`), which splits off an integral
hyperbolic plane. The negative definite complement is identified by rank-eight uniqueness.

This is the signature `(1, 0, 9)` case of Milnor's classification of indefinite even unimodular
lattices, and the proof specializes his argument: split off a hyperbolic plane along an isotropic
vector, then identify the definite complement. The Dolgachev reference supplies the sign convention
and the application to Enriques surfaces.

For a finite free integral form the isometry is defined on the original module via the canonical
carrier equivalence. This applies to the free intersection pairing of an Enriques surface once its
evenness, unimodularity, and signature are known.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Chapter II.
* I. Dolgachev, *A brief introduction to Enriques surfaces*, §3, pp. 8–9,
  [arXiv:1412.7744v2](https://arxiv.org/abs/1412.7744v2).
-/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- Every even unimodular lattice of signature `(1, 0, 9)` is isometric to the Enriques lattice. -/
theorem nonempty_isometry_enriquesNumericalLattice (he : L.IsEven) (hu : L.IsUnimodular)
    (hs : L.signature = (1, 0, 9)) : Nonempty (Isometry L enriquesNumericalLattice) := by
  have hind : L.IsIndefinite := by
    have h := hs
    simp only [signature, Prod.mk.injEq] at h
    exact L.isIndefinite_iff_sigPos_pos_and_sigNeg_pos.mpr ⟨by omega, by omega⟩
  obtain ⟨S, hCe, hCu, ⟨split⟩⟩ :=
    hu.exists_isometry_hyperbolicPlane_orthogonalSum he (hu.not_anisotropic_norm hind)
  let C := ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S)
  have hsum : (hyperbolicPlane.orthogonalSum C).signature = (1, 0, 9) :=
    split.signature_eq.trans hs
  have hU := hyperbolicPlane_signature
  simp only [signature_orthogonalSum, signature, Prod.mk.injEq] at hsum hU
  have hCs : C.signature = (0, 0, 8) := by
    simp only [signature, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  have hpos : (-C).IsPosDef := by
    rw [isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero, sigNull_neg, sigNeg_neg]
    exact ⟨congrArg (fun s ↦ s.2.1) hCs, congrArg Prod.fst hCs⟩
  have hrank : Module.finrank ℤ ↥(-C) = 8 := by
    have h := hpos.signature_eq
    rw [signature_neg] at h
    exact (congrArg Prod.fst h).symm.trans (congrArg (fun s ↦ s.2.2) hCs)
  obtain ⟨e⟩ := hpos.nonempty_isometry_typeE₈RootLattice_of_isEven
    ((isUnimodular_neg_iff C).mpr hCu) ((isEven_neg_iff C).mpr hCe) hrank
  have eneg : Isometry (-(-C)) (-typeE₈RootLattice) := e.symm.smul (-1)
  rw [neg_neg] at eneg
  rw [enriquesNumericalLattice_def]
  exact ⟨split.symm.trans ((Isometry.refl _).orthogonalSum eneg)⟩

end TauCeti.IntegralLattice

namespace LinearMap.BilinForm

open TauCeti.IntegralLattice

variable {M : Type*} [AddCommGroup M]

/-- The Enriques normal form preserves the original pairing on the finite free integral module. -/
theorem nonempty_enriquesNumericalLattice_integralForm_isometryEquiv
    [Module.Free ℤ M] [Module.Finite ℤ M]
    (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm)
    (he : (ofIntegralForm B hB).IsEven) (hu : (ofIntegralForm B hB).IsUnimodular)
    (hs : (ofIntegralForm B hB).signature = (1, 0, 9)) :
    Nonempty (B.IsometryEquiv enriquesNumericalLattice.integralForm) := by
  obtain ⟨e⟩ := nonempty_isometry_enriquesNumericalLattice he hu hs
  exact ⟨(ofIntegralForm.carrierIsometry B hB).trans e.toIntegralFormIsometryEquiv⟩

end LinearMap.BilinForm
