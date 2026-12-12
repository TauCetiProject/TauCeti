/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
public import TauCeti.LinearAlgebra.End.Coinvariants
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Determinant
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.Padics.SpecialLinearGroup.Lifting
import TauCeti.Topology.Algebra.Module.AutomaticContinuity
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Full `ℓ`-adic image from full residual image

Let `W` be an elliptic curve over a field `F`, let `K` be a separably closed Galois extension of
`F`, and let `ℓ ≥ 5` be a prime invertible in `K`. Fix a `ℤ_ℓ`-basis of the Tate module `T_ℓ E`, so
that the `ℓ`-adic Galois representation takes values in `GL₂(ℤ_ℓ)`. This file proves that if the
residual image contains `SL₂(𝔽_ℓ)` and the cyclotomic character of `Gal(K/F)` is onto `ℤ_ℓˣ`, then
every invertible matrix over `ℤ_ℓ` is the matrix of some Galois automorphism, and every
determinant-one matrix is the matrix of an automorphism in the kernel of the cyclotomic character.

The image is closed: the matrix coefficients of the representation are continuous, because the
Tate module is a finitely generated compact Hausdorff `ℤ_ℓ`-module, and `Gal(K/F)` is compact.
Serre's lifting lemma (`TauCeti.eq_top_of_isClosed_of_map_det_eq_top`) then shows that a closed
subgroup of `GL₂(ℤ_ℓ)` whose reduction contains `SL₂(𝔽_ℓ)` and whose determinant is onto is
everything, and the determinant of the representation is the cyclotomic character, by the Weil
pairing (`TauCeti.det_tateModuleGaloisRepresentation`).

The unipotent matrix `[[1, 1], [0, 1]]` has determinant one, so it is realised by an automorphism
fixing every `ℓ`-power root of unity; its coinvariants on `T_ℓ E` are free of rank one. Over `ℚ`
every cyclotomic polynomial is irreducible, so the cyclotomic character is onto, and full residual
image of an elliptic curve over `ℚ` gives both conclusions. This is the image condition (Im) under
which Burungale, Castella and Skinner prove Mazur's main conjecture integrally.

## Main results

* `WeierstrassCurve.continuous_toMatrix_tateModuleGaloisRepresentation`: the matrix of the
  representation in a basis depends continuously on the automorphism.
* `WeierstrassCurve.isClosed_range_toMatrix_tateModuleGaloisRepresentation`: for a Galois
  extension, the matrices of the representation form a closed set.
* `WeierstrassCurve.exists_toMatrix_tateModuleGaloisRepresentation_eq`: residual image containing
  `SL₂(𝔽_ℓ)` and surjective cyclotomic character give image `GL₂(ℤ_ℓ)`.
* `WeierstrassCurve.exists_cyclotomicCharacter_eq_one_and_toMatrix_eq`: under the same hypotheses
  the kernel of the cyclotomic character has image `SL₂(ℤ_ℓ)`.
* `WeierstrassCurve.exists_cyclotomicCharacter_eq_one_and_hasRankOneCoinvariants`: some automorphism
  in the kernel of the cyclotomic character has free rank-one coinvariants on `T_ℓ E`.
* `WeierstrassCurve.ellipticImage_of_residual_surjective`: for an elliptic curve over `ℚ` and
  `p ≥ 5`, full residual image gives full `p`-adic image and a cyclotomic-kernel element with free
  rank-one coinvariants.

## References

* J.-P. Serre, *Abelian `ℓ`-adic representations and elliptic curves*, W. A. Benjamin, 1968,
  IV-23, Lemma 3.
* A. Burungale, F. Castella, C. Skinner, arXiv:2405.00270, Theorem 1.2.2(b) and
  Remark 1.1.3(i): the image condition (Im).
* A. Landesman, A. Swaminathan, J. Tao, Y. Xu, arXiv:1607.04698, §1: full residual image of an
  elliptic curve and `ℓ ≥ 5` give full `ℓ`-adic image.
-/

public section

noncomputable section

open Matrix TauCeti
open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] (W : WeierstrassCurve F)
  {ℓ : ℕ} [Fact ℓ.Prime]

section Topology

variable [W.IsElliptic] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point))

/-- The matrix of the `ℓ`-adic Galois representation of an elliptic curve in a `ℤ_ℓ`-basis of the
Tate module depends continuously on the automorphism, for the Krull topology. -/
theorem continuous_toMatrix_tateModuleGaloisRepresentation :
    Continuous fun σ : K ≃ₐ[F] K ↦
      LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation ℓ σ) := by
  have : Module.Finite ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point) := .of_basis b
  have := isModuleTopology_of_finite_of_compactSpace (R := ℤ_[ℓ])
    (M := TateModule ℓ (W⁄K).toAffine.Point)
  exact (ModuleTopology.continuous_linearMap_apply_iff_continuous_toMatrix b b _).mp
    (W.continuous_tateModuleGaloisRepresentation_apply ℓ)

/-- For a Galois extension `K / F`, the matrices of the `ℓ`-adic Galois representation of an
elliptic curve in a `ℤ_ℓ`-basis of the Tate module form a closed set, since `Gal(K/F)` is
compact. -/
theorem isClosed_range_toMatrix_tateModuleGaloisRepresentation [IsGalois F K] :
    IsClosed (Set.range fun σ : K ≃ₐ[F] K ↦
      LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation ℓ σ)) :=
  (isCompact_range (W.continuous_toMatrix_tateModuleGaloisRepresentation b)).isClosed

end Topology

section Image

variable (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point))

/-- For an endomorphism of `T_ℓ E`, the algebra-equivalence matrix is the matrix in `b`. -/
private theorem toMatrixAlgEquiv_eq_toMatrix
    (f : TateModule ℓ (W⁄K).toAffine.Point →ₗ[ℤ_[ℓ]] TateModule ℓ (W⁄K).toAffine.Point) :
    LinearMap.toMatrixAlgEquiv b f = LinearMap.toMatrix b b f := by
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]

/-- The `ℓ`-adic Galois representation as a homomorphism to `GL₂(ℤ_ℓ)`, through a basis. -/
private def toGL : (K ≃ₐ[F] K) →* GL (Fin 2) ℤ_[ℓ] :=
  (Units.map (LinearMap.toMatrixAlgEquiv b : _ →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ])).comp
    (W.tateModuleGaloisRepresentation ℓ).asGroupHom

private theorem coe_toGL (σ : K ≃ₐ[F] K) :
    (W.toGL b σ : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) =
      LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation ℓ σ) := by
  simp [toGL, Representation.asGroupHom_apply, W.toMatrixAlgEquiv_eq_toMatrix]

variable [W.IsElliptic] [IsSepClosed K]

/-- The determinant of the matrix of the representation is the cyclotomic character, for any
decidable equality on `K`. -/
private theorem det_toMatrix_tateModuleGaloisRepresentation (hℓK : (ℓ : K) ≠ 0)
    (σ : K ≃ₐ[F] K) :
    (LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation ℓ σ)).det =
      cyclotomicCharacter K ℓ σ.toRingEquiv := by
  -- `TauCeti.det_tateModuleGaloisRepresentation` is stated with classical decidable equality.
  obtain rfl : ‹DecidableEq K› = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  rw [LinearMap.det_toMatrix, det_tateModuleGaloisRepresentation hℓK]

variable [IsGalois F K]

/-- If the residual image contains `SL₂(𝔽_ℓ)` and the cyclotomic character is onto `ℤ_ℓˣ`, then
the image of the representation in `GL₂(ℤ_ℓ)` is everything. -/
private theorem range_toGL_eq_top (hℓ : 5 ≤ ℓ) (hℓK : (ℓ : K) ≠ 0)
    (hsl : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ), M.det = 1 → ∃ σ : K ≃ₐ[F] K,
      (LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation ℓ σ)).map
        (PadicInt.toZMod (p := ℓ)) = M)
    (hχ : Function.Surjective fun σ : K ≃ₐ[F] K ↦ cyclotomicCharacter K ℓ σ.toRingEquiv) :
    (W.toGL b).range = ⊤ := by
  refine eq_top_of_isClosed_of_map_det_eq_top hℓ ?_ ?_ ?_
  · -- The image is the preimage of the closed set of matrices of the representation.
    have : ((W.toGL b).range : Set (GL (Fin 2) ℤ_[ℓ])) = Units.val ⁻¹'
        Set.range fun σ : K ≃ₐ[F] K ↦
          LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation ℓ σ) := by
      ext g
      simp only [MonoidHom.coe_range, Set.mem_range, Set.mem_preimage]
      refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, by rw [← hσ, W.coe_toGL]⟩, fun ⟨σ, hσ⟩ ↦ ⟨σ, ?_⟩⟩
      exact Units.ext (by rw [W.coe_toGL, hσ])
    rw [this]
    exact (W.isClosed_range_toMatrix_tateModuleGaloisRepresentation b).preimage
      Units.continuous_val
  · rintro _ ⟨s, rfl⟩
    obtain ⟨σ, hσ⟩ := hsl s s.property
    refine ⟨W.toGL b σ, ⟨σ, rfl⟩, Units.ext ?_⟩
    ext i j
    simp [GeneralLinearGroup.map_apply, W.coe_toGL, ← hσ]
  · refine eq_top_iff.mpr fun u _ ↦ ?_
    obtain ⟨σ, hσ⟩ := hχ u
    refine ⟨W.toGL b σ, ⟨σ, rfl⟩, Units.ext ?_⟩
    rw [GeneralLinearGroup.val_det_apply, W.coe_toGL,
      W.det_toMatrix_tateModuleGaloisRepresentation b hℓK, ← hσ]

/-- **Full residual image gives full `ℓ`-adic image.** Let `W` be an elliptic curve over `F`, let
`K` be a separably closed Galois extension of `F` and let `ℓ ≥ 5` be a prime invertible in `K`. In a
`ℤ_ℓ`-basis of the Tate module, if every determinant-one matrix over `𝔽_ℓ` is the reduction of the
matrix of some automorphism and the cyclotomic character is onto `ℤ_ℓˣ`, then every invertible
matrix over `ℤ_ℓ` is the matrix of some automorphism. -/
theorem exists_toMatrix_tateModuleGaloisRepresentation_eq (hℓ : 5 ≤ ℓ) (hℓK : (ℓ : K) ≠ 0)
    (hsl : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ), M.det = 1 → ∃ σ : K ≃ₐ[F] K,
      (LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation ℓ σ)).map
        (PadicInt.toZMod (p := ℓ)) = M)
    (hχ : Function.Surjective fun σ : K ≃ₐ[F] K ↦ cyclotomicCharacter K ℓ σ.toRingEquiv)
    {M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hM : IsUnit M.det) :
    ∃ σ : K ≃ₐ[F] K, LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation ℓ σ) = M := by
  obtain ⟨σ, hσ⟩ : ((M.isUnit_iff_isUnit_det.mpr hM).unit : GL (Fin 2) ℤ_[ℓ]) ∈ (W.toGL b).range :=
    W.range_toGL_eq_top b hℓ hℓK hsl hχ ▸ Subgroup.mem_top _
  exact ⟨σ, by rw [← W.coe_toGL, hσ, IsUnit.unit_spec]⟩

/-- **The cyclotomic kernel has image `SL₂(ℤ_ℓ)`.** Under the hypotheses of
`WeierstrassCurve.exists_toMatrix_tateModuleGaloisRepresentation_eq`, every determinant-one matrix
over `ℤ_ℓ` is the matrix of an automorphism in the kernel of the cyclotomic character, that is,
of an automorphism fixing every `ℓ`-power root of unity. -/
theorem exists_cyclotomicCharacter_eq_one_and_toMatrix_eq (hℓ : 5 ≤ ℓ) (hℓK : (ℓ : K) ≠ 0)
    (hsl : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ), M.det = 1 → ∃ σ : K ≃ₐ[F] K,
      (LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation ℓ σ)).map
        (PadicInt.toZMod (p := ℓ)) = M)
    (hχ : Function.Surjective fun σ : K ≃ₐ[F] K ↦ cyclotomicCharacter K ℓ σ.toRingEquiv)
    {M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hM : M.det = 1) :
    ∃ σ : K ≃ₐ[F] K, cyclotomicCharacter K ℓ σ.toRingEquiv = 1 ∧
      LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation ℓ σ) = M := by
  obtain ⟨σ, hσ⟩ := W.exists_toMatrix_tateModuleGaloisRepresentation_eq b hℓ hℓK hsl hχ
    (hM ▸ isUnit_one)
  refine ⟨σ, Units.ext ?_, hσ⟩
  rw [← W.det_toMatrix_tateModuleGaloisRepresentation b hℓK, hσ, hM, Units.val_one]

/-- **A cyclotomic-kernel element with free rank-one coinvariants.** Under the hypotheses of
`WeierstrassCurve.exists_toMatrix_tateModuleGaloisRepresentation_eq`, some automorphism `σ`
fixing every `ℓ`-power root of unity acts on `T_ℓ E` with coinvariants `T_ℓ E / (σ - 1) T_ℓ E`
free of rank one. -/
theorem exists_cyclotomicCharacter_eq_one_and_hasRankOneCoinvariants (hℓ : 5 ≤ ℓ)
    (hℓK : (ℓ : K) ≠ 0)
    (hsl : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod ℓ), M.det = 1 → ∃ σ : K ≃ₐ[F] K,
      (LinearMap.toMatrix b b (W.tateModuleGaloisRepresentation ℓ σ)).map
        (PadicInt.toZMod (p := ℓ)) = M)
    (hχ : Function.Surjective fun σ : K ≃ₐ[F] K ↦ cyclotomicCharacter K ℓ σ.toRingEquiv) :
    ∃ σ : K ≃ₐ[F] K, cyclotomicCharacter K ℓ σ.toRingEquiv = 1 ∧
      Module.End.HasRankOneCoinvariants (W.tateModuleGaloisRepresentation ℓ σ) := by
  obtain ⟨σ, hχσ, hσ⟩ := W.exists_cyclotomicCharacter_eq_one_and_toMatrix_eq b hℓ hℓK hsl hχ
    (M := !![1, 1; 0, 1]) (by simp [det_fin_two_of])
  refine ⟨σ, hχσ, ?_⟩
  set u := W.tateModuleGaloisRepresentation ℓ σ
  have hu : LinearMap.toMatrixAlgEquiv b u = !![1, 1; 0, 1] := by
    rw [W.toMatrixAlgEquiv_eq_toMatrix, hσ]
  have hd : LinearMap.toMatrixAlgEquiv b (u - 1) = !![0, 1; 0, 0] := by
    rw [map_sub, map_one, hu]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have : Module.Free ℤ_[ℓ] (TateModule ℓ (W⁄K).toAffine.Point) := .of_basis b
  refine Module.End.hasRankOneCoinvariants_of_sq_eq_zero_of_isUnimodular
    (by simp [Module.finrank_eq_card_basis b]) ?_ (x := b 1) ?_
  · apply (LinearMap.toMatrixAlgEquiv b).injective
    rw [map_pow, hd, map_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq]
  · refine Module.isUnimodular_of_apply_eq_one (f := b.coord 0) ?_
    have := congrFun (congrFun hd 0) 1
    simpa [LinearMap.toMatrixAlgEquiv_apply] using this

end Image

open scoped Classical in
/-- **Residual surjectivity gives the rank-one image condition.** Let `E` be an elliptic curve
over `ℚ` and `p ≥ 5` a prime, and fix a `ℤ_p`-basis of `T_p E`. If every invertible matrix over
`𝔽_p` is the reduction of the matrix of some automorphism of the algebraic closure of `ℚ`, then
every invertible matrix over `ℤ_p` is the matrix of some automorphism, and some automorphism
fixing every `p`-power root of unity acts on `T_p E` with free rank-one coinvariants. -/
theorem ellipticImage_of_residual_surjective (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ}
    [Fact p.Prime] (hp : 5 ≤ p)
    (b : Module.Basis (Fin 2) ℤ_[p] (TateModule p (E⁄(AlgebraicClosure ℚ)).toAffine.Point))
    (hsurj : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), IsUnit M.det →
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation p σ)).map
          (PadicInt.toZMod (p := p)) = M) :
    (∀ M : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit M.det →
      ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation p σ) = M) ∧
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      cyclotomicCharacter (AlgebraicClosure ℚ) p σ.toRingEquiv = 1 ∧
      Module.End.HasRankOneCoinvariants (E.tateModuleGaloisRepresentation p σ) := by
  have hpK : (p : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hsl (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (hM : M.det = 1) :=
    hsurj M (hM ▸ isUnit_one)
  have hχ : Function.Surjective fun σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ ↦
      cyclotomicCharacter (AlgebraicClosure ℚ) p σ.toRingEquiv := fun u ↦ by
    obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat p u
    exact ⟨σ, (localCyclotomicCharacter_apply p ℚ σ).symm.trans hσ⟩
  exact ⟨fun _ hM ↦ E.exists_toMatrix_tateModuleGaloisRepresentation_eq b hp hpK hsl hχ hM,
    E.exists_cyclotomicCharacter_eq_one_and_hasRankOneCoinvariants b hp hpK hsl hχ⟩

end WeierstrassCurve
