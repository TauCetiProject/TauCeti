/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.SplitMultiplicative
public import TauCeti.NumberTheory.GaloisRepresentation.Protected
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Continuous
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion
import TauCeti.RepresentationTheory.Dual
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Split multiplicative reduction gives protected places

Let `E` be an elliptic curve with split multiplicative reduction over a nonarchimedean local field
`K`, given by a minimal equation, and let `n` be prime to the residue characteristic. We show that
`E[n]` is protected, that is, inertia acts on it nontrivially and unipotently, exactly when `n` does
not divide the valuation of the minimal discriminant. The same holds for the dual of `E[n]`, which
is the étale cohomology `H¹(E, ℤ/n)`.

If moreover `n = p` is prime and `K` contains the `p`-th roots of unity, then every automorphism
acts unipotently. At a protected place, in a basis in which a generator `τ` of tame inertia acts by
`[[1, 1], [0, 1]]`, each Frobenius lift `φ` then acts by an upper unitriangular matrix, and
`φ τ ^ m` acts trivially for some `m`.

These places are used to exclude cohomology classes inflated from the image of the residual
representation, which are ramified there.

## Main results

* `WeierstrassCurve.HasSplitMultiplicativeReduction.isProtectedAt_torsionGaloisRepresentation_iff`
  and `isProtectedAt_dual_torsionGaloisRepresentation_iff`: protection of `E[n]` and of its dual.
* `exists_frobenius_torsionGaloisRepresentation_eq_upperRightHom` and
  `exists_frobenius_dual_torsionGaloisRepresentation_eq_upperRightHom`, in the same namespace: the
  shape of Frobenius when `K` contains the `p`-th roots of unity.

## References

* CaptainSude, *Every elliptic curve over a CM number field is modular* (v1.0.0, 2026), the
  paragraph following Lemma 5.1, for `p = 5`.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, V.3 and V.6.
-/

public section

open Matrix.GeneralLinearGroup Module TauCeti ValuativeRel

namespace WeierstrassCurve.HasSplitMultiplicativeReduction

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The shape of inertia and Frobenius for a protected representation over `𝔽_p` on which the whole
Galois group acts unipotently, when `K` contains the `p`-th roots of unity. -/
private theorem exists_conj_of_isProtectedAt {p : ℕ} [Fact p.Prime] [HasEnoughRootsOfUnity K p]
    {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) (ZMod p)}
    (hρ : ρ.IsProtectedAt (inertiaSubgroup K)) (hρ' : ρ.IsProtectedAt ⊤)
    (hker : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup K)))
    (hp : p.Coprime (ringChar 𝓀[K])) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure = ⊤) :
    ∃ P : GL (Fin 2) (ZMod p), MulAut.conj P (ρ τ) = upperRightHom 1 ∧
      ∀ φ : Field.absoluteGaloisGroup K, IsArithFrobeniusLift K φ →
        (∃ c, MulAut.conj P (ρ φ) = upperRightHom c) ∧
        ∃ m : ℤ, IsArithFrobeniusLift K (φ * (τ : Field.absoluteGaloisGroup K) ^ m) ∧
          ρ (φ * (τ : Field.absoluteGaloisGroup K) ^ m) = 1 := by
  have hc := MonoidHom.isLocallyConstant_of_isOpen_ker ρ hker
  have hpp : ¬ ringChar 𝓀[K] ∣ p :=
    (CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.1 hp.symm
  have hq : (Nat.card 𝓀[K] : ZMod p) = 1 := by
    obtain ⟨j, hj⟩ :=
      dvd_natCard_residueField_sub_one (IsLocalRing.isUnit_natCast_iff_not_dvd.2 hpp)
    rw [← Nat.sub_add_cancel Nat.card_pos, hj]
    simp
  obtain ⟨P, hP⟩ := isConj_iff.1 (hρ.map_inertiaSubgroup_eq_zpowers_and_isConj hc hp hτ).2
  refine ⟨P, hP, fun φ hφ ↦ ?_⟩
  have hu := hρ'.isNilpotent_sub_one φ (Subgroup.mem_top φ)
  exact ⟨hρ.exists_frobenius_eq_upperRightHom hc hP hφ hq hu,
    hρ.exists_isArithFrobeniusLift_mul_zpow_apply_eq_one hc hp hτ hφ hq hu⟩

variable [DecidableEq (AlgebraicClosure K)] {E : WeierstrassCurve K} [E.IsElliptic]

/-- The matrices of the action of the absolute Galois group on `E[n]` in the basis `b`. -/
local notation "ρ[" b "]" =>
  MonoidHom.comp
    (Units.map (MulEquiv.toMonoidHom (AlgEquiv.toMulEquiv (LinearMap.toMatrixAlgEquiv b))))
    (Representation.asGroupHom (G := Field.absoluteGaloisGroup K)
      (torsionGaloisRepresentation (AlgebraicClosure K) E _))

/-- The matrices of the action of the absolute Galois group on the dual of `E[n]` in the basis
`b`. -/
local notation "ρᵛ[" b "]" =>
  MonoidHom.comp
    (Units.map (MulEquiv.toMonoidHom (AlgEquiv.toMulEquiv (LinearMap.toMatrixAlgEquiv b))))
    (Representation.asGroupHom (G := Field.absoluteGaloisGroup K)
      (Representation.dual (torsionGaloisRepresentation (AlgebraicClosure K) E _)))

/-- **Split multiplicative reduction gives protected places.** For `n` prime to the residue
characteristic, `E[n]` is protected exactly when `n` does not divide the normalized valuation of
the minimal discriminant. -/
theorem isProtectedAt_torsionGaloisRepresentation_iff {n : ℕ}
    (hE : E.HasSplitMultiplicativeReduction 𝒪[K]) (hn : n.Coprime (ringChar 𝓀[K]))
    (b : Basis (Fin 2) (ZMod n)
      (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (n : ℤ))) :
    ρ[b].IsProtectedAt (inertiaSubgroup K) ↔
      ¬ (n : ℤ) ∣ (normalizedValuation K E.Δ').toAdd := by
  rw [← hE.forall_mem_inertiaSubgroup_torsionGaloisRepresentation_eq_one_iff_dvd hn]
  refine (MonoidHom.isProtectedAt_unitsMap_toMatrixAlgEquiv_iff _ b).trans ?_
  exact and_iff_left fun σ hσ ↦
    ⟨2, hE.torsionGaloisRepresentation_sub_one_sq_eq_zero_of_mem_inertiaSubgroup hn hσ⟩

/-- `E[n]` over the algebraic closure is free of rank two over `ℤ/n`. -/
private theorem nonempty_basis_torsionBy_algebraicClosure (E : WeierstrassCurve K)
    [E.IsElliptic] {n : ℕ} (hn : n.Coprime (ringChar 𝓀[K])) :
    Nonempty (Basis (Fin 2) (ZMod n)
      (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (n : ℤ))) :=
  (E⁄(AlgebraicClosure K)).nonempty_basis_torsionBy n <| by
    simpa using (algebraMap K (AlgebraicClosure K)).injective.ne
      (natCast_ne_zero_of_coprime_ringChar hn)

/-- **Split multiplicative reduction gives protected places, for `H¹(E)`.** For `n` prime to the
residue characteristic, the dual of `E[n]`, which is the étale cohomology `H¹(E, ℤ/n)`, is
protected exactly when `n` does not divide the normalized valuation of the minimal discriminant. -/
theorem isProtectedAt_dual_torsionGaloisRepresentation_iff {n : ℕ}
    (hE : E.HasSplitMultiplicativeReduction 𝒪[K]) (hn : n.Coprime (ringChar 𝓀[K]))
    (b : Basis (Fin 2) (ZMod n) (Dual (ZMod n)
      (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (n : ℤ)))) :
    ρᵛ[b].IsProtectedAt (inertiaSubgroup K) ↔
      ¬ (n : ℤ) ∣ (normalizedValuation K E.Δ').toAdd := by
  obtain ⟨b'⟩ := nonempty_basis_torsionBy_algebraicClosure E hn
  rw [← hE.isProtectedAt_torsionGaloisRepresentation_iff hn b']
  exact MonoidHom.isProtectedAt_unitsMap_toMatrixAlgEquiv_dual_iff _ b' b

variable {p : ℕ} [Fact p.Prime] [HasEnoughRootsOfUnity K p]

/-- At a protected place with `μ_p ⊂ K`, the whole Galois group acts unipotently on `E[p]`. -/
private theorem isProtectedAt_top (hE : E.HasSplitMultiplicativeReduction 𝒪[K])
    (hp : p.Coprime (ringChar 𝓀[K])) (hΔ : ¬ (p : ℤ) ∣ (normalizedValuation K E.Δ').toAdd)
    (b : Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (p : ℤ))) :
    ρ[b].IsProtectedAt ⊤ := by
  refine (MonoidHom.isProtectedAt_unitsMap_toMatrixAlgEquiv_iff _ b).2 ⟨fun h ↦ ?_,
    fun σ _ ↦ hE.isNilpotent_torsionGaloisRepresentation_sub_one σ⟩
  exact hΔ ((hE.forall_mem_inertiaSubgroup_torsionGaloisRepresentation_eq_one_iff_dvd hp).1
    fun σ _ ↦ h (Subgroup.mem_top σ))

/-- **Inertia and Frobenius on `E[p]` at a protected place.** Let `K` contain the `p`-th roots of
unity, let `p` be different from the residue characteristic and not divide the valuation of the
minimal discriminant, and let `τ` lift a topological generator of `ℤ_p(1)`. In a suitable basis of
`E[p]`, `τ` acts by `[[1, 1], [0, 1]]` and each arithmetic Frobenius lift `φ` by some
`[[1, c], [0, 1]]`. Moreover some `φ τ ^ m`, which is again a Frobenius lift, acts trivially. -/
theorem exists_frobenius_torsionGaloisRepresentation_eq_upperRightHom
    (hE : E.HasSplitMultiplicativeReduction 𝒪[K]) (hp : p.Coprime (ringChar 𝓀[K]))
    (hΔ : ¬ (p : ℤ) ∣ (normalizedValuation K E.Δ').toAdd)
    (b : Basis (Fin 2) (ZMod p)
      (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (p : ℤ)))
    {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure = ⊤) :
    ∃ P : GL (Fin 2) (ZMod p), MulAut.conj P (ρ[b] τ) = upperRightHom 1 ∧
      ∀ φ : Field.absoluteGaloisGroup K, IsArithFrobeniusLift K φ →
        (∃ c, MulAut.conj P (ρ[b] φ) = upperRightHom c) ∧
        ∃ m : ℤ, IsArithFrobeniusLift K (φ * (τ : Field.absoluteGaloisGroup K) ^ m) ∧
          ρ[b] (φ * (τ : Field.absoluteGaloisGroup K) ^ m) = 1 := by
  refine exists_conj_of_isProtectedAt
    ((hE.isProtectedAt_torsionGaloisRepresentation_iff hp b).2 hΔ)
    (hE.isProtectedAt_top hp hΔ b) (MonoidHom.isOpen_ker_comp_left ?_ _) hp hτ
  exact Subgroup.isOpen_mono (fun σ hσ ↦ Units.ext (MonoidHom.mem_ker.1 hσ))
    (E.isOpen_ker_torsionGaloisRepresentation (NeZero.ne p))

/-- **Inertia and Frobenius on `H¹(E, 𝔽_p)` at a protected place.** The statement of
`exists_frobenius_torsionGaloisRepresentation_eq_upperRightHom` for the dual of `E[p]`. -/
theorem exists_frobenius_dual_torsionGaloisRepresentation_eq_upperRightHom
    (hE : E.HasSplitMultiplicativeReduction 𝒪[K]) (hp : p.Coprime (ringChar 𝓀[K]))
    (hΔ : ¬ (p : ℤ) ∣ (normalizedValuation K E.Δ').toAdd)
    (b : Basis (Fin 2) (ZMod p) (Dual (ZMod p)
      (AddSubgroup.torsionBy (E⁄(AlgebraicClosure K)).toAffine.Point (p : ℤ))))
    {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure = ⊤) :
    ∃ P : GL (Fin 2) (ZMod p), MulAut.conj P (ρᵛ[b] τ) = upperRightHom 1 ∧
      ∀ φ : Field.absoluteGaloisGroup K, IsArithFrobeniusLift K φ →
        (∃ c, MulAut.conj P (ρᵛ[b] φ) = upperRightHom c) ∧
        ∃ m : ℤ, IsArithFrobeniusLift K (φ * (τ : Field.absoluteGaloisGroup K) ^ m) ∧
          ρᵛ[b] (φ * (τ : Field.absoluteGaloisGroup K) ^ m) = 1 := by
  obtain ⟨b'⟩ := nonempty_basis_torsionBy_algebraicClosure E hp
  refine exists_conj_of_isProtectedAt
    ((hE.isProtectedAt_dual_torsionGaloisRepresentation_iff hp b).2 hΔ)
    ((MonoidHom.isProtectedAt_unitsMap_toMatrixAlgEquiv_dual_iff _ b' b).2
      (hE.isProtectedAt_top hp hΔ b')) (MonoidHom.isOpen_ker_comp_left ?_ _) hp hτ
  exact Subgroup.isOpen_mono (fun σ hσ ↦ Units.ext (Representation.ker_le_ker_dual _ hσ))
    (E.isOpen_ker_torsionGaloisRepresentation (NeZero.ne p))

end WeierstrassCurve.HasSplitMultiplicativeReduction
