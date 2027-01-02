/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.RankOne.Coroot
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Connected
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity

/-!
# The homomorphism from `SL₂` of a root of a split reductive group

Let `T` be a split maximal torus of an affine group `G` and let `α` be a character of `T`. The
centralizer `Z_G(ker α)` is the closed subgroup in which the rank-one theory of a root takes place.
If `α` has a coroot, then the reflection is induced by a rational point of `Z_G(ker α)`, since it is
the identity on the characters modulo `α`.

Let `G` be a reductive group over a field of characteristic zero and let `α` be a root with coroot
`β`. The root spaces of `α` and `-α` contain an `sl₂`-triple, and the homomorphism `SL₂ → G` of the
triple takes values in `Z_G(ker α)`, because its differential does and `SL₂` is connected. Its
differential is injective and sends the matrix units to root vectors, and its restriction to the
diagonal torus is the coroot `β`.

## Main results

* `TauCeti.SplitMaximalTorus.IsCoroot.mem_centralizerKerWeylGroup`: the reflection is in the Weyl
  group of `Z_G(ker α)`.
* `TauCeti.SplitMaximalTorus.exists_mkQuotient_comp_eq_sl2CoordinateMap`: the homomorphism of an
  `sl₂`-triple of weight vectors takes values in `Z_G(ker α)`.
* `TauCeti.SplitMaximalTorus.IsCoroot.exists_hom_coordinateHopfAlgebra`: the homomorphism
  `SL₂ → Z_G(ker α)` of a root.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11.
* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43, SMF, 2014, Section 4.2.
-/

public section

open CategoryTheory Module Multiplicative TauCeti

universe u

namespace TauCeti.SplitMaximalTorus

section Ring

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  {T : SplitMaximalTorus R H r} {α : ULift.{u} (Fin r) →₀ ℤ}
  {β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ}

/-- **The reflection in a character with a coroot is in the Weyl group of `Z_G(ker α)`**: a rational
point that normalizes `T` and induces the reflection centralizes the kernel of `α`. -/
theorem IsCoroot.mem_centralizerKerWeylGroup [ConnectedSpace (PrimeSpectrum R)]
    (h : T.IsCoroot α β) :
    (mulAutMultiplicativeEquivIntLinearEquiv _).symm (reflection h.apply_self) ∈
      T.centralizerKerWeylGroup α := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ _).mp
    h.mem_weylGroup
  refine (T.mem_centralizerKerWeylGroup_iff α _).mpr ⟨g, ?_, hg⟩
  have hw (χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
      (mulAutMultiplicativeEquivIntLinearEquiv _).symm (reflection h.apply_self) χ =
        ofAdd (χ.toAdd - β χ.toAdd • α) := by
    rw [mulAutMultiplicativeEquivIntLinearEquiv_symm_apply_apply, reflection_apply]
  have hinv : BialgHom.normalizerCharacterHom T.coordinateMap.hom T.surjective g⁻¹ =
      (mulAutMultiplicativeEquivIntLinearEquiv _).symm (reflection h.apply_self) := by
    rw [map_inv, hg, ← map_inv, inv_eq_of_mul_eq_one_left]
    ext χ : 1
    exact involutive_reflection h.apply_self χ
  -- The reflection is the identity on the characters modulo `α`.
  have hc := (BialgHom.conjugatesBy_normalizerCharacterHom T.surjective g).mapDomainBialgHom_comp
    (QuotientGroup.mk' (Subgroup.zpowers (ofAdd α))) (w' := .id _) <| by
      rw [hinv]
      refine MonoidHom.ext fun χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ↦
        QuotientGroup.eq_iff_div_mem.mpr ?_
      refine Subgroup.mem_zpowers_iff.mpr ⟨-β χ.toAdd, toAdd.injective ?_⟩
      rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, hw, toAdd_div, toAdd_ofAdd,
        toAdd_zpow, toAdd_ofAdd, neg_smul, sub_sub_cancel_left]
  rw [← T.kerCoordinateMap_def] at hc
  rw [Subgroup.mem_subgroupOf, T.centralizerKerHopfIdeal_def]
  exact BialgHom.conjugatesBy_id_iff_mem_centralizerPointsSubgroup.mp hc

end Ring

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ} {α : ULift.{u} (Fin r) →₀ ℤ}

/-- **The homomorphism `SL₂ → G` of an `sl₂`-triple of weight vectors** of weights `0`, `α` and `-α`
for a split maximal torus takes values in the centralizer `Z_G(ker α)`. -/
theorem exists_mkQuotient_comp_eq_sl2CoordinateMap (T : SplitMaximalTorus k H r)
    {h x y : Dual k (Bialgebra.CotangentSpace k H)} (t : IsSl2Triple h x y)
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd (-α))) :
    ∃ φ : CommHopfAlgCat.quotient H (T.centralizerKerHopfIdeal α) ⟶
        SpecialLinear.coordinateHopfAlgebra k 2,
      CommHopfAlgCat.mkQuotient H (T.centralizerKerHopfIdeal α) ≫ φ =
        (t.mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))).sl2CoordinateMap := by
  refine (HopfIdeal.exists_mkQuotient_comp_eq_iff_range_derivationCompLieHom_le
    (SpecialLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k 2)
    (T.centralizerKerHopfIdeal α) _).mpr ?_
  have hmem {z} (n : ℤ)
      (hz : z ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd (n • α))) :
      Derivation.cotangentDualLieEquiv (R := k) (H := H) z ∈
        (T.centralizerKerHopfIdeal α).lieSubalgebra (B := k) := by
    rw [Derivation.cotangentDualLieEquiv_apply,
      T.cotangentLinearEquiv_mem_lieSubalgebra_centralizerKerHopfIdeal_iff]
    exact Submodule.mem_iSup_of_mem n hz
  have hx' := hmem 1 (by rwa [one_smul])
  have hy' := hmem (-1) (by rwa [neg_smul, one_smul])
  have hh' : Derivation.cotangentDualLieEquiv (R := k) (H := H) h ∈
      (T.centralizerKerHopfIdeal α).lieSubalgebra (B := k) := by
    rw [← t.lie_e_f, LieEquiv.map_lie]
    exact LieSubalgebra.lie_mem _ hx' hy'
  intro z hz
  obtain ⟨d, rfl⟩ := (LieHom.mem_range _ _).mp hz
  rw [derivationCompLieHom_apply, IsSl2Triple.derivationComp_sl2CoordinateMap,
    IsSl2TripleOrZero.toLieHom_apply]
  exact add_mem (add_mem (Submodule.smul_mem _ _ hx') (Submodule.smul_mem _ _ hy'))
    (Submodule.smul_mem _ _ hh')

/-- **The homomorphism `SL₂ → G` of a root of a reductive group**, over a field of characteristic
zero. Let `β` be the coroot of a root `α` of a split maximal torus `T`. There is a homomorphism
`SL₂ → Z_G(ker α) ⊆ G` with injective differential, which restricts to the coroot `β` on the
diagonal torus and whose differential sends the matrix units `E₀₁` and `E₁₀` into the root spaces of
`α` and `-α`. -/
theorem IsCoroot.exists_hom_coordinateHopfAlgebra
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {T : SplitMaximalTorus k H r} {β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ} (hβ : T.IsCoroot α β)
    (hα : ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ φ : CommHopfAlgCat.quotient H (T.centralizerKerHopfIdeal α) ⟶
        SpecialLinear.coordinateHopfAlgebra k 2,
      let f := CommHopfAlgCat.mkQuotient H (T.centralizerKerHopfIdeal α) ≫ φ
      Function.Injective (derivationCompLieHom (B := k) f.hom) ∧
      (SpecialLinear.simpleCorootCocharacter 1 k 0).comp f.hom =
        T.coordinateMap.hom.cocharacter β.toAddMonoidHom.toMultiplicative ∧
      derivationComp (B := k) f.hom ((SpecialLinear.tangentLieEquivSl 2).symm
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)) ∈
        (Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd α)).map
          (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ∧
      derivationComp (B := k) f.hom ((SpecialLinear.tangentLieEquivSl 2).symm
          (LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1)) ∈
        (Derivation.adjointWeightSpace T.coordinateMap.hom (ofAdd (-α))).map
          (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap := by
  obtain ⟨-, hα₂⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα₂
  obtain ⟨h, -, y, hy, t⟩ := T.exists_isSl2Triple_of_mem_adjointWeightSpace hH hβ.ne_zero hx hx₀
  obtain ⟨β', hβ', -, hc⟩ := T.exists_isCoroot_of_isSl2Triple t hx hy
  obtain rfl := hβ.unique hβ'
  obtain ⟨φ, hφ⟩ := T.exists_mkQuotient_comp_eq_sl2CoordinateMap t hx hy
  refine ⟨φ, ?_⟩
  simp only [hφ]
  refine ⟨IsSl2Triple.derivationCompLieHom_sl2CoordinateMap_injective _,
    (IsSl2Triple.cocharacter_def _).symm.trans hc.symm, ?_, ?_⟩
  · rw [IsSl2Triple.derivationComp_sl2CoordinateMap_symm,
      IsSl2TripleOrZero.toLieHom_single_zero_one]
    exact ⟨x, hx, (Derivation.cotangentDualLieEquiv_apply _).symm⟩
  · rw [IsSl2Triple.derivationComp_sl2CoordinateMap_symm,
      IsSl2TripleOrZero.toLieHom_single_one_zero]
    exact ⟨y, hy, (Derivation.cotangentDualLieEquiv_apply _).symm⟩

end TauCeti.SplitMaximalTorus
