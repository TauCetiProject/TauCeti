/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Quotient
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Existence
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Translate
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Reductive
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Semidirect
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.WeilRestriction
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.Unipotent
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
import TauCeti.Topology.Algebra.Group.FiniteType
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Finiteness of class numbers

Let `G` be an affine group of finite type over a number field `F`. This file proves that the class
set `G(F)\G(𝔸_{F,f})/U` is finite for every open subgroup `U` of `G(𝔸_{F,f})`. The group `G` need
not be connected, reductive or a subgroup of a given `GLₙ`. Equivalently, `G(𝔸_F)` is the union of
finitely many double cosets `G(F) xᵢ G(F_∞) U`. Since `G(𝔸_{F,f})` has a compact open subgroup, it
follows that `G(𝔸_{F,f}) = G(F) K` for a compact set `K`, so `G(𝔸_{F,f}) ⧸ G(F)` is compact.

For `G = 𝔾ₘ` and `U` the integral ideles this is the finiteness of the ideal class group of `F`.

The proof reduces to reductive groups over `ℚ` in three steps.

* Restriction of scalars from `F` to `ℚ` does not change the class sets
  (`TauCeti.Algebra.WeilRestriction.classSetEquiv`), so `F = ℚ`.
* Over `ℚ` the unipotent radical `N` of `G` has a complement `L`, which is linearly reductive. Since
  `N` has strong approximation, every double coset meets `L(𝔸_{ℚ,f})`
  (`TauCeti.AdelicPoints.finite_classSet_of_isComplement`), so `G = L`.
* Embed the linearly reductive group `G` in `GLₙ`. It is the stabilizer of a vector with closed
  orbit in a representation of `GLₙ`, and by Kempf and Ness a translate of this vector has a
  stabilizer whose real points are stable under transposition. Reduction theory now applies
  (`TauCeti.AdelicPoints.finite_classSet_of_isLinearlyReductive`).

## Main results

* `TauCeti.AdelicPoints.finite_classSet`: finiteness of `G(F)\G(𝔸_{F,f})/U`.
* `TauCeti.AdelicPoints.finite_levelQuotient_top` and
  `TauCeti.AdelicPoints.exists_finite_range_diagonal_mul_mul_levelSubgroup_eq_univ`: the same in
  terms of `G(𝔸_F)`.
* `TauCeti.AdelicPoints.exists_isCompact_range_finiteDiagonal_mul_eq_univ_of_finiteType`: the
  equality `G(𝔸_{F,f}) = G(F) K`. The quotient `G(𝔸_{F,f}) ⧸ G(F)` is compact by an instance.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Theorem 5.1, p. 19.
* G. Kempf and L. Ness, *The length of vectors in representation spaces*, in Algebraic Geometry
  (Copenhagen 1978), Lecture Notes in Math. 732, Springer, 1979, 233–243.
* G. D. Mostow, *Self-adjoint groups*, Ann. of Math. 62 (1955), 44–55, for the transposition-stable
  conjugate of a reductive group.
-/

public section

open IsDedekindDomain NumberField WithConv Matrix
open scoped Pointwise

universe v

namespace TauCeti.AdelicPoints

open FiniteTypeCommHopfAlgCat
open GeneralLinear (matrixHom)

/-! ### Reductive groups over `ℚ` -/

/-- The real points of a linearly reductive subgroup of `GLₙ` over `ℚ` are conjugate to a group that
is stable under transposition. -/
private theorem exists_forall_star_mem_map_conj_range_onPoints {H : Type v} [CommRing H]
    [HopfAlgebra ℚ H] (e : GeneralLinear.ClosedImmersion ℚ H)
    (hH : Coalgebra.IsLinearlyReductive.{0, v, 0} ℚ H) :
    ∃ a : GL (Fin e.dim) ℝ, ∀ g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom,
      star g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom := by
  obtain ⟨m, φ, w, hG, hw⟩ := e.exists_mem_range_onPoints_iff_and_isClosed_range hH
  obtain ⟨a, ha⟩ := GeneralLinear.exists_forall_matrixHom_star_mulVec_eq φ hw
  let c : GL (Fin e.dim) ℝ →* GL (Fin e.dim) ℂ := GeneralLinearGroup.map (algebraMap ℝ ℂ)
  -- The group `a G(ℝ) a⁻¹` consists of the real matrices that fix `a w` as complex matrices.
  have hmem (g : GL (Fin e.dim) ℝ) :
      g ∈ (e.onPoints ℝ).range.map (MulAut.conj a).toMonoidHom ↔
        (matrixHom φ ℂ (c g)).val *ᵥ
            (Complex.ofReal ∘ ((matrixHom φ ℝ a).val *ᵥ (algebraMap ℚ ℝ ∘ w))) =
          Complex.ofReal ∘ ((matrixHom φ ℝ a).val *ᵥ (algebraMap ℚ ℝ ∘ w)) := by
    have h := GeneralLinear.comp_matrixHom_mulVec φ (IsScalarTower.toAlgHom ℚ ℝ ℂ) g
      ((matrixHom φ ℝ a).val *ᵥ (algebraMap ℚ ℝ ∘ w))
    rw [IsScalarTower.coe_toAlgHom, IsScalarTower.coe_toAlgHom', Complex.coe_algebraMap] at h
    rw [← h, Complex.ofReal_injective.comp_left.eq_iff, mulVec_mulVec, ← Units.val_mul, ← map_mul,
      eq_comm, MonoidHom.mulVec_eq_mulVec_iff, ← mul_assoc, ← hG, Subgroup.mem_map_equiv,
      MulAut.conj_symm_apply, ← MonoidHom.coe_range, SetLike.mem_coe]
  have hstar (g : GL (Fin e.dim) ℝ) : c (star g) = star (c g) := by
    ext
    simp [c]
  exact ⟨a, fun g hg ↦ (hmem _).2 (hstar g ▸ ha _ ((hmem g).1 hg))⟩

/-- The case of a linearly reductive group over `ℚ`. -/
private theorem finite_classSet_of_linearlyReductive_rat {H : Type v} [CommRing H]
    [HopfAlgebra ℚ H] [Algebra.FiniteType ℚ H]
    (hH : Coalgebra.IsLinearlyReductive.{0, v, 0} ℚ H)
    {U : Subgroup (FiniteAdelicPoints ℤ ℚ H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints ℤ ℚ H))) : Finite (ClassSet U) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (GeneralLinear.ClosedImmersion ℚ H))
  obtain ⟨a, ha⟩ := exists_forall_star_mem_map_conj_range_onPoints e hH
  exact finite_classSet_of_isLinearlyReductive hH ha hU

/-! ### Groups of finite type over `ℚ` -/

/-- The case of a finite-type group over `ℚ` whose coordinate algebra is in the lowest universe. -/
private theorem finite_classSet_rat_zero (G : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
    {U : Subgroup (FiniteAdelicPoints ℤ ℚ G)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints ℤ ℚ G))) : Finite (ClassSet U) := by
  have := HopfAlgebra.smooth_of_charZero ℚ G
  obtain ⟨J, hJ⟩ := exists_isComplement_unipotentRadicalDefiningIdeal G
  have hN := ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).1
    (smoothUnipotent_unipotentRadical G)).2.hasStrongApproximation ℤ ∅
  have : Algebra.FiniteType ℚ (CommHopfAlgCat.quotient G.obj J) :=
    (FiniteTypeCommHopfAlgCat.quotient G J).property
  have hL := linearlyReductive_quotient_of_isComplement_unipotentRadicalDefiningIdeal hJ
  have : Finite (ClassSet (U.comap
      (BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj J).hom))) :=
    finite_classSet_of_linearlyReductive_rat ((linearlyReductiveCommHopfAlgProperty_iff ℚ _).1 hL)
      (hU.preimage (BialgHom.continuous_mapDomain _))
  exact finite_classSet_of_isComplement (G := G.obj) hJ
    (isNormal_unipotentRadicalDefiningIdeal G) hN hU

/-- The case of a finite-type group over `ℚ`. Its coordinate algebra is a quotient of that of some
`GLₙ`, hence isomorphic to one in the lowest universe. -/
private theorem finite_classSet_rat {H : Type*} [CommRing H] [HopfAlgebra ℚ H]
    [Algebra.FiniteType ℚ H] {U : Subgroup (FiniteAdelicPoints ℤ ℚ H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints ℤ ℚ H))) : Finite (ClassSet U) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (GeneralLinear.ClosedImmersion ℚ H))
  let i := (HopfIdeal.kerLiftBialgEquiv e.coord e.surjective).symm
  have : Finite (ClassSet (U.comap (BialgHom.mapDomain i.toBialgHom))) :=
    finite_classSet_rat_zero (.of ℚ _) (hU.preimage (BialgHom.continuous_mapDomain i.toBialgHom))
  exact .of_surjective _ (ClassSet.map_surjective i.toBialgHom le_rfl fun x ↦ by
    simpa using (i.mapDomainMulEquiv (A := FiniteAdeleRing ℤ ℚ)).surjective x)

/-! ### Groups of finite type over a number field -/

variable {R F H : Type*} [CommRing R] [IsDedekindDomain R] [Algebra.IsIntegral ℤ R] [Field F]
  [NumberField F] [Algebra R F] [IsFractionRing R F] [CommRing H] [HopfAlgebra F H]
  [Algebra.FiniteType F H]

/-- The case `R = 𝓞 F` of `finite_classSet`, by restriction of scalars to `ℚ`. -/
private theorem finite_classSet_ringOfIntegers {U : Subgroup (FiniteAdelicPoints (𝓞 F) F H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints (𝓞 F) F H))) : Finite (ClassSet U) := by
  let e := (ClassSet.extensionEquiv ℤ _).trans (Algebra.WeilRestriction.classSetEquiv ℚ F U)
  refine @Finite.of_equiv _ _ (finite_classSet_rat ?_) e
  exact (hU.preimage
    (Algebra.WeilRestriction.finiteAdelicPointsContinuousMulEquiv ℚ F H).continuous).preimage
      (finiteAdelicPointsExtensionContinuousMulEquiv ℤ ℚ _ (𝓞 ℚ)).continuous

/-- **Finiteness of class numbers.** Let `G` be an affine group of finite type over a number field
`F` and `U` an open subgroup of `G(𝔸_{F,f})`. Then `G(F)\G(𝔸_{F,f})/U` is finite. The finite adeles
are formed with a Dedekind domain `R` that is integral over `ℤ` with fraction field `F`, such as
`𝓞 F`, or `ℤ` for `F = ℚ`. -/
theorem finite_classSet {U : Subgroup (FiniteAdelicPoints R F H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R F H))) : Finite (ClassSet U) := by
  -- `R` is the ring of integers of `F`, so the finite adeles may be formed with `𝓞 F`.
  obtain ⟨_, _, _⟩ := RingOfIntegers.exists_algebra_isScalarTower_isIntegral R F
  let j := finiteAdelicPointsExtensionContinuousMulEquiv R F H (𝓞 F)
  let V := U.comap (j.symm : FiniteAdelicPoints (𝓞 F) F H →* FiniteAdelicPoints R F H)
  have : Finite (ClassSet V) := finite_classSet_ringOfIntegers (hU.preimage j.symm.continuous)
  convert Finite.of_equiv _ (ClassSet.extensionEquiv R V).symm
  ext x
  simp [V, j]

/-- For an open subgroup `U` of `G(𝔸_{F,f})` the double coset space `G(F)\G(𝔸_F)/G(F_∞)U` is
finite. -/
theorem finite_levelQuotient_top {U : Subgroup (FiniteAdelicPoints R F H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R F H))) : Finite (LevelQuotient U ⊤) :=
  have := finite_classSet hU
  .of_injective _ (LevelQuotient.toClassSet_top_injective U)

/-- **Finiteness of class numbers, adelic form.** For an open subgroup `U` of `G(𝔸_{F,f})` there are
finitely many `x₁, …, x_h` in `G(𝔸_F)` such that `G(𝔸_F)` is the union of the sets
`G(F) xᵢ G(F_∞) U`. -/
theorem exists_finite_range_diagonal_mul_mul_levelSubgroup_eq_univ
    {U : Subgroup (FiniteAdelicPoints R F H)}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R F H))) :
    ∃ S : Set (AdelicPoints R F H), S.Finite ∧
      ((diagonal R F H).range : Set (AdelicPoints R F H)) * S *
        (levelSubgroup U ⊤ : Set (AdelicPoints R F H)) = Set.univ := by
  have := finite_levelQuotient_top hU
  refine ⟨Set.range fun q : LevelQuotient U ⊤ ↦ q.out, Set.finite_range _,
    Set.eq_univ_of_forall fun x ↦ ?_⟩
  obtain ⟨γ, hγ, k, hk, h⟩ := DoubleCoset.mk_out_eq_mul (diagonal R F H).range (levelSubgroup U ⊤) x
  exact ⟨_, Set.mul_mem_mul (inv_mem hγ) ⟨DoubleCoset.mk _ _ x, rfl⟩, _, inv_mem hk, by
    simp [h, mul_assoc]⟩

variable (R F H) in
/-- The group `G(𝔸_{F,f})` has a compact open subgroup. -/
private theorem nonempty_compactOpenSubgroup :
    Nonempty (CompactOpenSubgroup (FiniteAdelicPoints R F H)) := by
  have : IsIntegralClosure R ℤ F := .of_isIntegrallyClosed R ℤ F
  have : Module.Finite ℤ R := IsIntegralClosure.finite ℤ ℚ F R
  have : Ring.HasFiniteQuotients R := .of_module_finite ℤ R
  infer_instance

/-- **A compact set of representatives for the finite adelic points.** For an affine group `G` of
finite type over a number field `F` there is a compact set `K` with `G(𝔸_{F,f}) = G(F) K`. -/
theorem exists_isCompact_range_finiteDiagonal_mul_eq_univ_of_finiteType :
    ∃ K : Set (FiniteAdelicPoints R F H), IsCompact K ∧
      ((finiteDiagonal R F H).range : Set (FiniteAdelicPoints R F H)) * K = Set.univ := by
  obtain ⟨J⟩ := nonempty_compactOpenSubgroup R F H
  have := finite_classSet J.isOpen'
  exact Subgroup.exists_isCompact_mul_eq_univ_of_finite_doubleCoset _ _ J.isCompact'

/-- The quotient `G(𝔸_{F,f}) ⧸ G(F)` is compact for an affine group `G` of finite type over a number
field `F`. The rational points need not be closed in `G(𝔸_{F,f})`, so it need not be Hausdorff. -/
instance : CompactSpace (FiniteAdelicPoints R F H ⧸ (finiteDiagonal R F H).range) := by
  obtain ⟨J⟩ := nonempty_compactOpenSubgroup R F H
  have := finite_classSet J.isOpen'
  exact Subgroup.compactSpace_quotient_of_finite_doubleCoset _ _ J.isCompact'

end TauCeti.AdelicPoints
