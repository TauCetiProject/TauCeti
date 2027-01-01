/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Complement
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.NumberTheory.LocalField.AdjointModulus.ModularCharacter
public import TauCeti.NumberTheory.LocalField.Haar.UnipotentRadicalModulus
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Limit
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normalizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Smooth.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.NumberTheory.LocalField.AdjointModulus.Reductive
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.Modulus

/-!
# The modular character is the modulus character of the unipotent radical

Let `B` be a closed subgroup of an affine group `G` of finite type over a nonarchimedean local field
`F`, for instance a parabolic subgroup of a reductive group, and let `R_u(B)` be its unipotent
radical over `F`. This file proves, in the cases below, that the modular character of the locally
compact group `B(F)` is the factor by which conjugation scales Haar measure on `R_u(B)(F)`:

`Δ_{B(F)}(b) = δ_B(b) = |det (Ad b | Lie R_u(B))|`.

Here `MeasureTheory.Measure.modularCharacter` is normalized by right translations: for a left Haar
measure `μ` of a group, right translation by `g` multiplies `μ` by the modular character at `g`.
Let `K` be a semiring with a homomorphism `φ` from the nonnegative real numbers, and let `u` be the
unit of `K` given by the order `q` of the residue field. Then the image of `δ_B` under `φ` is the
character `TauCeti.HopfIdeal.unipotentRadicalModulusChar` for `u`.

The cases are the following.

* `F` has characteristic zero, and `B` is any closed subgroup.
* `F` has any characteristic, and the identity component of `B ⧸ R_u(B)` is reductive, for instance
  because `B ⧸ R_u(B)` is reductive. This holds if `R_u(B)` has a complement `L` with reductive
  identity component, for instance if `B = L ⋉ R_u(B)` with a Levi subgroup `L` over `F`.
* `F` has any characteristic, and `B = P(λ)` for a cocharacter `λ` with smooth `U(λ)` such that the
  identity component of the centralizer `Z(λ)` is reductive. The subgroup `U(λ)` is smooth if the
  ambient group is.

These cases are instances of one theorem, for a smooth normal subgroup `N` of `B` in place of
`R_u(B)`, such that the identity component of `B ⧸ N` is reductive. In the last case `N = U(λ)`.
This is `R_u(P(λ))`, by `BialgHom.unipotentRadical_parabolicDefiningHopfIdeal_eq_iff`: the unipotent
radical of `Z(λ)` is trivial, because that of its identity component is.

In characteristic `p > 0` the equality fails for some closed subgroups that are not smooth. Let `B`
be the subgroup of `GL₂` of matrices whose lower left entry `c` satisfies `c ^ p = 0`. Then `B(F)`
is the group of upper triangular matrices, which is not unimodular, but `R_u(B)` is trivial: the
upper unitriangular matrices are not normal in `B`.

For a reduced affine group `H` of finite type over a perfect field `k` with a homomorphism to a
nonarchimedean local field `E`, the modular character of `H(E)` is `|det (Ad h | Lie R_u(H))|`.

## Main results

* `TauCeti.HopfIdeal.modularCharacter_eq_conjModulus_of_kernelHopfIdeal_eq`: the modular character
  is the conjugation modulus of a smooth normal subgroup, if the identity component of the quotient
  by it is reductive.
* `TauCeti.HopfIdeal.modularCharacter_eq_conjModulus_of_charZero`: the case of characteristic zero.
* `TauCeti.HopfIdeal.modularCharacter_eq_conjModulus_of_coinvariants`: the case that the identity
  component of `B ⧸ R_u(B)` is reductive.
* `TauCeti.HopfIdeal.modularCharacter_eq_conjModulus_of_isComplement`: the case of a Levi
  decomposition.
* `BialgHom.modularCharacter_eq_conjModulus_unipotent`: the case of `P(λ)`.
* `TauCeti.HopfIdeal.val_unipotentRadicalModulusChar_eq_map_modularCharacter`: the character `δ_B`
  with coefficients in a semiring `K` is the image of the modular character under a homomorphism
  `φ : ℝ≥0 →+* K`, whenever the equality above holds.
* `TauCeti.LocalIntegration.
    modularCharacter_eq_normalizedAbsoluteValue_det_adjoint_unipotentRadical`: the formula for a
  reduced group over a perfect field.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and Lemma 1.5.1.
-/

public section

open CategoryTheory MeasureTheory ValuativeRel TauCeti.PointTopology TauCeti.Cocharacter
open scoped NNReal TensorProduct

universe u

namespace TauCeti.LocalIntegration

/-- **The modular character over a perfect field** `k` with a homomorphism to a nonarchimedean local
field `E`: for every reduced affine group `H` of finite type over `k`, for instance a parabolic
subgroup of a reductive group, the modular character of `H(E)` is `|det (Ad h | Lie R_u(H))|`. In
characteristic zero every `H` is reduced. -/
theorem modularCharacter_eq_normalizedAbsoluteValue_det_adjoint_unipotentRadical
    {k E : Type u} [Field k] [PerfectField k] [Field E] [Algebra k E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    [IsReduced H] (h : WithConv (H →ₐ[k] E)) :
    Measure.modularCharacter h = (normalizedAbsoluteValue E (LinearMap.det
      ((FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal H).adjointRepresentation
        E h)) : ℝ≥0) := by
  have : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k H.obj)
  have : Algebra.Smooth E (E ⊗[k] H) := .baseChange k _ E
  rw [modularCharacter_eq_adjointModulus,
    adjointModulus_eq_normalizedAbsoluteValue_det_unipotentRadical]

end TauCeti.LocalIntegration

namespace TauCeti.HopfIdeal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : FiniteTypeCommHopfAlgCat.{u, u} F} {B : HopfIdeal F G}

/-- **The modular character is the conjugation modulus of a smooth normal subgroup.** Let `B` be a
closed subgroup of an affine group of finite type over a nonarchimedean local field `F` of any
characteristic, and let `f` be the coordinate map of a quotient homomorphism `B → Q` with smooth
kernel `N`, such that the identity component of `Q` is reductive. Then the modular character of
`B(F)` is the factor by which conjugation scales Haar measure on `N(F)`. Here `J` cuts out `N` as a
closed subgroup of the ambient group, and the groups of rational points are given by the subgroups
`P` and `M`. -/
theorem modularCharacter_eq_conjModulus_of_kernelHopfIdeal_eq
    {Q : FiniteTypeCommHopfAlgCat.{u, u} F}
    (hQ : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent Q))
    (f : Q.obj ⟶ (FiniteTypeCommHopfAlgCat.quotient G B).obj) (hf : Function.Injective f.hom)
    {N : HopfIdeal F (FiniteTypeCommHopfAlgCat.quotient G B)}
    (hker : CommHopfAlgCat.kernelHopfIdeal f = N) {J : HopfIdeal F G}
    (hJ : J = N.comapOfSurjective (CommHopfAlgCat.mkQuotient G.obj B).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _))
    [Algebra.Smooth F (G ⧸ J.toIdeal)] {P M : Subgroup (WithConv (G →ₐ[F] F))}
    [LocallyCompactSpace P] [WeaklyLocallyCompactSpace M]
    (hP : P = CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F))
    (hM : M = CommHopfAlgCat.quotientPointsSubgroup G.obj J (CommAlgCat.of F F))
    (hPM : P ≤ Subgroup.normalizer (M : Set (WithConv (G →ₐ[F] F)))) (p : P) :
    Measure.modularCharacter p = (M.conjModulus (Subgroup.inclusion hPM p) : ℝ≥0) := by
  subst hP
  have hN : N.IsNormal := hker ▸ CommHopfAlgCat.isNormal_kernelHopfIdeal f
  -- `B` is smooth, as an extension of the smooth group `Q` by the smooth group `N`.
  have hsm : Algebra.Smooth F (CommHopfAlgCat.quotient _ N) := by
    subst hJ
    exact (smoothCommHopfAlgProperty_iff _).mp <| (smoothCommHopfAlgProperty F).prop_of_iso
      ((CommHopfAlgCat.mkQuotient G.obj B).quotientIsoOfSurjective
        (CommHopfAlgCat.mkQuotient_surjective _ _) N) ((smoothCommHopfAlgProperty_iff _).mpr ‹_›)
  have := (FiniteTypeCommHopfAlgCat.smooth_identityComponent_iff Q).mp hQ.smooth
  have : Algebra.Smooth F (FiniteTypeCommHopfAlgCat.quotient G B) :=
    CommHopfAlgCat.algebraSmooth_of_algebraSmooth_quotient_kernelHopfIdeal f
      (f.faithfullyFlat_of_injective hf) (hker ▸ hsm)
  -- The rational points of `B` normalize `N` as a closed subgroup.
  have hst : (p : WithConv (G →ₐ[F] F)) ∈ MulAction.stabilizer (WithConv (G →ₐ[F] F)) J := by
    have hBJ : B ≤ J := hJ ▸ CommHopfAlgCat.le_comapOfSurjective_mkQuotient _
    have hJN : J.map (CommHopfAlgCat.mkQuotient G.obj B).hom = N :=
      hJ ▸ N.map_comapOfSurjective _ _
    exact mem_stabilizer_iff_conjugate_eq_self.mpr <|
      (mem_quotientPointsSubgroup_normalizer_iff_conjugate_eq _ _).mp <|
        CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
          (normalizer_le_of_isNormal_map hBJ (hJN ▸ hN)) _ p.property
  rw [J.conjModulus_eq_normalizedAbsoluteValue_stabilizerAdjointDet hM _ hst]
  obtain ⟨x, rfl⟩ := (quotientPointsSubgroupContinuousMulEquiv F G.obj B).surjective p
  have hx : BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj B).hom x =
      quotientPointsSubgroupContinuousMulEquiv F G.obj B x := by
    rw [coe_quotientPointsSubgroupContinuousMulEquiv_apply, CommHopfAlgCat.coe_quotientPointsHom]
  rw [ContinuousMulEquiv.modularCharacter_apply,
    LocalIntegration.modularCharacter_eq_adjointModulus,
    LocalIntegration.adjointModulus_eq_normalizedAbsoluteValue_det_of_kernelHopfIdeal_eq hQ f hf
      hker hN x, val_stabilizerAdjointDet_of_eq_comapOfSurjective hN _ _ hJ x hx,
    LinearMap.projectiveDet_eq_det]

/-- **The modular character of `B(F)` is the conjugation modulus of `R_u(B)(F)`**, for a closed
subgroup `B` over a nonarchimedean local field `F` of any characteristic such that the identity
component of `B ⧸ R_u(B)` is reductive. If `B ⧸ R_u(B)` itself is reductive, so is its identity
component, by `TauCeti.reductiveCommHopfAlgProperty.identityComponent`. -/
theorem modularCharacter_eq_conjModulus_of_coinvariants
    (hB : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent
      ⟨CommHopfAlgCat.coinvariants (FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient G B)),
      (finiteTypeCommHopfAlgProperty_iff _).mpr
        (FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
          _).finiteType_coinvariants⟩))
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)) :
    Measure.modularCharacter b =
      (B.unipotentRadicalPoints.conjModulus
        (Subgroup.inclusion B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints b) :
          ℝ≥0) :=
  have hN := FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
    (FiniteTypeCommHopfAlgCat.quotient G B)
  modularCharacter_eq_conjModulus_of_kernelHopfIdeal_eq hB (CommHopfAlgCat.coinvariantsι hN)
    (CommHopfAlgCat.faithfullyFlat_coinvariantsι hN).injective
    (CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hN) B.unipotentRadical_def rfl rfl _ b

/-- **The modular character of a group with a Levi decomposition.** Let `B = L ⋉ R_u(B)`, over a
nonarchimedean local field `F` of any characteristic, such that the identity component of `L` is
reductive. Then the modular character of `B(F)` is the conjugation modulus of `R_u(B)(F)`. -/
theorem modularCharacter_eq_conjModulus_of_isComplement
    {L : HopfIdeal F (FiniteTypeCommHopfAlgCat.quotient G B)}
    (hL : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.quotient G B) L)))
    (hBL : (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.quotient G B)).IsComplement L)
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)) :
    Measure.modularCharacter b =
      (B.unipotentRadicalPoints.conjModulus
        (Subgroup.inclusion B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints b) :
          ℝ≥0) :=
  -- The quotient `B ⧸ R_u(B)` is isomorphic to `L`.
  have := hBL.isIso_coinvariantsι_comp_mkQuotient
    (FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal _)
  modularCharacter_eq_conjModulus_of_coinvariants
    ((FiniteTypeCommHopfAlgCat.reductive_identityComponent_iff_of_iso <|
      ObjectProperty.isoMk _ (asIso (CommHopfAlgCat.coinvariantsι _ ≫
        CommHopfAlgCat.mkQuotient _ L))).mpr hL) b

variable (B) in
/-- **The modular character of `B(F)` is the conjugation modulus of `R_u(B)(F)`**, for every closed
subgroup `B` of an affine group of finite type over a nonarchimedean local field `F` of
characteristic zero. In particular this holds for the parabolic subgroups of a reductive group. -/
theorem modularCharacter_eq_conjModulus_of_charZero [CharZero F]
    (b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)) :
    Measure.modularCharacter b =
      (B.unipotentRadicalPoints.conjModulus
        (Subgroup.inclusion B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints b) :
          ℝ≥0) :=
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient G B) := HopfAlgebra.isReduced_of_charZero F _
  modularCharacter_eq_conjModulus_of_coinvariants
    (FiniteTypeCommHopfAlgCat.reductive_identityComponent_coinvariants_unipotentRadical _) b

/-- **The modulus character with coefficients is the modular character.** Let `K` be a semiring
with a homomorphism `φ` from the nonnegative real numbers, for instance `K = ℂ`, and let `u` be the
unit of `K` given by the order of the residue field. If the modular character of `B(F)` at `b` is
the conjugation modulus of `R_u(B)(F)`, for instance by
`modularCharacter_eq_conjModulus_of_charZero`, then its image under `φ` is the value at `b` of the
character `δ_B` for `u`. -/
theorem val_unipotentRadicalModulusChar_eq_map_modularCharacter
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)}
    (hb : Measure.modularCharacter b =
      (B.unipotentRadicalPoints.conjModulus
        (Subgroup.inclusion B.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints b) :
          ℝ≥0))
    {K : Type*} [Semiring K] (φ : ℝ≥0 →+* K) {u : Kˣ} (hu : (u : K) = Nat.card 𝓀[F]) :
    (B.unipotentRadicalModulusChar u b : K) = φ (Measure.modularCharacter b) := by
  rw [hb, unipotentRadicalModulusChar_def, Subgroup.val_modulusChar_eq_map_conjModulus _ _ _
    (φ.comp (NNRat.castHom ℝ≥0)) hu, RingHom.comp_apply, NNRat.coe_castHom]

end TauCeti.HopfIdeal

open TauCeti

/-- **The modular character of the parabolic subgroup of a cocharacter** `λ` of an affine group of
finite type over a nonarchimedean local field `F` of any characteristic is the conjugation modulus
of `U(λ)(F)`, if `U(λ)` is smooth and the identity component of the centralizer `Z(λ)` is
reductive. -/
theorem BialgHom.modularCharacter_eq_conjModulus_unipotent {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
    (l : G →ₐc[F] LaurentPolynomial F) [Algebra.Smooth F (G ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
    (hZ : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent
      (FiniteTypeCommHopfAlgCat.quotient G (leviDefiningHopfIdeal l))))
    (p : parabolic F l) :
    Measure.modularCharacter p =
      ((unipotent F l).conjModulus
        (Subgroup.inclusion parabolic_le_normalizer_unipotent p) : ℝ≥0) :=
  HopfIdeal.modularCharacter_eq_conjModulus_of_kernelHopfIdeal_eq hZ
    l.parabolicLimitToLeviCoordinateMap l.parabolicLimitToLeviCoordinateMap_injective
    l.kernelHopfIdeal_parabolicLimitToLeviCoordinateMap
    (HopfIdeal.comapOfSurjective_map_mkBialgHom
      (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l)).symm
    (quotientPointsSubgroup_parabolicDefiningHopfIdeal l).symm
    (quotientPointsSubgroup_unipotentDefiningHopfIdeal l).symm _ p
