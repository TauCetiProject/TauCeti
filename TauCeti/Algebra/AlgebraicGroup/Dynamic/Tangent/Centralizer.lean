/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Unipotent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.GroupTheory.OrderOfElement.InfiniteOrder

/-!
# Dynamic Levi subgroups and centralizers of cocharacter differentials

Let `l : H →ₐc[R] R[T;T⁻¹]` be a cocharacter of an affine group scheme `G = Spec H`. Differentiating
`l` at a tangent vector `b` of `𝔾ₘ` yields a tangent vector of `G` whose associated dual-number
point is `l(1 + ε b)`
(`BialgHom.derivationMulEquivTangentKer_derivationComp_tangentLinearEquiv_symm` in
`MultiplicativeGroup.Tangent`).

Over a field `k` where `H` has finite-dimensional augmentation cotangent space, this tangent-point
compatibility shows that every algebra-valued point of the dynamic Levi subgroup `Z_G(l)` commutes
with the dual-number point of the unit tangent differential `h = dl(1)`, so `Z_G(l)` is a closed
subgroup scheme of the centralizer `C_G(h)`
(`BialgHom.centralizerHopfIdeal_le_leviDefiningHopfIdeal`), without requiring characteristic zero.
In characteristic zero, both closed subgroup schemes have the same Lie algebra `ker (ad h)`
(`BialgHom.lieSubalgebra_leviDefiningHopfIdeal_eq_centralizerHopfIdeal`).
Moreover, in characteristic zero a cocharacter is determined by its unit tangent differential, so a
rational point `g` centralizes `l` exactly when `Ad(g)` fixes `h`
(`BialgHom.conjCocharacter_eq_self_iff_adDerivation`). No finiteness of `H` is needed for this.

Rational points of `Z_G(l)` fix all values of the differential of `l` under the adjoint action. Over
a domain of characteristic zero, for instance a field, and for a torsion-free coordinate ring, a
cocharacter is determined by its unit tangent differential `h`, because the weight spaces of `l` on
the regular representation are the eigenspaces of `h`. So a rational point lies in `Z_G(l)` exactly
when it fixes `h`.

The values of the differential of `l` have weight zero, and a rational point of the dynamic
parabolic `P_G(l)` moves them by sums of vectors of positive weight. This holds over every
commutative ring if the cotangent space is finite and projective. Over a field of characteristic
zero, if the cotangent space is finite-dimensional and `h` is congruent to a vector fixed by all
rational points modulo such sums, then `h` equals that vector, and hence every rational point lies
in `Z_G(l)`.

## Main declarations

* `BialgHom.centralizerHopfIdeal_le_leviDefiningHopfIdeal`: the dynamic Levi subgroup `Z_G(l)` is a
  closed subgroup scheme of the centralizer `C_G(dl(1))`.
* `BialgHom.lieSubalgebra_leviDefiningHopfIdeal_eq_centralizerHopfIdeal`: in characteristic zero,
  `Z_G(l)` and `C_G(dl(1))` have the same tangent Lie algebra.
* `BialgHom.eq_of_derivationComp_eq`: in characteristic zero, a cocharacter is determined by its
  unit tangent differential.
* `BialgHom.conjCocharacter_eq_self_iff_adDerivation`: in characteristic zero, a rational point
  centralizes `l` exactly when it fixes `dl(1)`.
* `BialgHom.derivationComp_conjCocharacter`: conjugating a cocharacter by a rational point changes
  its differential by the adjoint action of the point.
* `BialgHom.adjointRepresentation_derivationComp_eq_self_of_mem_levi`: rational points of `Z_G(l)`
  fix the values of the differential of `l`;
  `BialgHom.adjointRepresentation_derivationComp_eq_self_of_forall_mem_levi` is the analogue for
  homomorphisms from a split torus.
* `BialgHom.eq_of_derivationComp_tangentLinearEquiv_symm_one_eq`: over a domain of characteristic
  zero, for a torsion-free coordinate ring, a cocharacter is determined by its unit tangent
  differential.
* `BialgHom.mem_levi_iff_adjointRepresentation_derivationComp_eq`: under the same hypotheses, the
  rational points of `Z_G(l)` are those that fix `dl(1)`.
* `BialgHom.cotangentLinearEquiv_symm_derivationComp_mem_cocharacterWeightSpace`: the values of the
  differential of `l` have weight zero.
* `BialgHom.adjointRepresentation_derivationComp_sub_mem_of_mem_parabolic`: rational points of
  `P_G(l)` move the values of the differential of `l` by sums of vectors of positive weight.
* `BialgHom.levi_eq_top_of_derivationComp_sub_mem`: over a field of characteristic zero, for a group
  with finite-dimensional cotangent space, `Z_G(l)` contains every rational point if `dl(1)` is
  congruent to a vector fixed by all of them modulo sums of vectors of positive weight.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 13.
-/

public section

open TauCeti TauCeti.Cocharacter WithConv

universe u

namespace BialgHom

section Differential

/-- The differential of the conjugate `g l g⁻¹` of a cocharacter is `Ad(g)` applied to the
differential of `l`. -/
theorem derivationComp_conjCocharacter {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R))
    (d : Derivation R (LaurentPolynomial R) (Bialgebra.CounitAlgebra R (LaurentPolynomial R) R)) :
    derivationComp (B := R) (l.conjCocharacter g) d =
      Derivation.adDerivation R (Derivation.pointInCounitAlgebra R g)
        (derivationComp (B := R) l d) := by
  rw [conjCocharacter_def, derivationComp_comp, LinearMap.comp_apply,
    derivationComp_pointConjugationBialgEquiv, Derivation.mapValue_ofId_eq_pointInCounitAlgebra]

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **In characteristic zero, a cocharacter is determined by its unit tangent differential.** -/
theorem eq_of_derivationComp_eq [CharZero k] {l l' : H →ₐc[k] LaurentPolynomial k}
    (h : derivationComp (B := k) l
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) =
      derivationComp (B := k) l'
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)) : l = l' := by
  refine congrArg _root_.CommHopfAlgCat.Hom.hom
    (_root_.CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected
      (MultiplicativeGroup.geometricallyConnectedCommHopfAlgProperty_laurentPolynomial k)
      (_root_.CommHopfAlgCat.ofHom l) (_root_.CommHopfAlgCat.ofHom l') (LieHom.ext fun d ↦ ?_))
  have hd : d = MultiplicativeGroup.tangentLinearEquiv d •
      (MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  rw [_root_.CommHopfAlgCat.hom_ofHom, _root_.CommHopfAlgCat.hom_ofHom,
    derivationCompLieHom_apply, derivationCompLieHom_apply, hd, map_smul, map_smul, h]

/-- **In characteristic zero, a rational point centralizes a cocharacter `l` exactly when its
adjoint action fixes the unit tangent differential `dl(1)`.** -/
theorem conjCocharacter_eq_self_iff_adDerivation [CharZero k] {l : H →ₐc[k] LaurentPolynomial k}
    {g : WithConv (H →ₐ[k] k)} : l.conjCocharacter g = l ↔
      Derivation.adDerivation k (Derivation.pointInCounitAlgebra k g)
        (derivationComp (B := k) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)) =
        derivationComp (B := k) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) := by
  rw [← derivationComp_conjCocharacter]
  exact ⟨fun h ↦ by rw [h], eq_of_derivationComp_eq⟩

end Differential

section Centralizer

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

/-- **In characteristic zero, the dynamic Levi subgroup `Z_G(l)` of a cocharacter `l` and the
centralizer `C_G(dl(1))` of its unit tangent differential have the same tangent Lie algebra.** -/
theorem lieSubalgebra_leviDefiningHopfIdeal_eq_centralizerHopfIdeal [CharZero k]
    (l : H →ₐc[k] LaurentPolynomial k) : (leviDefiningHopfIdeal l).lieSubalgebra (B := k) =
      (TauCeti.centralizerHopfIdeal H
        ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm (derivationComp (B := k) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).lieSubalgebra
        (B := k) := by
  apply LieSubalgebra.toSubmodule_injective
  rw [l.lieSubalgebra_leviDefiningHopfIdeal_eq_eigenspace, Module.End.eigenspace_zero,
    TauCeti.lieSubalgebra_centralizerHopfIdeal, LieEquiv.apply_symm_apply]

/-- **The dynamic Levi subgroup `Z_G(l)` of a cocharacter `l` is a closed subgroup scheme of the
centralizer `C_G(dl(1))` of its unit tangent differential** (contravariantly, the centralizer ideal
lies in the Levi ideal). This holds in arbitrary characteristic. -/
theorem centralizerHopfIdeal_le_leviDefiningHopfIdeal (l : H →ₐc[k] LaurentPolynomial k) :
    TauCeti.centralizerHopfIdeal H ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm
        (derivationComp (B := k) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1))) ≤
      leviDefiningHopfIdeal l := by
  rw [HopfIdeal.le_iff_forall_quotientPointsSubgroup_le (H := _root_.CommHopfAlgCat.of k H)]
  intro A g hg; rw [quotientPointsSubgroup_leviDefiningHopfIdeal] at hg
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  suffices hker : (TauCeti.centralizerHopfIdeal H
      ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm (derivationComp (B := k) l
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))).toIdeal ≤
      RingHom.ker (g.ofConv : H →+* A) from fun a ha ↦ hker (HopfIdeal.mem_toIdeal.mpr ha)
  rw [TauCeti.centralizerHopfIdeal_le_ker_iff, ← Derivation.cotangentDualLieEquiv_apply,
    LieEquiv.apply_symm_apply,
    MultiplicativeGroup.mapValue_derivationComp_tangentLinearEquiv_symm_one,
    Derivation.adDerivation_eq_self_iff_commute_tangentPoint]
  let C := Bialgebra.CounitAlgebra k H A
  let φ : A →ₐ[k] DualNumber C := (TrivSqZeroExt.inlAlgHom k C C).comp
    (Bialgebra.CounitAlgebra.algEquivSelf k H A).symm.toAlgHom
  have hgφ : dualNumberConstantPoint k H A
      (Derivation.pointInCounitAlgebra A g) = AlgHom.mapValue φ g := by
    rw [dualNumberConstantPoint_def]
    apply ofConv_injective; apply AlgHom.ext; intro a
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Derivation.pointInCounitAlgebra_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]
  rw [l.derivationMulEquivTangentKer_derivationComp_tangentLinearEquiv_symm (1 : A)]
  have hcomm := l.commute_pointsHom_of_mem_levi (Cocharacter.levi_le_comap φ hg)
    (dualNumberUnit ((Bialgebra.CounitAlgebra.algEquivSelf k H A).symm 1))
  -- `hgφ` turns the point `φ.mapValue g` of the Levi statement into the constant lift.
  rw [← hgφ] at hcomm
  exact hcomm

end Centralizer

section Adjoint

/-- Conjugating a cocharacter by a rational point `g` changes its differential by the adjoint action
of `g`. -/
theorem derivationComp_conjCocharacter {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] R))
    (d : Derivation R (LaurentPolynomial R)
      (Bialgebra.CounitAlgebra R (LaurentPolynomial R) R)) :
    derivationComp (l.conjCocharacter g) d =
      Derivation.adjointRepresentation R H R g (derivationComp l d) := by
  rw [conjCocharacter_def, derivationComp_comp, LinearMap.comp_apply,
    derivationComp_pointConjugationBialgEquiv, Derivation.mapValue_ofId_eq_pointInCounitAlgebra,
    Derivation.adjointRepresentation_apply]

/-- The rational points of the dynamic Levi subgroup `Z_G(l)` fix every value of the differential of
the cocharacter `l` under the adjoint action. -/
theorem adjointRepresentation_derivationComp_eq_self_of_mem_levi {R H : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] {l : H →ₐc[R] LaurentPolynomial R}
    {g : WithConv (H →ₐ[R] R)} (hg : g ∈ levi R l)
    (d : Derivation R (LaurentPolynomial R)
      (Bialgebra.CounitAlgebra R (LaurentPolynomial R) R)) :
    Derivation.adjointRepresentation R H R g (derivationComp l d) = derivationComp l d := by
  rw [← derivationComp_conjCocharacter, (l.conjCocharacter_eq_self_iff g).mpr hg]

/-- Let `π` be a homomorphism from a split torus to an affine group. A rational point that lies in
the dynamic Levi subgroups of all coordinate cocharacters of `π` fixes every value of the
differential of `π` under the adjoint action. -/
theorem adjointRepresentation_derivationComp_eq_self_of_forall_mem_levi {R H ι : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [Finite ι]
    {π : H →ₐc[R] MonoidAlgebra R (Multiplicative (ι →₀ ℤ))} {g : WithConv (H →ₐ[R] R)}
    (hg : ∀ i, g ∈ levi R
      (π.cocharacter (FunLike.evalAddMonoidHom (ι →₀ ℤ) i).toMultiplicative))
    (d : Derivation R (MonoidAlgebra R (Multiplicative (ι →₀ ℤ)))
      (Bialgebra.CounitAlgebra R (MonoidAlgebra R (Multiplicative (ι →₀ ℤ))) R)) :
    Derivation.adjointRepresentation R H R g (derivationComp π d) = derivationComp π d := by
  -- The tangent space of the torus has a basis of differentials of coordinate cocharacters.
  have hi (i : ι) : Derivation.adjointRepresentation R H R g
      (derivationComp π (SplitTorus.tangentBasis i)) =
        derivationComp π (SplitTorus.tangentBasis i) := by
    rw [← derivationCompLieHom_apply, SplitTorus.derivationCompLieHom_tangentBasis,
      derivationCompLieHom_apply]
    exact adjointRepresentation_derivationComp_eq_self_of_mem_levi (hg i) _
  have := Fintype.ofFinite ι
  rw [← (SplitTorus.tangentBasis (R := R) (B := R)).sum_repr d]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  -- `R` acts on tangent vectors as the base ring and as the coefficient ring. The two actions agree
  -- by definition, but `rw` does not identify them.
  exact (map_smul (Derivation.adjointRepresentation R H R g) _ _).trans (congrArg _ (hi i))

variable {R H : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing H] [HopfAlgebra R H]
  [Module.IsTorsionFree R H]

/-- **In characteristic zero a cocharacter is determined by its unit tangent differential.** This
holds over every domain over which the coordinate ring is torsion-free. Over a field it is a case of
the rigidity of homomorphisms from geometrically connected groups. -/
theorem eq_of_derivationComp_tangentLinearEquiv_symm_one_eq {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : derivationComp (B := R) l
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1) =
      derivationComp (B := R) l'
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1)) : l = l' :=
  eq_of_forall_cocharacterWeightSpace_self_eq fun n ↦ by
    rw [l.cocharacterWeightSpace_eq_eigenspace H n, l'.cocharacterWeightSpace_eq_eigenspace H n, h]

/-- **In characteristic zero, the rational points of the dynamic Levi subgroup `Z_G(l)` are those
that fix the unit tangent differential of `l`.** This holds over every domain over which the
coordinate ring is torsion-free. -/
theorem mem_levi_iff_adjointRepresentation_derivationComp_eq {l : H →ₐc[R] LaurentPolynomial R}
    {g : WithConv (H →ₐ[R] R)} :
    g ∈ levi R l ↔ Derivation.adjointRepresentation R H R g
        (derivationComp l ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1)) =
      derivationComp l ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1) := by
  rw [← l.conjCocharacter_eq_self_iff, ← derivationComp_conjCocharacter]
  exact ⟨fun h ↦ by rw [h], eq_of_derivationComp_tangentLinearEquiv_symm_one_eq⟩

end Adjoint

section Weight

attribute [local instance] Derivation.adjointComodule

section CommRing

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The values of the differential of a cocharacter have weight zero under the adjoint action. -/
theorem cotangentLinearEquiv_symm_derivationComp_mem_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) (d : Derivation R (LaurentPolynomial R)
      (Bialgebra.CounitAlgebra R (LaurentPolynomial R) R)) :
    Derivation.cotangentLinearEquiv.symm (derivationComp l d) ∈
      l.cocharacterWeightSpace (Module.Dual R (Bialgebra.CotangentSpace R H)) 0 := by
  -- The cocharacter factors through its dynamic Levi subgroup, whose Lie algebra has weight zero.
  have h : derivationComp l d ∈ (leviDefiningHopfIdeal l).lieSubalgebra (B := R) :=
    HopfIdeal.derivationComp_mem_lieSubalgebra_of_forall_eq_zero
      (fun _ hx ↦ l.leviDefiningHopfIdeal_le_ker (HopfIdeal.mem_toIdeal.mpr hx)) d
  rw [← LieSubalgebra.mem_toSubmodule, l.lieSubalgebra_leviDefiningHopfIdeal_toSubmodule,
    l.adjointWeightSpace_eq_cocharacterWeightSpace] at h
  obtain ⟨x, hx, hxd⟩ := h
  rwa [← hxd, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- The rational points of the dynamic parabolic `P_G(l)` move the values of the differential of `l`
by sums of vectors of positive weight. -/
theorem adjointRepresentation_derivationComp_sub_mem_of_mem_parabolic
    (l : H →ₐc[R] LaurentPolynomial R) {g : WithConv (H →ₐ[R] R)} (hg : g ∈ parabolic R l)
    (d : Derivation R (LaurentPolynomial R)
      (Bialgebra.CounitAlgebra R (LaurentPolynomial R) R)) :
    Derivation.adjointRepresentation R H R g (derivationComp l d) - derivationComp l d ∈
      (l.weightFiltration (Module.Dual R (Bialgebra.CotangentSpace R H)) 1).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  have h0 := l.cotangentLinearEquiv_symm_derivationComp_mem_cocharacterWeightSpace d
  refine ⟨_, (l.basePointsRepresentation_sub_mem_weightFiltration_iff ⟨g, hg⟩
    (l.cocharacterWeightSpace_le_weightFiltration _ le_rfl h0)).mpr ?_, ?_⟩
  · -- The limit of `g` lies in the dynamic Levi subgroup.
    rw [l.cocharacterWeightProj_of_mem h0]
    apply Derivation.cotangentLinearEquiv.injective
    rw [Derivation.cotangentLinearEquiv_basePointsRepresentation, LinearEquiv.apply_symm_apply]
    exact adjointRepresentation_derivationComp_eq_self_of_mem_levi (limit_mem_levi _) _
  · rw [LinearEquiv.coe_toLinearMap, map_sub,
      Derivation.cotangentLinearEquiv_basePointsRepresentation, LinearEquiv.apply_symm_apply]

end CommRing

/-- **A criterion for a cocharacter to commute with all rational points.** Over a field of
characteristic zero, suppose that the unit tangent differential of `l` is congruent, modulo sums of
vectors of positive weight, to a tangent vector fixed by every rational point. Then the dynamic Levi
subgroup `Z_G(l)` contains every rational point. -/
theorem levi_eq_top_of_derivationComp_sub_mem {k H : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Module.Finite k (Bialgebra.CotangentSpace k H)]
    (l : H →ₐc[k] LaurentPolynomial k) {u : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hu : ∀ g, Derivation.adjointRepresentation k H k g u = u)
    (h : derivationComp l ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) - u ∈
      (l.weightFiltration (Module.Dual k (Bialgebra.CotangentSpace k H)) 1).map
        (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap) :
    levi k l = ⊤ := by
  obtain ⟨w, hw, hwe⟩ := h
  -- The weight spaces are the eigenspaces of `l(2)`, so a fixed vector has weight zero. Hence the
  -- difference has weight zero as well as positive weight.
  have h2 : ¬IsOfFinOrder (Units.mk0 (2 : k) two_ne_zero) := by simp [← Units.isOfFinOrder_val]
  have hu0 : Derivation.cotangentLinearEquiv.symm u ∈
      l.cocharacterWeightSpace (Module.Dual k (Bialgebra.CotangentSpace k H)) 0 := by
    rw [l.cocharacterWeightSpace_eq_eigenspace_pointsHom _ h2, Module.End.mem_eigenspace_iff,
      zpow_zero, Units.val_one, one_smul]
    apply Derivation.cotangentLinearEquiv.injective
    rw [Derivation.cotangentLinearEquiv_basePointsRepresentation, LinearEquiv.apply_symm_apply, hu]
  have hw0 : w ∈ l.cocharacterWeightSpace (Module.Dual k (Bialgebra.CotangentSpace k H)) 0 := by
    rw [← Derivation.cotangentLinearEquiv.symm_apply_apply w,
      ← LinearEquiv.coe_toLinearMap Derivation.cotangentLinearEquiv, hwe, map_sub]
    exact Submodule.sub_mem _
      (l.cotangentLinearEquiv_symm_derivationComp_mem_cocharacterWeightSpace _) hu0
  rw [← l.cocharacterWeightProj_of_mem hw0, l.mem_weightFiltration_iff.mp hw 0 zero_lt_one,
    map_zero, eq_comm, sub_eq_zero] at hwe
  exact eq_top_iff.mpr fun g _ ↦
    mem_levi_iff_adjointRepresentation_derivationComp_eq.mpr (hwe ▸ hu g)

end Weight

end BialgHom
