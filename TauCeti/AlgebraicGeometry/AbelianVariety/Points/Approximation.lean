/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.AlgebraicGeometry.AbelianVariety.Kummer
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Kernel
import TauCeti.FieldTheory.GaloisCohomology.RestrictedCoefficients
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.GroupTheory.GroupAction.Orbit.Average
import TauCeti.Topology.Algebra.PointTopology.Scheme.SeparablePoint
import TauCeti.Topology.Algebra.PointTopology.Scheme.Smooth
import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup

/-!
# Points of an abelian variety over a complete field and over a dense subfield

Let `A` be an abelian variety over a field `K`, let `M` be a complete nontrivially normed extension
of `K` in which `K` is dense, for example a completion of a number field, and let
`τ : Kˢ →ₐ[K] Mˢ` be an embedding of separable closures. The points of `A` over `Mˢ` that come from
`Kˢ` along `τ` are a subgroup `A(Kˢ) ⊆ A(Mˢ)`, stable under `G_M`. This file shows, in
characteristic zero, that the map `H¹(M, A(Kˢ)) → H¹(M, A(Mˢ))` is an isomorphism.

It is surjective because `H¹(M, A(Mˢ))` is a torsion group and the torsion of `A(Mˢ)` comes from
`Kˢ`. Injectivity has three steps.

* For a homomorphism `φ : A ⟶ B` that is smooth, `φ(A(M))` is open in `B(M)`, and the points of `B`
  over the separable closure of `K` in `M` are dense in `B(M)`. So every point of `B(M)` is the sum
  of an element of `φ(A(M))` and such a point.
* If `φ` is an étale isogeny, a point `P` of `A(Mˢ)` comes from `Kˢ` as soon as `φ(P)` does.
* Let `P ∈ A(Mˢ)` be a point such that `g • P - P` comes from `Kˢ` for all `g ∈ G_M`. Averaging over
  the finite orbit of `P` shows that a multiple `n P` with `n ≠ 0` is the sum of a point of `A(M)`
  and one that comes from `Kˢ`. By the first two steps for `φ = [n]` the same holds for `P`.

## Main results

* `AbelianVariety.Points.exists_mapHom_add_map_eq`: the first step.
* `AbelianVariety.IsIsogeny.pointCoeffMap_mem_range_pointCoeffBaseChange_iff`: the second step.
* `AbelianVariety.exists_sub_basePointCoeff_mem_range`: the third step.
* `AbelianVariety.resPointRepH1Map_bijective`: the map `H¹(M, A(Kˢ)) → H¹(M, A(Mˢ))` is bijective.
* `AbelianVariety.pointRes_eq_zero_iff_resMap_eq_zero`: a class of `H¹(K, A)` is trivial in
  `H¹(M, A(Mˢ))` exactly when it is trivial in `H¹(M, A(Kˢ))`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3, Remark 3.10.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology
open scoped Hom

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-! ### Points that come from a smaller separable closure -/

section Range

variable {L : Type u} [Field L] [Algebra K L] {M : Type u} [Field M] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M] (τ : SeparableClosure L →ₐ[L] SeparableClosure M)

/-- **A point comes from `Lˢ` as soon as its image under an étale isogeny does.** The isogeny is
surjective on points over `Lˢ`, and its kernel on `A(Mˢ)` comes from `Lˢ`. -/
theorem IsIsogeny.pointCoeffMap_mem_range_pointCoeffBaseChange_iff {φ : A ⟶ B} (hφ : IsIsogeny φ)
    [Etale (Hom.toSchemeHom φ)] {P : A.PointCoeff M} :
    pointCoeffMap M φ P ∈ (B.pointCoeffBaseChange τ).range ↔
      P ∈ (A.pointCoeffBaseChange τ).range := by
  refine ⟨fun ⟨R, hR⟩ ↦ ?_, fun ⟨R, hR⟩ ↦
    ⟨pointCoeffMap L φ R, by rw [pointCoeffBaseChange_pointCoeffMap, hR]⟩⟩
  obtain ⟨S, rfl⟩ := pointCoeffMap_surjective L φ R
  rw [pointCoeffBaseChange_pointCoeffMap] at hR
  have hker : P - A.pointCoeffBaseChange τ S ∈
      (pointCoeffMap M φ : A.PointCoeff M →+ B.PointCoeff M).ker := by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, map_sub, hR, sub_self]
  obtain ⟨T, hT⟩ := (hφ.kerCoeffBaseChange_bijective τ).2 ⟨_, hker⟩
  have hT' : A.pointCoeffBaseChange τ (T : A.PointCoeff L) = P - A.pointCoeffBaseChange τ S := by
    rw [← coe_kerCoeffBaseChange, hT]
  exact ⟨T + S, by rw [map_add, hT', sub_add_cancel]⟩

/-- **Points over a separable extension come from the separable closure.** Let `F` be a separable
extension of `L`. The image in `A(Mˢ)` of a point of `A` over `F`, along an embedding of `F` in `Mˢ`
over `L`, comes from `Lˢ`. -/
theorem pointCoeffEquiv_map_mem_range_pointCoeffBaseChange {F : Type u} [Field F] [Algebra K F]
    [Algebra L F] [IsScalarTower K L F] [Algebra.IsSeparable L F] (j : F →ₐ[L] SeparableClosure M)
    (R : A.Points F) :
    A.pointCoeffEquiv M (Points.map (j.restrictScalars K) R) ∈
      (A.pointCoeffBaseChange τ).range := by
  -- the image of `j` lies in that of `τ`, so `j` factors through `τ`
  have hj (x : F) : j x ∈ τ.range :=
    (AlgHom.mem_range τ).2 <| AlgHom.mem_fieldRange.1 <| τ.separableClosure_le_fieldRange <|
      mem_separableClosure_iff.2 <|
        (Algebra.IsSeparable.isSeparable L x).map j j.toRingHom.injective
  let i : F →ₐ[L] SeparableClosure L :=
    (AlgEquiv.ofInjectiveField τ).symm.toAlgHom.comp (j.codRestrict τ.range hj)
  have hi (x : F) : τ (i x) = j x :=
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField τ).apply_symm_apply ⟨j x, hj x⟩)
  refine ⟨A.pointCoeffEquiv L (Points.map (i.restrictScalars K) R), ?_⟩
  rw [pointCoeffBaseChange_pointCoeffEquiv, Points.map_map]
  exact congrArg _ (Points.map_congr hi R)

end Range

/-! ### Approximation over a complete field -/

variable {M : Type u} [NontriviallyNormedField M] [CompleteSpace M] [Algebra K M]

open SchemePointTopology in
open scoped TauCeti.SchemePointTopology in
/-- **Approximation by algebraic points.** Let `K` be dense in the complete nontrivially normed
field `M`, and let `φ : A ⟶ B` be a smooth homomorphism of abelian varieties over `K`. Then every
point of `B` over `M` is the sum of the image under `φ` of a point of `A` over `M` and a point over
the separable closure of `K` in `M`. -/
theorem Points.exists_mapHom_add_map_eq (hK : DenseRange (algebraMap K M)) (φ : A ⟶ B)
    [Smooth (Hom.toSchemeHom φ)] (P : B.Points M) :
    ∃ (Q : A.Points M) (R : B.Points (separableClosure K M)),
      Points.mapHom M φ Q + Points.map (separableClosure K M).val R = P := by
  obtain ⟨p, hp⟩ : ∃ p, p = overHomMulEquiv M B.toOver P.toMul := ⟨_, rfl⟩
  -- the image of `φ` on points over `M` is an open subgroup
  have hopen : IsOpen (Set.range (mapMonoidHom (R := M) (Hom.toOverHom φ))) := by
    rw [funext (mapMonoidHom_apply (R := M) (Hom.toOverHom φ))]
    exact (isOpenMap_map_of_smooth (Hom.toSchemeHom φ) (Over.w (Hom.toOverHom φ))).isOpen_range
  -- so one of the points over the separable closure lies in the coset of `p`
  have hcont : Continuous fun r : SchemePointTopology.Points (R := M) B.toOver.hom ↦ p * r⁻¹ :=
    continuous_const.mul continuous_inv
  obtain ⟨r, q, hq'⟩ := (denseRange_mapAlgHom_separableClosure B.toOver.hom hK).exists_mem_open
    (hopen.preimage hcont) ⟨p, 1, (map_one _).trans (mul_inv_cancel p).symm⟩
  have hq : mapMonoidHom (Hom.toOverHom φ) q =
      p * (mapAlgHom (separableClosure K M).val r)⁻¹ := hq'
  refine ⟨.ofMul ((overHomMulEquiv M A.toOver).symm q),
    .ofMul ((overHomMulEquiv (separableClosure K M) B.toOver).symm r), ?_⟩
  refine Additive.toMul.injective ((overHomMulEquiv M B.toOver).injective ?_)
  have h1 : overHomMulEquiv M B.toOver ((overHomMulEquiv M A.toOver).symm q ≫ Hom.toOverHom φ) =
      mapMonoidHom (Hom.toOverHom φ) q := by
    rw [coe_overHomMulEquiv, overHomEquiv_comp, coe_overHomMulEquiv_symm, Equiv.apply_symm_apply,
      mapMonoidHom_apply]
  have h2 : overHomMulEquiv M B.toOver (specOverMap (separableClosure K M).val ≫
      (overHomMulEquiv (separableClosure K M) B.toOver).symm r) =
        mapAlgHom (separableClosure K M).val r := by
    rw [coe_overHomMulEquiv, overHomEquiv_specOverMap_comp, coe_overHomMulEquiv_symm,
      Equiv.apply_symm_apply]
  rw [toMul_add, Points.toMul_mapHom, Points.toMul_map, toMul_ofMul, toMul_ofMul, map_mul, h1, h2,
    hq, inv_mul_cancel_right, hp]

variable [CharZero K] (τ : SeparableClosure K →ₐ[K] SeparableClosure M)

/-- **Descent of a point with algebraic coboundary.** Let `K` be dense in the complete nontrivially
normed field `M`, of characteristic zero, and let `P` be a point of `A` over `Mˢ`. If `g • P - P`
comes from `Kˢ` for every `g ∈ G_M`, then `P` is the sum of a point over `M` and one that comes from
`Kˢ`. -/
theorem exists_sub_basePointCoeff_mem_range (hK : DenseRange (algebraMap K M)) {P : A.PointCoeff M}
    (h : ∀ g : AbsoluteGaloisGroup M, g • P - P ∈ (A.pointCoeffBaseChange τ).range) :
    ∃ b : A.Points M, P - A.basePointCoeff M b ∈ (A.pointCoeffBaseChange τ).range := by
  -- the orbit of `P` is finite, because its stabilizer is open in a compact group
  have hfin : (MulAction.orbit (AbsoluteGaloisGroup M) P).Finite := by
    have := Subgroup.quotient_finite_of_isOpen _
      (continuousSMul_iff_stabilizer_isOpen.1 (inferInstance :
        ContinuousSMul (AbsoluteGaloisGroup M) (A.PointCoeff M)) P)
    exact Set.finite_coe_iff.1 ((MulAction.orbitEquivQuotientStabilizer _ P).finite_iff.2 this)
  obtain ⟨n, hn, m, hm, hnm⟩ := exists_nsmul_sub_mem_of_finite_orbit hfin h
  obtain ⟨b, rfl⟩ := mem_H0_pointCoeff_iff.1 hm
  have : Etale (Hom.toSchemeHom (mulBy A n)) :=
    A.etale_mulBy_of_intCast_ne_zero (by exact_mod_cast hn)
  obtain ⟨Q, R, rfl⟩ := Points.exists_mapHom_add_map_eq hK (mulBy A n) b
  -- the point over the separable closure of `K` in `M` comes from `Kˢ`
  have hR : A.basePointCoeff M (Points.map (separableClosure K M).val R) ∈
      (A.pointCoeffBaseChange τ).range := by
    rw [basePointCoeff_apply, Points.map_map]
    exact pointCoeffEquiv_map_mem_range_pointCoeffBaseChange τ
      ((IsScalarTower.toAlgHom K M (SeparableClosure M)).comp (separableClosure K M).val) R
  refine ⟨Q, ((A.isIsogeny_mulBy_of_etale n).pointCoeffMap_mem_range_pointCoeffBaseChange_iff
    τ).1 ?_⟩
  have key : pointCoeffMap M (mulBy A n) (P - A.basePointCoeff M Q) =
      (n • P - A.basePointCoeff M (Points.mapHom M (mulBy A n) Q +
        Points.map (separableClosure K M).val R)) +
          A.basePointCoeff M (Points.map (separableClosure K M).val R) := by
    rw [pointCoeffMap_mulBy, map_add, Points.mapHom_mulBy, map_zsmul, zsmul_sub, natCast_zsmul,
      natCast_zsmul]
    abel
  rw [key]
  exact add_mem hnm hR

/-- **A class over `M` is represented by a cocycle with values in `A(Kˢ)`.** The class is killed by
some `n ≠ 0`, so it comes from the `n`-torsion of `A(Mˢ)`, which comes from `Kˢ`. -/
private theorem exists_cocycle_mem_range {M : Type u} [Field M] [Algebra K M]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure M)
    (y : H1 (AbsoluteGaloisGroup M) (A.PointCoeff M)) :
    ∃ c : Z1 (AbsoluteGaloisGroup M) (A.PointCoeff M),
      (c : H1 (AbsoluteGaloisGroup M) (A.PointCoeff M)) = y ∧
        ∀ g, (c : AbsoluteGaloisGroup M → A.PointCoeff M) g ∈
          (A.pointCoeffBaseChange τ).range := by
  obtain ⟨n, hn, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (A.isAddTorsion_H1_pointCoeff M y)
  have : Etale (Hom.toSchemeHom (mulBy A n)) :=
    A.etale_mulBy_of_intCast_ne_zero (by exact_mod_cast hn.ne')
  obtain ⟨z, rfl⟩ := (explicitCoeff1_pointCoeffMap_eq_zero_iff (x := y) (mulBy A n)).1 <| by
    rw [explicitCoeff1_pointCoeffMap_mulBy, natCast_zsmul, hy]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨_, (explicitCoeff1_mk _ _ _ _ c).symm, fun g ↦ ?_⟩
  obtain ⟨T, hT⟩ := ((A.isIsogeny_mulBy_of_etale n).kerCoeffBaseChange_bijective τ).2
    ((c : AbsoluteGaloisGroup M → KerCoeff M (mulBy A n)) g)
  exact ⟨T, (coe_kerCoeffBaseChange τ T).symm.trans <| (congrArg Subtype.val hT).trans <|
    ((pointCoeffMap M (mulBy A n)).kerSubtype_apply _).symm.trans
      (cocyclesMap1_apply _ _ _ _ (ContinuousMonoidHom.id _)
        ((pointCoeffMap M (mulBy A n)).kerSubtype : KerCoeff M (mulBy A n) →+ A.PointCoeff M)
        continuous_of_discreteTopology 
        (fun h P ↦ map_smul (pointCoeffMap M (mulBy A n)).kerSubtype h P) c g).symm⟩

variable (A) in
/-- **The local cohomology of `A` can be computed with the coefficients `A(Kˢ)`.** Let `K` be dense
in the complete nontrivially normed field `M`, of characteristic zero. Then the change of
coefficients `H¹(M, A(Kˢ)) → H¹(M, A(Mˢ))` is bijective, where the absolute Galois group of `M` acts
on `A(Kˢ)` through that of `K`. -/
theorem resPointRepH1Map_bijective (hK : DenseRange (algebraMap K M)) :
    Function.Bijective (A.resPointRepH1Map M) := by
  obtain ⟨τ, h, hτ⟩ := exists_resPointRepH1Map_eq (K := K) (M := M)
  rw [hτ]
  refine ⟨resH1CoeffMap_injective_of_forall_exists ℤ h _ (pointCoeffBaseChange_injective τ)
      fun P hP ↦ ?_,
    resH1CoeffMap_surjective_of_forall_exists ℤ h _ (pointCoeffBaseChange_injective τ)
      (exists_cocycle_mem_range τ)⟩
  obtain ⟨b, R, hR⟩ := exists_sub_basePointCoeff_mem_range τ hK hP
  exact ⟨R, mem_H0_pointCoeff_iff.2 ⟨b, by rw [hR, sub_sub_cancel]⟩⟩

/-- **Triviality over a completion does not depend on the coefficients.** Let `K` be dense in the
complete nontrivially normed field `M`, of characteristic zero. A class of `H¹(K, A)` is trivial in
`H¹(M, A(Mˢ))` exactly when it is trivial in `H¹(M, A(Kˢ))`, where the absolute Galois group of `M`
acts on `A(Kˢ)` through that of `K`. -/
theorem pointRes_eq_zero_iff_resMap_eq_zero (hK : DenseRange (algebraMap K M))
    {x : H1 (AbsoluteGaloisGroup K) (A.PointCoeff K)} :
    A.pointRes τ x = 0 ↔
      (ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K M))
        (𝟙 (A.pointRep.res _)) 1).hom (A.pointRepH1Equiv x) = 0 := by
  rw [← resPointRepH1Map_resMap, map_eq_zero_iff _ (A.resPointRepH1Map_bijective hK).1]

end TauCeti.AlgebraicGeometry.AbelianVariety
