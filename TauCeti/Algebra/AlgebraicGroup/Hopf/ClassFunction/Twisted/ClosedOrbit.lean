/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.Bialgebra.GeometricallyReductive
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Orbit
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Twisted
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.Identities
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.RigidOrbit
import TauCeti.AlgebraicGeometry.Quotient.Character
import TauCeti.LinearAlgebra.FixedSubmodule.WeaklySemisimple
import TauCeti.LinearAlgebra.GeneralLinearGroup.Semisimple
import TauCeti.LinearAlgebra.LinearMap.BaseChange

/-!
# Closed orbits of twisted conjugation

Let `σ` be an endomorphism of a geometrically reduced affine group `G = Spec H` of finite type over
an algebraically closed field `k`, and let `G` act on itself by twisted conjugation
`x ↦ g x σ(g)⁻¹`. Let `V` be a faithful representation of `G` with an automorphism `F` such that
`F g = σ(g) F` for all points `g`. So twisted conjugation of `x` is conjugation of the automorphism
`x F` of `V`. This file shows that the orbit of `q` is closed if `q F` is semisimple. For `σ = 1`
and `F = 1` this is the theorem that semisimple conjugacy classes are closed.

The proof uses tangent vectors and not the Jordan decomposition. Let `m` be the minimal polynomial
of `q F`, which is separable. Then `m (r F) = 0` for each point `r` of the closure of the orbit of
`q`, also for points with values in the dual numbers `k[ε]`. Let `p` be a `k[ε]`-valued point of the
closure over `r`. The endomorphism `Ad(r) ∘ dσ` of the Lie algebra of `G` is semisimple, because it
is the restriction of conjugation by `r F`. Hence, up to twisted conjugation by a point `1 + ε x`,
we have `p = (1 + ε c) r` where `c` commutes with `r F`. Then `m (p F) = 0` gives
`m' (r F) c r F = 0`, and so `c = 0`. Hence all rational points of the closure are infinitesimally
rigid in the closure, and this implies that the orbit is closed
(`TauCeti.ComoduleAlgebra.hasClosedOrbit_of_forall_exists_comp_orbitAlgHom_eq`).

If `G` is geometrically reductive, then the twisted class functions separate the closed orbits. For
this `G` need not be geometrically reduced.

## Main results

* `TauCeti.Comodule.IsFaithful.hasClosedOrbit_of_isSemisimple`: the orbit of `q` under twisted
  conjugation is closed if `q F` is semisimple.
* `BialgHom.twistedConjClasses_mk_eq_mk_iff_of_hasClosedOrbit`: points with closed orbits are
  twisted conjugate exactly when all twisted class functions agree on them.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., GTM 126, §§9.1–9.2.
* A. Borel, *Automorphic L-functions*, §6.
-/

public section

open Module Polynomial TensorProduct WithConv TauCeti TauCeti.ComoduleAlgebra
open scoped DualNumber

namespace TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing

section Field

variable {k H V : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [Comodule k H V] {F : End k V}

/-- A polynomial that annihilates `g F`, for a point `g` with values in `A`, also annihilates the
composite for the image of `g` under a homomorphism of value algebras. -/
private theorem aeval_endOfPoint_comp_baseChange_eq_zero {A A' : Type*} [CommRing A] [Algebra k A]
    [CommRing A'] [Algebra k A'] {g : H →ₐ[k] A} {m : k[X]}
    (h : aeval (endOfPoint V g ∘ₗ F.baseChange A) m = 0) (φ : A →ₐ[k] A') :
    aeval (endOfPoint V (φ.comp g) ∘ₗ F.baseChange A') m = 0 := by
  rw [← mapValue_endOfPoint_comp_baseChange, ← End.mapValue_aeval_base, h, LinearMap.mapValue_zero]

/-- A polynomial that annihilates `p F`, for a point `p` with values in the dual numbers, also
annihilates `r F` for the rational point `r` below `p`. -/
private theorem aeval_basePointsRepresentation_mapValue_fstHom_mul_eq_zero
    {p : WithConv (H →ₐ[k] k[ε])} {m : k[X]}
    (h : aeval (endOfPoint V p.ofConv ∘ₗ F.baseChange k[ε]) m = 0) :
    aeval (basePointsRepresentation V (AlgHom.mapValue (TrivSqZeroExt.fstHom k k k) p) * F) m =
      0 := by
  rw [basePointsRepresentation_mul_eq_conj_endOfPoint_comp_baseChange, LinearEquiv.aeval_conj,
    AlgHom.mapValue_apply, ofConv_toConv, aeval_endOfPoint_comp_baseChange_eq_zero h,
    map_zero]

/-- **Infinitesimal rigidity for a separable equation.** Let the separable polynomial `m` annihilate
`(1 + ε c) r F`, where the tangent vector `c` commutes with `r F`. Then `c` acts as zero. -/
private theorem differential_eq_zero_of_aeval_eq_zero {r : WithConv (H →ₐ[k] k)}
    {c : Derivation k H (Bialgebra.CounitAlgebra k H k)} {m : k[X]} (hm : m.Separable)
    (hu : IsUnit (basePointsRepresentation V r * F))
    (hcomm : Commute (basePointsRepresentation V r * F) (differential (H := H) c))
    (h : aeval (endOfPoint V (c.dualNumberPoint * AlgHom.mapValue (Algebra.ofId k k[ε]) r).ofConv ∘ₗ
      F.baseChange k[ε]) m = 0) : differential (R := k) (H := H) (M := V) c = 0 := by
  have hr : aeval (basePointsRepresentation V r * F) m = 0 := by
    have h := aeval_basePointsRepresentation_mapValue_fstHom_mul_eq_zero h
    rwa [map_mul, Derivation.mapValue_fstHom_dualNumberPoint, one_mul,
      AlgHom.mapValue_mapValue_ofId, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] at h
  set E := basePointsRepresentation V r * F with hE
  set C := differential (R := k) (H := H) (M := V) c
  let β := Module.End.baseChangeHom k k[ε] V
  have hβ (T : End k V) : β T = T.baseChange k[ε] := Module.End.baseChangeHom_apply T
  have hfirst (T : End k V) :
      End.firstOrder (T.baseChange k) = 1 + (DualNumber.eps : k[ε]) • β T := by
    rw [End.firstOrder_def, LinearMap.mapValue_baseChange, hβ]
  -- The endomorphism is `E + ε C E`, and so the value of `m` at it is `m(E) + ε m'(E) C E`.
  have h1 : endOfPoint V (c.dualNumberPoint * AlgHom.mapValue (Algebra.ofId k k[ε]) r).ofConv ∘ₗ
      F.baseChange k[ε] = β E + (DualNumber.eps : k[ε]) • β (C * E) := by
    have h2 : endOfPoint V (AlgHom.mapValue (Algebra.ofId k k[ε]) r).ofConv ∘ₗ
        F.baseChange k[ε] = β E := by
      rw [endOfPoint_mapValue_algebraOfId, hβ, hE, Module.End.mul_eq_comp,
        LinearMap.baseChange_comp]
    rw [endOfPoint_convMul, LinearMap.comp_assoc, h2, c.endOfPoint_dualNumberPoint, hfirst,
      ← Module.End.mul_eq_comp, add_mul, one_mul, smul_mul_assoc, ← map_mul]
  have h2 := aeval_add_of_commute_of_sq_eq_zero (A := End k[ε] (k[ε] ⊗[k] V)) m
    (((hcomm.mul_right (Commute.refl E)).map β).smul_right (DualNumber.eps : k[ε]))
    (by rw [_root_.smul_pow, sq (DualNumber.eps : k[ε]), DualNumber.eps_mul_eps, zero_smul])
  rw [aeval_algHom_apply, aeval_algHom_apply, hr, map_zero, zero_add, mul_smul_comm, ← map_mul,
    ← h1, h] at h2
  have h3 : aeval E (derivative m) * (C * E) = 0 := by
    refine (LinearMap.baseChange_inj k V k).mp (End.firstOrder_injective ?_)
    rw [hfirst, ← h2, LinearMap.baseChange_zero, End.firstOrder_zero, add_zero]
  -- Since `m` is separable, `m'(E)` is invertible.
  exact hu.mul_left_eq_zero.mp ((isUnit_aeval_of_isCoprime hr hm).mul_right_eq_zero.mp h3)

/-- The endomorphism `Ad(r) ∘ dσ` of the tangent space at the identity, with values in an arbitrary
algebra `B`. For `B = k` the two scalar multiplications of `k` on the counit algebra agree only by
unfolding, so the composite is formed for general `B`. -/
private theorem exists_linearMap_adDerivation_derivationComp {B : Type*} [CommRing B] [Algebra k B]
    (σ : H →ₐc[k] H) (r : WithConv (H →ₐ[k] Bialgebra.CounitAlgebra k H B)) :
    ∃ ψ : Derivation k H (Bialgebra.CounitAlgebra k H B) →ₗ[k]
        Derivation k H (Bialgebra.CounitAlgebra k H B),
      ∀ x, ψ x = Derivation.adDerivation B r (derivationComp σ x) :=
  ⟨(Derivation.adRepresentation B r).restrictScalars k ∘ₗ derivationComp σ, fun x ↦ by
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Derivation.adRepresentation_apply]⟩

/-- The endomorphism `Ad(r) ∘ dσ` of the tangent space at the identity, with its relations to the
representation `V` and to points with values in the dual numbers. -/
private theorem exists_linearMap_differential_mul {σ : H →ₐc[k] H}
    (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) = corestrictCoact σ.toCoalgHom ∘ₗ F)
    (r : WithConv (H →ₐ[k] k)) :
    ∃ ψ : Derivation k H (Bialgebra.CounitAlgebra k H k) →ₗ[k]
        Derivation k H (Bialgebra.CounitAlgebra k H k),
      (∀ x, differential (M := V) (ψ x) * (basePointsRepresentation V r * F) =
        basePointsRepresentation V r * F * differential x) ∧
      ∀ x, AlgHom.mapValue (Algebra.ofId k k[ε]) r * σ.mapDomain x.dualNumberPoint =
        (ψ x).dualNumberPoint * AlgHom.mapValue (Algebra.ofId k k[ε]) r := by
  let r' := (Bialgebra.CounitAlgebra.pointsMulEquiv k H k).symm r
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Derivation k H (Bialgebra.CounitAlgebra k H k) →ₗ[k]
      Derivation k H (Bialgebra.CounitAlgebra k H k),
        ∀ x, ψ x = Derivation.adDerivation k r' (derivationComp σ x) :=
    exists_linearMap_adDerivation_derivationComp σ r'
  refine ⟨ψ, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := comp_differential_eq_derivationComp hF x
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp] at h
    rw [hψ, mul_assoc, h, ← mul_assoc, ← mul_assoc, basePointsRepresentation_mul_differential]
  · have h : Algebra.ofId k k[ε] = TrivSqZeroExt.inlAlgHom k k k := Subsingleton.elim _ _
    rw [hψ, Derivation.mapDomain_dualNumberPoint, h,
      WithConv.mapValue_inlAlgHom_mul_dualNumberPoint]

section Perfect

variable [PerfectField k] [Module.Finite k V] {σ : H →ₐc[k] H}

/-- **Rigidity of semisimple elements.** Let the separable polynomial `m` annihilate `p F`, for a
point `p` with values in `k[ε]` over the rational point `r`. Then `p` is a twisted conjugate
of `r`. -/
private theorem exists_eq_mul_mapValue_mul_inv
    (hinj : Function.Injective (differential (R := k) (H := H) (M := V)))
    (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := V) =
      corestrictCoact (M := V) σ.toCoalgHom ∘ₗ F) (hFu : IsUnit F) {m : k[X]} (hm : m.Separable)
    {r : WithConv (H →ₐ[k] k)} {p : WithConv (H →ₐ[k] k[ε])}
    (hp : AlgHom.mapValue (TrivSqZeroExt.fstHom k k k) p = r)
    (hpm : aeval (endOfPoint V p.ofConv ∘ₗ F.baseChange k[ε]) m = 0) :
    ∃ g : WithConv (H →ₐ[k] k[ε]),
      p = g * AlgHom.mapValue (Algebra.ofId k k[ε]) r * (σ.mapDomain g)⁻¹ := by
  have hr := hp ▸ aeval_basePointsRepresentation_mapValue_fstHom_mul_eq_zero hpm
  set R := AlgHom.mapValue (Algebra.ofId k k[ε]) r with hR
  obtain ⟨u, hu⟩ : IsUnit (basePointsRepresentation V r * F) := ((Group.isUnit r).map _).mul hFu
  obtain ⟨y, hy⟩ : ∃ y : Derivation k H (Bialgebra.CounitAlgebra k H k),
      y.dualNumberPoint = p * R⁻¹ := by
    refine Derivation.mem_ker_mapValue_fstHom_iff.mp (MonoidHom.mem_ker.mpr ?_)
    rw [map_mul, map_inv, hp, hR, AlgHom.mapValue_mapValue_ofId, Algebra.ofId_self,
      AlgHom.mapValue_id, MonoidHom.id_apply, mul_inv_cancel]
  obtain ⟨ψ, hψ, hRψ⟩ := exists_linearMap_differential_mul hF r
  rw [← hu] at hψ
  have hψs : Module.End.IsSemisimple ψ :=
    LinearMap.GeneralLinearGroup.IsSemisimple.isSemisimple_of_conj
      ((LinearMap.GeneralLinearGroup.isSemisimple_def u).mpr
        (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hm.squarefree (hu ▸ hr)))
      (δ := (differential (R := k) (H := H) (M := V)).toLinearMap) hinj hψ
  -- So the tangent space is the sum of the fixed space of `ψ` and the image of `1 - ψ`.
  obtain ⟨c, x, hc, hcx⟩ : ∃ c x, ψ c = c ∧ y = c + (x - ψ x) := by
    obtain ⟨c, _, hc, ⟨x, rfl⟩, hcx⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
      ((End.isWeaklySemisimple_iff_isCompl ψ).mp hψs.isWeaklySemisimple).codisjoint y
    refine ⟨c, -x, LinearMap.mem_fixedSubmodule_iff.mp hc, ?_⟩
    rw [← hcx, LinearMap.sub_apply, one_apply_eq_self, map_neg, neg_sub_neg]
  -- Up to twisted conjugation by `1 + ε x`, the point `p` is `(1 + ε c) r`.
  have hpR : p = x.dualNumberPoint * (c.dualNumberPoint * R) *
      (σ.mapDomain x.dualNumberPoint)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← eq_mul_inv_iff_mul_eq.mp hy, mul_assoc, hRψ, ← mul_assoc,
      ← mul_assoc, ← Derivation.dualNumberPoint_add, ← Derivation.dualNumberPoint_add, hcx]
    congr 2
    abel
  have hdc : differential (R := k) (H := H) (M := V) c = 0 := by
    refine differential_eq_zero_of_aeval_eq_zero (r := r) hm (hu ▸ u.isUnit) ?_ ?_
    · rw [← hu]
      exact (hψ c).symm.trans (by rw [hc])
    · rw [hpR, endOfPoint_mul_mul_mapDomain_inv_comp_baseChange hF, LinearEquiv.aeval_conj] at hpm
      exact (pointsAction V _).conj.map_eq_zero_iff.mp hpm
  refine ⟨x.dualNumberPoint, hpR.trans ?_⟩
  rw [hinj (hdc.trans (map_zero _).symm), Derivation.dualNumberPoint_zero, one_mul]

end Perfect

/-- An annihilating polynomial of `q F` annihilates `p F` for every point `p` of the closure of the
orbit of `q`, with values in any algebra. -/
private theorem aeval_endOfPoint_comp_eq_zero_of_ker_le {σ : H →ₐc[k] H}
    (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := V) =
      corestrictCoact (M := V) σ.toCoalgHom ∘ₗ F) {q : WithConv (H →ₐ[k] k)} {m : k[X]}
    (hq : aeval (endOfPoint V q.ofConv ∘ₗ F.baseChange k) m = 0) {C : Type*} [CommRing C]
    [Algebra k C] {p : H →ₐ[k] C}
    (hp : letI := BialgHom.twoSidedTranslationComoduleAlgebra (.id k H) σ
      RingHom.ker (orbitAlgHom H q.ofConv : H →+* H) ≤ RingHom.ker (p : H →+* C)) :
    aeval (endOfPoint V p ∘ₗ F.baseChange C) m = 0 := by
  let _ := BialgHom.twoSidedTranslationComoduleAlgebra (.id k H) σ
  set o := orbitAlgHom H q.ofConv with ho
  -- The orbit map is a twisted conjugate of `q`.
  have horb : aeval (endOfPoint V o ∘ₗ F.baseChange H) m = 0 := by
    let γ : WithConv (H →ₐ[k] H) := toConv (.id k H)
    have h : o =
        (γ⁻¹ * toConv ((Algebra.ofId k H).comp q.ofConv) * (σ.mapDomain γ⁻¹)⁻¹).ofConv := by
      rw [← BialgHom.pointAct_inv_twoSidedTranslationComoduleAlgebra_id, inv_inv, ho,
        orbitAlgHom_def, ofConv_toConv]
    rw [h, endOfPoint_mul_mul_mapDomain_inv_comp_baseChange hF, LinearEquiv.aeval_conj,
      ofConv_toConv, aeval_endOfPoint_comp_baseChange_eq_zero hq, map_zero]
  -- So `m` annihilates the universal point of the closure.
  let J := RingHom.ker (o : H →+* H)
  have hmk : aeval (endOfPoint V (Ideal.Quotient.mkₐ k J) ∘ₗ F.baseChange (H ⧸ J)) m = 0 := by
    refine LinearMap.mapValue_injective (Ideal.kerLiftAlg_injective o) ?_
    rwa [End.mapValue_aeval_base, mapValue_endOfPoint_comp_baseChange, LinearMap.mapValue_zero,
      show (Ideal.kerLiftAlg o).comp (Ideal.Quotient.mkₐ k J) = o from
      AlgHom.ext fun a ↦ Ideal.kerLiftAlg_mk o a]
  have h := Ideal.Quotient.liftₐ_comp J p fun a ha ↦ RingHom.mem_ker.mp (hp ha)
  rw [← h, aeval_endOfPoint_comp_baseChange_eq_zero hmk]

end Field

universe u

/-- **Semisimple twisted conjugacy classes are closed.** Let `G = Spec H` be a geometrically reduced
affine group over an algebraically closed field `k`, with an endomorphism `σ`. Let `V` be a faithful
representation and `F` an automorphism of `V` with `F g = σ(g) F` for all points `g`. If `q F` is
semisimple on `V`, then the orbit of the rational point `q` under twisted conjugation
`x ↦ g x σ(g)⁻¹` is closed. -/
theorem IsFaithful.hasClosedOrbit_of_isSemisimple {k H V : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V]
    [Algebra.IsGeometricallyReduced k H] {σ : H →ₐc[k] H} {F : End k V}
    (hV : IsFaithful (k := k) (H := H) (V := V))
    (hF : F.rTensor H ∘ₗ coact (R := k) (C := H) (M := V) =
      corestrictCoact (M := V) σ.toCoalgHom ∘ₗ F) (hFu : IsUnit F) {q : WithConv (H →ₐ[k] k)}
    (hq : Module.End.IsSemisimple (basePointsRepresentation V q * F)) :
    letI := BialgHom.twoSidedTranslationComoduleAlgebra (.id k H) σ
    HasClosedOrbit H q.ofConv := by
  let _ := BialgHom.twoSidedTranslationComoduleAlgebra (.id k H) σ
  have := hV.finite
  have := hV.finiteType
  set m := minpoly k (basePointsRepresentation V q * F) with hmdef
  have hm : m.Separable := PerfectField.separable_iff_squarefree.mpr hq.minpoly_squarefree
  have hq0 : aeval (endOfPoint V q.ofConv ∘ₗ F.baseChange k) m = 0 := by
    have h := minpoly.aeval k (basePointsRepresentation V q * F)
    rw [← hmdef, basePointsRepresentation_mul_eq_conj_endOfPoint_comp_baseChange,
      LinearEquiv.aeval_conj] at h
    exact (TensorProduct.lid k V).conj.map_eq_zero_iff.mp h
  refine hasClosedOrbit_of_forall_exists_comp_orbitAlgHom_eq fun r _ _ p hp hpm ↦ ?_
  obtain ⟨g, hg⟩ := exists_eq_mul_mapValue_mul_inv (r := toConv r) (p := toConv p)
    hV.differential_injective hF hFu hm (by rw [AlgHom.mapValue_apply, ofConv_toConv, hp])
    (aeval_endOfPoint_comp_eq_zero_of_ker_le hF hq0 hpm)
  refine ⟨g⁻¹.ofConv, ?_⟩
  rw [comp_orbitAlgHom, toConv_ofConv, ← ofConv_toConv ((Algebra.ofId k k[ε]).comp r),
    BialgHom.pointAct_inv_twoSidedTranslationComoduleAlgebra_id, ← ofConv_toConv p, hg,
    AlgHom.mapValue_apply, ofConv_toConv]

end TauCeti.Comodule

namespace BialgHom

universe u

/-- **Twisted class functions separate the closed orbits.** Let `G` be a geometrically reductive
group of finite type over an algebraically closed field `k`, with an endomorphism `σ`. Two rational
points with closed orbits under twisted conjugation are twisted conjugate exactly when all twisted
class functions take the same value at them. -/
theorem twistedConjClasses_mk_eq_mk_iff_of_hasClosedOrbit {k H : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hH : Bialgebra.IsGeometricallyReductive k H) {σ : H →ₐc[k] H} {x y : WithConv (H →ₐ[k] k)}
    (hx : letI := twoSidedTranslationComoduleAlgebra (.id k H) σ; HasClosedOrbit H x.ofConv)
    (hy : letI := twoSidedTranslationComoduleAlgebra (.id k H) σ; HasClosedOrbit H y.ofConv) :
    MonoidHom.TwistedConjClasses.mk σ.mapDomain x = .mk σ.mapDomain y ↔
      ∀ p ∈ twistedClassFunctions σ, x.ofConv p = y.ofConv p := by
  refine ⟨fun h p hp ↦ apply_eq_of_twistedConjClasses_mk_eq hp h, fun h ↦ ?_⟩
  let _ := twoSidedTranslationComoduleAlgebra (.id k H) σ
  obtain ⟨g, hg⟩ := hy.exists_pointAct_eq hH hx <| AlgHom.ext fun p ↦
    (h p ((twistedClassFunctions_eq_coinvariants σ).ge p.property)).symm
  refine MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mpr ⟨g⁻¹, ofConv_injective ?_⟩
  rw [← pointAct_inv_twoSidedTranslationComoduleAlgebra_id, inv_inv, hg]

end BialgHom
