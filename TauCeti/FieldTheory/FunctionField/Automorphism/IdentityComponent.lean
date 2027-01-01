/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.ProjectiveStabilizer
public import TauCeti.FieldTheory.FunctionField.Automorphism.Tricanonical
public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Automorphisms induced by the identity component of the pluricanonical stabilizer

Let `F / k` be a function field with exact constants and genus `g` over an algebraically closed
field `k`, let `W` be the divisor of a nonzero Weil differential and let `n` be such that
`deg(nW) ≥ 2g + 1`, for instance `n = 3` in genus at least two. A basis `b` of `L(nW)` with `m`
elements maps the curve to projective `(m - 1)`-space. In every sufficiently large degree `d`, the
rational points of the closed subgroup `G'` of `GLₘ` stabilizing the degree-`d` equations of this
model are exactly the scalar multiples of the pluricanonical action of the automorphisms of `F`
(`exists_forall_mem_quotientPointsSubgroup_relationStabilizerHopfIdeal_pluricanonical_iff`).

This file turns that description into a group homomorphism. Over algebraically closed constants
only the identity automorphism acts on `L(nW)` by a scalar
(`TauCeti.eq_one_of_pluricanonicalRepresentation_eq_smul`), so a rational point of `G'`
determines the automorphism it induces. This gives a surjective homomorphism from `G'(k)` onto
`Aut(F / k)`, under which a point goes to `1` exactly when its matrix is scalar
(`exists_surjective_monoidHom_relationStabilizerHopfIdeal_pluricanonical`).

Let `G` be the identity component of the reduction of `G'`, cut out in `GLₘ` by the preimage of
the nilradical of the coordinate ring of `G'` followed by `TauCeti.HopfIdeal.identityComponent`.
The reduction has the same rational points as `G'`, and the rational points of its identity
component have finite index in them
(`TauCeti.HopfIdeal.isFiniteRelIndex_quotientPointsSubgroup_identityComponent`). Pushing them
forward along the surjection shows that **the automorphisms induced by rational points of `G`
form a subgroup of finite index of `Aut(F / k)`**
(`exists_finiteIndex_forall_mem_iff_identityComponent_pluricanonical`). This is the second lemma
of Rosenlicht's proof that a function field of genus at least two over an algebraically closed
field has finitely many automorphisms: it reduces that finiteness to showing that the reduced
connected group `G` induces only the identity automorphism, which is where the rigidity lemma for
maps to the Jacobian enters.

## Main results

* `exists_surjective_monoidHom_relationStabilizerHopfIdeal_pluricanonical`:
  the rational points of the stabilizer of the `n`-canonical model map onto `Aut(F / k)`, a point
  going to the automorphism whose action it is up to a scalar.
* `exists_finiteIndex_forall_mem_iff_identityComponent_pluricanonical`: the automorphisms induced
  by rational points of the reduced identity component of that stabilizer form a subgroup of
  finite index.
* `exists_surjective_monoidHom_relationStabilizerHopfIdeal_tricanonical`,
  `exists_finiteIndex_forall_mem_iff_identityComponent_tricanonical`: the tricanonical cases, in
  genus at least two.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, second lemma, pp. 3–4.
-/

public section

namespace TauCeti

open CategoryTheory GeneralLinear

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
  {ω : Module.Dual k ↥(repartitionSpace k F)}
  (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0)

include hF hex hmem hω in
/-- Over algebraically closed constants, an invertible scalar multiple of the `n`-canonical
action determines the automorphism, provided `deg(nW) ≥ 2g + 1`. -/
private theorem eq_of_smul_pluricanonicalRepresentation_eq [IsAlgClosed k] (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω))
    {σ τ : F ≃ₐ[k] F} {a c : k}
    (hu : IsUnit (a • pluricanonicalRepresentation hF hex hmem hω n σ))
    (h : a • pluricanonicalRepresentation hF hex hmem hω n σ =
      c • pluricanonicalRepresentation hF hex hmem hω n τ) :
    σ = τ := by
  set ρ := pluricanonicalRepresentation hF hex hmem hω n
  refine (inv_mul_eq_one.mp ?_).symm
  by_cases ha : a = 0
  · -- a scalar zero map is invertible only on the zero space
    rw [ha, zero_smul, isUnit_zero_iff] at hu
    refine eq_one_of_pluricanonicalRepresentation_eq_smul hF hex hmem hω n hdeg _ 0 fun f ↦ ?_
    have hf : f = 0 := by simpa using (LinearMap.congr_fun hu f).symm
    simp [hf]
  · refine eq_one_of_pluricanonicalRepresentation_eq_smul hF hex hmem hω n hdeg _ (a⁻¹ * c)
      fun f ↦ ?_
    have hσ : ρ σ f = (a⁻¹ * c) • ρ τ f := by
      have := LinearMap.congr_fun h f
      simp only [LinearMap.smul_apply] at this
      rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [map_mul, mul_apply_eq_comp, hσ, map_smul,
      Representation.inv_self_apply]

include hF hex hmem hω in
/-- **The stabilizer of the `n`-canonical model maps onto the automorphism group.** Over an
algebraically closed field, suppose `deg(nW) ≥ 2g + 1` and let `b` be a basis of `L(nW)`. In every
sufficiently large degree `d`, there is a surjective homomorphism `ρ` from the rational points of
the closed subgroup of `GLₘ` stabilizing the degree-`d` equations of the `n`-canonical model onto
`Aut(F / k)`, with `ρ g = σ` exactly when the matrix of `g` in the basis `b` is a scalar multiple of
the `n`-canonical action of `σ`. -/
theorem exists_surjective_monoidHom_relationStabilizerHopfIdeal_pluricanonical
    [IsAlgClosed k] (n : ℕ) (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω)) {m : ℕ}
    (b : Module.Basis (Fin m) k (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω))) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ ρ : CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m)
        (b.relationStabilizerHopfIdeal d) (CommAlgCat.of k k) →* (F ≃ₐ[k] F),
      Function.Surjective ρ ∧ ∀ g σ, ρ g = σ ↔ ∃ a : k,
        Matrix.toLin b b (pointToGeneralLinear m (g : WithConv (coordinateHopfAlgebra k m →ₐ[k] k))
          : Matrix (Fin m) (Fin m) k) = a • pluricanonicalRepresentation hF hex hmem hω n σ := by
  obtain ⟨N, hN⟩ :=
    exists_forall_mem_quotientPointsSubgroup_relationStabilizerHopfIdeal_pluricanonical_iff
      hF hex hmem hω n hdeg b
  refine ⟨N, fun d hd ↦ ?_⟩
  set S := CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m)
    (b.relationStabilizerHopfIdeal d) (CommAlgCat.of k k)
  set π := pluricanonicalRepresentation hF hex hmem hω n
  -- the linear map of `L(nW)` with matrix `g` in the basis `b`, multiplicative in `g`
  let A : WithConv (coordinateHopfAlgebra k m →ₐ[k] k) → Module.End k
      (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) := fun g ↦
    Matrix.toLin b b (pointToGeneralLinear m g : Matrix (Fin m) (Fin m) k)
  have hA_mul (g h) : A (g * h) = A g * A h := by
    simp only [A, pointToGeneralLinear_mul, Units.val_mul, Matrix.toLin_mul b b b,
      Module.End.mul_eq_comp]
  have hA_one : A 1 = 1 := by simp [A, pointToGeneralLinear_one, Module.End.one_eq_id]
  have hA_unit (g) : IsUnit (A g) :=
    ⟨⟨A g, A g⁻¹, by rw [← hA_mul, mul_inv_cancel, hA_one],
      by rw [← hA_mul, inv_mul_cancel, hA_one]⟩, rfl⟩
  have hex' (g : S) : ∃ σ : F ≃ₐ[k] F, ∃ a : k, A g = a • π σ := (hN d hd g).mp g.property
  have huniq {g : S} {σ τ : F ≃ₐ[k] F} {a c : k} (hσ : A g = a • π σ) (hτ : A g = c • π τ) :
      σ = τ :=
    eq_of_smul_pluricanonicalRepresentation_eq hF hex hmem hω n hdeg (hσ ▸ hA_unit g)
      (hσ.symm.trans hτ)
  choose ρ a hρ using hex'
  let ρhom : S →* (F ≃ₐ[k] F) :=
    { toFun := ρ
      map_one' := huniq (hρ 1) (c := 1) (by simp [hA_one])
      map_mul' := fun g h ↦ huniq (hρ (g * h)) (c := a g * a h) <| by
        rw [Subgroup.coe_mul, hA_mul, hρ g, hρ h, smul_mul_smul_comm, map_mul] }
  refine ⟨ρhom, fun σ ↦ ?_, fun g σ ↦ ⟨fun h ↦ ⟨a g, h ▸ hρ g⟩, fun ⟨c, hc⟩ ↦ huniq (hρ g) hc⟩⟩
  -- the matrix of the `n`-canonical action of `σ` is a rational point of the stabilizer
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (π.asGroupHom σ)
  have hAe : A (generalLinearToPoint m (e.toMatrixGL b b)) = (1 : k) • π σ := by
    simp [A, pointToGeneralLinear_generalLinearToPoint, e, Representation.asGroupHom_apply]
  exact ⟨⟨_, (hN d hd _).mpr ⟨σ, 1, hAe⟩⟩, huniq (hρ _) hAe⟩

include hF hex hmem hω in
/-- **The stabilizer of the tricanonical model maps onto the automorphism group.** In genus at
least two over an algebraically closed field, let `b` be a basis of the tricanonical sections
`L(3W)`. In every sufficiently large degree `d`, there is a surjective homomorphism `ρ` from the
rational points of the closed subgroup of `GLₘ` stabilizing the degree-`d` equations of the
tricanonical model onto `Aut(F / k)`, with `ρ g = σ` exactly when the matrix of `g` in the basis
`b` is a scalar multiple of the tricanonical action of `σ`. -/
theorem exists_surjective_monoidHom_relationStabilizerHopfIdeal_tricanonical
    [IsAlgClosed k] (hg : 2 ≤ genus k F) {m : ℕ}
    (b : Module.Basis (Fin m) k (riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω))) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ ρ : CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m)
        (b.relationStabilizerHopfIdeal d) (CommAlgCat.of k k) →* (F ≃ₐ[k] F),
      Function.Surjective ρ ∧ ∀ g σ, ρ g = σ ↔ ∃ a : k,
        Matrix.toLin b b (pointToGeneralLinear m (g : WithConv (coordinateHopfAlgebra k m →ₐ[k] k))
          : Matrix (Fin m) (Fin m) k) = a • pluricanonicalRepresentation hF hex hmem hω 3 σ := by
  apply exists_surjective_monoidHom_relationStabilizerHopfIdeal_pluricanonical
    hF hex hmem hω 3
  rw [degree_weilDifferentialDivisor hF hex hmem hω]
  omega

include hF hex hmem hω in
/-- **The automorphisms induced by the reduced identity component of the stabilizer of the
`n`-canonical model form a subgroup of finite index.** Over an algebraically closed field, suppose
`deg(nW) ≥ 2g + 1` and let `b` be a basis of `L(nW)`. In every sufficiently large degree `d`, let
`G'` be the closed subgroup of `GLₘ` stabilizing the degree-`d` equations of the `n`-canonical
model and `G` the identity component of its reduction, cut out in `GLₘ` by the preimage `J` of the
nilradical of the coordinate ring of `G'` followed by `TauCeti.HopfIdeal.identityComponent`. The
automorphisms `σ` of `F` for which some rational point of `G` has matrix, in the basis `b`, a
scalar multiple of the `n`-canonical action of `σ` form a subgroup of finite index of
`Aut(F / k)`. -/
theorem exists_finiteIndex_forall_mem_iff_identityComponent_pluricanonical
    [IsAlgClosed k] (n : ℕ) (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω)) {m : ℕ}
    (b : Module.Basis (Fin m) k (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω))) :
    ∃ N : ℕ, ∀ d ≥ N,
      let J : HopfIdeal k (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)) :=
        (HopfIdeal.reduction k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k m)
          (b.relationStabilizerHopfIdeal d))).comapOfSurjective
          (CommHopfAlgCat.mkQuotient _ (b.relationStabilizerHopfIdeal d)).hom
          (CommHopfAlgCat.mkQuotient_surjective _ _)
      ∃ S : Subgroup (F ≃ₐ[k] F), S.FiniteIndex ∧ ∀ σ, σ ∈ S ↔
        ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m)
            J.identityComponent (CommAlgCat.of k k),
          ∃ a : k, Matrix.toLin b b (pointToGeneralLinear m g : Matrix (Fin m) (Fin m) k) =
            a • pluricanonicalRepresentation hF hex hmem hω n σ := by
  obtain ⟨N, hN⟩ :=
    exists_surjective_monoidHom_relationStabilizerHopfIdeal_pluricanonical
      hF hex hmem hω n hdeg b
  refine ⟨N, fun d hd ↦ ?_⟩
  intro J
  set I := b.relationStabilizerHopfIdeal d
  set IS := CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m) I (CommAlgCat.of k k)
  set G := CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m) J.identityComponent
    (CommAlgCat.of k k)
  obtain ⟨ρ, hρs, hρ⟩ := hN d hd
  -- the reduction of the stabilizer has the same rational points as the stabilizer
  have hJ : CommHopfAlgCat.quotientPointsSubgroup _ J (CommAlgCat.of k k) = IS := by
    refine le_antisymm (CommHopfAlgCat.quotientPointsSubgroup_le_of_le _
      (CommHopfAlgCat.le_comapOfSurjective_mkQuotient _) _) fun g hg ↦ ?_
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hg ⊢
    intro x hx
    obtain ⟨j, hj⟩ := (HopfIdeal.mem_reduction _ _).mp (HopfIdeal.mem_comapOfSurjective.mp hx)
    rw [← map_pow, CommHopfAlgCat.mkQuotient_eq_zero_iff] at hj
    exact IsReduced.eq_zero _ ⟨j, (map_pow g.ofConv x j).symm.trans (hg _ hj)⟩
  have hG : G ≤ IS := hJ ▸ CommHopfAlgCat.quotientPointsSubgroup_le_of_le _
    (HopfIdeal.le_identityComponent J) _
  -- the rational points of the identity component have finite index in those of the stabilizer
  have : (G.subgroupOf IS).FiniteIndex :=
    ⟨hJ ▸ (HopfIdeal.isFiniteRelIndex_quotientPointsSubgroup_identityComponent J).relIndex_ne_zero⟩
  refine ⟨(G.subgroupOf IS).map ρ, Subgroup.FiniteIndex.map_of_surjective _ hρs, fun σ ↦ ?_⟩
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, hρ]
  exact ⟨fun ⟨g, hg, a, ha⟩ ↦ ⟨g, hg, a, ha⟩, fun ⟨g, hg, a, ha⟩ ↦ ⟨⟨g, hG hg⟩, hg, a, ha⟩⟩

include hF hex hmem hω in
/-- **The automorphisms induced by the reduced identity component of the stabilizer of the
tricanonical model form a subgroup of finite index.** In genus at least two over an algebraically
closed field, let `b` be a basis of the tricanonical sections `L(3W)`. In every sufficiently large
degree `d`, let `G` be the identity component of the reduction of the closed subgroup of `GLₘ`
stabilizing the degree-`d` equations of the tricanonical model. The automorphisms `σ` of `F` for
which some rational point of `G` has matrix, in the basis `b`, a scalar multiple of the
tricanonical action of `σ` form a subgroup of finite index of `Aut(F / k)`. -/
theorem exists_finiteIndex_forall_mem_iff_identityComponent_tricanonical
    [IsAlgClosed k] (hg : 2 ≤ genus k F) {m : ℕ}
    (b : Module.Basis (Fin m) k (riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω))) :
    ∃ N : ℕ, ∀ d ≥ N,
      let J : HopfIdeal k (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m)) :=
        (HopfIdeal.reduction k (CommHopfAlgCat.quotient (coordinateHopfAlgebra k m)
          (b.relationStabilizerHopfIdeal d))).comapOfSurjective
          (CommHopfAlgCat.mkQuotient _ (b.relationStabilizerHopfIdeal d)).hom
          (CommHopfAlgCat.mkQuotient_surjective _ _)
      ∃ S : Subgroup (F ≃ₐ[k] F), S.FiniteIndex ∧ ∀ σ, σ ∈ S ↔
        ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m)
            J.identityComponent (CommAlgCat.of k k),
          ∃ a : k, Matrix.toLin b b (pointToGeneralLinear m g : Matrix (Fin m) (Fin m) k) =
            a • pluricanonicalRepresentation hF hex hmem hω 3 σ := by
  apply exists_finiteIndex_forall_mem_iff_identityComponent_pluricanonical hF hex hmem hω 3
  rw [degree_weilDifferentialDivisor hF hex hmem hω]
  omega

end TauCeti
