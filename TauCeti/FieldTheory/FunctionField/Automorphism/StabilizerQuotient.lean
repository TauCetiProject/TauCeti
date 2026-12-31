/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
public import TauCeti.FieldTheory.FunctionField.Automorphism.ProjectiveStabilizer
public import TauCeti.RepresentationTheory.ScalarHom
import TauCeti.FieldTheory.FunctionField.Automorphism.Tricanonical
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# The automorphism group as a quotient of the stabilizer of the pluricanonical model

Let `F / k` be a function field with exact constants and genus `g`, let `W` be the divisor of a
nonzero Weil differential and let `n` satisfy `deg(nW) ≥ 2g + 1`, for instance `n = 3` in genus at
least two. The nonzero scalars and the pluricanonical representation `ρₙ` of `Aut(F / k)` on
`L(nW)` give the homomorphism `(a, σ) ↦ a • ρₙ(σ)` from `kˣ × Aut(F / k)` to the linear
automorphisms of `L(nW)` (`Representation.scalarHom`). Only the identity automorphism acts by a
scalar (`TauCeti.eq_one_of_pluricanonicalRepresentation_eq_smul`), so its range, the group of
linear automorphisms preserving the pluricanonical model, maps onto `Aut(F / k)` with kernel the
scalars (`Representation.scalarHomRangeSnd`).

Choose a basis `b` of `L(nW)` with `m` elements. In every sufficiently large degree `d`, the
rational points of the closed subgroup `G′` of `GLₘ` stabilizing the degree-`d` equations of the
pluricanonical model are exactly the points whose linear automorphism in the basis `b` lies in that
range (`TauCeti.exists_forall_quotientPointsSubgroup_relationStabilizerHopfIdeal_eq_comap_range`).
So `G′(k)` maps onto `Aut(F / k)` with kernel the scalar matrices, and a group of scalar matrices
of finite index relative to `G′(k)` forces `Aut(F / k)` to be finite
(`TauCeti.finite_algEquiv_of_isFiniteRelIndex_of_forall_eq_scalar`). The rational points of the
identity component `G′⁰` have finite index in `G′(k)`. Hence `Aut(F / k)` is finite as soon as
every rational point of `G′⁰` is a scalar matrix
(`TauCeti.exists_forall_finite_algEquiv_of_forall_mem_identityComponent_eq_scalar`, and the
tricanonical case
`TauCeti.exists_forall_finite_algEquiv_of_forall_mem_identityComponent_eq_scalar_tricanonical`).

In Rosenlicht's proof that `Aut(F / k)` is finite in genus at least two, this is the passage from
the algebraic group `G′` to the automorphism group. The remaining geometric input is that `G′⁰`
acts trivially on the tricanonical curve, so that its rational points act on `L(3W)` by scalars.
No hypothesis on the characteristic is made.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, second lemma and proof of the theorem.
-/

public noncomputable section

open TauCeti.GeneralLinear

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
  {ω : Module.Dual k ↥(repartitionSpace k F)}
  (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0)

/-- If `deg(nW) ≥ 2g + 1`, the space `L(nW)` is nonzero. -/
private theorem riemannRochSpace_nsmul_ne_bot (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω)) :
    riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω) ≠ ⊥ :=
  Divisor.riemannRochSpace_ne_bot_of_genus_le_degree hF (by rw [map_nsmul, nsmul_eq_mul]; omega)

/-! ### The rational points of the stabilizer in `GLₘ` -/

section Stabilizer

variable {m : ℕ}

/-- **The rational points of the stabilizer of the pluricanonical model.** If
`deg(nW) ≥ 2g + 1` and `b` is a basis of `L(nW)`, then in every sufficiently large degree `d` the
rational points of the closed subgroup of `GLₘ` stabilizing the degree-`d` equations of the
`n`-canonical model are the points whose linear automorphism in the basis `b` is a scalar multiple
of the pluricanonical action of an automorphism of `F`. -/
theorem exists_forall_quotientPointsSubgroup_relationStabilizerHopfIdeal_eq_comap_range (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω))
    (b : Module.Basis (Fin m) k (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω))) :
    ∃ N : ℕ, ∀ d ≥ N,
      CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m)
          (b.relationStabilizerHopfIdeal d) (CommAlgCat.of k k) =
        (pluricanonicalRepresentation hF hex hmem hω n).scalarHom.range.comap
          ((pointsMulEquiv m).trans (Matrix.GeneralLinearGroup.toLin' b)).toMonoidHom := by
  obtain ⟨N, hN⟩ :=
    exists_forall_mem_quotientPointsSubgroup_relationStabilizerHopfIdeal_pluricanonical_iff
      hF hex hmem hω n hdeg b
  have : Nontrivial (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :=
    Submodule.nontrivial_iff_ne_bot.mpr (riemannRochSpace_nsmul_ne_bot hF hex hmem hω n hdeg)
  refine ⟨N, fun d hd ↦ Subgroup.ext fun g ↦ ?_⟩
  rw [hN d hd g, Subgroup.mem_comap, Representation.mem_range_scalarHom_iff]
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, pointsMulEquiv_apply,
    Module.Basis.coe_toLin']
  constructor
  · -- a scalar multiple of an invertible map is by a nonzero scalar
    rintro ⟨σ, a, h⟩
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at h
      exact (Matrix.GeneralLinearGroup.toLin' b (pointToGeneralLinear m g)).ne_zero
        ((b.coe_toLin' _).trans h)
    exact ⟨σ, Units.mk0 a ha, h⟩
  · rintro ⟨σ, a, h⟩
    exact ⟨σ, a, h⟩

/-- **Finiteness from a subgroup of scalar points of finite relative index.** Let
`deg(nW) ≥ 2g + 1` and let `b` be a basis of `L(nW)`. Let `H` be a subgroup of the rational points
of `GLₘ` of finite index relative to the points whose linear
automorphism in the basis `b` is a scalar multiple of the pluricanonical action of an
automorphism. If every point of `H` is a scalar matrix, then `F` has finitely many
`k`-automorphisms. -/
theorem finite_algEquiv_of_isFiniteRelIndex_of_forall_eq_scalar (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω))
    (b : Module.Basis (Fin m) k (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)))
    (H : Subgroup (WithConv (coordinateHopfAlgebra k m →ₐ[k] k)))
    [H.IsFiniteRelIndex ((pluricanonicalRepresentation hF hex hmem hω n).scalarHom.range.comap
      ((pointsMulEquiv m).trans (Matrix.GeneralLinearGroup.toLin' b)).toMonoidHom)]
    (hH : ∀ g ∈ H, ∃ a : kˣ,
      pointToGeneralLinear m g = Matrix.GeneralLinearGroup.scalar (Fin m) a) :
    Finite (F ≃ₐ[k] F) := by
  set ψ := ((pointsMulEquiv (R := k) (A := k) m).trans (Matrix.GeneralLinearGroup.toLin' b))
  have : Nontrivial (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :=
    Submodule.nontrivial_iff_ne_bot.mpr (riemannRochSpace_nsmul_ne_bot hF hex hmem hω n hdeg)
  -- transport `H` to the linear automorphisms of `L(nW)`, where it consists of scalars
  have : (H.map ψ.toMonoidHom).IsFiniteRelIndex
      (pluricanonicalRepresentation hF hex hmem hω n).scalarHom.range := by
    have h := Subgroup.IsFiniteRelIndex.map ψ.toMonoidHom ‹_›
    rwa [Subgroup.map_comap_eq_self_of_surjective ψ.surjective] at h
  refine Representation.finite_of_isFiniteRelIndex_of_forall_eq_scalarHom
    (eq_one_of_pluricanonicalRepresentation_eq_smul hF hex hmem hω n hdeg) (H.map ψ.toMonoidHom) ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨a, ha⟩ := hH g hg
  refine ⟨a, Units.ext ?_⟩
  simp only [Representation.coe_scalarHom_apply, map_one, Module.End.one_eq_id,
    MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, pointsMulEquiv_apply, ha, ψ,
    Module.Basis.coe_toLin'_scalar]

/-- **Finiteness from the identity component of the stabilizer.** Let `deg(nW) ≥ 2g + 1`
and let `b` be a basis of `L(nW)`. In every sufficiently large degree `d`, if every rational point
of the identity component of the closed subgroup of `GLₘ`
stabilizing the degree-`d` equations of the `n`-canonical model is a scalar matrix, then `F` has
finitely many `k`-automorphisms. -/
theorem exists_forall_finite_algEquiv_of_forall_mem_identityComponent_eq_scalar
    (n : ℕ) (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω))
    (b : Module.Basis (Fin m) k (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω))) :
    ∃ N : ℕ, ∀ d ≥ N,
      (∀ g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m)
          (HopfIdeal.identityComponent
            (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m))
            (b.relationStabilizerHopfIdeal d)) (CommAlgCat.of k k),
        ∃ a : kˣ, pointToGeneralLinear m g = Matrix.GeneralLinearGroup.scalar (Fin m) a) →
      Finite (F ≃ₐ[k] F) := by
  obtain ⟨N, hN⟩ :=
    exists_forall_quotientPointsSubgroup_relationStabilizerHopfIdeal_eq_comap_range
      hF hex hmem hω n hdeg b
  refine ⟨N, fun d hd hscalar ↦ ?_⟩
  -- the identity component has finite index in the stabilizer, which is the group of points
  -- acting by scalar multiples of the pluricanonical action
  have : (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m)
      (HopfIdeal.identityComponent (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m))
        (b.relationStabilizerHopfIdeal d)) (CommAlgCat.of k k)).IsFiniteRelIndex
      (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m)
        (b.relationStabilizerHopfIdeal d) (CommAlgCat.of k k)) :=
    HopfIdeal.isFiniteRelIndex_quotientPointsSubgroup_identityComponent _
  rw [hN d hd] at this
  exact finite_algEquiv_of_isFiniteRelIndex_of_forall_eq_scalar hF hex hmem hω n hdeg b _ hscalar

/-- **Finiteness from the identity component of the tricanonical stabilizer.** In genus at least
two, let `b` be a basis of the tricanonical sections `L(3W)`. In every sufficiently large degree
`d`, if every rational point of the identity component
of the closed subgroup of `GLₘ` stabilizing the degree-`d` equations of the tricanonical model is
a scalar matrix, then `F` has finitely many `k`-automorphisms. -/
theorem exists_forall_finite_algEquiv_of_forall_mem_identityComponent_eq_scalar_tricanonical
    (hg : 2 ≤ genus k F)
    (b : Module.Basis (Fin m) k (riemannRochSpace (3 • weilDifferentialDivisor hF hex hmem hω))) :
    ∃ N : ℕ, ∀ d ≥ N,
      (∀ g ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra k m)
          (HopfIdeal.identityComponent
            (H := FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k m))
            (b.relationStabilizerHopfIdeal d)) (CommAlgCat.of k k),
        ∃ a : kˣ, pointToGeneralLinear m g = Matrix.GeneralLinearGroup.scalar (Fin m) a) →
      Finite (F ≃ₐ[k] F) := by
  apply exists_forall_finite_algEquiv_of_forall_mem_identityComponent_eq_scalar hF hex hmem hω 3
  rw [degree_weilDifferentialDivisor hF hex hmem hω]
  omega

end Stabilizer

end TauCeti
