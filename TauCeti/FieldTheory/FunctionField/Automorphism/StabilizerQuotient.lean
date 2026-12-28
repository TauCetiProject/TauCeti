/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
public import TauCeti.FieldTheory.FunctionField.Automorphism.ProjectiveStabilizer
public import TauCeti.FieldTheory.FunctionField.Automorphism.Tricanonical
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# The automorphism group as a quotient of the stabilizer of the pluricanonical model

Let `F / k` be a function field with exact constants and genus `g`, let `W` be the divisor of a
nonzero Weil differential and let `n` satisfy `deg(nW) ≥ 2g + 1`, for instance `n = 3` in genus at
least two. The nonzero scalars and the pluricanonical representation `ρₙ` of `Aut(F / k)` on
`L(nW)` commute, so together they give a homomorphism
`(a, σ) ↦ a • ρₙ(σ)` from `kˣ × Aut(F / k)` to the linear automorphisms of `L(nW)`
(`TauCeti.pluricanonicalScalarHom`). Over an algebraically closed field it is injective
(`TauCeti.pluricanonicalScalarHom_injective`), so its range, the group of linear automorphisms
preserving the pluricanonical model, maps onto `Aut(F / k)` with kernel the scalars
(`TauCeti.pluricanonicalAutHom`, `TauCeti.pluricanonicalAutHom_surjective` and
`TauCeti.pluricanonicalAutHom_eq_one_iff`).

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

/-! ### Scalar multiples of the pluricanonical representation -/

section ScalarHom

/-- The **scalar multiples of the `n`-canonical representation**: the group homomorphism
`(a, σ) ↦ a • ρₙ(σ)` from `kˣ × Aut(F / k)` to the linear automorphisms of `L(nW)`. Scalars
commute with every linear map, so this is a homomorphism. -/
def pluricanonicalScalarHom (n : ℕ) :
    kˣ × (F ≃ₐ[k] F) →* LinearMap.GeneralLinearGroup k
      ↥(riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :=
  MonoidHom.noncommCoprod (Units.map (algebraMap k (Module.End k _)).toMonoidHom)
    (pluricanonicalRepresentation hF hex hmem hω n).asGroupHom fun a _ ↦
      Units.ext (Algebra.commutes (a : k) _)

/-- The linear automorphism attached to `(a, σ)` is `a • ρₙ(σ)`. -/
@[simp]
theorem coe_pluricanonicalScalarHom_apply (n : ℕ) (x : kˣ × (F ≃ₐ[k] F)) :
    (pluricanonicalScalarHom hF hex hmem hω n x :
        Module.End k ↥(riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω))) =
      (x.1 : k) • pluricanonicalRepresentation hF hex hmem hω n x.2 := by
  simp [pluricanonicalScalarHom, MonoidHom.noncommCoprod_apply, Algebra.smul_def,
    Representation.asGroupHom_apply]

/-- A linear automorphism of `L(nW)` is a scalar multiple of the `n`-canonical action of an
automorphism exactly when it lies in the range of `TauCeti.pluricanonicalScalarHom`. -/
theorem mem_range_pluricanonicalScalarHom_iff (n : ℕ)
    (g : LinearMap.GeneralLinearGroup k
      ↥(riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω))) :
    g ∈ (pluricanonicalScalarHom hF hex hmem hω n).range ↔
      ∃ σ : F ≃ₐ[k] F, ∃ a : kˣ,
        (g : Module.End k ↥(riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω))) =
          (a : k) • pluricanonicalRepresentation hF hex hmem hω n σ := by
  constructor
  · rintro ⟨⟨a, σ⟩, rfl⟩
    exact ⟨σ, a, coe_pluricanonicalScalarHom_apply hF hex hmem hω n (a, σ)⟩
  · rintro ⟨σ, a, h⟩
    exact ⟨(a, σ), Units.ext ((coe_pluricanonicalScalarHom_apply hF hex hmem hω n (a, σ)).trans
      h.symm)⟩

/-- If `deg(nW) ≥ 2g + 1`, the space `L(nW)` is nonzero. -/
private theorem riemannRochSpace_nsmul_ne_bot (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω)) :
    riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω) ≠ ⊥ :=
  Divisor.riemannRochSpace_ne_bot_of_genus_le_degree hF (by rw [map_nsmul, nsmul_eq_mul]; omega)

/-- **Only the trivial pair acts trivially.** Over an algebraically closed field, if
`deg(nW) ≥ 2g + 1`, then `a • ρₙ(σ) = 1` forces `a = 1` and `σ = 1`. -/
theorem pluricanonicalScalarHom_injective [IsAlgClosed k] (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω)) :
    Function.Injective (pluricanonicalScalarHom hF hex hmem hω n) := by
  refine (injective_iff_map_eq_one _).mpr fun ⟨a, σ⟩ h ↦ ?_
  have h' (f : riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :
      (a : k) • pluricanonicalRepresentation hF hex hmem hω n σ f = f := by
    simpa using LinearMap.congr_fun
      ((coe_pluricanonicalScalarHom_apply hF hex hmem hω n (a, σ)).symm.trans
        (congrArg Units.val h)) f
  -- `σ` acts by the scalar `a⁻¹`, so it is the identity
  have hσ : σ = 1 := eq_one_of_pluricanonicalRepresentation_eq_smul hF hex hmem hω n hdeg σ
    (a⁻¹ : kˣ) fun f ↦ by
      conv_rhs => rw [← h' f]
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  subst hσ
  -- `a` fixes a nonzero section, so it is `1`
  obtain ⟨f, hf, hf0⟩ :=
    (Submodule.ne_bot_iff _).mp (riemannRochSpace_nsmul_ne_bot hF hex hmem hω n hdeg)
  have ha : (a : k) • (⟨f, hf⟩ : riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) =
      (1 : k) • ⟨f, hf⟩ := by
    simpa using h' ⟨f, hf⟩
  have hx : (⟨f, hf⟩ : riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) ≠ 0 :=
    fun h ↦ hf0 (by simpa using congrArg Subtype.val h)
  exact Prod.ext (Units.ext (smul_left_injective k hx ha)) rfl

end ScalarHom

/-! ### From the range of the scalar homomorphism onto the automorphism group -/

section AutHom

variable [IsAlgClosed k] (n : ℕ)
  (hdeg : 2 * (genus k F : ℤ) <
    (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω))

/-- **The automorphism of `F` underlying a projective transformation of the pluricanonical
model.** Over an algebraically closed field with `deg(nW) ≥ 2g + 1`, a linear automorphism of
`L(nW)` of the form `a • ρₙ(σ)` determines `σ`, and this is a homomorphism onto `Aut(F / k)`
whose kernel consists of the scalars. -/
def pluricanonicalAutHom :
    (pluricanonicalScalarHom hF hex hmem hω n).range →* (F ≃ₐ[k] F) :=
  (MonoidHom.snd _ _).comp <|
    (MonoidHom.ofInjective (pluricanonicalScalarHom_injective hF hex hmem hω n hdeg)).symm
      |>.toMonoidHom

/-- The automorphism underlying `a • ρₙ(σ)` is `σ`. -/
@[simp]
theorem pluricanonicalAutHom_apply_pluricanonicalScalarHom (x : kˣ × (F ≃ₐ[k] F)) :
    pluricanonicalAutHom hF hex hmem hω n hdeg
        ⟨pluricanonicalScalarHom hF hex hmem hω n x, x, rfl⟩ = x.2 := by
  have h : (MonoidHom.ofInjective (pluricanonicalScalarHom_injective hF hex hmem hω n hdeg)).symm
      ⟨pluricanonicalScalarHom hF hex hmem hω n x, x, rfl⟩ = x :=
    (MulEquiv.symm_apply_eq _).mpr (Subtype.ext (MonoidHom.ofInjective_apply _).symm)
  simp only [pluricanonicalAutHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h,
    MonoidHom.snd_apply]

/-- Every element of the range is `a • ρₙ(σ)` for its underlying automorphism `σ` and some
scalar `a`. -/
theorem exists_pluricanonicalScalarHom_pluricanonicalAutHom_eq
    (g : (pluricanonicalScalarHom hF hex hmem hω n).range) :
    ∃ a : kˣ, pluricanonicalScalarHom hF hex hmem hω n
        (a, pluricanonicalAutHom hF hex hmem hω n hdeg g) = g := by
  obtain ⟨_, x, rfl⟩ := g
  exact ⟨x.1, by rw [pluricanonicalAutHom_apply_pluricanonicalScalarHom]⟩

/-- Every automorphism of `F` underlies an element of the range. -/
theorem pluricanonicalAutHom_surjective :
    Function.Surjective (pluricanonicalAutHom hF hex hmem hω n hdeg) := fun σ ↦
  ⟨⟨_, (1, σ), rfl⟩, pluricanonicalAutHom_apply_pluricanonicalScalarHom hF hex hmem hω n hdeg _⟩

/-- **The kernel consists of the scalars**: an element of the range has trivial underlying
automorphism exactly when it is multiplication by a nonzero scalar. -/
theorem pluricanonicalAutHom_eq_one_iff (g : (pluricanonicalScalarHom hF hex hmem hω n).range) :
    pluricanonicalAutHom hF hex hmem hω n hdeg g = 1 ↔
      ∃ a : kˣ, pluricanonicalScalarHom hF hex hmem hω n (a, 1) = g := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_pluricanonicalScalarHom_pluricanonicalAutHom_eq hF hex hmem hω n hdeg g
    exact ⟨a, by rwa [h] at ha⟩
  · rintro ⟨a, ha⟩
    obtain ⟨g, hg⟩ := g
    subst ha
    exact pluricanonicalAutHom_apply_pluricanonicalScalarHom hF hex hmem hω n hdeg (a, 1)

end AutHom

/-! ### The rational points of the stabilizer in `GLₘ` -/

section Stabilizer

variable {m : ℕ}

/-- The linear automorphism of `L(nW)` attached to the scalar matrix `a` in any basis is the
image of `(a, 1)`. -/
private theorem toLin'_scalar_eq_pluricanonicalScalarHom (n : ℕ)
    (b : Module.Basis (Fin m) k (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)))
    (a : kˣ) :
    Matrix.GeneralLinearGroup.toLin' b (Matrix.GeneralLinearGroup.scalar (Fin m) a) =
      pluricanonicalScalarHom hF hex hmem hω n (a, 1) := by
  refine Units.ext ?_
  rw [b.coe_toLin', coe_pluricanonicalScalarHom_apply, map_one, Module.End.one_eq_id,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    map_smul, Matrix.toLin_one]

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
        (pluricanonicalScalarHom hF hex hmem hω n).range.comap
          ((pointsMulEquiv m).trans (Matrix.GeneralLinearGroup.toLin' b)).toMonoidHom := by
  obtain ⟨N, hN⟩ :=
    exists_forall_mem_quotientPointsSubgroup_relationStabilizerHopfIdeal_pluricanonical_iff
      hF hex hmem hω n hdeg b
  have : Nontrivial (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)) :=
    Submodule.nontrivial_iff_ne_bot.mpr (riemannRochSpace_nsmul_ne_bot hF hex hmem hω n hdeg)
  refine ⟨N, fun d hd ↦ Subgroup.ext fun g ↦ ?_⟩
  rw [hN d hd g, Subgroup.mem_comap, mem_range_pluricanonicalScalarHom_iff]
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

/-- **Finiteness from a subgroup of scalar points of finite relative index.** Over an
algebraically closed field, let `deg(nW) ≥ 2g + 1` and let `b` be a basis of `L(nW)`. Let `H` be a
subgroup of the rational points of `GLₘ` of finite index relative to the points whose linear
automorphism in the basis `b` is a scalar multiple of the pluricanonical action of an
automorphism. If every point of `H` is a scalar matrix, then `F` has finitely many
`k`-automorphisms. -/
theorem finite_algEquiv_of_isFiniteRelIndex_of_forall_eq_scalar [IsAlgClosed k] (n : ℕ)
    (hdeg : 2 * (genus k F : ℤ) <
      (n : ℤ) * Divisor.degree (weilDifferentialDivisor hF hex hmem hω))
    (b : Module.Basis (Fin m) k (riemannRochSpace (n • weilDifferentialDivisor hF hex hmem hω)))
    (H : Subgroup (WithConv (coordinateHopfAlgebra k m →ₐ[k] k)))
    [H.IsFiniteRelIndex ((pluricanonicalScalarHom hF hex hmem hω n).range.comap
      ((pointsMulEquiv m).trans (Matrix.GeneralLinearGroup.toLin' b)).toMonoidHom)]
    (hH : ∀ g ∈ H, ∃ a : kˣ,
      pointToGeneralLinear m g = Matrix.GeneralLinearGroup.scalar (Fin m) a) :
    Finite (F ≃ₐ[k] F) := by
  set ψ := ((pointsMulEquiv (R := k) (A := k) m).trans
    (Matrix.GeneralLinearGroup.toLin' b)).toMonoidHom
  set T := (pluricanonicalScalarHom hF hex hmem hω n).range.comap ψ
  -- the points of `T` map onto `Aut(F / k)`
  let θ : T →* (F ≃ₐ[k] F) := (pluricanonicalAutHom hF hex hmem hω n hdeg).comp
    ((ψ.comp T.subtype).codRestrict _ fun g ↦ (g.property : ψ.comp T.subtype g ∈ _))
  -- `θ` sends a point whose automorphism is `a • ρₙ(σ)` to `σ`
  have hθ (g : T) (x : kˣ × (F ≃ₐ[k] F))
      (hgx : ψ g = pluricanonicalScalarHom hF hex hmem hω n x) : θ g = x.2 := by
    rw [← pluricanonicalAutHom_apply_pluricanonicalScalarHom hF hex hmem hω n hdeg x]
    exact congrArg (pluricanonicalAutHom hF hex hmem hω n hdeg) (Subtype.ext hgx)
  have hsurj : Function.Surjective θ := fun σ ↦ by
    let g := (pointsMulEquiv (R := k) (A := k) m).symm
      ((Matrix.GeneralLinearGroup.toLin' b).symm (pluricanonicalScalarHom hF hex hmem hω n (1, σ)))
    have hg : ψ g = pluricanonicalScalarHom hF hex hmem hω n (1, σ) := by
      simp only [ψ, g, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    have hgT : g ∈ T := by
      rw [Subgroup.mem_comap, hg]
      exact ⟨_, rfl⟩
    exact ⟨⟨g, hgT⟩, hθ ⟨g, hgT⟩ (1, σ) hg⟩
  -- the points of `H` lie in its kernel, which therefore has finite index
  have hker : H.subgroupOf T ≤ θ.ker := fun g hg ↦ by
    obtain ⟨a, ha⟩ := hH g (Subgroup.mem_subgroupOf.mp hg)
    have hga : ψ g = pluricanonicalScalarHom hF hex hmem hω n (a, 1) := by
      simp only [ψ, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, pointsMulEquiv_apply, ha]
      exact toLin'_scalar_eq_pluricanonicalScalarHom hF hex hmem hω n b a
    exact hθ g (a, 1) hga
  have : θ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hker
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective θ hsurj).toEquiv

/-- **Finiteness from the identity component of the stabilizer.** Over an algebraically closed
field, let `deg(nW) ≥ 2g + 1` and let `b` be a basis of `L(nW)`. In every sufficiently large
degree `d`, if every rational point of the identity component of the closed subgroup of `GLₘ`
stabilizing the degree-`d` equations of the `n`-canonical model is a scalar matrix, then `F` has
finitely many `k`-automorphisms. -/
theorem exists_forall_finite_algEquiv_of_forall_mem_identityComponent_eq_scalar [IsAlgClosed k]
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

/-- **Finiteness from the identity component of the tricanonical stabilizer.** Over an
algebraically closed field, in genus at least two, let `b` be a basis of the tricanonical sections
`L(3W)`. In every sufficiently large degree `d`, if every rational point of the identity component
of the closed subgroup of `GLₘ` stabilizing the degree-`d` equations of the tricanonical model is
a scalar matrix, then `F` has finitely many `k`-automorphisms. -/
theorem exists_forall_finite_algEquiv_of_forall_mem_identityComponent_eq_scalar_tricanonical
    [IsAlgClosed k] (hg : 2 ≤ genus k F)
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
