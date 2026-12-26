/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianScheme.Product
public import TauCeti.Geometry.Hodge.MumfordTate.HodgeGeneric
public import TauCeti.Geometry.Hodge.WeightOne.AbelianScheme
import TauCeti.AlgebraicGeometry.AbelianScheme.Rigidity.LocallyNoetherian
import TauCeti.Geometry.Hodge.HodgeForm
import TauCeti.Geometry.Hodge.MumfordTate.Elliptic
import TauCeti.Geometry.Hodge.MumfordTate.HodgeGeneric.Dual
import TauCeti.Geometry.Hodge.MumfordTate.HodgeGeneric.Integral
import TauCeti.Geometry.Hodge.SelfDuality
import TauCeti.Geometry.Hodge.WeightOne.ComplexTorus.DimensionOne
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Isogeny

/-!
# Hodge-generic complex abelian schemes

A complex abelian variety `A` of positive dimension is *Hodge generic* if the Mumford–Tate group of
the rational Hodge structure `H¹(A, ℚ)` is as large as a polarization allows: the full group of
symplectic similitudes of the polarization. This file defines the property for an abelian scheme `A`
over `Spec ℂ` (`TauCeti.AlgebraicGeometry.AbelianScheme.IsHodgeGeneric`), by the weight-one Hodge
structure on the dual of the period lattice of `A`
(`TauCeti.AlgebraicGeometry.AbelianScheme.cohomologicalHodgeStructure`) and one of its
polarizations.

The property does not depend on the choices made. It can be tested on any polarization, for any
models of the rational and complex cohomology, on any uniformisation of `A`, and on the homology
instead of the cohomology of `A`. It is invariant under isogenies, in particular under
isomorphisms.

A Hodge-generic abelian scheme has no endomorphisms besides the multiplications by integers, so a
product of two abelian schemes of positive dimension is not Hodge generic. An abelian scheme
uniformised by `ℂ` with periods `ω₁, ω₂`, an elliptic curve, is Hodge generic exactly when
`ω₂ / ω₁` satisfies no rational quadratic equation, that is, when it has no complex multiplication.

A polarization here is a polarization of the Hodge structure, equivalently a Riemann form. That the
Hodge structure of every abelian scheme over `Spec ℂ` has one, as follows from the projectivity of
`A`, is not proved here in relative dimension greater than one; the definition asks for one.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.IsHodgeGeneric`: Hodge-generic complex abelian schemes.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.isHodgeGeneric_iff`: the definition, tested on any
  polarization and any models.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isHodgeGeneric_iff_of_isUniformization`: independence of
  the uniformisation.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isHodgeGeneric_iff_homological`: the criterion on first
  homology.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isHodgeGeneric_iff_of_isIsogeny`: isogeny invariance.
* `TauCeti.AlgebraicGeometry.AbelianScheme.IsHodgeGeneric.exists_toOverHom_eq_mulBy`: the
  endomorphisms of a Hodge-generic abelian scheme are the integers.
* `TauCeti.AlgebraicGeometry.AbelianScheme.not_isHodgeGeneric_prod`: products are not Hodge
  generic.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isHodgeGeneric_iff_of_basis`: the criterion for elliptic
  curves.

## References

* D. Masser, U. Zannier, *Abelian varieties isogenous to no Jacobian*, §1, p. 637, the paragraph
  preceding Theorem 1.1.
-/

public section

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry Module MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology Hodge

variable {A B : AbelianScheme (Spec (.of ℂ))}
  {Λℚ Λℂ Λℚ' Λℂ' : Type*} [AddCommGroup Λℚ] [Module ℚ Λℚ] [AddCommGroup Λℂ] [Module ℂ Λℂ]
  [AddCommGroup Λℚ'] [Module ℚ Λℚ'] [AddCommGroup Λℂ'] [Module ℂ Λℂ']
  {ιℚ : A.periodLattice →ₗ[ℤ] Λℚ} {ιℂ : A.periodLattice →ₗ[ℤ] Λℂ}
  {ιℚ' : B.periodLattice →ₗ[ℤ] Λℚ'} {ιℂ' : B.periodLattice →ₗ[ℤ] Λℂ'}

/-- **Hodge-generic complex abelian schemes.** An abelian scheme `A` over `Spec ℂ` is Hodge generic
if it has positive relative dimension and its weight-one Hodge structure `H¹(A)` has a polarization
for which the Mumford–Tate group is the full group of symplectic similitudes. The definition uses
the models `ℚ ⊗ Λ` and `ℂ ⊗ Λ` of the rational and complex homology; by `isHodgeGeneric_iff` it can
be tested on any models and on any polarization. -/
def IsHodgeGeneric (A : AbelianScheme (Spec (.of ℂ))) : Prop :=
  0 < A.relativeDimension (IsLocalRing.closedPoint ℂ) ∧
    ∃ P : Polarization
        (isBaseChange_dualLatticeMap (TensorProduct.isBaseChange ℤ A.periodLattice ℂ))
        (A.cohomologicalHodgeStructure (TensorProduct.isBaseChange ℤ A.periodLattice ℂ)),
      P.IsHodgeGeneric
        (isBaseChange_dualLatticeMap (TensorProduct.isBaseChange ℤ A.periodLattice ℚ))

/-- A Hodge-generic abelian scheme has positive relative dimension. -/
theorem IsHodgeGeneric.relativeDimension_pos (h : A.IsHodgeGeneric) :
    0 < A.relativeDimension (IsLocalRing.closedPoint ℂ) :=
  h.1

/-! ### Independence of the models and of the polarization -/

/-- Two polarizations of the cohomological Hodge structures of `A` and `B` are Hodge generic at the
same time if a homomorphism `f : A ⟶ B` is invertible up to a nonzero integer on the period
lattices. -/
private theorem polarization_isHodgeGeneric_iff (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}
    (hℚ' : IsBaseChange ℚ ιℚ') {hℂ' : IsBaseChange ℂ ιℂ'}
    (P : Polarization (isBaseChange_dualLatticeMap hℂ) (A.cohomologicalHodgeStructure hℂ))
    (P' : Polarization (isBaseChange_dualLatticeMap hℂ') (B.cohomologicalHodgeStructure hℂ'))
    (f : A ⟶ B) (g : B.periodLattice →ₗ[ℤ] A.periodLattice) {m : ℤ} (hm : m ≠ 0)
    (hgf : g ∘ₗ periodLatticeMap f = m • LinearMap.id)
    (hfg : periodLatticeMap f ∘ₗ g = m • LinearMap.id) :
    P'.IsHodgeGeneric (isBaseChange_dualLatticeMap hℚ') ↔
      P.IsHodgeGeneric (isBaseChange_dualLatticeMap hℚ) := by
  refine Polarization.isHodgeGeneric_iff_of_comp_eq_zsmul P' P _ _ (cohomologicalHodgeMap hℂ hℂ' f)
    g.dualMap hm ?_ ?_
  · rw [cohomologicalHodgeMap_toIntLinearMap, LinearMap.dualMap_comp_dualMap, hfg]
    ext φ x
    simp
  · rw [cohomologicalHodgeMap_toIntLinearMap, LinearMap.dualMap_comp_dualMap, hgf]
    ext φ x
    simp

/-- If a homomorphism `f : A ⟶ B` is invertible up to a nonzero integer on the period lattices and
the cohomological Hodge structure of `A` is polarizable, then so is that of `B`. -/
private theorem isPolarizable_of_comp_eq_zsmul {hℂ : IsBaseChange ℂ ιℂ} {hℂ' : IsBaseChange ℂ ιℂ'}
    (h : IsPolarizable (isBaseChange_dualLatticeMap hℂ) (A.cohomologicalHodgeStructure hℂ))
    (f : A ⟶ B) (g : B.periodLattice →ₗ[ℤ] A.periodLattice) {m : ℤ} (hm : m ≠ 0)
    (hfg : periodLatticeMap f ∘ₗ g = m • LinearMap.id) :
    IsPolarizable (isBaseChange_dualLatticeMap hℂ') (B.cohomologicalHodgeStructure hℂ') := by
  refine h.of_injective (cohomologicalHodgeMap hℂ hℂ' f) fun φ ψ hφ ↦ ?_
  rw [cohomologicalHodgeMap_toIntLinearMap] at hφ
  refine LinearMap.ext fun x ↦ mul_left_cancel₀ hm ?_
  have hx : periodLatticeMap f (g x) = m • x := by simpa using LinearMap.congr_fun hfg x
  have h := LinearMap.congr_fun hφ (g x)
  simpa only [LinearMap.dualMap_apply, hx, map_zsmul, smul_eq_mul] using h

/-- **Hodge genericity of a complex abelian scheme can be tested on any polarization**, and for any
models of its rational and complex homology: for a polarization `P` of the weight-one Hodge
structure of `A`, the abelian scheme `A` is Hodge generic exactly when it has positive relative
dimension and `P` is Hodge generic. -/
theorem isHodgeGeneric_iff (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}
    (P : Polarization (isBaseChange_dualLatticeMap hℂ) (A.cohomologicalHodgeStructure hℂ)) :
    A.IsHodgeGeneric ↔ 0 < A.relativeDimension (IsLocalRing.closedPoint ℂ) ∧
      P.IsHodgeGeneric (isBaseChange_dualLatticeMap hℚ) := by
  have hid : LinearMap.id ∘ₗ periodLatticeMap (𝟙 A) = (1 : ℤ) • LinearMap.id := by simp
  have hid' : periodLatticeMap (𝟙 A) ∘ₗ LinearMap.id = (1 : ℤ) • LinearMap.id := by simp
  refine and_congr_right fun _ ↦ ⟨fun ⟨P₀, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (polarization_isHodgeGeneric_iff hℚ _ P P₀ (𝟙 A) LinearMap.id one_ne_zero hid hid').1 h
  · obtain ⟨P₀⟩ := isPolarizable_iff_nonempty.1 <|
      isPolarizable_of_comp_eq_zsmul (hℂ' := TensorProduct.isBaseChange ℤ A.periodLattice ℂ)
        P.isPolarizable (𝟙 A) LinearMap.id one_ne_zero hid'
    exact ⟨P₀, (polarization_isHodgeGeneric_iff hℚ _ P P₀ (𝟙 A) LinearMap.id one_ne_zero
      hid hid').2 h⟩

/-- The weight-one Hodge structure of a Hodge-generic abelian scheme is polarizable. -/
theorem IsHodgeGeneric.isPolarizable (h : A.IsHodgeGeneric) (hℂ : IsBaseChange ℂ ιℂ) :
    IsPolarizable (isBaseChange_dualLatticeMap hℂ) (A.cohomologicalHodgeStructure hℂ) := by
  obtain ⟨_, P, _⟩ := h
  exact isPolarizable_of_comp_eq_zsmul P.isPolarizable (𝟙 A) LinearMap.id one_ne_zero (by simp)

/-- **Hodge genericity on first homology**: for a polarization `P` of the Hodge structure of weight
`-1` on the period lattice of `A`, the abelian scheme `A` is Hodge generic exactly when it has
positive relative dimension and `P` is Hodge generic. -/
theorem isHodgeGeneric_iff_homological (hℚ : IsBaseChange ℚ ιℚ) {hℂ : IsBaseChange ℂ ιℂ}
    (P : Polarization hℂ (A.homologicalHodgeStructure hℂ)) :
    A.IsHodgeGeneric ↔ 0 < A.relativeDimension (IsLocalRing.closedPoint ℂ) ∧
      P.IsHodgeGeneric hℚ := by
  obtain ⟨P'⟩ := isPolarizable_iff_nonempty.1 P.isPolarizable.dual
  rw [← P.isHodgeGeneric_dual_iff P' hℚ]
  have key (D : HodgeStructure (isBaseChange_dualLatticeMap hℂ) 1)
      (hD : D = A.cohomologicalHodgeStructure hℂ) (Q : Polarization _ D) :
      A.IsHodgeGeneric ↔ 0 < A.relativeDimension (IsLocalRing.closedPoint ℂ) ∧
        Q.IsHodgeGeneric (isBaseChange_dualLatticeMap hℚ) := by
    subst hD
    exact isHodgeGeneric_iff hℚ Q
  -- The weight of the dual, `-(-1)`, is `1` by evaluation.
  exact key _ (A.cohomologicalHodgeStructure_eq_dual hℂ).symm P'

/-- **Hodge genericity does not depend on the uniformisation**: for any uniformisation `e` of `A` by
a finite-dimensional space `V` and any polarization `P` of its weight-one Hodge structure, `A` is
Hodge generic exactly when `V` is nonzero and `P` is Hodge generic. -/
theorem isHodgeGeneric_iff_of_isUniformization {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)}
    (h : IsUniformization e) {Lℚ Lℂ : Type*} [AddCommGroup Lℚ] [Module ℚ Lℚ] [AddCommGroup Lℂ]
    [Module ℂ Lℂ] {jℚ : e.ker.toIntSubmodule →ₗ[ℤ] Lℚ} {jℂ : e.ker.toIntSubmodule →ₗ[ℤ] Lℂ}
    (hjℚ : IsBaseChange ℚ jℚ) {hjℂ : IsBaseChange ℂ jℂ}
    (P : haveI := h.free_toIntSubmodule_ker
      haveI := h.finite_toIntSubmodule_ker
      Polarization (isBaseChange_dualLatticeMap hjℂ) (h.cohomologicalHodgeStructure hjℂ)) :
    haveI := h.free_toIntSubmodule_ker
    haveI := h.finite_toIntSubmodule_ker
    A.IsHodgeGeneric ↔ 0 < finrank ℂ V ∧ P.IsHodgeGeneric (isBaseChange_dualLatticeMap hjℚ) := by
  have := h.free_toIntSubmodule_ker
  have := h.finite_toIntSubmodule_ker
  have hℚ := TensorProduct.isBaseChange ℤ A.periodLattice ℚ
  have hℂ := TensorProduct.isBaseChange ℤ A.periodLattice ℂ
  -- The comparison morphisms are inverse to each other.
  have h₁ := congrArg HodgeStructure.Hom.toIntLinearMap
    (cohomologicalHodgeComparisonInv_comp_cohomologicalHodgeComparison h hℂ hjℂ)
  have h₂ := congrArg HodgeStructure.Hom.toIntLinearMap
    (cohomologicalHodgeComparison_comp_cohomologicalHodgeComparisonInv h hℂ hjℂ)
  rw [HodgeStructure.Hom.comp_toIntLinearMap, HodgeStructure.Hom.id_toIntLinearMap] at h₁ h₂
  obtain ⟨P₀⟩ := isPolarizable_iff_nonempty.1 <| P.isPolarizable.of_injective
    (cohomologicalHodgeComparison h hℂ hjℂ)
      (Function.LeftInverse.injective (LinearMap.congr_fun h₁))
  rw [isHodgeGeneric_iff hℚ P₀, h.finrank_eq A.isUniformization_uniformization |>.symm,
    finrank_fin_fun]
  refine and_congr_right fun _ ↦ Polarization.isHodgeGeneric_iff_of_comp_eq_zsmul P₀ P _ _
    (cohomologicalHodgeComparison h hℂ hjℂ)
    (cohomologicalHodgeComparisonInv h hℂ hjℂ).toIntLinearMap one_ne_zero ?_ ?_
  · rw [h₁, one_smul]
  · rw [h₂, one_smul]

/-! ### Isogenies -/

/-- One direction of `isHodgeGeneric_iff_of_isIsogeny`, for a homomorphism invertible up to a
nonzero integer on the period lattices. -/
private theorem IsHodgeGeneric.of_comp_eq_zsmul (h : A.IsHodgeGeneric) (f : A ⟶ B) (g : B ⟶ A)
    {m : ℤ} (hm : m ≠ 0) (hgf : periodLatticeMap g ∘ₗ periodLatticeMap f = m • LinearMap.id)
    (hfg : periodLatticeMap f ∘ₗ periodLatticeMap g = m • LinearMap.id) : B.IsHodgeGeneric := by
  obtain ⟨hpos, P, hP⟩ := h
  obtain ⟨P'⟩ := isPolarizable_iff_nonempty.1 <| isPolarizable_of_comp_eq_zsmul
    (hℂ' := TensorProduct.isBaseChange ℤ B.periodLattice ℂ) P.isPolarizable f _ hm hfg
  refine ⟨?_, P', (polarization_isHodgeGeneric_iff _ _ P P' f _ hm hgf hfg).2 hP⟩
  -- The map of period lattices is injective, so the rank of the lattice of `A` is at most that of
  -- `B`.
  have hinj : Function.Injective (periodLatticeMap f) := fun x y hxy ↦ by
    have h := congrArg (periodLatticeMap g) hxy
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, hgf] at h
    exact smul_right_injective _ hm h
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_periodLattice, finrank_periodLattice] at hle
  omega

/-- **Hodge genericity is invariant under isogenies** of complex abelian schemes. -/
theorem isHodgeGeneric_iff_of_isIsogeny {f : A ⟶ B} (hf : IsIsogeny f) :
    A.IsHodgeGeneric ↔ B.IsHodgeGeneric :=
  let ⟨g, _, hm, hgf, hfg⟩ := hf.exists_periodLatticeMap_comp_eq_zsmul
  ⟨fun h ↦ h.of_comp_eq_zsmul f g hm hgf hfg, fun h ↦ h.of_comp_eq_zsmul g f hm hfg hgf⟩

/-- **Hodge genericity is invariant under isomorphisms** of complex abelian schemes. -/
theorem isHodgeGeneric_iff_of_iso (i : A ≅ B) : A.IsHodgeGeneric ↔ B.IsHodgeGeneric :=
  isHodgeGeneric_iff_of_isIsogeny (isIsogeny_of_isIso i.hom)

/-! ### Endomorphisms and products -/

/-- **A Hodge-generic abelian scheme has only the integers as endomorphisms**: every endomorphism is
multiplication by an integer. -/
theorem IsHodgeGeneric.exists_toOverHom_eq_mulBy (h : A.IsHodgeGeneric) (f : A ⟶ A) :
    ∃ m : ℤ, toOverHom f = A.mulBy m := by
  obtain ⟨-, P, hP⟩ := h
  obtain ⟨m, hm⟩ := hP.exists_toIntLinearMap_eq_zsmul (cohomologicalHodgeMap _ _ f)
  rw [cohomologicalHodgeMap_toIntLinearMap] at hm
  refine ⟨m, ?_⟩
  have hf : f = (homEquivIsMonHom A A).symm ⟨A.mulBy m, inferInstance⟩ := by
    refine periodLatticeMap_injective ((Module.dualMap_dualMap_eq_iff ℤ _).1 (congrArg _ ?_))
    rw [hm, periodLatticeMap_mulBy]
    ext φ x
    simp
  rw [hf, toOverHom_homEquivIsMonHom_symm_apply]

/-- **A product of two complex abelian schemes of positive relative dimension is not Hodge
generic.** -/
theorem not_isHodgeGeneric_prod (hA : 0 < A.relativeDimension (IsLocalRing.closedPoint ℂ))
    (hB : 0 < B.relativeDimension (IsLocalRing.closedPoint ℂ)) : ¬ (A.prod B).IsHodgeGeneric := by
  intro h
  -- The projection onto `A`, followed by an inclusion of `A`, is an idempotent endomorphism.
  let z : A ⟶ B := (homEquivIsMonHom A B).symm ⟨toUnit _ ≫ η, inferInstance⟩
  let s : A ⟶ A.prod B := prod.lift (𝟙 A) z
  have hs : periodLatticeMap (prod.fst A B) ∘ₗ periodLatticeMap s = LinearMap.id := by
    rw [← periodLatticeMap_comp, prod.lift_fst, periodLatticeMap_id]
  obtain ⟨m, hm⟩ := h.exists_toOverHom_eq_mulBy (prod.fst A B ≫ s)
  have hm' : periodLatticeMap s ∘ₗ periodLatticeMap (prod.fst A B) = m • LinearMap.id := by
    rw [← periodLatticeMap_comp, ← (A.prod B).periodLatticeMap_mulBy m]
    exact congrArg _ (toOverHom_injective
      (hm.trans (toOverHom_homEquivIsMonHom_symm_apply
        ⟨(A.prod B).mulBy m, inferInstance⟩).symm))
  have hrank : finrank ℤ (A.prod B).periodLattice =
      finrank ℤ A.periodLattice + finrank ℤ B.periodLattice := by
    rw [finrank_periodLattice, finrank_periodLattice, finrank_periodLattice, ← mul_add]
    exact congrArg (2 * ·) (relativeDimension_prod A B (IsLocalRing.closedPoint ℂ))
  have hpos : 0 < finrank ℤ A.periodLattice := by rw [finrank_periodLattice]; omega
  have hpos' : 0 < finrank ℤ B.periodLattice := by rw [finrank_periodLattice]; omega
  rcases eq_or_ne m 0 with rfl | hm0
  · -- The endomorphism is zero, so the identity of the lattice of `A` is.
    have : Nontrivial A.periodLattice := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨x, hx⟩ := exists_ne (0 : A.periodLattice)
    have h₁ (y) : periodLatticeMap (prod.fst A B) (periodLatticeMap s y) = y :=
      LinearMap.congr_fun hs y
    have h₂ := LinearMap.congr_fun hm' (periodLatticeMap s x)
    rw [LinearMap.comp_apply, h₁, zero_smul, LinearMap.zero_apply] at h₂
    exact hx (by rw [← h₁ x, h₂, map_zero])
  · -- The projection is injective on lattices, against the ranks.
    have hinj : Function.Injective (periodLatticeMap (prod.fst A B)) := fun x y hxy ↦ by
      have h := congrArg (periodLatticeMap s) hxy
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, hm'] at h
      exact smul_right_injective _ hm0 h
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega

/-! ### Elliptic curves -/

/-- **Hodge-generic elliptic curves.** Let `e : ℂ → A(ℂ)` be a uniformisation of `A` by `ℂ`, and
`b` a basis of its kernel, with periods `ω₁ = b 0` and `ω₂ = b 1`. Then `A` is Hodge generic exactly
when `ω₂ / ω₁` satisfies no rational quadratic equation. For `ω₂ / ω₁ = i` this fails, and it holds
when `ω₂ / ω₁` is transcendental. -/
theorem isHodgeGeneric_iff_of_basis {e : ℂ →+ Additive (Points (R := ℂ) A.toOver.hom)}
    (h : IsUniformization e) (b : Basis (Fin 2) ℤ e.ker.toIntSubmodule) :
    A.IsHodgeGeneric ↔
      ∀ c d f : ℚ, (c : ℂ) * ((b 1 : ℂ) / b 0) ^ 2 + d * ((b 1 : ℂ) / b 0) + f = 0 → c = 0 := by
  have := h.free_toIntSubmodule_ker
  have := h.finite_toIntSubmodule_ker
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  have hjℚ := TensorProduct.isBaseChange ℤ e.ker.toIntSubmodule ℚ
  have hjℂ := TensorProduct.isBaseChange ℤ e.ker.toIntSubmodule ℂ
  obtain ⟨P⟩ : Nonempty (Polarization _ (h.cohomologicalHodgeStructure hjℂ)) := by
    rw [← isPolarizable_iff_nonempty, h.cohomologicalHodgeStructure_def,
      h.almostComplexStructure_def]
    exact ComplexTorus.isPolarizable_cohomological _ (finrank_self ℂ).le hjℂ
  have hb : (b 0 : ℂ) ≠ 0 := fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
  -- Rescale the lattice so that its first period is `1`.
  let Φ : Realification e.ker.toIntSubmodule ≃ₗ[ℝ] ℂ :=
    (ZLattice.baseChangeEquiv ℝ e.ker.toIntSubmodule).trans
      ((LinearEquiv.smulOfNeZero ℂ ℂ (b 0 : ℂ)⁻¹ (inv_ne_zero hb)).restrictScalars ℝ)
  have hΦ (x) : Φ x = (b 0 : ℂ)⁻¹ * ZLattice.baseChangeEquiv ℝ e.ker.toIntSubmodule x := rfl
  rw [isHodgeGeneric_iff_of_isUniformization h hjℚ P, finrank_self, and_iff_right one_pos]
  have key (D : HodgeStructure (isBaseChange_dualLatticeMap hjℂ) 1)
      (hD : D = AlmostComplexStructure.RiemannForm.cohomological h.almostComplexStructure hjℂ)
      (Q : Polarization _ D) : Q.IsHodgeGeneric (isBaseChange_dualLatticeMap hjℚ) ↔
        ∀ c d f : ℚ, (c : ℂ) * ((b 1 : ℂ) / b 0) ^ 2 + d * ((b 1 : ℂ) / b 0) + f = 0 → c = 0 := by
    subst hD
    refine AlmostComplexStructure.RiemannForm.isHodgeGeneric_cohomological_iff hjℚ Q (Φ := Φ)
      (fun x ↦ ?_) b ?_ ?_
    · rw [hΦ, hΦ, IsUniformization.almostComplexStructure_def,
        ComplexTorus.baseChangeEquiv_almostComplexStructure, smul_eq_mul]
      ring
    · rw [hΦ, ZLattice.baseChangeEquiv_tmul, one_smul, inv_mul_cancel₀ hb]
    · rw [hΦ, ZLattice.baseChangeEquiv_tmul, one_smul, inv_mul_eq_div]
  exact key _ (h.cohomologicalHodgeStructure_def hjℂ) P

end TauCeti.AlgebraicGeometry.AbelianScheme
