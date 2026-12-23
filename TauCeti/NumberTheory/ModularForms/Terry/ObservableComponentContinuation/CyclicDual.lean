/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining.CyclicDual
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Cyclic dual spaces detected by a vector-valued function

This file contains the algebraic part of observable-component continuation.  It deliberately
does not mention paths or coverings: those enter only when the range below is identified with
the span of continued germs.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), arXiv:2109.09040v4, §7.3, pp. 52–53 (preprint).

The six-coset construction before Theorem 7.3.3 lists all component translates.
The quotient here detects the orbit of one covector and removes its global vanishing relations.
-/

public section

namespace TauCeti.ObservableComponentContinuation

open Representation

variable {k G X V : Type*} [CommRing k] [Group G] [MulAction G X]
  [AddCommGroup V] [Module k V]

/-- Evaluation of a dual vector on a vector-valued function. -/
def componentMap (F : X → V) : Module.Dual k V →ₗ[k] X → k where
  toFun a x := a (F x)
  map_add' a b := by
    ext x
    simp
  map_smul' c a := by
    ext x
    simp

@[simp]
theorem componentMap_apply (F : X → V) (a : Module.Dual k V) (x : X) :
    componentMap F a x = a (F x) := (rfl)

section Product

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Taking an observable component commutes with a product of vector-valued functions.  The
result is a sum, so the detected branch spaces need not have additive dimensions. -/
@[simp]
theorem componentMap_prod (F : X → V) (H : X → W)
    (a : Module.Dual k V) (b : Module.Dual k W) :
    componentMap (fun x ↦ (F x, H x)) ((a.coprod b)) = componentMap F a + componentMap H b := by
  ext x
  simp [componentMap_apply]

/-- An arbitrary component of a product-valued function is the sum of its two coordinate
components.  This identity does not imply that the dimensions of their cyclic spans add. -/
theorem componentMap_prod_decompose (F : X → V) (H : X → W)
    (a : Module.Dual k (V × W)) :
    componentMap (fun x ↦ (F x, H x)) a =
      componentMap F (a ∘ₗ LinearMap.inl _ _ _) +
        componentMap H (a ∘ₗ LinearMap.inr _ _ _) := by
  calc
    componentMap (fun x ↦ (F x, H x)) a =
        componentMap (fun x ↦ (F x, H x))
          ((a ∘ₗ LinearMap.inl _ _ _).coprod (a ∘ₗ LinearMap.inr _ _ _)) := by
      rw [LinearMap.coprod_comp_inl_inr]
    _ = componentMap F ((a ∘ₗ LinearMap.inl _ _ _)) + componentMap H ((a ∘ₗ LinearMap.inr _ _ _)) :=
      componentMap_prod F H ((a ∘ₗ LinearMap.inl _ _ _)) ((a ∘ₗ LinearMap.inr _ _ _))

omit [MulAction G X] in
/-- Along each group element, the observable of a product is the synchronized sum of the two
coordinate observables.  The same group element acts in both terms. -/
theorem componentMap_prod_dual_orbit (rho : Representation k G V)
    (sigma : Representation k G W) (F : X → V) (H : X → W)
    (a : Module.Dual k V) (b : Module.Dual k W) (g : G) :
    componentMap (fun x ↦ (F x, H x)) ((rho.prod sigma).dual g ((a.coprod b))) =
      componentMap F (rho.dual g a) + componentMap H (sigma.dual g b) := by
  rw [Representation.dual_prod_apply_coprod, componentMap_prod]

end Product

section BasisChange

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Scalar observable components are unchanged by simultaneously transporting the vector-valued
function and its dual functional through a constant basis equivalence. -/
@[simp]
theorem componentMap_transport (e : V ≃ₗ[k] W) (F : X → V) (a : Module.Dual k V) :
    componentMap (fun x ↦ e (F x)) (e.symm.dualMap a) = componentMap F a := by
  ext x
  simp [componentMap_apply]

end BasisChange

/-- Dual vectors which vanish on the entire image of `F`. -/
def vanishingSubmodule (F : X → V) : Submodule k (Module.Dual k V) :=
  (Submodule.span k (Set.range F)).dualAnnihilator

/-- A dual vector annihilates the span of the image exactly when it vanishes on every value. -/
@[simp]
theorem mem_vanishingSubmodule_iff {F : X → V} {a : Module.Dual k V} :
    a ∈ vanishingSubmodule F ↔ ∀ x, a (F x) = 0 := by
  -- Apply the span lemma to the underlying set of the annihilator.
  change a ∈ ((Submodule.span k (Set.range F)).dualAnnihilator : Set _) ↔ _
  rw [Submodule.coe_dualAnnihilator_span]
  simp only [Set.mem_ofPred_eq, Set.range_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]

section BasisChangeVanishing

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Constant basis transport carries the global annihilator of a vector-valued function onto
the global annihilator of the transported function. -/
theorem map_vanishingSubmodule_transport (e : V ≃ₗ[k] W) (F : X → V) :
    Submodule.map e.symm.dualMap.toLinearMap (vanishingSubmodule F) =
      vanishingSubmodule (fun x ↦ e (F x)) := by
  ext a
  rw [Submodule.mem_map_equiv, ← LinearEquiv.dualMap_symm, LinearEquiv.symm_symm]
  simp [mem_vanishingSubmodule_iff]

end BasisChangeVanishing


/-- Equivariance of `F` makes its global annihilator stable under the contragredient action. -/
theorem dual_smul_mem_vanishingSubmodule (rho : Representation k G V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) {a : Module.Dual k V}
    (ha : a ∈ vanishingSubmodule F) (g : G) :
    rho.dual g a ∈ vanishingSubmodule F := by
  rw [mem_vanishingSubmodule_iff] at ha ⊢
  intro x
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, ← hF g⁻¹ x]
  exact ha (g⁻¹ • x)

/-- Evaluation restricted to the cyclic dual space generated by `ell`. -/
noncomputable def cyclicComponentMap (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule →ₗ[k] X → k :=
  (componentMap F).domRestrict ((rho.dual.cyclicSubrepresentation ell)).toSubmodule

omit [MulAction G X] in
/-- Evaluation on the cyclic span is ordinary evaluation of the underlying functional. -/
@[simp]
theorem cyclicComponentMap_apply (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) (x : X) :
    cyclicComponentMap rho ell F a x = (a : Module.Dual k V) (F x) :=
  (rfl)

/-- The relations in the cyclic space are precisely its vectors which annihilate `F`. -/
noncomputable def cyclicVanishing (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) : Submodule k ((rho.dual.cyclicSubrepresentation ell)).toSubmodule :=
  (vanishingSubmodule F).comap ((rho.dual.cyclicSubrepresentation ell)).toSubmodule.subtype

omit [MulAction G X] in
/-- A cyclic functional lies in the denominator exactly when it annihilates the image. -/
@[simp]
theorem mem_cyclicVanishing_iff (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    a ∈ cyclicVanishing rho ell F ↔ (a : Module.Dual k V) ∈ vanishingSubmodule F :=
  Iff.rfl

section CyclicVanishingTransport

variable {W : Type*} [AddCommGroup W] [Module k W]

omit [MulAction G X] in
/-- The numerator and denominator membership conditions for the observable cyclic quotient are
simultaneously invariant under a constant basis change. -/
theorem dualMap_mem_cyclic_and_vanishing_transport_iff (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V)
    (a : Module.Dual k V) :
    (e.symm.dualMap a ∈ (((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell)) ∧
      e.symm.dualMap a ∈ vanishingSubmodule (fun x ↦ e (F x))) ↔
      (a ∈ (rho.dual.cyclicSubrepresentation ell) ∧ a ∈ vanishingSubmodule F) := by
  rw [dualMap_mem_cyclicSubrepresentation_iff]
  simp [mem_vanishingSubmodule_iff]

end CyclicVanishingTransport

-- Elaborate the native constructor before checking against the observable quotient type.
local macro "observableClass " rho:term:max ell:term:max F:term:max a:term:max : term =>
  `(by
    let value := Submodule.Quotient.mk (p := cyclicVanishing $rho $ell $F) $a
    exact value)

section BasisChangeQuotient

variable {W : Type*} [AddCommGroup W] [Module k W]

omit [MulAction G X] in
/-- Constant basis transport maps the denominator of the observable cyclic quotient exactly onto
the transported denominator. -/
theorem map_cyclicVanishing_transport (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V) :
    Submodule.map (Representation.cyclicSubrepresentationDualTransportEquiv e rho ell).toLinearMap
      (cyclicVanishing rho ell F) =
      cyclicVanishing ((rho.transport e)) (e.symm.dualMap ell)
        (fun x ↦ e (F x)) := by
  let equiv := Representation.cyclicSubrepresentationDualTransportEquiv e rho ell
  have hmem (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
      equiv a ∈ cyclicVanishing (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x)) ↔
        a ∈ cyclicVanishing rho ell F := by
    simp [equiv, mem_cyclicVanishing_iff, mem_vanishingSubmodule_iff]
  ext b
  rw [← Representation.Equiv.toLinearEquiv_toLinearMap, Submodule.mem_map_equiv]
  have hb := hmem (equiv.symm b)
  rw [Representation.Equiv.apply_symm_apply] at hb
  simpa only [Representation.Equiv.coe_symm] using hb.symm

end BasisChangeQuotient

/-- For an equivariant vector-valued function, the relations inside the cyclic dual form a
subrepresentation.  This is the monodromy-stable denominator in the actual branch quotient. -/
noncomputable def cyclicVanishingSubrepresentation
    (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) (hF : ∀ g x, F (g • x) = rho g (F x)) :
    Subrepresentation ((rho.dual.cyclicSubrepresentation ell)).toRepresentation where
  toSubmodule := cyclicVanishing rho ell F
  apply_mem_toSubmodule g a ha := by
    -- The cyclic action is the dual action restricted to the cyclic submodule.
    change rho.dual g (a : Module.Dual k V) ∈ vanishingSubmodule F
    exact dual_smul_mem_vanishingSubmodule rho F hF ha g

/-- The stable denominator has the cyclic vanishing submodule as its underlying submodule. -/
@[simp]
theorem toSubmodule_cyclicVanishingSubrepresentation (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V) (hF : ∀ g x, F (g • x) = rho g (F x)) :
    (cyclicVanishingSubrepresentation rho ell F hF).toSubmodule = cyclicVanishing rho ell F :=
  (rfl)

omit [MulAction G X] in
/-- The kernel of cyclic component evaluation is the cyclic part of the global annihilator. -/
theorem ker_cyclicComponentMap (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V) :
    LinearMap.ker (cyclicComponentMap rho ell F) = cyclicVanishing rho ell F := by
  ext a
  simp [cyclicComponentMap, cyclicVanishing, mem_vanishingSubmodule_iff,
    LinearMap.mem_ker, funext_iff]

/-- The concrete space of scalar component functions detected by the cyclic dual. -/
noncomputable def cyclicComponentRange (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) : Submodule k (X → k) :=
  LinearMap.range (cyclicComponentMap rho ell F)

omit [MulAction G X] in
/-- A cyclic component belongs to the range of the cyclic component map. -/
theorem cyclicComponentMap_mem_range (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    cyclicComponentMap rho ell F a ∈ cyclicComponentRange rho ell F :=
  LinearMap.mem_range_self _ _

omit [MulAction G X] in
/-- The cyclic component range is the span of the scalar components in the dual orbit. -/
theorem cyclicComponentRange_eq_span_dual_orbit (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V) :
    cyclicComponentRange rho ell F =
      Submodule.span k (Set.range fun g ↦ componentMap F (rho.dual g ell)) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact rho.dual.mem_of_mem_cyclicSubrepresentation
      (p := (Submodule.span k (Set.range fun g ↦ componentMap F (rho.dual g ell))).comap
        (componentMap F))
      (fun g ↦ Submodule.subset_span ⟨g, rfl⟩) a.property
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    let cyclic := rho.dual.cyclicSubrepresentation ell
    exact ⟨⟨rho.dual g ell, cyclic.apply_mem_toSubmodule g
      (rho.dual.mem_cyclicSubrepresentation_self ell)⟩, rfl⟩

section ProductComponentRange

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- The synchronized orbit of sums detected from a product representation.  This is generally
smaller than allowing independent group elements in the two coordinates. -/
def productComponentOrbit (rho : Representation k G V) (sigma : Representation k G W)
    (F : X → V) (H : X → W) (a : Module.Dual k V) (b : Module.Dual k W) :
    Set (X → k) :=
  Set.range fun g ↦ componentMap F (rho.dual g a) + componentMap H (sigma.dual g b)

omit [MulAction G X] in
/-- The component range of a product is exactly the span of synchronized orbit sums.  In
particular, this theorem makes no claim that the two coordinate branch ranks add. -/
theorem cyclicComponentRange_prod_eq_span_synchronized
    (rho : Representation k G V) (sigma : Representation k G W)
    (F : X → V) (H : X → W) (a : Module.Dual k V) (b : Module.Dual k W) :
    cyclicComponentRange (rho.prod sigma) ((a.coprod b)) (fun x ↦ (F x, H x)) =
      Submodule.span k (productComponentOrbit rho sigma F H a b) := by
  rw [cyclicComponentRange_eq_span_dual_orbit, productComponentOrbit]
  exact congrArg (fun f : G → X → k ↦ Submodule.span k (Set.range f))
    (funext (componentMap_prod_dual_orbit rho sigma F H a b))

end ProductComponentRange

/-- If `F` is equivariant, the cyclic component range is zero exactly when the original
component function `ell ∘ F` is zero. -/
theorem cyclicComponentRange_eq_bot_iff (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) :
    cyclicComponentRange rho ell F = ⊥ ↔ componentMap F ell = 0 := by
  constructor
  · intro hrange
    have hmem : cyclicComponentMap rho ell F
        ⟨ell, (rho.dual.mem_cyclicSubrepresentation_self ell)⟩ ∈ cyclicComponentRange rho ell F :=
      ⟨_, rfl⟩
    rw [hrange, Submodule.mem_bot] at hmem
    exact hmem
  · intro hell
    rw [cyclicComponentRange, LinearMap.range_eq_bot]
    ext a x
    rw [LinearMap.zero_apply, Pi.zero_apply]
    have hellmem : ell ∈ vanishingSubmodule F := by
      rw [mem_vanishingSubmodule_iff]
      exact fun x ↦ congrFun hell x
    have ha : (a : Module.Dual k V) ∈ vanishingSubmodule F := by
      exact rho.dual.mem_of_mem_cyclicSubrepresentation
        (fun g ↦ dual_smul_mem_vanishingSubmodule rho F hF hellmem g) a.property
    rw [mem_vanishingSubmodule_iff] at ha
    exact ha x

/-- The cyclic dual space modulo its functionals vanishing on the image of `F`. -/
abbrev ObservableQuotient (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V) :=
  @HasQuotient.Quotient _ _ (Submodule.hasQuotient (R := k)
    (M := ↥(rho.dual.cyclicSubrepresentation ell).toSubmodule)) (cyclicVanishing rho ell F)

section BasisChangeQuotient

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Constant basis change induces an explicit linear equivalence of the observable cyclic
quotients, with both numerator and global-relation denominator transported. -/
private noncomputable def cyclicQuotientLinearEquiv (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V) :
    ObservableQuotient rho ell F ≃ₗ[k]
      ObservableQuotient (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x)) :=
  Submodule.Quotient.equiv _ _
    (Representation.cyclicSubrepresentationDualTransportEquiv e rho ell).toLinearEquiv
    (map_cyclicVanishing_transport e rho ell F)

omit [MulAction G X] in
@[simp]
private theorem cyclicQuotientLinearEquiv_mk
    (e : V ≃ₗ[k] W) (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V)
    (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    cyclicQuotientLinearEquiv e rho ell F (observableClass rho ell F a) =
      (observableClass (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x))
        (Representation.cyclicSubrepresentationDualTransportEquiv e rho ell a)) :=
  (rfl)

end BasisChangeQuotient

-- This elaboration boundary lets the native quotient infer its module structure before the
-- cyclic submodule carrier is substituted.
private def quotientRepresentation {R H M : Type*} [CommRing R] [Group H]
    [AddCommGroup M] [Module R M] (r : Representation R H M) (p : Submodule R M)
    (hp : ∀ g, p ≤ p.comap (r g)) : Representation R H (M ⧸ p) :=
  r.quotient p hp

/-- The representation carried by the actual observable branches: the cyclic dual generated by
`ell`, modulo precisely those cyclic functionals which vanish on `F`.  Its dimension can be
strictly smaller than the dimension of the ambient representation. -/
noncomputable def observableQuotientRepresentation
    (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) (hF : ∀ g x, F (g • x) = rho g (F x)) :
    Representation k G (ObservableQuotient rho ell F) := by
  let D : Submodule k (Module.Dual k V) := (rho.dual.cyclicSubrepresentation ell).toSubmodule
  let r : Representation k G D := (rho.dual.cyclicSubrepresentation ell).toRepresentation
  let p : Submodule k D := cyclicVanishing rho ell F
  have hp : ∀ g, p ≤ p.comap (r g) := by
    intro g a ha
    -- Express the comap condition as stability of the denominator.
    change a ∈ cyclicVanishing rho ell F at ha
    change r g a ∈ cyclicVanishing rho ell F
    rw [← toSubmodule_cyclicVanishingSubrepresentation rho ell F hF] at ha ⊢
    exact (cyclicVanishingSubrepresentation rho ell F hF).apply_mem_toSubmodule g ha
  -- Fix the carrier and its module instances before applying the quotient construction.
  let instAdd : AddCommGroup ↥D := inferInstance
  let instMod : Module k ↥D := inferInstance
  let action := @quotientRepresentation k G ↥D ‹CommRing k› ‹Group G› instAdd instMod r p hp
  exact action

/-- The quotient action sends the class of a cyclic functional to the class of its translate. -/
@[simp]
theorem observableQuotientRepresentation_apply_mk
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    (g : G) (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    observableQuotientRepresentation rho ell F hF g (observableClass rho ell F a) =
      (observableClass rho ell F ((rho.dual.cyclicSubrepresentation ell).toRepresentation g a)) :=
  (rfl)

section ContinuousObservableQuotient

variable {H Y : Type*} [Group H] [MulAction H Y]

/-- A chosen coordinate basis for the actual observable quotient.  Its index type has exactly
the detected branch rank, including rank zero. -/
noncomputable def observableQuotientFinBasis
    {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (rho : Representation K H V) (ell : Module.Dual K V) (F : Y → V)
    [FiniteDimensional K (ObservableQuotient rho ell F)] :=
  Module.finBasis K
    (ObservableQuotient rho ell F)

/-- The actual observable quotient representation in the standard coordinate fibre of its own
detected rank.  This is a basis transport of the quotient action, not the ambient action. -/
noncomputable def observableQuotientCoordinateRepresentation
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (rho : Representation K H V) (ell : Module.Dual K V)
    (F : Y → V)
    [FiniteDimensional K (ObservableQuotient rho ell F)]
    (hF : ∀ g y, F (g • y) = rho g (F y)) :=
  (observableQuotientRepresentation rho ell F hF).transport
    (observableQuotientFinBasis rho ell F).equivFun

theorem observableQuotientCoordinateRepresentation_apply
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (rho : Representation K H V) (ell : Module.Dual K V)
    (F : Y → V)
    [FiniteDimensional K (ObservableQuotient rho ell F)]
    (hF : ∀ g y, F (g • y) = rho g (F y))
    (g : H)
    (q : ObservableQuotient rho ell F) :
    observableQuotientCoordinateRepresentation rho ell F hF g
        ((observableQuotientFinBasis rho ell F).equivFun q) =
      (observableQuotientFinBasis rho ell F).equivFun
        (observableQuotientRepresentation rho ell F hF g q) := by
  simp [observableQuotientCoordinateRepresentation]

/-- The cyclic dual action maps equivariantly to the coordinate action by passing through the
quotient by the global vanishing relations. -/
noncomputable def cyclicDualToObservableCoordinates
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (rho : Representation K H W) (ell : Module.Dual K W) (F : Y → W)
    [FiniteDimensional K (ObservableQuotient rho ell F)]
    (hF : ∀ g y, F (g • y) = rho g (F y)) :
    Representation.IntertwiningMap (rho.dual.cyclicSubrepresentation ell).toRepresentation
      (observableQuotientCoordinateRepresentation rho ell F hF) where
  toLinearMap := by
    let D : Submodule K (Module.Dual K W) := (rho.dual.cyclicSubrepresentation ell).toSubmodule
    let p : Submodule K D := cyclicVanishing rho ell F
    let q := @Submodule.mkQ K ↥D ‹Field K›.toRing inferInstance inferInstance p
    exact (observableQuotientFinBasis rho ell F).equivFun.toLinearMap.comp q
  isIntertwining' g := by
    ext a : 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply,
      observableQuotientCoordinateRepresentation_apply, observableQuotientRepresentation_apply_mk]

/-- A cyclic functional maps to the coordinates of its observable quotient class. -/
@[simp]
theorem cyclicDualToObservableCoordinates_apply
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (rho : Representation K H W) (ell : Module.Dual K W) (F : Y → W)
    [FiniteDimensional K (ObservableQuotient rho ell F)]
    (hF : ∀ g y, F (g • y) = rho g (F y))
    (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    cyclicDualToObservableCoordinates rho ell F hF a =
      (observableQuotientFinBasis rho ell F).equivFun
        (observableClass rho ell F a) :=
  (rfl)

/-- The kernel of the map to observable coordinates consists of the global vanishing relations. -/
theorem ker_cyclicDualToObservableCoordinates
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (rho : Representation K H W) (ell : Module.Dual K W) (F : Y → W)
    [FiniteDimensional K (ObservableQuotient rho ell F)]
    (hF : ∀ g y, F (g • y) = rho g (F y)) :
    LinearMap.ker (cyclicDualToObservableCoordinates rho ell F hF).toLinearMap =
      cyclicVanishing rho ell F := by
  ext a
  simp [LinearMap.mem_ker, Representation.IntertwiningMap.toLinearMap_apply]

end ContinuousObservableQuotient

/-- Constant basis transport intertwines the actions on the observable quotients. -/
noncomputable def cyclicQuotientTransportEquiv
    {W : Type*} [AddCommGroup W] [Module k W]
    (e : V ≃ₗ[k] W) (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) :
    (observableQuotientRepresentation rho ell F hF).Equiv
      (observableQuotientRepresentation (rho.transport e) (e.symm.dualMap ell)
        (fun x ↦ e (F x)) (Representation.transport_apply_equivariant e rho F hF)) :=
  .mk (cyclicQuotientLinearEquiv e rho ell F) fun g ↦ by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      let transport := Representation.cyclicSubrepresentationDualTransportEquiv e rho ell
      let mk (b : ((rho.transport e).dual.cyclicSubrepresentation
          (e.symm.dualMap ell)).toSubmodule) :
          ObservableQuotient (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x)) :=
        observableClass (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x)) b
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.Quotient.quot_mk_eq_mk, observableQuotientRepresentation_apply_mk,
        cyclicQuotientLinearEquiv_mk, Representation.Equiv.coe_toIntertwiningMap, mk, transport]
        using congrArg mk (Representation.IntertwiningMap.isIntertwining _ _
          transport.toIntertwiningMap g a)

/-- The induced quotient transport acts on classes by the cyclic dual transport. -/
@[simp]
theorem cyclicQuotientTransportEquiv_apply
    {W : Type*} [AddCommGroup W] [Module k W]
    (e : V ≃ₗ[k] W) (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    cyclicQuotientTransportEquiv e rho ell F hF (observableClass rho ell F a) =
      (observableClass (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x))
        (Representation.cyclicSubrepresentationDualTransportEquiv e rho ell a)) :=
  (rfl)

section ObservableCoordinateBasisChange

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Finite dimension transports through the intrinsic observable quotient equivalence. -/
local instance finiteDimensional_transportObservableQuotient
    (e : V ≃ₗ[K] W) (rho : Representation K G V)
    (ell : Module.Dual K V) (F : X → V)
    [FiniteDimensional K (ObservableQuotient rho ell F)] :
    FiniteDimensional K
      (ObservableQuotient (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x))) :=
  FiniteDimensional.of_injective
    (cyclicQuotientLinearEquiv e rho ell F).symm.toLinearMap
    (cyclicQuotientLinearEquiv e rho ell F).symm.injective

/-- Constant basis change conjugates the two coordinate actions through transport of quotient
classes. -/
noncomputable def observableCoordinateTransportEquiv
    (e : V ≃ₗ[K] W) (rho : Representation K G V)
    (ell : Module.Dual K V) (F : X → V)
    [FiniteDimensional K (ObservableQuotient rho ell F)]
    (hF : ∀ g x, F (g • x) = rho g (F x)) :
    (observableQuotientCoordinateRepresentation rho ell F hF).Equiv
      (observableQuotientCoordinateRepresentation (rho.transport e) (e.symm.dualMap ell)
        (fun x ↦ e (F x)) (Representation.transport_apply_equivariant e rho F hF)) :=
  let source := (observableQuotientRepresentation rho ell F hF).transportEquiv
    (observableQuotientFinBasis rho ell F).equivFun
  let target := (observableQuotientRepresentation (rho.transport e) (e.symm.dualMap ell)
    (fun x ↦ e (F x)) (Representation.transport_apply_equivariant e rho F hF)).transportEquiv
      (observableQuotientFinBasis (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x))).equivFun
  source.symm.trans ((cyclicQuotientTransportEquiv e rho ell F hF).trans target)

end ObservableCoordinateBasisChange

section ProductQuotient

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- The observable quotient of a product component is exactly its synchronized component span.
This is the precise direct-sum compatibility statement; it does not assert additivity of the two
coordinate branch ranks. -/
noncomputable def cyclicProductQuotientEquivSynchronizedRange
    (rho : Representation k G V) (sigma : Representation k G W)
    (F : X → V) (H : X → W) (a : Module.Dual k V) (b : Module.Dual k W) :
    ObservableQuotient (rho.prod sigma) (a.coprod b) (fun x ↦ (F x, H x)) ≃ₗ[k]
      Submodule.span k (productComponentOrbit rho sigma F H a b) :=
  let f := cyclicComponentMap (rho.prod sigma) (a.coprod b) (fun x ↦ (F x, H x))
  let eqKer : LinearMap.ker f = cyclicVanishing (rho.prod sigma) (a.coprod b)
      (fun x ↦ (F x, H x)) :=
    ker_cyclicComponentMap (rho.prod sigma) (a.coprod b) (fun x ↦ (F x, H x))
  let eqRange : LinearMap.range f = Submodule.span k (productComponentOrbit rho sigma F H a b) :=
    cyclicComponentRange_prod_eq_span_synchronized rho sigma F H a b
  (Submodule.quotEquivOfEq _ _ eqKer.symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ eqRange))

end ProductQuotient

omit [MulAction G X] in
/-- The detected component-function space has dimension at most the ambient representation. -/
theorem finrank_cyclicComponentRange_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (rho : Representation K G V)
    (ell : Module.Dual K V) (F : X → V) :
    Module.finrank K (cyclicComponentRange rho ell F) ≤ Module.finrank K V := by
  calc
    Module.finrank K (cyclicComponentRange rho ell F) ≤
        Module.finrank K ((rho.dual.cyclicSubrepresentation ell)).toSubmodule :=
      LinearMap.finrank_range_le (cyclicComponentMap rho ell F)
    _ ≤ Module.finrank K (Module.Dual K V) :=
      (rho.dual.cyclicSubrepresentation ell).toSubmodule.finrank_le
    _ = Module.finrank K V := Subspace.dual_finrank_eq

end TauCeti.ObservableComponentContinuation
