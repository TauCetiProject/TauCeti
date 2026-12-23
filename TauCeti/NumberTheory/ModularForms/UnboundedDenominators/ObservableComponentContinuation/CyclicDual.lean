/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining.CyclicDual
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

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

namespace TauCeti

variable {k X V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Evaluation of a dual vector on a vector-valued function. -/
def componentMap (F : X → V) : Module.Dual k V →ₗ[k] X → k :=
  LinearMap.funLeft k k F ∘ₗ LinearMap.ltoFun k V k k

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
  rw [vanishingSubmodule, ← SetLike.mem_coe, Submodule.coe_dualAnnihilator_span]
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


end TauCeti

namespace Representation

open TauCeti

variable {k G X V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

section Product

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Along each group element, the observable of a product is the synchronized sum of the two
coordinate observables.  The same group element acts in both terms. -/
theorem componentMap_prod_dual_orbit (rho : Representation k G V)
    (sigma : Representation k G W) (F : X → V) (H : X → W)
    (a : Module.Dual k V) (b : Module.Dual k W) (g : G) :
    componentMap (fun x ↦ (F x, H x)) ((rho.prod sigma).dual g ((a.coprod b))) =
      componentMap F (rho.dual g a) + componentMap H (sigma.dual g b) := by
  rw [Representation.dual_prod_apply_coprod, componentMap_prod]


end Product

variable [MulAction G X]

/-- Equivariance of `F` makes its global annihilator stable under the contragredient action. -/
theorem dual_apply_mem_vanishingSubmodule (rho : Representation k G V) (F : X → V)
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
    rw [mem_cyclicVanishing_iff, Subrepresentation.coe_toRepresentation_apply]
    rw [mem_cyclicVanishing_iff] at ha
    exact dual_apply_mem_vanishingSubmodule rho F hF ha g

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
/-- Membership in the cyclic component range is witnessed by a cyclic functional. -/
theorem mem_cyclicComponentRange_iff (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) {f : X → k} :
    f ∈ cyclicComponentRange rho ell F ↔ ∃ a, cyclicComponentMap rho ell F a = f :=
  LinearMap.mem_range

omit [MulAction G X] in
/-- The cyclic component range is the span of the scalar components in the dual orbit. -/
theorem cyclicComponentRange_eq_span_dual_orbit (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V) :
    cyclicComponentRange rho ell F =
      Submodule.span k (Set.range fun g ↦ componentMap F (rho.dual g ell)) := by
  rw [cyclicComponentRange, cyclicComponentMap, LinearMap.range_domRestrict,
    Representation.toSubmodule_cyclicSubrepresentation, Submodule.map_span, ← Set.range_comp']

section ProductComponentRange

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- The synchronized orbit of sums detected from a product representation.  This is generally
smaller than allowing independent group elements in the two coordinates. -/
def synchronizedDualOrbitComponentSet (rho : Representation k G V) (sigma : Representation k G W)
    (F : X → V) (H : X → W) (a : Module.Dual k V) (b : Module.Dual k W) :
    Set (X → k) :=
  Set.range fun g ↦ componentMap F (rho.dual g a) + componentMap H (sigma.dual g b)

omit [MulAction G X] in
/-- A synchronized component sum uses the same group element for both coordinates. -/
@[simp]
theorem mem_synchronizedDualOrbitComponentSet_iff
    (rho : Representation k G V) (sigma : Representation k G W)
    (F : X → V) (H : X → W) (a : Module.Dual k V) (b : Module.Dual k W)
    {f : X → k} :
    f ∈ synchronizedDualOrbitComponentSet rho sigma F H a b ↔
      ∃ g, componentMap F (rho.dual g a) + componentMap H (sigma.dual g b) = f :=
  Iff.rfl

omit [MulAction G X] in
/-- The component range of a product is exactly the span of synchronized orbit sums.  In
particular, this theorem makes no claim that the two coordinate branch ranks add. -/
theorem cyclicComponentRange_prod_eq_span_synchronizedDualOrbitComponentSet
    (rho : Representation k G V) (sigma : Representation k G W)
    (F : X → V) (H : X → W) (a : Module.Dual k V) (b : Module.Dual k W) :
    cyclicComponentRange (rho.prod sigma) ((a.coprod b)) (fun x ↦ (F x, H x)) =
      Submodule.span k (synchronizedDualOrbitComponentSet rho sigma F H a b) := by
  rw [cyclicComponentRange_eq_span_dual_orbit, synchronizedDualOrbitComponentSet]
  exact congrArg (fun f : G → X → k ↦ Submodule.span k (Set.range f))
    (funext (componentMap_prod_dual_orbit rho sigma F H a b))

end ProductComponentRange

omit [MulAction G X] in
/-- The selected component function belongs to its cyclic component range. -/
theorem componentMap_mem_cyclicComponentRange (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V) :
    componentMap F ell ∈ cyclicComponentRange rho ell F :=
  cyclicComponentMap_mem_range rho ell F ⟨ell, rho.dual.mem_cyclicSubrepresentation_self ell⟩

/-- If `F` is equivariant, the cyclic component range is zero exactly when the original
component function `ell ∘ F` is zero. -/
theorem cyclicComponentRange_eq_bot_iff (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) :
    cyclicComponentRange rho ell F = ⊥ ↔ componentMap F ell = 0 := by
  constructor
  · intro hrange
    have hmem := componentMap_mem_cyclicComponentRange rho ell F
    rwa [hrange, Submodule.mem_bot] at hmem
  · intro hell
    rw [cyclicComponentRange, LinearMap.range_eq_bot]
    ext a x
    rw [LinearMap.zero_apply, Pi.zero_apply]
    have hellmem : ell ∈ vanishingSubmodule F := by
      rw [mem_vanishingSubmodule_iff]
      exact fun x ↦ by simpa only [componentMap_apply, Pi.zero_apply] using congrFun hell x
    have ha : (a : Module.Dual k V) ∈ vanishingSubmodule F := by
      exact rho.dual.mem_of_mem_cyclicSubrepresentation
        (fun g ↦ dual_apply_mem_vanishingSubmodule rho F hF hellmem g) a.property
    rw [mem_vanishingSubmodule_iff] at ha
    exact ha x

/-- The cyclic dual space modulo its functionals vanishing on the image of `F`. -/
abbrev ObservableQuotient (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V) :=
  @HasQuotient.Quotient _ _ (Submodule.hasQuotient (R := k)
    (M := ↥(rho.dual.cyclicSubrepresentation ell).toSubmodule)) (cyclicVanishing rho ell F)

/-- The class of a cyclic dual vector in the observable quotient. -/
noncomputable abbrev ObservableQuotient.mk
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V)
    (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) : ObservableQuotient rho ell F :=
  (Submodule.Quotient.mk (p := cyclicVanishing rho ell F) a :)


section BasisChangeQuotient

variable {W : Type*} [AddCommGroup W] [Module k W]

omit [MulAction G X] in
/-- Constant basis change transports the cyclic carrier and its global relations, inducing a
linear equivalence of observable quotients for an arbitrary `F`. -/
noncomputable def observableQuotientTransportLinearEquiv (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V) :
    ObservableQuotient rho ell F ≃ₗ[k]
      ObservableQuotient (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x)) :=
  Submodule.Quotient.equiv _ _
    (Representation.cyclicSubrepresentationDualTransportEquiv e rho ell).toLinearEquiv
    (map_cyclicVanishing_transport e rho ell F)

omit [MulAction G X] in
/-- The linear transport sends a quotient class to the class of the transported cyclic vector. -/
@[simp]
theorem observableQuotientTransportLinearEquiv_apply_mk
    (e : V ≃ₗ[k] W) (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V)
    (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    observableQuotientTransportLinearEquiv e rho ell F (ObservableQuotient.mk rho ell F a) =
      (ObservableQuotient.mk (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x))
        (Representation.cyclicSubrepresentationDualTransportEquiv e rho ell a)) :=
  (rfl)

end BasisChangeQuotient

-- Pass the cyclic carrier explicitly to the native quotient operations so that elaboration
-- can infer the ambient representation without reducing the observable quotient.
local notation "cyclicCarrier(" rho ", " ell ")" =>
  (Subrepresentation.toSubmodule
    (Representation.cyclicSubrepresentation (Representation.dual rho) ell))

/-- The representation on the cyclic dual modulo the functionals vanishing on `F`. -/
noncomputable def observableQuotientRepresentation
    (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) (hF : ∀ g x, F (g • x) = rho g (F x)) :
    Representation k G (ObservableQuotient rho ell F) := by
  let s := cyclicVanishingSubrepresentation rho ell F hF
  -- Infer the quotient on the cyclic carrier before matching the observable quotient type.
  let action := Subrepresentation.quotient (W := ↥cyclicCarrier(rho, ell)) s
  exact action

/-- The observable action on a quotient class is the induced action of the cyclic dual. -/
@[simp]
theorem observableQuotientRepresentation_apply_mk
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    (g : G) (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    observableQuotientRepresentation rho ell F hF g (ObservableQuotient.mk rho ell F a) =
      ObservableQuotient.mk rho ell F
        ((rho.dual.cyclicSubrepresentation ell).toRepresentation g a) := by
  let s := cyclicVanishingSubrepresentation rho ell F hF
  let actionOnClass :=
    Subrepresentation.quotient_apply_mk (W := ↥cyclicCarrier(rho, ell)) s g a
  -- The representation is the induced action on the quotient by s.toSubmodule.
  -- The carrier uses cyclicVanishing, which is definitionally equal to s.toSubmodule.
  -- A rewrite would have to transport the dependent quotient carrier and both sides.
  exact actionOnClass

/-- The canonical quotient intertwiner sends a cyclic functional to its observable class. -/
noncomputable def observableQuotientMap
    (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) (hF : ∀ g x, F (g • x) = rho g (F x)) :
    (rho.dual.cyclicSubrepresentation ell).toRepresentation.IntertwiningMap
      (observableQuotientRepresentation rho ell F hF) := by
  let s := cyclicVanishingSubrepresentation rho ell F hF
  let q := Subrepresentation.mkQ (W := ↥cyclicCarrier(rho, ell)) s
  exact q

/-- The observable quotient map takes each functional to its quotient class. -/
@[simp]
theorem observableQuotientMap_apply
    (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) (hF : ∀ g x, F (g • x) = rho g (F x))
    (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    observableQuotientMap rho ell F hF a = ObservableQuotient.mk rho ell F a := by
  let s := cyclicVanishingSubrepresentation rho ell F hF
  have ha := congrFun (Subrepresentation.coe_mkQ (W := ↥cyclicCarrier(rho, ell)) s) a
  rw [Submodule.mkQ_apply] at ha
  -- The observable map is s.mkQ on the quotient by s.toSubmodule, which reduces to the
  -- quotient by cyclicVanishing. A rewrite would have to transport the dependent codomain.
  exact ha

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

/-- The coordinate action is the observable quotient action in the chosen basis. -/
@[simp]
theorem observableQuotientCoordinateRepresentation_apply_equivFun
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (rho : Representation K H V) (ell : Module.Dual K V) (F : Y → V)
    [FiniteDimensional K (ObservableQuotient rho ell F)]
    (hF : ∀ g y, F (g • y) = rho g (F y)) (g : H) (q : ObservableQuotient rho ell F) :
    observableQuotientCoordinateRepresentation rho ell F hF g
        ((observableQuotientFinBasis rho ell F).equivFun q) =
      (observableQuotientFinBasis rho ell F).equivFun
        (observableQuotientRepresentation rho ell F hF g q) := by
  rw [observableQuotientCoordinateRepresentation, Representation.transport_apply,
    LinearEquiv.symm_apply_apply]

/-- The cyclic dual action maps equivariantly to the coordinate action by passing through the
quotient by the global vanishing relations. -/
noncomputable def cyclicDualToObservableCoordinates
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (rho : Representation K H W) (ell : Module.Dual K W) (F : Y → W)
    [FiniteDimensional K (ObservableQuotient rho ell F)]
    (hF : ∀ g y, F (g • y) = rho g (F y)) :
    Representation.IntertwiningMap (rho.dual.cyclicSubrepresentation ell).toRepresentation
      (observableQuotientCoordinateRepresentation rho ell F hF) :=
  ((observableQuotientRepresentation rho ell F hF).transportEquiv
    (observableQuotientFinBasis rho ell F).equivFun).toIntertwiningMap.comp
      (observableQuotientMap rho ell F hF)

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
        (ObservableQuotient.mk rho ell F a) := by
  unfold cyclicDualToObservableCoordinates observableQuotientCoordinateRepresentation
  rw [Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap,
    Representation.transportEquiv_apply, observableQuotientMap_apply]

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
noncomputable def observableQuotientTransportEquiv
    {W : Type*} [AddCommGroup W] [Module k W]
    (e : V ≃ₗ[k] W) (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) :
    (observableQuotientRepresentation rho ell F hF).Equiv
      (observableQuotientRepresentation (rho.transport e) (e.symm.dualMap ell)
        (fun x ↦ e (F x)) (rho.transport_apply_equivariant e F hF)) :=
  .mk (observableQuotientTransportLinearEquiv e rho ell F) fun g ↦ by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      let transport := Representation.cyclicSubrepresentationDualTransportEquiv e rho ell
      have htransport := Representation.IntertwiningMap.isIntertwining _ _
        transport.toIntertwiningMap g a
      rw [Representation.Equiv.coe_toIntertwiningMap] at htransport
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        observableQuotientRepresentation_apply_mk,
        observableQuotientTransportLinearEquiv_apply_mk, ← htransport, transport]

/-- The induced quotient transport acts on classes by the cyclic dual transport. -/
@[simp]
theorem observableQuotientTransportEquiv_apply_mk
    {W : Type*} [AddCommGroup W] [Module k W]
    (e : V ≃ₗ[k] W) (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    observableQuotientTransportEquiv e rho ell F hF (ObservableQuotient.mk rho ell F a) =
      (ObservableQuotient.mk (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x))
        (Representation.cyclicSubrepresentationDualTransportEquiv e rho ell a)) :=
  (rfl)

section ObservableCoordinateBasisChange

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Finite dimension transports through the intrinsic observable quotient equivalence. -/
instance finiteDimensional_transportObservableQuotient
    (e : V ≃ₗ[K] W) (rho : Representation K G V)
    (ell : Module.Dual K V) (F : X → V)
    [FiniteDimensional K (ObservableQuotient rho ell F)] :
    FiniteDimensional K
      (ObservableQuotient (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x))) :=
  (observableQuotientTransportLinearEquiv e rho ell F).finiteDimensional

/-- Constant basis change conjugates the two coordinate actions through transport of quotient
classes. -/
noncomputable def observableQuotientCoordinateTransportEquiv
    (e : V ≃ₗ[K] W) (rho : Representation K G V)
    (ell : Module.Dual K V) (F : X → V)
    [FiniteDimensional K (ObservableQuotient rho ell F)]
    (hF : ∀ g x, F (g • x) = rho g (F x)) :
    (observableQuotientCoordinateRepresentation rho ell F hF).Equiv
      (observableQuotientCoordinateRepresentation (rho.transport e) (e.symm.dualMap ell)
        (fun x ↦ e (F x)) (rho.transport_apply_equivariant e F hF)) :=
  let source := (observableQuotientRepresentation rho ell F hF).transportEquiv
    (observableQuotientFinBasis rho ell F).equivFun
  let target := (observableQuotientRepresentation (rho.transport e) (e.symm.dualMap ell)
    (fun x ↦ e (F x)) (rho.transport_apply_equivariant e F hF)).transportEquiv
      (observableQuotientFinBasis (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x))).equivFun
  source.symm.trans ((observableQuotientTransportEquiv e rho ell F hF).trans target)

/-- In quotient coordinates, transport takes the coordinates of the transported class. -/
@[simp]
theorem observableQuotientCoordinateTransportEquiv_apply_equivFun
    (e : V ≃ₗ[K] W) (rho : Representation K G V)
    (ell : Module.Dual K V) (F : X → V)
    [FiniteDimensional K (ObservableQuotient rho ell F)]
    (hF : ∀ g x, F (g • x) = rho g (F x)) (q : ObservableQuotient rho ell F) :
    observableQuotientCoordinateTransportEquiv e rho ell F hF
        ((observableQuotientFinBasis rho ell F).equivFun q) =
      (observableQuotientFinBasis (rho.transport e) (e.symm.dualMap ell) (fun x ↦ e (F x))).equivFun
        (observableQuotientTransportEquiv e rho ell F hF q) := by
  unfold observableQuotientCoordinateTransportEquiv observableQuotientCoordinateRepresentation
  dsimp only
  rw [Representation.Equiv.trans_apply, Representation.Equiv.trans_apply,
    Representation.transportEquiv_apply, Representation.transportEquiv_symm_apply,
    LinearEquiv.symm_apply_apply]

end ObservableCoordinateBasisChange

section ObservableRange

variable {M : Type*} [AddCommGroup M] [Module k M]

-- Elaborate the Mathlib composite before specializing its source to the cyclic subtype.
private noncomputable def quotientRangeComposite {A : Type*} [AddCommGroup A] [Module k A]
    (f : A →ₗ[k] M) (p : Submodule k A) (h : p = f.ker) : (A ⧸ p) ≃ₗ[k] f.range :=
  (Submodule.quotEquivOfEq p f.ker h).trans f.quotKerEquivRange

private theorem quotientRangeComposite_apply_mk {A : Type*} [AddCommGroup A] [Module k A]
    (f : A →ₗ[k] M) (p : Submodule k A) (h : p = f.ker) (a : A) :
    (quotientRangeComposite f p h (Submodule.Quotient.mk a) : M) = f a := by
  rw [quotientRangeComposite, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivRange_apply_mk]

omit [MulAction G X] in
/-- A map on the cyclic carrier with the observable vanishing kernel identifies the
observable quotient with its range. -/
noncomputable def ObservableQuotient.equivRangeOfKerEq
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V)
    (f : (rho.dual.cyclicSubrepresentation ell).toSubmodule →ₗ[k] M)
    (h : f.ker = cyclicVanishing rho ell F) :
    ObservableQuotient rho ell F ≃ₗ[k] LinearMap.range f := by
  let carrier : Submodule k (Module.Dual k V) :=
    (rho.dual.cyclicSubrepresentation ell).toSubmodule
  let e := quotientRangeComposite (k := k) (A := ↥carrier) (M := M)
    f (cyclicVanishing rho ell F) h.symm
  -- Both quotient types use the same cyclic carrier and vanishing submodule.
  with_reducible exact e

omit [MulAction G X] in
/-- On a quotient representative the range equivalence evaluates the original map. -/
@[simp]
theorem ObservableQuotient.equivRangeOfKerEq_apply_mk
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V)
    (f : (rho.dual.cyclicSubrepresentation ell).toSubmodule →ₗ[k] M)
    (h : f.ker = cyclicVanishing rho ell F)
    (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    (ObservableQuotient.equivRangeOfKerEq rho ell F f h
      (ObservableQuotient.mk rho ell F a) : M) = f a := by
  unfold ObservableQuotient.equivRangeOfKerEq
  with_reducible
    exact quotientRangeComposite_apply_mk
      (k := k) (A := ↥(rho.dual.cyclicSubrepresentation ell).toSubmodule) (M := M)
      f (cyclicVanishing rho ell F) h.symm a

end ObservableRange

omit [MulAction G X] in
/-- Evaluating a cyclic functional identifies its observable quotient with the component range. -/
noncomputable def observableQuotientEquivCyclicComponentRange
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V) :
    ObservableQuotient rho ell F ≃ₗ[k] cyclicComponentRange rho ell F :=
  ObservableQuotient.equivRangeOfKerEq rho ell F (cyclicComponentMap rho ell F)
    (ker_cyclicComponentMap rho ell F)

omit [MulAction G X] in
/-- The quotient-to-range equivalence takes a quotient class to its component function. -/
@[simp]
theorem observableQuotientEquivCyclicComponentRange_apply_mk
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V)
    (a : (rho.dual.cyclicSubrepresentation ell).toSubmodule) :
    (observableQuotientEquivCyclicComponentRange rho ell F (ObservableQuotient.mk rho ell F a) :
      X → k) = cyclicComponentMap rho ell F a := by
  exact ObservableQuotient.equivRangeOfKerEq_apply_mk rho ell F (cyclicComponentMap rho ell F)
    (ker_cyclicComponentMap rho ell F) a

section ProductQuotient

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- The observable quotient of a product component is exactly its synchronized component span.
This is the precise direct-sum compatibility statement; it does not assert additivity of the two
coordinate branch ranks. -/
noncomputable def observableQuotientProdEquivSpanSynchronizedDualOrbitComponentSet
    (rho : Representation k G V) (sigma : Representation k G W)
    (F : X → V) (H : X → W) (a : Module.Dual k V) (b : Module.Dual k W) :
    ObservableQuotient (rho.prod sigma) (a.coprod b) (fun x ↦ (F x, H x)) ≃ₗ[k]
      Submodule.span k (synchronizedDualOrbitComponentSet rho sigma F H a b) :=
  (observableQuotientEquivCyclicComponentRange (rho.prod sigma) (a.coprod b)
    (fun x ↦ (F x, H x))).trans
      (LinearEquiv.ofEq _ _
        (cyclicComponentRange_prod_eq_span_synchronizedDualOrbitComponentSet rho sigma F H a b))

omit [MulAction G X] in
/-- The equivalence on a product quotient class evaluates the underlying component function. -/
@[simp]
theorem observableQuotientProdEquivSpanSynchronizedDualOrbitComponentSet_apply_mk
    (rho : Representation k G V) (sigma : Representation k G W)
    (F : X → V) (H : X → W) (a : Module.Dual k V) (b : Module.Dual k W)
    (c : ((rho.prod sigma).dual.cyclicSubrepresentation (a.coprod b)).toSubmodule) :
    (observableQuotientProdEquivSpanSynchronizedDualOrbitComponentSet rho sigma F H a b
      (ObservableQuotient.mk (rho.prod sigma) (a.coprod b) (fun x ↦ (F x, H x)) c) : X → k) =
      cyclicComponentMap (rho.prod sigma) (a.coprod b) (fun x ↦ (F x, H x)) c := by
  simp only [observableQuotientProdEquivSpanSynchronizedDualOrbitComponentSet,
    LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, observableQuotientEquivCyclicComponentRange_apply_mk]

end ProductQuotient

omit [MulAction G X] in
/-- The detected component-function space has dimension at most the ambient representation. -/
theorem finrank_cyclicComponentRange_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (rho : Representation K G V)
    (ell : Module.Dual K V) (F : X → V) :
    Module.finrank K (cyclicComponentRange rho ell F) ≤ Module.finrank K V :=
  (LinearMap.finrank_range_le (cyclicComponentMap rho ell F)).trans
    (Representation.finrank_cyclicSubrepresentation_dual_le rho ell)

end Representation
