/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Intertwining.Transport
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
-/

@[expose] public section

namespace TauCeti.ObservableComponentContinuation

variable {k G X V : Type*} [CommRing k] [Group G] [MulAction G X]
  [AddCommGroup V] [Module k V]

section ContinuousRepresentation

variable {H W : Type*} [Group H] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- Every representation on a finite-dimensional complex normed space acts by continuous linear
maps.  This is the bridge from the algebraic representations used for cyclic quotients to the
representations used by associated vector bundles. -/
noncomputable def finiteDimensionalContinuousRepresentation
    (rho : Representation ℂ H W) : H →* (W →L[ℂ] W) :=
  (Module.End.toContinuousLinearMap W).toMonoidHom.comp rho

@[simp]
theorem finiteDimensionalContinuousRepresentation_apply
    (rho : Representation ℂ H W) (g : H) (v : W) :
    finiteDimensionalContinuousRepresentation rho g v = rho g v := rfl

/-- The unit-valued continuous realization has exactly the same action as the original algebraic
representation. -/
@[simp]
theorem finiteDimensionalContinuousRepresentation_toHomUnits_apply
    (rho : Representation ℂ H W) (g : H) (v : W) :
    (((finiteDimensionalContinuousRepresentation rho).toHomUnits g : (W →L[ℂ] W)ˣ) :
      W →L[ℂ] W) v = rho g v := rfl

end ContinuousRepresentation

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
    componentMap F a x = a (F x) := rfl

section Product

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Taking an observable component commutes with a product of vector-valued functions.  The
result is a sum, so the detected branch spaces need not have additive dimensions. -/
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
      componentMap F ((a ∘ₗ LinearMap.inl _ _ _)) + componentMap H ((a ∘ₗ LinearMap.inr _ _ _)) := by
  calc
    componentMap (fun x ↦ (F x, H x)) a =
        componentMap (fun x ↦ (F x, H x)) ((((a ∘ₗ LinearMap.inl _ _ _)).coprod ((a ∘ₗ LinearMap.inr _ _ _)))) := by
      rw [LinearMap.coprod_comp_inl_inr]
    _ = componentMap F ((a ∘ₗ LinearMap.inl _ _ _)) + componentMap H ((a ∘ₗ LinearMap.inr _ _ _)) :=
      componentMap_prod F H ((a ∘ₗ LinearMap.inl _ _ _)) ((a ∘ₗ LinearMap.inr _ _ _))

/-- A product of equivariant functions is equivariant for the product representation. -/
theorem prod_equivariant (rho : Representation k G V) (sigma : Representation k G W)
    (F : X → V) (H : X → W)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    (hH : ∀ g x, H (g • x) = sigma g (H x)) :
    ∀ g x, (F (g • x), H (g • x)) = (rho.prod sigma) g (F x, H x) := by
  intro g x
  ext <;> simp [hF, hH]

/-- The contragredient orbit of a sum of coordinate functionals for a product representation is
the sum of the two contragredient coordinate orbits. -/
theorem dualProd_prod_dual_apply (rho : Representation k G V)
    (sigma : Representation k G W) (g : G)
    (a : Module.Dual k V) (b : Module.Dual k W) :
    (rho.prod sigma).dual g ((a.coprod b)) =
      ((rho.dual g a).coprod (sigma.dual g b)) := by
  apply LinearMap.ext
  rintro ⟨v, w⟩
  change a (rho g⁻¹ v) + b (sigma g⁻¹ w) =
    a (rho g⁻¹ v) + b (sigma g⁻¹ w)
  rfl

omit [MulAction G X] in
/-- Along each group element, the observable of a product is the synchronized sum of the two
coordinate observables.  The same group element acts in both terms. -/
theorem componentMap_prod_dual_orbit (rho : Representation k G V)
    (sigma : Representation k G W) (F : X → V) (H : X → W)
    (a : Module.Dual k V) (b : Module.Dual k W) (g : G) :
    componentMap (fun x ↦ (F x, H x)) ((rho.prod sigma).dual g ((a.coprod b))) =
      componentMap F (rho.dual g a) + componentMap H (sigma.dual g b) := by
  rw [dualProd_prod_dual_apply, componentMap_prod]

end Product

section BasisChange

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- The contragredient orbit commutes with a constant change of basis.  The dual transport from
`V*` to `W*` is the dual of `e.symm`. -/
theorem dualMap_transport_apply (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (g : G) (a : Module.Dual k V) :
    e.symm.dualMap (rho.dual g a) =
      ((rho.transport e)).dual g (e.symm.dualMap a) := by
  ext w
  simp [Representation.dual_apply, Module.Dual.transpose_apply, Representation.transport_apply]

/-- Scalar observable components are unchanged by simultaneously transporting the vector-valued
function and its dual functional through a constant basis equivalence. -/
theorem componentMap_transport (e : V ≃ₗ[k] W) (F : X → V) (a : Module.Dual k V) :
    componentMap (fun x ↦ e (F x)) (e.symm.dualMap a) = componentMap F a := by
  ext x
  simp [componentMap_apply]

/-- Equivariance of a vector-valued function is preserved by a constant basis transport. -/
theorem transportFunction_equivariant (e : V ≃ₗ[k] W) (rho : Representation k G V)
    (F : X → V) (hF : ∀ g x, F (g • x) = rho g (F x)) :
    ∀ g x, e (F (g • x)) = (rho.transport e) g (e (F x)) := by
  intro g x
  rw [hF]
  simpa only [Representation.Equiv.coe_toIntertwiningMap, Representation.transportEquiv_apply]
    using Representation.IntertwiningMap.isIntertwining rho (rho.transport e)
      (rho.transportEquiv e).toIntertwiningMap g (F x)

end BasisChange

/-- Dual vectors which vanish on the entire image of `F`. -/
def vanishingSubmodule (F : X → V) : Submodule k (Module.Dual k V) :=
  (Submodule.span k (Set.range F)).dualAnnihilator

theorem mem_vanishingSubmodule_iff {F : X → V} {a : Module.Dual k V} :
    a ∈ vanishingSubmodule F ↔ ∀ x, a (F x) = 0 := by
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
  have hspan : (Submodule.span k (Set.range F)).comap e.symm.toLinearMap =
      Submodule.span k (Set.range fun x ↦ e (F x)) := by
    rw [← Submodule.map_equiv_eq_comap_symm e, Submodule.map_span, ← Set.range_comp]
    rfl
  have hdual : e.symm.dualMap.toLinearMap = e.symm.toLinearMap.dualMap := by
    ext a x
    simp
  have hdual' : e.dualMap.toLinearMap = e.toLinearMap.dualMap := by
    ext a x
    simp
  apply le_antisymm
  · simpa only [vanishingSubmodule, hspan, hdual] using
      Submodule.dualAnnihilator_map_dualMap_le (Submodule.span k (Set.range F))
        e.symm.toLinearMap
  · intro b hb
    refine ⟨e.dualMap b, ?_, by ext w; simp⟩
    have hspan' : (Submodule.span k (Set.range fun x ↦ e (F x))).comap e.toLinearMap =
        Submodule.span k (Set.range F) := by
      have h := Submodule.map_equiv_eq_comap_symm e.symm
        (Submodule.span k (Set.range fun x ↦ e (F x)))
      rw [LinearEquiv.symm_symm] at h
      rw [← h, Submodule.map_span, ← Set.range_comp]
      change Submodule.span k (Set.range fun x ↦ e.symm (e (F x))) = _
      simp only [LinearEquiv.symm_apply_apply]
    have hmem := Submodule.dualAnnihilator_map_dualMap_le
      (Submodule.span k (Set.range fun x ↦ e (F x))) e.toLinearMap
      (Submodule.mem_map_of_mem hb)
    change e.dualMap.toLinearMap b ∈ _
    rw [hdual']
    change e.toLinearMap.dualMap b ∈ (Submodule.span k (Set.range F)).dualAnnihilator
    rw [hspan'] at hmem
    exact hmem

end BasisChangeVanishing

section BasisChangeCyclic

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Constant basis transport carries the entire cyclic dual space onto the cyclic dual space for
the conjugated representation. -/
theorem map_cyclicDual_transport (e : V ≃ₗ[k] W) (rho : Representation k G V)
    (ell : Module.Dual k V) :
    Submodule.map e.symm.dualMap.toLinearMap ((rho.dual.cyclicSubrepresentation ell)).toSubmodule =
      ((((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell))).toSubmodule := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact rho.dual.mem_of_mem_cyclicSubrepresentation
      (p := ((rho.transport e).dual.cyclicSubrepresentation
        (e.symm.dualMap ell)).toSubmodule.comap e.symm.dualMap.toLinearMap)
      (fun g ↦ by
        change e.symm.dualMap (rho.dual g ell) ∈
          ((rho.transport e).dual.cyclicSubrepresentation (e.symm.dualMap ell)).toSubmodule
        rw [dualMap_transport_apply]
        exact ((rho.transport e).dual.cyclicSubrepresentation
          (e.symm.dualMap ell)).apply_mem_toSubmodule g
          ((rho.transport e).dual.mem_cyclicSubrepresentation_self _)) ha
  · rw [Representation.toSubmodule_cyclicSubrepresentation]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    change ((rho.transport e)).dual g (e.symm.dualMap ell) ∈
      Submodule.map e.symm.dualMap.toLinearMap ((rho.dual.cyclicSubrepresentation ell)).toSubmodule
    rw [← dualMap_transport_apply]
    exact ⟨rho.dual g ell, (rho.dual.cyclicSubrepresentation ell).apply_mem_toSubmodule g
      (rho.dual.mem_cyclicSubrepresentation_self ell), rfl⟩

/-- Membership in the cyclic dual is unchanged by simultaneous constant basis transport. -/
theorem dualMap_mem_cyclicDual_transport_iff (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V) (a : Module.Dual k V) :
    e.symm.dualMap a ∈ (((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell)) ↔
      a ∈ (rho.dual.cyclicSubrepresentation ell) := by
  constructor
  · intro ha
    have hm : e.symm.dualMap a ∈
        Submodule.map e.symm.dualMap.toLinearMap ((rho.dual.cyclicSubrepresentation ell)).toSubmodule := by
      rw [map_cyclicDual_transport]
      exact ha
    rcases hm with ⟨b, hb, hba⟩
    have hba' : b = a := by
      apply LinearMap.ext
      intro v
      have hv := congrArg (fun q : Module.Dual k W ↦ q (e v)) hba
      simpa using hv
    change a ∈ ((rho.dual.cyclicSubrepresentation ell)).toSubmodule
    exact hba' ▸ hb
  · intro ha
    have hm : e.symm.dualMap a ∈
        Submodule.map e.symm.dualMap.toLinearMap ((rho.dual.cyclicSubrepresentation ell)).toSubmodule :=
      ⟨a, ha, rfl⟩
    rw [map_cyclicDual_transport] at hm
    exact hm

omit [MulAction G X] in
/-- The numerator and denominator membership conditions for the observable cyclic quotient are
simultaneously invariant under a constant basis change. -/
theorem dualMap_mem_cyclic_and_vanishing_transport_iff (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V)
    (a : Module.Dual k V) :
    (e.symm.dualMap a ∈ (((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell)) ∧
      e.symm.dualMap a ∈ vanishingSubmodule (fun x ↦ e (F x))) ↔
      (a ∈ (rho.dual.cyclicSubrepresentation ell) ∧ a ∈ vanishingSubmodule F) := by
  rw [dualMap_mem_cyclicDual_transport_iff]
  constructor
  · rintro ⟨ha, hvan⟩
    refine ⟨ha, ?_⟩
    rw [mem_vanishingSubmodule_iff] at hvan ⊢
    intro x
    simpa using hvan x
  · rintro ⟨ha, hvan⟩
    refine ⟨ha, ?_⟩
    rw [mem_vanishingSubmodule_iff] at hvan ⊢
    intro x
    change a (e.symm (e (F x))) = 0
    simpa using hvan x

/-- The explicit linear equivalence between cyclic dual spaces induced by a constant basis
change. -/
noncomputable def cyclicDualTransportEquiv (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V) :
    ((rho.dual.cyclicSubrepresentation ell)).toSubmodule ≃ₗ[k]
      ((((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell))).toSubmodule := by
  let f : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule →ₗ[k]
      ((((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell))).toSubmodule :=
    (e.symm.dualMap.toLinearMap.domRestrict ((rho.dual.cyclicSubrepresentation ell)).toSubmodule).codRestrict
      ((((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell))).toSubmodule
      (fun a ↦ (dualMap_mem_cyclicDual_transport_iff e rho ell a).2 a.property)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    have hdual := congrArg Subtype.val hab
    change e.symm.dualMap (a : Module.Dual k V) =
      e.symm.dualMap (b : Module.Dual k V) at hdual
    exact e.symm.dualMap.injective hdual
  · intro b
    let a : Module.Dual k V := e.dualMap b
    have hback : e.symm.dualMap a = (b : Module.Dual k W) := by
      ext w
      simp [a]
    have ha : a ∈ (rho.dual.cyclicSubrepresentation ell) :=
      (dualMap_mem_cyclicDual_transport_iff e rho ell a).1 (hback ▸ b.property)
    refine ⟨⟨a, ha⟩, ?_⟩
    apply Subtype.ext
    exact hback

@[simp]
theorem cyclicDualTransportEquiv_apply (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V)
    (a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule) :
    ((cyclicDualTransportEquiv e rho ell a :
      ((((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell))).toSubmodule) :
        Module.Dual k W) = e.symm.dualMap (a : Module.Dual k V) := by
  rfl

/-- The cyclic-dual basis transport intertwines the inherited contragredient
representations. -/
@[simp]
theorem cyclicDualTransportEquiv_toRepresentation (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V) (g : G)
    (a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule) :
    cyclicDualTransportEquiv e rho ell (((rho.dual.cyclicSubrepresentation ell)).toRepresentation g a) =
      ((((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell))).toRepresentation g
        (cyclicDualTransportEquiv e rho ell a) := by
  apply Subtype.ext
  change e.symm.dualMap (rho.dual g (a : Module.Dual k V)) =
    ((rho.transport e)).dual g (e.symm.dualMap (a : Module.Dual k V))
  exact dualMap_transport_apply e rho g a

end BasisChangeCyclic

/-- Equivariance of `F` makes its global annihilator stable under the contragredient action. -/
theorem dual_smul_mem_vanishingSubmodule (rho : Representation k G V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) {a : Module.Dual k V}
    (ha : a ∈ vanishingSubmodule F) (g : G) :
    rho.dual g a ∈ vanishingSubmodule F := by
  rw [mem_vanishingSubmodule_iff] at ha ⊢
  intro x
  change a (rho g⁻¹ (F x)) = 0
  rw [← hF g⁻¹ x]
  exact ha (g⁻¹ • x)

/-- The annihilator, with its inherited dual representation. -/
def vanishingSubrepresentation (rho : Representation k G V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) : Subrepresentation rho.dual where
  toSubmodule := vanishingSubmodule F
  apply_mem_toSubmodule g _ ha := dual_smul_mem_vanishingSubmodule rho F hF ha g

/-- Evaluation restricted to the cyclic dual space generated by `ell`. -/
noncomputable def cyclicComponentMap (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule →ₗ[k] X → k :=
  (componentMap F).domRestrict ((rho.dual.cyclicSubrepresentation ell)).toSubmodule

/-- The relations in the cyclic space are precisely its vectors which annihilate `F`. -/
noncomputable def cyclicVanishing (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) : Submodule k ((rho.dual.cyclicSubrepresentation ell)).toSubmodule :=
  (vanishingSubmodule F).comap ((rho.dual.cyclicSubrepresentation ell)).toSubmodule.subtype

section BasisChangeQuotient

variable {W : Type*} [AddCommGroup W] [Module k W]

omit [MulAction G X] in
/-- Constant basis transport maps the denominator of the observable cyclic quotient exactly onto
the transported denominator. -/
theorem map_cyclicVanishing_transport (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (ell : Module.Dual k V) (F : X → V) :
    Submodule.map (cyclicDualTransportEquiv e rho ell).toLinearMap
      (cyclicVanishing rho ell F) =
      cyclicVanishing ((rho.transport e)) (e.symm.dualMap ell)
        (fun x ↦ e (F x)) := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    change e.symm.dualMap (a : Module.Dual k V) ∈
      vanishingSubmodule (fun x ↦ e (F x))
    exact ((dualMap_mem_cyclic_and_vanishing_transport_iff e rho ell F
      (a : Module.Dual k V)).2 ⟨a.property, ha⟩).2
  · intro hb
    rcases (cyclicDualTransportEquiv e rho ell).surjective b with ⟨a, rfl⟩
    refine ⟨a, ?_, rfl⟩
    change (a : Module.Dual k V) ∈ vanishingSubmodule F
    change e.symm.dualMap (a : Module.Dual k V) ∈
      vanishingSubmodule (fun x ↦ e (F x)) at hb
    exact ((dualMap_mem_cyclic_and_vanishing_transport_iff e rho ell F
      (a : Module.Dual k V)).1 ⟨
        (cyclicDualTransportEquiv e rho ell a).property, hb⟩).2

end BasisChangeQuotient

/-- For an equivariant vector-valued function, the relations inside the cyclic dual form a
subrepresentation.  This is the monodromy-stable denominator in the actual branch quotient. -/
noncomputable def cyclicVanishingSubrepresentation (rho : Representation k G V) (ell : Module.Dual k V)
    (F : X → V) (hF : ∀ g x, F (g • x) = rho g (F x)) :
    Subrepresentation ((rho.dual.cyclicSubrepresentation ell)).toRepresentation where
  toSubmodule := cyclicVanishing rho ell F
  apply_mem_toSubmodule g a ha := by
    change rho.dual g (a : Module.Dual k V) ∈ vanishingSubmodule F
    exact dual_smul_mem_vanishingSubmodule rho F hF ha g

omit [MulAction G X] in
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
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact (rho.prod sigma).dual.mem_of_mem_cyclicSubrepresentation
      (p := (Submodule.span k (productComponentOrbit rho sigma F H a b)).comap
        (componentMap (fun x ↦ (F x, H x))))
      (fun g ↦ by
        change componentMap (fun x ↦ (F x, H x))
          ((rho.prod sigma).dual g (a.coprod b)) ∈
          Submodule.span k (productComponentOrbit rho sigma F H a b)
        rw [componentMap_prod_dual_orbit]
        exact Submodule.subset_span ⟨g, rfl⟩) c.property
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    change componentMap F (rho.dual g a) + componentMap H (sigma.dual g b) ∈
      cyclicComponentRange (rho.prod sigma) ((a.coprod b)) (fun x ↦ (F x, H x))
    rw [← componentMap_prod_dual_orbit]
    exact ⟨⟨(rho.prod sigma).dual g ((a.coprod b)),
      ((rho.prod sigma).dual.cyclicSubrepresentation ((a.coprod b))).apply_mem_toSubmodule g
      ((rho.prod sigma).dual.mem_cyclicSubrepresentation_self ((a.coprod b)))⟩, rfl⟩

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
    change (a : Module.Dual k V) (F x) = 0
    have hellmem : ell ∈ vanishingSubmodule F := by
      rw [mem_vanishingSubmodule_iff]
      exact fun x ↦ congrFun hell x
    have ha : (a : Module.Dual k V) ∈ vanishingSubmodule F := by
      exact rho.dual.mem_of_mem_cyclicSubrepresentation
        (fun g ↦ dual_smul_mem_vanishingSubmodule rho F hF hellmem g) a.property
    rw [mem_vanishingSubmodule_iff] at ha
    exact ha x

end TauCeti.ObservableComponentContinuation

namespace TauCeti.ObservableComponentContinuation

variable {G X V : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V]

section BasisChangeQuotient

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Constant basis change induces an explicit complex-linear equivalence of the observable cyclic
quotients, with both numerator and global-relation denominator transported. -/
noncomputable def cyclicQuotientTransportEquiv (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V) (F : X → V) :
    (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F) ≃ₗ[ℂ]
      (((((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell))).toSubmodule ⧸
        cyclicVanishing ((rho.transport e)) (e.symm.dualMap ell)
          (fun x ↦ e (F x))) :=
  Submodule.Quotient.equiv _ _ (cyclicDualTransportEquiv e rho ell)
    (map_cyclicVanishing_transport e rho ell F)

@[simp]
theorem cyclicQuotientTransportEquiv_mk (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V) (F : X → V)
    (a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule) :
    cyclicQuotientTransportEquiv e rho ell F ⟦a⟧ =
      ⟦cyclicDualTransportEquiv e rho ell a⟧ := by
  rfl

end BasisChangeQuotient

/-- The representation carried by the actual observable branches: the cyclic dual generated by
`ell`, modulo precisely those cyclic functionals which vanish on `F`.  Its dimension can be
strictly smaller than the dimension of the ambient representation. -/
noncomputable def observableQuotientRepresentation [MulAction G X]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (F : X → V) (hF : ∀ g x, F (g • x) = rho g (F x)) :
    Representation ℂ G
      (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F) :=
  (cyclicVanishingSubrepresentation rho ell F hF).quotient

@[simp]
theorem observableQuotientRepresentation_apply_mk [MulAction G X]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (F : X → V) (hF : ∀ g x, F (g • x) = rho g (F x))
    (g : G) (a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule) :
    observableQuotientRepresentation rho ell F hF g ⟦a⟧ =
      ⟦((rho.dual.cyclicSubrepresentation ell)).toRepresentation g a⟧ := by
  rfl

section ContinuousObservableQuotient

variable {H Y W : Type*} [Group H] [MulAction H Y]
  [AddCommGroup W] [Module ℂ W]

/-- A chosen coordinate basis for the actual observable quotient.  Its index type has exactly
the detected branch rank, including rank zero. -/
noncomputable def observableQuotientFinBasis
    (rho : Representation ℂ H W) (ell : Module.Dual ℂ W) (F : Y → W)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)] :=
  Module.finBasis ℂ
    (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)

/-- The actual observable quotient representation in the standard coordinate fibre of its own
detected rank.  This is a basis transport of the quotient action, not the ambient action. -/
noncomputable def observableQuotientCoordinateRepresentation
    (rho : Representation ℂ H W) (ell : Module.Dual ℂ W)
    (F : Y → W)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (hF : ∀ g y, F (g • y) = rho g (F y)) :=
  (observableQuotientRepresentation rho ell F hF).transport
    (observableQuotientFinBasis rho ell F).equivFun

/-- The coordinate observable quotient action as continuous linear maps.  Its unit-valued form
supplies the transition functions of the continuation bundle. -/
noncomputable def continuousObservableQuotientRepresentation
    (rho : Representation ℂ H W) (ell : Module.Dual ℂ W)
    (F : Y → W)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (hF : ∀ g y, F (g • y) = rho g (F y)) :=
  finiteDimensionalContinuousRepresentation
    (observableQuotientCoordinateRepresentation rho ell F hF)

theorem observableQuotientCoordinateRepresentation_apply
    (rho : Representation ℂ H W) (ell : Module.Dual ℂ W)
    (F : Y → W)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (hF : ∀ g y, F (g • y) = rho g (F y))
    (g : H)
    (q : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F) :
    observableQuotientCoordinateRepresentation rho ell F hF g
        ((observableQuotientFinBasis rho ell F).equivFun q) =
      (observableQuotientFinBasis rho ell F).equivFun
        (observableQuotientRepresentation rho ell F hF g q) := by
  simp [observableQuotientCoordinateRepresentation]

/-- The actual map from the cyclic part of the ambient dual to the standard fibre of the
detected local system.  It is the quotient by the global relations, followed by the chosen
finite coordinate basis; it is not a dimension-only identification. -/
noncomputable def cyclicDualToObservableCoordinates
    (rho : Representation ℂ H W) (ell : Module.Dual ℂ W) (F : Y → W)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)] :
    ((rho.dual.cyclicSubrepresentation ell)).toSubmodule →ₗ[ℂ]
      (Fin (Module.finrank ℂ
        (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)) → ℂ) :=
  (observableQuotientFinBasis rho ell F).equivFun.toLinearMap.comp
    (Submodule.mkQ (cyclicVanishing rho ell F))

omit [MulAction H Y] in
/-- The ambient cyclic functional `a` is sent to the coordinate vector of its actual quotient
class. -/
@[simp]
theorem cyclicDualToObservableCoordinates_apply
    (rho : Representation ℂ H W) (ell : Module.Dual ℂ W) (F : Y → W)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule) :
    cyclicDualToObservableCoordinates rho ell F a =
      (observableQuotientFinBasis rho ell F).equivFun ⟦a⟧ :=
  rfl

omit [MulAction H Y] in
/-- The kernel of the actual map to the detected fibre is exactly the global vanishing
relations inside the cyclic ambient dual. -/
theorem ker_cyclicDualToObservableCoordinates
    (rho : Representation ℂ H W) (ell : Module.Dual ℂ W) (F : Y → W)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)] :
    LinearMap.ker (cyclicDualToObservableCoordinates rho ell F) =
      cyclicVanishing rho ell F := by
  ext a
  simp [cyclicDualToObservableCoordinates]

/-- The actual cyclic-subquotient map intertwines the ambient dual orbit with monodromy of the
detected local-system fibre. -/
theorem cyclicDualToObservableCoordinates_intertwines
    (rho : Representation ℂ H W) (ell : Module.Dual ℂ W)
    (F : Y → W)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (hF : ∀ g y, F (g • y) = rho g (F y))
    (g : H) (a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule) :
    cyclicDualToObservableCoordinates rho ell F
        (((rho.dual.cyclicSubrepresentation ell)).toRepresentation g a) =
      observableQuotientCoordinateRepresentation rho ell F hF g
        (cyclicDualToObservableCoordinates rho ell F a) := by
  simp only [cyclicDualToObservableCoordinates_apply,
    observableQuotientCoordinateRepresentation_apply,
    observableQuotientRepresentation_apply_mk]

end ContinuousObservableQuotient

/-- The quotient basis transport intertwines the actual observable monodromy representations,
shown on quotient representatives. -/
theorem cyclicQuotientTransportEquiv_observable_apply_mk [MulAction G X]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    (g : G) (a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule) :
    cyclicQuotientTransportEquiv e rho ell F
        (observableQuotientRepresentation rho ell F hF g ⟦a⟧) =
      observableQuotientRepresentation ((rho.transport e))
        (e.symm.dualMap ell) (fun x ↦ e (F x))
        (transportFunction_equivariant e rho F hF) g
        (cyclicQuotientTransportEquiv e rho ell F ⟦a⟧) := by
  simp only [observableQuotientRepresentation_apply_mk,
    cyclicQuotientTransportEquiv_mk, cyclicDualTransportEquiv_toRepresentation]

/-- Constant basis transport intertwines the observable quotient representations on every
quotient class, not merely on a chosen representative. -/
theorem cyclicQuotientTransportEquiv_observable [MulAction G X]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    (g : G) (q : (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)) :
    cyclicQuotientTransportEquiv e rho ell F
        (observableQuotientRepresentation rho ell F hF g q) =
      observableQuotientRepresentation ((rho.transport e))
        (e.symm.dualMap ell) (fun x ↦ e (F x))
        (transportFunction_equivariant e rho F hF) g
        (cyclicQuotientTransportEquiv e rho ell F q) := by
  induction q using Submodule.Quotient.induction_on with
  | _ a => exact cyclicQuotientTransportEquiv_observable_apply_mk e rho ell F hF g a

/-- Linear-map form of observable quotient equivariance.  This is the conjugating identity used
when comparing the monodromy matrices obtained from two constant bases. -/
theorem cyclicQuotientTransportEquiv_intertwines [MulAction G X]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) (g : G) :
    (cyclicQuotientTransportEquiv e rho ell F).toLinearMap.comp
        (observableQuotientRepresentation rho ell F hF g) =
      (observableQuotientRepresentation ((rho.transport e))
          (e.symm.dualMap ell) (fun x ↦ e (F x))
          (transportFunction_equivariant e rho F hF) g).comp
        (cyclicQuotientTransportEquiv e rho ell F).toLinearMap := by
  apply LinearMap.ext
  intro q
  exact cyclicQuotientTransportEquiv_observable e rho ell F hF g q

section ObservableCoordinateBasisChange

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Finite dimension transports through the intrinsic observable quotient equivalence. -/
local instance finiteDimensional_transportObservableQuotient
    (e : V ≃ₗ[ℂ] W) (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (F : X → V)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)] :
    FiniteDimensional ℂ
      (((((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell))).toSubmodule ⧸
        cyclicVanishing ((rho.transport e)) (e.symm.dualMap ell)
          (fun x ↦ e (F x))) :=
  FiniteDimensional.of_injective
    (cyclicQuotientTransportEquiv e rho ell F).symm.toLinearMap
    (cyclicQuotientTransportEquiv e rho ell F).symm.injective

/-- The explicit constant-basis conjugacy between the two standard coordinate fibres of the
same detected local system.  The middle map is the intrinsic cyclic-quotient transport. -/
noncomputable def observableCoordinateTransportEquiv
    (e : V ≃ₗ[ℂ] W) (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (F : X → V)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)] :
    (Fin (Module.finrank ℂ
      (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)) → ℂ) ≃ₗ[ℂ]
    (Fin (Module.finrank ℂ
      (((((rho.transport e)).dual.cyclicSubrepresentation (e.symm.dualMap ell))).toSubmodule ⧸
        cyclicVanishing ((rho.transport e)) (e.symm.dualMap ell)
          (fun x ↦ e (F x)))) → ℂ) :=
  (observableQuotientFinBasis rho ell F).equivFun.symm |>.trans
    ((cyclicQuotientTransportEquiv e rho ell F).trans
      (observableQuotientFinBasis ((rho.transport e))
        (e.symm.dualMap ell) (fun x ↦ e (F x))).equivFun)

/-- Constant basis change conjugates the detected coordinate monodromy on every vector. -/
theorem observableCoordinateTransportEquiv_intertwines [MulAction G X]
    (e : V ≃ₗ[ℂ] W) (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (F : X → V)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (hF : ∀ g x, F (g • x) = rho g (F x)) (g : G) (v :
      Fin (Module.finrank ℂ
        (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)) → ℂ) :
    observableCoordinateTransportEquiv e rho ell F
        (observableQuotientCoordinateRepresentation rho ell F hF g v) =
      observableQuotientCoordinateRepresentation ((rho.transport e))
        (e.symm.dualMap ell) (fun x ↦ e (F x))
        (transportFunction_equivariant e rho F hF) g
        (observableCoordinateTransportEquiv e rho ell F v) := by
  let b := (observableQuotientFinBasis rho ell F).equivFun
  let b' := (observableQuotientFinBasis ((rho.transport e))
    (e.symm.dualMap ell) (fun x ↦ e (F x))).equivFun
  let q := b.symm v
  have hv : v = b q := by
    simp only [q, b, LinearEquiv.apply_symm_apply]
  rw [hv]
  simp only [observableCoordinateTransportEquiv, LinearEquiv.trans_apply, b,
    observableQuotientCoordinateRepresentation_apply, LinearEquiv.symm_apply_apply]
  exact congrArg b' (cyclicQuotientTransportEquiv_observable e rho ell F hF g q)

end ObservableCoordinateBasisChange

section ProductQuotient

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The observable quotient of a product component is exactly its synchronized component span.
This is the precise direct-sum compatibility statement; it does not assert additivity of the two
coordinate branch ranks. -/
noncomputable def cyclicProductQuotientEquivSynchronizedRange
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (F : X → V) (H : X → W) (a : Module.Dual ℂ V) (b : Module.Dual ℂ W) :
    ((((rho.prod sigma).dual.cyclicSubrepresentation ((a.coprod b)))).toSubmodule ⧸
      cyclicVanishing (rho.prod sigma) ((a.coprod b)) (fun x ↦ (F x, H x))) ≃ₗ[ℂ]
      Submodule.span ℂ (productComponentOrbit rho sigma F H a b) := by
  rw [← cyclicComponentRange_prod_eq_span_synchronized rho sigma F H a b]
  rw [← ker_cyclicComponentMap]
  exact (cyclicComponentMap (rho.prod sigma) ((a.coprod b))
    (fun x ↦ (F x, H x))).quotKerEquivRange

end ProductQuotient

/-- The detected component-function space has dimension at most the ambient representation. -/
theorem finrank_cyclicComponentRange_le [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (F : X → V) :
    Module.finrank ℂ (cyclicComponentRange rho ell F) ≤ Module.finrank ℂ V := by
  calc
    Module.finrank ℂ (cyclicComponentRange rho ell F) ≤
        Module.finrank ℂ ((rho.dual.cyclicSubrepresentation ell)).toSubmodule :=
      LinearMap.finrank_range_le (cyclicComponentMap rho ell F)
    _ ≤ Module.finrank ℂ (Module.Dual ℂ V) := ((rho.dual.cyclicSubrepresentation ell)).toSubmodule.finrank_le
    _ = Module.finrank ℂ V := Subspace.dual_finrank_eq

end TauCeti.ObservableComponentContinuation
