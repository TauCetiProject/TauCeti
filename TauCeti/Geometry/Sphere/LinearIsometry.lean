/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Analysis.InnerProductSpace.Reflection
public import TauCeti.Analysis.Normed.Module.Ball.Action
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton

/-!
# Linear isometries of the unit sphere

A linear isometry equivalence preserves norms, so it restricts to an equivalence of unit spheres.
This file develops that restriction independently of the manifold structure on spheres.

## Main definitions

* `LinearIsometry.unitSphereMap`: the map of unit spheres obtained by restricting a linear
  isometry.
* `LinearIsometryEquiv.unitSphereEquiv`: the equivalence of unit spheres obtained by
  restricting a linear isometry equivalence.
* `LinearIsometryEquiv.unitSphereIsometryEquiv`: the isometry equivalence of unit spheres
  obtained by restricting a linear isometry equivalence.
* `LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul`: the isometry equivalence of unit
  spheres is the action of the isometry.
* `LinearIsometryEquiv.instMulActionUnitSphere`: the action of the linear isometry group of `E`
  on the unit sphere of `E`, which is by isometries.
* `LinearIsometryEquiv.isPretransitive_unitSphere`: for an inner product space over `ℝ` or `ℂ`
  this action is transitive.
* `LinearIsometryEquiv.instSMulCommClassUnitSphere`: over a normed field `𝕜`, this action commutes
  with the action of the unit scalars of `𝕜` on the unit sphere.

## Main results

* `LinearIsometry.isometry_unitSphereMap`, `LinearIsometry.isEmbedding_unitSphereMap`: the
  restriction of a linear isometry is an isometry, hence (for a normed source) a topological
  embedding.
* `LinearIsometry.exists_unitSphereMap_eq_of_inner_eq_zero`: a linear isometry from an
  `n`-dimensional space into a hyperplane `u^⊥` of an `(n + 1)`-dimensional space maps the unit
  sphere onto the unit vectors orthogonal to `u`.
* `LinearIsometryEquiv.isometry_unitSphereEquiv`: the restriction is an isometry.
* `TauCeti.LinearMap.eq_of_eqOn_unitSphere`: a real linear map is determined by its
  values on the unit sphere.
* `TauCeti.Sphere.exists_homeomorph_apply_eq`: a homeomorphism of the unit sphere of a real
  inner product space moves any point to any other.

## Implementation notes

The declarations extending `LinearIsometry` and `LinearIsometryEquiv` live in the root-level
`LinearIsometry` and `LinearIsometryEquiv` namespaces, so receiver notation elaborates. The
separate linear-map lemma remains in `TauCeti.LinearMap`; it has no explicit `LinearMap` receiver
for dot notation. Likewise the homogeneity of the sphere, whose explicit arguments are points of
the sphere, lives in `TauCeti.Sphere`.
-/

public section

open Metric Module

namespace LinearIsometry

section Seminormed

variable {R E F : Type*} [Semiring R]
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
variable [Module R E] [Module R F]

/-- A linear isometry restricts to a map of the corresponding unit spheres. -/
def unitSphereMap (f : E →ₗᵢ[R] F) (x : sphere (0 : E) 1) : sphere (0 : F) 1 :=
  ⟨f x, f.map_zero ▸ f.isometry.mapsTo_sphere 0 1 x.property⟩

@[simp]
theorem coe_unitSphereMap_apply (f : E →ₗᵢ[R] F) (x : sphere (0 : E) 1) :
    (f.unitSphereMap x : F) = f x :=
  (rfl)

/-- The restriction of a linear isometry to the unit spheres is an isometry. -/
theorem isometry_unitSphereMap (f : E →ₗᵢ[R] F) : Isometry f.unitSphereMap :=
  Isometry.of_dist_eq fun x y => by simp [Subtype.dist_eq]

/-- The restriction of a linear isometry to the unit spheres is continuous. -/
theorem continuous_unitSphereMap (f : E →ₗᵢ[R] F) : Continuous f.unitSphereMap :=
  f.isometry_unitSphereMap.continuous

/-- The restriction of a linear isometry to the unit spheres commutes with the antipodal map. -/
@[simp]
theorem unitSphereMap_neg (f : E →ₗᵢ[R] F) (x : sphere (0 : E) 1) :
    f.unitSphereMap (-x) = -f.unitSphereMap x :=
  Subtype.ext <| by simp

end Seminormed

section Normed

variable {R E F : Type*} [Semiring R]
variable [NormedAddCommGroup E] [SeminormedAddCommGroup F]
variable [Module R E] [Module R F]

/-- The restriction of a linear isometry to the unit spheres is a topological embedding. -/
theorem isEmbedding_unitSphereMap (f : E →ₗᵢ[R] F) : Topology.IsEmbedding f.unitSphereMap :=
  f.isometry_unitSphereMap.isEmbedding

end Normed

section InnerProduct

open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- **A linear isometry onto a hyperplane covers its unit sphere.** Let `E` have dimension `n + 1`,
let `F` have dimension `n`, and let the linear isometry `j : F → E` take values in the hyperplane
`u^⊥`. Then every unit vector `p` orthogonal to `u` is `j z` for a unit vector `z` of `F`. -/
theorem exists_unitSphereMap_eq_of_inner_eq_zero (j : F →ₗᵢ[ℝ] E) (hF : finrank ℝ F = n)
    {u : E} (hu : u ≠ 0) (hju : ∀ z, ⟪j z, u⟫ = 0) {p : sphere (0 : E) 1}
    (hp : ⟪(p : E), u⟫ = 0) : ∃ z, j.unitSphereMap z = p := by
  have hdim : finrank ℝ F + 1 = finrank ℝ E := by
    rw [hF, (Fact.out : finrank ℝ E = n + 1)]
  have heq := j.toLinearMap.range_eq_orthogonal_span_singleton_of_finrank_add_one
    j.injective hdim hu hju
  obtain ⟨z, hz⟩ := heq ▸ Submodule.mem_orthogonal_singleton_iff_inner_left.2 hp
  have hz1 : z ∈ sphere (0 : F) 1 := by
    rw [mem_sphere_zero_iff_norm, ← j.norm_map z]
    exact (congrArg norm hz).trans (norm_eq_of_mem_sphere p)
  exact ⟨⟨z, hz1⟩, Subtype.ext ((j.coe_unitSphereMap_apply _).trans hz)⟩

end InnerProduct

end LinearIsometry

namespace LinearIsometryEquiv

section Seminormed

variable {R E F G : Type*} [Semiring R]
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
variable [Module R E] [Module R F] [Module R G]

/-- A linear isometry equivalence preserves the unit sphere: it maps unit vectors to unit vectors,
and nothing else to unit vectors. -/
theorem map_mem_unitSphere_iff (e : E ≃ₗᵢ[R] F) (x : E) :
    e x ∈ sphere (0 : F) 1 ↔ x ∈ sphere (0 : E) 1 := by
  simp

/-- A linear isometry equivalence restricts to an equivalence of the corresponding unit spheres. -/
def unitSphereEquiv (e : E ≃ₗᵢ[R] F) : sphere (0 : E) 1 ≃ sphere (0 : F) 1 :=
  e.toEquiv.subtypeEquiv fun x => (map_mem_unitSphere_iff e x).symm

@[simp]
theorem coe_unitSphereEquiv_apply (e : E ≃ₗᵢ[R] F) (x : sphere (0 : E) 1) :
    (unitSphereEquiv e x : F) = e x :=
  (rfl)

@[simp]
theorem unitSphereEquiv_symm (e : E ≃ₗᵢ[R] F) : (unitSphereEquiv e).symm = unitSphereEquiv e.symm :=
  (rfl)

@[simp]
theorem unitSphereEquiv_refl :
    unitSphereEquiv (_root_.LinearIsometryEquiv.refl R E) = Equiv.refl (sphere (0 : E) 1) :=
  (rfl)

@[simp]
theorem unitSphereEquiv_trans (e : E ≃ₗᵢ[R] F) (e' : F ≃ₗᵢ[R] G) :
    unitSphereEquiv (e.trans e') = (unitSphereEquiv e).trans (unitSphereEquiv e') :=
  (rfl)

/-- The restriction of a linear isometry equivalence to the unit sphere is an isometry for the
distance the sphere inherits from `E`: the action of `O(n + 1)` on `Sⁿ` is by isometries of the
round sphere. -/
theorem isometry_unitSphereEquiv (e : E ≃ₗᵢ[R] F) : Isometry (unitSphereEquiv e) :=
  Isometry.of_dist_eq fun x y => by simp [Subtype.dist_eq]

/-- A linear isometry equivalence restricts to an isometry equivalence of the corresponding unit
spheres. -/
def unitSphereIsometryEquiv (e : E ≃ₗᵢ[R] F) : sphere (0 : E) 1 ≃ᵢ sphere (0 : F) 1 :=
  ⟨unitSphereEquiv e, isometry_unitSphereEquiv e⟩

@[simp]
theorem coe_unitSphereIsometryEquiv_apply (e : E ≃ₗᵢ[R] F) (x : sphere (0 : E) 1) :
    (unitSphereIsometryEquiv e x : F) = e x :=
  coe_unitSphereEquiv_apply e x

@[simp]
theorem unitSphereIsometryEquiv_symm (e : E ≃ₗᵢ[R] F) :
    (unitSphereIsometryEquiv e).symm = unitSphereIsometryEquiv e.symm :=
  IsometryEquiv.ext fun _ => rfl

@[simp]
theorem unitSphereIsometryEquiv_refl :
    unitSphereIsometryEquiv (_root_.LinearIsometryEquiv.refl R E) =
      IsometryEquiv.refl (sphere (0 : E) 1) :=
  IsometryEquiv.ext fun _ => rfl

@[simp]
theorem unitSphereIsometryEquiv_trans (e : E ≃ₗᵢ[R] F) (e' : F ≃ₗᵢ[R] G) :
    unitSphereIsometryEquiv (e.trans e') =
      (unitSphereIsometryEquiv e).trans (unitSphereIsometryEquiv e') :=
  IsometryEquiv.ext fun _ => rfl

/-- A linear isometry equivalence of `E` acts on the unit sphere of `E` by restriction. -/
instance instSMulUnitSphere : SMul (E ≃ₗᵢ[R] E) (sphere (0 : E) 1) :=
  ⟨fun e => unitSphereEquiv e⟩

@[simp]
theorem coe_smul_unitSphere (e : E ≃ₗᵢ[R] E) (x : sphere (0 : E) 1) :
    ((e • x : sphere (0 : E) 1) : E) = e x :=
  coe_unitSphereEquiv_apply e x

/-- The restriction of an isometry to the unit sphere agrees with its action. -/
@[simp]
theorem unitSphereEquiv_apply_eq_smul (e : E ≃ₗᵢ[R] E) (x : sphere (0 : E) 1) :
    unitSphereEquiv e x = e • x :=
  Subtype.ext ((coe_unitSphereEquiv_apply e x).trans (coe_smul_unitSphere e x).symm)

/-- The unit-sphere equivalence as a function is the action of the isometry. -/
theorem coe_unitSphereEquiv_eq_smul (e : E ≃ₗᵢ[R] E) :
    ⇑(unitSphereEquiv e) = fun x ↦ e • x :=
  funext (unitSphereEquiv_apply_eq_smul e)

/-- The isometry equivalence of unit spheres induced by a linear isometry equivalence of `E` is
the action of that isometry on the unit sphere. -/
@[simp]
theorem unitSphereIsometryEquiv_apply_eq_smul (e : E ≃ₗᵢ[R] E) (x : sphere (0 : E) 1) :
    unitSphereIsometryEquiv e x = e • x :=
  Subtype.ext ((coe_unitSphereIsometryEquiv_apply e x).trans (coe_smul_unitSphere e x).symm)

/-- The group of linear isometry equivalences of `E` acts on the unit sphere of `E` by
restriction. -/
instance instMulActionUnitSphere : MulAction (E ≃ₗᵢ[R] E) (sphere (0 : E) 1) where
  one_smul x := Subtype.ext (by simp)
  mul_smul e e' x := Subtype.ext (by simp)

/-- The linear isometry group of `E` acts on the unit sphere by isometries. -/
instance : IsIsometricSMul (E ≃ₗᵢ[R] E) (sphere (0 : E) 1) :=
  ⟨fun e => Isometry.of_dist_eq fun x y => by simp [Subtype.dist_eq]⟩

end Seminormed

section NormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A `𝕜`-linear isometry equivalence of `E` commutes with the action of the unit scalars of `𝕜`
on the unit sphere of `E`. -/
instance instSMulCommClassUnitSphere :
    SMulCommClass (E ≃ₗᵢ[𝕜] E) (sphere (0 : 𝕜) 1) (sphere (0 : E) 1) where
  smul_comm e c x := Subtype.ext <| by
    simp only [coe_smul_unitSphere, TauCeti.Sphere.coe_sphere_smul, map_smul]

end NormedField

section InnerProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The linear isometry group of an inner product space over `ℝ` or `ℂ` acts transitively on its
unit sphere. -/
instance isPretransitive_unitSphere :
    MulAction.IsPretransitive (E ≃ₗᵢ[𝕜] E) (sphere (0 : E) 1) where
  exists_smul_eq x y := by
    obtain ⟨e, he⟩ := TauCeti.exists_linearIsometryEquiv_apply_eq_of_norm_eq 𝕜
      ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere y).symm)
    exact ⟨e, Subtype.ext he⟩

end InnerProduct

end LinearIsometryEquiv

namespace TauCeti

namespace LinearMap

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommMonoid F] [Module ℝ F]

/-- A real linear map is determined by its values on the unit sphere, since every nonzero vector
is a positive multiple of a unit vector. -/
theorem eq_of_eqOn_unitSphere {f g : E →ₗ[ℝ] F} (h : Set.EqOn f g (sphere (0 : E) 1)) :
    f = g := by
  ext v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hmem : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hnorm]
    have hsmul : ‖v‖⁻¹ • f v = ‖v‖⁻¹ • g v := by simpa using h hmem
    exact smul_right_injective F (inv_ne_zero hnorm) hsmul

end Normed

end LinearMap

namespace Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The unit sphere is homogeneous.** Any point `x` of the unit sphere of a real inner product
space is moved to any other point `y` by a homeomorphism of the sphere, namely the
restriction of a linear isometry equivalence (`LinearIsometryEquiv.isPretransitive_unitSphere`). -/
theorem exists_homeomorph_apply_eq (x y : sphere (0 : E) 1) :
    ∃ e : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1, e x = y := by
  obtain ⟨e, he⟩ := MulAction.exists_smul_eq (E ≃ₗᵢ[ℝ] E) x y
  exact ⟨e.unitSphereIsometryEquiv.toHomeomorph, by simpa using he⟩

end Sphere

end TauCeti
