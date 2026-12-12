/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.PositiveDegrees.Cone
public import TauCeti.Algebra.PositiveDegrees.Ray.Basic
public import TauCeti.Geometry.Convex.Cone.Saturation

/-!
# Supported rays of lattice points of rational cones

For positive degree data on the lattice points `σ ∩ N` of a lattice-rational cone
(`TauCeti.PositiveDegrees.ofCone`), the allowed monoid is saturated: a lattice vector with a
positive multiple in the cone lies in the cone (`PointedCone.nsmulSaturated_latticePoints`).
Consequently every supported primitive generator is itself an allowed degree, and the degrees on
a supported ray are exactly the positive multiples of its generator. For a general positive
monoid neither holds: the generator of a supported ray need not be allowed.
-/

public section

open TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V} {hσ : IsLatticeRational i σ} {hi : IsIntegralLattice i}
  {δ : N →+ ℤ} {hδ : ∀ {n}, i n ∈ σ → n ≠ 0 → 0 < δ n}

namespace TauCeti.PositiveDegrees

/-- The allowed monoid of the lattice points of a cone is saturated under division by positive
natural multiples. -/
theorem ofCone_monoid_nsmulSaturated : (ofCone hσ hi δ hδ).monoid.NSMulSaturated := by
  rw [ofCone_monoid, ← PointedCone.latticePoints_def]
  exact σ.nsmulSaturated_latticePoints i

end TauCeti.PositiveDegrees

namespace TauCeti.SupportedRay

/-- On the lattice points of a cone, the primitive generator of every supported ray is an
allowed degree. -/
theorem generator_mem_ofCone (w : SupportedRay (PositiveDegrees.ofCone hσ hi δ hδ)) :
    w.generator ∈ (PositiveDegrees.ofCone hσ hi δ hδ).monoid :=
  w.generator_mem_of_nsmulSaturated PositiveDegrees.ofCone_monoid_nsmulSaturated

/-- On the lattice points of a cone, the degrees on a supported ray are exactly the positive
multiples of its primitive generator. -/
theorem zsmul_mem_rayDegrees_ofCone_iff (w : SupportedRay (PositiveDegrees.ofCone hσ hi δ hδ))
    (a : ℤ) : a • w.generator ∈ w.rayDegrees ↔ 0 < a :=
  w.zsmul_mem_rayDegrees_iff_of_nsmulSaturated PositiveDegrees.ofCone_monoid_nsmulSaturated a

end TauCeti.SupportedRay
