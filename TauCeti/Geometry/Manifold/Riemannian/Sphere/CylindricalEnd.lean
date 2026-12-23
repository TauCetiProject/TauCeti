/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.CylindricalEnd
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.LineQuotient
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

/-!
# The round cylindrical end of the projective cap

The positive representatives of the antipodal sphere-line quotient identify its end
isometrically with an open half-cylinder. Both sides carry the restricted Riemannian
metrics, so the isometry compares intrinsic lengths within the end. In dimension three
the sphere scale `c = 2` gives the scalar-curvature-one neck of J. Morgan and G. Tian,
*Ricci Flow and the Poincaré Conjecture*, Definitions 9.72–9.78.
-/

public section

open Bundle Manifold Metric
open scoped ContDiff Manifold TauCeti

noncomputable section

namespace TauCeti.SphereLineQuotient

variable (n : ℕ) {a : ℝ}

local notation "Cyl" => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Above a nonnegative cutoff the covering restricts to an isometry for every positive
scale of the round sphere factor. -/
def cylindricalEndIsometry (ha : 0 ≤ a) (c : ℝ) (hc : 0 < c) :
    letI : RiemannianBundle (fun p : Cyl ↦ TangentSpace P p) :=
      ⟨(coverMetric n c hc).toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : SphereLineQuotient n ↦ TangentSpace P q) :=
      ⟨(metric n c hc).toRiemannianMetric⟩
    RiemannianIsometry P P (halfCylinder n a) (cylindricalEnd n a) := by
  letI : RiemannianBundle (fun p : Cyl ↦ TangentSpace P p) :=
    ⟨(coverMetric n c hc).toRiemannianMetric⟩
  letI : RiemannianBundle (fun q : SphereLineQuotient n ↦ TangentSpace P q) :=
    ⟨(metric n c hc).toRiemannianMetric⟩
  let e := cylindricalEndDiffeomorph n ha
  have h : IsLocalRiemannianIsometry P P
      ((Subtype.val : cylindricalEnd n a → SphereLineQuotient n) ∘ e) := by
    have he :
      (Subtype.val : cylindricalEnd n a → SphereLineQuotient n) ∘ e =
        mk n ∘ (Subtype.val : halfCylinder n a → Cyl) :=
      funext (coe_cylindricalEndDiffeomorph_apply n ha)
    rw [he]
    exact (isLocalRiemannianIsometry_mk n c hc).comp
      (IsLocalRiemannianIsometry.subtype_val (halfCylinder n a))
  exact ⟨e, (h.of_comp_left (IsLocalRiemannianIsometry.subtype_val (cylindricalEnd n a))
    e.contMDiff).inner_mfderiv⟩

variable (ha : 0 ≤ a) (c : ℝ) (hc : 0 < c)

/-- The isometry uses the smooth positive-representative chart. -/
@[simp]
theorem cylindricalEndIsometry_toDiffeomorph :
    letI : RiemannianBundle (fun p : Cyl ↦ TangentSpace P p) :=
      ⟨(coverMetric n c hc).toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : SphereLineQuotient n ↦ TangentSpace P q) :=
      ⟨(metric n c hc).toRiemannianMetric⟩
    (cylindricalEndIsometry n ha c hc).toDiffeomorph = cylindricalEndDiffeomorph n ha := (rfl)

@[simp]
theorem coe_cylindricalEndIsometry :
    letI : RiemannianBundle (fun p : Cyl ↦ TangentSpace P p) :=
      ⟨(coverMetric n c hc).toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : SphereLineQuotient n ↦ TangentSpace P q) :=
      ⟨(metric n c hc).toRiemannianMetric⟩
    ⇑(cylindricalEndIsometry n ha c hc) = cylindricalEndDiffeomorph n ha := (rfl)

@[simp]
theorem coe_cylindricalEndIsometry_symm :
    letI : RiemannianBundle (fun p : Cyl ↦ TangentSpace P p) :=
      ⟨(coverMetric n c hc).toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : SphereLineQuotient n ↦ TangentSpace P q) :=
      ⟨(metric n c hc).toRiemannianMetric⟩
    ⇑(cylindricalEndIsometry n ha c hc).symm = (cylindricalEndDiffeomorph n ha).symm :=
  letI : RiemannianBundle (fun p : Cyl ↦ TangentSpace P p) :=
    ⟨(coverMetric n c hc).toRiemannianMetric⟩
  letI : RiemannianBundle (fun q : SphereLineQuotient n ↦ TangentSpace P q) :=
    ⟨(metric n c hc).toRiemannianMetric⟩
  RiemannianIsometry.coe_symm (cylindricalEndIsometry n ha c hc)

end TauCeti.SphereLineQuotient
