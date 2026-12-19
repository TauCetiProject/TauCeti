/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.Cap.Grading
public import TauCeti.Geometry.Symplectic.Floer.Cap.RelativeChern.Basic

/-!
# The relative first Chern number of a capped cylinder or pair of pants at cap classes

Let `(M, σ)` be a manifold with a fiberwise nondegenerate two-form taming an almost complex
structure `J`, and let `ω`, `c` be homomorphisms on `H₂(M; ℤ)` defining the spherical period group
`Γ = SphericalPeriodGroup ω c`, with `c` the first Chern number of `σ` on the Hurewicz classes of
spheres. Capped Hamiltonian Floer theory records a cylinder or a pair of pants relative to cap
classes of its ends (`TauCeti.Floer.SphericalCapClass`) by its class in `Γ`: for a pair of pants
`P` with output `γ₀` and inputs `γ₁`, `γ₂` and cap classes `q₀`, `q₁`, `q₂`, the class
`A = productClass (SphericalCapClass.pantsGlue P) q₁ q₂ q₀ = q₀ -ᵥ pantsGlue P q₁ q₂`, and for a
cylinder from `γ₁` to `γ₂` with cap classes `q₁`, `q₂` the class
`cylinderClass (SphericalCapClass.glue w) q₂ q₁ = q₁ -ᵥ glue w q₂`. The index of the linearized
Floer operator along such a map, computed in unitary frames `χ` along its ends, is a combination of
twice the relative first Chern number `c₁^χ` (`TauCeti.cylinderClutchingNumber`) and of the
Conley–Zehnder indices `CZ^χ` of the linearized flows along the ends read in those frames
(`TauCeti.SmoothTwoForm.frameConleyZehnderIndex`). This file expresses both in terms of the cap
classes, when the frames extend over smooth based caps of the ends.

* **The class.** The first Chern number of the class of a capped cylinder or pair of pants is
  minus its relative first Chern number relative to frames along its ends which extend over the
  caps
  (`TauCeti.Floer.IsSmoothBasedHomotopy.chern_cylinderClass_glue_mk_eq_neg_cylinderClutchingNumber`,
  `TauCeti.Floer.IsSmoothBasedHomotopy.chern_productClass_pantsGlue_mk_eq_neg_cylinderClutchingNumber`).
  This is the identity for raw caps of
  `TauCeti.Geometry.Symplectic.Floer.Cap.RelativeChern.Basic` read at cap classes: the class is
  `q₀ -ᵥ pantsGlue P q₁ q₂`, the opposite of the sphere `pantsGlue P D₁ D₂ -ᵥ D₀` of the raw
  identity.
* **The index in frames over the caps.** When the frames over the caps are moreover symplectic
  frames carrying `Im ⟪·, ·⟫_ℂ` to `σ`, their restrictions read the Conley–Zehnder indices of the
  capped orbits (`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_eq`). So for a pair of pants,
  with `Φᵢ` continuous families of linear maps along the three loops preserving `σ`, such as the
  linearized flows along the asymptotic orbits,

  `2 c₁^χ(w) + CZ^χ(Φ₁) + CZ^χ(Φ₂) - CZ^χ(Φ₀) = CZ(q₁) + CZ(q₂) - CZ(q₀) - 2 c₁(A)`

  (`TauCeti.Floer.IsSmoothBasedHomotopy.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq_add_sub_sub_two_mul_chern`),
  with `CZ(qᵢ)` the Conley–Zehnder index of the cap class `qᵢ`
  (`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex`), whose nearest integer is its grading.
  For a cylinder, `2 c₁^χ(w) + CZ^χ(Φ₂) - CZ^χ(Φ₁) = CZ(q₂) - CZ(q₁) - 2 c₁(A)`
  (`TauCeti.Floer.IsSmoothBasedHomotopy.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq_sub_sub_two_mul_chern`).

For the cylinder, the left-hand side is the combination `2 c₁^χ + CZ^χ(Φ₂) - CZ^χ(Φ₁)` which does
not change when the unitary frames along the ends are replaced by others
(`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq`), here
read in frames which extend over the caps. For the pair of pants, the left-hand side is only the
analogue of the frame-invariant end-split combination of
`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq`:
there the indices of `Φ₁`, `Φ₂` are read in restrictions of one frame along the end `s = 1`, split
by reparametrizations `a`, `b` into the two inputs, whereas here the frame along that end is the
frame `TauCeti.loopwiseTrans` of the input cap frames along the collared concatenation, and the
indices of `Φ₁`, `Φ₂` are read in the cap frames along `γ₁`, `γ₂`. Identifying the two
combinations is not proved here.

The right-hand sides do not depend on the choice of cap classes: recapping an end by `B ∈ Γ`
lowers its index by `2 c₁(B)` (`TauCeti.Floer.SphericalCapClass.conleyZehnderIndex_vadd`) and moves
the class `A` by `± B` (for the pair of pants `TauCeti.Floer.productClass_vadd_out`,
`TauCeti.Floer.productClass_vadd_fst`, `TauCeti.Floer.productClass_vadd_snd`; for the cylinder
`TauCeti.Floer.cylinderClass_vadd_out`, `TauCeti.Floer.cylinderClass_vadd_in`), and the two
changes cancel.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the relative first Chern number by clutching) and Section 12.1 (the grading of
  capped periodic orbits).
* C. Wendl, *Lectures on Symplectic Field Theory*, arXiv:1612.01009 (the relative first Chern
  number `c₁^τ` relative to asymptotic trivializations and the Riemann–Roch formula for punctured
  surfaces).
-/

public section

noncomputable section

open Bundle Set Module CategoryTheory AlgebraicTopology HomotopyGroup
open scoped Manifold Topology.Homotopy

namespace TauCeti.Floer

open SmoothTwoForm

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  [PathConnectedSpace M] {J : SmoothAlmostComplexStructure I M}
  {σ : SmoothTwoForm I M} {x : M} {γ₀ γ₁ γ₂ : Ω M x} {w u₀ u₁ u₂ : ℝ × ℝ → M}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-! ### The class of a capped cylinder or pair of pants -/

section Class

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- **The class of a capped cylinder at cap classes.** Let `w` be a smooth based homotopy from a
loop `γ₁` to a loop `γ₂` at `x`, and let `u₁`, `u₂` be smooth based caps of the two loops, in a
manifold with a fiberwise nondegenerate two-form `σ` taming an almost complex structure `J`, with
frames `χ₁`, `χ₂` over the caps as in
`TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_comp_vsub_eq_cylinderClutchingNumber`, and let
`c` be the first Chern number on spherical classes. Then the first Chern number of the class
`cylinderClass (SphericalCapClass.glue w) q₂ q₁` of the cylinder relative to the cap classes `q₁`,
`q₂` of the caps is minus the relative first Chern number of `(TM, J)` along the cylinder relative
to the restrictions `ρ₀`, `ρ₁` of the frames to its ends. -/
theorem IsSmoothBasedHomotopy.chern_cylinderClass_glue_mk_eq_neg_cylinderClutchingNumber
    (h : σ.IsNondegenerate) (hJ : σ.Tames J)
    (hc : ∀ a, c (hurewiczIntHom M x 1 a) = h.firstChernHom x a)
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (hu₁ : IsSmoothBasedCap I γ₁ u₁)
    (hu₂ : IsSmoothBasedCap I γ₂ u₂) [Nonempty (RawCap γ₁)]
    {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)} {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₁ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₁ q.1, χ₁ q.1 q.2⟩ : TangentBundle I M))
    (hχ₂ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₂ q.1, χ₂ q.1 q.2⟩ : TangentBundle I M))
    (hχ₁J : ∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v))
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    {κ : C(Fin 2 → unitInterval, M)} (hκ : ∀ y, κ y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![0, t])} {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![1, t])}
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J.toContMDiff 0 (κ ![0, t]) (ρ₀ t v))
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J.toContMDiff 0 (κ ![1, t]) (ρ₁ t v))
    (hρ₀ : ∀ t v, ρ₀ t v = χ₁ (0, t) v) (hρ₁ : ∀ t v, ρ₁ t v = χ₂ (0, t) v) :
    PeriodGroup.chern _ _ (cylinderClass (SphericalCapClass.glue hw.homotopyClass)
        (SphericalCapClass.mk ω c hu₂.homotopyClass) (SphericalCapClass.mk ω c hu₁.homotopyClass)) =
      -cylinderClutchingNumber κ (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t))
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t)) := by
  rw [cylinderClass_def, SphericalCapClass.glue_mk, SphericalCapClass.mk_vsub_mk,
    SphericalPeriodGroup.chern_ofHomotopyGroup, hc, ← neg_vsub_eq_vsub_rev, map_neg,
    hw.firstChernHom_comp_vsub_eq_cylinderClutchingNumber h hJ hu₁ hu₂ hχ₁ hχ₂ hχ₁J hχ₂J hχ₁₀
      hχ₂₀ hκ hρ₀J hρ₁J hρ₀ hρ₁]

/-- **The class of a capped pair of pants at cap classes.** Let `w` be a smooth pair of pants with
output `γ₀` and inputs `γ₁`, `γ₂` at `x`, a smooth based homotopy from `γ₀` to the collared
concatenation of `γ₁` and `γ₂` whose class as a pair of pants is
`P = w.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)`, and let `u₀`, `u₁`, `u₂` be smooth based
caps of the three loops, in a manifold with a fiberwise nondegenerate two-form `σ` taming an almost
complex structure `J`, with frames `χ₀`, `χ₁`, `χ₂` over the caps and frames `ρ₀`, `ρ₁` along the
ends as in
`TauCeti.Floer.IsSmoothBasedHomotopy.firstChernHom_pantsGlue_vsub_eq_cylinderClutchingNumber`, and
let `c` be the first Chern number on spherical classes. Then the first Chern number of the class
`productClass (SphericalCapClass.pantsGlue P) q₁ q₂ q₀` of the pair of pants relative to the cap
classes `q₀`, `q₁`, `q₂` of the caps is minus the relative first Chern number of `(TM, J)` along the
pair of pants relative to `ρ₀` and `ρ₁`. -/
theorem IsSmoothBasedHomotopy.chern_productClass_pantsGlue_mk_eq_neg_cylinderClutchingNumber
    (h : σ.IsNondegenerate) (hJ : σ.Tames J)
    (hc : ∀ a, c (hurewiczIntHom M x 1 a) = h.firstChernHom x a)
    (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w) (hu₀ : IsSmoothBasedCap I γ₀ u₀)
    (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂) [Nonempty (RawCap γ₀)]
    {χ₀ : ∀ z, G ≃L[ℝ] TangentSpace I (u₀ z)} {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₀ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₀ q.1, χ₀ q.1 q.2⟩ : TangentBundle I M))
    (hχ₁ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₁ q.1, χ₁ q.1 q.2⟩ : TangentBundle I M))
    (hχ₂ : Continuous fun q : (ℝ × ℝ) × G ↦ (⟨u₂ q.1, χ₂ q.1 q.2⟩ : TangentBundle I M))
    (hχ₀J : ∀ z v, χ₀ z (Complex.I • v) = J (u₀ z) (χ₀ z v))
    (hχ₁J : ∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v))
    (hχ₀₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₀ (s, t) v = χ₀ (1, 0) v)
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    (hχ₁₂ : ∀ v, χ₁ (1, 0) v = χ₂ (1, 0) v)
    {κ : C(Fin 2 → unitInterval, M)} (hκ : ∀ y, κ y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![0, t])} {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![1, t])}
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J.toContMDiff 0 (κ ![0, t]) (ρ₀ t v))
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J.toContMDiff 0 (κ ![1, t]) (ρ₁ t v))
    (hρ₀ : ∀ t v, ρ₀ t v = χ₀ (0, t) v)
    (hρ₁ : ∀ t v, ρ₁ t v = TauCeti.loopwiseTrans (M := G ≃L[ℝ] E) (fun z ↦ χ₁ z)
      (fun z ↦ χ₂ z) (0, t) v) :
    PeriodGroup.chern _ _ (productClass
        (SphericalCapClass.pantsGlue (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)))
        (SphericalCapClass.mk ω c hu₁.homotopyClass) (SphericalCapClass.mk ω c hu₂.homotopyClass)
        (SphericalCapClass.mk ω c hu₀.homotopyClass)) =
      -cylinderClutchingNumber κ (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t))
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t)) := by
  rw [productClass_def, SphericalCapClass.pantsGlue_mk, SphericalCapClass.mk_vsub_mk,
    SphericalPeriodGroup.chern_ofHomotopyGroup, hc, ← neg_vsub_eq_vsub_rev, map_neg,
    hw.firstChernHom_pantsGlue_vsub_eq_cylinderClutchingNumber h hJ hu₀ hu₁ hu₂ hχ₀ hχ₁ hχ₂ hχ₀J
      hχ₁J hχ₂J hχ₀₀ hχ₁₀ hχ₂₀ hχ₁₂ hκ hρ₀J hρ₁J hρ₀ hρ₁]

end Class

/-! ### The index in frames over the caps -/

section Index

namespace IsSmoothBasedHomotopy

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- **The index of a capped cylinder in frames over the caps.** Let `w` be a smooth based homotopy
from a loop `γ₁` to a loop `γ₂` at `x`, and let `u₁`, `u₂` be smooth based caps of the two loops,
in a manifold with a fiberwise nondegenerate two-form `σ` taming an almost complex structure `J`.
Let `χ₁`, `χ₂` be symplectic frames over the caps carrying `Im ⟪·, ·⟫_ℂ` to `σ`, complex linear for
`J` and constant on the three edges of the unit square where the caps are at the base point, and
let `Φ₁`, `Φ₂` be continuous families of linear maps along the two loops preserving `σ`. Then
twice the relative first Chern number of `(TM, J)` along the cylinder relative to the restrictions
`ρ₀`, `ρ₁` of the frames to its ends, plus the Conley–Zehnder index of `Φ₂` read in the restriction
of `χ₂`, minus that of `Φ₁` read in the restriction of `χ₁`, is `CZ(q₂) - CZ(q₁) - 2 c₁(A)`, for the
cap classes `q₁`, `q₂` of the caps and the class `A` of the cylinder relative to them. -/
theorem two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq_sub_sub_two_mul_chern
    (h : σ.IsNondegenerate) (hJ : σ.Tames J)
    (hc : ∀ a, c (hurewiczIntHom M x 1 a) = h.firstChernHom x a)
    (hw : IsSmoothBasedHomotopy I γ₁ γ₂ w) (hu₁ : IsSmoothBasedCap I γ₁ u₁)
    (hu₂ : IsSmoothBasedCap I γ₂ u₂) [Nonempty (RawCap γ₁)]
    {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)} {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₁ χ₁)
    (hχ₂ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₂ χ₂)
    (hχ₁J : ∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v))
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    {κ : C(Fin 2 → unitInterval, M)} (hκ : ∀ y, κ y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![0, t])} {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![1, t])}
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J.toContMDiff 0 (κ ![0, t]) (ρ₀ t v))
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J.toContMDiff 0 (κ ![1, t]) (ρ₁ t v))
    (hρ₀ : ∀ t v, ρ₀ t v = χ₁ (0, t) v) (hρ₁ : ∀ t v, ρ₁ t v = χ₂ (0, t) v)
    {Φ₁ : ∀ t, TangentSpace I (γ₁ 0) ≃L[ℝ] TangentSpace I (γ₁ t)}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (γ₁ 0) ↦
      (⟨γ₁ q.1, Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t u v, σ.eval₂ (γ₁ t) (Φ₁ t u) (Φ₁ t v) = σ.eval₂ (γ₁ 0) u v)
    {Φ₂ : ∀ t, TangentSpace I (γ₂ 0) ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hΦ₂ : Continuous fun q : unitInterval × TangentSpace I (γ₂ 0) ↦
      (⟨γ₂ q.1, Φ₂ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₂σ : ∀ t u v, σ.eval₂ (γ₂ t) (Φ₂ t u) (Φ₂ t v) = σ.eval₂ (γ₂ 0) u v) :
    2 * (cylinderClutchingNumber κ (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t))
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t)) : ℝ) +
        frameConleyZehnderIndex _ (hu₂.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ₂) hΦ₂
          hΦ₂σ -
        frameConleyZehnderIndex _ (hu₁.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ₁) hΦ₁
          hΦ₁σ =
      SphericalCapClass.conleyZehnderIndex h hc ⟨u₂, hu₂⟩ hΦ₂ hΦ₂σ
          (SphericalCapClass.mk ω c hu₂.homotopyClass) -
        SphericalCapClass.conleyZehnderIndex h hc ⟨u₁, hu₁⟩ hΦ₁ hΦ₁σ
          (SphericalCapClass.mk ω c hu₁.homotopyClass) -
        2 * (PeriodGroup.chern _ _ (cylinderClass (SphericalCapClass.glue hw.homotopyClass)
          (SphericalCapClass.mk ω c hu₂.homotopyClass)
          (SphericalCapClass.mk ω c hu₁.homotopyClass)) : ℝ) := by
  rw [hw.chern_cylinderClass_glue_mk_eq_neg_cylinderClutchingNumber h hJ hc hu₁ hu₂ hχ₁.continuous
      hχ₂.continuous hχ₁J hχ₂J hχ₁₀ hχ₂₀ hκ hρ₀J hρ₁J hρ₀ hρ₁,
    SphericalCapClass.conleyZehnderIndex_mk, SphericalCapClass.conleyZehnderIndex_mk,
    RawCap.conleyZehnderIndex_homotopyClass, RawCap.conleyZehnderIndex_homotopyClass,
    hu₁.conleyZehnderIndex_eq h hχ₁ hχ₁₀, hu₂.conleyZehnderIndex_eq h hχ₂ hχ₂₀]
  push_cast
  ring

/-- **The index of a capped pair of pants in frames over the caps.** Let `w` be a smooth pair of
pants with output `γ₀` and inputs `γ₁`, `γ₂` at `x`, whose class as a pair of pants is
`P = w.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)`, and let `u₀`, `u₁`, `u₂` be smooth based
caps of the three loops, in a manifold with a fiberwise nondegenerate two-form `σ` taming an almost
complex structure `J`. Let `χ₀`, `χ₁`, `χ₂` be symplectic frames over the caps carrying
`Im ⟪·, ·⟫_ℂ` to `σ`, complex linear for `J`, constant on the three edges of the unit square where
the caps are at the base point, the two input frames agreeing there, with `ρ₀`, `ρ₁` the frames
along the ends of the pair of pants that they induce, and let `Φ₀`, `Φ₁`, `Φ₂` be continuous
families of linear maps along the three loops preserving `σ`. Then twice the relative first Chern
number of `(TM, J)` along the pair of pants relative to `ρ₀` and `ρ₁`, plus the Conley–Zehnder
indices of `Φ₁` and `Φ₂` read in the restrictions of `χ₁` and `χ₂`, minus that of `Φ₀` read in the
restriction of `χ₀`, is `CZ(q₁) + CZ(q₂) - CZ(q₀) - 2 c₁(A)`, for the cap classes `qᵢ` of the caps
and the class `A = productClass (SphericalCapClass.pantsGlue P) q₁ q₂ q₀` of the pair of pants
relative to them. -/
theorem
    two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq_add_sub_sub_two_mul_chern
    (h : σ.IsNondegenerate) (hJ : σ.Tames J)
    (hc : ∀ a, c (hurewiczIntHom M x 1 a) = h.firstChernHom x a)
    (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ₂) w) (hu₀ : IsSmoothBasedCap I γ₀ u₀)
    (hu₁ : IsSmoothBasedCap I γ₁ u₁) (hu₂ : IsSmoothBasedCap I γ₂ u₂) [Nonempty (RawCap γ₀)]
    {χ₀ : ∀ z, G ≃L[ℝ] TangentSpace I (u₀ z)} {χ₁ : ∀ z, G ≃L[ℝ] TangentSpace I (u₁ z)}
    {χ₂ : ∀ z, G ≃L[ℝ] TangentSpace I (u₂ z)}
    (hχ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₀ χ₀)
    (hχ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₁ χ₁)
    (hχ₂ : IsSymplecticFrame σ (imInnerSymplecticForm G) u₂ χ₂)
    (hχ₀J : ∀ z v, χ₀ z (Complex.I • v) = J (u₀ z) (χ₀ z v))
    (hχ₁J : ∀ z v, χ₁ z (Complex.I • v) = J (u₁ z) (χ₁ z v))
    (hχ₂J : ∀ z v, χ₂ z (Complex.I • v) = J (u₂ z) (χ₂ z v))
    (hχ₀₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₀ (s, t) v = χ₀ (1, 0) v)
    (hχ₁₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₁ (s, t) v = χ₁ (1, 0) v)
    (hχ₂₀ : ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → (s = 1 ∨ t = 0 ∨ t = 1) → ∀ v,
      χ₂ (s, t) v = χ₂ (1, 0) v)
    (hχ₁₂ : ∀ v, χ₁ (1, 0) v = χ₂ (1, 0) v)
    {κ : C(Fin 2 → unitInterval, M)} (hκ : ∀ y, κ y = w (y 0, y 1))
    {ρ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![0, t])} {ρ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (κ ![1, t])}
    (hρ₀J : ∀ t v, ρ₀ t (Complex.I • v) = J.toContMDiff 0 (κ ![0, t]) (ρ₀ t v))
    (hρ₁J : ∀ t v, ρ₁ t (Complex.I • v) = J.toContMDiff 0 (κ ![1, t]) (ρ₁ t v))
    (hρ₀ : ∀ t v, ρ₀ t v = χ₀ (0, t) v)
    (hρ₁ : ∀ t v, ρ₁ t v = TauCeti.loopwiseTrans (M := G ≃L[ℝ] E) (fun z ↦ χ₁ z)
      (fun z ↦ χ₂ z) (0, t) v)
    {Φ₀ : ∀ t, TangentSpace I (γ₀ 0) ≃L[ℝ] TangentSpace I (γ₀ t)}
    (hΦ₀ : Continuous fun q : unitInterval × TangentSpace I (γ₀ 0) ↦
      (⟨γ₀ q.1, Φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₀σ : ∀ t u v, σ.eval₂ (γ₀ t) (Φ₀ t u) (Φ₀ t v) = σ.eval₂ (γ₀ 0) u v)
    {Φ₁ : ∀ t, TangentSpace I (γ₁ 0) ≃L[ℝ] TangentSpace I (γ₁ t)}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (γ₁ 0) ↦
      (⟨γ₁ q.1, Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t u v, σ.eval₂ (γ₁ t) (Φ₁ t u) (Φ₁ t v) = σ.eval₂ (γ₁ 0) u v)
    {Φ₂ : ∀ t, TangentSpace I (γ₂ 0) ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hΦ₂ : Continuous fun q : unitInterval × TangentSpace I (γ₂ 0) ↦
      (⟨γ₂ q.1, Φ₂ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₂σ : ∀ t u v, σ.eval₂ (γ₂ t) (Φ₂ t u) (Φ₂ t v) = σ.eval₂ (γ₂ 0) u v) :
    2 * (cylinderClutchingNumber κ (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₀ t) (hρ₀J t))
        (fun t ↦ (J.toContMDiff 0).complexFrame (ρ₁ t) (hρ₁J t)) : ℝ) +
        frameConleyZehnderIndex _ (hu₁.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ₁) hΦ₁
          hΦ₁σ +
        frameConleyZehnderIndex _ (hu₂.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ₂) hΦ₂
          hΦ₂σ -
        frameConleyZehnderIndex _ (hu₀.isSymplecticFrame_apply_zero_of_isSymplecticFrame hχ₀) hΦ₀
          hΦ₀σ =
      SphericalCapClass.conleyZehnderIndex h hc ⟨u₁, hu₁⟩ hΦ₁ hΦ₁σ
          (SphericalCapClass.mk ω c hu₁.homotopyClass) +
        SphericalCapClass.conleyZehnderIndex h hc ⟨u₂, hu₂⟩ hΦ₂ hΦ₂σ
          (SphericalCapClass.mk ω c hu₂.homotopyClass) -
        SphericalCapClass.conleyZehnderIndex h hc ⟨u₀, hu₀⟩ hΦ₀ hΦ₀σ
          (SphericalCapClass.mk ω c hu₀.homotopyClass) -
        2 * (PeriodGroup.chern _ _ (productClass
          (SphericalCapClass.pantsGlue (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)))
          (SphericalCapClass.mk ω c hu₁.homotopyClass)
          (SphericalCapClass.mk ω c hu₂.homotopyClass)
          (SphericalCapClass.mk ω c hu₀.homotopyClass)) : ℝ) := by
  rw [hw.chern_productClass_pantsGlue_mk_eq_neg_cylinderClutchingNumber h hJ hc hu₀ hu₁ hu₂
      hχ₀.continuous hχ₁.continuous hχ₂.continuous hχ₀J hχ₁J hχ₂J hχ₀₀ hχ₁₀ hχ₂₀ hχ₁₂ hκ hρ₀J
      hρ₁J hρ₀ hρ₁,
    SphericalCapClass.conleyZehnderIndex_mk, SphericalCapClass.conleyZehnderIndex_mk,
    SphericalCapClass.conleyZehnderIndex_mk, RawCap.conleyZehnderIndex_homotopyClass,
    RawCap.conleyZehnderIndex_homotopyClass, RawCap.conleyZehnderIndex_homotopyClass,
    hu₀.conleyZehnderIndex_eq h hχ₀ hχ₀₀, hu₁.conleyZehnderIndex_eq h hχ₁ hχ₁₀,
    hu₂.conleyZehnderIndex_eq h hχ₂ hχ₂₀]
  push_cast
  ring

end IsSmoothBasedHomotopy

end Index

end TauCeti.Floer
