/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import TauCeti.Topology.ContinuousMap.UnparametrizedMap
import TauCeti.Geometry.Symplectic.Manifold.Sphere.ProductCurve

/-!
# Moduli spaces of pseudoholomorphic spheres of a given area

Let `ω` be a closed two-form on a closed manifold `M` and `J` an almost complex structure on `M`.
The Möbius group `PSL(2, ℂ)` acts by reparametrization on the nonconstant `J`-holomorphic spheres
`u : OnePoint ℂ → M`, and preserves their area, the integral of `ω` over the class of `u`. This file
defines the moduli spaces of unparametrized `J`-holomorphic spheres of area `a`
(`TauCeti.SmoothTwoForm.areaSphereModuli`) and of such spheres with one marked point
(`TauCeti.SmoothTwoForm.areaMarkedSphereModuli`), as subsets of the orbit spaces
`TauCeti.UnparametrizedMap` and `TauCeti.MarkedUnparametrizedMap` of continuous spheres, with the
quotient of the topology of uniform convergence. Their compactness when `a` is the minimal area is
in `TauCeti.Geometry.Symplectic.Floer.Compactness.MinimalArea.Moduli`.

## Main definitions

* `TauCeti.SmoothTwoForm.areaMarkedSphereModuli`, `TauCeti.SmoothTwoForm.areaSphereModuli`: the
  one-marked and the unmarked moduli space of `J`-holomorphic spheres of area `a`.

## Main results

* `TauCeti.SmoothTwoForm.mem_areaSphereModuli_iff`: membership means that some representative is
  smooth, `J`-holomorphic and of area `a`.
* `TauCeti.SmoothTwoForm.mk_mem_areaSphereModuli`,
  `TauCeti.SmoothTwoForm.mk_mem_areaMarkedSphereModuli`: the class of a smooth `J`-holomorphic
  sphere of area `a` is in the moduli space.
* `TauCeti.SmoothTwoForm.mk_mem_areaMarkedSphereModuli_iff`,
  `TauCeti.SmoothTwoForm.mk_mem_areaSphereModuli_iff`: for a closed form, membership is a condition
  on any representative.
* `TauCeti.SmoothTwoForm.forget_mem_areaSphereModuli_iff`: the one-marked moduli space is the full
  preimage of the unmarked one under forgetting the marked point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Sections 4.6–4.7 and 9.3.
-/

public section

noncomputable section

open Filter Function OnePoint Set Topology
open scoped Manifold MatrixGroups TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

attribute [local instance] Complex.finrank_real_complex_fact

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M] {ω : SmoothTwoForm I M}
  {J : SmoothAlmostComplexStructure I M} {a : ℝ}

/-! ### The moduli spaces -/

/-- **The moduli space of unparametrized pseudoholomorphic spheres of area `a`**, represented by the
nonconstant smooth `J`-holomorphic spheres `u : OnePoint ℂ → M` over whose class the integral of the
two-form `ω` is `a`. -/
def areaSphereModuli (ω : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) (a : ℝ) :
    Set (UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M) :=
  {x | ∃ u : NonconstantMap (OnePoint ℂ) M, Quotient.mk _ u = x ∧ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u ∧
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
    sphereIntegral ω.val (u ∞)
      (HomotopyGroup.map u.toContinuousMap rfl ⟦riemannSphereSquare⟧) = a}

/-- **The one-marked moduli space of pseudoholomorphic spheres of area `a`.** For a two-form `ω` and
an almost complex structure `J` on `M`, the one-marked unparametrized spheres whose underlying
unparametrized sphere lies in `ω.areaSphereModuli J a`: the classes `[u, z]` of a nonconstant smooth
`J`-holomorphic sphere `u : OnePoint ℂ → M` over whose class the integral of `ω` is `a`, with a
marked point `z`. -/
def areaMarkedSphereModuli (ω : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M) (a : ℝ) :
    Set (MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M) :=
  MarkedUnparametrizedMap.forget ⁻¹' ω.areaSphereModuli J a

/-- **Membership in the moduli space.** An unparametrized sphere lies in `ω.areaSphereModuli J a`
exactly when it is the class of a nonconstant smooth `J`-holomorphic sphere of area `a`. For a
closed form `ω`, every representative is then such a sphere
(`TauCeti.SmoothTwoForm.mk_mem_areaSphereModuli_iff`). -/
theorem mem_areaSphereModuli_iff {x : UnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M} :
    x ∈ ω.areaSphereModuli J a ↔ ∃ u : NonconstantMap (OnePoint ℂ) M, Quotient.mk _ u = x ∧
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
      sphereIntegral ω.val (u ∞)
        (HomotopyGroup.map u.toContinuousMap rfl ⟦riemannSphereSquare⟧) = a :=
  Iff.rfl

/-- The class of a nonconstant smooth `J`-holomorphic sphere `u` of area `a` lies in
`ω.areaSphereModuli J a`. -/
theorem mk_mem_areaSphereModuli {u : NonconstantMap (OnePoint ℂ) M}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (ha : sphereIntegral ω.val (u ∞)
      (HomotopyGroup.map u.toContinuousMap rfl ⟦riemannSphereSquare⟧) = a) :
    Quotient.mk _ u ∈ ω.areaSphereModuli J a :=
  ⟨u, rfl, hu, hhol, ha⟩

/-- The class of a nonconstant smooth `J`-holomorphic sphere `u` of area `a` with any marked point
`z` lies in `ω.areaMarkedSphereModuli J a`. -/
theorem mk_mem_areaMarkedSphereModuli {u : NonconstantMap (OnePoint ℂ) M} {z : OnePoint ℂ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u)
    (ha : sphereIntegral ω.val (u ∞)
      (HomotopyGroup.map u.toContinuousMap rfl ⟦riemannSphereSquare⟧) = a) :
    Quotient.mk _ (u, z) ∈ ω.areaMarkedSphereModuli J a := by
  rw [areaMarkedSphereModuli, mem_preimage, MarkedUnparametrizedMap.forget_mk]
  exact mk_mem_areaSphereModuli hu hhol ha

/-- **Membership in the moduli space is a condition on any representative.** For a closed form `ω`,
the class of a nonconstant sphere `u` lies in `ω.areaSphereModuli J a` exactly when `u` itself is
smooth, `J`-holomorphic and of area `a`. -/
theorem mk_mem_areaSphereModuli_iff (hω : ω.IsClosed) {u : NonconstantMap (OnePoint ℂ) M} :
    Quotient.mk _ u ∈ ω.areaSphereModuli J a ↔ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
      sphereIntegral ω.val (u ∞)
        (HomotopyGroup.map u.toContinuousMap rfl ⟦riemannSphereSquare⟧) = a := by
  refine ⟨?_, fun h ↦ mk_mem_areaSphereModuli h.1 h.2.1 h.2.2⟩
  rintro ⟨v, hvu, hv, hhol, ha⟩
  obtain ⟨g, hg⟩ : v ∈ MulAction.orbit PSL(2, ℂ) u := Quotient.exact hvu
  obtain ⟨⟨u, hu⟩, hnc⟩ := u
  obtain ⟨g, rfl⟩ : ∃ g : PSL(2, ℂ), u = v ∘ (g • ·) :=
    MarkedUnparametrizedMap.exists_coe_eq_comp_smul_of_mk_eq_mk (z := ∞) (w := g • ∞)
      (Quotient.sound ⟨g, Prod.ext hg rfl⟩)
  exact ⟨hv.comp (contMDiff_const_smul g), hhol.comp_smul g,
    (sphereIntegral_comp_smul hω hv g).trans ha⟩

/-- **Membership in the one-marked moduli space is a condition on any representative.** For a closed
form `ω`, the class of a marked sphere `(u, z)` lies in `ω.areaMarkedSphereModuli J a` exactly when
`u` itself is smooth, `J`-holomorphic and of area `a`. -/
theorem mk_mem_areaMarkedSphereModuli_iff (hω : ω.IsClosed) {u : NonconstantMap (OnePoint ℂ) M}
    {z : OnePoint ℂ} :
    Quotient.mk _ (u, z) ∈ ω.areaMarkedSphereModuli J a ↔ ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) u ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
      sphereIntegral ω.val (u ∞)
        (HomotopyGroup.map u.toContinuousMap rfl ⟦riemannSphereSquare⟧) = a := by
  rw [areaMarkedSphereModuli, mem_preimage, MarkedUnparametrizedMap.forget_mk,
    mk_mem_areaSphereModuli_iff hω]

/-- **The one-marked moduli space is the full preimage of the unmarked one.** A one-marked
unparametrized sphere lies in `ω.areaMarkedSphereModuli J a` exactly when the unparametrized sphere
obtained by forgetting its marked point lies in `ω.areaSphereModuli J a`. -/
@[simp]
theorem forget_mem_areaSphereModuli_iff
    {x : MarkedUnparametrizedMap PSL(2, ℂ) (OnePoint ℂ) M} :
    MarkedUnparametrizedMap.forget x ∈ ω.areaSphereModuli J a ↔
      x ∈ ω.areaMarkedSphereModuli J a :=
  Iff.rfl

/-- Forgetting the marked point carries the one-marked moduli space onto the unmarked one. -/
@[simp]
theorem image_forget_areaMarkedSphereModuli :
    MarkedUnparametrizedMap.forget '' ω.areaMarkedSphereModuli J a = ω.areaSphereModuli J a :=
  image_preimage_eq _ MarkedUnparametrizedMap.forget_surjective

end TauCeti.SmoothTwoForm
