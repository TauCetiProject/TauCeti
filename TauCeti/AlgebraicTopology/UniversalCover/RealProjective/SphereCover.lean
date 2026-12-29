/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Signs
public import TauCeti.LinearAlgebra.Projectivization.Signs
import TauCeti.LinearAlgebra.LinearEquiv.Range

/-!
# The double cover of the real projectivization by the sphere

The unit sphere double covers the projectivization, `Sⁿ → ℙ(ℝⁿ⁺¹)`, `v ↦ [v]`
(`TauCeti.RealProjectiveSpace.sphereProjectivizationCover`): it is the antipodal quotient
`TauCeti.RealProjectiveSpace.mk` followed by the identification
`TauCeti.RealProjectiveSpace.homeomorphProjectivization`. Its fibre over a line is the pair of unit
vectors spanning it, swapped by the antipode `TauCeti.RealProjectiveSpace.fiberNeg`. It is the
quotient covering of the action of `ℤˣ`, the antipode is the action of `-1`, and so monodromy
commutes with the antipode (`TauCeti.RealProjectiveSpace.monodromy_fiberNeg`).

Negating a coordinate of the unit vectors (`TauCeti.RealProjectiveSpace.sphereReflection`) lifts
the reflection of the projectivization negating that homogeneous coordinate
(`TauCeti.RealProjectiveSpace.sphereProjectivizationCover_sphereReflection`). It fixes the unit
vectors on the other coordinate lines and negates those on its own.

## Main definitions

* `TauCeti.RealProjectiveSpace.sphereProjectivizationCover`: the double cover `Sⁿ → ℙ(ℝⁿ⁺¹)`.
* `TauCeti.RealProjectiveSpace.fiberNeg`: the antipode of its fibres.
* `TauCeti.RealProjectiveSpace.permutationLocalSystemSubmoduleEquiv`: the chains on a fibre whose
  coefficient at the antipode of `e` is `s` times the one at `e` are parametrised by the latter.
* `TauCeti.RealProjectiveSpace.sphereReflection`: negating a coordinate of a unit vector.

## Main results

* `TauCeti.RealProjectiveSpace.isQuotientCoveringMap_sphereProjectivizationCover`: it is the
  quotient covering of the antipodal action of `ℤˣ`.
* `TauCeti.RealProjectiveSpace.eq_or_eq_fiberNeg`: its fibre over a line is a unit vector and its
  antipode.
* `TauCeti.RealProjectiveSpace.eq_single_add_single_fiberNeg`,
  `TauCeti.RealProjectiveSpace.single_add_single_fiberNeg_eq_zero_iff`: a chain on that fibre is
  a combination of a unit vector and its antipode, with unique coefficients.
* `TauCeti.RealProjectiveSpace.monodromy_fiberNeg`: its monodromy commutes with the antipode.
* `TauCeti.RealProjectiveSpace.monodromyRepresentation_permutationLocalSystem_inv`: a loop acts on
  the chains on a fibre as its inverse does.
* `TauCeti.RealProjectiveSpace.permutationLocalSystemObjEquiv_transport_fiberNeg_monodromy`:
  transport of chains on the fibres is compatible with the antipode.
* `TauCeti.RealProjectiveSpace.sphereReflection_eq_self_of_ne`,
  `TauCeti.RealProjectiveSpace.sphereReflection_eq_neg`: the sphere reflection on the unit vectors
  spanning a coordinate line.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.3 (the two-sheeted
  cover `Sⁿ → ℝℙⁿ`).
-/

public section

open Function Metric
open scoped LinearAlgebra.Projectivization

namespace TauCeti.RealProjectiveSpace

variable (n : ℕ)

/-- The double cover `Sⁿ → ℙ(ℝⁿ⁺¹)` of the projectivization by the unit sphere, sending a unit
vector to its line: the antipodal quotient `TauCeti.RealProjectiveSpace.mk` followed by
`TauCeti.RealProjectiveSpace.homeomorphProjectivization`. -/
noncomputable def sphereProjectivizationCover :
    TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ⟶
      TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)) :=
  TopCat.ofHom ((homeomorphProjectivization n).toContinuousMap.comp ⟨mk n, continuous_mk n⟩)

/-- The double cover is the antipodal quotient followed by the identification of the quotient
with the projectivization. -/
theorem coe_sphereProjectivizationCover :
    ⇑(sphereProjectivizationCover n) = homeomorphProjectivization n ∘ mk n :=
  (rfl)

/-- The double cover sends a unit vector to the line of its coordinates. -/
@[simp]
theorem sphereProjectivizationCover_apply (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereProjectivizationCover n v =
      Projectivization.mk ℝ (WithLp.ofLp v.val) (by
        simpa using (ne_zero_of_mem_unit_sphere v : (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0)) :=
  homeomorphProjectivization_mk n v

/-- The double cover is the quotient covering of the antipodal action of `ℤˣ` on the sphere. -/
theorem isQuotientCoveringMap_sphereProjectivizationCover :
    IsQuotientCoveringMap (sphereProjectivizationCover n) ℤˣ := by
  rw [coe_sphereProjectivizationCover]
  exact (isQuotientCoveringMap_mk n).homeomorph_comp (homeomorphProjectivization n)

/-- The sphere is a covering space of the projectivization. -/
theorem isCoveringMap_sphereProjectivizationCover :
    IsCoveringMap (sphereProjectivizationCover n) :=
  (isQuotientCoveringMap_sphereProjectivizationCover n).isCoveringMap

/-- Antipodal unit vectors span the same line. -/
@[simp]
theorem sphereProjectivizationCover_neg (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereProjectivizationCover n (-v) = sphereProjectivizationCover n v := by
  rw [coe_sphereProjectivizationCover, comp_apply, comp_apply, mk_neg]

variable {n}

/-- The antipode `v ↦ -v` on the fibre of the double cover over a line. -/
noncomputable def fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    sphereProjectivizationCover n ⁻¹' {x} :=
  ⟨-e, (sphereProjectivizationCover_neg n e).trans e.property⟩

@[simp]
theorem coe_fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    (fiberNeg e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = -e :=
  (rfl)

@[simp]
theorem fiberNeg_fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    fiberNeg (fiberNeg e) = e :=
  Subtype.ext (neg_neg _)

/-- The antipode of the fibres is the action of `-1 : ℤˣ` on the fibres of the quotient
covering. -/
theorem fiberNeg_eq_neg_one_smul {x : ℙ ℝ (Fin (n + 1) → ℝ)}
    (e : sphereProjectivizationCover n ⁻¹' {x}) :
    letI := (isQuotientCoveringMap_sphereProjectivizationCover n).mulActionFiber x
    fiberNeg e = (-1 : ℤˣ) • e :=
  Subtype.ext (by simp)

/-- The antipode moves every point of a fibre of the double cover. -/
theorem fiberNeg_ne {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    fiberNeg e ≠ e :=
  fun h ↦ ne_neg_of_mem_unit_sphere ℝ e.val (congrArg Subtype.val h).symm

/-- No point of a fibre of the double cover is its own antipode. -/
theorem ne_fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) :
    e ≠ fiberNeg e :=
  (fiberNeg_ne e).symm

/-- **The fibre of the double cover is a unit vector and its antipode**: every point of the fibre
over a line is `e` or `-e`, for any point `e` of that fibre. -/
theorem eq_or_eq_fiberNeg {x : ℙ ℝ (Fin (n + 1) → ℝ)}
    (e e' : sphereProjectivizationCover n ⁻¹' {x}) : e' = e ∨ e' = fiberNeg e := by
  have h := (isQuotientCoveringMap_sphereProjectivizationCover n).fiberEquivGroup_smul_self e
    (e' := e')
  rcases Int.units_eq_one_or
    ((isQuotientCoveringMap_sphereProjectivizationCover n).fiberEquivGroup e e') with h₁ | h₁
  · rw [h₁, one_smul] at h
    exact Or.inl (Subtype.ext h.symm)
  · rw [h₁] at h
    refine Or.inr (Subtype.ext (h.symm.trans ?_))
    rw [fiberNeg_eq_neg_one_smul]
    rfl

/-- A chain on the fibre of the double cover over a line is a combination of a unit vector `e`
spanning the line and of its antipode. -/
theorem eq_single_add_single_fiberNeg {R : Type*} [AddCommMonoid R] {x : ℙ ℝ (Fin (n + 1) → ℝ)}
    (e : sphereProjectivizationCover n ⁻¹' {x}) (v : sphereProjectivizationCover n ⁻¹' {x} →₀ R) :
    v = Finsupp.single e (v e) + Finsupp.single (fiberNeg e) (v (fiberNeg e)) := by
  ext e'
  rcases eq_or_eq_fiberNeg e e' with rfl | rfl
  · simp [fiberNeg_ne e']
  · simp [ne_fiberNeg e]

/-- A combination of a unit vector and of its antipode vanishes only when both coefficients do. -/
theorem single_add_single_fiberNeg_eq_zero_iff {R : Type*} [AddCommMonoid R]
    {x : ℙ ℝ (Fin (n + 1) → ℝ)} (e : sphereProjectivizationCover n ⁻¹' {x}) (a b : R) :
    Finsupp.single e a + Finsupp.single (fiberNeg e) b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ by simp [h.1, h.2]⟩
  · simpa [Finsupp.single_apply, fiberNeg_ne e] using congrArg (· e) h
  · simpa [Finsupp.single_apply, ne_fiberNeg e] using congrArg (· (fiberNeg e)) h

/-- **Monodromy of the double cover commutes with the antipode**: the lift of a path from `-v` is
the negative of its lift from `v`. This is `IsQuotientCoveringMap.monodromy_smul` for `-1 : ℤˣ`. -/
theorem monodromy_fiberNeg {x y : ℙ ℝ (Fin (n + 1) → ℝ)} (γ : Path.Homotopic.Quotient x y)
    (e : sphereProjectivizationCover n ⁻¹' {x}) :
    (isCoveringMap_sphereProjectivizationCover n).monodromy γ (fiberNeg e) =
      fiberNeg ((isCoveringMap_sphereProjectivizationCover n).monodromy γ e) := by
  rw [fiberNeg_eq_neg_one_smul, fiberNeg_eq_neg_one_smul]
  exact (isQuotientCoveringMap_sphereProjectivizationCover n).monodromy_smul γ (-1) e

/-- **Loops act on the fibres of the double cover by involutions.** In the permutation local system
of `Sⁿ → ℙ(ℝⁿ⁺¹)`, a loop fixes or swaps the two unit vectors of a line, so it acts on their chains
as its inverse does. -/
theorem monodromyRepresentation_permutationLocalSystem_inv {R : Type*} [CommRing R]
    (y₀ : TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ)))
    (g : FundamentalGroup (TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))) y₀) :
    LocalCoefficientSystem.monodromyRepresentation
        ((isCoveringMap_sphereProjectivizationCover n).permutationLocalSystem R) y₀ g⁻¹ =
      LocalCoefficientSystem.monodromyRepresentation
        ((isCoveringMap_sphereProjectivizationCover n).permutationLocalSystem R) y₀ g := by
  have hinv (e : sphereProjectivizationCover n ⁻¹' {(y₀ : ℙ ℝ (Fin (n + 1) → ℝ))}) :
      (isCoveringMap_sphereProjectivizationCover n).monodromy g⁻¹.asHom e =
        (isCoveringMap_sphereProjectivizationCover n).monodromy g.asHom e := by
    rw [← IsCoveringMap.coe_monodromyPerm, ← IsCoveringMap.coe_monodromyPerm, map_inv,
      Equiv.Perm.inv_eq_iff_eq, IsCoveringMap.coe_monodromyPerm]
    rcases eq_or_eq_fiberNeg e
      ((isCoveringMap_sphereProjectivizationCover n).monodromy g.asHom e) with h | h
    · rw [h, h]
    · rw [h, monodromy_fiberNeg, h, fiberNeg_fiberNeg]
  refine LinearMap.ext fun v ↦ ?_
  rw [LocalCoefficientSystem.monodromyRepresentation_apply,
    LocalCoefficientSystem.monodromyRepresentation_apply]
  refine ((isCoveringMap_sphereProjectivizationCover n).permutationLocalSystem_map_apply R _
    v).trans (Eq.trans ?_
      ((isCoveringMap_sphereProjectivizationCover n).permutationLocalSystem_map_apply R _ v).symm)
  rw [funext hinv]

/-- Transport along a path class in the permutation local system of the double cover moves the
coefficient of a chain at the antipode of `e` to the antipode of the end point of the lift from
`e`. -/
theorem permutationLocalSystemObjEquiv_transport_fiberNeg_monodromy {R : Type*} [Ring R]
    {x y : TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))} (γ : Path.Homotopic.Quotient x y)
    (e : sphereProjectivizationCover n ⁻¹' {(x : ℙ ℝ (Fin (n + 1) → ℝ))})
    (v : ((isCoveringMap_sphereProjectivizationCover n).permutationLocalSystem R).obj
      (FundamentalGroupoid.mk x)) :
    (isCoveringMap_sphereProjectivizationCover n).permutationLocalSystemObjEquiv R _
        (((isCoveringMap_sphereProjectivizationCover n).permutationLocalSystem R).transport γ v)
        (fiberNeg ((isCoveringMap_sphereProjectivizationCover n).monodromy γ e)) =
      (isCoveringMap_sphereProjectivizationCover n).permutationLocalSystemObjEquiv R _ v
        (fiberNeg e) := by
  rw [← monodromy_fiberNeg, IsCoveringMap.permutationLocalSystemObjEquiv_transport_monodromy]

/-- A submodule `P` of the fibre of the permutation local system of the double cover, made of the
chains whose coefficients at a unit vector `e` and at its antipode are `r` and `s * r`, is
parametrised by `r`. -/
noncomputable def permutationLocalSystemSubmoduleEquiv {R : Type*} [CommRing R]
    {x : TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))}
    (e : sphereProjectivizationCover n ⁻¹' {(x : ℙ ℝ (Fin (n + 1) → ℝ))})
    (P : Submodule R (((isCoveringMap_sphereProjectivizationCover n).permutationLocalSystem R).obj
      (FundamentalGroupoid.mk x))) (s : R)
    (h : ∀ a, a ∈ P ↔
      (isCoveringMap_sphereProjectivizationCover n).permutationLocalSystemObjEquiv R _ a
          (fiberNeg e) =
        s * (isCoveringMap_sphereProjectivizationCover n).permutationLocalSystemObjEquiv R _ a e) :
    R ≃ₗ[R] P :=
  (Finsupp.lsingle e + s • Finsupp.lsingle (fiberNeg e)).equivOfMemIffApplyMemRange
    (fun r r' hr ↦ by simpa [fiberNeg_ne e] using DFunLike.congr_fun hr e)
    ((isCoveringMap_sphereProjectivizationCover n).permutationLocalSystemObjEquiv R _) P
    fun a ↦ by
      rw [h, LinearMap.mem_range]
      refine ⟨fun ha ↦ ⟨(isCoveringMap_sphereProjectivizationCover n).permutationLocalSystemObjEquiv
        R _ a e, Eq.symm ((eq_single_add_single_fiberNeg e _).trans ?_)⟩, ?_⟩
      · rw [ha]
        simp
      · rintro ⟨r, hr⟩
        rw [← hr]
        simp [fiberNeg_ne e, ne_fiberNeg e]

/-- The element of `P` with parameter `r` is the chain `r [e] + (s * r) [t e]`, for `t` the
antipode. -/
theorem coe_permutationLocalSystemSubmoduleEquiv_apply {R : Type*} [CommRing R]
    {x : TopCat.of (ℙ ℝ (Fin (n + 1) → ℝ))}
    (e : sphereProjectivizationCover n ⁻¹' {(x : ℙ ℝ (Fin (n + 1) → ℝ))})
    (P : Submodule R (((isCoveringMap_sphereProjectivizationCover n).permutationLocalSystem R).obj
      (FundamentalGroupoid.mk x))) (s : R)
    (h : ∀ a, a ∈ P ↔
      (isCoveringMap_sphereProjectivizationCover n).permutationLocalSystemObjEquiv R _ a
          (fiberNeg e) =
        s * (isCoveringMap_sphereProjectivizationCover n).permutationLocalSystemObjEquiv R _ a e)
    (r : R) :
    (permutationLocalSystemSubmoduleEquiv e P s h r :
        ((isCoveringMap_sphereProjectivizationCover n).permutationLocalSystem R).obj
          (FundamentalGroupoid.mk x)) =
      ((isCoveringMap_sphereProjectivizationCover n).permutationLocalSystemObjEquiv R _).symm
        (Finsupp.single e r + Finsupp.single (fiberNeg e) (s * r)) := by
  rw [LinearEquiv.eq_symm_apply, permutationLocalSystemSubmoduleEquiv]
  refine (LinearMap.apply_equivOfMemIffApplyMemRange _ _ _ _ _ r).trans ?_
  simp

/-- Negating the `b`-th coordinate of a unit vector, the lift to the sphere of the reflection
`[v] ↦ σ_b [v]` of the projectivization. -/
noncomputable def sphereReflection (b : Fin (n + 1)) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    where
  toFun v := ⟨WithLp.toLp 2 ((Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • WithLp.ofLp v.val),
    EuclideanSpace.toLp_signs_smul_mem_sphere_zero_iff.2 v.property⟩
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    ((continuous_const_smul _).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal))) _

@[simp]
theorem ofLp_sphereReflection (b : Fin (n + 1))
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    WithLp.ofLp (sphereReflection b v).val =
      (Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • WithLp.ofLp v.val :=
  (rfl)

/-- The sphere reflection covers the reflection of the projectivization. -/
theorem sphereProjectivizationCover_sphereReflection (b : Fin (n + 1))
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereProjectivizationCover n (sphereReflection b v) =
      (Pi.mulSingle b (-1) : Fin (n + 1) → ℤˣ) • sphereProjectivizationCover n v := by
  rw [sphereProjectivizationCover_apply, sphereProjectivizationCover_apply,
    Projectivization.smul_mk]
  simp only [ofLp_sphereReflection]

/-- A unit vector spanning a coordinate line is a multiple of the coordinate vector. -/
private theorem exists_ofLp_eq_smul_single {a : Fin (n + 1)}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hv : sphereProjectivizationCover n v =
      Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp)) :
    ∃ t : ℝ, WithLp.ofLp v.val = t • (Pi.single a 1 : Fin (n + 1) → ℝ) := by
  rw [sphereProjectivizationCover_apply, Projectivization.mk_eq_mk_iff] at hv
  obtain ⟨t, ht⟩ := hv
  exact ⟨t, ht.symm⟩

/-- The reflection negating the `b`-th coordinate fixes the unit vectors spanning another
coordinate line. -/
theorem sphereReflection_eq_self_of_ne {a b : Fin (n + 1)} (hab : a ≠ b)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hv : sphereProjectivizationCover n v =
      Projectivization.mk ℝ (Pi.single a 1 : Fin (n + 1) → ℝ) (by simp)) :
    sphereReflection b v = v := by
  obtain ⟨t, ht⟩ := exists_ofLp_eq_smul_single hv
  refine Subtype.ext (WithLp.ofLp_injective 2 ?_)
  rw [ofLp_sphereReflection, ht]
  funext i
  rcases eq_or_ne i a with rfl | hia
  · simp [hab]
  · simp [hia]

/-- The reflection negating the `b`-th coordinate negates the unit vectors spanning that
coordinate line. -/
theorem sphereReflection_eq_neg {b : Fin (n + 1)}
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hv : sphereProjectivizationCover n v =
      Projectivization.mk ℝ (Pi.single b 1 : Fin (n + 1) → ℝ) (by simp)) :
    sphereReflection b v = -v := by
  obtain ⟨t, ht⟩ := exists_ofLp_eq_smul_single hv
  refine Subtype.ext (WithLp.ofLp_injective 2 ?_)
  rw [ofLp_sphereReflection, coe_neg_sphere, WithLp.ofLp_neg, ht]
  funext i
  rcases eq_or_ne i b with rfl | hib
  · simp [Units.smul_def]
  · simp [hib]

end TauCeti.RealProjectiveSpace
