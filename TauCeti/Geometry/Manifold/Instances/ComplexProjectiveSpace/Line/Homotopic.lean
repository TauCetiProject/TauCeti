/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere
import TauCeti.Analysis.Matrix.GeneralLinearGroup.Connected
import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
import TauCeti.LinearAlgebra.FiniteDimensional.Extension

/-!
# Any two lines of `CPⁿ⁺¹` are homotopic

A line of `CPⁿ⁺¹`, parametrized by the Riemann sphere, is a map `u : ℂℙ¹ → CPⁿ⁺¹` of the form
`[x] ↦ [A x]` for an injective linear map `A : ℂ² → ℂⁿ⁺²`, read through the identifications
`OnePoint.equivProjectivization` of the Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)` and
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of `CPⁿ⁺¹` with
`ℙ ℂ (Fin (n + 2) → ℂ)`. The holomorphic spheres of Fubini–Study area `1` are exactly these maps
(`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_eq_one_iff`). This file proves that
any two of them are homotopic
(`TauCeti.ComplexProjectiveSpace.homotopic_of_eq_map`), so that they carry the fundamental class of
the Riemann sphere to the same class of `H₂(CPⁿ⁺¹; ℤ)`
(`TauCeti.ComplexProjectiveSpace.mapFundamentalClass_eq_of_eq_map`): every line lies in the line
class `L`, the class of the coordinate line `TauCeti.ComplexProjectiveSpace.coordinateLine`, which
is itself a line (`TauCeti.ComplexProjectiveSpace.exists_eq_map_coordinateLine`).

For two injective linear maps `A` and `B`, some invertible matrix `g` satisfies `g A = B`
(`TauCeti.exists_linearEquiv_comp_eq_of_injective`). The group `GL(n + 2, ℂ)` is path connected
(`TauCeti.instPathConnectedSpaceMatrixGeneralLinearGroup`), so a path `γ` from
`1` to `g` gives the family `γ(t) A` of injective linear maps from `A` to `B`. The map
`(t, [x]) ↦ [γ(t) A x]` depends jointly continuously on `t` and `[x]`
(`Projectivization.continuousAt_linearProjection`), and it is the homotopy.

This is the class identification behind the description of the genus-zero maps in the line class
in `TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Class`: a map from a nodal curve
of Riemann spheres that is a line on one component and constant on the others has the class of a
line.

## Main results

* `TauCeti.ComplexProjectiveSpace.homotopic_of_eq_map`: any two lines of `CPⁿ⁺¹` are homotopic.
* `TauCeti.ComplexProjectiveSpace.mapFundamentalClass_eq_of_eq_map`: any two lines of `CPⁿ⁺¹`
  have the same class.
* `TauCeti.ComplexProjectiveSpace.exists_eq_map_coordinateLine`: the coordinate line is a line.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, Section 10
  (the lines of projective space and their class).
-/

public section

open Function
open scoped LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- **Any two lines of `CPⁿ⁺¹` are homotopic.** Let `u` and `w` be the lines `[x] ↦ [A x]` and
`[x] ↦ [B x]` of injective linear maps `A, B : ℂ² → ℂⁿ⁺²`, read through the identifications
`OnePoint.equivProjectivization` of the Riemann sphere with `ℙ ℂ (Fin 2 → ℂ)` and
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` of `CPⁿ⁺¹` with
`ℙ ℂ (Fin (n + 2) → ℂ)`. Then `u` and `w` are homotopic. -/
theorem homotopic_of_eq_map {u w : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
    {A B : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hA : Injective A) (hB : Injective B)
    (hu : ∀ x, homeomorphProjectivization (n + 1) (u x) =
      Projectivization.map A hA (OnePoint.equivProjectivization ℂ x))
    (hw : ∀ x, homeomorphProjectivization (n + 1) (w x) =
      Projectivization.map B hB (OnePoint.equivProjectivization ℂ x)) :
    u.Homotopic w := by
  -- A path `γ` in `GL(n + 2, ℂ)` from `1` to a matrix `g` with `g A = B` gives the path
  -- `G t = γ(t) A` of injective linear maps from `A` to `B`.
  obtain ⟨e, he⟩ := exists_linearEquiv_comp_eq_of_injective hA hB
  let g : GL (Fin (n + 2)) ℂ :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hg : Matrix.mulVecLin (g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) = e := by
    ext
    simp [g, ← Matrix.GeneralLinearGroup.coe_toLin]
  let γ := PathConnectedSpace.somePath 1 g
  let G (t : unitInterval) := Matrix.mulVecLin (γ t : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) ∘ₗ A
  have hG : Continuous fun p : unitInterval × (Fin 2 → ℂ) ↦ G p.1 p.2 :=
    ((Units.continuous_val.comp γ.continuous).comp continuous_fst).matrix_mulVec
      ((LinearMap.continuous_of_finiteDimensional A).comp continuous_snd)
  have hinj (t : unitInterval) : Injective (G t) :=
    (Matrix.mulVec_injective_of_isUnit (γ t).isUnit).comp hA
  have h0 : G 0 = A := by
    simp only [G]
    rw [γ.source, Units.val_one, Matrix.mulVecLin_one, LinearMap.id_comp]
  have h1 : G 1 = B := by
    simp only [G]
    rw [γ.target, hg, he]
  -- The family `(t, y) ↦ [G t y]` is jointly continuous, as every `G t` is injective.
  have hcont : Continuous fun p : unitInterval × ℙ ℂ (Fin 2 → ℂ) ↦
      Projectivization.linearProjection (G p.1) p.2 :=
    continuous_iff_continuousAt.2 fun p ↦ Projectivization.continuousAt_linearProjection hG
      ((Projectivization.mem_linearProjectionDomain_iff _).2
        ((map_ne_zero_iff _ (hinj p.1)).2 p.2.rep_ne_zero))
  have hend {t : unitInterval} {D : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hD : Injective D)
      (ht : G t = D) {v : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
      (hv : ∀ x, homeomorphProjectivization (n + 1) (v x) =
        Projectivization.map D hD (OnePoint.equivProjectivization ℂ x)) (x : OnePoint ℂ) :
      (homeomorphProjectivization (n + 1)).symm
        (Projectivization.linearProjection (G t) (OnePoint.equivProjectivization ℂ x)) = v x := by
    rw [ht, Projectivization.linearProjection_eq_map D hD, ← hv, Homeomorph.symm_apply_apply]
  exact ⟨{
    toFun p := (homeomorphProjectivization (n + 1)).symm
      (Projectivization.linearProjection (G p.1) (OnePoint.equivProjectivization ℂ p.2))
    continuous_toFun := (homeomorphProjectivization (n + 1)).symm.continuous.comp
      (hcont.comp (continuous_fst.prodMk
        (OnePoint.continuous_equivProjectivization.comp continuous_snd)))
    map_zero_left := hend hA h0 hu
    map_one_left := hend hB h1 hw }⟩

/-- **Any two lines of `CPⁿ⁺¹` have the same class.** The lines `[x] ↦ [A x]` and `[x] ↦ [B x]` of
injective linear maps `A, B : ℂ² → ℂⁿ⁺²`, read as in
`TauCeti.ComplexProjectiveSpace.homotopic_of_eq_map`, carry the fundamental class of the Riemann
sphere, with its complex orientation, to the same class in `H₂(CPⁿ⁺¹; ℤ)`: the line class `L`. -/
theorem mapFundamentalClass_eq_of_eq_map {u w : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
    {A B : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ} (hA : Injective A) (hB : Injective B)
    (hu : ∀ x, homeomorphProjectivization (n + 1) (u x) =
      Projectivization.map A hA (OnePoint.equivProjectivization ℂ x))
    (hw : ∀ x, homeomorphProjectivization (n + 1) (w x) =
      Projectivization.map B hB (OnePoint.equivProjectivization ℂ x)) :
    (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass Complex.finrank_real_complex
        u =
      (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass Complex.finrank_real_complex
        w :=
  HomologicalOrientation.mapFundamentalClass_eq_of_homotopic _ _ (homotopic_of_eq_map hA hB hu hw)

/-- **The coordinate line is a line**: the coordinate line `[1 : z : 0 : ⋯ : 0]` of `CPⁿ⁺¹` is the
map `[x] ↦ [A x]` of an injective linear map `A : ℂ² → ℂⁿ⁺²`, read as in
`TauCeti.ComplexProjectiveSpace.homotopic_of_eq_map`. So the line class `L`, the class of the
coordinate line, is the class of every line
(`TauCeti.ComplexProjectiveSpace.mapFundamentalClass_eq_of_eq_map`). -/
theorem exists_eq_map_coordinateLine :
    ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Injective A),
      ∀ x, homeomorphProjectivization (n + 1) (coordinateLine n x) =
        Projectivization.map A hA (OnePoint.equivProjectivization ℂ x) := by
  -- The coordinate line is holomorphic of Fubini–Study area `1`.
  -- The area is computed at the base point `affineParam 1 0`, which is `coordinateLine n ∞`.
  have harea : ∀ y (hy : coordinateLine n OnePoint.infty = y),
      sphereIntegral (fubiniStudyForm (n + 1)).val y
          (HomotopyGroup.map (coordinateLine n) hy ⟦riemannSphereSquare⟧) = 1 →
        sphereIntegral (fubiniStudyForm (n + 1)).val (coordinateLine n OnePoint.infty)
          (HomotopyGroup.map (coordinateLine n) rfl ⟦riemannSphereSquare⟧) = 1 := by
    rintro y rfl h
    exact h
  refine (sphereIntegral_fubiniStudyForm_eq_one_iff (isPseudoholomorphic_ofComplexManifold_iff.2
    (contMDiff_coordinateLine.mdifferentiable (by decide)))).1 (harea _ coordinateLine_infty ?_)
  rw [← mk_lineSquare_eq_map]
  exact sphereIntegral_fubiniStudyForm_lineSquare

end TauCeti.ComplexProjectiveSpace
