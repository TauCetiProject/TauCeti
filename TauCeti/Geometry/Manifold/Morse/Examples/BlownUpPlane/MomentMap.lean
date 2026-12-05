/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Unitary
public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.FixedPoints
public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Morse
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.DiagonalCircle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Immersion
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# The blown-up plane as a Kähler manifold with a Hamiltonian circle action

The plane blown up at `[0 : 1 : 0]` is the incidence surface

`B = {([z₀ : z₁ : z₂], [w₀ : w₁]) | z₀ w₁ = z₂ w₀} ⊆ ℂP² × ℂP¹`

(`TauCeti.projectiveBlownUpPlane`), a compact complex surface on which the circle acts by
`t • ([z₀ : z₁ : z₂], [w₀ : w₁]) = ([e^{it} z₀ : z₁ : e^{-it} z₂], [e^{it} w₀ : e^{-it} w₁])`
(`TauCeti.projectiveBlownUpPlaneCircleAction`). This file shows that, for `0 < ε`, the restriction
to `B` of the Kähler form

`Ω = 2π (pr₁^* ω_FS + ε pr₂^* ω_FS)`

of `ℂP² × ℂP¹`, where `ω_FS` is the Fubini–Study form of total area one on a line, is a Kähler form
on `B`, and that the circle-invariant height

`f = -(|z₀|² - |z₂|²) / (|z₀|² + |z₁|² + |z₂|²) - ε (|w₀|² - |w₁|²) / (|w₀|² + |w₁|²)`

(`TauCeti.projectiveBlownUpPlaneHeight`) is a moment map of the circle action for it:
`df = ι_X Ω`, where `X` is the fundamental vector field of the action. The action preserves `Ω`.

**The form.** The Fubini–Study form lives on the sphere-quotient model of complex projective space
(`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`), while `B` lies in the projectivizations
`ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)`. The inclusion of `B`, read through the biholomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` between the two models, is the map
`TauCeti.projectiveBlownUpPlaneEmbedding : B → CP² × CP¹`. It is smooth, holomorphic in each
factor and has injective differential, since the inclusion of `B` is a complex embedding. The form
`TauCeti.blownUpPlaneKahlerForm ε` is the pullback along it of the product form
`2π ω_FS ⊕ 2π ε ω_FS`. Products and positive multiples of compatible forms are compatible, and so
are pullbacks along pseudoholomorphic immersions (`TauCeti.SmoothTwoForm.Compatible.mpullback`):
for `0 < ε` the form is compatible with the complex structure of `B`
(`TauCeti.compatible_blownUpPlaneKahlerForm`), and closed as a pullback of a closed form, hence
symplectic (`TauCeti.isSymplectic_blownUpPlaneKahlerForm`).

**The action.** On `B` the action is `TauCeti.projectiveBlownUpPlaneCircleRotation`. Read in the
sphere-quotient model, it is the product of the diagonal circles `diag(e^{it}, 1, e^{-it})` on
`CP²` and `diag(e^{it}, e^{-it})` on `CP¹`
(`TauCeti.projectiveBlownUpPlaneEmbedding_projectiveBlownUpPlaneCircleRotation`). Unitary matrices
preserve the Fubini–Study form, so every rotation preserves `Ω`
(`TauCeti.mpullback_projectiveBlownUpPlaneCircleRotation_blownUpPlaneKahlerForm`).

**The moment map.** The fundamental vector field `TauCeti.blownUpPlaneCircleVectorField` is the
velocity at `t = 0` of the orbit `t ↦ t • x`, which is smooth in `B`
(`TauCeti.contMDiff_projectiveBlownUpPlaneCircleRotation_orbit`). The embedding carries it to the
product of the generators of the unitary actions at `i diag(1, 0, -1)` and `i diag(1, -1)`
(`TauCeti.mfderiv_projectiveBlownUpPlaneEmbedding_blownUpPlaneCircleVectorField`), whose
Hamiltonians for `2π ω_FS` are `-(|y₀|² - |y₂|²)` and `-(|w₀|² - |w₁|²)` on unit vectors
(`TauCeti.ComplexProjectiveSpace.isHamiltonianVectorField_unitaryAction`). Their sum, with the
second scaled by `ε`, is the height (`TauCeti.projectiveBlownUpPlaneHeight_eq_unitaryMomentMap`),
so the height is a Hamiltonian of the fundamental vector field for `Ω`
(`TauCeti.isHamiltonianVectorField_blownUpPlaneCircleVectorField`). This holds for every real `ε`;
only the Kähler property needs `0 < ε`.

The normalization `2π` is the one for which `ω_FS` has total area one on a line: for the unitary
moment map `[y] ↦ Im ⟪y, X y⟫` the form is `-2π ω_FS`
(`TauCeti.ComplexProjectiveSpace.isMomentMap_unitaryMomentMap`), and the height is minus its
components.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Chapter 5 (Hamiltonian circle actions and moment maps) and Section 7.1
  (blowing up).
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0,
  Section 7 (complex submanifolds of Kähler manifolds are Kähler).
-/

public section

noncomputable section

open Complex (I)
open Metric Projectivization Set
open TauCeti.ComplexProjectiveSpace (homeomorphProjectivization fubiniStudyForm unitaryAction
  unitaryMomentMap)
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace TauCeti

variable {ε : ℝ}

/-! ### The blown-up plane in the sphere-quotient model of `ℂP² × ℂP¹` -/

/-- The inclusion of the blown-up plane `B` in `ℂP² × ℂP¹`, read in the sphere-quotient model
`TauCeti.ComplexProjectiveSpace` of complex projective space, which carries the Fubini–Study form:
the projectivizations are identified with it by
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. -/
def projectiveBlownUpPlaneEmbedding (x : projectiveBlownUpPlane) :
    ComplexProjectiveSpace 2 × ComplexProjectiveSpace 1 :=
  ((homeomorphProjectivization 2).symm (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).1,
    (homeomorphProjectivization 1).symm (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).2)

theorem projectiveBlownUpPlaneEmbedding_apply (x : projectiveBlownUpPlane) :
    projectiveBlownUpPlaneEmbedding x =
      ((homeomorphProjectivization 2).symm (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).1,
        (homeomorphProjectivization 1).symm (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).2) :=
  (rfl)

/-- The embedding of the blown-up plane in the sphere-quotient model of `ℂP² × ℂP¹` is
holomorphic, of every order of smoothness. -/
theorem contMDiff_projectiveBlownUpPlaneEmbedding (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ)) r
      projectiveBlownUpPlaneEmbedding :=
  have hval := (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane r).contMDiff
  ((ComplexProjectiveSpace.contMDiff_homeomorphProjectivization_symm r).comp
      (contMDiff_fst.comp hval)).prodMk
    ((ComplexProjectiveSpace.contMDiff_homeomorphProjectivization_symm r).comp
      (contMDiff_snd.comp hval))

/-- The embedding of the blown-up plane in the sphere-quotient model of `ℂP² × ℂP¹` is smooth on
the underlying real manifolds. -/
theorem contMDiff_projectiveBlownUpPlaneEmbedding_real (r : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) r
      projectiveBlownUpPlaneEmbedding := by
  simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
    (contMDiff_projectiveBlownUpPlaneEmbedding r).restrictScalars ℝ

/-- The embedding of the blown-up plane in the sphere-quotient model of `ℂP² × ℂP¹` is an
immersion: its real differential is injective at every point, since the inclusion of `B` in
`ℂP² × ℂP¹` is a complex embedding. -/
theorem injective_mfderiv_projectiveBlownUpPlaneEmbedding (x : projectiveBlownUpPlane) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ))
      projectiveBlownUpPlaneEmbedding x) := by
  -- Over `ℂ`, the inclusion of `B` is the embedding followed by the biholomorphism
  -- `homeomorphProjectivization × homeomorphProjectivization`, and its differential is injective.
  have hval : (Subtype.val : projectiveBlownUpPlane → ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      Prod.map (homeomorphProjectivization 2) (homeomorphProjectivization 1) ∘
        projectiveBlownUpPlaneEmbedding := by
    funext y
    simp [projectiveBlownUpPlaneEmbedding_apply]
  have hP : MDifferentiableAt (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ))
      (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ))
      (Prod.map (homeomorphProjectivization 2) (homeomorphProjectivization 1))
      (projectiveBlownUpPlaneEmbedding x) :=
    (((ComplexProjectiveSpace.contMDiff_homeomorphProjectivization 1).prodMap
      (ComplexProjectiveSpace.contMDiff_homeomorphProjectivization 1)) _).mdifferentiableAt
      one_ne_zero
  have hΨ : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ, Fin 2 → ℂ).prod 𝓘(ℂ, Fin 1 → ℂ))
      projectiveBlownUpPlaneEmbedding x :=
    ((contMDiff_projectiveBlownUpPlaneEmbedding 1) x).mdifferentiableAt one_ne_zero
  have hinj := (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane 1).isImmersion.mfderiv_injective
    (n := 1) one_ne_zero x
  rw [hval, mfderiv_comp x hP hΨ, ContinuousLinearMap.coe_comp] at hinj
  have := TauCeti.injective_mfderiv_restrictScalars ℝ hinj.of_comp
  rw [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars,
    modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at this
  exact this

/-- The embedding of the blown-up plane in the sphere-quotient model of `ℂP² × ℂP¹` is
pseudoholomorphic, from the complex structure of `B` to the product of the complex structures of
`CP²` and `CP¹`. -/
theorem isPseudoholomorphic_projectiveBlownUpPlaneEmbedding :
    IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) projectiveBlownUpPlane)
      ((SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 1 → ℂ) (ComplexProjectiveSpace 1)))
      projectiveBlownUpPlaneEmbedding :=
  isPseudoholomorphic_iff.2 fun x ↦ SmoothAlmostComplexStructure.isPseudoholomorphicAt_prod_iff.2
    ⟨isPseudoholomorphicAt_ofComplexManifold_iff.2
      (((contMDiff_fst.comp (contMDiff_projectiveBlownUpPlaneEmbedding 1)) x).mdifferentiableAt
        one_ne_zero),
    isPseudoholomorphicAt_ofComplexManifold_iff.2
      (((contMDiff_snd.comp (contMDiff_projectiveBlownUpPlaneEmbedding 1)) x).mdifferentiableAt
        one_ne_zero)⟩

/-! ### The Kähler form -/

/-- The **Kähler form `Ω` of the blown-up plane**: the restriction to `B` of
`2π (pr₁^* ω_FS + ε pr₂^* ω_FS)` on `ℂP² × ℂP¹`, where `ω_FS` is the Fubini–Study form of total
area one on a line. It is the pullback along `TauCeti.projectiveBlownUpPlaneEmbedding` of the
product of `2π ω_FS` on `CP²` and `2π ε ω_FS` on `CP¹`. For `0 < ε` it is compatible with the
complex structure of `B` (`TauCeti.compatible_blownUpPlaneKahlerForm`). -/
def blownUpPlaneKahlerForm (ε : ℝ) : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) projectiveBlownUpPlane :=
  SmoothForm.mpullback projectiveBlownUpPlaneEmbedding
    (contMDiff_projectiveBlownUpPlaneEmbedding_real ∞)
    (((2 * Real.pi) • fubiniStudyForm 2).prod ((2 * Real.pi * ε) • fubiniStudyForm 1))

theorem blownUpPlaneKahlerForm_def (ε : ℝ) :
    blownUpPlaneKahlerForm ε =
      SmoothForm.mpullback projectiveBlownUpPlaneEmbedding
        (contMDiff_projectiveBlownUpPlaneEmbedding_real ∞)
        (((2 * Real.pi) • fubiniStudyForm 2).prod ((2 * Real.pi * ε) • fubiniStudyForm 1)) :=
  (rfl)

/-- A positive multiple of the Fubini–Study form is compatible with the complex structure. -/
private theorem compatible_smul_fubiniStudyForm (m : ℕ) {c : ℝ} (hc : 0 < c) :
    (c • fubiniStudyForm m).Compatible
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin m → ℂ) (ComplexProjectiveSpace m)) :=
  have h := ComplexProjectiveSpace.compatible_fubiniStudyForm (n := m)
  ⟨SmoothTwoForm.invariant_iff.2 fun x v w ↦ by
    rw [SmoothForm.eval₂_smul, SmoothForm.eval₂_smul, SmoothTwoForm.invariant_iff.1 h.invariant],
    h.tames.smul hc⟩

/-- **The blown-up plane is Kähler.** For `0 < ε`, the form `TauCeti.blownUpPlaneKahlerForm ε` is
compatible with the complex structure of the blown-up plane: it is invariant under multiplication
by `i` and positive on every complex line. -/
theorem compatible_blownUpPlaneKahlerForm (hε : 0 < ε) :
    (blownUpPlaneKahlerForm ε).Compatible
      (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) projectiveBlownUpPlane) :=
  (SmoothAlmostComplexStructure.compatible_prod
    (compatible_smul_fubiniStudyForm 2 Real.two_pi_pos)
    (compatible_smul_fubiniStudyForm 1 (mul_pos Real.two_pi_pos hε))).mpullback _
    isPseudoholomorphic_projectiveBlownUpPlaneEmbedding
    injective_mfderiv_projectiveBlownUpPlaneEmbedding

/-- The form `TauCeti.blownUpPlaneKahlerForm ε` is closed, for every `ε`. -/
theorem isClosed_blownUpPlaneKahlerForm (ε : ℝ) : (blownUpPlaneKahlerForm ε).IsClosed :=
  (SmoothTwoForm.isClosed_prod
    (ComplexProjectiveSpace.isSymplectic_fubiniStudyForm.isClosed.smul _)
    (ComplexProjectiveSpace.isSymplectic_fubiniStudyForm.isClosed.smul _)).mpullback _ _

/-- For `0 < ε`, the form `TauCeti.blownUpPlaneKahlerForm ε` is a symplectic form on the blown-up
plane. -/
theorem isSymplectic_blownUpPlaneKahlerForm (hε : 0 < ε) :
    (blownUpPlaneKahlerForm ε).IsSymplectic :=
  ⟨isClosed_blownUpPlaneKahlerForm ε, (compatible_blownUpPlaneKahlerForm hε).isNondegenerate⟩

/-! ### The circle action in the sphere-quotient model -/

/-- Read in the sphere-quotient model of `ℂP² × ℂP¹`, the circle action on the blown-up plane is
the product of the diagonal circles with weights `(1, 0, -1)` on `CP²` and `(1, -1)` on `CP¹`. -/
theorem projectiveBlownUpPlaneCircleAction_homeomorphProjectivization (t : ℝ)
    (p : ComplexProjectiveSpace 2) (q : ComplexProjectiveSpace 1) :
    projectiveBlownUpPlaneCircleAction t
        (homeomorphProjectivization 2 p, homeomorphProjectivization 1 q) =
      (homeomorphProjectivization 2
          (unitaryTorusHom (Fin 3) (fun k ↦ Circle.exp (![1, 0, -1] k * t)) • p),
        homeomorphProjectivization 1
          (unitaryTorusHom (Fin 2) (fun k ↦ Circle.exp (![1, -1] k * t)) • q)) := by
  induction p using ComplexProjectiveSpace.inductionOn with | h y =>
  induction q using ComplexProjectiveSpace.inductionOn with | h w =>
  simp only [ComplexProjectiveSpace.smul_mk, ComplexProjectiveSpace.homeomorphProjectivization_mk]
  rw [projectiveBlownUpPlaneCircleAction_mk]
  congr 2 <;> funext k <;> fin_cases k <;>
    simp [← Matrix.UnitaryGroup.smul_unitSphere_def, Matrix.UnitaryGroup.coe_smul_unitSphere,
      Matrix.mulVec_diagonal, Circle.coe_exp]

/-- The circle action `x ↦ t • x` on the blown-up plane, the restriction of
`TauCeti.projectiveBlownUpPlaneCircleAction t` to `B`. -/
def projectiveBlownUpPlaneCircleRotation (t : ℝ) (x : projectiveBlownUpPlane) :
    projectiveBlownUpPlane :=
  ⟨projectiveBlownUpPlaneCircleAction t x, mapsTo_projectiveBlownUpPlaneCircleAction t x.property⟩

@[simp]
theorem coe_projectiveBlownUpPlaneCircleRotation (t : ℝ) (x : projectiveBlownUpPlane) :
    (projectiveBlownUpPlaneCircleRotation t x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      projectiveBlownUpPlaneCircleAction t x :=
  (rfl)

@[simp]
theorem projectiveBlownUpPlaneCircleRotation_zero (x : projectiveBlownUpPlane) :
    projectiveBlownUpPlaneCircleRotation 0 x = x :=
  Subtype.ext (projectiveBlownUpPlaneCircleAction_zero x)

/-- **The orbits in the sphere-quotient model.** The embedding sends the orbit of a point of the
blown-up plane to the orbit of its image under the product of the diagonal circles with weights
`(1, 0, -1)` on `CP²` and `(1, -1)` on `CP¹`. -/
theorem projectiveBlownUpPlaneEmbedding_projectiveBlownUpPlaneCircleRotation (t : ℝ)
    (x : projectiveBlownUpPlane) :
    projectiveBlownUpPlaneEmbedding (projectiveBlownUpPlaneCircleRotation t x) =
      (unitaryTorusHom (Fin 3) (fun k ↦ Circle.exp (![1, 0, -1] k * t)) •
          (projectiveBlownUpPlaneEmbedding x).1,
        unitaryTorusHom (Fin 2) (fun k ↦ Circle.exp (![1, -1] k * t)) •
          (projectiveBlownUpPlaneEmbedding x).2) := by
  have hx : (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) =
      (homeomorphProjectivization 2 (projectiveBlownUpPlaneEmbedding x).1,
        homeomorphProjectivization 1 (projectiveBlownUpPlaneEmbedding x).2) := by
    simp [projectiveBlownUpPlaneEmbedding_apply]
  rw [projectiveBlownUpPlaneEmbedding_apply (projectiveBlownUpPlaneCircleRotation t x),
    coe_projectiveBlownUpPlaneCircleRotation, hx,
    projectiveBlownUpPlaneCircleAction_homeomorphProjectivization, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply]

/-- The orbits of the circle action on the blown-up plane are smooth. -/
theorem contMDiff_projectiveBlownUpPlaneCircleRotation_orbit (x : projectiveBlownUpPlane) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ fun t ↦ projectiveBlownUpPlaneCircleRotation t x := by
  have hh (m : ℕ) :
      ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (homeomorphProjectivization m) :=
    (ComplexProjectiveSpace.isLocalDiffeomorph_homeomorphProjectivization m ∞).contMDiff
  refine
    (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real (by simp)).contMDiff_iff_comp.2 ?_
  -- Through the biholomorphism between the two models, the orbit is the pair of diagonal circles.
  have heq : (Subtype.val ∘ fun t ↦ projectiveBlownUpPlaneCircleRotation t x) = fun t ↦
      (homeomorphProjectivization 2
          (unitaryTorusHom (Fin 3) (fun k ↦ Circle.exp (![1, 0, -1] k * t)) •
            (projectiveBlownUpPlaneEmbedding x).1),
        homeomorphProjectivization 1
          (unitaryTorusHom (Fin 2) (fun k ↦ Circle.exp (![1, -1] k * t)) •
            (projectiveBlownUpPlaneEmbedding x).2)) := by
    funext t
    have h := projectiveBlownUpPlaneEmbedding_projectiveBlownUpPlaneCircleRotation t x
    rw [projectiveBlownUpPlaneEmbedding_apply (projectiveBlownUpPlaneCircleRotation t x),
      Prod.ext_iff] at h
    exact Prod.ext ((Homeomorph.symm_apply_eq _).1 h.1) ((Homeomorph.symm_apply_eq _).1 h.2)
  rw [heq]
  exact ((hh 2).comp (ComplexProjectiveSpace.contMDiff_unitaryTorusHom_smul _ _)).prodMk
    ((hh 1).comp (ComplexProjectiveSpace.contMDiff_unitaryTorusHom_smul _ _))

/-- The rotation `x ↦ t • x` of the blown-up plane by the angle `t` is smooth. -/
theorem contMDiff_projectiveBlownUpPlaneCircleRotation (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (projectiveBlownUpPlaneCircleRotation t) := by
  have hh (m : ℕ) :
      ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (homeomorphProjectivization m) :=
    (ComplexProjectiveSpace.isLocalDiffeomorph_homeomorphProjectivization m ∞).contMDiff
  refine
    (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real (by simp)).contMDiff_iff_comp.2 ?_
  -- Through the biholomorphism between the two models, the rotation is the product of two
  -- diagonal unitary matrices.
  have heq : Subtype.val ∘ projectiveBlownUpPlaneCircleRotation t =
      Prod.map (homeomorphProjectivization 2) (homeomorphProjectivization 1) ∘
        Prod.map (unitaryTorusHom (Fin 3) (fun k ↦ Circle.exp (![1, 0, -1] k * t)) • ·)
          (unitaryTorusHom (Fin 2) (fun k ↦ Circle.exp (![1, -1] k * t)) • ·) ∘
        projectiveBlownUpPlaneEmbedding := by
    funext x
    have h := projectiveBlownUpPlaneEmbedding_projectiveBlownUpPlaneCircleRotation t x
    rw [projectiveBlownUpPlaneEmbedding_apply (projectiveBlownUpPlaneCircleRotation t x),
      Prod.ext_iff] at h
    exact Prod.ext ((Homeomorph.symm_apply_eq _).1 h.1) ((Homeomorph.symm_apply_eq _).1 h.2)
  rw [heq]
  exact ((hh 2).prodMap (hh 1)).comp (((contMDiff_const_smul _).prodMap
    (contMDiff_const_smul _)).comp (contMDiff_projectiveBlownUpPlaneEmbedding_real ∞))

/-- **The circle action preserves the Kähler form**: the pullback of
`TauCeti.blownUpPlaneKahlerForm ε` along the rotation `x ↦ t • x` of the blown-up plane is the
form itself. Through the embedding, the rotation is the product of two diagonal unitary matrices,
which preserve the Fubini–Study forms. -/
theorem mpullback_projectiveBlownUpPlaneCircleRotation_blownUpPlaneKahlerForm (ε t : ℝ) :
    SmoothForm.mpullback (projectiveBlownUpPlaneCircleRotation t)
        (contMDiff_projectiveBlownUpPlaneCircleRotation t) (blownUpPlaneKahlerForm ε) =
      blownUpPlaneKahlerForm ε := by
  rw [blownUpPlaneKahlerForm_def, SmoothForm.mpullback_mpullback_of_comp_eq
    (contMDiff_projectiveBlownUpPlaneCircleRotation t)
    (contMDiff_projectiveBlownUpPlaneEmbedding_real ∞)
    (contMDiff_projectiveBlownUpPlaneEmbedding_real ∞)
    ((contMDiff_const_smul (unitaryTorusHom (Fin 3) fun k ↦ Circle.exp (![1, 0, -1] k * t))).prodMap
      (contMDiff_const_smul (unitaryTorusHom (Fin 2) fun k ↦ Circle.exp (![1, -1] k * t))))
    (funext fun x ↦ projectiveBlownUpPlaneEmbedding_projectiveBlownUpPlaneCircleRotation t x),
    SmoothTwoForm.mpullback_prodMap_prod (contMDiff_const_smul _) (contMDiff_const_smul _),
    SmoothForm.mpullback_smul, SmoothForm.mpullback_smul,
    ComplexProjectiveSpace.mpullback_smul_fubiniStudyForm,
    ComplexProjectiveSpace.mpullback_smul_fubiniStudyForm]

/-! ### The fundamental vector field and the moment map -/

/-- The **fundamental vector field of the circle action** on the blown-up plane: its value at `x`
is the velocity at `t = 0` of the orbit `t ↦ t • x`. -/
def blownUpPlaneCircleVectorField (x : projectiveBlownUpPlane) : TangentSpace 𝓘(ℝ, ℂ × ℂ) x :=
  mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) (fun t ↦ projectiveBlownUpPlaneCircleRotation t x) 0 (1 : ℝ)

theorem blownUpPlaneCircleVectorField_def (x : projectiveBlownUpPlane) :
    blownUpPlaneCircleVectorField x =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) (fun t ↦ projectiveBlownUpPlaneCircleRotation t x) 0 (1 : ℝ) :=
  (rfl)

/-- **The fundamental vector field in the sphere-quotient model.** The embedding of the blown-up
plane carries the fundamental vector field of the circle action to the product of the generators of
the unitary actions of `CP²` and `CP¹` at the diagonal skew-Hermitian matrices `i diag(1, 0, -1)`
and `i diag(1, -1)`. -/
theorem mfderiv_projectiveBlownUpPlaneEmbedding_blownUpPlaneCircleVectorField
    (x : projectiveBlownUpPlane) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) projectiveBlownUpPlaneEmbedding x
        (blownUpPlaneCircleVectorField x) =
      Manifold.prodVectorField (unitaryAction 2 (unitaryTorusLieMap (Fin 3) ![1, 0, -1]))
        (unitaryAction 1 (unitaryTorusLieMap (Fin 2) ![1, -1]))
        (projectiveBlownUpPlaneEmbedding x) := by
  have hΨ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ))
      projectiveBlownUpPlaneEmbedding x :=
    ((contMDiff_projectiveBlownUpPlaneEmbedding_real 1) x).mdifferentiableAt one_ne_zero
  have hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ)
      (fun t ↦ projectiveBlownUpPlaneCircleRotation t x) 0 :=
    ((contMDiff_projectiveBlownUpPlaneCircleRotation_orbit x) 0).mdifferentiableAt (by simp)
  have hc₁ := ((ComplexProjectiveSpace.contMDiff_unitaryTorusHom_smul ![1, 0, -1]
    (projectiveBlownUpPlaneEmbedding x).1) 0).mdifferentiableAt (by simp)
  have hc₂ := ((ComplexProjectiveSpace.contMDiff_unitaryTorusHom_smul ![1, -1]
    (projectiveBlownUpPlaneEmbedding x).2) 0).mdifferentiableAt (by simp)
  rw [blownUpPlaneCircleVectorField_def]
  refine (mfderiv_comp_apply_of_eq 0 hΨ hγ (projectiveBlownUpPlaneCircleRotation_zero x)
    _).symm.trans ?_
  -- Through the embedding, the orbit of `x` is the pair of orbits of the diagonal circles.
  have heq := funext fun t ↦
    projectiveBlownUpPlaneEmbedding_projectiveBlownUpPlaneCircleRotation t x
  rw [Function.comp_def, heq, mfderiv_prodMk hc₁ hc₂]
  refine (ContinuousLinearMap.prod_apply _ _ _).trans ?_
  rw [ComplexProjectiveSpace.mfderiv_unitaryTorusHom_smul,
    ComplexProjectiveSpace.mfderiv_unitaryTorusHom_smul]
  have h := Manifold.tangentSpaceProdEquiv_prodVectorField
    (unitaryAction 2 (unitaryTorusLieMap (Fin 3) ![1, 0, -1]))
    (unitaryAction 1 (unitaryTorusLieMap (Fin 2) ![1, -1])) (projectiveBlownUpPlaneEmbedding x)
  rw [Manifold.tangentSpaceProdEquiv_apply] at h
  exact h.symm

/-- Every point of the blown-up plane has unit homogeneous coordinates in the sphere-quotient
model: its image under the embedding is a pair of lines spanned by unit vectors. -/
private theorem exists_projectiveBlownUpPlaneEmbedding_eq (x : projectiveBlownUpPlane) :
    ∃ (y : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      projectiveBlownUpPlaneEmbedding x =
        (ComplexProjectiveSpace.mk 2 y, ComplexProjectiveSpace.mk 1 w) := by
  obtain ⟨y, hy⟩ := ComplexProjectiveSpace.mk_surjective 2 (projectiveBlownUpPlaneEmbedding x).1
  obtain ⟨w, hw⟩ := ComplexProjectiveSpace.mk_surjective 1 (projectiveBlownUpPlaneEmbedding x).2
  exact ⟨y, w, Prod.ext hy.symm hw.symm⟩

/-- **The height through the embedding.** On the blown-up plane, the height is minus the sum of the
components of the unitary moment maps of `CP²` at `i diag(1, 0, -1)` and of `CP¹` at
`i diag(1, -1)`, the second one scaled by `ε`: for unit vectors `y` and `w` representing the two
factors, `-(|y₀|² - |y₂|²) - ε (|w₀|² - |w₁|²)`. -/
theorem projectiveBlownUpPlaneHeight_eq_unitaryMomentMap (ε : ℝ) (x : projectiveBlownUpPlane) :
    projectiveBlownUpPlaneHeight ε x =
      -unitaryMomentMap 2 (projectiveBlownUpPlaneEmbedding x).1
          (unitaryTorusLieMap (Fin 3) ![1, 0, -1]) -
        ε * unitaryMomentMap 1 (projectiveBlownUpPlaneEmbedding x).2
          (unitaryTorusLieMap (Fin 2) ![1, -1]) := by
  obtain ⟨y, w, hx⟩ := exists_projectiveBlownUpPlaneEmbedding_eq x
  have hx' := hx
  rw [projectiveBlownUpPlaneEmbedding_apply, Prod.mk.injEq] at hx'
  have hy := EuclideanSpace.norm_sq_eq (y : EuclideanSpace ℂ (Fin 3))
  have hw := EuclideanSpace.norm_sq_eq (w : EuclideanSpace ℂ (Fin 2))
  rw [norm_eq_of_mem_sphere, one_pow, Fin.sum_univ_three] at hy
  rw [norm_eq_of_mem_sphere, one_pow, Fin.sum_univ_two] at hw
  rw [hx, apply_unitaryTorusLieMap, apply_unitaryTorusLieMap,
    ComplexProjectiveSpace.unitaryTorusRestriction_unitaryMomentMap_mk,
    ComplexProjectiveSpace.unitaryTorusRestriction_unitaryMomentMap_mk,
    projectiveBlownUpPlaneHeight_eq _ _ (Prod.ext
      (((Homeomorph.symm_apply_eq _).1 hx'.1).trans
        (ComplexProjectiveSpace.homeomorphProjectivization_mk _ y))
      (((Homeomorph.symm_apply_eq _).1 hx'.2).trans
        (ComplexProjectiveSpace.homeomorphProjectivization_mk _ w))), blownUpPlaneHeight_def]
  rw [← hy, ← hw]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- **The height is a moment map of the circle action on the blown-up plane.** For the form
`Ω = 2π (pr₁^* ω_FS + ε pr₂^* ω_FS)` restricted to `B`, the fundamental vector field `X` of the
circle action is the Hamiltonian vector field of the height `f`: `df = ι_X Ω`. This holds for every
real `ε`; for `0 < ε` the form is Kähler (`TauCeti.compatible_blownUpPlaneKahlerForm`). -/
theorem isHamiltonianVectorField_blownUpPlaneCircleVectorField (ε : ℝ) :
    (blownUpPlaneKahlerForm ε).IsHamiltonianVectorField (projectiveBlownUpPlaneHeight ε)
      blownUpPlaneCircleVectorField := by
  have hμ (m : ℕ) (θ : Fin (m + 1) → ℝ) (c : ℝ) : MDifferentiable 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ)
      fun p ↦ -c * unitaryMomentMap m p (unitaryTorusLieMap (Fin (m + 1)) θ) :=
    (contMDiff_const.mul
      (ComplexProjectiveSpace.contMDiff_unitaryMomentMap_apply _)).mdifferentiable (by simp)
  have h := ((ComplexProjectiveSpace.isHamiltonianVectorField_unitaryAction 1 ![1, 0, -1]).prod
    (ComplexProjectiveSpace.isHamiltonianVectorField_unitaryAction ε ![1, -1]) (hμ 2 _ 1)
    (hμ 1 _ ε)).mpullback (contMDiff_projectiveBlownUpPlaneEmbedding_real ∞)
    (fun x ↦ (((hμ 2 _ 1) _).comp _ mdifferentiableAt_fst).add
      (((hμ 1 _ ε) _).comp _ mdifferentiableAt_snd))
    mfderiv_projectiveBlownUpPlaneEmbedding_blownUpPlaneCircleVectorField
  rw [mul_one, ← blownUpPlaneKahlerForm_def] at h
  convert h using 1
  funext x
  rw [Function.comp_apply, projectiveBlownUpPlaneHeight_eq_unitaryMomentMap]
  ring

end TauCeti
