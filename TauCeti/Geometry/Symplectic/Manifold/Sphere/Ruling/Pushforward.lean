/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.HomeomorphAction
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Incidence
import TauCeti.Geometry.Manifold.Degree.Homological

/-!
# Pushing incident ruling spheres forward by homologically trivial diffeomorphisms

Let `S² = OnePoint ℂ` be the Riemann sphere. The homology class of a sphere `u : S² → S² × S²` is
`m A + n B`, where `A = [S² × pt]` and `B = [pt × S²]` are the two ruling classes and `(m, n)` is
the bidegree of `u`, the pair of mapping degrees of `pr₁ ∘ u` and `pr₂ ∘ u` for the complex
orientation of the sphere. A diffeomorphism `φ` of `S² × S²` acting trivially on
`H₂(S² × S²; ℤ)`, such as an element of Gromov's group `G₀` of symplectomorphisms
(`TauCeti.SmoothForm.homologicallyTrivialStabilizer`), therefore preserves bidegrees:
`pr_i ∘ φ ∘ u` and `pr_i ∘ u` send the fundamental class of `S²` to the same class
`(pr_i)_* u_* [S²]`, so they have the same degree
(`TauCeti.Manifold.Orientation.degree_comp_comp_eq_of_singularHomologyAction_eq_one`).

Composing with `φ` also turns `J`-holomorphic spheres into `φ_* J`-holomorphic spheres, where
`φ_* J = (φ⁻¹)^* J` is the pushforward of the almost complex structure `J`
(`TauCeti.SmoothAlmostComplexStructure.pullback`). Hence postcomposition with `φ` carries the
space `TauCeti.rulingIncidence J p₀` of incident pairs `(u, v)` of `J`-holomorphic spheres in the
classes `A` and `B` with `u p₀ = v p₀` into the incidence space for `φ_* J`
(`TauCeti.comp_mem_rulingIncidence_pullback_symm`), and the inverse of `φ` carries it back
(`TauCeti.comp_mem_rulingIncidence_pullback_symm_iff`). The two incidence spaces are therefore
homeomorphic for the compact-open topology (`TauCeti.rulingIncidenceHomeomorphPullbackSymm`).

In Gromov's computation of the symplectomorphism group of equal-area `S² × S²`, these incidence
spaces are the fibres, over the tame almost complex structures `J`, of the space `E` of triples
`(J, u, v)`, and `φ ∈ G₀` acts on `E` by `(J, u, v) ↦ (φ_* J, φ ∘ u, φ ∘ v)`. Applied to the
standard incident pair `(z ↦ (z, p₀), w ↦ (p₀, w))` of the product structure `J₀`
(`TauCeti.rulingLeafPair_mem_rulingIncidence`), this is the map `G₀ → E` that pushes the standard
data forward. A diffeomorphism acting nontrivially on `H₂`, such as the factor swap, need not
preserve bidegrees: the swap exchanges the classes `A` and `B`.

## Main results

* `TauCeti.comp_mem_rulingIncidence_pullback_symm`: postcomposition with a diffeomorphism acting
  trivially on `H₂(S² × S²; ℤ)` maps the incidence space for `J` into that for `φ_* J`.
* `TauCeti.comp_mem_rulingIncidence_pullback_symm_iff`: it maps exactly the incidence space for
  `J` into that for `φ_* J`.
* `TauCeti.rulingIncidenceHomeomorphPullbackSymm`: the resulting homeomorphism of incidence spaces.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §2.4 (the symplectomorphism group of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.5 (the symplectomorphism group of `S² × S²`).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

variable {φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
    (OnePoint ℂ × OnePoint ℂ)}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
  {p₀ : OnePoint ℂ}
  {e : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)}

/-- A smooth sphere `u` in `S² × S²` and its image `φ ∘ u` under a diffeomorphism acting trivially
on `H₂(S² × S²; ℤ)` have the same degree after a smooth map `p : S² × S² → S²`, for instance
either projection. -/
private theorem degree_comp_comp_diffeomorph_eq
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1)
    {u : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
    {p : C(OnePoint ℂ × OnePoint ℂ, OnePoint ℂ)}
    (hp : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ p) :
    degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (p ∘ φ ∘ u) =
    degree ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (p ∘ u) := by
  rw [Diffeomorph.toHomeomorphHom_apply] at hφ
  have hφu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (p ∘ φ.toHomeomorph ∘ u) := by
    rw [Diffeomorph.coe_toHomeomorph]
    exact (hp.comp (φ.contMDiff.comp hu)).of_le (by simp)
  have h := Manifold.Orientation.degree_comp_comp_eq_of_singularHomologyAction_eq_one
    Complex.finrank_real_complex ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
    ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))) hφ u p
    hφu ((hp.comp hu).of_le (by simp))
  rwa [Diffeomorph.coe_toHomeomorph] at h

/-- **Homologically trivial diffeomorphisms push incident ruling spheres forward.** Let `φ` be a
diffeomorphism of `S² × S²` acting trivially on `H₂(S² × S²; ℤ)`, such as an element of Gromov's
group `G₀`. If `(u, v)` is an incident pair of `J`-holomorphic spheres in the ruling classes
`A` and `B`, then `(φ ∘ u, φ ∘ v)` is an incident pair of `φ_* J`-holomorphic spheres in the same
classes, where `φ_* J = (φ⁻¹)^* J`. -/
theorem comp_mem_rulingIncidence_pullback_symm
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1)
    (he : e ∈ rulingIncidence J p₀) :
    (φ.toHomeomorph.toContinuousMap.comp e.1, φ.toHomeomorph.toContinuousMap.comp e.2) ∈
      rulingIncidence (SmoothAlmostComplexStructure.pullback φ.symm J) p₀ := by
  obtain ⟨⟨hu, huhol, hu₁, hu₂⟩, ⟨hv, hvhol, hv₁, hv₂⟩, hp₀⟩ := mem_rulingIncidence_iff.1 he
  -- `φ` is holomorphic from `J` to `φ_* J`, since pulling `φ_* J` back along `φ` gives `J`.
  have hφhol : IsPseudoholomorphic J (SmoothAlmostComplexStructure.pullback φ.symm J) φ := by
    simpa using SmoothAlmostComplexStructure.isPseudoholomorphic_pullback φ
      (SmoothAlmostComplexStructure.pullback φ.symm J)
  exact mem_rulingIncidence_iff.2
    ⟨⟨φ.contMDiff.comp hu, hφhol.comp huhol,
        (degree_comp_comp_diffeomorph_eq hφ hu (p := ContinuousMap.fst) contMDiff_fst).trans hu₁,
        (degree_comp_comp_diffeomorph_eq hφ hu (p := ContinuousMap.snd) contMDiff_snd).trans hu₂⟩,
      ⟨φ.contMDiff.comp hv, hφhol.comp hvhol,
        (degree_comp_comp_diffeomorph_eq hφ hv (p := ContinuousMap.fst) contMDiff_fst).trans hv₁,
        (degree_comp_comp_diffeomorph_eq hφ hv (p := ContinuousMap.snd) contMDiff_snd).trans hv₂⟩,
      congrArg φ hp₀⟩

/-- **Homologically trivial diffeomorphisms identify the incidence spaces.** For a diffeomorphism
`φ` of `S² × S²` acting trivially on `H₂(S² × S²; ℤ)`, a pair `(u, v)` is an incident pair of
`J`-holomorphic ruling spheres exactly when `(φ ∘ u, φ ∘ v)` is an incident pair of
`φ_* J`-holomorphic ruling spheres: the inverse of `φ` also acts trivially and carries `φ_* J`
back to `J`. -/
theorem comp_mem_rulingIncidence_pullback_symm_iff
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1) :
    (φ.toHomeomorph.toContinuousMap.comp e.1, φ.toHomeomorph.toContinuousMap.comp e.2) ∈
        rulingIncidence (SmoothAlmostComplexStructure.pullback φ.symm J) p₀ ↔
      e ∈ rulingIncidence J p₀ := by
  refine ⟨fun he ↦ ?_, comp_mem_rulingIncidence_pullback_symm hφ⟩
  have hφ' : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ.symm) = 1 := by
    rw [← Diffeomorph.inv_def, map_inv, map_inv, hφ, inv_one]
  have h := comp_mem_rulingIncidence_pullback_symm hφ' he
  rw [Diffeomorph.symm_symm, SmoothAlmostComplexStructure.pullback_pullback_symm] at h
  convert h using 2 <;> ext <;> simp

/-- **The homeomorphism of incidence spaces induced by a homologically trivial diffeomorphism.**
Postcomposition with a diffeomorphism `φ` of `S² × S²` acting trivially on `H₂(S² × S²; ℤ)`
identifies the incident pairs of `J`-holomorphic ruling spheres with those of
`φ_* J`-holomorphic ruling spheres, for the compact-open topology. -/
def rulingIncidenceHomeomorphPullbackSymm
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1)
    (J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ))
    (p₀ : OnePoint ℂ) :
    rulingIncidence J p₀ ≃ₜ rulingIncidence (SmoothAlmostComplexStructure.pullback φ.symm J) p₀ :=
  (((Homeomorph.refl _).arrowCongr φ.toHomeomorph).prodCongr
    ((Homeomorph.refl _).arrowCongr φ.toHomeomorph)).subtype fun _ ↦
      (comp_mem_rulingIncidence_pullback_symm_iff hφ).symm

/-- `TauCeti.rulingIncidenceHomeomorphPullbackSymm` composes both spheres of the pair with `φ`. -/
@[simp]
theorem coe_rulingIncidenceHomeomorphPullbackSymm_apply
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1)
    (e : rulingIncidence J p₀) :
    (rulingIncidenceHomeomorphPullbackSymm hφ J p₀ e :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)) =
      (φ.toHomeomorph.toContinuousMap.comp e.val.1,
        φ.toHomeomorph.toContinuousMap.comp e.val.2) := by
  ext <;> rfl

/-- The inverse of `TauCeti.rulingIncidenceHomeomorphPullbackSymm` composes both spheres of the
pair with `φ⁻¹`. -/
@[simp]
theorem coe_rulingIncidenceHomeomorphPullbackSymm_symm_apply
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1)
    (e : rulingIncidence (SmoothAlmostComplexStructure.pullback φ.symm J) p₀) :
    ((rulingIncidenceHomeomorphPullbackSymm hφ J p₀).symm e :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)) =
      (φ.symm.toHomeomorph.toContinuousMap.comp e.val.1,
        φ.symm.toHomeomorph.toContinuousMap.comp e.val.2) := by
  ext <;> rfl

end TauCeti
