/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.HomologyAction
public import TauCeti.Geometry.Diffeomorphism.LieGroup
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.OnePoint.PSLAction
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Rotation
public import TauCeti.Geometry.Symplectic.Manifold.Prod.Stabilizer
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary

/-!
# Product rotations and the factor swap of `S² × S²`

On `S² × S²`, realized as the product `OnePoint ℂ × OnePoint ℂ` of two Riemann spheres, consider
the split form `ω_{a, b} = pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)` built from the Fubini–Study form
`ω_FS` (`OnePoint.fubiniStudyForm`, of total area `1`). For `a = b > 0` this is the equal-area
symplectic form of Gromov's description of the symplectomorphism group of `S² × S²`. Its
symplectomorphisms acting trivially on `H₂(S² × S²; ℤ)` form the group `G₀`
(`TauCeti.SmoothForm.homologicallyTrivialStabilizer`), which Gromov proves deformation retracts
onto the product rotations `PSU(2) × PSU(2) ≅ SO(3) × SO(3)`. This file constructs the product
rotations and the factor swap inside the symplectomorphism group, and places them with respect to
`G₀`.

**Product Möbius transformations.** A pair `(g, h)` of Möbius transformations acts on `S² × S²`
by `(x, y) ↦ (g • x, h • y)`. This is a continuous homomorphism
`TauCeti.moebiusProdHom : PSL(2, ℂ) × PSL(2, ℂ) →ₜ* Diff(S² × S²)` for the weak Whitney topology,
since the action is jointly smooth (`Diffeomorph.prodSMulContinuousMonoidHom`).

**Product rotations.** For nonzero `a` and `b`, the diffeomorphism of `(g, h)` preserves `ω_{a, b}`
exactly when `g` and `h` lie in `PSU(2)`, the image of `SU(2)` in `PSL(2, ℂ)`
(`TauCeti.moebiusProdHom_mem_diffeomorphStabilizer_iff`): a product map preserves a product form
exactly when each factor preserves its form, and the Möbius transformations preserving `ω_FS` are
those of `PSU(2)` (`OnePoint.mpullback_smul_fubiniStudyForm_eq_self_iff_mem_range_toPSL`). These
product rotations lie in `G₀`, and more generally act trivially on every singular homology group
(`TauCeti.moebiusProdHom_mem_homologicallyTrivialStabilizer`): `SU(2) × SU(2)` is path connected,
so its image is a path of symplectomorphisms from the identity, along which the action on homology
is constant.

**The factor swap.** For equal areas, the swap `(x, y) ↦ (y, x)` preserves `ω_{a, a}`
(`TauCeti.SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self`) but exchanges the classes
`A = [S² × pt]` and `B = [pt × S²]`, so it is not in `G₀`
(`TauCeti.SmoothForm.prodComm_onePoint_notMem_homologicallyTrivialStabilizer`). Hence `G₀` is a
proper subgroup of the symplectomorphism group of the equal-area form
(`TauCeti.SmoothForm.homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_fubiniStudy`).
Conjugating a product rotation by the swap exchanges its two factors
(`TauCeti.prodComm_mul_moebiusProdHom_mul_prodComm`), the relation of the semidirect product
`(PSU(2) × PSU(2)) ⋊ ℤ/2` in which the factor exchange acts on the pairs of rotations.

## Main definitions

* `TauCeti.moebiusProdHom`: the factorwise action of `PSL(2, ℂ) × PSL(2, ℂ)` on `S² × S²`, as a
  continuous homomorphism into `Diff(S² × S²)`.

## Main results

* `TauCeti.moebiusProdHom_mem_diffeomorphStabilizer_iff`: the product Möbius transformations
  preserving `ω_{a, b}` (`a, b ≠ 0`) are the product rotations.
* `TauCeti.moebiusProdHom_mem_homologicallyTrivialStabilizer`: the product rotations lie in `G₀`.
* `TauCeti.SmoothForm.prodComm_onePoint_notMem_homologicallyTrivialStabilizer`: the factor swap
  does not.
* `TauCeti.SmoothForm.homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_fubiniStudy`:
  `G₀` is a proper subgroup of the symplectomorphisms of the equal-area form.
* `TauCeti.prodComm_mul_moebiusProdHom_mul_prodComm`: the swap conjugates the rotation `(g, h)`
  to `(h, g)`.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347, §2.4 (the symplectomorphism group of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52** (2012), §9.5.
-/

public section

noncomputable section

open scoped Manifold ContDiff MatrixGroups TauCeti.ComplexManifold TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

/-- **Product Möbius transformations of `S² × S²`.** The pair `(g, h)` of Möbius transformations
acts on `OnePoint ℂ × OnePoint ℂ` by the diffeomorphism `(x, y) ↦ (g • x, h • y)`. This is a
continuous homomorphism into `Diff(S² × S²)` for the weak Whitney topology. -/
def moebiusProdHom :
    PSL(2, ℂ) × PSL(2, ℂ) →ₜ*
      ((OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
        (OnePoint ℂ × OnePoint ℂ)) :=
  Diffeomorph.prodSMulContinuousMonoidHom 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ)
    𝓘(ℝ, ℂ) ∞ PSL(2, ℂ) (OnePoint ℂ) 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) 𝓘(ℝ, ℂ)
    PSL(2, ℂ) (OnePoint ℂ)

/-- The product Möbius transformation of `(g, h)` is the product of the Möbius transformations of
`g` and of `h`. -/
theorem moebiusProdHom_apply (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    moebiusProdHom g =
      (Diffeomorph.smul 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) 𝓘(ℝ, ℂ) ∞ g.1).prodCongr
        (Diffeomorph.smul 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) 𝓘(ℝ, ℂ) ∞ g.2) :=
  Diffeomorph.prodSMulContinuousMonoidHom_apply g

@[simp]
theorem moebiusProdHom_apply_apply (g : PSL(2, ℂ) × PSL(2, ℂ)) (x : OnePoint ℂ × OnePoint ℂ) :
    moebiusProdHom g x = (g.1 • x.1, g.2 • x.2) :=
  Diffeomorph.prodSMulContinuousMonoidHom_apply_apply g x

/-- A Möbius transformation of `PSU(2)` preserves `a • ω_FS`, whatever `a`. -/
private theorem smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm (a : ℝ) {g : PSL(2, ℂ)}
    (hg : g ∈ Matrix.specialUnitaryGroup.toPSL.range) :
    Diffeomorph.smul 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) 𝓘(ℝ, ℂ) ∞ g ∈
      SmoothForm.diffeomorphStabilizer (a • OnePoint.fubiniStudyForm) := by
  rw [SmoothForm.mem_diffeomorphStabilizer, map_smul]
  exact congrArg (a • ·)
    ((OnePoint.mpullback_smul_fubiniStudyForm_eq_self_iff_mem_range_toPSL g).2 hg)

/-- A Möbius transformation preserves `a • ω_FS`, for `a ≠ 0`, exactly when it lies in
`PSU(2)`. -/
private theorem smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm_iff {a : ℝ} (ha : a ≠ 0)
    (g : PSL(2, ℂ)) :
    Diffeomorph.smul 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) 𝓘(ℝ, ℂ) ∞ g ∈
        SmoothForm.diffeomorphStabilizer (a • OnePoint.fubiniStudyForm) ↔
      g ∈ Matrix.specialUnitaryGroup.toPSL.range := by
  rw [SmoothForm.mem_diffeomorphStabilizer, map_smul,
    ← OnePoint.mpullback_smul_fubiniStudyForm_eq_self_iff_mem_range_toPSL]
  exact (smul_right_injective _ ha).eq_iff

/-- **The product Möbius transformations preserving a split form are the product rotations.** For
nonzero `a` and `b`, the diffeomorphism `(x, y) ↦ (g • x, h • y)` of `S² × S²` preserves the split
form `pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)` exactly when `g` and `h` lie in `PSU(2)`. -/
theorem moebiusProdHom_mem_diffeomorphStabilizer_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    moebiusProdHom g ∈ SmoothForm.diffeomorphStabilizer
        ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm)) ↔
      g.1 ∈ Matrix.specialUnitaryGroup.toPSL.range ∧
        g.2 ∈ Matrix.specialUnitaryGroup.toPSL.range := by
  rw [← smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm_iff ha,
    ← smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm_iff hb, moebiusProdHom_apply]
  exact SmoothTwoForm.prodCongr_mem_diffeomorphStabilizer_prod_iff

/-- A product rotation preserves every split form `pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)`, whatever
the areas `a` and `b`. -/
private theorem moebiusProdHom_mem_diffeomorphStabilizer (a b : ℝ) {g : PSL(2, ℂ) × PSL(2, ℂ)}
    (hg₁ : g.1 ∈ Matrix.specialUnitaryGroup.toPSL.range)
    (hg₂ : g.2 ∈ Matrix.specialUnitaryGroup.toPSL.range) :
    moebiusProdHom g ∈ SmoothForm.diffeomorphStabilizer
      ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm)) := by
  rw [moebiusProdHom_apply, SmoothTwoForm.prod_def]
  exact SmoothForm.prodCongr_mem_diffeomorphStabilizer
    (smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm a hg₁)
    (smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm b hg₂)

/-- **The product rotations of `S² × S²` lie in `G₀`.** For `g` and `h` in `PSU(2)` and all areas
`a` and `b`, the rotation `(x, y) ↦ (g • x, h • y)` preserves the split form
`pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)` and acts trivially on every singular homology group of
`S² × S²`; for `H₂(S² × S²; ℤ)` and `a = b` this is membership in Gromov's group `G₀`. -/
theorem moebiusProdHom_mem_homologicallyTrivialStabilizer {k : Type} [Ring k]
    {R : ModuleCat.{0} k} {m : ℕ} (a b : ℝ) {g : PSL(2, ℂ) × PSL(2, ℂ)}
    (hg₁ : g.1 ∈ Matrix.specialUnitaryGroup.toPSL.range)
    (hg₂ : g.2 ∈ Matrix.specialUnitaryGroup.toPSL.range) :
    moebiusProdHom g ∈
      ((a • OnePoint.fubiniStudyForm).prod
        (b • OnePoint.fubiniStudyForm)).homologicallyTrivialStabilizer R m := by
  -- `SU(2) × SU(2)` is path connected, so a path in it from the identity to a lift `(A, B)` of
  -- `g` gives a path of symplectomorphisms from the identity to the rotation of `g`.
  obtain ⟨A, hA⟩ := hg₁
  obtain ⟨B, hB⟩ := hg₂
  -- The rotations of `SU(2) × SU(2)`, as a continuous map into the stabilizer of the form.
  let ρ : C(Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ,
      SmoothForm.diffeomorphStabilizer
        ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm))) :=
    ⟨fun p ↦ ⟨moebiusProdHom (Matrix.specialUnitaryGroup.toPSL p.1,
        Matrix.specialUnitaryGroup.toPSL p.2),
      moebiusProdHom_mem_diffeomorphStabilizer a b ⟨p.1, rfl⟩ ⟨p.2, rfl⟩⟩,
      (moebiusProdHom.continuous.comp
        ((Matrix.specialUnitaryGroup.continuous_toPSL.comp continuous_fst).prodMk
          (Matrix.specialUnitaryGroup.continuous_toPSL.comp continuous_snd))).subtype_mk _⟩
  have hρ : ρ 1 = 1 :=
    Subtype.ext ((congrArg moebiusProdHom (Prod.ext (map_one _) (map_one _))).trans (map_one _))
  have hg : ρ (A, B) = ⟨moebiusProdHom g, moebiusProdHom_mem_diffeomorphStabilizer a b
      ⟨A, hA⟩ ⟨B, hB⟩⟩ := Subtype.ext (congrArg moebiusProdHom (Prod.ext hA hB))
  have hj := (PathConnectedSpace.joined (1 : Matrix.specialUnitaryGroup (Fin 2) ℂ ×
    Matrix.specialUnitaryGroup (Fin 2) ℂ) (A, B)).map ρ.continuous
  rw [hρ, hg] at hj
  exact SmoothForm.coe_mem_homologicallyTrivialStabilizer_of_joined hj

/-- **The swap exchanges the factors of a product rotation.** Conjugating the product Möbius
transformation of `(g, h)` by the factor swap of `S² × S²` gives that of `(h, g)`. -/
theorem prodComm_mul_moebiusProdHom_mul_prodComm (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞ * moebiusProdHom g *
        Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞ =
      moebiusProdHom g.swap :=
  Diffeomorph.ext fun x ↦ by simp [Diffeomorph.coe_prodComm]


namespace SmoothForm

/-- **The factor swap of `S² × S²` is not in `G₀`.** For every smooth form `σ` on `S² × S²`, such
as the equal-area form `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, which the swap preserves, the swap
`(x, y) ↦ (y, x)` acts nontrivially on `H₂(S² × S²; ℤ)`: it exchanges the classes `A = [S² × pt]`
and `B = [pt × S²]`. -/
theorem prodComm_onePoint_notMem_homologicallyTrivialStabilizer {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}
    (σ : SmoothForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) F j) :
    Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞ ∉
      σ.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  (complexHomologicalOrientation (OnePoint ℂ)).prodComm_notMem_homologicallyTrivialStabilizer
    Complex.finrank_real_complex two_ne_zero σ

/-- **`G₀` is a proper subgroup of the symplectomorphisms of equal-area `S² × S²`.** The group of
diffeomorphisms preserving `pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)` and acting trivially on
`H₂(S² × S²; ℤ)` is strictly smaller than the group of all diffeomorphisms preserving that form:
the factor swap preserves the form but exchanges the two rulings. -/
theorem homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_fubiniStudy
    (a : ℝ) :
    ((a • OnePoint.fubiniStudyForm).prod
        (a • OnePoint.fubiniStudyForm)).homologicallyTrivialStabilizer
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 <
      diffeomorphStabilizer
        ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)) :=
  IsConcreteLE.lt_iff_le_and_exists.2
    ⟨homologicallyTrivialStabilizer_le_diffeomorphStabilizer, _,
      SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self _,
      prodComm_onePoint_notMem_homologicallyTrivialStabilizer _⟩

end SmoothForm

end TauCeti
