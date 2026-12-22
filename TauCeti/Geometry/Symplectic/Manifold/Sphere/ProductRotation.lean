/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.HomologyAction
public import TauCeti.Geometry.Diffeomorphism.LieGroup
public import TauCeti.Geometry.Manifold.Instances.OnePoint.PSLAction
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Rotation
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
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
since the action is jointly smooth (`Diffeomorph.prodSMulContinuousMonoidHom`). Being holomorphic
in each factor, these maps preserve the product complex structure `J₀ = i × i`
(`TauCeti.pullback_moebiusProdHom_ofComplexManifold_prod`).

**Product rotations.** For nonzero `a` and `b`, the diffeomorphism of `(g, h)` preserves `ω_{a, b}`
exactly when `g` and `h` lie in `PSU(2)`, the image of `SU(2)` in `PSL(2, ℂ)`
(`TauCeti.moebiusProdHom_mem_diffeomorphStabilizer_iff`): a product map preserves a product form
exactly when each factor preserves its form, and for `a ≠ 0` the Möbius transformations
preserving `a • ω_FS` are those of `PSU(2)`
(`OnePoint.smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm_iff`). These product rotations lie
in `G₀`, and more generally act trivially on every singular homology group
(`TauCeti.moebiusProdHom_mem_homologicallyTrivialStabilizer`): `SU(2) × SU(2)` is path connected,
so its image is a path of symplectomorphisms from the identity, along which the action on homology
is constant.

**The factor swap.** For equal areas, the swap `(x, y) ↦ (y, x)` preserves `ω_{a, a}`
(`TauCeti.SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self`) but exchanges the classes
`A = [S² × pt]` and `B = [pt × S²]`, so it is not in `G₀`
(`TauCeti.SmoothForm.prodComm_onePoint_notMem_homologicallyTrivialStabilizer`). Hence `G₀` is a
proper subgroup of the symplectomorphism group of the equal-area form
(`TauCeti.HomologicalOrientation.homologicallyTrivialStabilizer_lt_diffeomorphStabilizer_prod_self`
applied to `TauCeti.complexHomologicalOrientation`).
Conjugating a product rotation by the swap exchanges its two factors
(`TauCeti.prodComm_mul_moebiusProdHom_mul_prodComm`), the relation of the semidirect product
`(PSU(2) × PSU(2)) ⋊ ℤ/2` in which the factor exchange acts on the pairs of rotations.

## Main definitions

* `TauCeti.moebiusProdHom`: the factorwise action of `PSL(2, ℂ) × PSL(2, ℂ)` on `S² × S²`, as a
  continuous homomorphism into `Diff(S² × S²)`.

## Main results

* `TauCeti.moebiusProdHom_injective`: a pair of Möbius transformations is determined by its
  product transformation.
* `TauCeti.pullback_moebiusProdHom_ofComplexManifold_prod`: the product Möbius transformations
  preserve the product complex structure `J₀ = i × i`.
* `TauCeti.moebiusProdHom_mem_diffeomorphStabilizer_iff`: the product Möbius transformations
  preserving `ω_{a, b}` (`a, b ≠ 0`) are the product rotations.
* `TauCeti.moebiusProdHom_mem_homologicallyTrivialStabilizer`: the product rotations lie in `G₀`
  (the factor swap does not:
  `TauCeti.SmoothForm.prodComm_onePoint_notMem_homologicallyTrivialStabilizer`).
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

/-- **The product Möbius transformations are faithful**: `PSL(2, ℂ)` acts faithfully on the
Riemann sphere, so a pair of Möbius transformations is determined by its product transformation. -/
theorem moebiusProdHom_injective : Function.Injective moebiusProdHom := by
  intro g g' h
  refine Prod.ext (eq_of_smul_eq_smul fun z : OnePoint ℂ ↦ ?_)
    (eq_of_smul_eq_smul fun w : OnePoint ℂ ↦ ?_)
  · simpa using congrArg Prod.fst (DFunLike.congr_fun h (z, z))
  · simpa using congrArg Prod.snd (DFunLike.congr_fun h (w, w))

/-- **The product Möbius transformations preserve the product complex structure.** Pulling the
product `J₀ = i × i` of the complex structures of the two Riemann spheres back along the product
Möbius transformation of `g` gives `J₀` again. -/
theorem pullback_moebiusProdHom_ofComplexManifold_prod (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))).pullback
          (moebiusProdHom g) =
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) := by
  refine ((SmoothAlmostComplexStructure.eq_pullback_iff_isPseudoholomorphic _ _).2 ?_).symm
  -- Each component `(x, y) ↦ g.i • pr_i (x, y)` is a Möbius transformation after a holomorphic
  -- projection.
  have hcomp (i : PSL(2, ℂ)) : IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (i • · : OnePoint ℂ → _) :=
    isPseudoholomorphic_ofComplexManifold_iff.2
      ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := ω) i).mdifferentiable (by simp))
  have h₁ : Prod.fst ∘ moebiusProdHom g = (g.1 • ·) ∘ Prod.fst := funext fun _ ↦ by simp
  have h₂ : Prod.snd ∘ moebiusProdHom g = (g.2 • ·) ∘ Prod.snd := funext fun _ ↦ by simp
  rw [SmoothAlmostComplexStructure.isPseudoholomorphic_prod_iff, h₁, h₂]
  exact ⟨(hcomp g.1).comp SmoothAlmostComplexStructure.isPseudoholomorphic_fst_prod,
    (hcomp g.2).comp SmoothAlmostComplexStructure.isPseudoholomorphic_snd_prod⟩

/-- **The product Möbius transformations preserving a split form are the product rotations.** For
nonzero `a` and `b`, the diffeomorphism `(x, y) ↦ (g • x, h • y)` of `S² × S²` preserves the split
form `pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)` exactly when `g` and `h` lie in `PSU(2)`. -/
theorem moebiusProdHom_mem_diffeomorphStabilizer_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (g : PSL(2, ℂ) × PSL(2, ℂ)) :
    moebiusProdHom g ∈ SmoothForm.diffeomorphStabilizer
        ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm)) ↔
      g.1 ∈ Matrix.specialUnitaryGroup.toPSL.range ∧
        g.2 ∈ Matrix.specialUnitaryGroup.toPSL.range := by
  rw [← OnePoint.smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm_iff ha,
    ← OnePoint.smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm_iff hb, moebiusProdHom_apply]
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
    (OnePoint.smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm a hg₁)
    (OnePoint.smul_mem_diffeomorphStabilizer_smul_fubiniStudyForm b hg₂)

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

end TauCeti
