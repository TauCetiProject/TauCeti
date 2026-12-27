/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.Stiefel.DegreeRaising
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Pontryagin
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Circle
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Sphere
import TauCeti.AlgebraicTopology.Sphere.MeridianLoop
import TauCeti.AlgebraicTopology.Sphere.Stiefel.MeridianProduct
import TauCeti.AlgebraicTopology.Sphere.Stiefel.RotationFamily
import TauCeti.Geometry.Manifold.Instances.Stiefel.Projection
import TauCeti.Geometry.Sphere.Connected

/-!
# The Stiefel class of an even-dimensional sphere is nonzero

Let `p` be a point of the unit sphere `Sⁿ` of a real inner product space `E` of dimension `n + 1`,
and let `Σ_p = V₂(p^⊥)` be the Stiefel manifold of orthonormal two-frames of the tangent space
`p^⊥`, a closed manifold of dimension `2n - 3`. Barraud–Damian–Humilière–Oancea (Example 6.16)
attach to each frame a double loop at `p` (`TauCeti.stiefelDoubleLoop`), and their
Proposition 6.17 asserts that for even `n` the class `σ_{p*}[Σ_p] ∈ H_{2n-3}(Ω²Sⁿ; ℤ)` is nonzero.
This file proves it for every even `n ≥ 4` and every integral fundamental class `[Σ_p]`.

The proof follows the source. The degree-raising map `β_* : H_*(Ω²Sⁿ) → H_{*+1}(ΩSⁿ)` sends
`σ_{p*}[Σ_p]` to the image of `[S¹] × [Σ_p]` under `α ∘ τ`
(`TauCeti.map_stiefelDoubleLoop_comp_degreeRaising`), where `τ` is the Stiefel rotation family
and `α(u, w) = γ_w · γ_u⁻¹` the meridian loops. The cross product `[S¹] × [Σ_p]` is a
fundamental class of `S¹ × Σ_p` (`TauCeti.isFundamentalClass_leftUnitor_singularHomologyCross`),
which `τ` sends to `±2 [S × S]`, for `S = S^{n-1}` the unit sphere of `p^⊥`, because `n` is even
(`TauCeti.singularHomologyMap_stiefelRotationFamily_eq_two_smul_or_eq_neg_two_smul`). The
meridian loops send `[S] × [S]` to the Pontryagin product `± λ_*[S] · λ'_*[S]`
(`TauCeti.map_meridianLoop_singularHomologyCross`), and both factors are nonzero classes of
`H_{n-1}(ΩSⁿ; ℤ)`: `λ_*` and `λ'_*` are isomorphisms in this degree
(`TauCeti.isIso_singularHomologyFunctor_map_meridianLoopFixedReturn`,
`TauCeti.isIso_singularHomologyFunctor_map_meridianLoopFixedDeparture`). Finally the Pontryagin
product of two nonzero classes of `H_{n-1}(ΩSⁿ; ℤ)` is nonzero
(`TauCeti.pontryaginMul_ne_zero_mooreLoopSpace_sphere`), so `±2 x x' ≠ 0`, and hence
`σ_{p*}[Σ_p] ≠ 0`.

The dimension `n = 2` is excluded: there `Σ_p = O(2)` is not connected, and the source treats it
through one of its components (Remark 6.19).

## Main results

* `TauCeti.singularHomologyMap_stiefelDoubleLoop_ne_zero`: for even `n ≥ 4`, the double loops
  `σ_p` send every integral fundamental class of `V₂(p^⊥)` to a nonzero class of
  `H_{2n-3}(Ω²Sⁿ; ℤ)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.2, Example 6.16 and
  Proposition 6.17.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Metric Module AlgebraicTopology

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)

/-- The tangent space `p^⊥` of `Sⁿ`, `n = 2m + 2`, has dimension `2m + 2`. -/
private theorem finrank_orthogonal_eq {m : ℕ} (hE : finrank ℝ E = 2 * m + 3) :
    finrank ℝ (ℝ ∙ (p : E))ᗮ = 2 * m + 1 + 1 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : Fact (finrank ℝ E = 2 * m + 2 + 1) := ⟨hE⟩
  exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p)

/-- The rotating meridian loops `S¹ × V₂(p^⊥) → Ω_p Sⁿ` are the meridian loops `α` after the Stiefel
rotation family `τ`, once `S¹ × V₂(p^⊥)` is identified with `V₂(p^⊥) × S¹ ⊆ V₂(p^⊥) × ℂ`. -/
private theorem ofHom_comp_ofHom_stiefelRotationFamily_comp_ofHom_meridianLoop :
    TopCat.ofHom ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr
        (EuclideanSpace.sphereHomeomorphCircle.trans Circle.homeomorphSphere))).toContinuousMap ≫
      (TopCat.ofHom ⟨stiefelRotationFamily, continuous_stiefelRotationFamily⟩ :
        TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2 × sphere (0 : ℂ) 1) ⟶
          TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) ≫
      TopCat.ofHom ((MooreLoopSpace.homotopyEquivPath p).symm.toFun.comp
        ⟨meridianLoop p, continuous_meridianLoop p⟩) =
    TopCat.ofHom ((meridianLoopRotation p).comp ContinuousMap.prodSwap) ≫
      TopCat.ofHom (MooreLoopSpace.homotopyEquivPath p).symm.toFun :=
  TopCat.ext fun ⟨z, x⟩ ↦ by simp

/-- For `n = 2m + 2`, the meridian loops `α(u, w) = γ_w · γ_u⁻¹` send any nonzero
multiple of the cross product `[S] × [S]` of an integral fundamental class of the unit tangent
sphere `S = S(p^⊥)` with itself to a nonzero class. By the meridian product formula the image is
`± λ_*[S] · λ'_*[S]` up to the multiple, and both factors are nonzero classes of
`H_{n-1}(ΩSⁿ; ℤ)`, as `λ_*` and `λ'_*` are isomorphisms there and `[S]` is not torsion. -/
private theorem smul_map_meridianLoop_singularHomologyCross_ne_zero {m : ℕ}
    (hE : finrank ℝ E = 2 * m + 3)
    {σ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m + 1)).obj (𝟙_ _)).obj
      (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1))}
    (hσ : IsFundamentalClass (M := sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (N := 𝟙_ (ModuleCat.{0} ℤ)) σ)
    {s : ℤ} (hs : s ≠ 0) :
    s • (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj
      (𝟙_ _)).map (TopCat.ofHom ((MooreLoopSpace.homotopyEquivPath p).symm.toFun.comp
        ⟨meridianLoop p, continuous_meridianLoop p⟩) :
          TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) ⊗ TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) ⟶ _)
      ).hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).map
        (λ_ (𝟙_ _)).hom).app (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) ⊗
          TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1))
        ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
          (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1))
          (𝟙_ _) (𝟙_ _) (2 * m + 1) (2 * m + 1) (2 * (2 * m) + 1 + 1) (by omega)).hom
            (σ ⊗ₜ σ))) ≠ 0 := by
  intro h2
  have hW := finrank_orthogonal_eq p hE
  have : Fact (finrank ℝ (ℝ ∙ (p : E))ᗮ = 2 * m + 1 + 1) := ⟨hW⟩
  have : Nontrivial (ℝ ∙ (p : E))ᗮ := Module.nontrivial_of_finrank_eq_succ hW
  obtain ⟨u₀, hu₀⟩ := NormedSpace.sphere_nonempty (x := (0 : (ℝ ∙ (p : E))ᗮ)).2 zero_le_one
  -- By the meridian product formula, a Pontryagin product of the two classes vanishes.
  have h3 := (congrArg (s • ·) (map_meridianLoop_singularHomologyCross p ⟨u₀, hu₀⟩ ℤ
    (by omega : 2 * m + 1 + (2 * m + 1) = 2 * (2 * m) + 1 + 1) σ σ)).symm.trans h2
  simp only [smul_smul] at h3
  -- Both factors are nonzero, as `λ_*` and `λ'_*` are injective and `σ` is not torsion.
  have hσ0 : ∀ c : ℤ, c ≠ 0 → c • σ ≠ 0 := fun c hc h ↦
    hc ((IsFundamentalClass.smul_eq_zero_iff (E := EuclideanSpace ℝ (Fin (2 * m + 1))) (by simp)
      hσ).1 ((int_smul_eq_zsmul _ c σ).trans h))
  have hc : s * (-1) ^ ((2 * m + 1) * (2 * m + 1)) ≠ 0 := mul_ne_zero hs (by simp)
  have hret := isIso_singularHomologyFunctor_map_meridianLoopFixedReturn p (m := 2 * m)
    (by omega) ⟨u₀, hu₀⟩
  have hdep := isIso_singularHomologyFunctor_map_meridianLoopFixedDeparture p (m := 2 * m)
    (by omega) ⟨u₀, hu₀⟩
  have hinj := fun f : C(sphere (0 : (ℝ ∙ (p : E))ᗮ) 1, Path p p) ↦
    (MooreLoopSpace.homotopyEquivPath p).symm.injective_singularHomologyFunctor_map_comp_iff
      (𝟙_ (ModuleCat.{0} ℤ)) (2 * m + 1) f
  refine pontryaginMul_ne_zero_mooreLoopSpace_sphere (m := 2 * m + 1) (by omega) (by omega) p
    (N := 2 * (2 * m) + 1 + 1) (by omega)
    (a := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m + 1)).obj (𝟙_ _)).map
      (TopCat.ofHom ((MooreLoopSpace.homotopyEquivPath p).symm.toFun.comp
        (meridianLoopFixedReturn p ⟨u₀, hu₀⟩))) ((s * (-1) ^ ((2 * m + 1) * (2 * m + 1))) • σ))
    (b := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m + 1)).obj (𝟙_ _)).map
      (TopCat.ofHom ((MooreLoopSpace.homotopyEquivPath p).symm.toFun.comp
        (meridianLoopFixedDeparture p ⟨u₀, hu₀⟩))) σ)
    (fun h ↦ hσ0 _ hc ((hinj _).2 (ConcreteCategory.bijective_of_isIso _).1
      (h.trans (map_zero _).symm)))
    (fun h ↦ (hσ0 1 one_ne_zero) ((one_smul ℤ σ).trans ((hinj _).2
      (ConcreteCategory.bijective_of_isIso _).1 (h.trans (map_zero _).symm))))
    ?_
  simp only [map_zsmul]
  exact h3

/-- For `n = 2m + 2` with `m ≠ 0`, the Stiefel rotation family `τ` sends an integral fundamental
class of `V₂(p^⊥) × S¹` to a nonzero multiple, `±2`, of the cross product `[S] × [S]` of an integral
fundamental class of `S = S(p^⊥)` with itself. -/
private theorem exists_ne_zero_map_stiefelRotationFamily_eq_smul {m : ℕ}
    (hE : finrank ℝ E = 2 * m + 3) (hm : m ≠ 0)
    {ρ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj (𝟙_ _)).obj
      (TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2 × sphere (0 : ℂ) 1))}
    (hρ : IsFundamentalClass (M := stiefel (ℝ ∙ (p : E))ᗮ 2 × sphere (0 : ℂ) 1) ρ)
    {σ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m + 1)).obj (𝟙_ _)).obj
      (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1))}
    (hσ : IsFundamentalClass (M := sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (N := 𝟙_ (ModuleCat.{0} ℤ)) σ) :
    ∃ s : ℤ, s ≠ 0 ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj (𝟙_ _)).map
        (TopCat.ofHom ⟨stiefelRotationFamily, continuous_stiefelRotationFamily⟩ :
          TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2 × sphere (0 : ℂ) 1) ⟶
            TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : (ℝ ∙ (p : E))ᗮ) 1))).hom ρ =
        s • ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).map
          (λ_ (𝟙_ _)).hom).app (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) ⊗
            TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1))
          ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
            (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1))
            (𝟙_ _) (𝟙_ _) (2 * m + 1) (2 * m + 1) (2 * (2 * m) + 1 + 1) (by omega)).hom
              (σ ⊗ₜ σ)) := by
  have hW := finrank_orthogonal_eq p hE
  have : FiniteDimensional ℝ (ℝ ∙ (p : E))ᗮ := Module.finite_of_finrank_eq_succ hW
  have : Fact (finrank ℝ (ℝ ∙ (p : E))ᗮ = 2 * m + 1 + 1) := ⟨hW⟩
  have := pathConnectedSpace_sphere_of_finrank_eq (n := 2 * m) hW 0 zero_le_one
  rcases singularHomologyMap_stiefelRotationFamily_eq_two_smul_or_eq_neg_two_smul
    (E := (ℝ ∙ (p : E))ᗮ) (n := 2 * m) (even_two_mul m) (by omega) hρ
    (isFundamentalClass_leftUnitor_singularHomologyCross (E := EuclideanSpace ℝ (Fin (2 * m + 1)))
      (F := EuclideanSpace ℝ (Fin (2 * m + 1))) (by simp) (by simp) _ hσ hσ) with h | h
  exacts [⟨2, two_ne_zero, h⟩, ⟨-2, by norm_num, h⟩]

/-- **The Stiefel class of an even-dimensional sphere is nonzero** (Barraud–Damian–Humilière–Oancea,
Proposition 6.17). Let `p` be a point of the unit sphere `Sⁿ` of a real inner product space of
dimension `n + 1 = 2m + 3`, so that `n = 2m + 2` is even, with `m ≠ 0`. The double loops
`σ_p : V₂(p^⊥) → Ω²Sⁿ` (`TauCeti.stiefelDoubleLoop`) send any integral fundamental class `μ` of
the Stiefel manifold `V₂(p^⊥)`, of dimension `2n - 3 = 4m + 1`, to a nonzero class of
`H_{2n-3}(Ω²Sⁿ; ℤ)`. -/
theorem singularHomologyMap_stiefelDoubleLoop_ne_zero {m : ℕ} (hE : finrank ℝ E = 2 * m + 3)
    (hm : m ≠ 0)
    {μ : ((TopCat.toSSet.obj (TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2))).homology
      (ModuleCat.of ℤ ℤ) (4 * m + 1) : ModuleCat.{0} ℤ)}
    (hμ : IsFundamentalClass μ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (4 * m + 1)).obj (𝟙_ _)).map
      (TopCat.ofHom ⟨stiefelDoubleLoop p, continuous_stiefelDoubleLoop p⟩ :
        TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2) ⟶
          TopCat.of ((⟨sphere (0 : E) 1, p⟩ : BasedTopologicalSpace).iteratedLoopSpace 2).carrier))
      μ ≠ 0 := by
  intro h0
  have hW := finrank_orthogonal_eq p hE
  have : FiniteDimensional ℝ (ℝ ∙ (p : E))ᗮ := Module.finite_of_finrank_eq_succ hW
  have : Fact (finrank ℝ (ℝ ∙ (p : E))ᗮ = 2 * m + 1 + 1) := ⟨hW⟩
  have := pathConnectedSpace_stiefel (E := (ℝ ∙ (p : E))ᗮ) (k := 2) (by omega)
  obtain ⟨σ, hσ⟩ : ∃ σ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m + 1)).obj
      (𝟙_ _)).obj (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)),
      IsFundamentalClass (M := sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (N := 𝟙_ (ModuleCat.{0} ℤ)) σ :=
    exists_isFundamentalClass_sphere (E := (ℝ ∙ (p : E))ᗮ) (d := 2 * m) (by omega) ℤ
  -- Step 1: the degree-raising map sends the class to the image of `ρ = [S¹] × μ` under
  -- `α ∘ τ`, so `α ∘ τ` kills `ρ`.
  let ρ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).map
    (λ_ (𝟙_ _)).hom).app (TopCat.of Sphere1 ⊗ TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2))
    ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ) (TopCat.of Sphere1)
      (TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2)) (𝟙_ _) (𝟙_ _) 1 (4 * m + 1) (2 * (2 * m) + 1 + 1)
      (by omega)).hom ((circleFundamentalClass (𝟙_ (ModuleCat.{0} ℤ))).hom 1 ⊗ₜ μ))
  have h1 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj (𝟙_ _)).map
      (TopCat.ofHom ((meridianLoopRotation p).comp ContinuousMap.prodSwap))).hom ρ = 0 := by
    refine (ConcreteCategory.congr_hom (map_stiefelDoubleLoop_comp_degreeRaising ℤ p (4 * m + 1)
      (2 * (2 * m) + 1 + 1) (by omega)) μ).symm.trans ?_
    exact (congrArg (degreeRaising (𝟙_ (ModuleCat.{0} ℤ)) ⟨sphere (0 : E) 1, p⟩ (4 * m + 1)
      (2 * (2 * m) + 1 + 1) (by omega)).hom h0).trans (map_zero _)
  have hfac := congrArg ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj
    (𝟙_ _)).map (ofHom_comp_ofHom_stiefelRotationFamily_comp_ofHom_meridianLoop p)
  simp only [Functor.map_comp] at hfac
  -- Step 2: `ρ` is a fundamental class of `S¹ × V₂(p^⊥)`.
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have hρ : IsFundamentalClass (M := Sphere1 × stiefel (ℝ ∙ (p : E))ᗮ 2) ρ :=
    isFundamentalClass_leftUnitor_singularHomologyCross (E := EuclideanSpace ℝ (Fin 1))
      (F := Fin (2 * finrank ℝ (ℝ ∙ (p : E))ᗮ - (2 + 1).choose 2) → ℝ) (by simp)
      ((finrank_stiefelTwoModel (n := 2 * m)).trans (by ring)) _
      (isFundamentalClass_circleFundamentalClass ℤ) hμ
  -- Step 3: `τ` sends the class of `V₂(p^⊥) × S¹` to `s ([S] × [S])` with `s = ±2`. By Step 1, `α`
  -- kills it, but `α` kills no nonzero multiple of `[S] × [S]`.
  obtain ⟨s, hs, hτ⟩ := exists_ne_zero_map_stiefelRotationFamily_eq_smul p hE hm
    (hρ.map_homeomorph ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr
      (EuclideanSpace.sphereHomeomorphCircle.trans Circle.homeomorphSphere)))) hσ
  refine smul_map_meridianLoop_singularHomologyCross_ne_zero p hE hσ hs ?_
  refine (map_zsmul _ s _).symm.trans ((congrArg _ hτ).symm.trans ?_)
  exact (ConcreteCategory.congr_hom hfac ρ).trans ((congrArg (((singularHomologyFunctor
    (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj (𝟙_ _)).map (TopCat.ofHom
      (MooreLoopSpace.homotopyEquivPath p).symm.toFun)).hom h1).trans (map_zero _))

end TauCeti
