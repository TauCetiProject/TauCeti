/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.Stiefel.DegreeRaising
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Pontryagin
import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift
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
fundamental class of `S¹ × Σ_p` (`TauCeti.IsFundamentalClass.singularHomologyCross`), which `τ`
sends to `±2 [S × S]`, for `S = S^{n-1}` the unit sphere of `p^⊥`, because `n` is even
(`TauCeti.singularHomologyMap_stiefelRotationFamily_eq_two_smul_or_eq_neg_two_smul`). The
meridian loops send `[S] × [S]` to the Pontryagin product `± λ_*[S] · λ'_*[S]`
(`TauCeti.map_meridianLoop_singularHomologyCross`), and both factors are nonzero classes of
`H_{n-1}(ΩSⁿ; ℤ)`: `λ_*` is an isomorphism in this degree
(`TauCeti.isIso_singularHomologyFunctor_map_meridianLoopFixedReturn`) and `λ'` is `λ` followed by
loop reversal. Finally the Pontryagin product of two nonzero classes of `H_{n-1}(ΩSⁿ; ℤ)` is
nonzero (`TauCeti.pontryaginMul_ne_zero_mooreLoopSpace_sphere`), so `±2 x x' ≠ 0`, and hence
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

/-- The Stiefel rotation family doubles integral fundamental classes up to sign, read with
coefficients `ℤ` rather than `ULift ℤ`. -/
private theorem exists_singularHomologyMap_stiefelRotationFamily_eq_smul_int {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {n : ℕ}
    [Fact (finrank ℝ W = n + 1 + 1)] (hn : Even n) (hn₀ : n ≠ 0)
    {μ : ((TopCat.toSSet.obj (TopCat.of (stiefel W 2 × sphere (0 : ℂ) 1))).homology
      (𝟙_ (ModuleCat.{0} ℤ)) (2 * n + 1 + 1) : ModuleCat.{0} ℤ)}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of (sphere (0 : W) 1 × sphere (0 : W) 1))).homology
      (𝟙_ (ModuleCat.{0} ℤ)) (2 * n + 1 + 1) : ModuleCat.{0} ℤ)}
    (hν : IsFundamentalClass ν) :
    ∃ s : ℤ, (s = 2 ∨ s = -2) ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 1 + 1)).obj
        (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom ⟨stiefelRotationFamily, continuous_stiefelRotationFamily⟩)).hom μ =
        s • ν := by
  let τ : TopCat.of (stiefel W 2 × sphere (0 : ℂ) 1) ⟶
      TopCat.of (sphere (0 : W) 1 × sphere (0 : W) 1) :=
    TopCat.ofHom ⟨stiefelRotationFamily, continuous_stiefelRotationFamily⟩
  let e := (singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 1 + 1)).map uliftIntIso.symm.hom
  let e' := (singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 1 + 1)).map uliftIntIso.hom
  have he : ∀ X x, (e'.app X).hom ((e.app X).hom x) = x := fun X x ↦ by
    change ((e ≫ e').app X).hom x = x
    rw [← Functor.map_comp, Iso.symm_hom, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rfl
  have hμ' := (isFundamentalClass_singularHomologyFunctor_map_app_iff uliftIntIso.symm μ).2 hμ
  have hν' := (isFundamentalClass_singularHomologyFunctor_map_app_iff uliftIntIso.symm ν).2 hν
  have key : ∀ s : ℤ, (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 1 + 1)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map τ).hom ((e.app _).hom μ) = s • (e.app _).hom ν →
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 1 + 1)).obj
        (𝟙_ (ModuleCat.{0} ℤ))).map τ).hom μ = s • ν := fun s h ↦ by
    have hnat := ConcreteCategory.congr_hom (e.naturality τ) μ
    rw [← he _ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n + 1 + 1)).obj
      (𝟙_ (ModuleCat.{0} ℤ))).map τ).hom μ)]
    refine (congrArg (e'.app _).hom hnat).trans ?_
    refine (congrArg (e'.app _).hom h).trans ?_
    rw [map_zsmul]
    exact congrArg (s • ·) (he _ ν)
  rcases singularHomologyMap_stiefelRotationFamily_eq_two_smul_or_eq_neg_two_smul hn hn₀ hμ'
    hν' with h | h
  exacts [⟨2, .inl rfl, key 2 h⟩, ⟨-2, .inr rfl, key (-2) h⟩]

/-- The cross product of two integral fundamental classes, read with coefficients `ℤ`, is a
fundamental class of the product. -/
private theorem isFundamentalClass_leftUnitor_singularHomologyCross
    {X Y F F' : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [ChartedSpace F' Y]
    {i j n : ℕ} (hi : finrank ℝ F = i) (hj : finrank ℝ F' = j) (h : i + j = n)
    {a : ((TopCat.toSSet.obj (TopCat.of X)).homology (𝟙_ (ModuleCat.{0} ℤ)) i : ModuleCat.{0} ℤ)}
    {b : ((TopCat.toSSet.obj (TopCat.of Y)).homology (𝟙_ (ModuleCat.{0} ℤ)) j : ModuleCat.{0} ℤ)}
    (ha : IsFundamentalClass a) (hb : IsFundamentalClass b) :
    IsFundamentalClass (M := X × Y)
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map (λ_ (𝟙_ _)).hom).app
        (TopCat.of X ⊗ TopCat.of Y)
        ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ) (TopCat.of X) (TopCat.of Y) (𝟙_ _)
          (𝟙_ _) i j n h).hom
          (a ⊗ₜ b))) := by
  subst h
  exact (isFundamentalClass_singularHomologyFunctor_map_app_iff (λ_ (𝟙_ _)) _).2
    (IsFundamentalClass.singularHomologyCross (LinearEquiv.refl ℤ ℤ) (LinearEquiv.refl ℤ ℤ) hi hj
      ha hb)

/-- Reading loops as Moore loops is injective on singular homology: a family of loops at `p`
that is injective on homology stays so when read in the Moore loops. -/
private theorem injective_map_homotopyEquivPath_symm_comp {Y X : Type} [TopologicalSpace Y]
    [TopologicalSpace X] (p : Y) (j : ℕ) {f : C(X, Path p p)}
    (hf : Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj (𝟙_ _)).map
      (TopCat.ofHom f))) :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj (𝟙_ _)).map
      (TopCat.ofHom ((MooreLoopSpace.homotopyEquivPath p).symm.toFun.comp f))) := fun y y' h ↦ by
  have e := fun y ↦ ConcreteCategory.congr_hom (((singularHomologyFunctor (ModuleCat.{0} ℤ)
    j).obj (𝟙_ _)).map_comp (TopCat.ofHom f)
      (TopCat.ofHom (MooreLoopSpace.homotopyEquivPath p).symm.toFun)) y
  have hP := (ConcreteCategory.bijective_of_isIso
    ((MooreLoopSpace.homotopyEquivPath p).symm.singularHomologyIso (𝟙_ (ModuleCat.{0} ℤ)) j).hom).1
  rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom] at hP
  exact hf (hP ((e y).symm.trans (h.trans (e y'))))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)

/-- The family of loops `λ'(u) = γ_{u₀} · γ_u⁻¹` is injective on singular homology in the degree
of the unit tangent sphere: it is the loop reversal of `λ(u) = γ_u · γ_{u₀}⁻¹`, which induces an
isomorphism there. -/
private theorem injective_map_meridianLoopFixedDeparture {m : ℕ} (hE : finrank ℝ E = m + 3)
    (u₀ : sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj (𝟙_ _)).map
      (TopCat.ofHom (meridianLoopFixedDeparture p u₀))) := fun y y' h ↦ by
  -- `λ'` is `λ` followed by the reversal of loops, a homeomorphism of `Ω_p Sⁿ`.
  let ι : Path p p ≃ₜ Path p p :=
    { toFun := Path.symm, invFun := Path.symm, left_inv := Path.symm_symm,
      right_inv := Path.symm_symm, continuous_toFun := Path.continuous_symm,
      continuous_invFun := Path.continuous_symm }
  have hdep : meridianLoopFixedDeparture p u₀ =
      ι.toContinuousMap.comp (meridianLoopFixedReturn p u₀) :=
    ContinuousMap.ext fun u ↦ by simp [ι, meridianLoop_def, Path.trans_symm, Path.symm_symm]
  have hret := isIso_singularHomologyFunctor_map_meridianLoopFixedReturn p hE u₀
  have hι := (ConcreteCategory.bijective_of_isIso
    (ι.toHomotopyEquiv.singularHomologyIso (𝟙_ (ModuleCat.{0} ℤ)) (m + 1)).hom).1
  rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom] at hι
  have e := fun y ↦ ConcreteCategory.congr_hom (((singularHomologyFunctor (ModuleCat.{0} ℤ)
    (m + 1)).obj (𝟙_ _)).map_comp (TopCat.ofHom (meridianLoopFixedReturn p u₀))
      (TopCat.ofHom ι.toContinuousMap)) y
  rw [hdep] at h
  exact (ConcreteCategory.bijective_of_isIso (((singularHomologyFunctor (ModuleCat.{0} ℤ)
    (m + 1)).obj (𝟙_ _)).map (TopCat.ofHom (meridianLoopFixedReturn p u₀)))).1
      (hι ((e y).symm.trans (h.trans (e y'))))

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
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have hW : finrank ℝ (ℝ ∙ (p : E))ᗮ = 2 * m + 1 + 1 := by
    have : Fact (finrank ℝ E = 2 * m + 2 + 1) := ⟨hE⟩
    exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p)
  have : Fact (finrank ℝ (ℝ ∙ (p : E))ᗮ = 2 * m + 1 + 1) := ⟨hW⟩
  have : Nontrivial (ℝ ∙ (p : E))ᗮ := Module.nontrivial_of_finrank_eq_succ hW
  have := pathConnectedSpace_sphere_of_finrank_eq (n := 2 * m) hW 0 zero_le_one
  have := pathConnectedSpace_stiefel (E := (ℝ ∙ (p : E))ᗮ) (k := 2) (by omega)
  obtain ⟨u₀, hu₀⟩ := NormedSpace.sphere_nonempty (x := (0 : (ℝ ∙ (p : E))ᗮ)).2 zero_le_one
  obtain ⟨σ, hσ⟩ : ∃ σ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m + 1)).obj
      (𝟙_ _)).obj (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)),
      IsFundamentalClass (M := sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) (N := 𝟙_ (ModuleCat.{0} ℤ)) σ :=
    exists_isFundamentalClass_sphere (E := (ℝ ∙ (p : E))ᗮ) (d := 2 * m) (by omega) ℤ
  -- Step 1: the degree-raising map sends the class to the image of `[S¹] × μ` under `α ∘ τ`.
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
  -- Step 2: `[S¹] × μ` is a fundamental class of `S¹ × V₂(p^⊥)`.
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have hρ : IsFundamentalClass (M := Sphere1 × stiefel (ℝ ∙ (p : E))ᗮ 2) ρ :=
    isFundamentalClass_leftUnitor_singularHomologyCross (F := EuclideanSpace ℝ (Fin 1))
      (F' := Fin (2 * finrank ℝ (ℝ ∙ (p : E))ᗮ - (2 + 1).choose 2) → ℝ) (by simp)
      ((finrank_stiefelTwoModel (n := 2 * m)).trans (by ring))
      _ (isFundamentalClass_circleFundamentalClass ℤ) hμ
  -- Step 3: `τ` sends the class of `V₂(p^⊥) × S¹` to `±2 [S × S]`.
  let θ : Sphere1 × stiefel (ℝ ∙ (p : E))ᗮ 2 ≃ₜ stiefel (ℝ ∙ (p : E))ᗮ 2 × sphere (0 : ℂ) 1 :=
    (Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr
      (EuclideanSpace.sphereHomeomorphCircle.trans Circle.homeomorphSphere))
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = ((singularHomologyFunctor (ModuleCat.{0} ℤ)
      (2 * (2 * m) + 1 + 1)).map (λ_ (𝟙_ _)).hom).app (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) ⊗
        TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1))
      ((TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ)
        (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1))
        (𝟙_ _) (𝟙_ _) (2 * m + 1) (2 * m + 1) (2 * (2 * m) + 1 + 1) (by omega)).hom (σ ⊗ₜ σ)) :=
    ⟨_, rfl⟩
  have hν : IsFundamentalClass (M := sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 ×
      sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) ν :=
    hνdef ▸ isFundamentalClass_leftUnitor_singularHomologyCross
      (F := EuclideanSpace ℝ (Fin (2 * m + 1))) (F' := EuclideanSpace ℝ (Fin (2 * m + 1)))
      (by simp) (by simp) _ hσ hσ
  obtain ⟨s, hs, hτ⟩ := exists_singularHomologyMap_stiefelRotationFamily_eq_smul_int
    (W := (ℝ ∙ (p : E))ᗮ) (n := 2 * m) (even_two_mul m) (by omega) (hρ.map_homeomorph θ) hν
  -- Step 4: so the meridian loops `α` kill `s • ν`.
  have h2 : s • (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj
      (𝟙_ _)).map (TopCat.ofHom ((MooreLoopSpace.homotopyEquivPath p).symm.toFun.comp
        ⟨meridianLoop p, continuous_meridianLoop p⟩) :
          TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) ⊗ TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) ⟶ _)
      ).hom ν = 0 := by
    refine (map_zsmul _ s ν).symm.trans ?_
    refine (congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj
      (𝟙_ _)).map (TopCat.ofHom ((MooreLoopSpace.homotopyEquivPath p).symm.toFun.comp
        ⟨meridianLoop p, continuous_meridianLoop p⟩) : TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) ⊗
          TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1) ⟶ _)).hom hτ).symm.trans ?_
    have hfac : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj
        (𝟙_ _)).map (TopCat.ofHom θ.toContinuousMap) ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj (𝟙_ _)).map
            (TopCat.ofHom ⟨stiefelRotationFamily, continuous_stiefelRotationFamily⟩ :
              TopCat.of (stiefel (ℝ ∙ (p : E))ᗮ 2 × sphere (0 : ℂ) 1) ⟶
                TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1 × sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj (𝟙_ _)).map
            (TopCat.ofHom ((MooreLoopSpace.homotopyEquivPath p).symm.toFun.comp
              ⟨meridianLoop p, continuous_meridianLoop p⟩)) =
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj (𝟙_ _)).map
            (TopCat.ofHom ((meridianLoopRotation p).comp ContinuousMap.prodSwap)) ≫
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj (𝟙_ _)).map
            (TopCat.ofHom (MooreLoopSpace.homotopyEquivPath p).symm.toFun) := by
      simp only [← Functor.map_comp]
      congr 1
      exact TopCat.ext fun ⟨z, x⟩ ↦ by simp [θ]
    exact (ConcreteCategory.congr_hom hfac ρ).trans ((congrArg (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) (2 * (2 * m) + 1 + 1)).obj (𝟙_ _)).map (TopCat.ofHom
        (MooreLoopSpace.homotopyEquivPath p).symm.toFun)).hom h1).trans (map_zero _))
  -- Step 5: by the meridian product formula, a Pontryagin product of nonzero classes vanishes.
  rw [hνdef] at h2
  have h3 := (congrArg (s • ·) (map_meridianLoop_singularHomologyCross p ⟨u₀, hu₀⟩ ℤ
    (by omega : 2 * m + 1 + (2 * m + 1) = 2 * (2 * m) + 1 + 1) σ σ)).symm.trans h2
  simp only [smul_smul] at h3
  -- Step 6: both factors are nonzero, as `λ_*` and `λ'_*` are injective and `σ` is not torsion.
  have hσ0 : ∀ c : ℤ, c ≠ 0 → c • σ ≠ 0 := fun c hc h ↦
    hc ((IsFundamentalClass.smul_eq_zero_iff (E := EuclideanSpace ℝ (Fin (2 * m + 1))) (by simp)
      hσ).1 ((int_smul_eq_zsmul _ c σ).trans h))
  have hσne : σ ≠ 0 := by simpa using hσ0 1 one_ne_zero
  have hc : s * (-1) ^ ((2 * m + 1) * (2 * m + 1)) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hret := isIso_singularHomologyFunctor_map_meridianLoopFixedReturn p (m := 2 * m)
    (by omega) ⟨u₀, hu₀⟩
  refine pontryaginMul_ne_zero_mooreLoopSpace_sphere (m := 2 * m + 1) (by omega) (by omega) p
    (N := 2 * (2 * m) + 1 + 1) (by omega)
    (a := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m + 1)).obj (𝟙_ _)).map
      (TopCat.ofHom ((MooreLoopSpace.homotopyEquivPath p).symm.toFun.comp
        (meridianLoopFixedReturn p ⟨u₀, hu₀⟩))) ((s * (-1) ^ ((2 * m + 1) * (2 * m + 1))) • σ))
    (b := ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m + 1)).obj (𝟙_ _)).map
      (TopCat.ofHom ((MooreLoopSpace.homotopyEquivPath p).symm.toFun.comp
        (meridianLoopFixedDeparture p ⟨u₀, hu₀⟩))) σ)
    (fun h ↦ hσ0 _ hc (injective_map_homotopyEquivPath_symm_comp p _
      (ConcreteCategory.bijective_of_isIso _).1 (h.trans (map_zero _).symm)))
    (fun h ↦ hσne (injective_map_homotopyEquivPath_symm_comp p _
      (injective_map_meridianLoopFixedDeparture p (m := 2 * m) (by omega) ⟨u₀, hu₀⟩)
        (h.trans (map_zero _).symm))) ?_
  simp only [map_zsmul]
  exact h3

end TauCeti
