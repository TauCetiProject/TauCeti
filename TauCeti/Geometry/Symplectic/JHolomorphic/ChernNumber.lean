/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Analysis.Complex.RiemannSurface.FundamentalClass
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.JHolomorphic.MultipleCover
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# The Chern number and the index of a closed curve

For a smooth map `u : S → N` from a compact Riemann surface to a manifold with a smooth almost
complex structure `J`, this file defines the Chern number `c₁(u) = ⟨c₁(TN, J), u_*[S]⟩`
(`TauCeti.curveChernNumber`) and the unmarked virtual dimension

`d₀(u) = (m - 3)(2 - 2 g) + 2 c₁(u)`, `g = genus S`, `dim N = 2 m`

(`TauCeti.curveVirtualDimension`). The Chern number of a composite `u ∘ φ` with a finite
holomorphic map `φ` is `deg φ · c₁(u)` (`TauCeti.curveChernNumber_comp_finiteHolomorphicMap`), and
both numbers are invariant under biholomorphisms of the source and under diffeomorphisms of the
target intertwining the almost complex structures.

Precomposition of a smooth curve with a holomorphic map `φ` is formed with the underlying real
smooth map of `φ` (`TauCeti.realContMDiffMap`).

## Main definitions

* `TauCeti.realContMDiffMap`: a holomorphic map of Riemann surfaces as a real smooth map.
* `TauCeti.curveChernNumber`: the Chern number `⟨c₁(TN, J), u_*[S]⟩`.
* `TauCeti.curveVirtualDimension`: the unmarked virtual dimension `d₀(u)`.

## Main results

* `TauCeti.curveChernNumber_comp_finiteHolomorphicMap`: `c₁(u ∘ φ) = deg φ · c₁(u)`.
* `TauCeti.curveVirtualDimension_comp_diffeomorph` and
  `TauCeti.curveVirtualDimension_diffeomorph_comp`: invariance under source biholomorphisms and
  target diffeomorphisms.

## Implementation notes

The complex tangent bundle `(TN, J)` has no canonical complex model fibre. As in
`TauCeti.firstChernClass`, a complex vector space `G'` with `dim N = 2 dim_ℂ G'` is a parameter;
by `TauCeti.curveChernNumber_eq_of_model` the Chern number does not depend on it.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open RiemannSurface SmoothAlmostComplexStructure

/-! ### Holomorphic maps as real smooth maps -/

section Real

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]

/-- A holomorphic map of Riemann surfaces, as a smooth map of real manifolds. -/
@[expose] def realContMDiffMap (φ : X → Y) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) :
    C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ, ℂ), Y⟯ :=
  ⟨φ, by simpa only [modelWithCornersSelf_restrictScalars] using
    (hφ.contMDiff (n := ∞)).restrictScalars ℝ⟩

@[simp]
theorem coe_realContMDiffMap (φ : X → Y) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) :
    ⇑(realContMDiffMap φ hφ) = φ :=
  (rfl)

theorem isPseudoholomorphic_realContMDiffMap (φ : X → Y) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) :
    IsPseudoholomorphic (ofComplexManifold ℂ X) (ofComplexManifold ℂ Y) (realContMDiffMap φ hφ) :=
  isPseudoholomorphic_ofComplexManifold_iff.2 hφ

end Real

/-! ### The Chern number of a closed curve -/

section ChernNumber

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [T2Space S] [CompactSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ∞ T]
  [T2Space T] [CompactSpace T]
  {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {E' H' N' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E' = 2 * finrank ℂ G')]
  (J : SmoothAlmostComplexStructure I N) {J' : SmoothAlmostComplexStructure I' N'}

/-- **The Chern number of a closed curve** `u : S → N` in an almost complex manifold `(N, J)`: the
integer `⟨c₁(TN, J), u_*[S]⟩`, for the complex orientation of `S`. -/
def curveChernNumber (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) : ℤ :=
  ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
    (firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down

/-- The defining formula of `TauCeti.curveChernNumber`. -/
theorem curveChernNumber_def (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveChernNumber G J u =
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
        (firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down :=
  (rfl)

variable {J}

/-- **The first Chern class of the tangent bundle is natural** under diffeomorphisms intertwining
the almost complex structures: `c₁(TN, J) = Φ^* c₁(TN', J')`, for any complex model fibres. -/
theorem IsPseudoholomorphic.firstChernClass_eq_singularCohomologyMap {Φ : N ≃ₘ⟮I, I'⟯ N'}
    (hΦ : IsPseudoholomorphic J J' Φ) :
    firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨Φ, Φ.contMDiff.continuous⟩) 2
        (firstChernClass G' (J'.toContMDiff ⊤).toContinuousComplexStructure.Fiber) := by
  let e : ∀ z : N, TangentSpace I z ≃L[ℝ] TangentSpace I' (Φ z) := fun z ↦
    (Φ.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)
  have he_apply : ∀ z v, e z v = mfderiv I I' Φ z v := fun z v ↦ by
    simp only [e, ← ContinuousLinearEquiv.coe_coe,
      IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
  have he : ∀ z (v : TangentSpace I z), e z ((J.toContMDiff ⊤).toContinuousComplexStructure z v) =
      (J'.toContMDiff ⊤).toContinuousComplexStructure (Φ z) (e z v) := fun z v ↦ by
    rw [he_apply, he_apply]
    simpa using (isPseudoholomorphic_iff.1 hΦ z).mfderiv_apply_commute v
  have hc : Continuous fun v : TangentBundle I N ↦
      TotalSpace.mk' E' (Φ v.proj) (e v.proj v.snd) :=
    (Φ.contMDiff.continuous_tangentMap (by simp)).congr fun v ↦ by rw [tangentMap, he_apply]
  exact firstChernClass_eq_singularCohomologyMap_of_fiberwise
    (g := ⟨Φ, Φ.contMDiff.continuous⟩)
    ((J.toContMDiff ⊤).toContinuousComplexStructure.continuous_fiberEquivOfIntertwines G _ e he G'
      hc)

/-- **Target diffeomorphisms preserve the Chern number.** For a diffeomorphism `Φ` intertwining
the almost complex structures, `⟨c₁(TN', J'), (Φ ∘ u)_*[S]⟩ = ⟨c₁(TN, J), u_*[S]⟩`. -/
theorem curveChernNumber_diffeomorph_comp {Φ : N ≃ₘ⟮I, I'⟯ N'} (hΦ : IsPseudoholomorphic J J' Φ)
    (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveChernNumber G' J' ((Φ : C^∞⟮I, N; I', N'⟯).comp u) = curveChernNumber G J u := by
  rw [curveChernNumber_def, curveChernNumber_def,
    hΦ.firstChernClass_eq_singularCohomologyMap G G',
    ← HomologicalOrientation.evalFundamentalClass_comp]
  rfl

/-- The Chern number of a closed curve does not depend on the complex model fibre of `(TN, J)`. -/
theorem curveChernNumber_eq_of_model (G₁ : Type) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [FiniteDimensional ℂ G₁] [Fact (finrank ℝ E = 2 * finrank ℂ G₁)]
    (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) : curveChernNumber G J u = curveChernNumber G₁ J u :=
  (curveChernNumber_diffeomorph_comp G G₁ (Φ := Diffeomorph.refl I N ∞)
    (isPseudoholomorphic_id J) u).symm

variable (J)

/-- **The Chern number of a multiple cover**: `c₁(u ∘ φ) = deg φ · c₁(u)` for a finite holomorphic
map `φ` onto the connected domain of `u`. -/
theorem curveChernNumber_comp_finiteHolomorphicMap [PreconnectedSpace S]
    (φ : FiniteHolomorphicMap T S) (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveChernNumber G J (u.comp (realContMDiffMap φ φ.holomorphic)) =
      RiemannSurface.degree φ * curveChernNumber G J u := by
  have h := φ.mapFundamentalClass_complexHomologicalOrientation_comp
    ⟨u, u.contMDiff.continuous⟩
  rw [curveChernNumber_def, curveChernNumber_def,
    HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.evalFundamentalClass_apply]
  refine (congrArg (fun c ↦ (((TopCat.of N).singularKronecker ℤ 2
    (firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom c).down)
      h).trans ?_
  rw [map_zsmul, ULift.smul_down, smul_eq_mul]

/-- **Source biholomorphisms preserve the Chern number.** -/
theorem curveChernNumber_comp_diffeomorph (ψ : T ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)
    (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveChernNumber G J
        (u.comp (realContMDiffMap ψ (ψ.contMDiff.mdifferentiable (by simp)))) =
      curveChernNumber G J u := by
  have h := ψ.mapFundamentalClass_complexHomologicalOrientation_comp
    ⟨u, u.contMDiff.continuous⟩
  rw [curveChernNumber_def, curveChernNumber_def,
    HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.evalFundamentalClass_apply]
  exact congrArg (fun c ↦ (((TopCat.of N).singularKronecker ℤ 2
    (firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom c).down) h

/-! ### The unmarked virtual dimension -/

/-- **The unmarked virtual dimension of a closed curve**
`d₀(u) = (m - 3)(2 - 2 g) + 2 c₁(u)`, where `g` is the genus of the domain of `u : S → N` and
`dim N = 2 m`. -/
def curveVirtualDimension (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) : ℤ :=
  unmarkedVirtualDimension (finrank ℂ G) (genus S) (curveChernNumber G J u)

/-- The defining formula of `TauCeti.curveVirtualDimension`. -/
theorem curveVirtualDimension_def (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveVirtualDimension G J u =
      (finrank ℂ G - 3) * (2 - 2 * genus S) + 2 * curveChernNumber G J u :=
  unmarkedVirtualDimension_def _ _ _

/-- **Source biholomorphisms preserve the virtual dimension.** -/
theorem curveVirtualDimension_comp_diffeomorph (ψ : T ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)
    (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveVirtualDimension G J
        (u.comp (realContMDiffMap ψ (ψ.contMDiff.mdifferentiable (by simp)))) =
      curveVirtualDimension G J u := by
  rw [curveVirtualDimension_def, curveVirtualDimension_def, curveChernNumber_comp_diffeomorph,
    ψ.toHomeomorph.toHomotopyEquiv.genus_eq]

variable {J}

/-- **Target diffeomorphisms preserve the virtual dimension**, when they intertwine the almost
complex structures. -/
theorem curveVirtualDimension_diffeomorph_comp [Nonempty S] {Φ : N ≃ₘ⟮I, I'⟯ N'}
    (hΦ : IsPseudoholomorphic J J' Φ) (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveVirtualDimension G' J' ((Φ : C^∞⟮I, N; I', N'⟯).comp u) = curveVirtualDimension G J u := by
  have hdim : finrank ℂ G' = finrank ℂ G := by
    obtain ⟨x⟩ := ‹Nonempty S›
    obtain ⟨e, -⟩ := Φ.isInvertible_mfderiv (by simp) (x := u x)
    have h : finrank ℝ E = finrank ℝ E' := LinearEquiv.finrank_eq e.toLinearEquiv
    have h₁ : finrank ℝ E = 2 * finrank ℂ G := Fact.out
    have h₂ : finrank ℝ E' = 2 * finrank ℂ G' := Fact.out
    omega
  rw [curveVirtualDimension_def, curveVirtualDimension_def, curveChernNumber_diffeomorph_comp G G'
    hΦ, hdim]

end ChernNumber

end TauCeti
