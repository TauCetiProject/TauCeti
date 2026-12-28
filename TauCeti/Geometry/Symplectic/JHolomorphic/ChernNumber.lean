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
import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern.FirstChernClass

/-!
# The Chern number and the index of a closed curve

For a smooth map `u : S → N` from a compact Riemann surface to a manifold with a smooth almost
complex structure `J`, this file defines the Chern number `c₁(u) = ⟨c₁(TN, J), u_*[S]⟩`
(`TauCeti.curveChernNumber`) and the unmarked virtual dimension

`d₀(u) = (m - 3)(2 - 2 g) + 2 c₁(u)`, `g = genus S`, `dim N = 2 m`

(`TauCeti.curveUnmarkedVirtualDimension`). The Chern number of a composite `u ∘ φ` with a finite
holomorphic map `φ` is `deg φ · c₁(u)` (`TauCeti.curveChernNumber_comp_finiteHolomorphicMap`), and
both numbers are invariant under biholomorphisms of the source and under pseudoholomorphic local
diffeomorphisms of the target, such as covering maps and diffeomorphisms.

Precomposition of a smooth curve with a holomorphic map `φ` is formed with the underlying real
smooth map of `φ` (`TauCeti.realContMDiffMap`).

## Main definitions

* `TauCeti.curveChernNumber`: the Chern number `⟨c₁(TN, J), u_*[S]⟩`.
* `TauCeti.curveUnmarkedVirtualDimension`: the unmarked virtual dimension `d₀(u)`.

## Main results

* `TauCeti.curveChernNumber_eq_singularKronecker`: the Chern number as a Kronecker pairing.
* `TauCeti.curveChernNumber_comp_finiteHolomorphicMap`: `c₁(u ∘ φ) = deg φ · c₁(u)`.
* `TauCeti.curveUnmarkedVirtualDimension_comp_diffeomorph` and
  `TauCeti.curveUnmarkedVirtualDimension_comp_left`: invariance under source biholomorphisms and
  pseudoholomorphic local diffeomorphisms of the target.
* `TauCeti.curveUnmarkedVirtualDimension_comp_finiteHolomorphicMap`:
  `d₀(u ∘ φ) = deg φ · d₀(u) - (m - 3) R(φ)`, with `R(φ)` the ramification degree.

## Implementation notes

The complex tangent bundle `(TN, J)` has no canonical complex model fibre. As in
`TauCeti.firstChernClass`, a complex vector space `G` with `dim N = 2 dim_ℂ G` is a parameter;
by `TauCeti.curveChernNumber_eq_of_model` and `TauCeti.curveUnmarkedVirtualDimension_eq_of_model`
the Chern number and the virtual dimension do not depend on it.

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

/-- **The Chern number as a Kronecker pairing.** The Chern number of `u` is the Kronecker pairing
of `c₁(TN, J)` with the image `f_*[S]` of the fundamental class of `S`, for any continuous map `f`
with the same underlying function as `u`. -/
theorem curveChernNumber_eq_singularKronecker (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) {f : C(S, N)}
    (hf : ⇑f = ⇑u) :
    curveChernNumber G J u =
      (((TopCat.of N).singularKronecker ℤ 2
        (firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
          ((complexHomologicalOrientation S).mapFundamentalClass Complex.finrank_real_complex
            f)).down := by
  obtain rfl : f = ⟨u, u.contMDiff.continuous⟩ := ContinuousMap.ext (congrFun hf)
  rw [curveChernNumber_def, HomologicalOrientation.evalFundamentalClass_apply]

variable {J}

/-- **Local diffeomorphisms of the target preserve the Chern number.** For a pseudoholomorphic
local diffeomorphism `g`, `⟨c₁(TN', J'), (g ∘ u)_*[S]⟩ = ⟨c₁(TN, J), u_*[S]⟩`. -/
theorem curveChernNumber_comp_left {g : C^∞⟮I, N; I', N'⟯} (hg : IsPseudoholomorphic J J' g)
    (hgl : IsLocalDiffeomorph I I' ∞ g) (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveChernNumber G' J' (g.comp u) = curveChernNumber G J u := by
  -- The continuous map underlying `g ∘ u` is the composite of those underlying `g` and `u`.
  have h : (⟨g.comp u, (g.comp u).contMDiff.continuous⟩ : C(S, N')) =
      (⟨g, g.contMDiff.continuous⟩ : C(N, N')).comp ⟨u, u.contMDiff.continuous⟩ :=
    ContinuousMap.ext fun x ↦ by
      simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContMDiffMap.comp_apply]
  rw [curveChernNumber_def, curveChernNumber_def, h,
    HomologicalOrientation.evalFundamentalClass_comp,
    ← hg.firstChernClass_eq_singularCohomologyMap_of_isLocalDiffeomorph (ψ := ⟨g, _⟩) G G'
      hgl (by simp) ⊤ ⊤]

/-- The Chern number of a closed curve does not depend on the complex model fibre of `(TN, J)`. -/
theorem curveChernNumber_eq_of_model (G₁ : Type) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [FiniteDimensional ℂ G₁] [Fact (finrank ℝ E = 2 * finrank ℂ G₁)]
    (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) : curveChernNumber G J u = curveChernNumber G₁ J u := by
  have hu : (Diffeomorph.refl I N ∞ : C^∞⟮I, N; I, N⟯).comp u = u := ContMDiffMap.ext fun x ↦ by
    rw [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeomorph.coe_refl, id]
  have hid : IsPseudoholomorphic J J (Diffeomorph.refl I N ∞ : C^∞⟮I, N; I, N⟯) := by
    rw [Diffeomorph.coe_coe, Diffeomorph.coe_refl]
    exact isPseudoholomorphic_id J
  have hl : IsLocalDiffeomorph I I ∞ (Diffeomorph.refl I N ∞ : C^∞⟮I, N; I, N⟯) := by
    rw [Diffeomorph.coe_coe]
    exact (Diffeomorph.refl I N ∞).isLocalDiffeomorph
  rw [← curveChernNumber_comp_left G G₁ hid hl u, hu]

variable (J)

/-- **The Chern number of a multiple cover**: `c₁(u ∘ φ) = deg φ · c₁(u)` for a finite holomorphic
map `φ` onto the connected domain of `u`. -/
theorem curveChernNumber_comp_finiteHolomorphicMap [PreconnectedSpace S]
    (φ : FiniteHolomorphicMap T S) (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveChernNumber G J (u.comp (realContMDiffMap φ φ.holomorphic)) =
      RiemannSurface.degree φ * curveChernNumber G J u := by
  rw [curveChernNumber_eq_singularKronecker G J _
      (f := (⟨u, u.contMDiff.continuous⟩ : C(S, N)).comp ⟨φ, φ.holomorphic.continuous⟩)
      (by ext; simp),
    φ.mapFundamentalClass_complexHomologicalOrientation_comp, map_zsmul, ULift.smul_down,
    smul_eq_mul, curveChernNumber_eq_singularKronecker G J u (f := ⟨u, u.contMDiff.continuous⟩) rfl]

/-- **Source biholomorphisms preserve the Chern number.** -/
@[simp]
theorem curveChernNumber_comp_diffeomorph (ψ : T ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)
    (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveChernNumber G J
        (u.comp (realContMDiffMap ψ (ψ.contMDiff.mdifferentiable (by simp)))) =
      curveChernNumber G J u := by
  rw [curveChernNumber_eq_singularKronecker G J _
      (f := (⟨u, u.contMDiff.continuous⟩ : C(S, N)).comp ψ.toHomeomorph.toContinuousMap)
      (by ext; simp),
    ψ.mapFundamentalClass_complexHomologicalOrientation_comp,
    curveChernNumber_eq_singularKronecker G J u (f := ⟨u, u.contMDiff.continuous⟩) rfl]

/-! ### The unmarked virtual dimension -/

/-- **The unmarked virtual dimension of a closed curve**
`d₀(u) = (m - 3)(2 - 2 g) + 2 c₁(u)`, where `g` is the genus of the domain of `u : S → N` and
`dim N = 2 m`. -/
def curveUnmarkedVirtualDimension (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) : ℤ :=
  unmarkedVirtualDimension (finrank ℂ G) (genus S) (curveChernNumber G J u)

/-- The defining formula of `TauCeti.curveUnmarkedVirtualDimension`. -/
theorem curveUnmarkedVirtualDimension_def (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveUnmarkedVirtualDimension G J u =
      (finrank ℂ G - 3) * (2 - 2 * genus S) + 2 * curveChernNumber G J u :=
  unmarkedVirtualDimension_def _ _ _

/-- The unmarked virtual dimension of a closed curve does not depend on the complex model fibre of
`(TN, J)`. -/
theorem curveUnmarkedVirtualDimension_eq_of_model (G₁ : Type) [NormedAddCommGroup G₁]
    [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁] [Fact (finrank ℝ E = 2 * finrank ℂ G₁)]
    (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveUnmarkedVirtualDimension G J u = curveUnmarkedVirtualDimension G₁ J u := by
  have h₁ : finrank ℝ E = 2 * finrank ℂ G := Fact.out
  have h₂ : finrank ℝ E = 2 * finrank ℂ G₁ := Fact.out
  have h : finrank ℂ G = finrank ℂ G₁ := by omega
  rw [curveUnmarkedVirtualDimension_def, curveUnmarkedVirtualDimension_def, h,
    curveChernNumber_eq_of_model G G₁]

/-- **Source biholomorphisms preserve the virtual dimension.** -/
@[simp]
theorem curveUnmarkedVirtualDimension_comp_diffeomorph (ψ : T ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S)
    (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveUnmarkedVirtualDimension G J
        (u.comp (realContMDiffMap ψ (ψ.contMDiff.mdifferentiable (by simp)))) =
      curveUnmarkedVirtualDimension G J u := by
  rw [curveUnmarkedVirtualDimension_def, curveUnmarkedVirtualDimension_def,
    curveChernNumber_comp_diffeomorph, ψ.toHomeomorph.toHomotopyEquiv.genus_eq]

/-- **The virtual dimension of a multiple cover**: `d₀(u ∘ φ) = deg φ · d₀(u) - (m - 3) R(φ)` for a
finite holomorphic map `φ` of closed connected Riemann surfaces onto the domain of `u`, with
ramification degree `R(φ)`. -/
theorem curveUnmarkedVirtualDimension_comp_finiteHolomorphicMap [PreconnectedSpace S]
    [ConnectedSpace T] (φ : FiniteHolomorphicMap T S) (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveUnmarkedVirtualDimension G J (u.comp (realContMDiffMap φ φ.holomorphic)) =
      RiemannSurface.degree φ * curveUnmarkedVirtualDimension G J u -
        (finrank ℂ G - 3) * ramificationDegree φ := by
  rw [curveUnmarkedVirtualDimension, curveUnmarkedVirtualDimension,
    curveChernNumber_comp_finiteHolomorphicMap,
    φ.unmarkedVirtualDimension_eq_degree_mul_unmarkedVirtualDimension_sub]

variable {J}

/-- **Pseudoholomorphic local diffeomorphisms of the target preserve the virtual dimension.** -/
theorem curveUnmarkedVirtualDimension_comp_left [Nonempty S] {g : C^∞⟮I, N; I', N'⟯}
    (hg : IsPseudoholomorphic J J' g) (hgl : IsLocalDiffeomorph I I' ∞ g)
    (u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯) :
    curveUnmarkedVirtualDimension G' J' (g.comp u) = curveUnmarkedVirtualDimension G J u := by
  have hdim : finrank ℂ G' = finrank ℂ G := by
    obtain ⟨x⟩ := ‹Nonempty S›
    have h : finrank ℝ E = finrank ℝ E' := (hgl (u x)).finrank_eq (by simp)
    have h₁ : finrank ℝ E = 2 * finrank ℂ G := Fact.out
    have h₂ : finrank ℝ E' = 2 * finrank ℂ G' := Fact.out
    omega
  rw [curveUnmarkedVirtualDimension_def, curveUnmarkedVirtualDimension_def,
    curveChernNumber_comp_left G G' hg hgl, hdim]

end ChernNumber

end TauCeti
