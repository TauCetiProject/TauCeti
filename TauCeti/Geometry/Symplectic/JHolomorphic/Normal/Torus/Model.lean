/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ClosedCurve
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.FlatLine
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
import TauCeti.Topology.Discrete

/-!
# The normal model structure on the normal line of a torus

Let `C = ℂ / L` be an embedded pseudoholomorphic torus in an almost complex four-manifold, `L` a
lattice, and write its normal line as the flat line of a unitary character `ψ : L → S¹`: the orbit
space `N` of `ℂ × ℂ` under `γ +ᵥ (z, w) = (z + γ, ψ γ w)` (`TauCeti.FlatLine ψ`). Over the cover
`ℂ` of `C`, in the frame of the normal line given by the second coordinate, the real normal
Cauchy–Riemann operator of `C` reads `D s = ∂bar s + ν s + μ conj s`, and the almost complex
structure `J_N` of its linear normal model on `ℂ × ℂ` is (`TauCeti.normalModelStructure`,
`TauCeti.smoothNormalModelStructure`)

`J_N(z, w)(ξ, η) = (I ξ, I η + 2 I c conj ξ)`,  `c = ν(z) w + μ(z) conj w`.

The coefficients of an operator on sections of `N` are equivariant for the deck transformations:
`ν (z + γ) = ν z` and `μ (z + γ) = ψ(γ)² μ z` for every `γ ∈ L`, since a section `s` of `N` reads
`s (z + γ) = ψ γ s z` on the cover and `conj (ψ γ) = (ψ γ)⁻¹`. Under these conditions the
differential `(ξ, η) ↦ (ξ, ψ γ η)` of each deck transformation commutes with `J_N`, so `J_N`
descends to a smooth almost complex structure on the total space `N`
(`TauCeti.FlatLine.smoothNormalModelStructure`), the unique one for which the orbit projection
`ℂ × ℂ → N` is pseudoholomorphic (`TauCeti.FlatLine.eq_smoothNormalModelStructure_iff`). For
`ν = μ = 0` it is the complex structure of the flat line
(`TauCeti.FlatLine.smoothNormalModelStructure_zero`). In general it is not integrable, and `N`
with `J_N` is the almost complex four-manifold in which Taubes's limits of Seiberg–Witten
solutions concentrating along `C` live.

* **The projection to the torus is pseudoholomorphic**
  (`TauCeti.FlatLine.isPseudoholomorphic_proj_smoothNormalModelStructure`), for the complex
  structure of `ℂ / L`: on the cover it is the projection `(z, w) ↦ z`, which is
  pseudoholomorphic for `J_N`, followed by the holomorphic quotient map `ℂ → ℂ / L`.
* **No compact nonconstant vertical curves.** A closed connected `J_N`-curve in `N` lying over a
  single point of the torus is constant
  (`TauCeti.FlatLine.apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure_of_proj_eq`).
  Such a curve lies in one fibre `[{z₀} × ℂ]`, so it lifts, through the fibre coordinate over the
  lift `z₀` (`TauCeti.FlatLine.fiberCoord`), to a smooth `J_N`-curve in `ℂ × ℂ`; there a closed
  `J_N`-curve is constant (`TauCeti.apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure`).

So every nonconstant compact connected `J_N`-curve in the normal line of the torus has
nonconstant projection to `C`.

## Main definitions

* `TauCeti.FlatLine.smoothNormalModelStructure`: the structure `J_N` on the flat line.

## Main results

* `TauCeti.FlatLine.smoothNormalModelStructure_apply_mfderiv_mk`,
  `TauCeti.FlatLine.isPseudoholomorphic_mk_smoothNormalModelStructure`,
  `TauCeti.FlatLine.eq_smoothNormalModelStructure_iff`: the orbit projection is pseudoholomorphic,
  and this characterizes the structure.
* `TauCeti.FlatLine.smoothNormalModelStructure_zero`: for vanishing coefficients it is the complex
  structure of the flat line.
* `TauCeti.FlatLine.isPseudoholomorphic_proj_smoothNormalModelStructure`: the projection to the
  torus is pseudoholomorphic.
* `TauCeti.FlatLine.apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure_of_proj_eq`:
  closed curves over a point of the torus are constant.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (square-zero tori and the normal bundles of their covers).
-/

public section

noncomputable section

open Complex ComplexConjugate Function Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace FlatLine

open SmoothAlmostComplexStructure

variable {L : Submodule ℤ ℂ} {ψ : AddChar L Circle} {ν μ : ℂ → ℂ}

/-- The differential `(ξ, η) ↦ (ξ, ψ γ η)` of a deck transformation commutes with `J_N` when the
coefficients are equivariant: `ν (z + γ) = ν z` and `μ (z + γ) = ψ(γ)² μ z`. -/
private theorem holonomyCLM_normalModelStructure (hνL : ∀ (γ : L) z, ν (z + γ) = ν z)
    (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z) (γ : FlatLineLattice ψ) (p v : ℂ × ℂ) :
    holonomyCLM γ (normalModelStructure ν μ p v) =
      normalModelStructure ν μ (γ +ᵥ p) (holonomyCLM γ v) := by
  have ha : (ψ (FlatLineLattice.toLattice ψ γ) : ℂ) * conj (ψ (FlatLineLattice.toLattice ψ γ) : ℂ)
      = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, ofReal_one]
  simp only [holonomyCLM_apply, normalModelStructure_apply, FlatLineLattice.vadd_def, hνL, hμL,
    map_mul, Prod.mk.injEq, true_and]
  linear_combination (-2 * I * μ p.1 * conj p.2 * conj v.1 *
    (ψ (FlatLineLattice.toLattice ψ γ) : ℂ)) * ha

variable [DiscreteTopology L]

/-- The orbit projection `ℂ × ℂ → N` is a smooth local diffeomorphism of the real manifolds. -/
private theorem isLocalDiffeomorph_mk :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) :=
  isLocalDiffeomorph_addQuotientMk

/-- `J_N` respects the identifications of the orbit projection, since the deck transformations
commute with it. -/
private theorem mfderiv_mk_smoothNormalModelStructure_eq (hν : ContDiff ℝ ∞ ν)
    (hμ : ContDiff ℝ ∞ μ) (hνL : ∀ (γ : L) z, ν (z + γ) = ν z)
    (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z) ⦃x x' : ℂ × ℂ⦄
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) (v' : TangentSpace 𝓘(ℝ, ℂ × ℂ) x')
    (hxx' : (Quotient.mk _ x : FlatLine ψ) = Quotient.mk _ x')
    (hvv' : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) x v =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) x' v') :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) x
        (TauCeti.smoothNormalModelStructure hν hμ x v) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) x'
        (TauCeti.smoothNormalModelStructure hν hμ x' v') := by
  refine mfderiv_apply_eq_of_eqvGen isLocalDiffeomorph_mk _
    (R := fun y y' ↦ ∃ γ : FlatLineLattice ψ, γ +ᵥ y = y')
    (fun y y' ⟨γ, hγ⟩ ↦ ⟨(γ +ᵥ ·), hγ,
      (contMDiff_const_vadd (I := 𝓘(ℝ, ℂ × ℂ)) (n := ∞) γ).mdifferentiableAt (by simp),
      funext fun _ ↦ Quotient.sound ⟨γ, rfl⟩, fun w ↦ ?_⟩) ?_ v v' hvv'
  · rw [mfderiv_vadd]
    simp only [smoothNormalModelStructure_toEndomorphism]
    exact holonomyCLM_normalModelStructure hνL hμL γ y w
  · obtain ⟨γ, hγ⟩ := Quotient.eq.1 hxx'
    exact (Relation.EqvGen.rel _ _ ⟨γ, hγ⟩).symm

/-- **The normal model structure on the flat line.** For smooth coefficients `ν` and `μ` with
`ν (z + γ) = ν z` and `μ (z + γ) = ψ(γ)² μ z` for every lattice vector `γ`, the almost complex
structure `J_N(z, w)(ξ, η) = (I ξ, I η + 2 I c conj ξ)`, `c = ν z w + μ z conj w`, of the normal
model on `ℂ × ℂ` (`TauCeti.smoothNormalModelStructure`) descended to the flat line of holonomy
`ψ`. It is the structure for which the orbit projection `ℂ × ℂ → N` is pseudoholomorphic
(`TauCeti.FlatLine.eq_smoothNormalModelStructure_iff`). -/
def smoothNormalModelStructure (hν : ContDiff ℝ ∞ ν) (hμ : ContDiff ℝ ∞ μ)
    (hνL : ∀ (γ : L) z, ν (z + γ) = ν z) (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z) :
    SmoothAlmostComplexStructure 𝓘(ℝ, ℂ × ℂ) (FlatLine ψ) :=
  descend isLocalDiffeomorph_mk Quotient.mk_surjective (TauCeti.smoothNormalModelStructure hν hμ)
    (mfderiv_mk_smoothNormalModelStructure_eq hν hμ hνL hμL)

variable (hν : ContDiff ℝ ∞ ν) (hμ : ContDiff ℝ ∞ μ) (hνL : ∀ (γ : L) z, ν (z + γ) = ν z)
  (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z)

/-- The differential of the orbit projection carries `J_N` on `ℂ × ℂ` to the normal model structure
of the flat line. -/
@[simp]
theorem smoothNormalModelStructure_apply_mfderiv_mk (p v : ℂ × ℂ) :
    smoothNormalModelStructure hν hμ hνL hμL (Quotient.mk _ p)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
          (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p v) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p
        (normalModelStructure ν μ p v) := by
  refine (descend_apply_mfderiv isLocalDiffeomorph_mk Quotient.mk_surjective _ _ p v).trans ?_
  rw [smoothNormalModelStructure_apply]

/-- **The orbit projection is pseudoholomorphic** from `J_N` on `ℂ × ℂ` to the normal model
structure of the flat line. -/
theorem isPseudoholomorphic_mk_smoothNormalModelStructure :
    IsPseudoholomorphic (TauCeti.smoothNormalModelStructure hν hμ)
      (smoothNormalModelStructure hν hμ hνL hμL)
      (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) :=
  isPseudoholomorphic_descend _ _ _ _

/-- The normal model structure is the only almost complex structure on the flat line for which the
orbit projection is pseudoholomorphic from `J_N` on `ℂ × ℂ`. -/
theorem eq_smoothNormalModelStructure_iff
    (K : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ × ℂ) (FlatLine ψ)) :
    K = smoothNormalModelStructure hν hμ hνL hμL ↔
      IsPseudoholomorphic (TauCeti.smoothNormalModelStructure hν hμ) K
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) :=
  eq_descend_iff_isPseudoholomorphic _ _ _ _ K

/-- **Vanishing coefficients give the complex structure of the flat line**: for `ν = μ = 0` the
normal model structure is multiplication by `i` in the holomorphic charts of the flat line. -/
theorem smoothNormalModelStructure_zero :
    smoothNormalModelStructure (ν := 0) (μ := 0) (ψ := ψ) contDiff_const contDiff_const
        (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) =
      ofComplexManifold (ℂ × ℂ) (FlatLine ψ) := by
  refine ((eq_smoothNormalModelStructure_iff _ _ _ _ _).2 ?_).symm
  -- On `ℂ × ℂ`, `J_N` with vanishing coefficients is multiplication by `i`, and the orbit
  -- projection is holomorphic.
  have h : TauCeti.smoothNormalModelStructure (ν := 0) (μ := 0) contDiff_const contDiff_const =
      ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) := by
    refine SmoothAlmostComplexStructure.ext fun p ξ ↦
      (smoothNormalModelStructure_apply _ _ p ξ).trans
        (Eq.trans ?_ (ofComplexManifold_apply (E := ℂ × ℂ) p ξ).symm)
    refine (normalModelStructure_apply 0 0 p ξ).trans ?_
    -- `simp` leaves `I * ξ.i = (I • ξ).i` for the scalar action on the tangent space
    -- `TangentSpace 𝓘(ℝ, ℂ × ℂ) p`, which is `ℂ × ℂ` with its own action, so `rfl` closes it.
    ext <;> simp <;> rfl
  rw [h, isPseudoholomorphic_ofComplexManifold_iff]
  exact (isLocalDiffeomorph_addQuotientMk (G := FlatLineLattice ψ) (I := 𝓘(ℂ, ℂ × ℂ))
    (n := ⊤)).contMDiff.mdifferentiable (by simp)

/-- **The projection to the torus is pseudoholomorphic**, from the normal model structure of the
flat line to the complex structure of `ℂ / L`. -/
theorem isPseudoholomorphic_proj_smoothNormalModelStructure :
    IsPseudoholomorphic (smoothNormalModelStructure hν hμ hνL hμL)
      (ofComplexManifold ℂ (AddAction.orbitRel.Quotient L ℂ)) proj := by
  refine isPseudoholomorphic_iff.2 fun y ↦ ?_
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective y
  rw [(isLocalDiffeomorph_mk p).isPseudoholomorphicAt_comp_iff
    ((isPseudoholomorphic_mk_smoothNormalModelStructure hν hμ hνL hμL).isPseudoholomorphicAt p)]
  -- On the cover, the projection is `(z, w) ↦ z` followed by the holomorphic map `ℂ → ℂ / L`.
  have hfst : IsPseudoholomorphicAt (TauCeti.smoothNormalModelStructure hν hμ)
      (ofComplexManifold ℂ ℂ) Prod.fst p := by
    -- Both structures on `ℂ` are multiplication by `I`; after `simp`, the two products `I * w`
    -- are taken in `ℂ` and in the tangent space `TangentSpace 𝓘(ℝ, ℂ) z = ℂ`, so `rfl` closes it.
    have h : ofComplexManifold ℂ ℂ = SmoothAlmostComplexStructure.const
        (LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap)
        (AlmostComplexStructure.ofComplexModule ℂ).apply_apply :=
      SmoothAlmostComplexStructure.ext fun z (w : ℂ) ↦ (ofComplexManifold_apply z w).trans
        ((SmoothAlmostComplexStructure.const_apply _ _ z w).trans (by simp; rfl)).symm
    rw [h]
    exact (isPseudoholomorphic_fst_smoothNormalModelStructure hν hμ).isPseudoholomorphicAt p
  have hmk : IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ)
      (ofComplexManifold ℂ (AddAction.orbitRel.Quotient L ℂ))
      (Quotient.mk (AddAction.orbitRel L ℂ)) p.1 :=
    isPseudoholomorphicAt_ofComplexManifold_iff.2
      ((isLocalDiffeomorph_addQuotientMk (G := L) (I := 𝓘(ℂ)) (n := ⊤)).contMDiff.mdifferentiable
        (by simp) p.1)
  have hcomp : proj ∘ Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ)) =
      Quotient.mk (AddAction.orbitRel L ℂ) ∘ Prod.fst :=
    funext proj_mk
  rw [hcomp]
  exact hmk.comp hfst

/-! ### Closed curves over a point of the torus -/

/-- A map `u` into the flat line lying over the point `[z₀]` of the torus has smooth fibre
coordinate over the lift `z₀` wherever `u` is smooth: near each point, `u` read in a chart of
the flat line has first coordinate in `z₀ + L`, hence a constant one `z₀ + γ`, and moving it back by
the deck transformation of `-γ` gives `(z₀, fiberCoord z₀ ∘ u)`. -/
private theorem contMDiffAt_prodMk_fiberCoord {X : Type*} [TopologicalSpace X] {EX HX : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] {u : X → FlatLine ψ} {z₀ : ℂ} {x : X}
    (hu : ContMDiffAt IX 𝓘(ℝ, ℂ × ℂ) ∞ u x)
    (hb : ∀ x', proj (u x') = Quotient.mk (AddAction.orbitRel L ℂ) z₀) :
    ContMDiffAt IX 𝓘(ℝ, ℂ × ℂ) ∞ (fun x' ↦ (z₀, fiberCoord z₀ (u x'))) x := by
  -- The chart `c` of the flat line at `u x` lifts `u` near `x` to `ℂ × ℂ`.
  set c := chartAt (ℂ × ℂ) (u x)
  have hsrc : ∀ᶠ x' in 𝓝 x, u x' ∈ c.source :=
    hu.continuousAt.eventually_mem (c.open_source.mem_nhds (mem_chart_source _ _))
  have hmk : ∀ᶠ x' in 𝓝 x, Quotient.mk _ (c (u x')) = u x' :=
    hsrc.mono fun x' h ↦ addQuotientMk_apply_of_mem_atlas_addQuotient (chart_mem_atlas _ _) h
  have hlift : ContMDiffAt IX 𝓘(ℝ, ℂ × ℂ) ∞ (fun x' ↦ c (u x')) x :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      (mem_chart_source _ _)).comp x hu
  -- Its first coordinate lies in `z₀ + L`, so it is constant near `x`.
  have hδ : ∀ᶠ x' in 𝓝 x, (c (u x')).1 - z₀ ∈ L := by
    filter_upwards [hmk] with x' h
    have h' := hb x'
    rw [← h, proj_mk] at h'
    exact L.orbitRelQuotient_mk_eq_mk_iff.1 h'
  obtain ⟨γ, hγ⟩ : ∃ γ : L, (γ : ℂ) = (c (u x)).1 - z₀ := ⟨⟨_, hδ.self_of_nhds⟩, rfl⟩
  have hδc : ContinuousAt (fun x' ↦ (c (u x')).1 - z₀) x :=
    hlift.continuousAt.fst.sub continuousAt_const
  have hconst := hδc.tendsto.eventually_eq_of_isDiscrete hδ.self_of_nhds hδ
    (isDiscrete_iff_discreteTopology.2 (inferInstanceAs (DiscreteTopology L)))
  -- Moving the lift back by `-γ` gives `(z₀, fiberCoord z₀ ∘ u)` near `x`.
  set g : FlatLineLattice ψ := (FlatLineLattice.toLattice ψ).symm (-γ)
  refine ((contMDiff_const_vadd g).contMDiffAt.comp x hlift).congr_of_eventuallyEq ?_
  filter_upwards [hmk, hconst] with x' h₁ h₂
  have h₃ : (g +ᵥ c (u x')).1 = z₀ := by
    simp only [FlatLineLattice.vadd_def, g, AddEquiv.apply_symm_apply, Submodule.coe_neg]
    linear_combination h₂ - hγ
  have h₄ : (Quotient.mk _ (g +ᵥ c (u x')) : FlatLine ψ) = u x' :=
    (Quotient.sound (s := AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ)) ⟨g, rfl⟩).trans h₁
  have h₅ : g +ᵥ c (u x') = (z₀, (g +ᵥ c (u x')).2) := Prod.ext h₃ rfl
  have h₆ : fiberCoord z₀ (u x') = (g +ᵥ c (u x')).2 := by
    have h := fiberCoord_mk (ψ := ψ) z₀ (g +ᵥ c (u x')).2
    rwa [← h₅, h₄] at h
  rw [comp_apply, h₆]
  exact h₅.symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {C : Type*}
  [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C] [BoundarylessManifold I' C]
  [T2Space C] [CompactSpace C] [PreconnectedSpace C]
  {j : SmoothAlmostComplexStructure I' C} {o : Manifold.Orientation I' C (Fin 2)}

/-- **No compact nonconstant vertical curves in the normal line of a torus.** Let `u` be a smooth
map from a closed connected surface, oriented so that the frames `(e, j e)` are positive, to the
flat line, pseudoholomorphic for the normal model structure. If its projection to the torus is
constant, then `u` is constant: `u` lies in one normal fibre, and lifts there to a closed
`J_N`-curve in `ℂ × ℂ`, which is constant. -/
theorem apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure_of_proj_eq
    {u : C → FlatLine ψ} (hu : ContMDiff I' 𝓘(ℝ, ℂ × ℂ) ∞ u)
    (ho : ∀ c (e : Module.Basis (Fin 2) ℝ (TangentSpace I' c)), e 1 = j c (e 0) →
      e.orientation = o.orientationAt c)
    (hhol : ∀ c, IsPseudoholomorphicAt j (smoothNormalModelStructure hν hμ hνL hμL) u c)
    (hproj : ∀ c c', proj (u c) = proj (u c')) (c c' : C) :
    u c = u c' := by
  obtain ⟨z₀, hz₀⟩ := Quotient.mk_surjective (proj (u c))
  have hb (c'' : C) : proj (u c'') = Quotient.mk _ z₀ := (hproj c'' c).trans hz₀.symm
  -- The lift of `u` to the fibre `{z₀} × ℂ` of `ℂ × ℂ`.
  set v : C → ℂ × ℂ := fun c'' ↦ (z₀, fiberCoord z₀ (u c''))
  have hqv (c'' : C) : Quotient.mk _ (v c'') = u c'' := mk_fiberCoord (hb c'')
  have hv : ContMDiff I' 𝓘(ℝ, ℂ × ℂ) ∞ v := fun c'' ↦ contMDiffAt_prodMk_fiberCoord (hu c'') hb
  -- The lift is a `J_N`-curve, since the orbit projection is a pseudoholomorphic immersion.
  have hvhol (c'' : C) : IsPseudoholomorphicAt j (TauCeti.smoothNormalModelStructure hν hμ) v c'' :=
    IsPseudoholomorphicAt.of_comp (v := Quotient.mk _)
      (by simpa only [comp_def, hqv] using hhol c'')
      ((isPseudoholomorphic_mk_smoothNormalModelStructure hν hμ hνL hμL).isPseudoholomorphicAt _)
      (isLocalDiffeomorph_mk.isInvertible_mfderiv (by simp) _).injective
      ((hv c'').mdifferentiableAt (by simp))
  rw [← hqv c, ← hqv c',
    TauCeti.apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure hν hμ hv ho hvhol c c']

end FlatLine

end TauCeti
