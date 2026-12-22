/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Normalization.Sequence
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Class
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Constant
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Tangent
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.GlobalGeneration
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Pullback

/-!
# The tangent bundle of `CPⁿ⁺¹` along a genus-zero map in the line class

Let `u : Σ i, C i → CPⁿ⁺¹` be a map from the normalization of a nodal curve whose components
`C i` are Riemann spheres, through biholomorphisms `e i : ℂℙ¹ ≃ C i`, holomorphic on every
component, whose class is the line class: the class `v_*[S²]` of a sphere `v` of Fubini–Study
area `1`, such as a line (`TauCeti.ComplexProjectiveSpace.exists_eq_map_of_normalizationClass_eq`
and its companions in `TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Class`).
For every component `C i`, with `u_i = u ∘ ι_i` its restriction, this file proves:

* `H¹(C i, u_i* TCPⁿ⁺¹) = 0`
  (`isZero_holomorphicSectionCechCohomology_one_pullback_tangentSpace_of_normalizationClass_eq`);
* the global holomorphic sections of `u_i* TCPⁿ⁺¹` take every value at every point of `C i`
  (`sectionEval_pullback_tangentSpace_surjective_of_normalizationClass_eq`).

These are the componentwise inputs of Fulton and Pandharipande's argument that a genus-zero stable
map in the class of a line has `H¹(C, u* TCPⁿ⁺¹) = 0`, hence is regular: on the one nonconstant
component `u_i` is a line, along which `TCPⁿ⁺¹` is `𝒪(2) ⊕ 𝒪(1)ⁿ`, and on every other component
`u_i` is constant, so `u_i* TCPⁿ⁺¹` is trivial. Tau Ceti proves both facts on the projectivization
`ℙ ℂ (Fin 2 → ℂ)`, for maps into the projectivization `ℙ ℂ (Fin (n + 2) → ℂ)`
(`Projectivization.isZero_holomorphicSectionCechCohomology_one_pullback_map_tangentSpace`,
`Projectivization.isZero_holomorphicSectionCechCohomology_one_pullback_tangentSpace_of_forall_eq`,
`Projectivization.sectionEval_pullback_map_tangentSpace_surjective`,
`Projectivization.sectionEval_pullback_tangentSpace_surjective_of_forall_eq`). This file moves
them to the components of `u`, on both sides:

* on the source, along the biholomorphism `ψ : ℙ ℂ (Fin 2 → ℂ) ≃ C i` composed of
  `OnePoint.diffeomorphProjectivization` and `e i`, through the transport of holomorphic sections
  along a biholomorphism of the base
  (`TauCeti.holomorphicSectionCechCohomology.isZero_one_of_pullback`,
  `TauCeti.holomorphicSectionSheaf.sectionEval_surjective_pullback_iff`);
* on the target, along the biholomorphism `Φ : CPⁿ⁺¹ ≃ ℙ ℂ (Fin (n + 2) → ℂ)`
  (`TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization`), whose differential identifies
  `(u_i ∘ ψ)* TCPⁿ⁺¹` with `(Φ ∘ u_i ∘ ψ)* Tℙⁿ⁺¹` (`Diffeomorph.pullbackTangentDiffeomorph`).

On the nonconstant component, `Φ ∘ u_i ∘ ψ` is the line `[x] ↦ [A x]` of
`TauCeti.ComplexProjectiveSpace.exists_eq_map_of_normalizationClass_eq`; on the others it is
constant.

From the components the vanishing passes to the nodal curve `C` itself, glued from the `C i` along
flag pair data `d`, when `C` is connected with fewer nodes than components, as for a stable map of
genus `0`. For any surjective linear maps `ev₀ f`, `ev₁ f` from the fibres of `u* TCPⁿ⁺¹` at the
two branch points of each node into a common space, the sheaf of nodal sections of `u* TCPⁿ⁺¹`,
the holomorphic sections on the components whose values at the two branches of every node agree
after `ev₀` and `ev₁`, has vanishing first Čech cohomology on `C`
(`isZero_cechCohomology_one_nodalSectionSheaf_pullback_tangentSpace_of_normalizationClass_eq`).
When `u` takes the same value at the two branches of every node, so that it induces a map
`C → CPⁿ⁺¹`, and `ev₀`, `ev₁` are the identities of that tangent space, this is
`H¹(C, u* TCPⁿ⁺¹) = 0` for the pullback along the induced map.
This is the normalization sequence
(`TauCeti.NodalGluing.isZero_cechCohomology_one_nodalSectionSheaf_of_components`) applied to
`u* TCPⁿ⁺¹`, whose restriction `ι_i* (u* TCPⁿ⁺¹)` to the component `C i` is
`u_i* TCPⁿ⁺¹`, identified by the identity of every fibre (`Bundle.Pullback.compDiffeomorph`): the
global generation on the components makes the differences of global sections at the nodes take
every value, since the dual graph of `C` is a tree. This is the conclusion of the proof of Fulton
and Pandharipande's Lemma 10 for maps in the line class.

## Main results

* `isZero_holomorphicSectionCechCohomology_one_pullback_tangentSpace_of_normalizationClass_eq`:
  `H¹(C i, u_i* TCPⁿ⁺¹) = 0` on every component of a genus-zero map in the line class.
* `sectionEval_pullback_tangentSpace_surjective_of_normalizationClass_eq`:
  `u_i* TCPⁿ⁺¹` is globally generated on every component.
* `isZero_cechCohomology_one_nodalSectionSheaf_pullback_tangentSpace_of_normalizationClass_eq`:
  `H¹` of the nodal section sheaf of `u* TCPⁿ⁺¹` vanishes on the connected nodal curve of genus `0`,
  for any surjective `ev₀`, `ev₁`; this is `H¹(C, u* TCPⁿ⁺¹) = 0` when `u` induces a map on `C`.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2, AMS (1997), 45–96, Lemma 10
  and its proof.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits HomotopyGroup TopologicalSpace
open scoped Manifold ContDiff Topology Topology.Homotopy LinearAlgebra.Projectivization
  TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

attribute [local instance] Complex.finrank_real_complex_fact

variable {n : ℕ} {ι : Type} {C : ι → Type} [∀ i, TopologicalSpace (C i)] [∀ i, ChartedSpace ℂ (C i)]
  [∀ i, T2Space (C i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) 1 (C i)] [∀ i, CompactSpace (C i)] [Finite ι]
  (e : ∀ i, OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ C i)
  {u : C((Σ i, C i), ComplexProjectiveSpace (n + 1))}
  {v : C(OnePoint ℂ, ComplexProjectiveSpace (n + 1))}
  (hu : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) fun z : C i ↦ u ⟨i, z⟩)
  (hv : sphereIntegral (fubiniStudyForm (n + 1)).val (v OnePoint.infty)
    (map v rfl ⟦riemannSphereSquare⟧) = 1)
  (h : normalizationClass u = (complexHomologicalOrientation (OnePoint ℂ)).mapFundamentalClass
    Complex.finrank_real_complex v)
  {i : ι} (w : C^ω⟮𝓘(ℂ, ℂ), C i; 𝓘(ℂ, Fin (n + 1) → ℂ), ComplexProjectiveSpace (n + 1)⟯)
  (hw : ∀ z, w z = u ⟨i, z⟩)

/-- The biholomorphism `ℂℙ¹ ≃ C i` from the projectivization model of the Riemann sphere. -/
private abbrev componentDiffeomorph (i : ι) :
    ℙ ℂ (Fin 2 → ℂ) ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, ℂ)⟯ C i :=
  (OnePoint.diffeomorphProjectivization ℂ ω).symm.trans (e i)

include hu hv h hw in
/-- Read on `ℂℙ¹` through `ψ = componentDiffeomorph e i` and on `ℙ ℂ (Fin (n + 2) → ℂ)` through
`Φ = diffeomorphProjectivization`, the component `u_i` is a map `g` that is constant or a line, and
the differential of `Φ` identifies `ψ* (u_i* TCPⁿ⁺¹)` with `g* Tℙⁿ⁺¹` holomorphically. -/
private theorem exists_continuousLinearEquiv_pullback_tangentSpace :
    ∃ (g : C^ω⟮𝓘(ℂ, Fin 1 → ℂ), ℙ ℂ (Fin 2 → ℂ); 𝓘(ℂ, Fin (n + 1) → ℂ),
        ℙ ℂ (Fin (n + 2) → ℂ)⟯)
      (eqv : ∀ x, (((componentDiffeomorph e i : C^ω⟮𝓘(ℂ, Fin 1 → ℂ), ℙ ℂ (Fin 2 → ℂ);
          𝓘(ℂ, ℂ), C i⟯) : ℙ ℂ (Fin 2 → ℂ) → C i) *ᵖ
          ((w : C i → ComplexProjectiveSpace (n + 1)) *ᵖ
            (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ)))) x ≃L[ℂ]
          ((g : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin (n + 2) → ℂ)) *ᵖ
            (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ))) x),
      ContMDiff (𝓘(ℂ, Fin 1 → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
        (𝓘(ℂ, Fin 1 → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) ω
        (fun p : TotalSpace (Fin (n + 1) → ℂ)
            (((componentDiffeomorph e i : C^ω⟮𝓘(ℂ, Fin 1 → ℂ), ℙ ℂ (Fin 2 → ℂ);
              𝓘(ℂ, ℂ), C i⟯) : ℙ ℂ (Fin 2 → ℂ) → C i) *ᵖ
              ((w : C i → ComplexProjectiveSpace (n + 1)) *ᵖ
                (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ)))) ↦
          TotalSpace.mk' (Fin (n + 1) → ℂ)
            (E := (g : ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin (n + 2) → ℂ)) *ᵖ
              (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ))) p.proj (eqv p.proj p.snd)) ∧
      ((∃ c, ∀ x, g x = c) ∨
        ∃ (A : (Fin 2 → ℂ) →ₗ[ℂ] Fin (n + 2) → ℂ) (hA : Function.Injective A),
          ∀ x, g x = Projectivization.map A hA x) := by
  let ψ : C^ω⟮𝓘(ℂ, Fin 1 → ℂ), ℙ ℂ (Fin 2 → ℂ); 𝓘(ℂ, ℂ), C i⟯ := componentDiffeomorph e i
  let Φ := diffeomorphProjectivization (n + 1) ω
  let g := Φ.toContMDiffMap.comp (w.comp ψ)
  have hg : ∀ x, g x = homeomorphProjectivization (n + 1)
      (u ⟨i, e i ((OnePoint.equivProjectivization ℂ).symm x)⟩) := fun x ↦ by
    simp [g, ψ, Φ, hw]
  refine ⟨g, fun x ↦ Φ.mfderivToContinuousLinearEquiv (NeZero.ne ω) (w (ψ x)), ?_, ?_⟩
  · -- The differential of `Φ` on `(w ∘ ψ)* TCPⁿ⁺¹`, after the identification of `ψ* (w* TCPⁿ⁺¹)`
    -- with `(w ∘ ψ)* TCPⁿ⁺¹`, both the identity on fibres.
    refine ((Φ.pullbackTangentDiffeomorph le_top (w.comp ψ) (w.comp ψ).contMDiff g
      fun _ ↦ rfl).contMDiff.comp
        (Pullback.compDiffeomorph (n := ω) (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ)) w ψ).symm.contMDiff
      ).congr fun p ↦ ?_
    rw [Function.comp_apply, Pullback.compDiffeomorph_symm_apply]
    refine Eq.trans ?_ (Φ.pullbackTangentDiffeomorph_apply le_top (w.comp ψ) (w.comp ψ).contMDiff
      g (fun _ ↦ rfl) _).symm
    exact TotalSpace.ext rfl (heq_of_eq (Φ.mfderivToContinuousLinearEquiv_apply _ _ _))
  · by_cases hi : ∀ z z' : C i, u ⟨i, z⟩ = u ⟨i, z'⟩
    · exact .inl ⟨homeomorphProjectivization (n + 1) (u ⟨i, e i OnePoint.infty⟩), fun x ↦ by
        rw [hg, hi]⟩
    · obtain ⟨A, hA, hA'⟩ := exists_eq_map_of_normalizationClass_eq e hu hv h hi
      exact .inr ⟨A, hA, fun x ↦ by rw [hg, hA', Equiv.apply_symm_apply]⟩

include e hu hv h hw in
/-- **`H¹(C i, u_i* TCPⁿ⁺¹) = 0` on every component of a genus-zero map in the line class.** Let
`u : Σ i, C i → CPⁿ⁺¹` be a map from the normalization of a nodal curve whose components are Riemann
spheres, through biholomorphisms `e i`, holomorphic on every component, whose class is the class
`v_*[S²]` of a sphere `v` of Fubini–Study area `1`, such as a line. On every component `C i` the
first Čech cohomology of the sheaf of holomorphic sections of the pullback `u_i* TCPⁿ⁺¹` of the
tangent bundle vanishes, `w` being `u_i` as an analytic map. -/
theorem isZero_holomorphicSectionCechCohomology_one_pullback_tangentSpace_of_normalizationClass_eq :
    IsZero (holomorphicSectionCechCohomology 𝓘(ℂ, ℂ) (Fin (n + 1) → ℂ)
      ((w : C i → ComplexProjectiveSpace (n + 1)) *ᵖ
        (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ))) 1) := by
  obtain ⟨g, eqv, heqv, hg⟩ :=
    exists_continuousLinearEquiv_pullback_tangentSpace e hu hv h w hw
  refine holomorphicSectionCechCohomology.isZero_one_of_pullback (componentDiffeomorph e i)
    ((holomorphicSectionCechCohomology.isZero_iff_of_continuousLinearEquiv eqv heqv 1).2 ?_)
  open Projectivization in
  rcases hg with ⟨c, hc⟩ | ⟨A, hA, hgA⟩
  · exact isZero_holomorphicSectionCechCohomology_one_pullback_tangentSpace_of_forall_eq g hc
  · exact isZero_holomorphicSectionCechCohomology_one_pullback_map_tangentSpace A hA g hgA

include e hu hv h hw in
/-- **`u_i* TCPⁿ⁺¹` is globally generated on every component of a genus-zero map in the line
class.** For `u` as in
`isZero_holomorphicSectionCechCohomology_one_pullback_tangentSpace_of_normalizationClass_eq`, the
global holomorphic sections of the pullback `u_i* TCPⁿ⁺¹` of the tangent bundle take every value
at every point of the component `C i`. -/
theorem sectionEval_pullback_tangentSpace_surjective_of_normalizationClass_eq (z : C i) :
    Function.Surjective (holomorphicSectionSheaf.sectionEval 𝓘(ℂ, ℂ) (Fin (n + 1) → ℂ)
      ((w : C i → ComplexProjectiveSpace (n + 1)) *ᵖ
        (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ))) ⊤ z
        (Opens.mem_top z)) := by
  obtain ⟨g, eqv, heqv, hg⟩ :=
    exists_continuousLinearEquiv_pullback_tangentSpace e hu hv h w hw
  rw [← (componentDiffeomorph e i).apply_symm_apply z,
    holomorphicSectionSheaf.sectionEval_surjective_pullback_iff,
    holomorphicSectionSheaf.sectionEval_surjective_iff_of_linearEquiv
      (fun x ↦ (eqv x).toLinearEquiv) heqv (contMDiff_bundle_symm eqv heqv)]
  rcases hg with ⟨c, hc⟩ | ⟨A, hA, hgA⟩
  · exact Projectivization.sectionEval_pullback_tangentSpace_surjective_of_forall_eq g hc _
  · exact Projectivization.sectionEval_pullback_map_tangentSpace_surjective A hA g hgA _

section Nodal

open NodalGluing

variable {Flag : Type} [Finite Flag] {d : FlagPairData ι Flag C}
  [ConnectedSpace (GluedCurve d)] {T : Flag → Type} [∀ f, AddCommGroup (T f)]
  [∀ f, Module ℂ (T f)]
  (ev₀ : ∀ f, ((u : (Σ i, C i) → ComplexProjectiveSpace (n + 1)) *ᵖ
    (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ))) (fstPoint d f) →ₗ[ℂ] T f)
  (ev₁ : ∀ f, ((u : (Σ i, C i) → ComplexProjectiveSpace (n + 1)) *ᵖ
    (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ))) (sndPoint d f) →ₗ[ℂ] T f)

include e hu hv h in
/-- **`H¹(C, u* TCPⁿ⁺¹) = 0` on the nodal curve of a genus-zero map in the line class.** Let `C` be
the nodal curve glued from the Riemann spheres `C i` along the flag pairs of `d`, connected and with
fewer nodes than components, so that its dual graph is a tree, and let `u : Σ i, C i → CPⁿ⁺¹` be a
map from its normalization, holomorphic on every component, whose class is the class `v_*[S²]` of a
sphere `v` of Fubini–Study area `1`, such as a line. For any surjective linear maps `ev₀ f`, `ev₁ f`
from the fibres of `u* TCPⁿ⁺¹` at the two branch points of each node into a common space `T f`,
the sheaf of nodal sections of `u* TCPⁿ⁺¹` (`TauCeti.NodalGluing.nodalSectionSheaf`), the
holomorphic sections on the components whose values at the two branches of every node agree after
`ev₀` and `ev₁`, has vanishing first Čech cohomology. When `u` takes the same value at the two
branch points of every node and `ev₀`, `ev₁` are the identities of that tangent space, these are
the holomorphic sections on `C` of the pullback of `TCPⁿ⁺¹` along the map `C → CPⁿ⁺¹` induced by
`u`. -/
theorem isZero_cechCohomology_one_nodalSectionSheaf_pullback_tangentSpace_of_normalizationClass_eq
    (hG : Nat.card Flag + 1 ≤ Nat.card ι)
    (hev₀ : ∀ f, Function.Surjective (ev₀ f)) (hev₁ : ∀ f, Function.Surjective (ev₁ f)) :
    IsZero ((Topology.cechCohomology (TopCat.of (GluedCurve d)) (ModuleCat.{0} ℂ) 1).obj
      (nodalSectionSheaf d 𝓘(ℂ, ℂ) (Fin (n + 1) → ℂ)
        ((u : (Σ i, C i) → ComplexProjectiveSpace (n + 1)) *ᵖ
          (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ))) ev₀ ev₁).obj) := by
  cases nonempty_fintype ι
  cases nonempty_fintype Flag
  have : ∀ i, ConnectedSpace (C i) := fun i ↦ (e i).surjective.connectedSpace (e i).continuous
  let uω : C^ω⟮𝓘(ℂ, ℂ), Σ i, C i; 𝓘(ℂ, Fin (n + 1) → ℂ), ComplexProjectiveSpace (n + 1)⟯ :=
    ⟨u, contMDiff_sigma_iff.2 fun i ↦ (hu i).contMDiff⟩
  let ιω (i : ι) : C^ω⟮𝓘(ℂ, ℂ), C i; 𝓘(ℂ, ℂ), Σ i, C i⟯ := ⟨Sigma.mk i, contMDiff_sigmaMk i⟩
  -- On the component `C i`, the restriction `ι_i* (u* TCPⁿ⁺¹)` of `u* TCPⁿ⁺¹` is the pullback
  -- `(u ∘ ι_i)* TCPⁿ⁺¹` of the componentwise results, by `Pullback.compDiffeomorph`. It is the
  -- identity of every fibre: `T ((u ∘ ι_i) z)` and `T (u (sigmaMk i z))` are equal by definition.
  let V₁ (i : ι) := (uω.comp (ιω i) : C i → ComplexProjectiveSpace (n + 1)) *ᵖ
    (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ))
  let V₂ (i : ι) := (ContinuousMap.sigmaMk i : C i → Σ i, C i) *ᵖ
    ((u : (Σ i, C i) → ComplexProjectiveSpace (n + 1)) *ᵖ (TangentSpace 𝓘(ℂ, Fin (n + 1) → ℂ)))
  have hs (i : ι) : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
      (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ)) ω fun p : TotalSpace (Fin (n + 1) → ℂ) (V₁ i) ↦
        TotalSpace.mk' (Fin (n + 1) → ℂ) (E := V₂ i) p.proj p.snd :=
    (Pullback.compDiffeomorph (n := ω) _ uω (ιω i)).contMDiff.congr
      fun p ↦ (Pullback.compDiffeomorph_apply _ _ p).symm
  have hsurj (i : ι) (z : C i) := holomorphicSectionSheaf.sectionEval_surjective_of_homOfLinearMap
    (V₁ := V₁ i) (V₂ := V₂ i) (fun _ ↦ LinearMap.id) (hs i) (Opens.mem_top z)
    Function.surjective_id (sectionEval_pullback_tangentSpace_surjective_of_normalizationClass_eq
      e hu hv h (uω.comp (ιω i)) (fun _ ↦ rfl) z)
  refine isZero_cechCohomology_one_nodalSectionSheaf_of_components d 𝓘(ℂ, ℂ) _ _ ev₀ ev₁
    (by simpa only [Nat.card_eq_fintype_card] using hG)
    (fun i ↦ ?_) (fun f ↦ hsurj _ _) (fun f ↦ hsurj _ _) hev₀ hev₁
  exact (holomorphicSectionCechCohomology.isZero_iff_of_continuousLinearEquiv (V₁ := V₁ i)
    (V₂ := V₂ i) (fun _ ↦ ContinuousLinearEquiv.refl ℂ _) (hs i) 1).1
    (isZero_holomorphicSectionCechCohomology_one_pullback_tangentSpace_of_normalizationClass_eq
      e hu hv h (uω.comp (ιω i)) fun _ ↦ rfl)

end Nodal

end TauCeti.ComplexProjectiveSpace
