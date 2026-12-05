/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.AlmostComplex
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.EulerClass
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Symplectic.Orientation
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# The first Chern class of a symplectic suspension

Let `φ` be a diffeomorphism of a surface `M` preserving an orientation `o`, let `Y_φ` be its
mapping torus, with projection `p : Y_φ → ℝ / ℤ`, suspension vector field `T = ∂_t` and vertical
bundle `V = ker dp` oriented by `TauCeti.SmoothMappingTorus.verticalOrientation`, and let
`X_φ = (ℝ / ℤ) × Y_φ` carry the block almost complex structure `J`
(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`) descended from a periodic family
`K` of almost complex structures on `TM` satisfying the seam identity. Suppose that every `K_p`
induces the orientation `o` (`TauCeti.AlmostComplexStructure.orientation`), as it does when `K_p`
is tamed by an area form inducing `o`. This file computes the first Chern class of the complex
vector bundle `(T X_φ, J)`:

`c₁(T X_φ, J) = pr₂^* e(V)`

(`TauCeti.SmoothMappingTorus.firstChernClass_suspensionAlmostComplexStructure`), where
`pr₂ : X_φ → Y_φ` is the projection. Hence the canonical class `κ = -c₁(T X_φ, J)` of the
suspension is `-pr₂^* e(V)`, pulled back from `Y_φ`, and for a closed surface `M` of genus `g` it
pairs to `2g - 2` with the image of each fibre inclusion `x ↦ ([s], [t, x])`: the first Chern
class pairs there to the Euler characteristic of `M`
(`TauCeti.SmoothMappingTorus.`
`evalFundamentalClass_firstChernClass_suspensionAlmostComplexStructure`).

**The splitting.** `J` sends `∂_s` to `T` and preserves the vertical vectors, on which it acts by
`K`. So the complex line spanned by `∂_s` is spanned over `ℝ` by `∂_s` and `T`, and it meets the
vertical plane only in `0`, because `T` is transverse to `V`. Hence a nonzero vertical vector `v`
and `∂_s` are complex linearly independent, and `v ↦ ∂_s ∧ v` is a real linear isomorphism of
`V_y` onto the complex determinant line `Λ²_ℂ (T_(s, y) X_φ, J)`. It is continuous on total spaces,
since `∂_s` is the invariant vector field of the circle and the wedge of continuous sections is
continuous, and it is complex linear from `K` to multiplication by `i`, since
`∂_s ∧ K v = ∂_s ∧ J v = i (∂_s ∧ v)`. It therefore carries the orientation of `V` induced by `K`,
which is the vertical orientation, to the canonical orientation of the complex line. The first
Chern class of `(T X_φ, J)` is the Euler class of its determinant line with that orientation, so
it is the Euler class of the pullback of `V` along `pr₂`, which is `pr₂^* e(V)` by naturality.

## Main results

* `TauCeti.SmoothMappingTorus.firstChernClass_suspensionAlmostComplexStructure`:
  `c₁(T X_φ, J) = pr₂^* e(V)`.
* `TauCeti.SmoothMappingTorus.`
  `evalFundamentalClass_firstChernClass_suspensionAlmostComplexStructure`:
  for `M` compact, `c₁(T X_φ, J)` evaluates on the image of the fundamental class of `M` under
  each fibre inclusion `x ↦ ([s], [t, x])` to the Euler characteristic of `M`.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (the symplectic form `ds ∧ dt + ω_φ` and its
  almost complex structures).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the first Chern class of a complex line is its Euler class) and
  Corollary 11.12.
-/

public noncomputable section

open Bundle Function Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open Manifold.Orientation

section Suspension

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M] {φ : M ≃ₘ⟮I, I⟯ M}

/-- The vertical lift `v ↦ (0, v)` of the vertical tangent space of `Y_φ` at `y` into the tangent
space of `(ℝ / ℤ) × Y_φ` at `(s, y)`. -/
private def verticalLift (x : UnitAddCircle × SmoothMappingTorus φ) :
    (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2).ker →ₗ[ℝ]
      TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) x :=
  (Manifold.tangentSpaceProdEquiv x).symm.toLinearMap ∘ₗ
    LinearMap.inr ℝ (TangentSpace 𝓘(ℝ) x.1) (TangentSpace (𝓘(ℝ).prod I) x.2) ∘ₗ
    Submodule.subtype _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem verticalLift_apply (x : UnitAddCircle × SmoothMappingTorus φ)
    (v : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2).ker) :
    verticalLift x v = (Manifold.tangentSpaceProdEquiv x).symm
      ((0 : TangentSpace 𝓘(ℝ) x.1), (v : TangentSpace (𝓘(ℝ).prod I) x.2)) :=
  rfl

variable {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  {hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 (K p).toLinearMap.toContinuousLinearMap)}
  {hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p}
  {ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)}

/-- The descended structure preserves vertical vectors: at `([s], [t, x])` it acts on the vertical
lift of `d[t, ·]ₓ u` as `K_((s, t), x)` acts on `u`. -/
private theorem suspensionAlmostComplexStructure_verticalLift (s t : ℝ) (x : M)
    (u : TangentSpace I x) :
    suspensionAlmostComplexStructure φ hK hs ht ((s : UnitAddCircle), mk φ t x)
        (verticalLift ((s : UnitAddCircle), mk φ t x) (mfderivMkEquiv φ t x u)) =
      verticalLift ((s : UnitAddCircle), mk φ t x) (mfderivMkEquiv φ t x (K ((s, t), x) u)) := by
  have h := suspensionAlmostComplexStructure_mk φ hK hs ht s t x 0 0 u
  rw [neg_zero] at h
  rw [verticalLift_apply, verticalLift_apply, coe_mfderivMkEquiv_apply,
    coe_mfderivMkEquiv_apply, mfderiv_mk_apply φ (by simp), mfderiv_mk_apply φ (by simp)]
  exact h

/-- Every vertical vector at a point of `(ℝ / ℤ) × Y_φ` is sent by the descended structure to a
vertical vector. -/
private theorem exists_suspensionAlmostComplexStructure_verticalLift
    (x : UnitAddCircle × SmoothMappingTorus φ)
    (v : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2).ker) :
    ∃ v', suspensionAlmostComplexStructure φ hK hs ht x (verticalLift x v) = verticalLift x v' := by
  obtain ⟨⟨⟨s, t⟩, y⟩, hx⟩ := suspensionCover_surjective φ x
  rw [suspensionCover_apply] at hx
  subst hx
  obtain ⟨u, rfl⟩ := (mfderivMkEquiv φ t y).surjective v
  exact ⟨_, suspensionAlmostComplexStructure_verticalLift s t y u⟩

variable (hK hs ht) in
/-- The descended structure as a continuous complex structure on the tangent bundle. -/
private abbrev tangentComplexStructure :
    Bundle.ContinuousComplexStructure (ℝ × (ℝ × E))
      (TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) : UnitAddCircle × SmoothMappingTorus φ → Type) :=
  ((suspensionAlmostComplexStructure φ hK hs ht).toContMDiff ⊤).toContinuousComplexStructure

private theorem tangentComplexStructure_apply (x : UnitAddCircle × SmoothMappingTorus φ)
    (v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) x) :
    tangentComplexStructure hK hs ht x v = suspensionAlmostComplexStructure φ hK hs ht x v := by
  rw [ContMDiffAlmostComplexStructure.toContinuousComplexStructure_apply,
    SmoothAlmostComplexStructure.toContMDiff_apply]

/-- The vector `∂_s` at a point of `(ℝ / ℤ) × Y_φ`, as a vector of the complex tangent space. -/
private def circleVector (x : UnitAddCircle × SmoothMappingTorus φ) :
    (tangentComplexStructure hK hs ht).Fiber x :=
  ((tangentComplexStructure hK hs ht).fiberEquiv x).symm
    ((Manifold.tangentSpaceProdEquiv x).symm ((1 : ℝ), 0))

/-- Complex multiples of `∂_s` are `a ∂_s + b T`. -/
private theorem fiberEquiv_smul_circleVector (x : UnitAddCircle × SmoothMappingTorus φ) (c : ℂ) :
    (tangentComplexStructure hK hs ht).fiberEquiv x
        (c • circleVector (hK := hK) (hs := hs) (ht := ht) x) =
      (Manifold.tangentSpaceProdEquiv x).symm (c.re, c.im • timeVectorField φ x.2) := by
  rw [Bundle.ContinuousComplexStructure.fiberEquiv_smul, circleVector,
    ContinuousLinearEquiv.apply_symm_apply, tangentComplexStructure_apply,
    suspensionAlmostComplexStructure_apply_symm_one_zero, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext
  · -- The first components lie in `T_s (ℝ / ℤ)`, which is `ℝ`.
    exact (by simp : c.re • (1 : ℝ) + c.im • (0 : ℝ) = c.re)
  · simp

/-- A nonzero vertical vector and `∂_s` are complex linearly independent: the complex line through
`∂_s` is spanned by `∂_s` and `T`, and `T` is not vertical. -/
private theorem linearIndependent_circleVector_verticalLift
    (x : UnitAddCircle × SmoothMappingTorus φ)
    {v : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2).ker} (hv : v ≠ 0) :
    LinearIndependent ℂ ![circleVector (hK := hK) (hs := hs) (ht := ht) x,
      ((tangentComplexStructure hK hs ht).fiberEquiv x).symm (verticalLift x v)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  obtain ⟨v', hv'⟩ := exists_suspensionAlmostComplexStructure_verticalLift (hK := hK) (hs := hs)
    (ht := ht) x v
  set w : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2).ker := b.re • v + b.im • v'
  have hb : (tangentComplexStructure hK hs ht).fiberEquiv x
      (b • ((tangentComplexStructure hK hs ht).fiberEquiv x).symm (verticalLift x v)) =
        verticalLift x w := by
    rw [Bundle.ContinuousComplexStructure.fiberEquiv_smul, ContinuousLinearEquiv.apply_symm_apply,
      tangentComplexStructure_apply, hv', map_add, map_smul, map_smul]
  have h := congrArg (Manifold.tangentSpaceProdEquiv x)
    (congrArg ((tangentComplexStructure hK hs ht).fiberEquiv x) hab)
  rw [map_add, fiberEquiv_smul_circleVector, hb, verticalLift_apply, map_zero, map_zero, ← map_add,
    ContinuousLinearEquiv.apply_symm_apply] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  -- The `T`-component vanishes, since `T` is not vertical and `w` is.
  have hT := congrArg (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2) h₂
  have hw₀ : mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2 (w : TangentSpace (𝓘(ℝ).prod I) x.2) = 0 :=
    w.property
  rw [map_add, map_smul, mfderiv_proj_timeVectorField, hw₀, map_zero] at hT
  -- The values of `dp` lie in `T (ℝ / ℤ)`, which is `ℝ`.
  have him : a.im = 0 := by
    have hT' : a.im * 1 + 0 = 0 := hT
    simpa using hT'
  have hw : w = 0 := by
    ext1
    simpa [him] using h₂
  have hre : a.re = 0 := by
    have h₁' : a.re + 0 = 0 := h₁
    simpa using h₁'
  refine ⟨Complex.ext hre him, ?_⟩
  rw [hw, map_zero, ContinuousLinearEquiv.map_eq_zero_iff, smul_eq_zero] at hb
  refine hb.resolve_right fun h0 ↦ hv ?_
  rw [ContinuousLinearEquiv.map_eq_zero_iff, verticalLift_apply,
    ContinuousLinearEquiv.map_eq_zero_iff] at h0
  exact Subtype.ext (Prod.mk_eq_zero.1 h0).2

/-- A family constant except at one index of `Fin n`, `n = 2`, read as a pair. -/
private theorem update_const_finCongr_symm_one {W : Type*} {n : ℕ} (h : n = 2) (a b : W) :
    update (fun _ : Fin n ↦ a) ((finCongr h).symm 1) b = ![a, b] ∘ finCongr h := by
  subst h
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] in
/-- The vertical tangent spaces of a mapping torus of a surface are planes. -/
private theorem finrank_ker_mfderiv_proj (hE : finrank ℝ E = 2) (y : SmoothMappingTorus φ) :
    finrank ℝ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker = 2 := by
  obtain ⟨⟨⟨s, t⟩, x⟩, h⟩ := suspensionCover_surjective φ ((0 : UnitAddCircle), y)
  rw [suspensionCover_apply, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  rw [← (mfderivMkEquiv φ t x).finrank_eq]
  exact hE

variable (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (ℝ × (ℝ × E)) = 2 * finrank ℂ G)]

variable (hK hs ht) in
/-- The real linear map `v ↦ ∂_s ∧ v` from the vertical tangent space of `Y_φ` at `y` to the complex
determinant line of `(T_(s, y) X_φ, J)`. -/
private def verticalWedge (hG : finrank ℂ G = 2) (x : UnitAddCircle × SmoothMappingTorus φ) :
    (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2).ker →ₗ[ℝ]
      DetBundle ℂ G (tangentComplexStructure hK hs ht).Fiber x :=
  ((DetBundle.linearEquiv ℂ G (tangentComplexStructure hK hs ht).Fiber x).symm.toLinearMap
      |>.restrictScalars ℝ) ∘ₗ
    (((exteriorPower.ιMulti ℂ (finrank ℂ G)).toMultilinearMap.toLinearMap
      (fun _ ↦ circleVector x) ((finCongr hG).symm 1)).restrictScalars ℝ) ∘ₗ
    ((tangentComplexStructure hK hs ht).fiberEquiv x).symm.toLinearMap ∘ₗ verticalLift x

omit [FiniteDimensional ℂ G] [Fact (finrank ℝ (ℝ × (ℝ × E)) = 2 * finrank ℂ G)] in
private theorem verticalWedge_apply (hG : finrank ℂ G = 2)
    (x : UnitAddCircle × SmoothMappingTorus φ)
    (v : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2).ker) :
    verticalWedge hK hs ht G hG x v =
      (DetBundle.linearEquiv ℂ G (tangentComplexStructure hK hs ht).Fiber x).symm
        (exteriorPower.ιMulti ℂ (finrank ℂ G) (update (fun _ ↦ circleVector x)
          ((finCongr hG).symm 1) (((tangentComplexStructure hK hs ht).fiberEquiv x).symm
            (verticalLift x v)))) :=
  rfl

omit [FiniteDimensional ℂ G] [Fact (finrank ℝ (ℝ × (ℝ × E)) = 2 * finrank ℂ G)] in
private theorem injective_verticalWedge (hG : finrank ℂ G = 2)
    (x : UnitAddCircle × SmoothMappingTorus φ) :
    Injective (verticalWedge hK hs ht G hG x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra hv₀
  rw [verticalWedge_apply, LinearEquiv.map_eq_zero_iff, update_const_finCongr_symm_one] at hv
  exact (exteriorPower.ιMulti_ne_zero_iff _).2
    ((linearIndependent_equiv (finCongr hG)).2 (linearIndependent_circleVector_verticalLift x hv₀))
    hv

/-- A family of tangent vectors continuous in the tangent bundle is continuous in the total space of
the complex tangent bundle. -/
private theorem continuous_totalSpaceMk_fiberEquiv_symm {Z : Type*} [TopologicalSpace Z]
    {g : Z → UnitAddCircle × SmoothMappingTorus φ}
    {w : ∀ z, TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (g z)}
    (hw : Continuous fun z ↦ (⟨g z, w z⟩ : TangentBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ))) :
    Continuous fun z ↦ TotalSpace.mk' G (g z)
      (((tangentComplexStructure hK hs ht).fiberEquiv (g z)).symm (w z)) := by
  refine ((tangentComplexStructure hK hs ht).totalSpaceHomeomorph G).symm.continuous.comp hw
    |>.congr fun z ↦ ?_
  rw [Function.comp_apply, Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_symm_apply]

/-- The vector field `∂_s` is continuous. -/
private theorem continuous_circleVector :
    Continuous fun x : UnitAddCircle × SmoothMappingTorus φ ↦
      TotalSpace.mk' G x (circleVector (hK := hK) (hs := hs) (ht := ht) x) := by
  -- The unit vector field of the circle is its invariant vector field, translations having
  -- derivative one.
  have hc : Continuous fun u : UnitAddCircle ↦ (⟨u, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) UnitAddCircle) :=
    (contMDiff_addInvariantVectorField (I := 𝓘(ℝ)) (G := UnitAddCircle) (1 : ℝ)).continuous.congr
      fun u ↦ by
        congr 1
        -- The invariant vector field is the derivative at `0` of the translation by `u`.
        change mfderiv 𝓘(ℝ) 𝓘(ℝ) (u + ·) (0 : UnitAddCircle) (1 : ℝ) = (1 : ℝ)
        rw [show (u + ·) = (· + u) from funext fun w ↦ add_comm u w,
          AddCircle.mfderiv_add_right]
        rfl
  refine continuous_totalSpaceMk_fiberEquiv_symm G (g := id) ?_
  refine ((contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
    ((hc.comp continuous_fst).prodMk
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓘(ℝ).prod I) :
        SmoothMappingTorus φ → Type) (IB := 𝓘(ℝ).prod I) (n := 0)).continuous.comp
        continuous_snd))).congr fun x ↦ ?_
  rw [Manifold.tangentSpaceProdEquiv_symm_apply]
  -- Both sides are `⟨(x.1, x.2), (1, 0)⟩` once `equivTangentBundleProd` is unfolded.
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The vertical lift as a point of the tangent bundle of the product. -/
private theorem mk_verticalLift (x : UnitAddCircle × SmoothMappingTorus φ)
    (v : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2).ker) :
    (⟨x, verticalLift x v⟩ : TangentBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I))
        (UnitAddCircle × SmoothMappingTorus φ)) =
      (equivTangentBundleProd 𝓘(ℝ) UnitAddCircle (𝓘(ℝ).prod I) (SmoothMappingTorus φ)).symm
        (⟨x.1, 0⟩, ⟨x.2, (v : TangentSpace (𝓘(ℝ).prod I) x.2)⟩) := by
  rw [verticalLift_apply, Manifold.tangentSpaceProdEquiv_symm_apply]
  -- Both sides are `⟨(s, y), (0, v)⟩` once `equivTangentBundleProd` is unfolded.
  rfl

/-- The vertical lift is continuous on the total space of the pullback of the vertical bundle to
`(ℝ / ℤ) × Y_φ`. -/
private theorem continuous_verticalLift :
    Continuous fun p : TotalSpace (Fin (finrank ℝ E) → ℝ)
        ((⇑(ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ))) *ᵖ
          fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker) ↦
      TotalSpace.mk' G p.proj (((tangentComplexStructure hK hs ht).fiberEquiv p.proj).symm
        (verticalLift p.proj p.snd)) := by
  refine continuous_totalSpaceMk_fiberEquiv_symm G (g := TotalSpace.proj) ?_
  have hproj := Pullback.continuous_proj (Fin (finrank ℝ E) → ℝ)
    (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
    (⇑(ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)))
  have hV := (isEmbedding_totalSpace_subbundle (ℝ × E) (Fin (finrank ℝ E) → ℝ)
    fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker).continuous.comp
      (Pullback.continuous_lift (Fin (finrank ℝ E) → ℝ)
        (fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
        (⇑(ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ))))
  refine ((contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
    ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : UnitAddCircle → Type)
      (IB := 𝓘(ℝ)) (n := 0)).continuous.comp continuous_fst).comp hproj).prodMk hV)).congr
        fun p ↦ ?_
  exact (mk_verticalLift p.proj p.snd).symm

/-- The wedge `v ↦ ∂_s ∧ v` is continuous on total spaces. -/
private theorem continuous_verticalWedge (hG : finrank ℂ G = 2) :
    Continuous fun p : TotalSpace (Fin (finrank ℝ E) → ℝ)
        ((⇑(ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ))) *ᵖ
          fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker) ↦
      TotalSpace.mk' ℂ p.proj (verticalWedge hK hs ht G hG p.proj p.snd) := by
  refine DetBundle.continuous_totalSpaceMk_ιMulti (f := TotalSpace.proj)
    (Pullback.continuous_proj _ _ _) (s := fun i (p : TotalSpace (Fin (finrank ℝ E) → ℝ)
        ((⇑(ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ))) *ᵖ
          fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)) ↦
      update (fun _ ↦ circleVector p.proj)
      ((finCongr hG).symm 1) (((tangentComplexStructure hK hs ht).fiberEquiv p.proj).symm
        (verticalLift p.proj p.snd)) i) fun i ↦ ?_
  by_cases hi : i = (finCongr hG).symm 1
  · subst hi
    simpa only [update_self] using continuous_verticalLift (hK := hK) (hs := hs) (ht := ht) G
  · simp only [update_of_ne hi]
    exact (continuous_circleVector (hK := hK) (hs := hs) (ht := ht) G).comp
      (Pullback.continuous_proj _ _ _)

omit [FiniteDimensional ℂ G] [Fact (finrank ℝ (ℝ × (ℝ × E)) = 2 * finrank ℂ G)] in
/-- The wedge with `∂_s` is complex linear from `K_((s, t), x)` to the complex structure of the
determinant line. -/
private theorem verticalWedge_mfderivMkEquiv_apply (hG : finrank ℂ G = 2) (s t : ℝ) (y : M)
    (u : TangentSpace I y) :
    verticalWedge hK hs ht G hG ((s : UnitAddCircle), mk φ t y)
        (mfderivMkEquiv φ t y (K ((s, t), y) u)) =
      Complex.I • verticalWedge hK hs ht G hG ((s : UnitAddCircle), mk φ t y)
        (mfderivMkEquiv φ t y u) := by
  have hI : ∀ z,
      ((tangentComplexStructure hK hs ht).fiberEquiv ((s : UnitAddCircle), mk φ t y)).symm
        (suspensionAlmostComplexStructure φ hK hs ht ((s : UnitAddCircle), mk φ t y) z) =
        Complex.I • ((tangentComplexStructure hK hs ht).fiberEquiv
          ((s : UnitAddCircle), mk φ t y)).symm z := fun z ↦ by
    rw [ContinuousLinearEquiv.symm_apply_eq, Bundle.ContinuousComplexStructure.fiberEquiv_I_smul,
      ContinuousLinearEquiv.apply_symm_apply, tangentComplexStructure_apply]
  rw [verticalWedge_apply, verticalWedge_apply,
    ← suspensionAlmostComplexStructure_verticalLift (hK := hK) (hs := hs) (ht := ht), hI,
    AlternatingMap.map_update_smul, map_smul]

/-- The wedge `v ↦ ∂_s ∧ v` as a continuous real linear isomorphism of the vertical plane onto the
determinant line. -/
private def verticalWedgeEquiv (hG : finrank ℂ G = 2) (hE : finrank ℝ E = 2)
    (x : UnitAddCircle × SmoothMappingTorus φ) :
    (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2).ker ≃L[ℝ]
      DetBundle ℂ G (tangentComplexStructure hK hs ht).Fiber x :=
  haveI : FiniteDimensional ℝ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2).ker :=
    Module.finite_of_finrank_eq_succ (finrank_ker_mfderiv_proj hE x.2)
  haveI : FiniteDimensional ℂ (DetBundle ℂ G (tangentComplexStructure hK hs ht).Fiber x) :=
    Module.finite_of_finrank_eq_succ (DetBundle.finrank_eq_one ℂ G _ x)
  haveI : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional
  haveI : IsModuleTopology ℝ (DetBundle ℂ G (tangentComplexStructure hK hs ht).Fiber x) :=
    IsModuleTopology.restrictScalars ℝ ℂ _
  let e := LinearEquiv.ofBijective (verticalWedge hK hs ht G hG x)
    ⟨injective_verticalWedge G hG x,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [finrank_ker_mfderiv_proj hE, finrank_real_eq_two_mul_finrank_complex,
          DetBundle.finrank_eq_one])).1 (injective_verticalWedge G hG x)⟩
  -- The vertical plane is finite dimensional and the determinant line carries its module topology,
  -- so both directions are continuous.
  { e with
    continuous_toFun := LinearMap.continuous_of_finiteDimensional e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

private theorem verticalWedgeEquiv_apply (hG : finrank ℂ G = 2) (hE : finrank ℝ E = 2)
    (x : UnitAddCircle × SmoothMappingTorus φ)
    (v : (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) x.2).ker) :
    verticalWedgeEquiv (hK := hK) (hs := hs) (ht := ht) G hG hE x v =
      verticalWedge hK hs ht G hG x v :=
  rfl

omit [FiniteDimensional ℂ G] in
/-- The model fibre of the complex tangent bundle of `(ℝ / ℤ) × Y_φ` is a complex plane. -/
private theorem finrank_eq_two (hE : finrank ℝ E = 2) : finrank ℂ G = 2 := by
  have h := (Fact.out : finrank ℝ (ℝ × (ℝ × E)) = 2 * finrank ℂ G)
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hE] at h
  omega

/-- The composite of the fibre inclusion and the wedge with `∂_s` is complex linear from
`K_((s, t), y)` to multiplication by `i` on the determinant line. -/
private theorem isComplexLinearMap_verticalWedgeEquiv (hG : finrank ℂ G = 2)
    (hE : finrank ℝ E = 2) (s t : ℝ) (y : M) :
    IsComplexLinearMap (K ((s, t), y))
      (AlmostComplexStructure.ofComplexModule
        (DetBundle ℂ G (tangentComplexStructure hK hs ht).Fiber ((s : UnitAddCircle), mk φ t y)))
      ((mfderivMkEquiv φ t y).trans
        (verticalWedgeEquiv G hG hE ((s : UnitAddCircle), mk φ t y)).toLinearEquiv).toLinearMap :=
  (isComplexLinearMap_iff_apply _ _ _).2 fun u ↦ by
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, AlmostComplexStructure.ofComplexModule_apply]
    exact verticalWedge_mfderivMkEquiv_apply G hG s t y u

/-- **The first Chern class of a symplectic suspension.** For an orientation-preserving
diffeomorphism `φ` of a surface `M` and a periodic family `K` of almost complex structures on `TM`
satisfying the seam identity and inducing the orientation `o`, the first Chern class of the tangent
bundle of `X_φ = (ℝ / ℤ) × Y_φ` with the descended block structure `J` is the pullback along the
projection `X_φ → Y_φ` of the Euler class of the vertical bundle of `Y_φ`:
`c₁(T X_φ, J) = pr₂^* e(V)`. -/
theorem firstChernClass_suspensionAlmostComplexStructure {o : Manifold.Orientation I M (Fin 2)}
    (hφ : ∀ x, IsOrientationPreservingAt o o φ x) (hE : finrank ℝ E = 2)
    (hKo : ∀ p, (K p).orientation hE = o.orientationAt p.2) :
    letI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
    haveI := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
    firstChernClass G
        ((suspensionAlmostComplexStructure φ hK hs ht).toContMDiff
          ⊤).toContinuousComplexStructure.Fiber =
      TopCat.singularCohomologyMap (TopCat.ofHom
          (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ))) 2
        ((verticalOrientation hφ).eulerClass (by rw [finrank_fin_fun, hE])) := by
  let := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).fiberBundle
  have := (isContMDiffDistribution_ker_mfderiv_proj φ (m := ∞) (by simp)).vectorBundle
  have hG := finrank_eq_two (E := E) G hE
  let _ : VectorBundle ℝ ℂ (DetBundle ℂ G (tangentComplexStructure hK hs ht).Fiber) :=
    VectorBundle.restrictScalars ℝ ℂ ℂ _
  rw [firstChernClass_def, lineFirstChernClass_def, complexEulerClass_def,
    ← VectorBundleOrientation.eulerClass_pullback]
  have key := VectorBundleOrientation.eulerClass_eq_of_fiberwise (n := 1) (F := ℂ)
    (E := DetBundle ℂ G (tangentComplexStructure hK hs ht).Fiber)
    ((VectorBundleOrientation.complex ℂ
      (DetBundle ℂ G (tangentComplexStructure hK hs ht).Fiber)).reindex (finCongr (by simp)))
    (by simp) (F' := Fin (finrank ℝ E) → ℝ)
    (E' := (⇑(ContinuousMap.snd :
        C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ))) *ᵖ
      fun y : SmoothMappingTorus φ ↦ (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) y).ker)
    ((verticalOrientation hφ).pullback ContinuousMap.snd) (by rw [finrank_fin_fun, hE])
    (φ := verticalWedgeEquiv G hG hE) (continuous_verticalWedge G hG)
  refine (key fun x ↦ ?_).symm
  obtain ⟨⟨⟨s, t⟩, y⟩, hx⟩ := suspensionCover_surjective φ x
  rw [suspensionCover_apply] at hx
  subst hx
  have hV : verticalOrientation hφ (ContinuousMap.snd ((s : UnitAddCircle), mk φ t y)) =
      Orientation.map (Fin 2) (mfderivMkEquiv φ t y) ((K ((s, t), y)).orientation hE) := by
    rw [show (K ((s, t), y)).orientation hE = o.orientationAt y from hKo ((s, t), y)]
    exact verticalOrientation_mk hφ t y
  rw [VectorBundleOrientation.pullback_apply, VectorBundleOrientation.reindex_apply,
    VectorBundleOrientation.complex_apply, hV]
  refine (Orientation.map_trans (mfderivMkEquiv φ t y)
    (verticalWedgeEquiv G hG hE ((s : UnitAddCircle), mk φ t y)).toLinearEquiv _).symm.trans ?_
  have : FiniteDimensional ℂ
      (DetBundle ℂ G (tangentComplexStructure hK hs ht).Fiber ((s : UnitAddCircle), mk φ t y)) :=
    Module.finite_of_finrank_eq_succ (DetBundle.finrank_eq_one ℂ G _ _)
  refine (AlmostComplexStructure.map_orientation
    (isComplexLinearMap_verticalWedgeEquiv (hK := hK) (hs := hs) (ht := ht) G hG hE s t y)
    hE).trans ?_
  rw [AlmostComplexStructure.orientation_ofComplexModule, ← Orientation.reindex_trans]
  -- Both sides reindex the canonical orientation of the determinant line along casts of `Fin 2`.
  rfl

end Suspension

section EulerChar

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [LocallyCompactSpace M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
  {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace 𝓘(ℝ, E) p.2)}
  {hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      p.2 (K p).toLinearMap.toContinuousLinearMap)}
  {hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p}
  {ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace 𝓘(ℝ, E) p.2),
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.2 (K p v) =
      K (p.1 + (0, 1), φ.symm p.2) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm p.2 v)}
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (ℝ × (ℝ × E)) = 2 * finrank ℂ G)]

/-- **The first Chern number of a symplectic suspension on a fibre.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.firstChernClass_suspensionAlmostComplexStructure`, for a compact surface
`M` the first Chern class of `(T X_φ, J)` evaluates on the image of the fundamental class of `M`
under the fibre inclusion `x ↦ ([s], [t, x])` to the Euler characteristic of `M`, which is `2 - 2g`
for a surface of genus `g`. -/
theorem evalFundamentalClass_firstChernClass_suspensionAlmostComplexStructure [CompactSpace M]
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin 2)} (hφ : ∀ x, IsOrientationPreservingAt o o φ x)
    (hE : finrank ℝ E = 2) (hKo : ∀ p, (K p).orientation hE = o.orientationAt p.2) (s t : ℝ) :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ((o.toHomologicalOrientation hE).evalFundamentalClass hE (ModuleCat.of ℤ (ULift.{0} ℤ))
        ⟨fun x ↦ ((s : UnitAddCircle), mk φ t x),
          continuous_const.prodMk (contMDiff_mk φ t).continuous⟩
        (firstChernClass G ((suspensionAlmostComplexStructure φ hK hs ht).toContMDiff
          ⊤).toContinuousComplexStructure.Fiber)).down =
      eulerChar M := by
  rw [firstChernClass_suspensionAlmostComplexStructure G hφ hE hKo,
    ← HomologicalOrientation.evalFundamentalClass_comp]
  exact evalFundamentalClass_mk_eulerClass_verticalOrientation hφ hE t

end EulerChar

end TauCeti.SmoothMappingTorus
