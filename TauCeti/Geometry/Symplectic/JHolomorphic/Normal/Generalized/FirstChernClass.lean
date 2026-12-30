/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ChernNumber
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.ComplexStructure
import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent.Projection
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.Projection.Complement
public import TauCeti.Topology.VectorBundle.Complex.Structure.Prod
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric

/-!
# The first Chern class of the generalized normal bundle

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold with a smooth almost complex structure `J`. Its generalized tangent bundle
`T_u ⊆ u*TN` (`TauCeti.generalizedTangentSpace`) is the `J`-invariant plane bundle which is `im du`
off the critical points of `u`, and its generalized normal bundle is the quotient
`N_u = u*TN ⧸ T_u` with the complex structure `J_N [v] = [J v]`
(`TauCeti.generalizedNormalComplexStructure`). This file shows that the restricted tangent bundle
splits as a sum of complex vector bundles,

`u^* (TN, J) ≃ (T_u, J) ⊕ (N_u, J_N)`,

critical points included, and derives the identity of first Chern classes
`c₁(T_u, J) + c₁(N_u, J_N) = u^* c₁(TN, J)` in `H²(S; ℤ)`
(`TauCeti.firstChernClass_add_firstChernClass_generalizedNormal_eq_singularCohomologyMap`). With
the Euler number `e(T_u)[S] = χ(S) + Z(du)` of the generalized tangent bundle
(`TauCeti.evalFundamentalClass_eulerClass_generalizedTangentOrientation`), where `Z(du)` is the
total order of the critical points of `u`, this is the adjunction identity of a curve with critical
points on a compact surface:

`⟨c₁(TN, J), u_*[S]⟩ = χ(S) + Z(du) + ⟨c₁(N_u, J_N), [S]⟩`

(`TauCeti.evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_`
`generalizedNormal`).
The first Chern number of `N_u` is therefore `⟨c₁(TN, J), u_*[S]⟩ - χ(S) - Z(du)`. By the
Riemann–Roch formula, which is not used here, it gives the index
`(m - 1) χ(S) + 2 c₁(N_u)[S] = D(u) - 2 Z(du)` of the normal Cauchy–Riemann operator of a curve
with critical points in a manifold of dimension `2m`, the dimension count by which simple curves
with critical points are exceptional for a generic `J`. For an embedding,
`Z(du) = 0` and `N_u` is the normal bundle, as in
`TauCeti.SmoothEmbedding.evalFundamentalClass_firstChernClass_eq_eulerChar_add_normal`.

**The complex line bundle `T_u`.** Since `J` preserves `T_u`, its restrictions form a continuous
complex structure on the subbundle `T_u` (`TauCeti.generalizedTangentComplexStructure`), whose
complex orientation is the orientation of `T_u` in which `e(T_u)[S]` is computed
(`TauCeti.orientation_generalizedTangentComplexStructure`), so `c₁(T_u, J)[S] = e(T_u)[S]`
(`TauCeti.evalFundamentalClass_firstChernClass_generalizedTangentComplexStructure`).

**The splitting.** Choose a metric on `TN` for which `J` is orthogonal
(`TauCeti.SmoothAlmostComplexStructure.exists_contMDiffRiemannianMetric_compatible`). The orthogonal
complement of `T_u(x)` is a complement of `T_u(x)` in `T_{u x} N`, so

`(a, [v]) ↦ a + v^⊥`,

with `v^⊥` the orthogonal projection of `v` onto `T_u(x)ᗮ`, is a linear isomorphism
`T_u(x) × N_u(x) ≃ T_{u x} N` (`TauCeti.generalizedTangentProdNormalEquiv`,
`TauCeti.generalizedTangentProdNormalEquiv_apply_mk`), the case `K = T_u(x)` of
`Submodule.prodQuotientEquivOfOrthogonal`. It is complex linear
(`TauCeti.generalizedTangentProdNormalEquiv_apply_commute`): `J` is orthogonal and squares
to `-1`, so it preserves `T_u(x)ᗮ` along with `T_u(x)`
(`Submodule.orthogonal_mem_invtSubmodule_of_inner_map_map`), and the orthogonal projection onto
`T_u(x)ᗮ` commutes with it (`Submodule.isReducing_iff_commute_starProjection`). It is continuous on
total spaces (`TauCeti.continuous_generalizedTangentProdNormalEquiv`): the orthogonal projection
onto `T_u(y)ᗮ` is a continuous endomorphism field along `u`
(`TauCeti.contMDiffAt_starProjection_orthogonal_generalizedTangentSpace`), and a class of `N_u` is
locally the class of a smooth lift. By the naturality of the first Chern class under complex linear
bundle maps and the Whitney sum formula (`TauCeti.firstChernClass_prod_eq_add`), the identity of
first Chern classes follows.

The statements and proofs of the first Chern class identities follow those of the embedded case,
`TauCeti.SmoothEmbedding.firstChernClass_prod_normal_eq_singularCohomologyMap` and
`TauCeti.SmoothEmbedding.firstChernClass_add_firstChernClass_normal_eq_singularCohomologyMap`, with
the generalized tangent bundle `T_u` in place of the tangent bundle of the embedded surface.

## Main definitions

* `TauCeti.generalizedTangentProdNormalEquiv`: the splitting `T_u(x) × N_u(x) ≃ T_{u x} N` given
  by a metric on `TN`.

## Main results

* `TauCeti.mfderiv_apply_add_generalizedTangentProdNormalEquiv_eq_zero_iff`: at a regular point,
  the image of a tangent vector and the orthogonal representative of a normal class add up to zero
  only when both vanish.
* `TauCeti.generalizedTangentProdNormalEquiv_apply_commute`: the splitting is complex
  linear for a metric for which `J` is orthogonal.
* `TauCeti.contMDiff_generalizedTangentProdNormalEquiv_zero`: the orthogonal representative `v^⊥`
  depends smoothly on the class `[v]`, for a smooth metric.
* `TauCeti.continuous_generalizedTangentProdNormalEquiv`: the splitting is continuous on total
  spaces.
* `TauCeti.firstChernClass_prod_generalizedNormal_eq_singularCohomologyMap`:
  `c₁((T_u, J) ⊕ (N_u, J_N)) = u^* c₁(TN, J)`.
* `TauCeti.firstChernClass_add_firstChernClass_generalizedNormal_eq_singularCohomologyMap`:
  `c₁(T_u, J) + c₁(N_u, J_N) = u^* c₁(TN, J)`.
* `TauCeti.evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_`
  `generalizedNormal`:
  `⟨c₁(TN, J), u_*[S]⟩ = χ(S) + Z(du) + ⟨c₁(N_u, J_N), [S]⟩`.
* `TauCeti.evalFundamentalClass_firstChernClass_generalizedNormal_eq_curveChernNumber_sub_`
  `eulerChar`:
  `⟨c₁(N_u, J_N), [S]⟩ = c₁(u) - χ(S)` for an immersed curve `u`.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), Section 3.3 (the generalized normal bundle and its first
  Chern number `c₁(N_u) = c₁(u^*TN) - χ(S) - Z(du)`).
* S. Ivashkovich and V. Shevchishin, *Structure of the moduli space in a neighborhood of a cusp
  curve and meromorphic hulls*, Invent. Math. 136 (1999), Section 1.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (naturality and the Whitney sum formula for Chern classes).
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

section Splitting

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

/-! ### The orthogonal splitting `u*TN ≃ T_u ⊕ N_u` -/

section Metric

variable [RiemannianBundle (fun y : N ↦ TangentSpace I y)]

/-- The fibrewise splitting `T_u(x) × N_u(x) ≃ T_{u x} N`, `(a, [v]) ↦ a + v^⊥`, as a continuous
linear isomorphism, for the fibre topologies of the generalized tangent and normal bundles. -/
def generalizedTangentProdNormalEquiv (x : S) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    (generalizedTangentSubbundle I u x ×
        (((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)) ≃L[ℝ]
      TangentSpace I (u x) :=
  letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
  letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
  haveI : FiniteDimensional ℝ (((u : S → N) *ᵖ (TangentSpace I)) x) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  -- The fibres of `N_u` are Hausdorff, being homeomorphic to the model fibre.
  haveI : T2Space (((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) :=
    (VectorBundle.continuousLinearEquivAt ℝ (Fin (finrank ℝ E - 2) → ℝ)
      (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)
        x).toHomeomorph.isEmbedding.t2Space
  -- Form the splitting in `TangentSpace I (u x)` first, then read its domain in the fibres of the
  -- generalized tangent and normal bundles, which are the same types by definition.
  let e := (generalizedTangentSpace I u x :
    Submodule ℝ (TangentSpace I (u x))).prodQuotientEquivOfOrthogonal
  (e :
    (generalizedTangentSubbundle I u x ×
        (((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)) ≃ₗ[ℝ]
      TangentSpace I (u x)).toContinuousLinearEquiv

/-- The continuous splitting sends `(a, [v])` to `a + v^⊥`. -/
@[simp]
theorem generalizedTangentProdNormalEquiv_apply_mk (x : S)
    (a : generalizedTangentSubbundle I u x) (v : TangentSpace I (u x)) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    generalizedTangentProdNormalEquiv hJu hne x
        (a, Submodule.Quotient.mk (p := generalizedTangentSpace I u x) v) =
      (generalizedTangentSpace I u x : Submodule ℝ (TangentSpace I (u x))).subtype a +
        (generalizedTangentSpace I u x : Submodule ℝ (TangentSpace I (u x)))ᗮ.starProjection v :=
  Submodule.prodQuotientEquivOfOrthogonal_apply_mk
    (generalizedTangentSpace I u x : Submodule ℝ (TangentSpace I (u x))) a v

/-- **Tangent and normal vectors are independent at a regular point**: the sum of the image of a
tangent vector `a` under the differential of the curve and of the orthogonal representative of a
normal class `ν` vanishes only for `a = 0` and `ν = 0`. -/
theorem mfderiv_apply_add_generalizedTangentProdNormalEquiv_eq_zero_iff {x : S}
    (hx : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) {a : TangentSpace 𝓘(ℝ, ℂ) x}
    {ν : ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x} :
    (mfderiv 𝓘(ℝ, ℂ) I u x a + generalizedTangentProdNormalEquiv hJu hne x (0, ν) :
      TangentSpace I (u x)) = 0 ↔ a = 0 ∧ ν = 0 := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  constructor
  swap
  · rintro ⟨rfl, rfl⟩
    rw [Prod.mk_zero_zero, map_zero, map_zero, add_zero]
  intro h
  have hx0 : mfderiv 𝓘(ℝ, ℂ) I u x ≠ 0 := fun h0 ↦ one_ne_zero (α := ℂ)
    (hx ((congr($h0 (1 : ℂ))).trans (congr($h0 (0 : ℂ))).symm))
  -- `du a` lies in `T_u(x)`, so the sum is the image of `(du a, ν)` by the splitting.
  let b : generalizedTangentSubbundle I u x := ⟨mfderiv 𝓘(ℝ, ℂ) I u x a,
    (generalizedTangentSpace_eq_range_mfderiv ((u.contMDiff x).of_le (by simp)) hx0).ge ⟨a, rfl⟩⟩
  have hb := generalizedTangentProdNormalEquiv_apply_mk hJu hne x b 0
  rw [Submodule.Quotient.mk_zero, map_zero, add_zero] at hb
  have hs := map_add (generalizedTangentProdNormalEquiv hJu hne x) (b, 0) (0, ν)
  rw [Prod.mk_add_mk, add_zero, zero_add, hb] at hs
  obtain ⟨hb0, hν⟩ := Prod.mk.inj
    ((map_eq_zero_iff _ (generalizedTangentProdNormalEquiv hJu hne x).injective).1 (hs.trans h))
  exact ⟨(map_eq_zero_iff _ hx).1 (congrArg Subtype.val hb0), hν⟩

/-- **The splitting is complex linear** when `J` is orthogonal: it intertwines the complex
structures of `T_u` and `N_u` with `J (u x)`. -/
theorem generalizedTangentProdNormalEquiv_apply_commute (x : S)
    (hJg : ∀ v w : TangentSpace I (u x),
      inner ℝ (J.toEndomorphism (u x) v) (J.toEndomorphism (u x) w) = inner ℝ v w)
    (a : generalizedTangentSubbundle I u x)
    (ν : ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    generalizedTangentProdNormalEquiv hJu hne x
        (generalizedTangentComplexStructure hJu hne x a,
          generalizedNormalComplexStructure hJu hne x ν) =
      J.toEndomorphism (u x) (generalizedTangentProdNormalEquiv hJu hne x (a, ν)) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (generalizedTangentSpace I u x) ν
  have hJJ (w : TangentSpace I (u x)) : J.toEndomorphism (u x) (J.toEndomorphism (u x) w) = -w :=
    congrArg (fun L : TangentSpace I (u x) →L[ℝ] TangentSpace I (u x) ↦ L w) (J.square_neg (u x))
  set K : Submodule ℝ (TangentSpace I (u x)) := generalizedTangentSpace I u x
  set A : Module.End ℝ (TangentSpace I (u x)) := (J.toEndomorphism (u x)).toLinearMap
  have hK : K ∈ A.invtSubmodule := (Module.End.mem_invtSubmodule A).2 fun w hw ↦
    toEndomorphism_apply_mem_generalizedTangentSpace u.contMDiff hJu hne hw
  -- `A` is orthogonal with `A ∘ A = -1`, so it also preserves `Kᗮ`, which therefore reduces `A`.
  have hred : Kᗮ.IsReducing A := (Kᗮ.isReducing_iff A).2
    ⟨Submodule.orthogonal_mem_invtSubmodule_of_inner_map_map hJg hJJ hK,
      by rwa [K.orthogonal_orthogonal]⟩
  -- So the orthogonal projection onto `Kᗮ` commutes with `A`.
  have hP : Kᗮ.starProjection (A v) = A (Kᗮ.starProjection v) := by
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe] using
      congr($(((Kᗮ.isReducing_iff_commute_starProjection A).1 hred).eq) v)
  -- `erw`: the classes are formed in the quotient of the pullback fibre at `x`, and the formula of
  -- the splitting reads them in `TangentSpace I (u x)`, which is that fibre by definition.
  erw [generalizedNormalComplexStructure_mk, generalizedTangentProdNormalEquiv_apply_mk,
    generalizedTangentProdNormalEquiv_apply_mk]
  rw [map_add]
  exact congrArg₂ (· + ·) (coe_generalizedTangentComplexStructure_apply hJu hne x a) hP

include hJu hne in
/-- **The orthogonal representatives of normal classes are smooth.** For a `C^n` metric on `TN`,
the orthogonal representatives of the classes of the generalized normal bundle depend `C^n` on the
class: `[v] ↦ v^⊥` is `C^n` from the total space of `N_u` to `TN`, over `u`. -/
theorem contMDiff_generalizedTangentProdNormalEquiv_zero {n : ℕ∞ω}
    [IsContMDiffRiemannianBundle I n E (fun y : N ↦ TangentSpace I y)] (hn : n ≤ ∞) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) (I.prod 𝓘(ℝ, E)) n
      fun q : TotalSpace (Fin (finrank ℝ E - 2) → ℝ)
        (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) ↦
      TotalSpace.mk' E (u q.proj)
        (generalizedTangentProdNormalEquiv hJu hne q.proj (0, q.snd)) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  intro q₀
  -- Near `q₀`, every class is the class of a lift `σ q`, smooth in `q`.
  obtain ⟨σ, hσ, hσq⟩ := (contMDiffAt_totalSpace_generalizedNormalPrebundle_iff_exists_mk_eq
    hJu hne (f := id) (q := q₀)).1 contMDiffAt_id
  obtain ⟨hproj, hσu⟩ := (Bundle.Pullback.contMDiffAt_iff u (u.contMDiff _)).1 hσ
  -- `Pullback.lift u` reads a vector of the pullback fibre over `q` as a vector over `u q`.
  have hσu' : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E (u q.proj) (σ q)) q₀ := hσu
  have hP := (contMDiffAt_starProjection_orthogonal_generalizedTangentSpace (n := n) hJu hne
    hn q₀.proj).comp q₀ (hproj.of_le hn)
  -- The representative of the class of `σ q` is the orthogonal projection of `σ q`.
  refine (hP.clm_bundle_apply (hσu'.of_le hn)).congr_of_eventuallyEq ?_
  filter_upwards [hσq] with q hq
  apply congrArg (TotalSpace.mk' E (u q.proj))
  set K : Submodule ℝ (TangentSpace I (u q.proj)) := generalizedTangentSpace I u q.proj
  calc generalizedTangentProdNormalEquiv hJu hne q.proj (0, q.snd)
      _ = generalizedTangentProdNormalEquiv hJu hne q.proj (0, Submodule.Quotient.mk (σ q)) :=
          congrArg (fun ν ↦ generalizedTangentProdNormalEquiv hJu hne q.proj (0, ν)) hq.symm
      _ = K.subtype 0 + Kᗮ.starProjection (σ q) :=
          generalizedTangentProdNormalEquiv_apply_mk hJu hne q.proj 0 (σ q)
      _ = Kᗮ.starProjection (σ q) := by rw [map_zero, zero_add]

section Continuity

variable [IsContMDiffRiemannianBundle I 0 E (fun y : N ↦ TangentSpace I y)]

include hJu hne in
/-- **The splitting `T_u ⊕ N_u ≃ u*TN` is continuous on total spaces**, over `u`, for a continuous
metric on `TN`. -/
theorem continuous_generalizedTangentProdNormalEquiv :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    Continuous fun p : TotalSpace ((Fin 2 → ℝ) × (Fin (finrank ℝ E - 2) → ℝ))
        ((fun x ↦ generalizedTangentSubbundle I u x) ×ᵇ
          (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)) ↦
      TotalSpace.mk' E (u p.proj) (generalizedTangentProdNormalEquiv hJu hne p.proj p.snd) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  have hd := (FiberBundle.Prod.isInducing_diag (Fin 2 → ℝ)
    (fun x ↦ generalizedTangentSubbundle I u x) (Fin (finrank ℝ E - 2) → ℝ)
    (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)).continuous
  -- The `T_u`-component, read in `TN` over `u`.
  have h₁ : Continuous fun p : TotalSpace ((Fin 2 → ℝ) × (Fin (finrank ℝ E - 2) → ℝ))
      ((fun x ↦ generalizedTangentSubbundle I u x) ×ᵇ
        (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)) ↦
      TotalSpace.mk' E (u p.proj)
        ((generalizedTangentSpace I u p.proj : Submodule ℝ (TangentSpace I (u p.proj))).subtype
          p.snd.1) :=
    (Pullback.continuous_lift E (TangentSpace I) u).comp
      ((isEmbedding_totalSpace_subbundle E (Fin 2 → ℝ) (generalizedTangentSubbundle I u)
        ).continuous.comp (continuous_fst.comp hd))
  have h₂ := (contMDiff_generalizedTangentProdNormalEquiv_zero (n := 0) hJu hne
    (by simp)).continuous.comp (continuous_snd.comp hd)
  refine (h₁.add_totalSpace ℝ h₂).congr fun p ↦ ?_
  apply congrArg (TotalSpace.mk' E (u p.proj))
  -- `e (a, ν) = e (a, 0) + e (0, ν)` and `e (a, 0) = a`.
  have h := map_add (generalizedTangentProdNormalEquiv hJu hne p.proj) (p.snd.1, 0) (0, p.snd.2)
  have ha := generalizedTangentProdNormalEquiv_apply_mk hJu hne p.proj p.snd.1 0
  rw [Submodule.Quotient.mk_zero, map_zero, add_zero] at ha
  have hp : ((p.snd.1, 0) + (0, p.snd.2) : generalizedTangentSubbundle I u p.proj ×
      (((u : S → N) *ᵖ (TangentSpace I)) p.proj ⧸ generalizedTangentSpace I u p.proj)) = p.snd :=
    Prod.ext (add_zero _) (zero_add _)
  rw [hp] at h
  rw [h, ← ha]
  -- The second summand is that of `h₂` at `p`, written through the composite of `Prod.snd` with the
  -- diagonal of the fibre product; `rfl` evaluates the composite and its projections.
  rfl

end Continuity

end Metric

end Splitting

/-! ### First Chern classes -/

section FirstChernClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
  (G₁ : Type) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ G₁)]
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]

/-- **The first Chern class of `T_u ⊕ N_u`.** For a nonconstant smooth pseudoholomorphic curve
`u : S → N` on a connected Riemann surface, into a Hausdorff σ-compact almost complex manifold,
the restricted tangent bundle splits as `u^* (TN, J) ≃ (T_u, J) ⊕ (N_u, J_N)`, so
`c₁((T_u, J) ⊕ (N_u, J_N)) = u^* c₁(TN, J)` in `H²(S; ℤ)`, for any complex model fibres. -/
theorem firstChernClass_prod_generalizedNormal_eq_singularCohomologyMap :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    firstChernClass (G₁ × G) ((generalizedTangentComplexStructure hJu hne).Fiber ×ᵇ
        (generalizedNormalComplexStructure hJu hne).Fiber) =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨u, u.contMDiff.continuous⟩) 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  -- An auxiliary metric on `TN` for which `J` is orthogonal gives the complex splitting.
  obtain ⟨g, hg⟩ := J.exists_contMDiffRiemannianMetric_compatible (n := 0)
  let : RiemannianBundle (fun y : N ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have := instIsContMDiffRiemannianBundle g
  exact firstChernClass_eq_singularCohomologyMap_of_fiberwise
    ((generalizedTangentComplexStructure hJu hne).continuous_prodFiberEquivOfIntertwines
      (generalizedNormalComplexStructure hJu hne) (J.toContMDiff ⊤).toContinuousComplexStructure
      (generalizedTangentProdNormalEquiv hJu hne)
      (fun x a ν ↦ (generalizedTangentProdNormalEquiv_apply_commute hJu hne x (hg (u x))
        a ν).trans (by rw [toContMDiff_toContinuousComplexStructure_apply]))
      G₁ G G' (continuous_generalizedTangentProdNormalEquiv hJu hne))

/-- **Tangent and normal first Chern classes of a pseudoholomorphic curve with critical points.**
For a nonconstant smooth pseudoholomorphic curve `u : S → N` on a connected Riemann surface, into a
Hausdorff σ-compact almost complex manifold, `c₁(T_u, J) + c₁(N_u, J_N) = u^* c₁(TN, J)` in
`H²(S; ℤ)`. -/
theorem firstChernClass_add_firstChernClass_generalizedNormal_eq_singularCohomologyMap :
    letI := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
    letI := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    firstChernClass G₁ (generalizedTangentComplexStructure hJu hne).Fiber +
        firstChernClass G (generalizedNormalComplexStructure hJu hne).Fiber =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨u, u.contMDiff.continuous⟩) 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber) := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  rw [← firstChernClass_prod_generalizedNormal_eq_singularCohomologyMap hJu hne G₁ G G',
    firstChernClass_prod_eq_add]

variable [T2Space S] [CompactSpace S]

/-- **The adjunction identity of a pseudoholomorphic curve with critical points.** For a
nonconstant smooth pseudoholomorphic curve `u : S → N` on a compact connected Riemann surface, into
a Hausdorff σ-compact almost complex manifold, the first Chern class of `(TN, J)` evaluates on
`u_*[S]` to the Euler characteristic of `S`, plus the total order `Z(du)` of the critical points of
`u`, plus the first Chern number of the generalized normal bundle:
`⟨c₁(TN, J), u_*[S]⟩ = χ(S) + Z(du) + ⟨c₁(N_u, J_N), [S]⟩`. -/
theorem
evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_generalizedNormal
    :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨u, u.contMDiff.continuous⟩
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down =
      eulerChar S + totalCriticalPointOrder I u +
        ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
          (firstChernClass G (generalizedNormalComplexStructure hJu hne).Fiber)).down := by
  let := subbundleTopology E (F' := Fin 2 → ℝ) (generalizedTangentSubbundle I u)
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).vectorBundle
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  -- `T_u` is a complex line bundle, read here with model fibre `ℂ`.
  have : Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp⟩
  rw [← HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap,
    ← firstChernClass_add_firstChernClass_generalizedNormal_eq_singularCohomologyMap hJu hne ℂ G G',
    map_add, ULift.add_down,
    evalFundamentalClass_firstChernClass_generalizedTangentComplexStructure hJu hne ℂ]

/-- **The normal degree of an immersed curve.** For a nonconstant immersed closed pseudoholomorphic
curve `u : S → N` in a Hausdorff `σ`-compact manifold, the first Chern number of the generalized
normal bundle is `c₁(N_u)[S] = c₁(u) - χ(S)`. -/
theorem evalFundamentalClass_firstChernClass_generalizedNormal_eq_curveChernNumber_sub_eulerChar
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass G (generalizedNormalComplexStructure hJu hne).Fiber)).down =
      curveChernNumber G' J u - eulerChar S := by
  rw [curveChernNumber_def,
evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_generalizedNormal
      hJu hne G G',
    (totalCriticalPointOrder_eq_zero_iff u.contMDiff hJu hne).2 himm, Nat.cast_zero, add_zero,
    add_sub_cancel_left]

end FirstChernClass

end TauCeti
