/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative
public import TauCeti.Topology.FiberBundle.Associated.Principal

/-!
# Induced covariant derivatives along a morphism of principal bundles

Let `P` be a smooth principal `G`-bundle and `Q` a smooth principal `H`-bundle over the same base
`B`, and let `φ : P → Q` be a smooth fibrewise map that is equivariant along a homomorphism
`ρ : G →* H`, `φ (p · g) = φ p · ρ g`. This covers a reduction of `Q` to a subgroup and a lift of
`Q` along a covering homomorphism, such as a `Spinᶜ` structure over the frame bundle. If `G` acts
linearly on `F` through `ρ`, then `[p, v] ↦ [φ p, v]` identifies `P ×_G F` with `Q ×_H F`
(`TauCeti.AssociatedBundle.equivOfEquivariant`).

Connection forms `A` on `P` and `A'` on `Q` are *related by `φ`* when `φ^* A' = dρ ∘ A`, where `dρ`
is the differential of `ρ` at the identity. Related connection forms induce the same covariant
derivative under this identification:

`∇^{A'}_v (φ_* σ) = φ_* (∇^A_v σ)`

(`TauCeti.AssociatedBundle.covariantDerivative_equivOfEquivariant`). Near a point, write
`σ = [s, w]` along a local section `s` of `P`; then `φ_* σ = [φ ∘ s, w]`, the local potential of
`A'` along `φ ∘ s` is `dρ` of that of `A` along `s`, and `dρ ξ` acts on `F` as `ξ` does
(`MonoidHom.fundamentalLinearMap_groupLieAlgebraMap`). The local expression `d + ρ_*(A)` of the
induced connection (`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`) thus
gives the same coefficient in the frames `s` and `φ ∘ s`.

When `dρ` is a linear isomorphism `e`, as for a covering homomorphism, every connection form `A'`
on `Q` lifts to the connection form `e⁻¹ ∘ φ^* A'` on `P`
(`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`), and the two are related by
`φ`. So the covariant derivative induced by the lift agrees with the one induced by `A'`
(`TauCeti.AssociatedBundle.covariantDerivative_mapCoeff_symm_mpullback_equivOfEquivariant`). For
a `Spinᶜ` structure `P`, mapped to the fibre product `Q` of the orthonormal frame bundle and the
determinant circle bundle along the covering `Spinᶜ(n) → O(n) × U(1)`, this compares the
connection that a lifted `Spinᶜ` connection induces on `P ×_{Spinᶜ(n)} ℝⁿ` with the one that the
underlying pair of connections induces on `Q ×_{O(n) × U(1)} ℝⁿ`.

## Main results

* `TauCeti.AssociatedBundle.covariantDerivative_equivOfEquivariant`: related connection forms
  induce the same covariant derivative.
* `TauCeti.AssociatedBundle.covariantDerivative_mapCoeff_symm_mpullback_equivOfEquivariant`: the
  case of a connection form lifted along a homomorphism with invertible differential.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (mappings of connections) and Chapter III, §1 (covariant differentiation on
  associated bundles).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.8 and §11.10 (connections induced on associated bundles).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti.ManifoldTotalSpace TauCeti.PrincipalBundle
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

variable {B G H F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [ContMDiffFiberBundle ∞ H Q IB IH]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]
  [DistribMulAction H F] [SMulCommClass H ℝ F] [ContinuousSMul H F]
  [ContMDiffSMul IH 𝓘(ℝ, F) 1 H F]

/-- **Related connection forms induce the same covariant derivative.** Let `φ : P → Q` be a smooth
fibrewise map equivariant along `ρ : G →* H`, with `ρ` differentiable at the identity and `G`
acting on `F` through `ρ`, and let `A`, `A'` be connection forms on `P`, `Q` related by `φ`,
`φ^* A' = dρ ∘ A`. For a section `σ` of `P ×_G F` differentiable at `x`, its image
`φ_* σ = [φ p, v]` in `Q ×_H F` (`TauCeti.AssociatedBundle.equivOfEquivariant`) satisfies

`∇^{A'}_v (φ_* σ) = φ_* (∇^A_v σ)`. -/
theorem covariantDerivative_equivOfEquivariant (ρ : G →* H) (hρ : MDifferentiableAt IG IH ρ 1)
    (φ : ∀ b, P b → Q b) (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (ρ g) • φ b p)
    (hφs : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) φ))
    (hF : ∀ (g : G) (v : F), g • v = ρ g • v)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (hAA' : SmoothForm.mpullback _ hφs A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (ρ.groupLieAlgebraMap IG IH) A)
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative A' (fun y ↦ equivOfEquivariant ρ φ hφ hF y (σ y)) x v =
      equivOfEquivariant ρ φ hφ hF x (covariantDerivative A σ x v) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  -- Near `x`, `σ = [s, w]` with `s` the preferred section of `P` at `x`.
  set s : ∀ y, P y := fun y ↦ (trivializationAt G P x).symm y 1
  set w : B → F := fun y ↦ (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2
  have hs : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x := by
    rw [← preferredSection_def]
    exact mdifferentiableAt_preferredSection x
  have hw : MDifferentiableAt IB 𝓘(ℝ, F) w x := (mdifferentiableAt_section IB σ).1 hσ
  have hσs : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (w y) :=
    eventually_eq_mk_symm_one_trivializationAt_snd (mem_baseSet_trivializationAt G P x) σ
  -- The image of `σ` is `[s', w]` for the local section `s' = φ ∘ s` of `Q`.
  set s' : ∀ y, Q y := fun y ↦ φ y (s y)
  have hs's : (fun y ↦ ManifoldTotalSpace.homeomorph H Q ⟨y, s' y⟩) =
      fiberwiseMap φ ∘ fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩ :=
    funext fun y ↦ (fiberwiseMap_homeomorph φ ⟨y, s y⟩).symm
  have hφx : MDifferentiableAt (IB.prod IG) (IB.prod IH) (fiberwiseMap (F := G) (F' := H) φ)
      (ManifoldTotalSpace.homeomorph G P ⟨x, s x⟩) :=
    (hφs _).mdifferentiableAt (by simp)
  have hs' : MDifferentiableAt IB (IB.prod IH)
      (fun y ↦ ManifoldTotalSpace.homeomorph H Q ⟨y, s' y⟩) x := by
    rw [hs's]
    exact hφx.comp x hs
  have hφσ : ∀ᶠ y in 𝓝 x, equivOfEquivariant ρ φ hφ hF y (σ y) = mk H (s' y) (w y) := by
    filter_upwards [hσs] with y hy
    rw [hy, equivOfEquivariant_mk]
  -- The local potential of `A'` along `s' = φ ∘ s` is `dρ` of that of `A` along `s`.
  have hpot : mpullback (F := EH) IB (IB.prod IH)
      (fun y ↦ ManifoldTotalSpace.homeomorph H Q ⟨y, s' y⟩) A'.val x ![v] =
      ρ.groupLieAlgebraMap IG IH (mpullback (F := EG) IB (IB.prod IG)
        (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![v]) := by
    rw [hs's, mpullback_comp_at hs hφx, ← SmoothForm.coe_mpullback _ hφs, hAA']
    -- The coefficient map `dρ` commutes with the pullback along `s`.
    exact ((congrArg (fun α ↦ mpullback (F := EH) IB (IB.prod IG)
        (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) α x ![v])
        (SmoothForm.coe_mapCoeff (F := EG) (G := EH) (ρ.groupLieAlgebraMap IG IH) A)).trans
      (DFunLike.congr_fun (congrFun (TauCeti.mpullback_mapCoeff (F := EG) (G := EH)
        (ρ.groupLieAlgebraMap IG IH) _ A.val) x) ![v])).trans
      (RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ _ _)
  -- Both sides are the class of the same coefficient, in the frame `s'`.
  rw [covariantDerivative_apply_of_eventuallyEq_mk hA' hs' hw hφσ,
    covariantDerivative_apply_of_eventuallyEq_mk hA hs hw hσs, hpot, equivOfEquivariant_mk]
  -- `dρ ξ` acts on `F` as `ξ` does.
  exact congrArg (fun f ↦ mk H (s' x) (mvfderiv IB w x v + f))
    (LinearMap.congr_fun (ρ.fundamentalLinearMap_groupLieAlgebraMap hρ hF _) (w x))

/-- **Lifted connection forms induce the same covariant derivative.** Let `φ : P → Q` be a smooth
fibrewise map equivariant along `ρ : G →* H`, whose differential at the identity is a continuous
linear isomorphism `e`, as for a covering homomorphism, and let `G` act on `F` through `ρ`. For a
connection form `A'` on `Q`, its lift `e⁻¹ ∘ φ^* A'` to `P`
(`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`) induces on `P ×_G F` the
covariant derivative that `A'` induces on `Q ×_H F`: for a section `σ` differentiable at `x`,

`∇^{A'}_v (φ_* σ) = φ_* (∇^{e⁻¹ ∘ φ^* A'}_v σ)`. -/
theorem covariantDerivative_mapCoeff_symm_mpullback_equivOfEquivariant (ρ : G →* H)
    (hρ : MDifferentiableAt IG IH ρ 1) (e : EG ≃L[ℝ] EH)
    (he : (e : EG →L[ℝ] EH) = ρ.groupLieAlgebraMap IG IH)
    (φ : ∀ b, P b → Q b) (hφ : ∀ b (p : P b) (g : G), φ b (op g • p) = op (ρ g) • φ b p)
    (hφs : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) φ))
    (hF : ∀ (g : G) (v : F), g • v = ρ g • v)
    {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1} (hA' : IsConnectionForm A')
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative A' (fun y ↦ equivOfEquivariant ρ φ hφ hF y (σ y)) x v =
      equivOfEquivariant ρ φ hφ hF x (covariantDerivative
        (SmoothForm.mapCoeff (e.symm : EH →L[ℝ] EG) (SmoothForm.mpullback _ hφs A')) σ x v) := by
  have hφz (g : G) (z : ManifoldTotalSpace G P) :
      fiberwiseMap (F := G) (F' := H) φ (op g • z) = op (ρ g) • fiberwiseMap φ z := by
    obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective z
    simp only [ManifoldTotalSpace.smul_homeomorph, fiberwiseMap_homeomorph, hφ]
  refine covariantDerivative_equivOfEquivariant ρ hρ φ hφ hφs hF
    (hA'.mapCoeff_symm_mpullback ρ hφs hφz e he) hA' ?_ hσ v
  -- `dρ ∘ e⁻¹` is the identity, since `dρ = e`.
  rw [← he, SmoothForm.mapCoeff_mapCoeff, ContinuousLinearEquiv.coe_comp_coe_symm,
    SmoothForm.mapCoeff_id, LinearMap.id_apply]

end TauCeti.AssociatedBundle
