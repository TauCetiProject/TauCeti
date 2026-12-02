/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative

/-!
# Gauge covariance of induced covariant derivatives

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`, and let `G` act smoothly
and linearly on a finite-dimensional real vector space `F`. The gauge group of `P`
(`TauCeti.PrincipalBundle.gaugeGroup`) acts on connection forms on the left by
`u · A = (Φ_{u⁻¹})^* A`, the pullback along the automorphism `Φ_{u⁻¹} : x ↦ x · u(x)⁻¹`
(`TauCeti.PrincipalBundle.gaugeMap`), and on the sections of the associated vector bundle
`P ×_G F` by `(u • σ)(b) = u • σ(b)`, with `u • [p, v] = [p, u(p) • v]`
(`TauCeti.AssociatedBundle.gaugeGroup_smul_mk`). This file proves that the covariant derivative
induced by `A` (`TauCeti.AssociatedBundle.covariantDerivative`) is covariant for these actions:

`∇^{u · A} (u • σ) = u • ∇^A σ`

(`TauCeti.AssociatedBundle.covariantDerivative_gaugeGroup_smul`). For the circle group acting on a
line by the standard character this is `∇_{A - u⁻¹ du}(u σ) = u ∇_A σ`.

**Proof.** Near a point `x`, write `σ = [s, f]` for a local section `s` of `P` and a function
`f : B → F`, both differentiable at `x`. Then `u • σ = [s, u(s) • f] = [s', f]` for the local
section `s' = Φ_u ∘ s` of `P`, since `[s · g, f] = [s, g • f]`. The local expression of the induced
connection (`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`) along `s'`
involves the local potential `s'^* (Φ_{u⁻¹})^* A = (Φ_{u⁻¹} ∘ Φ_u ∘ s)^* A = s^* A`, because
`Φ_{u⁻¹} ∘ Φ_u = Φ_1` is the identity (`TauCeti.PrincipalBundle.gaugeMap_comp_gaugeMap`). So

`∇^{u · A}(u • σ) = [s', df + (s^* A)_F f] = [s, u(s) • (df + (s^* A)_F f)] = u • ∇^A σ`.

No formula for `Φ_u^* A` in terms of the Maurer–Cartan form is needed: the gauge transformation is
absorbed into the change of local section. The same frame shows that the action preserves sections
differentiable at a point (`TauCeti.AssociatedBundle.mdifferentiableAt_gaugeGroup_smul`).

## Main results

* `TauCeti.AssociatedBundle.covariantDerivative_gaugeGroup_smul`: `∇^{u · A}(u • σ) = u • ∇^A σ`.
* `TauCeti.AssociatedBundle.mdifferentiableAt_gaugeGroup_smul`: the gauge action preserves
  differentiability of sections at a point.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.14 and §11.10 (gauge transformations and induced connections).
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equations (1.8)
  and (1.18)–(1.19).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

variable {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] in
/-- A section differentiable at `x` is, near `x`, the class `[s, f]` of the preferred local section
`s` of `P` at `x` and of its coordinate `f` in the preferred chart, both differentiable at `x`. -/
private theorem exists_eventuallyEq_mk {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x) :
    ∃ (s : ∀ y, P y) (f : B → F),
      MDifferentiableAt IB (IB.prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x ∧
        MDifferentiableAt IB 𝓘(ℝ, F) f x ∧ ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (f y) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have := contMDiffVectorBundle (𝕜 := ℝ) (n := 1) (G := G) (F := F) (P := P) (IB := IB) IG
  have hx := mem_baseSet_trivializationAt G P x
  have hxe : x ∈ (trivializationAt F (AssociatedBundle G P F) x).baseSet := by
    rwa [baseSet_trivializationAt]
  have hs := PrincipalBundle.mdifferentiableAt_preferredSection (IB := IB) (IG := IG) (G := G)
    (P := P) x
  rw [PrincipalBundle.preferredSection_def] at hs
  refine ⟨fun y ↦ (trivializationAt G P x).symm y 1,
    fun y ↦ (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2, hs,
    ((trivializationAt F (AssociatedBundle G P F) x).mdifferentiableAt_section_iff IB σ hxe).mp hσ,
    ?_⟩
  filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds hx] with y hy
  exact (mk_symm_one_trivializationAt_snd hy (σ y)).symm

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [SMulCommClass G ℝ F] [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F] in
/-- **Gauge transformations as changes of local section.** If `σ = [s, f]` near `x`, then
`u • σ = [s', f]` near `x`, where `s' = Φ_u ∘ s` is the local section `y ↦ s(y) · u(s(y))`. -/
private theorem eventuallyEq_gaugeGroup_smul_mk (u : PrincipalBundle.gaugeGroup G P IB IG)
    {σ : ∀ y, AssociatedBundle G P F y} {s : ∀ y, P y} {f : B → F} {x : B}
    (hσ : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (f y)) :
    ∀ᶠ y in 𝓝 x, (u • σ) y = mk G
      (op ((u : ManifoldTotalSpace G P → G) (ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩)) • s y)
      (f y) := by
  filter_upwards [hσ] with y hy
  rw [Pi.smul_apply, hy, gaugeGroup_smul_mk, mk_smul]

omit [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [PrincipalBundle G P] in
/-- The local section `Φ_u ∘ s` of `P`, read in the charted total space. -/
private theorem homeomorph_op_smul_eq_gaugeMap (u : ManifoldTotalSpace G P → G) (s : ∀ y, P y) :
    (fun y ↦ ManifoldTotalSpace.homeomorph G P
        ⟨y, op (u (ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩)) • s y⟩) =
      PrincipalBundle.gaugeMap u ∘ fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩ := by
  funext y
  rw [comp_apply, PrincipalBundle.gaugeMap_apply, ManifoldTotalSpace.smul_homeomorph]

omit [IsManifold IB ∞ B] in
/-- **The gauge action preserves differentiable sections.** If a section `σ` of `P ×_G F` is
differentiable at `x`, so is `u • σ`, for every gauge function `u`. -/
theorem mdifferentiableAt_gaugeGroup_smul (u : PrincipalBundle.gaugeGroup G P IB IG)
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x) :
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y ((u • σ) y)) x := by
  have := contMDiffVectorBundle (𝕜 := ℝ) (n := 1) (G := G) (F := F) (P := P) (IB := IB) IG
  obtain ⟨s, f, hs, hf, hσs⟩ := exists_eventuallyEq_mk (IG := IG) hσ
  have hx := mem_baseSet_trivializationAt G P x
  have hxe : x ∈ (trivializationAt F (AssociatedBundle G P F) x).baseSet := by
    rwa [baseSet_trivializationAt]
  -- The moved local section `s' = Φ_u ∘ s` is differentiable at `x`.
  have hs' : MDifferentiableAt IB (IB.prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P
      ⟨y, op ((u : ManifoldTotalSpace G P → G)
        (ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩)) • s y⟩) x := by
    rw [homeomorph_op_smul_eq_gaugeMap]
    exact ((PrincipalBundle.contMDiff_gaugeMap
      (PrincipalBundle.contMDiff_of_mem_gaugeGroup u.property)).mdifferentiableAt
        (by simp)).comp x hs
  -- In the preferred chart at `x`, the coordinate of `[s', f]` is `g' • f`, with `g'` the
  -- coordinate of `s'` in the preferred trivialization of `P` at `x`.
  have hact : MDifferentiableAt (IG.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) (fun p : G × F ↦ p.1 • p.2)
      ((trivializationAt G P x ⟨x, op ((u : ManifoldTotalSpace G P → G)
        (ManifoldTotalSpace.homeomorph G P ⟨x, s x⟩)) • s x⟩).2, f x) :=
    (ContMDiffSMul.contMDiff_smul (I := IG) (I' := 𝓘(ℝ, F)) (n := 1)).mdifferentiableAt
      one_ne_zero
  have hcoord := hact.comp x
    ((ManifoldTotalSpace.mdifferentiableAt_trivializationAt_snd hs').prodMk hf)
  refine ((trivializationAt F (AssociatedBundle G P F) x).mdifferentiableAt_section_iff IB
    (u • σ) hxe).mpr (hcoord.congr_of_eventuallyEq ?_)
  filter_upwards [eventuallyEq_gaugeGroup_smul_mk u hσs,
    (trivializationAt G P x).open_baseSet.mem_nhds hx] with y hy hyx
  rw [hy, trivializationAt_mk_snd hyx]
  rfl

/-- **Gauge covariance of the induced covariant derivative.** Let `A` be a connection form and
`u` a gauge function, acting on `A` on the left by `u · A = (Φ_{u⁻¹})^* A`. For a section `σ` of
`P ×_G F` differentiable at `x`,

`∇^{u · A}_v (u • σ) = u • ∇^A_v σ`:

the covariant derivative induced by the transformed connection, applied to the transformed section,
is the transformed covariant derivative. -/
theorem covariantDerivative_gaugeGroup_smul
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) (u : PrincipalBundle.gaugeGroup G P IB IG)
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative
        (SmoothForm.mpullback (PrincipalBundle.gaugeMap (↑u⁻¹ : ManifoldTotalSpace G P → G))
          (PrincipalBundle.contMDiff_gaugeMap
            (PrincipalBundle.contMDiff_of_mem_gaugeGroup u⁻¹.property)) A)
        (u • σ) x v =
      u • covariantDerivative A σ x v := by
  obtain ⟨s, f, hs, hf, hσs⟩ := exists_eventuallyEq_mk (IG := IG) hσ
  set U : ManifoldTotalSpace G P → G := ↑u
  have hΦ := PrincipalBundle.contMDiff_gaugeMap
    (PrincipalBundle.contMDiff_of_mem_gaugeGroup u.property)
  have hΦinv := PrincipalBundle.contMDiff_gaugeMap
    (PrincipalBundle.contMDiff_of_mem_gaugeGroup u⁻¹.property)
  -- The moved local section `s' = Φ_u ∘ s` is differentiable at `x`.
  have hs' : MDifferentiableAt IB (IB.prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P
      ⟨y, op (U (ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩)) • s y⟩) x := by
    rw [homeomorph_op_smul_eq_gaugeMap]
    exact (hΦ.mdifferentiableAt (by simp)).comp x hs
  -- Along `s'`, the local potential of `(Φ_{u⁻¹})^* A` is that of `A` along `s`, since
  -- `Φ_{u⁻¹} ∘ Φ_u` is the identity.
  have hpot : mpullback (F := EG) IB (IB.prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P
        ⟨y, op (U (ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩)) • s y⟩)
        (SmoothForm.mpullback _ hΦinv A).val x ![v] =
      mpullback (F := EG) IB (IB.prod IG) (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩)
        A.val x ![v] := by
    have hid : PrincipalBundle.gaugeMap (↑u⁻¹ : ManifoldTotalSpace G P → G) ∘
        PrincipalBundle.gaugeMap U = id := by
      rw [PrincipalBundle.gaugeMap_comp_gaugeMap
        (PrincipalBundle.apply_op_smul_of_mem_gaugeGroup u⁻¹.property), ← Subgroup.coe_mul,
        inv_mul_cancel, Subgroup.coe_one, PrincipalBundle.gaugeMap_one]
    rw [SmoothForm.coe_mpullback, ← mpullback_comp_at hs' (hΦinv.mdifferentiableAt (by simp)),
      homeomorph_op_smul_eq_gaugeMap, ← comp_assoc, hid, id_comp]
  rw [covariantDerivative_apply_of_eventuallyEq_mk (hA.mpullback_gaugeMap u⁻¹.property) hs' hf
      (eventuallyEq_gaugeGroup_smul_mk u hσs),
    covariantDerivative_apply_of_eventuallyEq_mk hA hs hf hσs, hpot, mk_smul, gaugeGroup_smul_mk]

end TauCeti.AssociatedBundle
