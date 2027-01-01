/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.SmoothFamily
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smooth families of connections

Let `∇ᵖ` be a family of connections on a smooth vector bundle `V → M`, indexed by the points `p` of
a manifold `P`. The family is *smooth* when, for every smooth vector field `X` and every smooth
section `σ`, the sections `∇ᵖ_X σ` are jointly smooth in `(p, x) ∈ P × M`
(`TauCeti.Manifold.IsSmoothConnectionFamily`). The test objects `X` and `σ` do not depend on the
parameter.

The main result is that the definition implies the same for test objects that do depend on it: if
`X_p` and `σ_p` are jointly smooth families of vector fields and of sections, then `∇ᵖ_{X_p} σ_p` is
jointly smooth (`TauCeti.Manifold.IsSmoothConnectionFamily.contMDiff_apply_family`). So covariant
derivatives of a smooth family can be iterated: in `∇ᵖ_X (∇ᵖ_Y σ)` the inner section depends on `p`
through the connection. In particular the second covariant derivative

`∇²σ(X, Y) = ∇ᵖ_X (∇ᵖ_Y σ) - ∇ᵖ_{∇ᵀᵖ_X Y} σ`

is jointly smooth when the connections `∇ᵀᵖ` on the tangent bundle also form a smooth family
(`TauCeti.Manifold.IsSmoothConnectionFamily.contMDiff_secondCovariantDerivative`).

Near a point `x₀` one writes `σ_p = ∑ⱼ gⱼ(p, ·) Fⱼ` for a local frame `Fⱼ` of `V` that does not
depend on `p`, with jointly smooth coefficients `gⱼ`
(`TauCeti.exists_eq_sum_smul_of_contMDiff_family`). By the Leibniz rule

`∇ᵖ_{X_p} σ_p = ∑ⱼ (gⱼ(p, ·) ∇ᵖ_{X_p} Fⱼ + (d gⱼ(p, ·))(X_p) Fⱼ)`,

and expanding `X_p` in a local frame of `TM` in the same way reduces the first term to the
definition.

## Main definitions and results

* `TauCeti.Manifold.IsSmoothConnectionFamily`: smooth families of connections.
* `TauCeti.Manifold.isSmoothConnectionFamily_const`: a constant family is smooth when the
  connection is.
* `TauCeti.Manifold.IsSmoothConnectionFamily.addOneForm`: adding a smooth family `A_p` of
  endomorphism-valued one-forms preserves smoothness, as for `∇ + A_p` with `∇` fixed.
* `TauCeti.Manifold.IsSmoothConnectionFamily.contMDiffCovariantDerivative`: each member of a smooth
  family is a smooth connection.
* `TauCeti.Manifold.IsSmoothConnectionFamily.continuous_alongVectorField_apply`: for smooth `X` and
  `σ`, the section `∇ᵖ_X σ` depends continuously on `p` in the `C^∞` topology.
* `TauCeti.Manifold.IsSmoothConnectionFamily.contMDiff_apply_family`: `∇ᵖ_{X_p} σ_p` is jointly
  smooth.
* `TauCeti.Manifold.IsSmoothConnectionFamily.contMDiff_secondCovariantDerivative`: joint smoothness
  of the second covariant derivative.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 4
  (connections in local frames).
-/

public section

open Bundle Set CovariantDerivative
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {J : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

section Definition

variable [IsManifold I 1 M] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

variable (J) in
/-- A family `∇ᵖ` of connections on `V`, indexed by the points `p` of a manifold `P`, is **smooth**
if for every smooth vector field `X` and every smooth section `σ`, the sections `∇ᵖ_X σ` are jointly
smooth in the parameter `p` and the point of `M`. -/
structure IsSmoothConnectionFamily (cov : P → CovariantDerivative I F V) : Prop where
  /-- For fixed smooth `X` and `σ`, the sections `∇ᵖ_X σ` are jointly smooth. -/
  contMDiff_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄ ⦃σ : Π x : M, V x⦄, CMDiff ∞ (T% X) →
    CMDiff ∞ (T% σ) → ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞
      fun q : P × M ↦ TotalSpace.mk' F q.2 (cov q.1 σ q.2 (X q.2))

/-- A constant family of connections is smooth when the connection is. -/
theorem isSmoothConnectionFamily_const [VectorBundle ℝ F V] (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] : IsSmoothConnectionFamily J fun _ : P ↦ cov where
  contMDiff_apply _ _ hX hσ := (cov.contMDiff_apply hX (by simpa using hσ)).comp contMDiff_snd

/-- **Perturbing a smooth family of connections.** Adding a jointly smooth family `A_p` of
endomorphism-valued one-forms to a smooth family of connections gives a smooth family. -/
theorem IsSmoothConnectionFamily.addOneForm [VectorBundle ℝ F V]
    {cov : P → CovariantDerivative I F V} (hcov : IsSmoothConnectionFamily J cov)
    {A : P → Π x : M, V x →L[ℝ] TangentSpace I x →L[ℝ] V x}
    (hA : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E →L[ℝ] F)) ∞
      fun q : P × M ↦ TotalSpace.mk' (F →L[ℝ] E →L[ℝ] F)
        (E := fun y ↦ V y →L[ℝ] TangentSpace I y →L[ℝ] V y) q.2 (A q.1 q.2)) :
    IsSmoothConnectionFamily J fun p ↦ (cov p).addOneForm (A p) where
  contMDiff_apply _ _ hX hσ := by
    simpa using (hcov.contMDiff_apply hX hσ).add_sectionAlong
      ((hA.clm_bundle_apply (hσ.comp contMDiff_snd)).clm_bundle_apply (hX.comp contMDiff_snd))

end Definition

section Family

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [VectorBundle ℝ F V]
  {cov : P → CovariantDerivative I F V}

/-- Each member of a smooth family of connections is a smooth connection. -/
theorem IsSmoothConnectionFamily.contMDiffCovariantDerivative [ContMDiffVectorBundle ∞ F V I]
    (hcov : IsSmoothConnectionFamily J cov) (p : P) :
    ContMDiffCovariantDerivative (cov p) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    have hσ' : CMDiff ∞ (T% σ) := by simpa using contMDiffOn_univ.1 hσ
    have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    exact ((Manifold.contMDiff_hom_iff (cov p σ)).2 fun X hX ↦
      (hcov.contMDiff_apply hX hσ').comp (contMDiff_const.prodMk contMDiff_id)).contMDiffOn

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Smooth families of connections are continuous.** For a smooth family `∇ᵖ` of connections, a
smooth vector field `X` and a smooth section `σ`, the sections `∇ᵖ_X σ` depend continuously on `p`
in the `C^∞` topology `ContMDiffSection.frameTopology` of any family of smooth frames. -/
theorem IsSmoothConnectionFamily.continuous_alongVectorField_apply [IsManifold J ∞ P]
    [ContMDiffVectorBundle ∞ F V I] [∀ p, ContMDiffCovariantDerivative (cov p) ∞]
    (hcov : IsSmoothConnectionFamily J cov) {ι : Type*} (e : ι → Trivialization F (π F V))
    [∀ i, MemTrivializationAtlas (e i)] (U : ι → TopologicalSpace.Opens M)
    (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (σ : Cₛ^∞⟮I; F, V⟯) :
    letI := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
    Continuous fun p ↦ (cov p).alongVectorField X σ :=
  ContMDiffSection.continuous_frameTopology_of_contMDiff (I' := J) e U hU <| by
    simpa using hcov.contMDiff_apply X.contMDiff σ.contMDiff

/-- For a smooth section `σ` that does not depend on the parameter and a jointly smooth family
`X_p` of vector fields, `∇ᵖ_{X_p} σ` is jointly smooth. -/
private theorem IsSmoothConnectionFamily.contMDiff_apply_vectorField_family
    (hcov : IsSmoothConnectionFamily J cov)
    {X : P → Π x : M, TangentSpace I x}
    (hX : ContMDiff (J.prod I) I.tangent ∞ fun q : P × M ↦ TotalSpace.mk' E q.2 (X q.1 q.2))
    {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞
      fun q : P × M ↦ TotalSpace.mk' F q.2 (cov q.1 σ q.2 (X q.1 q.2)) := by
  intro q₀
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨U, hUo, hxU, G, a, hG, ha, hXU⟩ := exists_eq_sum_smul_of_contMDiff_family le_rfl hX q₀.2
  have hW : univ ×ˢ U ∈ 𝓝 q₀ := (isOpen_univ.prod hUo).mem_nhds ⟨mem_univ _, hxU⟩
  refine (ContMDiffAt.sum_sectionAlong (b := Prod.snd) Finset.univ
    (fun k (q : P × M) ↦ a k q • cov q.1 σ q.2 (G k q.2)) contMDiffAt_snd fun k _ ↦
      ((ha k).contMDiffAt hW).smul_totalSpace (hcov.contMDiff_apply (hG k) hσ q₀))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hW] with q hq
  rw [hXU q.1 q.2 hq.2]
  simp

variable [IsManifold J 1 P] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

/-- **Joint smoothness of covariant derivatives.** For a smooth family `∇ᵖ` of connections, a
jointly smooth family `X_p` of vector fields and a jointly smooth family `σ_p` of sections, the
sections `∇ᵖ_{X_p} σ_p` are jointly smooth in the parameter and the point of `M`. -/
theorem IsSmoothConnectionFamily.contMDiff_apply_family (hcov : IsSmoothConnectionFamily J cov)
    {X : P → Π x : M, TangentSpace I x}
    (hX : ContMDiff (J.prod I) I.tangent ∞ fun q : P × M ↦ TotalSpace.mk' E q.2 (X q.1 q.2))
    {σ : P → Π x : M, V x}
    (hσ : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞
      fun q : P × M ↦ TotalSpace.mk' F q.2 (σ q.1 q.2)) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞
      fun q : P × M ↦ TotalSpace.mk' F q.2 (cov q.1 (σ q.1) q.2 (X q.1 q.2)) := by
  intro q₀
  obtain ⟨U, hUo, hxU, s, g, hs, hg, hσU⟩ := exists_eq_sum_smul_of_contMDiff_family le_rfl hσ q₀.2
  have hWo : IsOpen (univ ×ˢ U : Set (P × M)) := isOpen_univ.prod hUo
  have hW : univ ×ˢ U ∈ 𝓝 q₀ := hWo.mem_nhds ⟨mem_univ _, hxU⟩
  -- The differentials of the coefficients along `X_p` are jointly smooth.
  have hdg (j) := (hg j).contMDiffOn_mvfderiv_snd_apply (A := fun q ↦ X q.1 q.2) (m := ∞) hWo
    hX.contMDiffOn (by simp)
  refine (ContMDiffAt.sum_sectionAlong (b := Prod.snd) Finset.univ
    (fun j (q : P × M) ↦ g j q • cov q.1 (s j) q.2 (X q.1 q.2) +
      mvfderiv I (fun y ↦ g j (q.1, y)) q.2 (X q.1 q.2) • s j q.2) contMDiffAt_snd fun j _ ↦
      (((hg j).contMDiffAt hW).smul_totalSpace
        (hcov.contMDiff_apply_vectorField_family hX (hs j) q₀)).add_sectionAlong
      (((hdg j).contMDiffAt hW).smul_totalSpace ((hs j).comp contMDiff_snd q₀)))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hW] with q hq
  -- At `q = (p, x)`, apply the Leibniz rule to the expansion of `σ_p` near `x`.
  have hgd (j) : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ g j (q.1, y)) q.2 :=
    (((hg j).contMDiffAt (hWo.mem_nhds hq)).comp q.2
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hsd (j) : MDiffAt (T% (s j)) q.2 := (hs j).mdifferentiable (by simp) q.2
  have hterm (j) : MDiffAt (T% ((fun y ↦ g j (q.1, y)) • s j)) q.2 :=
    (hgd j).smul_section (hsd j)
  have hσd : MDiffAt (T% (σ q.1)) q.2 :=
    ((hσ q).comp q.2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  rw [(cov q.1).isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
      (σ' := ∑ j, (fun y ↦ g j (q.1, y)) • s j) hσd
      (Filter.eventually_of_mem (hUo.mem_nhds hq.2) fun y hy ↦ by simp [hσU q.1 y hy]),
    (cov q.1).isCovariantDerivativeOnUniv.sum fun j _ ↦ hterm j, sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
    (cov q.1).isCovariantDerivativeOnUniv.leibniz_apply (hsd j) (hgd j) _)

/-- **Joint smoothness of the second covariant derivative.** For smooth families `∇ᵖ` of connections
on `V` and `∇ᵀᵖ` of connections on the tangent bundle, and jointly smooth families `σ_p` of sections
and `X_p`, `Y_p` of vector fields, the sections `∇²σ_p(X_p, Y_p)` are jointly smooth in the
parameter and the point of `M`. -/
theorem IsSmoothConnectionFamily.contMDiff_secondCovariantDerivative
    [∀ p, ContMDiffCovariantDerivative (cov p) ∞]
    {covT : P → CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : IsSmoothConnectionFamily J cov) (hcovT : IsSmoothConnectionFamily J covT)
    {σ : P → Π x : M, V x}
    (hσ : ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞
      fun q : P × M ↦ TotalSpace.mk' F q.2 (σ q.1 q.2))
    {X Y : P → Π x : M, TangentSpace I x}
    (hX : ContMDiff (J.prod I) I.tangent ∞ fun q : P × M ↦ TotalSpace.mk' E q.2 (X q.1 q.2))
    (hY : ContMDiff (J.prod I) I.tangent ∞ fun q : P × M ↦ TotalSpace.mk' E q.2 (Y q.1 q.2)) :
    ContMDiff (J.prod I) (I.prod 𝓘(ℝ, F)) ∞ fun q : P × M ↦ TotalSpace.mk' F q.2
      ((cov q.1).secondCovariantDerivative (covT q.1) (σ q.1) q.2 (X q.1 q.2) (Y q.1 q.2)) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hslice (p : P) : ContMDiff I (J.prod I) ∞ fun x : M ↦ (p, x) :=
    contMDiff_const.prodMk contMDiff_id
  refine ((hcov.contMDiff_apply_family hX (σ := fun p x ↦ cov p (σ p) x (Y p x))
    (hcov.contMDiff_apply_family hY hσ)).sub_sectionAlong
    (hcov.contMDiff_apply_family (X := fun p x ↦ covT p (Y p) x (X p x))
      (hcovT.contMDiff_apply_family hX hY) hσ)).congr fun q ↦ ?_
  rw [(cov q.1).secondCovariantDerivative_apply (covT q.1) (hσ.comp (hslice q.1)) q.2
    (hY.comp (hslice q.1))]

end Family

end TauCeti.Manifold
