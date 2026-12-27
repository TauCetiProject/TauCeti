/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Parametric
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Related
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.SmoothApprox.Contraction
import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Flow
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.Constant

/-!
# Proper submersions over contractible open sets are trivial

Let `U` be a contractible open subset of a finite-dimensional real vector space, let `f : P → U` be
a proper smooth submersion, and let `c₀ ∈ U`. This file proves that `f` is a product with its
fibre `L` over `c₀`: there is a diffeomorphism `Ψ : L × U ≃ P` with `f (Ψ (z, c)) = c` and
`Ψ (z, c₀) = z` (`Manifold.IsSubmersion.exists_diffeomorph_prod_of_contractibleSpace`). The fibre
is presented by any smooth embedding `i : L → P` with image `f⁻¹(c₀)`.

The trivialization can be built from any smooth Ehresmann connection `D` on `f`, and then commutes
with all symmetries of `D`: if `φ : P → P` preserves `f` and maps horizontal vectors to horizontal
vectors, then `φ (Ψ (z, c)) = Ψ (φ z, c)`
(`TauCeti.IsEhresmannConnection.exists_diffeomorph_prod_of_contractibleSpace`). For a group acting
on `P` by such maps the trivialization is equivariant.

**Construction.** Let `Γ : ℝ × U → U` be a smooth contraction, with `Γ (0, c) = c` and
`Γ (1, c) = c₀`. The horizontal lifts of the velocity of the path `Γ (·, c)` form a time-dependent
vector field on `P`, depending smoothly on `c`. As `f` is proper, its flow is defined at all times
on the points lying over the path, and it moves the fibre over `Γ (s, c)` onto the fibre over
`Γ (t, c)`. Flowing from time `1` to time `0` identifies the fibre over `c₀` with the fibre over
`c`, smoothly in `c`. The path `Γ (·, c₀)` is a loop at `c₀`, which need not be constant; composing
with the inverse of its transport makes `Ψ (·, c₀)` the inclusion of the fibre.

## Main results

* `TauCeti.IsEhresmannConnection.exists_diffeomorph_prod_of_contractibleSpace`: the trivialization
  defined by a connection, commuting with the symmetries of the connection.
* `Manifold.IsSubmersion.exists_diffeomorph_prod_of_contractibleSpace`: a proper submersion over a
  contractible open set is trivial.

## References

* C. Ehresmann, *Les connexions infinitésimales dans un espace fibré différentiable*, Colloque de
  topologie (espaces fibrés), Bruxelles (1950), 29–55.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), Section 9 (parallel transport, complete connections and Ehresmann's fibration theorem).
-/

public section

open Bundle Function Manifold Set TauCeti.Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.IsEhresmannConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Opens F} {f : P → U} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] {Γ : ℝ × N → U}

/-- The velocity at time `t` of the path `Γ (·, c)` in the open set `U` of the vector space `F`. -/
private noncomputable def pathVelocity (Γ : ℝ × N → U) (c : N) (t : ℝ) : F :=
  deriv (fun r ↦ (Γ (r, c) : F)) t

/-- The velocity of the path `Γ (·, c)` at time `t`, as a constant vector field on `U`. -/
private noncomputable def pathField (Γ : ℝ × N → U) (c : N) (t : ℝ) (b : U) :
    TangentSpace 𝓘(ℝ, F) b :=
  (pathVelocity Γ c t : F)

/-- The velocities of a smooth family of paths depend smoothly on the time and the path. -/
private theorem contMDiff_pathVelocity (hΓ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ Γ) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ (fun p : ℝ × N ↦ pathVelocity Γ p.2 p.1) :=
  fun p ↦ contMDiffAt_deriv_fst_of_contMDiffAt (n := ∞)
    ((contMDiff_subtypeVal.comp hΓ) p) (by simp)

/-- The constant vector fields on an open set depend smoothly on their value. -/
private theorem contMDiff_const_opens :
    ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, F)) 𝓘(ℝ, F).tangent ∞
      (fun z : F × U ↦ (⟨z.2, z.1⟩ : TangentBundle 𝓘(ℝ, F) U)) := fun z ↦ by
  refine contMDiffAt_tangentBundle_opens_iff.2 ?_
  refine contMDiffAt_totalSpace_iff.2
    ⟨(contMDiff_subtypeVal.comp contMDiff_snd).contMDiffAt, ?_⟩
  simpa only [trivializationAt_model_space_apply] using contMDiff_fst.contMDiffAt

/-- The path `Γ (·, c)` solves the equation given by its velocity. -/
private theorem hasMFDerivAt_path (hΓ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ Γ) (c : N)
    (t : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun r ↦ Γ (r, c)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (pathField Γ c t (Γ (t, c)))) := by
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) ∞ (fun r ↦ Γ (r, c)) :=
    hΓ.comp (contMDiff_id.prodMk contMDiff_const)
  refine ((hc.mdifferentiable (by simp)) t).hasMFDerivAt.congr_mfderiv ?_
  refine ContinuousLinearMap.ext fun a ↦ ?_
  -- The tangent spaces of `U` and of `F` are both `F`.
  refine (mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, F)) (f := fun r ↦ Γ (r, c)) a).symm.trans ?_
  rw [mfderiv_eq_fderiv]
  exact fderiv_eq_smul_deriv (𝕜 := ℝ) (F := F) a

section Transport

variable (hD : IsEhresmannConnection I 𝓘(ℝ, F) ∞ f D)

/-- The time-dependent horizontal field on `P` lifting the velocity of the path `Γ (·, c)`. -/
private noncomputable def pathLift (Γ : ℝ × N → U) (c : N) (t : ℝ) (x : P) : TangentSpace I x :=
  hD.horizontalLiftField (pathField Γ c t) x

omit [TopologicalSpace N] [ChartedSpace F N] in
/-- The lifted field is `f`-related to the velocity of the path. -/
private theorem mfderiv_pathLift (c : N) (t : ℝ) (x : P) :
    mfderiv I 𝓘(ℝ, F) f x (hD.pathLift Γ c t x) = pathField Γ c t (f x) :=
  hD.mfderiv_horizontalLiftField _ x

omit [TopologicalSpace N] [ChartedSpace F N] in
/-- A map over the base preserving the horizontal spaces preserves horizontal lifts. -/
private theorem mfderiv_apply_pathLift {φ : P → P} (hφ : MDifferentiable I I φ) (hfφ : f ∘ φ = f)
    (hφD : ∀ x, ∀ v ∈ D x, mfderiv I I φ x v ∈ D (φ x)) (c : N) (t : ℝ) (x : P) :
    mfderiv I I φ x (hD.pathLift Γ c t x) = hD.pathLift Γ c t (φ x) := by
  refine (congrArg Subtype.val ((hD.eq_horizontalLift_iff (x := φ x)
    (v := pathField Γ c t (f (φ x)))
    (w := ⟨_, hφD x _ (hD.horizontalLiftField_mem (pathField Γ c t) x)⟩)).2 ?_)).trans
      (hD.horizontalLiftField_apply _ _).symm
  have hcomp := mfderiv_comp x (hD.mdifferentiable (φ x)) (hφ x)
  rw [hfφ] at hcomp
  exact (DFunLike.congr_fun hcomp _).symm.trans (hD.mfderiv_pathLift c t x)

variable [FiniteDimensional ℝ F] (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
  (hΓ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ Γ)

include hf hΓ

/-- The lifted fields are jointly smooth in the path, the time and the point. -/
private theorem contMDiff_pathLift :
    ContMDiff (𝓘(ℝ, F).prod (𝓘(ℝ).prod I)) I.tangent ∞
      (fun z : N × ℝ × P ↦ (⟨z.2.2, hD.pathLift Γ z.1 z.2.1 z.2.2⟩ : TangentBundle I P)) := by
  have hlift := hD.contMDiff_horizontalLiftField_clm
    (X := fun b : U ↦ (ContinuousLinearMap.id ℝ F : F →L[ℝ] TangentSpace 𝓘(ℝ, F) b)) hf
    fun l ↦ contMDiff_const_opens.comp (contMDiff_const.prodMk contMDiff_id)
  exact hlift.comp (((contMDiff_pathVelocity hΓ).comp
    ((contMDiff_fst.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk
      (contMDiff_snd.comp contMDiff_snd))

/-- The lifted field of a single path is `C¹`, as the flow lemmas require. -/
private theorem contMDiff_pathLift_one (c : N) :
    ContMDiff (𝓘(ℝ).prod I) I.tangent 1
      (fun p : ℝ × P ↦ (⟨p.2, hD.pathLift Γ c p.1 p.2⟩ : TangentBundle I P)) :=
  ((hD.contMDiff_pathLift hf hΓ).comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)

variable [CompleteSpace E] [T2Space P] [BoundarylessManifold I P] (hfp : IsProperMap f)

include hfp

/-- **Horizontal transport along a path of the base.** The flow of the lifted field is defined at
all times on the points lying over the path, and it follows the path. -/
private theorem mem_domain_and_apply_flow {c : N} {s : ℝ} {x : P} (hx : f x = Γ (s, c)) (t : ℝ) :
    ((s, t), x) ∈ timeDependentFlowDomain (hD.pathLift Γ c) ∧
      f (timeDependentFlowOf (hD.pathLift Γ c) s t x) = Γ (t, c) := by
  -- The velocity of the path, as a field on `U` which is constant in space.
  let Y : ℝ → (b : U) → TangentSpace 𝓘(ℝ, F) b := pathField Γ c
  have hY : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F).tangent 1
      (fun p : ℝ × U ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle 𝓘(ℝ, F) U)) :=
    (contMDiff_const_opens.comp (((contMDiff_pathVelocity hΓ).comp
      (contMDiff_fst.prodMk contMDiff_const)).prodMk contMDiff_snd)).of_le (by simp)
  have hpath := hasMFDerivAt_path hΓ c
  have hX := hD.contMDiff_pathLift_one hf hΓ c
  have hXY (u : ℝ) (y : P) : mfderiv I 𝓘(ℝ, F) f y (hD.pathLift Γ c u y) = Y u (f y) :=
    hD.mfderiv_pathLift c u y
  have hmem : ((s, t), x) ∈ timeDependentFlowDomain (hD.pathLift Γ c) := by
    rw [hD.mdifferentiable.mem_timeDependentFlowDomain_iff_of_isProperMap hfp hX hY hXY, hx]
    exact mem_timeDependentFlowDomain_of_forall_hasMFDerivAt (X := Y) hpath s t
  refine ⟨hmem, ?_⟩
  rw [hD.mdifferentiable.apply_timeDependentFlowOf hX hY hXY hmem, hx]
  exact timeDependentFlowOf_eq_of_forall_hasMFDerivAt (X := Y) (fun _ ↦ hY.contMDiffAt) hpath s t

/-- Horizontal transport between two fixed times is smooth in the path and the point. -/
private theorem contMDiffAt_flow [T2Space N] [IsManifold 𝓘(ℝ, F) ∞ N] {c : N} {s : ℝ} {x : P}
    (hx : f x = Γ (s, c)) (t : ℝ) :
    ContMDiffAt (𝓘(ℝ, F).prod I) I ∞
      (fun p : N × P ↦ timeDependentFlowOf (hD.pathLift Γ p.1) s t p.2) (c, x) :=
  (contMDiffAt_timeDependentFlowOf_param (n := ⊤) (X := hD.pathLift Γ) le_top
    (hD.contMDiff_pathLift hf hΓ) (hD.mem_domain_and_apply_flow hf hΓ hfp hx t).1).comp
      (f := fun p : N × P ↦ (p.1, (s, t), p.2)) (c, x)
      (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)).contMDiffAt

end Transport

omit [IsManifold I ∞ P] in
/-- **A product decomposition from transports to and from one fibre.** Suppose that `A (c, ·)` maps
the fibre over `c₀` to the fibre over `c`, that `B (c, ·)` is its inverse, and that `A` and `B` are
smooth at the points concerned. Then `(z, c) ↦ A (c, B (c₀, z))` is a diffeomorphism from the
product of the fibre over `c₀` with `U` onto `P`. -/
private theorem exists_diffeomorph_of_transport (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) {c₀ : U}
    {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    {HL : Type*} [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
    {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] {i : L → P}
    (hi : IsSmoothEmbedding IL I ∞ i) (hrange : range i = f ⁻¹' {c₀}) {A B : U × P → P}
    (hA : ∀ c x, f x = c₀ → f (A (c, x)) = c ∧ B (c, A (c, x)) = x ∧
      ContMDiffAt (𝓘(ℝ, F).prod I) I ∞ A (c, x))
    (hB : ∀ c x, f x = c → f (B (c, x)) = c₀ ∧ A (c, B (c, x)) = x ∧
      ContMDiffAt (𝓘(ℝ, F).prod I) I ∞ B (c, x)) :
    ∃ Ψ : (L × U) ≃ₘ⟮IL.prod 𝓘(ℝ, F), I⟯ P, ∀ z c, Ψ (z, c) = A (c, B (c₀, i z)) := by
  have hfi (z : L) : f (i z) = c₀ := (Set.ext_iff.1 hrange (i z)).1 (mem_range_self z)
  have hBi (z : L) : f (B (c₀, i z)) = c₀ := (hB _ _ (hfi z)).1
  have hBf (x : P) : f (B (f x, x)) = c₀ := (hB _ _ rfl).1
  -- The first component of the inverse: move `x` to the fibre over `c₀`, then undo `B (c₀, ·)`.
  choose ρ hρ using fun x ↦ (Set.ext_iff.1 hrange (A (c₀, B (f x, x)))).2 (hA _ _ (hBf x)).1
  have hBs : ContMDiff I I ∞ fun x ↦ B (f x, x) := fun x ↦
    (hB _ _ rfl).2.2.comp (f := fun x ↦ (f x, x)) x ((hf x).prodMk contMDiffAt_id)
  have hAs : ContMDiff I I ∞ fun x ↦ A (c₀, B (f x, x)) := fun x ↦
    (hA _ _ (hBf x)).2.2.comp (f := fun x ↦ (c₀, B (f x, x))) x (contMDiffAt_const.prodMk (hBs x))
  have hBi' : ContMDiff IL I ∞ fun z ↦ B (c₀, i z) := fun z ↦
    (hB _ _ (hfi z)).2.2.comp (f := fun z ↦ (c₀, i z)) z
      (contMDiffAt_const.prodMk (hi.contMDiff z))
  refine ⟨
    { toFun := fun q ↦ A (q.2, B (c₀, i q.1))
      invFun := fun x ↦ (ρ x, f x)
      left_inv := fun ⟨z, c⟩ ↦ ?_
      right_inv := fun x ↦ ?_
      contMDiff_toFun := fun q ↦ (hA _ _ (hBi q.1)).2.2.comp
        (f := fun q : L × U ↦ (q.2, B (c₀, i q.1))) q
        (contMDiff_snd.prodMk (hBi'.comp contMDiff_fst)).contMDiffAt
      contMDiff_invFun := (hi.contMDiff_iff_comp.2 (hAs.congr hρ)).prodMk hf }, fun _ _ ↦ rfl⟩
  · obtain ⟨hfA, hBA, -⟩ := hA c _ (hBi z)
    refine Prod.ext (hi.isEmbedding.injective ?_) hfA
    simp only [hρ, hfA, hBA, (hB _ _ (hfi z)).2.1]
  · simp only [hρ, (hA _ _ (hBf x)).2.1, (hB _ _ rfl).2.1]

/-- **Trivialization by a connection over a contractible open set.** Let `U` be a contractible open
subset of a finite-dimensional real vector space, `f : P → U` a proper smooth map with a smooth
Ehresmann connection `D`, and `i : L → P` a smooth embedding with image the fibre over `c₀ ∈ U`.
Then there is a diffeomorphism `Ψ : L × U ≃ P` with `f (Ψ (z, c)) = c` and `Ψ (z, c₀) = i z`.

It commutes with the symmetries of the connection: if `φ : P → P` is differentiable, preserves `f`
and maps horizontal vectors to horizontal vectors, and `φ (i z) = i w`, then
`φ (Ψ (z, c)) = Ψ (w, c)` for every `c`. -/
theorem exists_diffeomorph_prod_of_contractibleSpace [CompleteSpace E] [T2Space P]
    [BoundarylessManifold I P] [FiniteDimensional ℝ F] [ContractibleSpace U]
    (hD : IsEhresmannConnection I 𝓘(ℝ, F) ∞ f D)
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hfp : IsProperMap f) (c₀ : U)
    {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    {HL : Type*} [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
    {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] {i : L → P}
    (hi : IsSmoothEmbedding IL I ∞ i) (hrange : range i = f ⁻¹' {c₀}) :
    ∃ Ψ : (L × U) ≃ₘ⟮IL.prod 𝓘(ℝ, F), I⟯ P, (∀ z c, f (Ψ (z, c)) = c) ∧
      (∀ z, Ψ (z, c₀) = i z) ∧
      ∀ φ : P → P, MDifferentiable I I φ → f ∘ φ = f →
        (∀ x, ∀ v ∈ D x, mfderiv I I φ x v ∈ D (φ x)) →
        ∀ z w c, φ (i z) = i w → φ (Ψ (z, c)) = Ψ (w, c) := by
  obtain ⟨Γ, hΓ, hΓ0, hΓ1⟩ := exists_contMDiff_contraction_of_contractibleSpace U c₀
  -- Transport along the path `Γ (·, c)`, which joins `c` at time `0` to `c₀` at time `1`.
  let τ (s t : ℝ) (p : U × P) : P := timeDependentFlowOf (hD.pathLift Γ p.1) s t p.2
  have hτf {c : U} {s : ℝ} {x : P} (hx : f x = Γ (s, c)) (t : ℝ) :
      f (τ s t (c, x)) = Γ (t, c) :=
    (hD.mem_domain_and_apply_flow hf hΓ hfp hx t).2
  have hτsymm {c : U} {s : ℝ} {x : P} (hx : f x = Γ (s, c)) (t : ℝ) :
      τ t s (c, τ s t (c, x)) = x :=
    (timeDependentFlowOf_symm_of_mem (hD.contMDiff_pathLift_one hf hΓ c)
      (hD.mem_domain_and_apply_flow hf hΓ hfp hx t).1).2
  have h₁ (c : U) {x : P} (hx : f x = c₀) : f x = Γ (1, c) := hx.trans (hΓ1 c).symm
  have h₀ (c : U) {x : P} (hx : f x = c) : f x = Γ (0, c) := hx.trans (hΓ0 c).symm
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_of_transport (A := τ 1 0) (B := τ 0 1) hf hi hrange
    (fun c x hx ↦ ⟨(hτf (h₁ c hx) 0).trans (hΓ0 c), hτsymm (h₁ c hx) 0,
      hD.contMDiffAt_flow hf hΓ hfp (h₁ c hx) 0⟩)
    fun c x hx ↦ ⟨(hτf (h₀ c hx) 1).trans (hΓ1 c), hτsymm (h₀ c hx) 1,
      hD.contMDiffAt_flow hf hΓ hfp (h₀ c hx) 1⟩
  have hfi (z : L) : f (i z) = c₀ := (Set.ext_iff.1 hrange (i z)).1 (mem_range_self z)
  have hτi (z : L) : f (τ 0 1 (c₀, i z)) = c₀ := (hτf (h₀ c₀ (hfi z)) 1).trans (hΓ1 c₀)
  refine ⟨Ψ, fun z c ↦ ?_, fun z ↦ ?_, fun φ hφ hfφ hφD z w c hzw ↦ ?_⟩
  · rw [hΨ, hτf (h₁ c (hτi z)), hΓ0]
  · rw [hΨ, hτsymm (h₀ c₀ (hfi z))]
  -- `φ` commutes with every transport.
  have hcomm {c : U} {s : ℝ} {x : P} (hx : f x = Γ (s, c)) (t : ℝ) :
      φ (τ s t (c, x)) = τ s t (c, φ x) :=
    hφ.apply_timeDependentFlowOf (hD.contMDiff_pathLift_one hf hΓ c)
      (hD.contMDiff_pathLift_one hf hΓ c)
      (fun u y ↦ hD.mfderiv_apply_pathLift hφ hfφ hφD c u y)
      (hD.mem_domain_and_apply_flow hf hΓ hfp hx t).1
  rw [hΨ, hΨ, hcomm (h₁ c (hτi z)), hcomm (h₀ c₀ (hfi z)), hzw]

end TauCeti.IsEhresmannConnection

/-- **Proper submersions over contractible open sets are trivial.** Let `U` be a contractible open
subset of a finite-dimensional real vector space, `f : P → U` a proper smooth submersion, and
`i : L → P` a smooth embedding with image the fibre over `c₀ ∈ U`. Then there is a diffeomorphism
`Ψ : L × U ≃ P` with `f (Ψ (z, c)) = c` and `Ψ (z, c₀) = i z`. -/
theorem Manifold.IsSubmersion.exists_diffeomorph_prod_of_contractibleSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [SigmaCompactSpace P]
    [IsManifold I ∞ P] [BoundarylessManifold I P]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Opens F} [ContractibleSpace U] {f : P → U} (hf : IsSubmersion I 𝓘(ℝ, F) ∞ f)
    (hfp : IsProperMap f) (c₀ : U)
    {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    {HL : Type*} [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
    {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] {i : L → P}
    (hi : IsSmoothEmbedding IL I ∞ i) (hrange : range i = f ⁻¹' {c₀}) :
    ∃ Ψ : (L × U) ≃ₘ⟮IL.prod 𝓘(ℝ, F), I⟯ P, (∀ z c, f (Ψ (z, c)) = c) ∧
      ∀ z, Ψ (z, c₀) = i z := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨D, hD⟩ := hf.exists_isEhresmannConnection (m := ⊤) (by simp)
  obtain ⟨Ψ, hΨf, hΨ₀, -⟩ :=
    hD.exists_diffeomorph_prod_of_contractibleSpace hf.contMDiff hfp c₀ hi hrange
  exact ⟨Ψ, hΨf, hΨ₀⟩
