/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Continuity of covariant differentiation on tangent vectors

For a continuous connection `∇` on a vector bundle `B → N` and a section `V` of `B` along a map
`f : M → N` which is `C¹` into the total space, the covariant derivative `∇_v V ∈ B (f y)` depends
continuously on the tangent vector `v ∈ T_y M`, with its base point: if tangent vectors `v i` at
`y i` converge in the tangent bundle to `v₀` at `x`, then `∇_{v i} V` converges to `∇_{v₀} V` in the
total space of `B` (`CovariantDerivative.tendsto_alongMap_apply`). No extension of the vectors to
a vector field is involved, so the statement applies to vectors arising as velocities of varying
curves.

A family `W_p` of sections of `B` depending on a parameter `p` in a manifold `P` is a section
along the projection `P × N → N`, and `∇_v W_p` is the covariant derivative along the projection
of the vector `(0, v)` (`CovariantDerivative.apply_eq_alongMap_snd`). So for a jointly `C¹` family
the covariant derivative `∇_v W_p` depends continuously on `p` and `v` together
(`CovariantDerivative.tendsto_family_apply`). This is what passes to the limit in expressions such
as `∇_ξ X_{H_t}` in a linearized equation, when the time `t`, the base point and the vector `ξ` all
vary.

The covariant derivative along a curve `c` in `M` of the field `r ↦ Y_(τ r) (c r)`, for a
time-dependent vector field `Y_τ`, is that of `Y` along the projection `ℝ × M → M` on the velocity
of `(τ, c)` (`CovariantDerivative.alongCurve_family_apply_eq_alongMap_snd`). So the covariant
derivatives of the fields `r ↦ Y_(τ i r) (c i r)` along curves `c i` converge as soon as the
velocities of the curves `(τ i, c i)` do (`CovariantDerivative.tendsto_alongCurve_family_apply`).

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 2.
-/

public section

open Bundle FiberBundle Filter Function Manifold Set
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

open TauCeti.Manifold

variable
  {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {B : N → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ y, AddCommGroup (B y)] [∀ y, Module ℝ (B y)] [∀ y, TopologicalSpace (B y)]
  [∀ y, IsTopologicalAddGroup (B y)] [∀ y, ContinuousSMul ℝ (B y)]
  [FiberBundle F₀ B] [VectorBundle ℝ F₀ B] {ι : Type*} {l : Filter ι}

section Family

variable [ContMDiffVectorBundle 1 F₀ B J]
  {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]

/-- **The covariant derivative of a member of a family, along the projection.** For a family `W_p`
of sections of `B` over `N`, regarded as a section along the projection `P × N → N` and
differentiable at `(p, y)` into the total space, `∇_v W_p` is the covariant derivative along the
projection of the vector `(0, v)`. -/
theorem apply_eq_alongMap_snd (cov : CovariantDerivative J F₀ B) {W : P → ∀ y : N, B y} {p : P}
    {y : N}
    (hW : MDifferentiableAt (I'.prod J) (J.prod 𝓘(ℝ, F₀))
      (fun q : P × N ↦ TotalSpace.mk' F₀ q.2 (W q.1 q.2)) (p, y)) (v : TangentSpace J y) :
    cov (W p) y v =
      cov.alongMap (I'.prod J) (Prod.snd : P × N → N) (fun q ↦ W q.1 q.2) (p, y) (0, v) := by
  have hg : MDifferentiableAt J (I'.prod J) (fun y' : N ↦ (p, y')) y :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h := cov.alongMap_comp (J := I'.prod J) (Prod.snd : P × N → N) (fun q ↦ W q.1 q.2) hg
    mdifferentiableAt_snd (mdifferentiableAt_sectionCoord _ _ hW
      (mem_baseSet_trivializationAt F₀ B y))
  rw [mfderiv_prod_right] at h
  rw [← alongMap_id cov (hW.comp y hg)]
  exact congrArg (fun A ↦ A v) h

end Family

section Tendsto

variable [IsManifold I 1 M] [FiniteDimensional ℝ F] [IsManifold J ∞ N] [T2Space N]
  [ContMDiffVectorBundle ∞ F₀ B J] (cov : CovariantDerivative J F₀ B)
  [ContMDiffCovariantDerivative cov 0]

/-- **Covariant differentiation along a map is continuous on tangent vectors.** Let `V` be a
section of `B` along `f : M → N`, `C¹` at `x` as a map into the total space, and let `∇` be a
continuous connection on `B`. If tangent vectors `v i ∈ T_(y i) M` converge in the tangent bundle to
`v₀ ∈ T_x M`, then `∇_{v i} V` converges to `∇_{v₀} V` in the total space of `B`. -/
theorem tendsto_alongMap_apply {f : M → N} {V : ∀ y, B (f y)} {x : M}
    (hV : ContMDiffAt I (J.prod 𝓘(ℝ, F₀)) 1 (fun y ↦ TotalSpace.mk' F₀ (f y) (V y)) x)
    {y : ι → M} {v : ∀ i, TangentSpace I (y i)} {v₀ : TangentSpace I x}
    (hv : Tendsto (fun i ↦ (⟨y i, v i⟩ : TangentBundle I M)) l (𝓝 ⟨x, v₀⟩)) :
    Tendsto (fun i ↦ TotalSpace.mk' F₀ (f (y i)) (cov.alongMap I f V (y i) (v i))) l
      (𝓝 (TotalSpace.mk' F₀ (f x) (cov.alongMap I f V x v₀))) := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F₀ B J := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle (0 + 1) F₀ B J := by rwa [zero_add]
  let e := trivializationAt F₀ B (f x)
  let eT := trivializationAt F (TangentSpace J) (f x)
  have he : f x ∈ e.baseSet := mem_baseSet_trivializationAt F₀ B (f x)
  have heT : f x ∈ eT.baseSet := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hf : ContMDiffAt I J 1 f x := (Bundle.contMDiffAt_proj (IB := J) (F := F₀) B).comp x hV
  have hy : Tendsto y l (𝓝 x) :=
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp hv
  -- In the preferred trivializations at `f x` the covariant derivative is `dw(v) + Γ(w, dφ(v))`.
  let Γ := bundleChristoffelMap (e := e) (Module.finBasis ℝ F₀) eT
    (cov.isCovariantDerivativeOn (s := e.baseSet))
  let w := sectionCoord ℝ (F := F₀) f V (f x)
  have hw : ContMDiffAt I 𝓘(ℝ, F₀) 1 w x := contMDiffAt_sectionCoord f V hV he
  have hφ : ContMDiffAt I 𝓘(ℝ, F) 1 (extChartAt J (f x) ∘ f) x :=
    contMDiffAt_extChartAt.comp x hf
  have := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := 0) e.open_baseSet
  have hΓ : ContinuousAt Γ (f x) :=
    ((TauCeti.Manifold.contMDiffOn_bundleChristoffelMap (n := 0) (Module.finBasis ℝ F₀)
      eT (cov.isCovariantDerivativeOn (s := e.baseSet))).contMDiffAt
        ((e.open_baseSet.inter eT.open_baseSet).mem_nhds ⟨he, heT⟩)).continuousAt
  have hlim : ContinuousAt (fun p : TangentBundle I M ↦ mvfderiv I w p.proj p.snd +
      Γ (f p.proj) (w p.proj) (mvfderiv I (extChartAt J (f x) ∘ f) p.proj p.snd)) ⟨x, v₀⟩ := by
    have hπ : ContinuousAt (TotalSpace.proj : TangentBundle I M → M) ⟨x, v₀⟩ :=
      (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).continuousAt
    refine (hw.contMDiffAt_mvfderiv_apply (m := 0) (p := ⟨x, v₀⟩) (by simp)).continuousAt.add ?_
    exact ((ContinuousAt.comp (f := fun p : TangentBundle I M ↦ f p.proj) hΓ
      (ContinuousAt.comp (g := f) hf.continuousAt hπ)).clm_apply
        (ContinuousAt.comp (g := w) hw.continuousAt hπ)).clm_apply
      (hφ.contMDiffAt_mvfderiv_apply (m := 0) (p := ⟨x, v₀⟩) (by simp)).continuousAt
  have hread : ∀ᶠ y' in 𝓝 x, ∀ v' : TangentSpace I y',
      e.continuousLinearMapAt ℝ (f y') (cov.alongMap I f V y' v') = mvfderiv I w y' v' +
        Γ (f y') (w y') (mvfderiv I (extChartAt J (f x) ∘ f) y' v') := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hV,
      hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he),
      hf.continuousAt.preimage_mem_nhds (eT.open_baseSet.mem_nhds heT)] with y' hy' hye hyT v'
    rw [cov.alongMap_apply_of_mem_baseSet (hy'.mdifferentiableAt one_ne_zero) hye hyT,
      e.continuousLinearMapAt_symmL hye]
  refine (e.tendsto_mk_nhds_mk_iff ℝ he).2 ⟨hf.continuousAt.tendsto.comp hy, ?_⟩
  rw [hread.self_of_nhds v₀]
  exact (hlim.tendsto.comp hv).congr' ((hy.eventually hread).mono fun i hi ↦ (hi (v i)).symm)

variable {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' 1 P]

/-- **The covariant derivative of a `C¹` family of sections is jointly continuous.** Let `W_p` be
sections of `B` over `N` which form a jointly `C¹` family at `(p₀, y₀)`, as a map from `P × N` into
the total space, and let `∇` be a continuous connection on `B`. If `p i → p₀` and vectors
`v i ∈ T_(y i) N` converge in the tangent bundle to `v₀ ∈ T_(y₀) N`, then `∇_{v i} W_{p i}`
converges to `∇_{v₀} W_{p₀}` in the total space of `B`. -/
theorem tendsto_family_apply {W : P → ∀ y : N, B y} {p₀ : P} {y₀ : N}
    (hW : ContMDiffAt (I'.prod J) (J.prod 𝓘(ℝ, F₀)) 1
      (fun q : P × N ↦ TotalSpace.mk' F₀ q.2 (W q.1 q.2)) (p₀, y₀))
    {p : ι → P} (hp : Tendsto p l (𝓝 p₀)) {y : ι → N} {v : ∀ i, TangentSpace J (y i)}
    {v₀ : TangentSpace J y₀}
    (hv : Tendsto (fun i ↦ (⟨y i, v i⟩ : TangentBundle J N)) l (𝓝 ⟨y₀, v₀⟩)) :
    Tendsto (fun i ↦ TotalSpace.mk' F₀ (y i) (cov (W (p i)) (y i) (v i))) l
      (𝓝 (TotalSpace.mk' F₀ y₀ (cov (W p₀) y₀ v₀))) := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F₀ B J := .of_le (n := ∞) (by simp)
  have hy : Tendsto y l (𝓝 y₀) :=
    ((FiberBundle.continuous_proj F (TangentSpace J : N → Type _)).tendsto _).comp hv
  -- The vectors `(0, v i)` converge in the tangent bundle of `P × N`.
  have hv' : Tendsto (fun i ↦ (⟨(p i, y i), (0, v i)⟩ : TangentBundle (I'.prod J) (P × N))) l
      (𝓝 ⟨(p₀, y₀), (0, v₀)⟩) :=
    ((contMDiff_equivTangentBundleProd_symm (I := I') (M := P) (I' := J) (M' := N)
      (n := 0)).continuous.tendsto (⟨p₀, 0⟩, ⟨y₀, v₀⟩)).comp
        ((((Trivialization.continuous_zeroSection ℝ (E := (TangentSpace I' : P → Type _))).tendsto
          p₀).comp hp).prodMk_nhds hv)
  have hWn : ∀ᶠ i in l, MDifferentiableAt (I'.prod J) (J.prod 𝓘(ℝ, F₀))
      (fun q : P × N ↦ TotalSpace.mk' F₀ q.2 (W q.1 q.2)) (p i, y i) :=
    (hp.prodMk_nhds hy).eventually (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hW).mono
      fun _ h ↦ h.mdifferentiableAt one_ne_zero)
  rw [cov.apply_eq_alongMap_snd (hW.mdifferentiableAt one_ne_zero)]
  exact (cov.tendsto_alongMap_apply hW hv').congr' (hWn.mono fun i hi ↦
    congrArg (TotalSpace.mk' F₀ (y i)) (cov.apply_eq_alongMap_snd hi (v i)).symm)

end Tendsto

section Curve

variable [FiniteDimensional ℝ E]

/-- **The covariant derivative along a curve of a time-dependent vector field.** Let `Y_τ` be
vector fields on `M`, regarded as a section along the projection `ℝ × M → M` and differentiable at
`(τ r, c r)`, and let `c` and `τ` be a curve in `M` and a real function, differentiable at `r`. The
covariant derivative along `c` at `r` of the field `ρ ↦ Y_(τ ρ) (c ρ)` is that of `Y` along the
projection on the vector `(τ' r, c' r)`. -/
theorem alongCurve_family_apply_eq_alongMap_snd [IsManifold I 1 M]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {Y : ℝ → ∀ y : M, TangentSpace I y} {c : ℝ → M} {τ : ℝ → ℝ} {r τ' : ℝ}
    (hY : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I.tangent
      (fun q : ℝ × M ↦ (⟨q.2, Y q.1 q.2⟩ : TangentBundle I M)) (τ r, c r))
    (hτ : HasDerivAt τ τ' r) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c r) :
    cov.alongCurve c (fun ρ ↦ Y (τ ρ) (c ρ)) r =
      cov.alongMap (𝓘(ℝ, ℝ).prod I) (Prod.snd : ℝ × M → M) (fun q ↦ Y q.1 q.2) (τ r, c r)
        (τ', curveVelocity I c r) := by
  have hq : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun ρ ↦ (τ ρ, c ρ)) r :=
    hτ.differentiableAt.mdifferentiableAt.prodMk hc
  have hvel := tangentSpaceProdEquiv_curveVelocity_of_hasDerivAt_fst hq hτ
  rw [tangentSpaceProdEquiv_apply] at hvel
  exact ((congrArg _ hvel.symm).trans (cov.alongMap_curveVelocity (f := (Prod.snd : ℝ × M → M))
    (fun q ↦ Y q.1 q.2) hq hY)).symm

variable [IsManifold I ∞ M] [T2Space M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) [ContMDiffCovariantDerivative cov 0]

/-- **Covariant derivatives of a time-dependent vector field along converging curves.** Let `Y_τ` be
vector fields on `M` which form a jointly `C¹` family at `(τ₀, y₀)`, and let `c i` be curves in `M`
and `τ i` real functions, differentiable at `r i` eventually along `l`. If the times `τ i (r i)` and
their derivatives converge to `τ₀` and `a`, and the velocities of the curves `c i` at `r i` converge
in the tangent bundle to `η ∈ T_(y₀) M`, then the covariant derivative along `c i` at `r i` of the
field `r ↦ Y_(τ i r) (c i r)` converges to the covariant derivative of `Y`, as a section along the
projection `ℝ × M → M`, on the vector `(a, η)`. -/
theorem tendsto_alongCurve_family_apply {Y : ℝ → ∀ y : M, TangentSpace I y} {τ₀ : ℝ} {y₀ : M}
    (hY : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun q : ℝ × M ↦ (⟨q.2, Y q.1 q.2⟩ : TangentBundle I M)) (τ₀, y₀))
    {c : ι → ℝ → M} {τ : ι → ℝ → ℝ} {r τ' : ι → ℝ} {a : ℝ} {η : TangentSpace I y₀}
    (hτ : ∀ᶠ i in l, HasDerivAt (τ i) (τ' i) (r i))
    (hc : ∀ᶠ i in l, MDifferentiableAt 𝓘(ℝ, ℝ) I (c i) (r i))
    (hτ₀ : Tendsto (fun i ↦ τ i (r i)) l (𝓝 τ₀)) (hτ' : Tendsto τ' l (𝓝 a))
    (hη : Tendsto (fun i ↦ (⟨c i (r i), curveVelocity I (c i) (r i)⟩ : TangentBundle I M)) l
      (𝓝 ⟨y₀, η⟩)) :
    Tendsto (fun i ↦ (⟨c i (r i), cov.alongCurve (c i) (fun ρ ↦ Y (τ i ρ) (c i ρ)) (r i)⟩ :
        TangentBundle I M)) l
      (𝓝 ⟨y₀, cov.alongMap (𝓘(ℝ, ℝ).prod I) (Prod.snd : ℝ × M → M) (fun q ↦ Y q.1 q.2) (τ₀, y₀)
        (a, η)⟩) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hcy : Tendsto (fun i ↦ c i (r i)) l (𝓝 y₀) :=
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp hη
  -- The velocities `(τ' i, c i')` of the curves `(τ i, c i)` converge in the tangent bundle.
  have hτT : Tendsto (fun i ↦ (⟨τ i (r i), τ' i⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) l (𝓝 ⟨τ₀, a⟩) :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.tendsto (τ₀, a)).comp
      (hτ₀.prodMk_nhds hτ')
  have hv : Tendsto (fun i ↦ (⟨(τ i (r i), c i (r i)), (τ' i, curveVelocity I (c i) (r i))⟩ :
      TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) l (𝓝 ⟨(τ₀, y₀), (a, η)⟩) :=
    ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I) (M' := M)
      (n := 0)).continuous.tendsto (⟨τ₀, a⟩, ⟨y₀, η⟩)).comp (hτT.prodMk_nhds hη)
  refine (cov.tendsto_alongMap_apply hY hv).congr' ?_
  filter_upwards [hτ, hc, (hτ₀.prodMk_nhds hcy).eventually
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hY)] with i hτi hci hYi
  exact congrArg (TotalSpace.mk' E (c i (r i)))
    (cov.alongCurve_family_apply_eq_alongMap_snd (hYi.mdifferentiableAt one_ne_zero) hτi hci).symm

end Curve

end CovariantDerivative
