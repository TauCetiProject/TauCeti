/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
public import TauCeti.Topology.FiberBundle.Trivialization

/-!
# The covariant derivative induced on an associated vector bundle

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`
(`TauCeti.PrincipalBundle.IsConnectionForm`), and let `G` act smoothly and linearly on a
finite-dimensional real normed space `F`. The connection induces a covariant derivative on the
associated vector bundle `V = P ×_G F` (`TauCeti.AssociatedBundle`): a section of `V` that reads
`σ = [s, u]` in a local section `s` of `P`, with `u : B → F`, has covariant derivative

`∇σ = [s, du + (s^* A)_F u]`,

where `s^* A` is the local potential of `A` along `s`, a one-form on `B` with values in the Lie
algebra `𝔤`, and `ξ ↦ ξ_F` is the infinitesimal action of `𝔤` on `F`
(`TauCeti.fundamentalLinearMap`). This is the local expression `∇ = d + ρ_*(A)` of the induced
connection.

The covariant derivative `TauCeti.AssociatedBundle.covariantDerivative A` is built point by point
from the preferred charts: at `x` it differentiates the coordinates of a section in the preferred
trivialization of `V` at `x` and adds the infinitesimal action of the local potential of `A` along
the preferred section of `P` at `x`, the point with coordinate `1` in the preferred trivialization
of `P`. Since adding a one-form with values in the endomorphisms of `V` to a covariant derivative
gives a covariant derivative, this is a covariant derivative in the sense of Mathlib's
`CovariantDerivative`.

The main theorem, `TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`, is that
the local expression holds along every local section `s` of `P` differentiable at `x`, not only
along the preferred ones. Writing `s = s₀ g` with `s₀` the preferred section and `g` a map into
`G`, the coordinate of `σ` in the preferred chart is `g u`; the Leibniz rule for the action
(`TauCeti.mvfderiv_smul_apply_eq_smul_add_fundamentalLinearMap`) and the transformation law
`s^* A = Ad(g⁻¹) (s₀^* A) + g^* θ` of the local potentials
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_op_smul_apply_sub_mpullback_apply`) turn the
expression in the preferred chart into the one along `s`, the two terms `g^* θ` cancelling and the
adjoint action being absorbed by the equivariance `g ξ_F = (Ad_g ξ)_F g` of the infinitesimal
action (`TauCeti.smul_fundamentalLinearMap`). In particular the covariant derivative does not depend
on the preferred charts, only on `A`.

## Main definitions

* `TauCeti.AssociatedBundle.covariantDerivative A`: the covariant derivative on `P ×_G F` induced
  by the connection form `A`.

## Main results

* `TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`: the local expression
  `∇[s, u] = [s, du + (s^* A)_F u]` along every local section `s` of `P`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.8 and §11.10 (connections induced on associated bundles, and their covariant derivatives).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (covariant differentiation on associated vector bundles).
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

/-! ### The local data in the preferred charts -/

variable (G P) in
/-- The preferred local section of `P` at `x`: the point over `y` with coordinate `1` in the
preferred trivialization of `P` at `x`, as a map into the charted total space. -/
private def preferredSection (x y : B) : ManifoldTotalSpace G P :=
  letI := fun b ↦ nonempty_fiber_of_nonempty G P b
  ManifoldTotalSpace.homeomorph G P ⟨y, (trivializationAt G P x).symm y 1⟩

/-- The local potential of a `𝔤`-valued one-form `A` along the preferred section of `P` at `x`,
at the point `x`, as a linear map on the tangent space. -/
private def localPotential (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (x : B) :
    EB →L[ℝ] EG :=
  ((ContinuousAlternatingMap.ofSubsingleton ℝ _ EG (0 : Fin 1)).symm
    (A.val (preferredSection G P x x))).comp
      (mfderiv IB (IB.prod IG) (preferredSection G P x) x)

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
private theorem localPotential_apply (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (x : B) (v : TangentSpace IB x) :
    localPotential A x v =
      mpullback (F := EG) IB (IB.prod IG) (preferredSection G P x) A.val x ![v] := by
  rw [mpullback_apply_one]
  -- The one-form read as a linear map takes `w` to its value on the one-element family `![w]`.
  exact (ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply ℝ _ EG (0 : Fin 1) _ _).trans
    (congrArg _ (funext fun i ↦ by fin_cases i; rfl))

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DistribMulAction G F] [SMulCommClass G ℝ F] [ContinuousSMul G F]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F]

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] in
variable (G IG) in
/-- The derivative at the identity of the orbit map `g ↦ g • f` of `f : F`, the linear map
`ξ ↦ ξ_F f` on the Lie algebra. -/
private def orbitDeriv (f : F) : EG →L[ℝ] F :=
  mvfderiv IG (fun g : G ↦ g • f) 1

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [FiniteDimensional ℝ F] [ContinuousSMul G F] in
private theorem orbitDeriv_apply (f : F) (ξ : EG) :
    orbitDeriv G IG f ξ = fundamentalLinearMap IG G F ξ f :=
  (fundamentalLinearMap_apply ξ f).symm

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- For a linear map `a : EB → 𝔤`, the map `f ↦ (v ↦ (a v)_F f)` sending a vector of `F` to the
infinitesimal action on it of the Lie algebra elements `a v`. -/
private def potentialAction (a : EB →L[ℝ] EG) : F →L[ℝ] EB →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    { toFun f := (orbitDeriv G IG f).comp a
      map_add' f f' := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, add_apply, orbitDeriv_apply, map_add]
      map_smul' c f := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, smul_apply, orbitDeriv_apply, map_smul,
          RingHom.id_apply] }

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [ContinuousSMul G F] in
private theorem potentialAction_apply_apply (a : EB →L[ℝ] EG) (f : F) (v : EB) :
    potentialAction (G := G) (IG := IG) a f v = fundamentalLinearMap IG G F (a v) f :=
  orbitDeriv_apply f (a v)

/-- The zeroth-order term of the induced covariant derivative at `x`: the infinitesimal action of
the local potential along the preferred section, read in the preferred chart of `V` at `x`. -/
private def connectionTerm (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (x : B) :
    AssociatedBundle G P F x →L[ℝ] TangentSpace IB x →L[ℝ] AssociatedBundle G P F x :=
  ((ContinuousLinearMap.postcomp (E := EB)
      ((trivializationAt F (AssociatedBundle G P F) x).symmL ℝ x)).comp
    (potentialAction (G := G) (IG := IG) (localPotential A x))).comp
    ((trivializationAt F (AssociatedBundle G P F) x).continuousLinearMapAt ℝ x)

private theorem connectionTerm_apply_apply
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (x : B)
    (w : AssociatedBundle G P F x) (v : TangentSpace IB x) :
    connectionTerm A x w v = (trivializationAt F (AssociatedBundle G P F) x).symmL ℝ x
      (fundamentalLinearMap IG G F (localPotential A x v)
        ((trivializationAt F (AssociatedBundle G P F) x).continuousLinearMapAt ℝ x w)) :=
  congrArg _ (potentialAction_apply_apply _ _ _)

/-! ### The induced covariant derivative -/

/-- The **covariant derivative induced by a connection form** `A` on the associated vector bundle
`P ×_G F`. At `x` it differentiates the coordinates of a section in the preferred trivialization
at `x` and adds the infinitesimal action of the local potential of `A` along the preferred section
of `P` at `x`. When `A` is a connection form, it is `∇[s, u] = [s, du + (s^* A)_F u]` along every
local section `s` of `P` (`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`),
so it does not depend on the preferred charts. -/
def covariantDerivative (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    CovariantDerivative IB F (AssociatedBundle G P F) where
  toFun σ x :=
    letI := fun b ↦ nonempty_fiber_of_nonempty G P b
    letI := contMDiffVectorBundle (𝕜 := ℝ) (n := 1) (G := G) (F := F) (P := P) (IB := IB) IG
    Manifold.frameCovariantDerivative IB (Module.finBasis ℝ F)
      (trivializationAt F (AssociatedBundle G P F) x) σ x + connectionTerm A x (σ x)
  isCovariantDerivativeOnUniv := by
    have := fun b ↦ nonempty_fiber_of_nonempty G P b
    have := contMDiffVectorBundle (𝕜 := ℝ) (n := 1) (G := G) (F := F) (P := P) (IB := IB) IG
    -- At `x`, this is the flat derivative of the frame of the chart at `x` plus a one-form with
    -- values in the endomorphisms, a covariant derivative over the base set of that chart.
    have h (x : B) := (Manifold.isCovariantDerivativeOn_frameCovariantDerivative (I := IB)
      (Module.finBasis ℝ F) (e := trivializationAt F (AssociatedBundle G P F) x)).add_one_form
        (connectionTerm A)
    exact ⟨fun hσ hσ' _ ↦ (h _).add hσ hσ' (FiberBundle.mem_baseSet_trivializationAt' _),
      fun hσ hg _ ↦ (h _).leibniz hσ hg (FiberBundle.mem_baseSet_trivializationAt' _)⟩

private theorem covariantDerivative_apply
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (σ : ∀ y, AssociatedBundle G P F y) (x : B) :
    letI := contMDiffVectorBundle (𝕜 := ℝ) (n := 1) (G := G) (F := F) (P := P) (IB := IB) IG
    covariantDerivative A σ x = Manifold.frameCovariantDerivative IB (Module.finBasis ℝ F)
      (trivializationAt F (AssociatedBundle G P F) x) σ x + connectionTerm A x (σ x) :=
  (rfl)

/-! ### The local expression along a local section -/

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B]
  [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The coordinate of a differentiable local section of `P` in the preferred trivialization at `x`
is differentiable at `x`. -/
private theorem mdifferentiableAt_trivializationAt_snd [ContMDiffFiberBundle 1 G P IB IG]
    {s : ∀ y, P y} {x : B}
    (hs : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x) :
    MDifferentiableAt IB IG (fun y ↦ (trivializationAt G P x ⟨y, s y⟩).2) x := by
  have h := (ManifoldTotalSpace.contMDiffAt_fiberCoord (n := 1) (IB := IB) (IF := IG)
    (b₀ := x) (x := ManifoldTotalSpace.homeomorph G P ⟨x, s x⟩)
    (by simpa using mem_baseSet_trivializationAt G P x)).mdifferentiableAt one_ne_zero
  exact (h.comp x hs).congr_of_eventuallyEq (.of_forall fun y ↦ by simp)

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Near `x`, a local section of `P` is the preferred section at `x` times its coordinate in the
preferred trivialization at `x`. -/
private theorem eventuallyEq_op_smul_preferredSection (s : ∀ y, P y) (x : B) :
    (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) =ᶠ[𝓝 x]
      fun y ↦ op (trivializationAt G P x ⟨y, s y⟩).2 • preferredSection G P x y := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt G P x)] with y hy
  rw [preferredSection, ManifoldTotalSpace.smul_homeomorph]
  congr 2
  rw [← (trivializationAt G P x).symm_apply_mul hy, one_mul,
    (trivializationAt G P x).symm_apply_apply_mk hy]

/-- **The local potential along a local section.** For a connection form `A` and a local section
`s = s₀ g` of `P` differentiable at `x`, with `s₀` the preferred section at `x`,
`s^* A - g^* θ = Ad(g⁻¹) (s₀^* A)`. -/
private theorem mpullback_apply_sub_mpullback_apply
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {s : ∀ y, P y} {x : B}
    (hs : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x) (v : TangentSpace IB x) :
    mpullback (F := EG) IB (IB.prod IG)
        (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![v] -
      mpullback (F := EG) IB IG (fun y ↦ (trivializationAt G P x ⟨y, s y⟩).2)
        (leftMaurerCartanForm IG G).val x ![v] =
      Lie.adjointContinuousLinearMap (I := IG) (trivializationAt G P x ⟨x, s x⟩).2⁻¹
        (localPotential A x v) := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have hs₀ : MDifferentiableAt IB (IB.prod IG) (preferredSection G P x) x :=
    (ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm (n := 1) (IB := IB)
      (IF := IG) x (1 : G)).mdifferentiableAt one_ne_zero
  have h := hA.mpullback_op_smul_apply_sub_mpullback_apply hs₀
    (mdifferentiableAt_trivializationAt_snd (IG := IG) hs) v
  rwa [← (eventuallyEq_op_smul_preferredSection s x).mpullback_eq, ← localPotential_apply] at h

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] in
/-- The flat derivative of a section `σ = [s, u]` in the preferred frame at `x` is the derivative of
its coordinate `g u`, where `g` is the coordinate of `s` in the preferred trivialization of `P`. -/
private theorem frameCovariantDerivative_apply_eq {s : ∀ y, P y} {u : B → F}
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hs : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x)
    (hu : MDifferentiableAt IB 𝓘(ℝ, F) u x) (hσ : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (u y))
    (v : TangentSpace IB x) :
    letI := contMDiffVectorBundle (𝕜 := ℝ) (n := 1) (G := G) (F := F) (P := P) (IB := IB) IG
    Manifold.frameCovariantDerivative IB (Module.finBasis ℝ F)
        (trivializationAt F (AssociatedBundle G P F) x) σ x v =
      (trivializationAt F (AssociatedBundle G P F) x).symmL ℝ x
        (mvfderiv IB (fun y ↦ (trivializationAt G P x ⟨y, s y⟩).2 • u y) x v) := by
  let := contMDiffVectorBundle (𝕜 := ℝ) (n := 1) (G := G) (F := F) (P := P) (IB := IB) IG
  have hxV : x ∈ (trivializationAt F (AssociatedBundle G P F) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have hact : MDifferentiableAt (IG.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) (fun p : G × F ↦ p.1 • p.2)
      ((trivializationAt G P x ⟨x, s x⟩).2, u x) :=
    (ContMDiffSMul.contMDiff_smul (I := IG) (I' := 𝓘(ℝ, F)) (n := 1)).mdifferentiableAt
      one_ne_zero
  have hgu := hact.comp x ((mdifferentiableAt_trivializationAt_snd hs).prodMk hu)
  -- Near `x`, the coordinates of `σ` in the frame of the chart are those of `g u`.
  have hcoeff (i : Fin (Module.finrank ℝ F)) :
      (fun y ↦ (trivializationAt F (AssociatedBundle G P F) x).localFrameCoeff IB
        (Module.finBasis ℝ F) i y (σ y)) =ᶠ[𝓝 x]
      fun y ↦ (Module.finBasis ℝ F).coord i ((trivializationAt G P x ⟨y, s y⟩).2 • u y) := by
    filter_upwards [hσ, (trivializationAt G P x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt G P x)] with y hyσ hy
    have hfy : (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2 =
        (trivializationAt G P x ⟨y, s y⟩).2 • u y := by
      rw [hyσ, trivializationAt_mk_snd hy]
    rw [Trivialization.localFrameCoeff_eq_coeff _ (by rwa [baseSet_trivializationAt]),
      Module.Basis.coord_apply]
    simp only [hfy]
  rw [Manifold.frameCovariantDerivative_eq_symmL_comp _ hgu.hasMFDerivAt hcoeff hxV]
  -- `mvfderiv` is `mfderiv` read in the model space `F`.
  rfl

/-- **The local expression of the induced covariant derivative.** Let `A` be a connection form,
`s` a local section of `P` and `u : B → F` a function, both differentiable at `x`, and let the
section `σ` of the associated bundle be `[s, u]` near `x`. Then

`∇σ x v = [s x, du v + (s^* A v)_F (u x)]`,

where `s^* A` is the local potential of `A` along `s` and `ξ_F` the infinitesimal action of the Lie
algebra on `F`: along every local section of `P`, the induced connection is `d + ρ_*(A)`. -/
theorem covariantDerivative_apply_of_eventuallyEq_mk
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {s : ∀ y, P y} {u : B → F}
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hs : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x)
    (hu : MDifferentiableAt IB 𝓘(ℝ, F) u x) (hσ : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (u y))
    (v : TangentSpace IB x) :
    covariantDerivative A σ x v =
      mk G (s x) (mvfderiv IB u x v + fundamentalLinearMap IG G F
        (mpullback (F := EG) IB (IB.prod IG)
          (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![v]) (u x)) := by
  have hx := mem_baseSet_trivializationAt G P x
  have hxV : x ∈ (trivializationAt F (AssociatedBundle G P F) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  -- `g` is the coordinate of `s` in the preferred trivialization of `P` at `x`.
  set g : B → G := fun y ↦ (trivializationAt G P x ⟨y, s y⟩).2
  have hg : MDifferentiableAt IB IG g x := mdifferentiableAt_trivializationAt_snd hs
  -- Both sides read in the preferred chart of the associated bundle at `x`.
  rw [covariantDerivative_apply, add_apply, frameCovariantDerivative_apply_eq hs hu hσ,
    connectionTerm_apply_apply, Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hxV,
    hσ.self_of_nhds, trivializationAt_mk_snd hx, mk_eq_symmL (𝕜 := ℝ) hx, ← map_add]
  congr 1
  -- The infinitesimal action is additive in the Lie algebra element.
  have hsplit : fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![v]) =
      fundamentalLinearMap IG G F (Lie.adjointContinuousLinearMap (g x)⁻¹ (localPotential A x v)) +
        fundamentalLinearMap IG G F (mfderiv IG IG ((g x)⁻¹ * ·) (g x) (mfderiv IB IG g x v)) := by
    have h := mpullback_apply_sub_mpullback_apply hA hs v
    rw [mpullback_apply_one (f := g), leftMaurerCartanForm_apply] at h
    rw [eq_add_of_sub_eq h]
    exact map_add _ _ _
  -- The Leibniz rule for `g u` produces the term `θ (dg)` of the transformation law, and the
  -- equivariance of the infinitesimal action absorbs the adjoint action.
  rw [mvfderiv_smul_apply_eq_smul_add_fundamentalLinearMap hg hu, hsplit, LinearMap.add_apply,
    smul_add, smul_add, smul_add]
  set a : GroupLieAlgebra IG G := localPotential A x v
  rw [smul_fundamentalLinearMap (g x) (Lie.adjointContinuousLinearMap (g x)⁻¹ a),
    Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv]
  abel

end TauCeti.AssociatedBundle
