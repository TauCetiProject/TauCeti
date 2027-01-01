/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.CliffordCompatible
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
public import TauCeti.Topology.FiberBundle.Trivialization
public import TauCeti.Topology.VectorBundle.Associated.Bilinear
public import TauCeti.Topology.VectorBundle.Associated.LinearMap
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap

/-!
# The covariant derivative induced on an associated vector bundle

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`
(`TauCeti.PrincipalBundle.IsConnectionForm`), and let `G` act smoothly and linearly on a
finite-dimensional real normed space `F`. The connection induces a covariant derivative on the
associated vector bundle `V = P ×_G F` (`TauCeti.AssociatedBundle`): a section of `V` that reads
`σ = [s, u]` in a local section `s` of `P`, with `u : B → F`, both differentiable, has covariant
derivative

`∇σ = [s, du + (s^* A)_F u]`,

where `s^* A` is the local potential of `A` along `s`, a one-form on `B` with values in the Lie
algebra `𝔤`, and `ξ ↦ ξ_F` is the infinitesimal action of `𝔤` on `F`
(`TauCeti.fundamentalLinearMap`). This is the local expression `∇ = d + ρ_*(A)` of the induced
connection.

The covariant derivative `TauCeti.AssociatedBundle.covariantDerivative A` is built point by point
from the preferred charts: at `x` it differentiates the coordinates of a section in the preferred
trivialization of `V` at `x` and adds the infinitesimal action of the local potential of `A` along
the preferred section of `P` at `x` (`TauCeti.PrincipalBundle.preferredSection`), the point with
coordinate `1` in the preferred trivialization of `P`. Since adding a one-form with values in the
endomorphisms of `V` to a covariant derivative gives a covariant derivative, this is a covariant
derivative in the sense of Mathlib's `CovariantDerivative`.

The main theorem, `TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`, is that
the local expression holds along every local section `s` of `P` differentiable at `x`, not only
along the preferred ones. Writing `s = s₀ g` with `s₀` the preferred section and `g` a map into
`G`, the coordinate of `σ` in the preferred chart is `g u`; the Leibniz rule for the action
(`TauCeti.mvfderiv_smul_apply_eq_smul_add_fundamentalLinearMap`) and the transformation law
`s^* A = Ad(g⁻¹) (s₀^* A) + g^* θ` of the local potentials
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_apply_sub_mpullback_apply`) turn the
expression in the preferred chart into the one along `s`, the two terms `g^* θ` cancelling and the
adjoint action being absorbed by the equivariance `g ξ_F = (Ad_g ξ)_F g` of the infinitesimal
action (`TauCeti.smul_fundamentalLinearMap`). In particular, on sections that are locally `[s, u]`
with `s` and `u` differentiable at `x`, the value at `x` of the covariant derivative does not depend
on the preferred charts, only on the connection form `A`.

**Compatibility with the structure of the representation.** In the preferred chart at `x` the
induced covariant derivative of a section with coordinate `u` is `du + ξ_F u`, with `ξ` the local
potential at `x`. Equivariant operations on the model therefore pass to the induced connections.

* For a continuous real-linear map `L : F₁ → F₂` between representations that is equivariant, and
  the induced map `L_x` on the associated fibres (`TauCeti.AssociatedBundle.continuousLinearMap`),
  the connections induced by the same `A` satisfy `∇(L σ) = L_x (∇σ)`
  (`TauCeti.AssociatedBundle.covariantDerivative_continuousLinearMap`): in the chart, `L` commutes
  with the derivative of the coordinate and, by equivariance, with the infinitesimal action
  (`ContinuousLinearMap.map_fundamentalLinearMap`). Only real linearity is used, so `L` may be
  conjugate-linear between complex representations.
* For a continuous bilinear map `β : F₁ × F₂ → F₃` between representations that is equivariant,
  `β (g • v) (g • w) = g • β v w`, and the induced operation `β_x` on the associated fibres
  (`TauCeti.AssociatedBundle.bilinearMap`), the connections induced by the same `A` satisfy the
  Leibniz rule `∇(β(σ, τ)) = β_x(∇σ, τ) + β_x(σ, ∇τ)`
  (`TauCeti.AssociatedBundle.covariantDerivative_bilinearMap`). In the chart this is the product
  rule for `β(u₁, u₂)` and the Leibniz rule of the infinitesimal action on the values of `β`
  (`ContinuousLinearMap.fundamentalLinearMap_apply_apply_eq_add`). For `F₃ = F₂` it says that the
  connection induced on `P ×_G F₂` is Clifford compatible with the multiplication induced by `β`
  and the connection induced on `P ×_G F₁`
  (`TauCeti.AssociatedBundle.isCliffordCompatible_covariantDerivative`), as the spin connection
  of a `Spinᶜ` structure is with the Clifford multiplication of vectors on spinors.
* If `G` acts linearly for a field of scalars `𝕜` over `ℝ`, as for a complex representation, then
  the induced covariant derivative is `𝕜`-linear, `∇(c • σ) = c • ∇σ`
  (`TauCeti.AssociatedBundle.covariantDerivative_const_smul`), because so are the charts and the
  infinitesimal action (`TauCeti.fundamentalLinearMap_apply_smul`).
* For a vector `v` of `F` fixed by `G`, the section `b ↦ [p, v]` of `P ×_G F`
  (`TauCeti.AssociatedBundle.fixedPointSection`) is parallel,
  `∇[p, v] = 0` (`TauCeti.AssociatedBundle.covariantDerivative_fixedPointSection`): in the chart its
  coordinate is constant, and the Lie algebra acts trivially on `v`
  (`TauCeti.fundamentalVectorField_eq_zero_of_forall_smul_eq`). Through the
  Leibniz rule above, multiplication by such a section commutes with the induced connection
  (`TauCeti.AssociatedBundle.covariantDerivative_bilinearMap_fixedPointSection`).
* Translating `A` by the pullback `π^* a` of a `𝔤`-valued one-form on the base whose values act on
  `F` by scalars, as central elements do, translates the induced connection by those scalars:
  `∇^(A + π^* a)_v σ = ∇^A_v σ + c σ` when `(a v)_F = c`
  (`TauCeti.AssociatedBundle.covariantDerivative_add_mpullback_proj_apply`). The local potential of
  `π^* a` along the preferred section is `a`, since that section is a section of the projection.

None of these uses that `A` is a connection form: they hold for the covariant derivative induced
by any one-form with values in the Lie algebra.

## Main definitions

* `TauCeti.AssociatedBundle.covariantDerivative A`: the covariant derivative on `P ×_G F` induced
  by the connection form `A`.

## Main results

* `TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`: the local expression
  `∇[s, u] = [s, du + (s^* A)_F u]` at `x`, for every local section `s` of `P` and `u : B → F`
  differentiable at `x`.
* `TauCeti.AssociatedBundle.exists_eventually_eq_mk_symm_one_covariantDerivative_eq`: a section
  differentiable at `x` and its covariant derivative, read in the preferred section of `P` at `x`.
* `TauCeti.AssociatedBundle.covariantDerivative_bilinearMap`: the Leibniz rule for an equivariant
  bilinear map.
* `TauCeti.AssociatedBundle.covariantDerivative_continuousLinearMap`: the induced connections
  commute with an equivariant real-linear map.
* `TauCeti.AssociatedBundle.hom_continuousLinearMap_eq_zero`: equivariant linear maps are parallel.
* `TauCeti.AssociatedBundle.isCliffordCompatible_covariantDerivative`: the induced connections are
  Clifford compatible with an equivariant multiplication.
* `TauCeti.AssociatedBundle.covariantDerivative_const_smul`: the induced connection is linear over
  the scalars of the representation.
* `TauCeti.AssociatedBundle.covariantDerivative_add_mpullback_proj_apply`: translating `A` by the
  pullback of a form on the base acting by scalars translates the induced connection.
* `TauCeti.AssociatedBundle.covariantDerivative_fixedPointSection`: the sections of fixed vectors
  are parallel.
* `TauCeti.AssociatedBundle.covariantDerivative_bilinearMap_fixedPointSection`: multiplication by
  the section of a fixed vector commutes with the induced connection.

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

open PrincipalBundle (localPotential localPotential_apply)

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
of `P` at `x`. When `A` is a connection form, it is `∇[s, u] = [s, du + (s^* A)_F u]` at `x` for
every local section `s` of `P` and `u : B → F` differentiable at `x`
(`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`), so on such sections its
value at `x` does not depend on the preferred charts. -/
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
  have hact : MDifferentiableAt (IG.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) (fun p : G × F ↦ p.1 • p.2)
      ((trivializationAt G P x ⟨x, s x⟩).2, u x) :=
    (ContMDiffSMul.contMDiff_smul (I := IG) (I' := 𝓘(ℝ, F)) (n := 1)).mdifferentiableAt
      one_ne_zero
  have hgu := hact.comp x
    ((ManifoldTotalSpace.mdifferentiableAt_trivializationAt_snd hs).prodMk hu)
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
  rw [Manifold.frameCovariantDerivative_eq_symmL_comp _ hgu.hasMFDerivAt hcoeff]
  simp only [Function.comp_def, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]
  exact ContinuousLinearMap.comp_apply _ _ v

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
  have hg : MDifferentiableAt IB IG g x :=
    ManifoldTotalSpace.mdifferentiableAt_trivializationAt_snd hs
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
    have h := hA.mpullback_apply_sub_mpullback_apply hs v
    rw [← localPotential_apply, mpullback_apply_one (f := g), leftMaurerCartanForm_apply] at h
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

/-! ### The covariant derivative in the preferred chart -/

/-- The induced covariant derivative of a section whose coordinate in the preferred chart of the
associated bundle at `x` agrees near `x` with a map `u : B → F` differentiable at `x`: it is the
derivative of `u` plus the infinitesimal action of the local potential on `u x`, read back through
that chart. -/
private theorem covariantDerivative_apply_eq_symmL
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    {σ : ∀ y, AssociatedBundle G P F y} {u : B → F} {x : B}
    (hu : MDifferentiableAt IB 𝓘(ℝ, F) u x)
    (hσ : ∀ᶠ y in 𝓝 x, (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2 = u y)
    (v : TangentSpace IB x) :
    covariantDerivative A σ x v =
      (trivializationAt F (AssociatedBundle G P F) x).symmL ℝ x
        (mvfderiv IB u x v + fundamentalLinearMap IG G F (localPotential A x v) (u x)) := by
  let := contMDiffVectorBundle (𝕜 := ℝ) (n := 1) (G := G) (F := F) (P := P) (IB := IB) IG
  have hxV : x ∈ (trivializationAt F (AssociatedBundle G P F) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  -- Near `x`, the coefficients of `σ` in the frame of the chart are those of `u`.
  have hcoeff (i : Fin (Module.finrank ℝ F)) :
      (fun y ↦ (trivializationAt F (AssociatedBundle G P F) x).localFrameCoeff IB
        (Module.finBasis ℝ F) i y (σ y)) =ᶠ[𝓝 x]
      fun y ↦ (Module.finBasis ℝ F).coord i (u y) := by
    filter_upwards [hσ, (trivializationAt F (AssociatedBundle G P F) x).open_baseSet.mem_nhds hxV]
      with y hyσ hy
    rw [Trivialization.localFrameCoeff_eq_coeff _ hy, Module.Basis.coord_apply, hyσ]
  rw [covariantDerivative_apply, add_apply,
    Manifold.frameCovariantDerivative_eq_symmL_comp _ hu.hasMFDerivAt hcoeff,
    connectionTerm_apply_apply, Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hxV,
    hσ.self_of_nhds, map_add, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
  -- The first term is the composite of the chart inverse with the derivative, evaluated at `v`.
  rfl

/-- **A section in the preferred frame.** A section `σ` of `P ×_G F` differentiable at `x` is
`[s, a]` near `x`, with `s` the preferred section of `P` at `x` and `a` differentiable at `x`. Its
covariant derivative at `x` is then `∇^A_v σ = [s x, da(v) + ξ_F (a x)]`, where `ξ = (s^* A)(v)`
is the local potential of `A` along `s`. Along the preferred section this holds for every one-form
`A`; for a connection form it holds along every local section
(`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`). -/
theorem exists_eventually_eq_mk_symm_one_covariantDerivative_eq [∀ b, Nonempty (P b)]
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x) :
    ∃ a : B → F, MDifferentiableAt IB 𝓘(ℝ, F) a x ∧
      (∀ᶠ y in 𝓝 x, σ y = mk G ((trivializationAt G P x).symm y 1) (a y)) ∧
      ∀ v : TangentSpace IB x, covariantDerivative A σ x v =
        mk G ((trivializationAt G P x).symm x 1) (mvfderiv IB a x v + fundamentalLinearMap IG G F
          (mpullback (F := EG) IB (IB.prod IG) (fun y ↦
            ManifoldTotalSpace.homeomorph G P ⟨y, (trivializationAt G P x).symm y 1⟩) A.val x ![v])
          (a x)) := by
  have hx := mem_baseSet_trivializationAt G P x
  have ha := (mdifferentiableAt_section_iff IB σ).1 hσ
  refine ⟨_, ha, eventually_eq_mk_symm_one_trivializationAt_snd hx σ, fun v ↦ ?_⟩
  -- The preferred section has coordinate `1` in the preferred trivialization of `P`.
  rw [covariantDerivative_apply_eq_symmL A ha (.of_forall fun _ ↦ rfl), localPotential_apply,
    PrincipalBundle.preferredSection_def, mk_eq_symmL (𝕜 := ℝ) hx,
    Trivialization.apply_mk_symm _ hx, one_smul]

/-! ### Complex linearity -/

omit [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffSMul IG 𝓘(ℝ, F) 1 G F] in
/-- The inverse at `x` of the chart of the associated bundle at `x` commutes with the scalars `𝕜`
of the representation when `G` acts `𝕜`-linearly, since the charts are then `𝕜`-linear. -/
theorem trivializationAt_symmL_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass G 𝕜 F] (x : B) (c : 𝕜) (f : F) :
    (trivializationAt F (AssociatedBundle G P F) x).symmL ℝ x (c • f) =
      c • (trivializationAt F (AssociatedBundle G P F) x).symmL ℝ x f := by
  have : (trivializationAt F (AssociatedBundle G P F) x).IsLinear 𝕜 := by
    rw [trivializationAt_eq_localTriv]
    exact localTriv_isLinear x
  set e := trivializationAt F (AssociatedBundle G P F) x
  have hxV : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  rw [e.symmL_apply hxV, e.symmL_apply hxV, ← e.symmₗ_apply (R := 𝕜) hxV,
    ← e.symmₗ_apply (R := 𝕜) hxV, map_smul]

/-- **The induced covariant derivative is linear over the scalars of the representation.** If `G`
acts linearly on `F` for a field of scalars `𝕜` over `ℝ`, then `∇(c • σ) = c • ∇σ` at every point
where `σ` is differentiable. For a complex representation, such as the spinor representation of
`Spinᶜ`, the induced connection is complex linear. -/
theorem covariantDerivative_const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [SMulCommClass G 𝕜 F]
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x) (c : 𝕜)
    (v : TangentSpace IB x) :
    covariantDerivative A (fun y ↦ c • σ y) x v = c • covariantDerivative A σ x v := by
  -- The charts of the associated bundle are `𝕜`-linear, since `G` acts `𝕜`-linearly.
  have : (trivializationAt F (AssociatedBundle G P F) x).IsLinear 𝕜 := by
    rw [trivializationAt_eq_localTriv]
    exact localTriv_isLinear x
  set e := trivializationAt F (AssociatedBundle G P F) x
  have hxV : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hcoord : ∀ᶠ y in 𝓝 x, (e ⟨y, c • σ y⟩).2 = c • (e ⟨y, σ y⟩).2 := by
    filter_upwards [e.open_baseSet.mem_nhds hxV] with y hy
    have h := e.coe_linearMapAt_of_mem (R := 𝕜) hy
    rw [← congrFun h, ← congrFun h, map_smul]
  have hu : MDifferentiableAt IB 𝓘(ℝ, F) (fun y ↦ (e ⟨y, σ y⟩).2) x :=
    (mdifferentiableAt_section_iff IB σ).1 hσ
  have hcu : MDifferentiableAt IB 𝓘(ℝ, F) (fun y ↦ c • (e ⟨y, σ y⟩).2) x :=
    ((c • ContinuousLinearMap.id 𝕜 F).restrictScalars ℝ).mdifferentiableAt.comp x hu
  rw [covariantDerivative_apply_eq_symmL A hcu hcoord,
    covariantDerivative_apply_eq_symmL A hu (.of_forall fun _ ↦ rfl), mvfderiv_const_smul hu,
    smul_apply]
  set ξ : GroupLieAlgebra IG G := localPotential A x v
  rw [fundamentalLinearMap_apply_smul, ← smul_add, trivializationAt_symmL_smul]

/-! ### Translation by a scalar form pulled back from the base -/

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The local potential of a sum of forms is the sum of their local potentials. -/
private theorem localPotential_add
    (A η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (x : B) (v : TangentSpace IB x) :
    localPotential (A + η) x v = localPotential A x v + localPotential η x v := by
  rw [localPotential_apply, localPotential_apply, localPotential_apply, Submodule.coe_add,
    map_add, Pi.add_apply, add_apply]

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The local potential of the pullback `π^* a` of a form on the base is `a` itself, since the
preferred section is a section of the projection. -/
private theorem localPotential_mpullback_proj (a : SmoothForm IB B EG 1) (x : B)
    (v : TangentSpace IB x) :
    localPotential (SmoothForm.mpullback (ManifoldTotalSpace.proj G P)
      (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a) x v = a.val x ![v] := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have hsec : ManifoldTotalSpace.proj G P ∘ PrincipalBundle.preferredSection G P x = id := by
    funext y
    rw [Function.comp_apply, PrincipalBundle.preferredSection_def,
      ManifoldTotalSpace.proj_homeomorph, id]
  rw [localPotential_apply, SmoothForm.coe_mpullback,
    ← mpullback_comp_at (PrincipalBundle.mdifferentiableAt_preferredSection x)
      ((ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).mdifferentiableAt (by simp)),
    hsec, mpullback_id]

/-- **Translating a connection by a scalar form.** Let `a` be a `𝔤`-valued one-form on the base
whose value on `v ∈ T_x B` acts on `F` as multiplication by a scalar `c`, as a central element of
`𝔤` does on an irreducible representation, and let `G` act `𝕜`-linearly on `F`. Then translating
the form `A` on `P` by the pullback `π^* a` translates the induced covariant derivative by `c`:

`∇^(A + π^* a)_v σ = ∇^A_v σ + c σ(x)`.

For a Hermitian line bundle this is the familiar `∇^(A + a) = ∇^A + a`. -/
theorem covariantDerivative_add_mpullback_proj_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass G 𝕜 F]
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (a : SmoothForm IB B EG 1)
    (σ : ∀ y, AssociatedBundle G P F y) {x : B} (v : TangentSpace IB x) {c : 𝕜}
    (hc : ∀ f : F, fundamentalLinearMap IG G F (a.val x ![v] : GroupLieAlgebra IG G) f = c • f) :
    covariantDerivative (A + SmoothForm.mpullback (ManifoldTotalSpace.proj G P)
        (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a) σ x v =
      covariantDerivative A σ x v + c • σ x := by
  -- The flat parts agree; the connection terms differ by the action of `a x v`.
  rw [covariantDerivative_apply, covariantDerivative_apply, add_apply, add_apply, add_assoc,
    connectionTerm_apply_apply, connectionTerm_apply_apply, localPotential_add,
    localPotential_mpullback_proj]
  -- The infinitesimal action is additive in the Lie algebra element, read in the model space.
  have hsplit : fundamentalLinearMap IG G F (localPotential A x v + a.val x ![v]) =
      fundamentalLinearMap IG G F (localPotential A x v) +
        fundamentalLinearMap IG G F (a.val x ![v] : GroupLieAlgebra IG G) :=
    map_add _ _ _
  rw [hsplit, LinearMap.add_apply, map_add, hc]
  congr 2
  rw [trivializationAt_symmL_smul, Trivialization.symmL_continuousLinearMapAt _
    (FiberBundle.mem_baseSet_trivializationAt' x)]

/-! ### Parallel sections of fixed vectors -/

/-- **Fixed vectors give parallel sections.** For a vector `v` of `F` fixed by `G`, the section
`b ↦ [p, v]` of `P ×_G F` (`TauCeti.AssociatedBundle.fixedPointSection`) is parallel for the
covariant derivative induced by `A`: in the preferred chart at `x` its coordinate is the constant
`v`, and the Lie algebra acts trivially on `v`. -/
@[simp]
theorem covariantDerivative_fixedPointSection
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (v : MulAction.fixedPoints G F)
    (x : B) : covariantDerivative A (fixedPointSection v) x = 0 := by
  ext w
  rw [covariantDerivative_apply_eq_symmL A mdifferentiableAt_const
      (eventually_trivializationAt_fixedPointSection_snd v x), mvfderiv_const,
    zero_apply, zero_add]
  -- Read the local potential, a vector of `EG`, as an element of the Lie algebra of `G`; its
  -- infinitesimal action on `v` is the fundamental vector field at the fixed point `v`.
  set ξ : GroupLieAlgebra IG G := localPotential A x w
  rw [fundamentalLinearMap_apply_eq_fundamentalVectorField,
    fundamentalVectorField_eq_zero_of_forall_smul_eq v.property, map_zero, map_zero, zero_apply]

/-! ### The Leibniz rule for equivariant bilinear maps -/

section Bilinear

variable {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [DistribMulAction G F₁] [SMulCommClass G ℝ F₁] [ContinuousSMul G F₁]
  [ContMDiffSMul IG 𝓘(ℝ, F₁) 1 G F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [DistribMulAction G F₂] [SMulCommClass G ℝ F₂] [ContinuousSMul G F₂]
  [ContMDiffSMul IG 𝓘(ℝ, F₂) 1 G F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  [DistribMulAction G F₃] [SMulCommClass G ℝ F₃] [ContinuousSMul G F₃]
  [ContMDiffSMul IG 𝓘(ℝ, F₃) 1 G F₃]

/-- **The Leibniz rule for an equivariant bilinear map.** Let `β : F₁ × F₂ → F₃` be a continuous
bilinear map between linear representations of `G` that is equivariant,
`β (g • v) (g • w) = g • β v w`, and let `β_x` be the induced bilinear map of the associated fibres
(`TauCeti.AssociatedBundle.bilinearMap`). For the covariant derivatives induced on the three
associated bundles by the same one-form `A`, and sections `σ`, `τ` differentiable at `x`,

`∇_v (β(σ, τ)) = β_x(∇_v σ, τ x) + β_x(σ x, ∇_v τ)`.

Taking for `β` a Clifford multiplication gives the Clifford compatibility of the induced
connections (`TauCeti.AssociatedBundle.isCliffordCompatible_covariantDerivative`). -/
theorem covariantDerivative_bilinearMap
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (β : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (hβ : ∀ (g : G) v w, β (g • v) (g • w) = g • β v w)
    {σ : ∀ y, AssociatedBundle G P F₁ y} {τ : ∀ y, AssociatedBundle G P F₂ y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F₁)) (fun y ↦ TotalSpace.mk' F₁ y (σ y)) x)
    (hτ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F₂)) (fun y ↦ TotalSpace.mk' F₂ y (τ y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative A (fun y ↦ bilinearMap β hβ y (σ y) (τ y)) x v =
      bilinearMap β hβ x (covariantDerivative A σ x v) (τ x) +
        bilinearMap β hβ x (σ x) (covariantDerivative A τ x v) := by
  set e₁ := trivializationAt F₁ (AssociatedBundle G P F₁) x
  set e₂ := trivializationAt F₂ (AssociatedBundle G P F₂) x
  have hx := mem_baseSet_trivializationAt G P x
  have hx₁ : x ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hx₂ : x ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hu₁ : MDifferentiableAt IB 𝓘(ℝ, F₁) (fun y ↦ (e₁ ⟨y, σ y⟩).2) x :=
    (mdifferentiableAt_section_iff IB σ).1 hσ
  have hu₂ : MDifferentiableAt IB 𝓘(ℝ, F₂) (fun y ↦ (e₂ ⟨y, τ y⟩).2) x :=
    (mdifferentiableAt_section_iff IB τ).1 hτ
  -- In the preferred charts the section `β(σ, τ)` has coordinate `β (u₁ y) (u₂ y)`.
  have hβu₁ : MDifferentiableAt IB 𝓘(ℝ, F₂ →L[ℝ] F₃) (fun y ↦ β (e₁ ⟨y, σ y⟩).2) x :=
    β.mdifferentiableAt.comp x hu₁
  have hcoord : ∀ᶠ y in 𝓝 x,
      (trivializationAt F₃ (AssociatedBundle G P F₃) x
        ⟨y, bilinearMap β hβ y (σ y) (τ y)⟩).2 = β (e₁ ⟨y, σ y⟩).2 (e₂ ⟨y, τ y⟩).2 := by
    filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds hx] with y hy
    exact trivializationAt_bilinearMap_snd β hβ hy _ _
  -- Both sides read in the preferred chart at `x`: the derivative of the coordinate is given by
  -- the product rule, and the infinitesimal action of the potential by its Leibniz rule.
  rw [covariantDerivative_apply_eq_symmL A (hβu₁.clm_apply hu₂) hcoord,
    covariantDerivative_apply_eq_symmL A hu₁ (.of_forall fun _ ↦ rfl),
    covariantDerivative_apply_eq_symmL A hu₂ (.of_forall fun _ ↦ rfl),
    mvfderiv_clm_apply hβu₁ hu₂, ← Function.comp_def β, β.mvfderiv_comp_apply hu₁]
  set ξ : GroupLieAlgebra IG G := localPotential A x v
  rw [ContinuousLinearMap.fundamentalLinearMap_apply_apply_eq_add β hβ]
  set a₁ := (e₁ ⟨x, σ x⟩).2
  set a₂ := (e₂ ⟨x, τ x⟩).2
  have hσx : σ x = e₁.symmL ℝ x a₁ := by rw [e₁.symmL_apply hx₁, e₁.symm_apply_apply_mk hx₁]
  have hτx : τ x = e₂.symmL ℝ x a₂ := by rw [e₂.symmL_apply hx₂, e₂.symm_apply_apply_mk hx₂]
  rw [hσx, hτx, bilinearMap_symmL_symmL β hβ hx, bilinearMap_symmL_symmL β hβ hx]
  simp only [map_add, add_apply]
  abel

/-- **Multiplication by a parallel section commutes with the induced connection.** For an
equivariant continuous bilinear map `β : F₁ × F₂ → F₃` and a vector `u` of `F₁` fixed by `G`, the
section `[p, u]` (`TauCeti.AssociatedBundle.fixedPointSection`) is parallel, so for every section
`τ` differentiable at `x`,

`∇_v (β([p, u], τ)) = β_x([p, u], ∇_v τ)`.

For a Clifford multiplication `β` and the Kähler form `u` of a Hermitian vector space, fixed by the
unitary group, this says that Clifford multiplication by the Kähler form commutes with every
connection induced from the unitary frames. -/
theorem covariantDerivative_bilinearMap_fixedPointSection
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (β : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (hβ : ∀ (g : G) v w, β (g • v) (g • w) = g • β v w)
    (u : MulAction.fixedPoints G F₁) {τ : ∀ y, AssociatedBundle G P F₂ y} {x : B}
    (hτ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F₂)) (fun y ↦ TotalSpace.mk' F₂ y (τ y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative A (fun y ↦ bilinearMap β hβ y (fixedPointSection u y) (τ y)) x v =
      bilinearMap β hβ x (fixedPointSection u x) (covariantDerivative A τ x v) := by
  rw [covariantDerivative_bilinearMap A β hβ
    ((contMDiff_fixedPointSection (n := 1) u x).mdifferentiableAt one_ne_zero) hτ v,
    covariantDerivative_fixedPointSection, zero_apply, map_zero, zero_apply, zero_add]

/-- **Induced connections are Clifford compatible.** For an equivariant continuous bilinear map
`β : F₁ × F₂ → F₂`, such as the Clifford multiplication of vectors on spinors, the covariant
derivative induced by `A` on `P ×_G F₂` is Clifford compatible with the multiplication induced by
`β` and the covariant derivative induced by `A` on `P ×_G F₁`. -/
theorem isCliffordCompatible_covariantDerivative
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (β : F₁ →L[ℝ] F₂ →L[ℝ] F₂) (hβ : ∀ (g : G) v w, β (g • v) (g • w) = g • β v w) :
    (covariantDerivative (F := F₂) A).IsCliffordCompatible (covariantDerivative (F := F₁) A)
      (bilinearMap β hβ) :=
  (CovariantDerivative.isCliffordCompatible_iff _ _ _).2 fun _ ↦
    (CovariantDerivative.isCliffordCompatibleAt_iff _ _ _).2 fun Y s hY hs v ↦
      covariantDerivative_bilinearMap (σ := Y) (τ := s) A β hβ hY hs v

end Bilinear

section LinearMap

variable {F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [DistribMulAction G F₁] [SMulCommClass G ℝ F₁] [ContinuousSMul G F₁]
  [ContMDiffSMul IG 𝓘(ℝ, F₁) 1 G F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [DistribMulAction G F₂] [SMulCommClass G ℝ F₂] [ContinuousSMul G F₂]
  [ContMDiffSMul IG 𝓘(ℝ, F₂) 1 G F₂]

/-- **Induced connections commute with equivariant linear maps.** Let `L : F₁ → F₂` be a continuous
real-linear map between linear representations of `G` that is equivariant, `L (g • v) = g • L v`,
and let `L_x` be the induced linear map of the associated fibres
(`TauCeti.AssociatedBundle.continuousLinearMap`). For the covariant derivatives induced on the two
associated bundles by the same one-form `A`, and a section `σ` differentiable at `x`,

`∇_v (L σ) = L_x (∇_v σ)`.

The map `L` need only be real-linear, so this applies to conjugate-linear maps of complex
representations, such as charge conjugation of spinors. -/
theorem covariantDerivative_continuousLinearMap
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (L : F₁ →L[ℝ] F₂) (hL : ∀ (g : G) v, L (g • v) = g • L v)
    {σ : ∀ y, AssociatedBundle G P F₁ y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F₁)) (fun y ↦ TotalSpace.mk' F₁ y (σ y)) x)
    (v : TangentSpace IB x) :
    covariantDerivative A (fun y ↦ continuousLinearMap L hL y (σ y)) x v =
      continuousLinearMap L hL x (covariantDerivative A σ x v) := by
  set e₁ := trivializationAt F₁ (AssociatedBundle G P F₁) x
  have hx := mem_baseSet_trivializationAt G P x
  have hu : MDifferentiableAt IB 𝓘(ℝ, F₁) (fun y ↦ (e₁ ⟨y, σ y⟩).2) x :=
    (mdifferentiableAt_section_iff IB σ).1 hσ
  -- In the preferred charts the section `L σ` has coordinate `L (u y)`.
  have hcoord : ∀ᶠ y in 𝓝 x,
      (trivializationAt F₂ (AssociatedBundle G P F₂) x
        ⟨y, continuousLinearMap L hL y (σ y)⟩).2 = L (e₁ ⟨y, σ y⟩).2 := by
    filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds hx] with y hy
    exact trivializationAt_continuousLinearMap_snd L hL hy _
  -- Both sides read in the preferred chart at `x`: `L` commutes with the derivative of the
  -- coordinate and with the infinitesimal action of the potential.
  rw [covariantDerivative_apply_eq_symmL A (L.mdifferentiableAt.comp x hu) hcoord,
    covariantDerivative_apply_eq_symmL A hu (.of_forall fun _ ↦ rfl),
    continuousLinearMap_symmL L hL hx]
  congr 1
  exact (congrArg₂ (· + ·) (L.mvfderiv_comp_apply hu v)
    (L.map_fundamentalLinearMap hL _ _).symm).trans (map_add L _ _).symm

/-- **Equivariant linear maps are parallel.** Let `L : F₁ → F₂` be an equivariant continuous linear
map of representations of `G`. The induced homomorphism `P ×_G F₁ → P ×_G F₂` of associated bundles
is parallel for the connections induced by a one-form `A` on the total space of `P`. -/
@[simp]
theorem hom_continuousLinearMap_eq_zero
    [ContMDiffVectorBundle 1 F₁ (AssociatedBundle G P F₁) IB]
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (L : F₁ →L[ℝ] F₂) (hL : ∀ (g : G) v, L (g • v) = g • L v) (x : B) :
    (covariantDerivative (F := F₁) A).hom (covariantDerivative (F := F₂) A)
      (fun y ↦ continuousLinearMap (P := P) L hL y) x = 0 := by
  ext v w
  rw [CovariantDerivative.hom_apply_eq_extend _ _
    ((contMDiff_continuousLinearMap (n := 1) L hL).mdifferentiableAt one_ne_zero)]
  simpa [sub_eq_zero] using covariantDerivative_continuousLinearMap A L hL
    (FiberBundle.mdifferentiableAt_extend IB F₁ w) v

end LinearMap

end TauCeti.AssociatedBundle
