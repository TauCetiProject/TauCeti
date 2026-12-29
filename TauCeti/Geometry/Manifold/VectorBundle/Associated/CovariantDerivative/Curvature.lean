/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Adjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Lie.FundamentalVectorField.Adjoint
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The curvature of the covariant derivative induced on an associated bundle

Let `P → B` be a smooth principal `G`-bundle with a connection form `A`, a one-form on the total
space with values in the Lie algebra `𝔤`, and let `G` act smoothly and linearly on a
finite-dimensional real normed space `F`. The connection induces a covariant derivative `∇` on the
associated vector bundle `V = P ×_G F` (`TauCeti.AssociatedBundle.covariantDerivative`). This file
shows that its curvature operator

`R(X, Y) σ = ∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X, Y] σ`

(`CovariantDerivative.curvatureOperator`) is the curvature `F_A = dA + ½ [A ∧ A]` of the principal
connection (`TauCeti.gaugeCurvature`) acting through the infinitesimal action `ξ ↦ ξ_F`
(`TauCeti.fundamentalLinearMap`): if `σ = [s, u]` near `x` for a local section `s` of `P` and a map
`u : B → F`, both `C²` at `x`, then

`R(X, Y) σ x = [s x, (s^* F_A)(X x, Y x)_F (u x)]`

(`TauCeti.AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk`). This is the
identity `R^∇ = ρ_*(F_A)`, read along a local section of `P`.

**The local computation.** Write `a = s^* A` for the local potential along `s` and `ρ(ξ) = ξ_F`.
Along `s` the induced connection is `d + ρ(a)`
(`TauCeti.AssociatedBundle.covariantDerivative_apply_of_eventuallyEq_mk`), so near `x` the section
`∇_Y σ` is `[s, du(Y) + ρ(a(Y)) u]`, and differentiating once more,

`∇_X ∇_Y σ = [s, X(du(Y)) + ρ(X(a(Y))) u + ρ(a(Y)) du(X) + ρ(a(X)) (du(Y) + ρ(a(Y)) u)]`.

In `R(X, Y) σ` the mixed terms `ρ(a(Y)) du(X)` and `ρ(a(X)) du(Y)` cancel, and the rest collects
into three groups:

* `X(du(Y)) - Y(du(X)) - du([X, Y]) = 0`, the bracket of directional derivatives of a `C²` map
  (`TauCeti.mvfderiv_mlieBracket`);
* `X(a(Y)) - Y(a(X)) - a([X, Y]) = da(X, Y)`, the invariant formula for the exterior derivative of a
  one-form (`TauCeti.mextDeriv_apply_one`);
* `ρ(a(X)) ρ(a(Y)) - ρ(a(Y)) ρ(a(X)) = ρ(⁅a(X), a(Y)⁆)`, because the infinitesimal action is a Lie
  algebra homomorphism (`TauCeti.fundamentalLinearMap_lie`).

Since pullback commutes with the exterior derivative (`TauCeti.mpullback_mextDeriv_at`), the sum
`da(X, Y) + ⁅a(X), a(Y)⁆` is `(s^* F_A)(X, Y)` (`TauCeti.gaugeCurvature_val`).

The curvature `F_A` is defined with a continuous bilinear map `β` in place of the bracket of `𝔤`;
the theorem asks that `β` be the Lie bracket of `GroupLieAlgebra IG G`, and that the action of `G`
on `F` be `C²`, so that its infinitesimal action preserves brackets.

## Main definitions

* `TauCeti.AssociatedBundle.curvatureTensorLinearMap`: the curvature `R(a, b)` at a point, as an
  endomorphism of the fibre linear over the scalars of the representation.

## Main results

* `TauCeti.AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk`: the curvature
  of the induced covariant derivative is the curvature of the connection form acting through the
  infinitesimal action, along every `C²` local section of `P`.
* `TauCeti.AssociatedBundle.curvatureTensor_covariantDerivative_mk`: the same for the curvature
  tensor at a point, along the preferred local section of `P`.
* `TauCeti.AssociatedBundle.curvatureTensor_covariantDerivative_apply_smul`: the curvature tensor
  is linear over the scalars of the representation.
* `TauCeti.AssociatedBundle.curvatureTensor_covariantDerivative_adjointModule_eq_zero`: a connection
  form with central curvature induces a flat connection on the adjoint bundle `ad(P)`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (covariant differentiation on associated vector bundles).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.13 and Theorem 11.15 (the curvature of induced connections).
-/

public section

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

/-- The algebra behind the curvature of an induced connection: with `p = a(X)`, `q = a(Y)`,
`r = a([X, Y])`, `dqX = X(a(Y))`, `dpY = Y(a(X))` and `ρ` a representation of the bracket `β`, the
terms of `∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X, Y] σ` along a local section collect into
`ρ(X(a(Y)) - Y(a(X)) - a([X, Y]) + β(a(X), a(Y)))`, once the directional derivatives of the
coordinate satisfy `du([X, Y]) = X(du(Y)) - Y(du(X))`. -/
private theorem curvature_algebra {L W : Type*} [AddCommGroup L] [Module ℝ L]
    [AddCommGroup W] [Module ℝ W] (ρ : L →ₗ[ℝ] W →ₗ[ℝ] W) (β : L → L → L)
    (hρβ : ∀ p q v, ρ (β p q) v = ρ p (ρ q v) - ρ q (ρ p v))
    {u₀ dXu dYu dbr dYXu dXYu : W} {p q r dqX dpY : L} (hbr : dbr = dYXu - dXYu) :
    dYXu + (ρ dqX u₀ + ρ q dXu) + ρ p (dYu + ρ q u₀) -
        (dXYu + (ρ dpY u₀ + ρ p dYu) + ρ q (dXu + ρ p u₀)) - (dbr + ρ r u₀) =
      ρ (dqX - dpY - r + β p q) u₀ := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hρβ, hbr]
  abel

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

/-- Along a local section `s` of `P` with `σ = [s, u]` near `x`, both `C²` at `x`, the induced
covariant derivative is `d + ρ(s^* A)` at every point near `x`. -/
private theorem eventually_covariantDerivative_apply_eq_mk
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {s : ∀ y, P y} {u : B → F}
    {σ : ∀ y, AssociatedBundle G P F y} {x : B}
    (hs : ContMDiffAt IB (IB.prod IG) 2 (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x)
    (hu : ContMDiffAt IB 𝓘(ℝ, F) 2 u x) (hσ : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (u y)) :
    ∀ᶠ y in 𝓝 x, ∀ v, covariantDerivative A σ y v =
      mk G (s y) (mvfderiv IB u y v + fundamentalLinearMap IG G F
        (mpullback (F := EG) IB (IB.prod IG)
          (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val y ![v]) (u y)) := by
  obtain ⟨U, hU, hSU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hs
  obtain ⟨U', hU', huU'⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hu
  filter_upwards [eventually_mem_nhds_iff.2 hU, eventually_mem_nhds_iff.2 hU',
    hσ.eventually_nhds] with y hy hy' hσy v
  exact covariantDerivative_apply_of_eventuallyEq_mk hA
    ((hSU.contMDiffAt hy).mdifferentiableAt (by norm_num))
    ((huU'.contMDiffAt hy').mdifferentiableAt (by norm_num)) hσy v

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- The local potential `s^* A` along a section `s` of `P` which is `C²` at `x` is a `C¹` form at
`x`, as a section of the bundle of one-forms. -/
private theorem mdifferentiableAt_mpullback
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) {s : ∀ y, P y} {x : B}
    (hs : ContMDiffAt IB (IB.prod IG) 2 (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x) :
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] EG))
      (fun y ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] EG) y
        (mpullback (F := EG) IB (IB.prod IG)
          (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val y)) x :=
  (((A.contMDiff _).of_le (m := 1) (by simp)).mpullback_form hs (by norm_num)).mdifferentiableAt
    (by norm_num)

/-- **The second covariant derivative along a local section.** With `a = s^* A` and
`ρ(ξ) = ξ_F`, the covariant derivative along `v` of `∇_Z σ = [s, du(Z) + ρ(a(Z)) u]` is the
class of

`v(du(Z)) + ρ(v(a(Z))) u + ρ(a(Z)) du(v) + ρ(a(v)) (du(Z) + ρ(a(Z)) u)`. -/
private theorem covariantDerivative_covariantDerivative_apply_eq_mk
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {s : ∀ y, P y} {u : B → F}
    {σ : ∀ y, AssociatedBundle G P F y} {Z : Π y : B, TangentSpace IB y} {x : B}
    (hs : ContMDiffAt IB (IB.prod IG) 2 (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x)
    (hu : ContMDiffAt IB 𝓘(ℝ, F) 2 u x)
    (hZ : MDifferentiableAt IB IB.tangent (fun y ↦ (Z y : TangentBundle IB B)) x)
    (hσ : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (u y)) (v : TangentSpace IB x) :
    covariantDerivative A (fun y ↦ covariantDerivative A σ y (Z y)) x v =
      mk G (s x) (mvfderiv IB (fun y ↦ mvfderiv IB u y (Z y)) x v +
        (fundamentalLinearMap IG G F (mvfderiv IB (fun y ↦ mpullback (F := EG) IB (IB.prod IG)
            (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val y ![Z y]) x v) (u x) +
          fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG)
            (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![Z x])
            (mvfderiv IB u x v)) +
        fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG)
            (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![v])
          (mvfderiv IB u x (Z x) + fundamentalLinearMap IG G F (mpullback (F := EG) IB (IB.prod IG)
            (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val x ![Z x]) (u x))) := by
  set a : RoughForm IB B EG 1 := mpullback (F := EG) IB (IB.prod IG)
    (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) A.val
  have hux : MDifferentiableAt IB 𝓘(ℝ, F) u x := hu.mdifferentiableAt (by norm_num)
  have hdu := mdifferentiableAt_mvfderiv_apply hu le_rfl hZ
  -- `a(Z)` is differentiable at `x`; the family `![Z]` is evaluated as the vector `![Z y]`.
  have haZ : MDifferentiableAt IB 𝓘(ℝ, EG) (fun y ↦ a y ![Z y]) x :=
    (MDifferentiableAt.mpullback_form_apply ((A.contMDiff _).of_le (by simp)) hs (by norm_num)
      (X := ![Z]) fun i ↦ by fin_cases i; exact hZ).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ congrArg (a y) (funext fun i ↦ by fin_cases i; rfl))
  have ha := haZ.fundamentalLinearMap_apply (I := IG) (G := G) hux
  -- Near `x`, `∇_Z σ` is the class along `s` of `w = du(Z) + ρ(a(Z)) u`.
  set w : B → F := (fun y ↦ mvfderiv IB u y (Z y)) +
    fun y ↦ fundamentalLinearMap IG G F (a y ![Z y]) (u y)
  have hsec : ∀ᶠ y in 𝓝 x, covariantDerivative A σ y (Z y) = mk G (s y) (w y) :=
    (eventually_covariantDerivative_apply_eq_mk hA hs hu hσ).mono fun y hy ↦ hy (Z y)
  rw [covariantDerivative_apply_of_eventuallyEq_mk hA (hs.mdifferentiableAt (by norm_num))
    (hdu.add ha) hsec v, mvfderiv_add hdu ha, add_apply,
    mvfderiv_fundamentalLinearMap_apply haZ hux v,
    Pi.add_apply]

/-- **The curvature of an induced connection.** Let `A` be a connection form on `P`, with
curvature `F_A = dA + ½ [A ∧ A]` computed with the Lie bracket `β` of `𝔤`, and let `G` act on `F`
by a `C²` linear action. If a section `σ` of `P ×_G F` is `[s, u]` near `x`, for a local section `s`
of `P` and a map `u : B → F`, both `C²` at `x`, then for vector fields `X` and `Y` differentiable at
`x` the curvature of the induced covariant derivative is

`R(X, Y) σ x = [s x, (s^* F_A)(X x, Y x)_F (u x)]`,

the infinitesimal action of the curvature of `A`, pulled back along `s`, on the coordinate `u x`. -/
theorem curvatureOperator_covariantDerivative_of_eventuallyEq_mk [CompleteSpace EB]
    [CompleteSpace EG] [ContMDiffSMul IG 𝓘(ℝ, F) (minSmoothness ℝ 2) G F]
    (β : EG →L[ℝ] EG →L[ℝ] EG) (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) {s : ∀ y, P y} {u : B → F}
    {σ : ∀ y, AssociatedBundle G P F y} {X Y : Π y : B, TangentSpace IB y} {x : B}
    (hs : ContMDiffAt IB (IB.prod IG) 2 (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x)
    (hu : ContMDiffAt IB 𝓘(ℝ, F) 2 u x)
    (hX : MDifferentiableAt IB IB.tangent (fun y ↦ (X y : TangentBundle IB B)) x)
    (hY : MDifferentiableAt IB IB.tangent (fun y ↦ (Y y : TangentBundle IB B)) x)
    (hσ : ∀ᶠ y in 𝓝 x, σ y = mk G (s y) (u y)) :
    CovariantDerivative.curvatureOperator (covariantDerivative A) X Y σ x =
      mk G (s x) (fundamentalLinearMap IG G F
        (mpullback (F := EG) IB (IB.prod IG)
          (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩)
          (gaugeCurvature β A).val x ![X x, Y x]) (u x)) := by
  have : LieGroup IG (minSmoothness ℝ 3) G :=
    LieGroup.of_le (I := IG) (G := G) (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  have : IsManifold IB (minSmoothness ℝ 2) B :=
    .of_le (by rw [minSmoothness_of_isRCLikeNormedField])
  -- The three terms of the curvature operator, read along `s`.
  rw [CovariantDerivative.curvatureOperator_apply,
    covariantDerivative_covariantDerivative_apply_eq_mk hA hs hu hY hσ,
    covariantDerivative_covariantDerivative_apply_eq_mk hA hs hu hX hσ,
    (eventually_covariantDerivative_apply_eq_mk hA hs hu hσ).self_of_nhds]
  have hmk (v w : F) : mk G (s x) v - mk G (s x) w = mk G (s x) (v - w) := by
    simpa only [mkContinuousLinearEquiv_apply] using
      ((mkContinuousLinearEquiv ℝ G (s x)).map_sub v w).symm
  rw [hmk, hmk]
  congr 1
  -- The curvature pulled back along `s` is `da + ½ [a ∧ a]`, and the infinitesimal action turns
  -- the bracket into the commutator.
  have hskew (b c : EG) : β b c = -β c b :=
    (hβ b c).trans ((lie_skew (L := GroupLieAlgebra IG G) b c).symm.trans
      (congrArg Neg.neg (hβ c b).symm))
  have hρβ (p q : GroupLieAlgebra IG G) (v : F) :
      fundamentalLinearMap IG G F (β p q) v = fundamentalLinearMap IG G F p
        (fundamentalLinearMap IG G F q v) -
          fundamentalLinearMap IG G F q (fundamentalLinearMap IG G F p v) :=
    (congrArg (fun ξ ↦ fundamentalLinearMap IG G F ξ v) (hβ p q)).trans
      (LinearMap.congr_fun (fundamentalLinearMap_lie p q) v)
  rw [mpullback_gaugeCurvature_apply_pair β hskew hs,
    mextDeriv_apply_one (mdifferentiableAt_mpullback A hs) hX hY]
  exact curvature_algebra _ (fun p q ↦ β p q) hρβ (mvfderiv_mlieBracket hu (by simp) hX hY)

section Tensor

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The curvature tensor of an associated bundle is the curvature of the principal connection
acting through the infinitesimal action.** At the point `p = s x` of the preferred local section `s`
of `P` at `x` (`TauCeti.PrincipalBundle.preferredSection`),

`R(a, b) [p, w] = [p, (s^* F_A)(a, b)_F w]`.

The element `(s^* F_A)(a, b)` of the Lie algebra does not depend on the representation `F`, so this
compares the curvatures of the bundles associated with different representations of `G`. -/
theorem curvatureTensor_covariantDerivative_mk [FiniteDimensional ℝ EB] [T2Space B]
    [CompleteSpace EG] [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
    [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) IB]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) (x : B) (a b : TangentSpace IB x) (w : F) :
    haveI := fun y ↦ nonempty_fiber_of_nonempty G P y
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
    (covariantDerivative (F := F) A).curvatureTensor x a b
        (mk G ((trivializationAt G P x).symm x 1) w) =
      mk G ((trivializationAt G P x).symm x 1) (fundamentalLinearMap IG G F
        (mpullback (F := EG) IB (IB.prod IG) (PrincipalBundle.preferredSection G P x)
          (gaugeCurvature β A).val x ![a, b]) w) := by
  have := fun y ↦ nonempty_fiber_of_nonempty G P y
  have := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
  have : ContMDiffSMul IG 𝓘(ℝ, F) (minSmoothness ℝ 2) G F :=
    ContMDiffSMul.of_le (by rw [minSmoothness_of_isRCLikeNormedField])
  set p := (trivializationAt G P x).symm x 1
  -- Evaluate the curvature operator on smooth fields and a smooth section through the arguments.
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq IB EB ∞ a
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq IB EB ∞ b
  obtain ⟨σ, hσ, hσx⟩ := FiberBundle.exists_contMDiff_section_eq IB F ∞ (mk G p w)
  rw [← hσx, CovariantDerivative.curvatureTensor_apply _ x hX hY hσ]
  -- Read `σ` in the preferred frame of `P` at `x`.
  have hs := PrincipalBundle.contMDiffAt_preferredSection (G := G) (P := P) (IB := IB) (IG := IG)
    (n := 2) x
  rw [PrincipalBundle.preferredSection_def] at hs ⊢
  have hu : ContMDiffAt IB 𝓘(ℝ, F) 2
      (fun y ↦ (trivializationAt F (AssociatedBundle G P F) x ⟨y, σ y⟩).2) x :=
    ((contMDiffAt_section_iff x).1 (hσ x)).of_le ENat.LEInfty.out
  have hσ' := eventually_eq_mk_symm_one_trivializationAt_snd
    (mem_baseSet_trivializationAt G P x) σ
  rw [curvatureOperator_covariantDerivative_of_eventuallyEq_mk β hβ hA hs hu
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp)) hσ',
    (mk_bijective (G := G) (F := F) p).1 (hσ'.self_of_nhds.symm.trans hσx)]

/-- **The curvature tensor of an associated bundle is linear over the scalars of the
representation.** If `G` acts linearly on `F` for a field of scalars `𝕜` over `ℝ`, then
`R(a, b) (c • w) = c • R(a, b) w`. For a complex representation, such as the spinor representation
of `Spinᶜ`, the curvature is complex linear. -/
theorem curvatureTensor_covariantDerivative_apply_smul [FiniteDimensional ℝ EB] [T2Space B]
    [FiniteDimensional ℝ EG] [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F]
    [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) IB]
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] [SMulCommClass G 𝕜 F]
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : PrincipalBundle.IsConnectionForm A) (x : B) (a b : TangentSpace IB x) (c : 𝕜)
    (w : AssociatedBundle G P F x) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
    (covariantDerivative (F := F) A).curvatureTensor x a b (c • w) =
      c • (covariantDerivative (F := F) A).curvatureTensor x a b w := by
  have := fun y ↦ nonempty_fiber_of_nonempty G P y
  obtain ⟨w, rfl⟩ := (mk_bijective (G := G) (F := F) ((trivializationAt G P x).symm x 1)).2 w
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  rw [← mk_smul_scalar, curvatureTensor_covariantDerivative_mk hβ hA,
    curvatureTensor_covariantDerivative_mk hβ hA, ← mk_smul_scalar]
  exact congrArg _ (fundamentalLinearMap_apply_smul (I := IG) (G := G) _ c w)

section LinearMap

variable [FiniteDimensional ℝ EB] [T2Space B] [FiniteDimensional ℝ EG]
  [ContMDiffSMul IG 𝓘(ℝ, F) ∞ G F] [ContMDiffVectorBundle ∞ F (AssociatedBundle G P F) IB]
  (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] [SMulCommClass G 𝕜 F]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

variable (F) in
/-- The curvature `R(a, b)` at `x` of the covariant derivative induced on `P ×_G F` by a connection
form, as an endomorphism of the fibre that is linear over the field of scalars `𝕜` of the
representation `F` of `G`. -/
def curvatureTensorLinearMap (hA : PrincipalBundle.IsConnectionForm A) (x : B)
    (a b : TangentSpace IB x) : Module.End 𝕜 (AssociatedBundle G P F x) :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
  { toFun := (covariantDerivative (F := F) A).curvatureTensor x a b
    map_add' := map_add _
    map_smul' := curvatureTensor_covariantDerivative_apply_smul hA x a b }

/-- `curvatureTensorLinearMap` acts as the curvature tensor of the induced covariant derivative. -/
@[simp]
theorem curvatureTensorLinearMap_apply (hA : PrincipalBundle.IsConnectionForm A) (x : B)
    (a b : TangentSpace IB x) (w : AssociatedBundle G P F x) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := F) hA ⊤
    curvatureTensorLinearMap F 𝕜 hA x a b w =
      (covariantDerivative (F := F) A).curvatureTensor x a b w :=
  (rfl)

end LinearMap

section Adjoint

open TauCeti.Lie (AdjointModule)

/-- **A connection with central curvature is flat on the adjoint bundle.** If the values of the
curvature `F_Θ` commute with `𝔤`, then the covariant derivative which `Θ` induces on `ad(P)` has
zero curvature. In particular this holds if `F_Θ = 0`. -/
theorem curvatureTensor_covariantDerivative_adjointModule_eq_zero [FiniteDimensional ℝ EB]
    [T2Space B] [FiniteDimensional ℝ EG]
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hΘ : PrincipalBundle.IsConnectionForm Θ)
    (hcentral : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0) (x : B) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).curvatureTensor x = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have := fun y ↦ nonempty_fiber_of_nonempty G P y
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  ext u v w
  obtain ⟨z, rfl⟩ := (mk_bijective (G := G) (F := AdjointModule IG G)
    ((trivializationAt G P x).symm x 1)).2 w
  obtain ⟨z, rfl⟩ := (AdjointModule.of (I := IG) (G := G)).surjective z
  rw [curvatureTensor_covariantDerivative_mk hβ hΘ]
  refine (congrArg (mk G _) ((AdjointModule.fundamentalLinearMap_of hβ _ z).trans ?_)).trans
    (mk_zero _)
  rw [mpullback_apply]
  exact (congrArg _ (hcentral _ _ z)).trans (map_zero _)

end Adjoint

end Tensor

end TauCeti.AssociatedBundle
