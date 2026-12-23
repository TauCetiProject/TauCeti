/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Levi
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Graph
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.VectorField
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# The curvature of an Ehresmann connection

Let `D` be a `C^n` Ehresmann connection on `f : P → B`, with `1 ≤ n`, and write `X^h` for the
horizontal lift of a vector field `X` on `B`. The **curvature** of `D` measures how far the
horizontal lift is from preserving Lie brackets:

`K (X, Y) = [X^h, Y^h] - [X, Y]^h`.

Since `X^h` and `Y^h` are `f`-related to `X` and `Y`, the bracket `[X^h, Y^h]` is `f`-related to
`[X, Y]`, so `K (X, Y)` is vertical: it is the vertical part of `[X^h, Y^h]`. Its value at a point
`x` depends only on `X (f x)` and `Y (f x)`, as it is read off the Levi form of the horizontal
distribution, whose value on two horizontal vectors is the class of minus the bracket of any
horizontal extensions modulo `D x`. Here the curvature at `x` is *defined* pointwise as the
alternating bilinear map

`K_x : T_(f x) B × T_(f x) B → ker (df_x)`,
`K_x (u, v) = -ι (L_D x (h u, h v))`,

where `h` is the horizontal lift, `L_D` is the Levi form `TauCeti.distributionLeviForm`, and
`ι : T_x P ⧸ D x ≃ ker (df_x)` is the isomorphism given by the vertical complement of `D x`
(`TauCeti.IsEhresmannConnection.curvature`). The formula `K (X, Y) = [X^h, Y^h] - [X, Y]^h` is
then a theorem, for `1 ≤ n` and `𝕜` equal to `ℝ` or `ℂ`
(`TauCeti.IsEhresmannConnection.coe_curvature_eq_mlieBracket_horizontalLiftField_sub`), and the
curvature is tensorial by construction.

The connection is **flat** when its curvature vanishes. Flatness is exactly involutivity of the
horizontal distribution
(`TauCeti.IsEhresmannConnection.isInvolutiveDistribution_iff_curvature_eq_zero`), and on a flat
connection the horizontal lift preserves Lie brackets. The curvature is natural under
morphisms of Ehresmann connections whose map of total spaces is a `C²` local diffeomorphism
(`TauCeti.IsEhresmannConnectionHom.mfderiv_curvature`), so it is an invariant of connections under
isomorphisms whose map of total spaces is `C²`.

For the graph connection `v ↦ (v, A p v)` of a family `A : E × F → (E →L[𝕜] F)` on the product
`E × F → E`, the curvature at `p` is the vertical vector

`K_p (v, w) = (0, DA_p (v, A p v) w - DA_p (w, A p w) v)`

(`TauCeti.coe_curvature_graphDistribution`), the coordinate form of the integrability condition
of the equation `dy = A (x, y) dx`. In particular the product connection `A = 0` is flat.

## Main definitions

* `TauCeti.IsEhresmannConnection.curvature`: the curvature of an Ehresmann connection at a point,
  an alternating bilinear map on the tangent space of the base with values in the vertical space.

## Main results

* `TauCeti.IsEhresmannConnection.coe_curvature_mfderiv_apply`: the curvature on the projections
  of two horizontal vector fields is the vertical part of their Lie bracket.
* `TauCeti.IsEhresmannConnection.coe_curvature_eq_mlieBracket_horizontalLiftField_sub`: the
  curvature on two vector fields of the base is `[X^h, Y^h] - [X, Y]^h`.
* `TauCeti.IsEhresmannConnection.curvature_eq_zero_iff_mlieBracket_horizontalLiftField_mem`: the
  curvature vanishes on the values of two fields exactly when the bracket of their horizontal
  lifts is horizontal.
* `TauCeti.IsEhresmannConnection.isInvolutiveDistribution_iff_curvature_eq_zero`: a connection is
  flat exactly when its horizontal distribution is involutive.
* `TauCeti.IsEhresmannConnection.mlieBracket_horizontalLiftField_of_curvature_eq_zero`: where the
  curvature vanishes, the horizontal lift preserves Lie brackets.
* `TauCeti.IsEhresmannConnectionHom.mfderiv_curvature`: morphisms of Ehresmann connections which
  are `C²` local diffeomorphisms of the total spaces intertwine the curvatures.
* `TauCeti.coe_curvature_graphDistribution`: the curvature of a graph connection in coordinates.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.4 (the curvature of a connection on a fibred manifold, its vanishing as
  integrability of the horizontal distribution, and its local formula).
-/

public section

noncomputable section

open Set Filter Function Module VectorField
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 2 P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule 𝕜 (TangentSpace I x)}

namespace IsEhresmannConnection

variable (hD : IsEhresmannConnection I J n f D)

/-- The **curvature** of an Ehresmann connection at `x`: the alternating bilinear map
`T_(f x) B × T_(f x) B → ker (df_x)` sending `(u, v)` to minus the Levi form of the horizontal
distribution on the horizontal lifts of `u` and `v`, read in the vertical space through the
isomorphism `T_x P ⧸ D x ≃ ker (df_x)`.

When `1 ≤ n` and `𝕜` is `ℝ` or `ℂ`, it sends `(u, v)` to the vertical part of `[V, W] x`, for any
vector fields `V` and `W` which are horizontal near `x`, differentiable at `x` and lift `u` and
`v` at `x` (`TauCeti.IsEhresmannConnection.coe_curvature_mfderiv_apply`). -/
def curvature (x : P) :
    TangentSpace J (f x) →ₗ[𝕜] TangentSpace J (f x) →ₗ[𝕜] (mfderiv I J f x).ker :=
  -(((distributionLeviForm D x).compl₁₂ (hD.horizontalLift x).toLinearMap
    (hD.horizontalLift x).toLinearMap).compr₂
      ((D x).quotientEquivOfIsCompl _ (hD.isCompl_ker x)).toLinearMap)

/-- The curvature on `u` and `v` is minus the Levi form of the horizontal distribution on their
horizontal lifts, read in the vertical space. -/
theorem curvature_apply (x : P) (u v : TangentSpace J (f x)) :
    hD.curvature x u v = -(D x).quotientEquivOfIsCompl _ (hD.isCompl_ker x)
      (distributionLeviForm D x (hD.horizontalLift x u) (hD.horizontalLift x v)) :=
  (rfl)

/-- The curvature is antisymmetric. -/
theorem curvature_swap (x : P) (u v : TangentSpace J (f x)) :
    hD.curvature x v u = -hD.curvature x u v := by
  rw [curvature_apply, curvature_apply, distributionLeviForm_swap, map_neg]

/-- The curvature is alternating. -/
@[simp]
theorem curvature_self (x : P) (u : TangentSpace J (f x)) : hD.curvature x u u = 0 := by
  simp [curvature_apply]

/-- The curvature vanishes at `x` exactly when the Levi form of the horizontal distribution does. -/
theorem curvature_eq_zero_iff_distributionLeviForm_eq_zero (x : P) :
    hD.curvature x = 0 ↔ distributionLeviForm D x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    have huv := LinearMap.congr_fun₂ h (mfderiv I J f x u) (mfderiv I J f x v)
    rw [curvature_apply, horizontalLift_mfderiv, horizontalLift_mfderiv] at huv
    simpa using huv
  · ext u v
    simp [curvature_apply, h]

variable [IsRCLikeNormedField 𝕜]

/-- **The curvature is the vertical part of the bracket of horizontal fields.** For vector fields
`V` and `W` on `P` which are differentiable at `x` and horizontal near `x`, the curvature at `x`
on their projections `df_x (V x)` and `df_x (W x)` is the vertical part of `[V, W] x`. -/
theorem coe_curvature_mfderiv_apply (hn : 1 ≤ n) {V W : Π y : P, TangentSpace I y} {x : P}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) (hVD : ∀ᶠ y in 𝓝 x, V y ∈ D y)
    (hWD : ∀ᶠ y in 𝓝 x, W y ∈ D y) :
    (hD.curvature x (mfderiv I J f x (V x)) (mfderiv I J f x (W x)) : TangentSpace I x) =
      (mfderiv I J f x).ker.projection (D x) (hD.isCompl_ker x).symm (mlieBracket I V W x) := by
  rw [curvature_apply,
    show hD.horizontalLift x (mfderiv I J f x (V x)) = ⟨V x, hVD.self_of_nhds⟩ from
      hD.horizontalLift_mfderiv x ⟨V x, hVD.self_of_nhds⟩,
    show hD.horizontalLift x (mfderiv I J f x (W x)) = ⟨W x, hWD.self_of_nhds⟩ from
      hD.horizontalLift_mfderiv x ⟨W x, hWD.self_of_nhds⟩,
    distributionLeviForm_apply hD.isContMDiffDistribution hn hV hW hVD hWD]
  simp

/-- The curvature at `x` on `X (f x)` and `Y (f x)` is the vertical part of the bracket of the
horizontal lifts of `X` and `Y`, for a map `f` which is `C²` at `x` and fields `X` and `Y`
differentiable at `f x`. -/
theorem coe_curvature_eq_projection_ker_mlieBracket_horizontalLiftField [IsManifold J 2 B]
    {m : ℕ∞ω} (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J m f x) (hm : 2 ≤ m)
    {X Y : Π b : B, TangentSpace J b} (hX : MDiffAt (T% X) (f x)) (hY : MDiffAt (T% Y) (f x)) :
    (hD.curvature x (X (f x)) (Y (f x)) : TangentSpace I x) =
      (mfderiv I J f x).ker.projection (D x) (hD.isCompl_ker x).symm
        (mlieBracket I (hD.horizontalLiftField X) (hD.horizontalLiftField Y) x) := by
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  have hK := hD.coe_curvature_mfderiv_apply hn
    (hD.mdifferentiableAt_horizontalLiftField (hf.of_le hm) hn hX)
    (hD.mdifferentiableAt_horizontalLiftField (hf.of_le hm) hn hY)
    (Eventually.of_forall fun y ↦ hD.horizontalLiftField_mem X y)
    (Eventually.of_forall fun y ↦ hD.horizontalLiftField_mem Y y)
  rwa [mfderiv_horizontalLiftField, mfderiv_horizontalLiftField] at hK

/-- **Pointwise flatness is horizontality of brackets.** For a map `f` which is `C²` at `x` and
fields `X` and `Y` differentiable at `f x`, the curvature at `x` vanishes on `X (f x)` and
`Y (f x)` exactly when the bracket of the horizontal lifts of `X` and `Y` is horizontal at `x`. -/
theorem curvature_eq_zero_iff_mlieBracket_horizontalLiftField_mem [IsManifold J 2 B] {m : ℕ∞ω}
    (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J m f x) (hm : 2 ≤ m)
    {X Y : Π b : B, TangentSpace J b} (hX : MDiffAt (T% X) (f x)) (hY : MDiffAt (T% Y) (f x)) :
    hD.curvature x (X (f x)) (Y (f x)) = 0 ↔
      mlieBracket I (hD.horizontalLiftField X) (hD.horizontalLiftField Y) x ∈ D x := by
  rw [← Submodule.projection_apply_eq_zero_iff (hD.isCompl_ker x).symm,
    ← hD.coe_curvature_eq_projection_ker_mlieBracket_horizontalLiftField hn hf hm hX hY,
    ZeroMemClass.coe_eq_zero]

/-- **The curvature measures the failure of the horizontal lift to preserve brackets.** Let `f` be
`C²` at `x`, and let `X` and `Y` be vector fields on `B` differentiable at `f x`. Then the
curvature at `x` on `X (f x)` and `Y (f x)` is `[X^h, Y^h] x - [X, Y]^h x`.

The lifts are then differentiable at `x`
(`TauCeti.IsEhresmannConnection.mdifferentiableAt_horizontalLiftField`). -/
theorem coe_curvature_eq_mlieBracket_horizontalLiftField_sub [IsManifold J 2 B] {m : ℕ∞ω}
    (hn : 1 ≤ n) {x : P} (hf : ContMDiffAt I J m f x) (hm : 2 ≤ m)
    {X Y : Π b : B, TangentSpace J b} (hX : MDiffAt (T% X) (f x)) (hY : MDiffAt (T% Y) (f x)) :
    (hD.curvature x (X (f x)) (Y (f x)) : TangentSpace I x) =
      mlieBracket I (hD.horizontalLiftField X) (hD.horizontalLiftField Y) x -
        hD.horizontalLiftField (mlieBracket J X Y) x := by
  -- The model space `F` of the base is finite-dimensional, being isomorphic to `D x`, hence
  -- complete.
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  have hXh := hD.mdifferentiableAt_horizontalLiftField (hf.of_le hm) hn hX
  have hYh := hD.mdifferentiableAt_horizontalLiftField (hf.of_le hm) hn hY
  have := hD.finiteDimensional x
  have : FiniteDimensional 𝕜 F := (hD.horizontalLift x).symm.finiteDimensional
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  have : IsManifold I (minSmoothness 𝕜 2) P := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : IsManifold J (minSmoothness 𝕜 2) B := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hrel (Z : Π b : B, TangentSpace J b) :
      ∀ᶠ y in 𝓝 x, mfderiv I J f y (hD.horizontalLiftField Z y) = Z (f y) :=
    Eventually.of_forall fun y ↦ hD.mfderiv_horizontalLiftField Z y
  rw [hD.coe_curvature_eq_projection_ker_mlieBracket_horizontalLiftField hn hf hm hX hY,
    projection_ker_apply, mfderiv_mlieBracket_of_eventually_related hf
    (by rwa [minSmoothness_of_isRCLikeNormedField]) hXh hYh hX hY (hrel X) (hrel Y),
    horizontalLiftField_apply]

/-- **On a flat connection the horizontal lift preserves brackets.** Where the curvature vanishes,
`[X^h, Y^h] = [X, Y]^h`, under the hypotheses of
`TauCeti.IsEhresmannConnection.coe_curvature_eq_mlieBracket_horizontalLiftField_sub`. -/
theorem mlieBracket_horizontalLiftField_of_curvature_eq_zero [IsManifold J 2 B] {m : ℕ∞ω}
    (hn : 1 ≤ n) {x : P} (hK : hD.curvature x = 0) (hf : ContMDiffAt I J m f x) (hm : 2 ≤ m)
    {X Y : Π b : B, TangentSpace J b}
    (hX : MDiffAt (T% X) (f x)) (hY : MDiffAt (T% Y) (f x)) :
    mlieBracket I (hD.horizontalLiftField X) (hD.horizontalLiftField Y) x =
      hD.horizontalLiftField (mlieBracket J X Y) x := by
  have h := hD.coe_curvature_eq_mlieBracket_horizontalLiftField_sub hn hf hm hX hY
  rw [hK, LinearMap.zero_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero] at h
  exact sub_eq_zero.1 h.symm

/-- **Flatness is involutivity.** A `C^n` Ehresmann connection with `1 ≤ n` has vanishing
curvature exactly when its horizontal distribution is involutive. -/
theorem isInvolutiveDistribution_iff_curvature_eq_zero (hn : 1 ≤ n) :
    IsInvolutiveDistribution I D ↔ hD.curvature = 0 := by
  rw [isInvolutiveDistribution_iff_distributionLeviForm_eq_zero hD.isContMDiffDistribution hn,
    funext_iff]
  simp only [Pi.zero_apply, hD.curvature_eq_zero_iff_distributionLeviForm_eq_zero]

end IsEhresmannConnection

/-! ### Naturality -/

namespace IsEhresmannConnectionHom

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold I' 2 Q]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 F' G'}
  {C : Type*} [TopologicalSpace C] [ChartedSpace G' C]
  {n' : ℕ∞ω} {ρ : Q → C} {D' : Π y : Q, Submodule 𝕜 (TangentSpace I' y)}
  {Φ : P → Q} {φ : B → C} [IsRCLikeNormedField 𝕜]

/-- **Naturality of the curvature.** Let `(Φ, φ)` be a morphism of `C¹` Ehresmann connections
whose map of total spaces `Φ` is a `C²` local diffeomorphism at `x`. Then `dΦ_x` carries the
curvature at `x` to the curvature at `Φ x`:
`dΦ_x (K_x (u, v)) = K'_(Φ x) (dφ u, dφ v)`. -/
theorem mfderiv_curvature (h : IsEhresmannConnectionHom I J I' J' f D ρ D' Φ φ)
    (hD : IsEhresmannConnection I J n f D) (hD' : IsEhresmannConnection I' J' n' ρ D')
    (hn : 1 ≤ n) (hn' : 1 ≤ n') {m : ℕ∞ω} {x : P} (hΦ : IsLocalDiffeomorphAt I I' m Φ x)
    (hm : 2 ≤ m) (u v : TangentSpace J (f x)) :
    mfderiv I I' Φ x (hD.curvature x u v) =
      hD'.curvature (Φ x) (mfderiv J J' φ (f x) u) (mfderiv J J' φ (f x) v) := by
  have hm0 : m ≠ 0 := (zero_lt_two.trans_le hm).ne'
  have hfD (w : TangentSpace I x) (hw : w ∈ D x) : mfderiv I I' Φ x w ∈ D' (Φ x) :=
    h.mfderiv_mem x hw
  -- Near `x`, the inverse differentials of `Φ` map horizontal vectors to horizontal vectors.
  have hfD' : ∀ᶠ y in 𝓝 x, ∀ w ∈ D' (Φ y), (mfderiv I I' Φ y).inverse w ∈ D y := by
    filter_upwards [hΦ.eventually] with y hy w hw
    have hinv := hy.isInvertible_mfderiv hm0
    exact h.mem_of_mfderiv_mem hD hD' hinv.injective.injOn (by rwa [hinv.self_apply_inverse])
  have key := distributionLeviForm_restrict_mfderiv (hD.isContMDiffDistribution.of_le hn)
    (hD'.isContMDiffDistribution.of_le hn') hΦ.contMDiffAt hm (hΦ.isInvertible_mfderiv hm0) hfD
    hfD' (hD.horizontalLift x u) (hD.horizontalLift x v)
  have hres (w : TangentSpace J (f x)) :
      (mfderiv I I' Φ x).toLinearMap.restrict hfD (hD.horizontalLift x w) =
        hD'.horizontalLift (Φ x) (mfderiv J J' φ (f x) w) :=
    Subtype.ext (h.mfderiv_horizontalLift hD hD' x w)
  rw [hres, hres] at key
  rw [hD.curvature_apply]
  refine Eq.trans ?_ (congrArg Subtype.val (hD'.curvature_apply (Φ x) _ _)).symm
  rw [key]
  -- Both sides are linear in the class of the Levi form; compare them on representatives.
  generalize distributionLeviForm D x (hD.horizontalLift x u) (hD.horizontalLift x v) = c
  induction c using Submodule.Quotient.induction_on with
  | _ w => simp [h.mfderiv_projection_ker hD hD']

end IsEhresmannConnectionHom

/-! ### Graph connections -/

section Graph

variable [IsRCLikeNormedField 𝕜] [CompleteSpace F] [FiniteDimensional 𝕜 E]

/-- **The curvature of a graph connection.** For a `C^n` family `A : E × F → (E →L[𝕜] F)` with
`1 ≤ n`, the curvature at `p` of the graph connection `v ↦ (v, A p v)` on `E × F → E` sends
`(v, w)` to the vertical vector `(0, DA_p (v, A p v) w - DA_p (w, A p w) v)`. -/
theorem coe_curvature_graphDistribution {A : E × F → E →L[𝕜] F} (hA : ContDiff 𝕜 n A)
    (hn : 1 ≤ n) (p : E × F) (v w : E) :
    ((isEhresmannConnection_graphDistribution hA).curvature p v w :
        TangentSpace 𝓘(𝕜, E × F) p) =
      ((0, fderiv 𝕜 A p (v, A p v) w - fderiv 𝕜 A p (w, A p w) v) : E × F) := by
  have hAd : Differentiable 𝕜 A := hA.differentiable (zero_lt_one.trans_le hn).ne'
  -- The horizontal vector fields `q ↦ (u, A q u)`, whose base component is constant.
  let V (u : E) : Π q : E × F, TangentSpace 𝓘(𝕜, E × F) q := fun q ↦ (u, A q u)
  have hVd (u : E) : Differentiable 𝕜 fun q : E × F ↦ ((u, A q u) : E × F) :=
    (differentiable_const u).prodMk (hAd.clm_apply (differentiable_const u))
  have hVD (u : E) : ∀ᶠ q in 𝓝 p, V u q ∈ graphDistribution A q :=
    Eventually.of_forall fun q ↦ mem_graphDistribution.2 rfl
  have hfst : mfderiv 𝓘(𝕜, E × F) 𝓘(𝕜, E) Prod.fst p = ContinuousLinearMap.fst 𝕜 E F :=
    (ContinuousLinearMap.fst 𝕜 E F).mfderiv_eq
  have hK := (isEhresmannConnection_graphDistribution hA).coe_curvature_mfderiv_apply hn
    (mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (hVd v p))
    (mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (hVd w p)) (hVD v) (hVD w)
  have hfv (u : E) : mfderiv 𝓘(𝕜, E × F) 𝓘(𝕜, E) Prod.fst p (V u p) = u := by
    rw [hfst]
    -- `rfl` rather than `simp`: the goal applies `ContinuousLinearMap.fst 𝕜 E F` to a vector of
    -- `TangentSpace 𝓘(𝕜, E × F) p`, which is `E × F` only up to unfolding, so `coe_fst'` does
    -- not rewrite. The goal is the first projection of the pair `(u, A p u)`.
    rfl
  rw [hfv v, hfv w] at hK
  -- The vertical part of the bracket `z` is `z - (z.1, A p z.1)`.
  refine hK.trans (((isEhresmannConnection_graphDistribution hA).projection_ker_apply p _).trans ?_)
  refine (congrArg (_ - ·) (horizontalLift_graphDistribution hA p _)).trans ?_
  rw [hfst]
  have hz : mlieBracket 𝓘(𝕜, E × F) (V v) (V w) p = lieBracket 𝕜 (V v) (V w) p :=
    congrFun mlieBracket_eq_lieBracket p
  -- The second component of the bracket of the graph fields is computed in `Graph.lean`.
  have hsnd := snd_lieBracket_eq_of_eventually_mem_graphDistribution (hAd p) (hVd v p) (hVd w p)
    (hVD v) (hVD w)
  -- Componentwise in `E × F`, which is `TangentSpace 𝓘(𝕜, E × F) p` by definition: the first
  -- component is `z.1 - z.1`, and the second is `z.2 - A p z.1`.
  refine Prod.ext (sub_self _) ?_
  change (mlieBracket 𝓘(𝕜, E × F) (V v) (V w) p).2 -
    A p (mlieBracket 𝓘(𝕜, E × F) (V v) (V w) p).1 = _
  rw [hz]
  exact sub_eq_of_eq_add' hsnd

/-- **The product connection is flat.** -/
@[simp]
theorem curvature_graphDistribution_zero (hA : ContDiff 𝕜 n (0 : E × F → E →L[𝕜] F)) :
    (isEhresmannConnection_graphDistribution hA).curvature = 0 := by
  -- The curvature only depends on the distribution, so compute it on the smooth product
  -- connection through the Levi form, whatever the smoothness `n`.
  have h₁ : ContDiff 𝕜 1 (0 : E × F → E →L[𝕜] F) := contDiff_const
  funext p
  have hD := isEhresmannConnection_graphDistribution hA
  have hD₁ := isEhresmannConnection_graphDistribution h₁
  refine (hD.curvature_eq_zero_iff_distributionLeviForm_eq_zero p).2
    ((hD₁.curvature_eq_zero_iff_distributionLeviForm_eq_zero p).1 ?_)
  refine LinearMap.ext fun (v : E) ↦ LinearMap.ext fun (w : E) ↦ Subtype.ext ?_
  -- The zero vertical vector, read in `TangentSpace 𝓘(𝕜, E × F) p`, is the zero of `E × F` by
  -- definition.
  change _ = (0 : E × F)
  refine (coe_curvature_graphDistribution h₁ le_rfl p v w).trans ?_
  simp only [fderiv_zero, Pi.zero_apply, zero_apply, sub_self]
  exact Prod.mk_zero_zero

end Graph

end TauCeti
