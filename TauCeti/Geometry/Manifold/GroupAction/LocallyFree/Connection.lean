/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Invariant
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Connection forms of locally free actions

Let a finite-dimensional real Lie group `G` act smoothly on a finite-dimensional manifold `M`, and
suppose the action is **locally free**: every isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}` is
trivial, so that each orbit map `ξ ↦ ξ_M(x)` is injective. For a free and proper action the
connection forms of the bundle of orbits, read on `M`, are `𝔤`-valued one-forms `A` with
`A(ξ_M) = -ξ` and `(g • ·)^* A = Ad(g) ∘ A`
(`ProperSMul.orbitConnectionForm_apply_fundamentalVectorField`,
`ProperSMul.mpullback_smul_orbitConnectionForm`). A locally free action has no bundle of orbits,
but this file constructs one-forms with the same two properties directly from a Riemannian metric.

Fix a smooth Riemannian metric `⟨·, ·⟩` on `M`. At each point `x`, the **Gram form**
`Γ_x(ξ, η) = ⟨ξ_M(x), η_M(x)⟩` is an inner product on `𝔤`, since `ξ ↦ ξ_M(x)` is injective. The
one-form `TauCeti.locallyFreeConnectionForm` sends a tangent vector `v` at `x` to `-ζ`, where `ζ`
is the unique element of `𝔤` with `Γ_x(ζ, η) = ⟨v, η_M(x)⟩` for all `η`: so `ζ_M(x)` is the
orthogonal projection of `v` onto the orbit tangent space `𝔤 · x`. Equivalently, `A_x(v) = ξ`
exactly when `v + ξ_M(x)` is orthogonal to `𝔤 · x`
(`TauCeti.locallyFreeConnectionForm_apply_eq_iff`). Hence

* `A(ξ_M) = -ξ` (`TauCeti.locallyFreeConnectionForm_apply_fundamentalVectorField`), and its
  kernel at `x` is the orthogonal complement of `𝔤 · x`, the horizontal space
  (`TauCeti.locallyFreeConnectionForm_apply_eq_zero_iff`);
* if `G` acts by isometries, then `(g • ·)^* A = Ad(g) ∘ A`
  (`TauCeti.mpullback_smul_locallyFreeConnectionForm`), since `g` carries `ξ_M` to `(Ad_g ξ)_M`
  (`TauCeti.mfderiv_smul_fundamentalVectorField`) and preserves orthogonality. For a commutative
  group, such as a torus, `A` is then invariant
  (`TauCeti.mpullback_smul_locallyFreeConnectionForm_of_isMulCommutative`).

The form is smooth because, in a basis `(eᵢ)` of `𝔤`, the Gram matrix `⟨(eᵢ)_M, (eⱼ)_M⟩` and the
pairings `⟨V, (eⱼ)_M⟩` with a smooth vector field `V` are smooth functions, and inversion of
continuous linear equivalences is smooth (`contDiffAt_map_inverse`).

A compact Lie group acting smoothly on a σ-compact Hausdorff manifold preserves some smooth
metric (`TauCeti.exists_contMDiffRiemannianMetric_inner_mfderiv`). So a locally free smooth
action of a compact Lie group has a one-form `A` with `A(ξ_M) = -ξ` and `(g • ·)^* A = Ad(g) ∘ A`
(`TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`). For the
right action `x · g = g⁻¹ • x`, whose fundamental vector fields are `-ξ_M`, this is a connection
form in the convention `A(ξ_right) = ξ`. For a torus acting locally freely on a regular level of
its moment map, it is the invariant connection on that level which the Duistermaat–Heckman
variation formula uses, now without assuming that the action is free.

## Main definitions

* `TauCeti.locallyFreeConnectionForm g h`: the connection form of a locally free action defined by
  orthogonal projection onto the orbits for the metric `g`.

## Main results

* `TauCeti.locallyFreeConnectionForm_apply_eq_iff`: `A_x(v) = ξ` exactly when `v + ξ_M(x)` is
  orthogonal to the orbit through `x`.
* `TauCeti.locallyFreeConnectionForm_apply_fundamentalVectorField`: `A(ξ_M) = -ξ`.
* `TauCeti.locallyFreeConnectionForm_apply_eq_zero_iff`: the kernel of `A_x` is the orthogonal
  complement of the orbit tangent space.
* `TauCeti.mpullback_smul_locallyFreeConnectionForm`: for an invariant metric,
  `(g • ·)^* A = Ad(g) ∘ A`.
* `TauCeti.mpullback_smul_locallyFreeConnectionForm_of_isMulCommutative`: for a commutative group
  and an invariant metric, `A` is invariant.
* `TauCeti.exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg`: a locally
  free smooth action of a compact Lie group has a connection form.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §1 (connection forms).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 30 (the connection on a level used for the Duistermaat–Heckman
  theorem).
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  (g : ContMDiffRiemannianMetric I' ∞ E' (fun x : M ↦ TangentSpace I' x))

/-! ### The pointwise construction -/

variable (I G I') in
/-- The orbit map `ξ ↦ ξ_M(x)` at `x`, as a continuous linear map from the Lie algebra. -/
private def orbitEval (x : M) : E →L[ℝ] E' :=
  -- Tangent vectors at `x` are vectors of the model fibre `E'`, whose norm is used below.
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ (fundamentalVectorField (G := G) (I := I) I' ξ x : E')
      map_add' := fun ξ η ↦ congrFun (fundamentalVectorField_add ξ η) x
      map_smul' := fun c ξ ↦ congrFun (fundamentalVectorField_smul c ξ) x }

variable (I G) in
/-- The pairing `v ↦ (η ↦ ⟨v, η_M(x)⟩)` of tangent vectors at `x` with the fundamental vector
fields there. -/
private def orbitPairing (x : M) : E' →L[ℝ] E →L[ℝ] ℝ :=
  (show E' →L[ℝ] E' →L[ℝ] ℝ from g.inner x).bilinearComp (ContinuousLinearMap.id ℝ E')
    (orbitEval I G I' x)

variable (I G) in
/-- The Gram form `Γ_x(ξ, η) = ⟨ξ_M(x), η_M(x)⟩` of the fundamental vector fields at `x`. -/
private def orbitGram (x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  (orbitPairing I G g x).comp (orbitEval I G I' x)

omit [LieGroup I ∞ G] [FiniteDimensional ℝ E'] [ContMDiffSMul I I' ∞ G M] in
private theorem orbitGram_apply (x : M) (ξ η : E) :
    orbitGram I G g x ξ η = g.inner x (fundamentalVectorField (G := G) (I := I) I' ξ x)
      (fundamentalVectorField (G := G) (I := I) I' η x) :=
  (rfl)

/-- The continuous dual of `E` has the dimension of `E`. -/
private theorem finrank_continuousDual : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
    (Subspace.dual_finrank_eq)

/-- At a point where the orbit map is injective, the Gram form is injective. -/
private theorem orbitGram_injective {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    Injective (orbitGram I G g x) := by
  refine (injective_iff_map_eq_zero (orbitGram I G g x)).2 fun ξ hξ ↦ ?_
  have hξξ : g.inner x (fundamentalVectorField (G := G) (I := I) I' ξ x)
      (fundamentalVectorField (G := G) (I := I) I' ξ x) = 0 := by
    rw [← orbitGram_apply]
    exact congrArg (· ξ) hξ
  have h0 : fundamentalVectorField (G := G) (I := I) I' ξ x = 0 := by
    by_contra hne
    exact (g.pos x _ hne).ne' hξξ
  have hmem := (InfinitesimalAction.mem_isotropy_iff (InfinitesimalAction.fundamental I G I' M) x
    (Z := show GroupLieAlgebra I G from ξ)).2 (by
      rw [InfinitesimalAction.fundamental_apply]
      exact h0)
  rw [hx, LieSubalgebra.mem_bot] at hmem
  exact hmem

/-- At a point where the action is locally free, the Gram form as a continuous linear
equivalence between `E` and its continuous dual. -/
private def orbitGramEquiv {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  (LinearMap.linearEquivOfInjective (orbitGram I G g x : E →ₗ[ℝ] E →L[ℝ] ℝ)
    (orbitGram_injective g hx) finrank_continuousDual.symm).toContinuousLinearEquiv

private theorem coe_orbitGramEquiv {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    (orbitGramEquiv g hx : E →L[ℝ] E →L[ℝ] ℝ) = orbitGram I G g x :=
  ContinuousLinearMap.ext fun _ ↦ rfl

variable (I G) in
/-- The value at `x` of the connection form: `v ↦ -Γ_x⁻¹ ⟨v, (·)_M(x)⟩`. -/
private def connectionFormAt (x : M) : E' →L[ℝ] E :=
  -((orbitGram I G g x).inverse.comp (orbitPairing I G g x))

private theorem connectionFormAt_apply {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) (v : E') :
    connectionFormAt I G g x v = -(orbitGramEquiv g hx).symm (orbitPairing I G g x v) := by
  rw [connectionFormAt, ← coe_orbitGramEquiv g hx, ContinuousLinearMap.inverse_equiv]
  rfl

/-- **The pointwise characterization.** At a point where the action is locally free,
`A_x(v) = ξ` exactly when `⟨v, η_M(x)⟩ + Γ_x(ξ, η) = 0` for every `η`. -/
private theorem connectionFormAt_eq_iff {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) (v : E') (ξ : E) :
    connectionFormAt I G g x v = ξ ↔
      ∀ η, orbitPairing I G g x v η + orbitGram I G g x ξ η = 0 := by
  rw [connectionFormAt_apply g hx, neg_eq_iff_eq_neg, ← coe_orbitGramEquiv g hx,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_eq, eq_comm,
    ContinuousLinearMap.ext_iff]
  refine forall_congr' fun η ↦ ?_
  rw [map_neg, neg_apply, neg_eq_iff_add_eq_zero, add_comm]

/-! ### Smoothness -/

omit [FiniteDimensional ℝ E'] in
/-- The inner product of two smooth vector fields is smooth. -/
private theorem contMDiffAt_inner {x₀ : M} {a b : ∀ y : M, TangentSpace I' y}
    (ha : ContMDiffAt I' I'.tangent ∞ (fun y ↦ (⟨y, a y⟩ : TangentBundle I' M)) x₀)
    (hb : ContMDiffAt I' I'.tangent ∞ (fun y ↦ (⟨y, b y⟩ : TangentBundle I' M)) x₀) :
    ContMDiffAt I' 𝓘(ℝ) ∞ (fun y ↦ g.inner y (a y) (b y)) x₀ :=
  (contMDiffAt_totalSpace_iff.mp
    ((g.contMDiff x₀).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) ha hb)).2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The fundamental vector fields are smooth. -/
private theorem contMDiffAt_fundamentalVectorField (ξ : E) (x₀ : M) :
    ContMDiffAt I' I'.tangent ∞ (fun y ↦ (⟨y, fundamentalVectorField (G := G) (I := I) I' ξ y⟩ :
      TangentBundle I' M)) x₀ :=
  contMDiff_fundamentalVectorField (m := ∞) (n := ∞) (by simp) ξ x₀

omit [FiniteDimensional ℝ E'] in
/-- The Gram form is a smooth function of the point. -/
private theorem contMDiffAt_orbitGram (x₀ : M) :
    ContMDiffAt I' 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (orbitGram I G g) x₀ := by
  let B := Module.finBasis ℝ E
  -- In the basis `B`, the Gram form is a combination of constant forms with coefficients the
  -- smooth functions `Γ(Bᵢ, Bⱼ)`.
  have hΓ : orbitGram I G g = fun y ↦ ∑ i, ∑ j, orbitGram I G g y (B i) (B j) •
      (LinearMap.toContinuousLinearMap (B.coord i)).smulRight
        (LinearMap.toContinuousLinearMap (B.coord j)) := by
    funext y
    refine ContinuousLinearMap.ext fun ξ ↦ ContinuousLinearMap.ext fun η ↦ ?_
    conv_lhs => rw [← B.sum_repr ξ, ← B.sum_repr η]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Basis.coord_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hΓ]
  exact contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_finsetSum fun j _ ↦
    (contMDiffAt_inner g (contMDiffAt_fundamentalVectorField _ x₀)
      (contMDiffAt_fundamentalVectorField _ x₀)).smul contMDiffAt_const

omit [FiniteDimensional ℝ E'] in
/-- The pairing of a smooth vector field with the fundamental vector fields is smooth. -/
private theorem contMDiffAt_orbitPairing {x₀ : M} {V : ∀ y : M, TangentSpace I' y}
    (hV : ContMDiffAt I' I'.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I' M)) x₀) :
    ContMDiffAt I' 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (fun y ↦ orbitPairing I G g y (V y)) x₀ := by
  let B := Module.finBasis ℝ E
  have hb : (fun y ↦ orbitPairing I G g y (V y)) = fun y ↦
      ∑ j, orbitPairing I G g y (V y) (B j) • LinearMap.toContinuousLinearMap (B.coord j) := by
    funext y
    refine ContinuousLinearMap.ext fun η ↦ ?_
    conv_lhs => rw [← B.sum_repr η]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hb]
  exact contMDiffAt_finsetSum fun j _ ↦
    (contMDiffAt_inner g hV (contMDiffAt_fundamentalVectorField _ x₀)).smul contMDiffAt_const

/-- For a locally free action, the pointwise connection forms make up a smooth one-form. -/
private theorem isSmoothForm_connectionFormAt
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    IsSmoothForm I' ∞ (fun x : M ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I' x) E (0 : Fin 1)
        (show TangentSpace I' x →L[ℝ] E from (connectionFormAt I G g x : E' →L[ℝ] E))) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  set e := trivializationAt E' (TangentSpace I' : M → Type _) x₀
  -- The local vector field `y ↦ e⁻¹ (v 0)`, constant in the trivialization, is smooth.
  have hV : ContMDiffAt I' I'.tangent ∞
      (fun y ↦ (⟨y, e.symmL ℝ y (v 0)⟩ : TangentBundle I' M)) x₀ := by
    refine (e.contMDiffAt_section_iff (mem_baseSet_trivializationAt E' _ x₀)).2 ?_
    refine (contMDiffAt_const (c := v 0)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E' _ x₀)] with y hy
    simp [e.symmL_apply hy, e.apply_mk_symm hy]
  -- The inverse of the Gram form is smooth near `x₀`, where the Gram form is invertible.
  have hinv : ContMDiffAt I' 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E) ∞
      (fun y ↦ (orbitGram I G g y).inverse) x₀ := by
    have hΓ := contMDiffAt_orbitGram g (I := I) (G := G) x₀
    have hc := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) (orbitGramEquiv g (h x₀))
    rw [coe_orbitGramEquiv] at hc
    exact hc.comp_contMDiffAt hΓ
  have hP := contMDiffAt_orbitPairing g (I := I) (G := G) hV
  refine ((hinv.clm_apply hP).neg).congr_of_eventuallyEq ?_
  filter_upwards with y
  rfl

/-! ### The connection form -/

/-- **The connection form of a locally free action.** For a smooth action of a Lie group `G` on
`M` with trivial isotropy algebras and a smooth Riemannian metric `g` on `M`, the `𝔤`-valued
one-form sending `v` at `x` to `-ζ`, where `ζ_M(x)` is the orthogonal projection of `v` onto the
orbit tangent space `𝔤 · x`. It takes the value `-ξ` on `ξ_M`
(`TauCeti.locallyFreeConnectionForm_apply_fundamentalVectorField`), and when `G` acts by
isometries it transforms by `Ad` (`TauCeti.mpullback_smul_locallyFreeConnectionForm`). -/
def locallyFreeConnectionForm
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    SmoothForm I' M E 1 :=
  ⟨fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I' x) E (0 : Fin 1)
      (show TangentSpace I' x →L[ℝ] E from (connectionFormAt I G g x : E' →L[ℝ] E)),
    (isSmoothForm_connectionFormAt g h).mem_smoothBundleForms⟩

variable {g} {h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥}

/-- **The connection form is orthogonal projection onto the orbits.** `A_x(v) = ξ` exactly when
`v + ξ_M(x)` is orthogonal to every fundamental vector field at `x`, that is, when `-ξ_M(x)` is
the orthogonal projection of `v` onto the orbit tangent space. -/
theorem locallyFreeConnectionForm_apply_eq_iff (x : M) (v : TangentSpace I' x)
    (ξ : GroupLieAlgebra I G) :
    (locallyFreeConnectionForm g h).val x ![v] = ξ ↔
      ∀ η : GroupLieAlgebra I G,
        g.inner x (v + fundamentalVectorField I' ξ x) (fundamentalVectorField I' η x) = 0 := by
  refine (connectionFormAt_eq_iff g (h x) v ξ).trans (forall_congr' fun η ↦ ?_)
  rw [map_add, add_apply]
  rfl

/-- **The connection form takes the value `-ξ` on `ξ_M`.** -/
@[simp]
theorem locallyFreeConnectionForm_apply_fundamentalVectorField (x : M)
    (ξ : GroupLieAlgebra I G) :
    (locallyFreeConnectionForm g h).val x ![fundamentalVectorField I' ξ x] = -ξ := by
  refine (locallyFreeConnectionForm_apply_eq_iff x _ (-ξ)).2 fun η ↦ ?_
  rw [fundamentalVectorField_neg, Pi.neg_apply, add_neg_cancel, map_zero,
    zero_apply]

/-- **The horizontal space is the orthogonal complement of the orbit.** The connection form
vanishes on `v` exactly when `v` is orthogonal to every fundamental vector field at `x`. -/
theorem locallyFreeConnectionForm_apply_eq_zero_iff (x : M) (v : TangentSpace I' x) :
    (locallyFreeConnectionForm g h).val x ![v] = 0 ↔
      ∀ η : GroupLieAlgebra I G, g.inner x v (fundamentalVectorField I' η x) = 0 := by
  refine (locallyFreeConnectionForm_apply_eq_iff x v 0).trans ?_
  rw [fundamentalVectorField_zero]
  simp only [Pi.zero_apply, add_zero]

/-- **The connection form of an invariant metric transforms by `Ad`.** If every element of `G`
acts by an isometry of `g`, then `(a • ·)^* A = Ad(a) ∘ A` for every `a ∈ G`. -/
theorem mpullback_smul_locallyFreeConnectionForm
    (hg : ∀ (a : G) (x : M) (v w : TangentSpace I' x),
      g.inner (a • x) (mfderiv I' I' (a • ·) x v) (mfderiv I' I' (a • ·) x w) = g.inner x v w)
    (a : G) :
    SmoothForm.mpullback (fun x : M ↦ a • x) (ContMDiffSMul.contMDiff_const_smul (I := I) a)
        (locallyFreeConnectionForm g h) =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a)
        (locallyFreeConnectionForm g h) := by
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, SmoothForm.mpullback_apply_one,
    SmoothForm.coe_mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a)]
  refine Eq.trans ?_ (RoughForm.mapCoeff_apply (F := E) (G := E)
    (Lie.adjointContinuousLinearMap (I := I) a) _ x _).symm
  set ξ : GroupLieAlgebra I G := (locallyFreeConnectionForm g h).val x ![v 0]
  refine (locallyFreeConnectionForm_apply_eq_iff (h := h) (a • x) _
    (Lie.adjointContinuousLinearMap (I := I) a ξ)).2 fun η ↦ ?_
  -- Write `η = Ad_a (Ad_{a⁻¹} η)` and move both fundamental vector fields back to `x`.
  have hη : η = Lie.adjointContinuousLinearMap (I := I) a
      (Lie.adjointContinuousLinearMap (I := I) a⁻¹ η) := by
    rw [← ContinuousLinearMap.comp_apply, ← Lie.adjointContinuousLinearMap_mul, mul_inv_cancel,
      Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]
  rw [hη, ← mfderiv_smul_fundamentalVectorField, ← mfderiv_smul_fundamentalVectorField, ← map_add,
    hg]
  exact (locallyFreeConnectionForm_apply_eq_iff x (v 0) ξ).1 rfl _

/-- **For a commutative group the connection form of an invariant metric is invariant.** For a
torus, for instance, the adjoint action is trivial, so `(a • ·)^* A = A`. -/
theorem mpullback_smul_locallyFreeConnectionForm_of_isMulCommutative [IsMulCommutative G]
    (hg : ∀ (a : G) (x : M) (v w : TangentSpace I' x),
      g.inner (a • x) (mfderiv I' I' (a • ·) x v) (mfderiv I' I' (a • ·) x w) = g.inner x v w)
    (a : G) :
    SmoothForm.mpullback (fun x : M ↦ a • x) (ContMDiffSMul.contMDiff_const_smul (I := I) a)
        (locallyFreeConnectionForm g h) = locallyFreeConnectionForm g h := by
  rw [mpullback_smul_locallyFreeConnectionForm hg, Lie.adjointContinuousLinearMap_eq_id]
  exact LinearMap.congr_fun (SmoothForm.mapCoeff_id (F := E)) _

/-- **Locally free actions of compact Lie groups have connection forms.** If a compact Lie group
`G` acts smoothly on a σ-compact Hausdorff manifold `M` with trivial isotropy algebras, then `M`
carries a `𝔤`-valued one-form `A` with `(a • ·)^* A = Ad(a) ∘ A` for every `a ∈ G` and
`A(ξ_M) = -ξ` for every `ξ ∈ 𝔤`. It is the connection form of a `G`-invariant metric
(`TauCeti.locallyFreeConnectionForm`). -/
theorem exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg
    [CompactSpace G] [T2Space M] [SigmaCompactSpace M]
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    ∃ A : SmoothForm I' M E 1,
      (∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
          (ContMDiffSMul.contMDiff_const_smul (I := I) a) A =
        SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a) A) ∧
      ∀ (x : M) (ξ : GroupLieAlgebra I G), A.val x ![fundamentalVectorField I' ξ x] = -ξ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T1Space G := I.t1Space G
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := I') (n := ⊤) (F := E')
    (E := fun x : M ↦ TangentSpace I' x)
  -- Haar averaging needs the action to be `C^(n + 1)` for a `C^n` metric; for `n = ∞` this is
  -- smoothness.
  have : ContMDiffSMul I I' (∞ + 1) G M := by
    rwa [ENat.coe_top_add_one]
  obtain ⟨g, hg⟩ := exists_contMDiffRiemannianMetric_inner_mfderiv (G := G) (n := ⊤) I g₀
  exact ⟨locallyFreeConnectionForm g h, mpullback_smul_locallyFreeConnectionForm hg,
    locallyFreeConnectionForm_apply_fundamentalVectorField⟩

end TauCeti
