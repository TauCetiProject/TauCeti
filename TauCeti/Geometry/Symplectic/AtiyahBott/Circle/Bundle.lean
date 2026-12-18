/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Commutative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli
public import TauCeti.Geometry.Symplectic.AtiyahBott.Circle.Surface
import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
import TauCeti.Geometry.Lie.MaurerCartan.Circle
import TauCeti.Geometry.Lie.Subgroup.Commutative

/-!
# The moduli torus of flat connections on a principal circle bundle

Let `P → B` be a smooth principal circle bundle, with structure group `U(1) = Circle`, over a
finite-dimensional boundaryless manifold `B`, and suppose that `P` carries a flat connection form
`A₀`. This holds for the trivial bundle, and over a closed oriented surface it holds exactly for
the bundles of degree zero, by Chern–Weil theory (which is not used here). This file identifies
the moduli space `TauCeti.PrincipalBundle.flatModuli` of flat connections on `P` modulo the gauge
group of `P` with the moduli space of flat connections on the trivial bundle, and hence with the
torus `H¹_dR(B) / 2π H¹(B; ℤ)`.

Write `ξ` for the generator of `t ↦ exp (i t)` in the Lie algebra of the circle.

* **Flat connections.** The structure group is commutative, so the connection forms on `P` are the
  translates `A₀ + π^* (a ξ)` of `A₀` by the real one-forms `a` on the base
  (`TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_eq_add_mpullback_proj`), and the
  curvature of `A₀ + π^* (a ξ)` is `π^* (da ξ)`. So the flat connections are exactly the translates
  by the closed one-forms (`TauCeti.closedFormsEquivFlatConnectionForms`).
* **Gauge transformations.** The gauge group of `P` is the group of smooth maps `ū : B → U(1)`
  (`TauCeti.PrincipalBundle.gaugeGroupEquivContMDiffMap`), acting by
  `u • A = A + π^* ((ū⁻¹)^* θ)`, and the Maurer–Cartan form `θ` of the circle pulls back to the
  real logarithmic derivative, `w^* θ = λ_w ξ` with `w⁻¹ dw = i λ_w`
  (`ContMDiffMap.mpullback_leftMaurerCartanForm_circle`). So `u` acts on the closed form `a` by
  `a ↦ a - λ_ū`, which is the gauge action `TauCeti.circleGaugeAction` on the trivial bundle.

Hence the gauge orbits of flat connections on `P` are the classes of closed forms modulo the real
logarithmic derivatives (`TauCeti.flatModuliEquivClosedFormsQuotient`), that is
`H¹_dR(B) / 2π H¹(B; ℤ)` (`TauCeti.flatModuliEquivDeRhamQuotient`). On a compact connected base
this is a torus `(ℝ / 2πℤ)^b` with `b = dim H¹_dR(B)`
(`TauCeti.nonempty_flatModuli_equiv_of_compactSpace`), and over a closed connected oriented surface
of genus `g` it is `(ℝ / 2πℤ)^(2g)` (`TauCeti.surfaceFlatModuliEquiv`), the Atiyah–Bott torus of
flat `U(1)`-connections. The identifications depend on the choice of `A₀`: changing it translates
the closed forms. They are equivalences of sets; no topology on `flatModuli` is constructed here.

## Main definitions

* `TauCeti.closedFormsEquivFlatConnectionForms`: the flat connections on `P` are the translates
  `A₀ + π^* (a ξ)` by the closed real one-forms `a`.
* `TauCeti.flatModuliEquivClosedFormsQuotient`: flat connections on `P` modulo gauge are the
  closed one-forms modulo the real logarithmic derivatives of circle-valued maps.
* `TauCeti.flatModuliEquivDeRhamQuotient`: flat connections on `P` modulo gauge are
  `H¹_dR(B) / 2π H¹(B; ℤ)`.
* `TauCeti.surfaceFlatModuliEquiv`: over a closed oriented surface of genus `g`, flat connections
  on `P` modulo gauge are the torus `(ℝ / 2πℤ)^(2g)`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (the torus of flat `U(1)`-connections over a
  surface of genus `g`).
-/

public section

noncomputable section

open Bundle Function Manifold Module MulOpposite TauCeti.PrincipalBundle
open scoped ContDiff Manifold Real
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

/-- The model space of the Lie algebra of the circle. -/
local notation "𝔲₁" => EuclideanSpace ℝ (Fin 1)

/-- The real line read in the Lie algebra of the circle: `t ↦ t ξ` for the generator `ξ` of
`t ↦ exp (i t)`. -/
local notation "ι₁" => ContinuousLinearMap.toSpanSingleton ℝ (M₁ := EuclideanSpace ℝ (Fin 1))
  (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ))

/-! ### The coordinate of the Lie algebra of the circle -/

/-- The coordinate `ξ ↦ Im (ι_* ξ)` of the Lie algebra of the circle, inverse to `t ↦ t ξ`. -/
private def circleCoord : 𝔲₁ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap imCircleLieAlgebra

private theorem circleCoord_comp_toSpanSingleton :
    circleCoord ∘L ι₁ = ContinuousLinearMap.id ℝ ℝ :=
  -- `ι₁ 1` is `1 • ξ` by definition of `toSpanSingleton`, and `circleCoord` is
  -- `imCircleLieAlgebra` by definition.
  ContinuousLinearMap.ext_ring <|
    (congrArg circleCoord (one_smul ℝ (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)))).trans
      imCircleLieAlgebra_mfderiv_circleExp

private theorem toSpanSingleton_comp_circleCoord :
    ι₁ ∘L circleCoord = ContinuousLinearMap.id ℝ 𝔲₁ :=
  ContinuousLinearMap.ext fun X ↦
    (DFunLike.congr_fun (ContinuousLinearMap.toSpanSingleton_apply_map_one ℝ _ :
      ι₁ = mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0) (circleCoord X)).trans
      (mfderiv_circleExp_imCircleLieAlgebra X)

variable {B : Type} [TopologicalSpace B]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  [IsManifold IB ∞ B] [IB.Boundaryless]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
  {β : 𝔲₁ →L[ℝ] 𝔲₁ →L[ℝ] 𝔲₁} (hβ : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β a b = ⁅a, b⁆)
  {A₀ : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) 𝔲₁ 1}

/-- The pullback along the bundle projection of the form `a ξ`, for a real one-form `a` on the
base. -/
local notation "liftξ " a:max =>
  SmoothForm.mpullback (proj Circle P) (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1))
    (SmoothForm.mapCoeff ι₁ a)

omit [IB.Boundaryless] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P] in
/-- The real forms on the base embed into the forms on the total space by `a ↦ π^* (a ξ)`. -/
private theorem lift_injective {k : ℕ} : Injective fun a : SmoothForm IB B ℝ k ↦ liftξ a := by
  have hsub := ManifoldTotalSpace.isSubmersion_proj ∞ Circle P IB (𝓡 1)
  refine (SmoothForm.mpullback_injective_of_surjective hsub.contMDiff
    (ManifoldTotalSpace.proj_surjective Circle P) (hsub.surjective_mfderiv (by simp))).comp ?_
  intro a a' h
  simpa [SmoothForm.mapCoeff_mapCoeff, circleCoord_comp_toSpanSingleton, SmoothForm.mapCoeff_id]
    using congrArg (SmoothForm.mapCoeff circleCoord) h

include hβ in
omit [IB.Boundaryless] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P] in
/-- The curvature of `A₀ + π^* (a ξ)` is `π^* (da ξ)` when `A₀` is flat: the Lie algebra of the
circle is commutative, so the curvature is the exterior derivative. -/
private theorem gaugeCurvature_add_lift (hA₀ : gaugeCurvature β A₀ = 0)
    (a : SmoothForm IB B ℝ 1) :
    gaugeCurvature β (A₀ + liftξ a) =
      SmoothForm.mpullback (proj Circle P) (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1))
        (SmoothForm.mapCoeff ι₁ (mextDerivₗ IB 1 a)) := by
  have hβ0 : β = 0 := ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦
    (hβ a b).trans (trivial_lie_zero (GroupLieAlgebra (𝓡 1) Circle)
      (GroupLieAlgebra (𝓡 1) Circle) a b)
  subst hβ0
  rw [gaugeCurvature_zero_bracket] at hA₀ ⊢
  rw [map_add, hA₀, zero_add, SmoothForm.mextDerivₗ_mpullback, SmoothForm.mextDerivₗ_mapCoeff]

include hβ in
omit [IB.Boundaryless] [∀ b, MulAction Circleᵐᵒᵖ (P b)]
  [PrincipalBundle Circle P] in
/-- When `A₀` is flat, `A₀ + π^* (a ξ)` is flat exactly when `a` is closed. -/
private theorem gaugeCurvature_add_lift_eq_zero_iff (hA₀ : gaugeCurvature β A₀ = 0)
    (a : SmoothForm IB B ℝ 1) :
    gaugeCurvature β (A₀ + liftξ a) = 0 ↔ a ∈ closedForms IB B 1 := by
  rw [gaugeCurvature_add_lift hβ hA₀, mem_closedForms_iff_mextDerivₗ_eq_zero]
  refine ⟨fun h ↦ lift_injective (P := P) ?_, fun h ↦ ?_⟩
  · simpa using h
  · rw [h, map_zero, map_zero]

/-! ### Flat connections as closed forms -/

/-- The translate `A₀ + π^* (a ξ)` of a flat connection form by a closed one-form `a` is a flat
connection form. -/
private theorem add_lift_mem_flatConnectionForms
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) (a : closedForms IB B 1) :
    A₀ + liftξ a.val ∈ flatConnectionForms Circle P IB (𝓡 1) hβ :=
  have hA₀' := (mem_flatConnectionForms_iff hβ).1 hA₀
  (mem_flatConnectionForms_iff hβ).2 ⟨hA₀'.1.add_mpullback_proj _,
    (gaugeCurvature_add_lift_eq_zero_iff hβ hA₀'.2 a.val).2 a.property⟩

/-- **The flat connections on a principal circle bundle are the translates of one of them by the
closed one-forms on the base.** If `A₀` is a flat connection form on `P`, then `a ↦ A₀ + π^* (a ξ)`
is a bijection from the closed real one-forms `a` on `B` onto the flat connection forms on `P`,
where `ξ` is the generator of `t ↦ exp (i t)`. -/
def closedFormsEquivFlatConnectionForms (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) :
    closedForms IB B 1 ≃ flatConnectionForms Circle P IB (𝓡 1) hβ :=
  Equiv.ofBijective (fun a ↦ ⟨A₀ + liftξ a.val, add_lift_mem_flatConnectionForms hβ hA₀ a⟩)
    ⟨fun a a' h ↦ Subtype.ext <| lift_injective (P := P) <|
      add_left_cancel (congrArg Subtype.val h), by
      rintro ⟨A, hA⟩
      have hA₀' := (mem_flatConnectionForms_iff hβ).1 hA₀
      have hA' := (mem_flatConnectionForms_iff hβ).1 hA
      obtain ⟨η, rfl, -⟩ := hA₀'.1.existsUnique_eq_add_mpullback_proj hA'.1
      have hη : SmoothForm.mapCoeff ι₁ (SmoothForm.mapCoeff circleCoord η) = η := by
        rw [SmoothForm.mapCoeff_mapCoeff, toSpanSingleton_comp_circleCoord,
          SmoothForm.mapCoeff_id, LinearMap.id_apply]
      have hmem : SmoothForm.mapCoeff circleCoord η ∈ closedForms IB B 1 := by
        rw [← gaugeCurvature_add_lift_eq_zero_iff hβ hA₀'.2, hη]
        exact hA'.2
      exact ⟨⟨_, hmem⟩, Subtype.ext (by simp only [hη])⟩⟩

/-- The flat connection of a closed one-form `a` is `A₀ + π^* (a ξ)`. -/
@[simp]
theorem coe_closedFormsEquivFlatConnectionForms_apply
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) (a : closedForms IB B 1) :
    (closedFormsEquivFlatConnectionForms hβ hA₀ a :
        SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) 𝔲₁ 1) =
      A₀ + SmoothForm.mpullback (proj Circle P)
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1)) (SmoothForm.mapCoeff ι₁ a.val) :=
  (rfl)

/-- **The gauge action on the translates of `A₀`.** A gauge function `u` of the circle bundle,
with smooth map `ū : B → U(1)` on the base, sends `A₀ + π^* (a ξ)` to `A₀ + π^* ((a - λ_ū) ξ)`,
where `λ_ū` is the real logarithmic derivative of `ū`, `ū⁻¹ dū = i λ_ū`. This is the gauge
action `TauCeti.circleGaugeAction` of `ū` on the connection `d + i a` of the trivial bundle. -/
theorem gaugeGroup_smul_add_mpullback_proj (hA₀ : PrincipalBundle.IsConnectionForm A₀)
    (u : gaugeGroup Circle P IB (𝓡 1)) (a : SmoothForm IB B ℝ 1) :
    u • (A₀ + liftξ a) =
      A₀ + liftξ (circleGaugeAction (gaugeGroupEquivContMDiffMap Circle P IB (𝓡 1) u) a) := by
  rw [(hA₀.add_mpullback_proj (SmoothForm.mapCoeff ι₁ a)).gaugeGroup_smul_eq_add_mpullback_proj u,
    ContMDiffMap.mpullback_leftMaurerCartanForm_circle, map_inv, ContMDiffMap.circleLogDeriv_inv,
    circleGaugeAction_apply, sub_eq_add_neg, map_add, map_add, map_neg, map_neg, add_assoc]

/-- Two translates of a connection form `A₀` by closed one-forms are related by a gauge
transformation exactly when the one-forms differ by the real logarithmic derivative of a
circle-valued map. -/
private theorem exists_smul_add_lift_eq_iff (hA₀ : PrincipalBundle.IsConnectionForm A₀)
    (a b : closedForms IB B 1) :
    (∃ u : gaugeGroup Circle P IB (𝓡 1), u • (A₀ + liftξ a.val) = A₀ + liftξ b.val) ↔
      -b + a ∈ circleLogDerivSubgroup IB B := by
  rw [mem_circleLogDerivSubgroup_iff,
    (gaugeGroupEquivContMDiffMap Circle P IB (𝓡 1)).surjective.exists]
  refine exists_congr fun u ↦ ?_
  rw [gaugeGroup_smul_add_mpullback_proj hA₀, add_right_inj, lift_injective.eq_iff,
    circleGaugeAction_apply, Submodule.coe_add, Submodule.coe_neg, sub_eq_iff_eq_add,
    ← sub_eq_iff_eq_add', eq_comm, neg_add_eq_sub]

/-! ### The moduli space -/

/-- **Flat connections on a principal circle bundle modulo gauge are closed one-forms modulo the
logarithmic derivatives.** If `P` carries a flat connection form `A₀`, then `A₀ + π^* (a ξ) ↦ a`
identifies the moduli space of flat connections on `P`, the flat connection forms modulo the gauge
group of `P`, with the closed real one-forms on `B` modulo the real logarithmic derivatives of the
smooth circle-valued maps, which is the moduli space of flat connections on the trivial circle
bundle. -/
def flatModuliEquivClosedFormsQuotient (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) :
    flatModuli Circle P IB (𝓡 1) hβ ≃ closedForms IB B 1 ⧸ circleLogDerivSubgroup IB B :=
  (Quotient.congr (closedFormsEquivFlatConnectionForms hβ hA₀) fun a b ↦ by
    rw [QuotientAddGroup.leftRel_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      ← exists_smul_add_lift_eq_iff ((mem_flatConnectionForms_iff hβ).1 hA₀).1 b a]
    simp only [Subtype.ext_iff, SubMulAction.val_smul,
      coe_closedFormsEquivFlatConnectionForms_apply]).symm

/-- The moduli class of the flat connection `A₀ + π^* (a ξ)` is the class of `a`. -/
@[simp]
theorem flatModuliEquivClosedFormsQuotient_mk
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) (a : closedForms IB B 1) :
    flatModuliEquivClosedFormsQuotient hβ hA₀
        (Quotient.mk'' (closedFormsEquivFlatConnectionForms hβ hA₀ a)) =
      (QuotientAddGroup.mk a : closedForms IB B 1 ⧸ circleLogDerivSubgroup IB B) := by
  rw [flatModuliEquivClosedFormsQuotient, Equiv.symm_apply_eq]
  exact (Quotient.congr_mk _ _ a).symm

variable [FiniteDimensional ℝ EB] [T2Space B]

/-- **Flat connections on a principal circle bundle modulo gauge are `H¹_dR(B) / 2π H¹(B; ℤ)`.**
If `P` carries a flat connection form `A₀`, then `A₀ + π^* (a ξ) ↦ [a]` identifies the moduli
space of flat connections on `P` with the quotient of the first de Rham cohomology of the base by
the classes with periods in `2πℤ`. -/
def flatModuliEquivDeRhamQuotient (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) :
    flatModuli Circle P IB (𝓡 1) hβ ≃
      deRhamCohomology IB B 1 ⧸ deRhamCohomology.circlePeriodLattice IB B :=
  (flatModuliEquivClosedFormsQuotient hβ hA₀).trans (flatCircleModuliEquiv IB B).toEquiv

/-- The moduli class of the flat connection `A₀ + π^* (a ξ)` is the class of `[a]` in
`H¹_dR(B) / 2π H¹(B; ℤ)`. -/
@[simp]
theorem flatModuliEquivDeRhamQuotient_mk
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) (a : closedForms IB B 1) :
    flatModuliEquivDeRhamQuotient hβ hA₀
        (Quotient.mk'' (closedFormsEquivFlatConnectionForms hβ hA₀ a)) =
      (QuotientAddGroup.mk (deRhamCohomology.mk IB 1 a) :
        deRhamCohomology IB B 1 ⧸ deRhamCohomology.circlePeriodLattice IB B) := by
  rw [flatModuliEquivDeRhamQuotient, Equiv.trans_apply, flatModuliEquivClosedFormsQuotient_mk]
  exact flatCircleModuliEquiv_mk a

/-- **On a compact connected base, flat connections on a principal circle bundle modulo gauge form
the torus `(ℝ / 2πℤ)^b`**, `b = dim H¹_dR(B)`, as soon as the bundle carries a flat connection. -/
theorem nonempty_flatModuli_equiv_of_compactSpace [CompactSpace B] [PathConnectedSpace B]
    (hA₀ : A₀ ∈ flatConnectionForms Circle P IB (𝓡 1) hβ) :
    Nonempty (flatModuli Circle P IB (𝓡 1) hβ ≃
      (Fin (finrank ℝ (deRhamCohomology IB B 1)) → AddCircle (2 * π))) :=
  (nonempty_flatCircleModuli_addEquiv_of_compactSpace IB B).map fun e ↦
    (flatModuliEquivClosedFormsQuotient hβ hA₀).trans e.toEquiv

section Surface

variable {B E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [PathConnectedSpace B] [ChartedSpace E B]
  [IsManifold 𝓘(ℝ, E) ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P 𝓘(ℝ, E) (𝓡 1)]
  {β : 𝔲₁ →L[ℝ] 𝔲₁ →L[ℝ] 𝔲₁} (hβ : ∀ a b : GroupLieAlgebra (𝓡 1) Circle, β a b = ⁅a, b⁆)
  {A₀ : SmoothForm (𝓘(ℝ, E).prod (𝓡 1)) (ManifoldTotalSpace Circle P) 𝔲₁ 1}

/-- **Flat connections on a principal circle bundle over a closed oriented surface of genus `g`,
modulo gauge, form the torus `(ℝ / 2πℤ)^(2g)`**, as soon as the bundle carries a flat connection
`A₀`, for instance when it has degree zero. The class of `A₀ + π^* (a ξ)` goes to the point of the
flat connection `d + i a` on the trivial bundle (`TauCeti.surfaceFlatModuliEquiv_mk_apply`), whose
coordinates are the periods of `a` modulo `2π` on `2g` integral homology classes. -/
def surfaceFlatModuliEquiv (hA₀ : A₀ ∈ flatConnectionForms Circle P 𝓘(ℝ, E) (𝓡 1) hβ)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) B (Fin 2)) (hn : finrank ℝ E = 2) :
    haveI := FiniteCWType.of_isManifold B 𝓘(ℝ, E)
    flatModuli Circle P 𝓘(ℝ, E) (𝓡 1) hβ ≃
      (Fin (2 * RiemannSurface.genus B) → AddCircle (2 * π)) :=
  (flatModuliEquivClosedFormsQuotient hβ hA₀).trans (surfaceFlatCircleHolonomyEquiv o hn).toEquiv

/-- The torus point of the class of the flat connection `A₀ + π^* (a ξ)` over a closed oriented
surface is that of the flat connection `d + i a` on the trivial bundle, whose coordinates are the
periods of `a` modulo `2π` on `2g` integral homology classes
(`TauCeti.surfaceFlatCircleHolonomyEquiv_mk_apply`). -/
theorem surfaceFlatModuliEquiv_mk_apply
    (hA₀ : A₀ ∈ flatConnectionForms Circle P 𝓘(ℝ, E) (𝓡 1) hβ)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) B (Fin 2)) (hn : finrank ℝ E = 2)
    (a : closedForms 𝓘(ℝ, E) B 1) :
    haveI := FiniteCWType.of_isManifold B 𝓘(ℝ, E)
    surfaceFlatModuliEquiv hβ hA₀ o hn
        (Quotient.mk'' (closedFormsEquivFlatConnectionForms hβ hA₀ a)) =
      surfaceFlatCircleHolonomyEquiv o hn (QuotientAddGroup.mk a) := by
  rw [surfaceFlatModuliEquiv, Equiv.trans_apply, flatModuliEquivClosedFormsQuotient_mk]
  -- `e.toEquiv x` and `e x` agree by definition of the coercion of an `AddEquiv`.
  exact (rfl)

end Surface

end TauCeti
