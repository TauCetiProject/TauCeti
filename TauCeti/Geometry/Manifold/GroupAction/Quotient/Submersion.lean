/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Quotient
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Diffeomorph

/-!
# Submersions whose fibres are the orbits of a free proper action

Let a finite-dimensional Lie group `G` act smoothly, freely and properly on a boundaryless manifold
`Q`. The orbit projection `Q → Q ⧸ G` is a submersion whose fibres are the orbits, but the orbit
space is often known under another name: a manifold `B` with a surjective submersion
`ρ : Q → B` whose fibres are the `G`-orbits, such as the target of a surjective homomorphism of
Lie groups whose kernel acts by left multiplication. Such a `ρ` has the infinitesimal properties
of the orbit projection.

* Its vertical tangent vectors are the orbit directions: `ker dρ_q = 𝔤 · q`
  (`ProperSMul.ker_mfderiv_eq_orbitTangent_of_isSubmersion`).
* Its target has dimension `dim Q - dim G`: `dim Q = dim B + dim G` as soon as `Q` is nonempty
  (`ProperSMul.finrank_eq_add_of_isSubmersion`).

A surjective `C^m` submersion `ρ` with these fibres and `m ≤ ∞` induces the diffeomorphism
`ProperSMul.diffeomorphOfOrbitSubmersion` from the orbit manifold to its target, sending `[x]` to
`ρ x`. The additive version is `ProperVAdd.diffeomorphOfOrbitSubmersion`.

These are the hypotheses under which reduction of cotangent bundles at zero can be presented by
`ρ` instead of the orbit projection.
-/

public section

noncomputable section

open Function Manifold Module TauCeti
open scoped ContDiff Manifold

namespace ProperSMul

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold I' ∞ Q] [MulAction G Q]
  [ContMDiffSMul I I' ∞ G Q] [ProperSMul G Q] [IsCancelSMul G Q]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {ρ : Q → B}

variable (I) in
/-- **The vertical tangent vectors of an orbit projection are the orbit directions.** For a free
proper action, a submersion `ρ : Q → B` whose fibres are the `G`-orbits has `ker dρ_q = 𝔤 · q`. -/
theorem ker_mfderiv_eq_orbitTangent_of_isSubmersion (hρ : IsSubmersion I' IB ∞ ρ)
    (hfib : ∀ q q', ρ q = ρ q' ↔ ∃ g : G, g • q = q') (q : Q) :
    (mfderiv I' IB ρ q).ker = (InfinitesimalAction.fundamental I G I' Q).orbitTangent q :=
  ker_mfderiv_eq_orbitTangent_fundamental_of_isSubmersionAt (I := I) (G := G)
    (IsCancelSMul.stabilizer_eq_bot q)
    (hρ.isSubmersionAt q) (by simp)
    (Filter.Eventually.of_forall fun g ↦ ((hfib q (g • q)).2 ⟨g, rfl⟩).symm)
    (Filter.Eventually.of_forall fun x hx ↦ (hfib x.2 x.1).1 hx.symm)

include I in
/-- **Dimension count for an orbit projection.** For a free proper action on a nonempty manifold,
a submersion `ρ : Q → B` whose fibres are the `G`-orbits has `dim Q = dim B + dim G`: the kernel
of `dρ_q` is the orbit tangent space, of dimension `dim G`. -/
theorem finrank_eq_add_of_isSubmersion [Nonempty Q]
    (hρ : IsSubmersion I' IB ∞ ρ) (hfib : ∀ q q', ρ q = ρ q' ↔ ∃ g : G, g • q = q') :
    finrank ℝ E' = finrank ℝ EB + finrank ℝ E := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space Q := t2Space_of_properSMul_of_t1Group (G := G)
  have hrank := (mfderiv I' IB ρ q).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 ((hρ.isSubmersionAt q).surjective_mfderiv (by simp)),
    finrank_top] at hrank
  have hker : finrank ℝ (LinearMap.ker (mfderiv I' IB ρ q).toLinearMap) = finrank ℝ E := by
    rw [ker_mfderiv_eq_orbitTangent_of_isSubmersion I hρ hfib q]
    exact (InfinitesimalAction.fundamental I G I' Q).finrank_orbitTangent_of_isotropy_eq_bot q
      (Lie.isotropy_eq_bot_of_stabilizer_eq_bot (I := I) (I' := I')
        (IsCancelSMul.stabilizer_eq_bot q))
  rw [hker] at hrank
  exact hrank.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]
  {m : ℕ∞ω}

variable (I) in
/-- **Canonical `C^m` diffeomorphism with any `C^m` orbit submersion.** For a free proper smooth
Lie group action of `G` on a boundaryless manifold `M` and `m ≤ ∞`, if `p : M → Q` is a surjective
`C^m` submersion whose fibres are the `G`-orbits (`p x = p y ↔ ∃ g : G, g • y = x`), then `p`
descends to a `C^m` diffeomorphism `(M ⧸ G) ≃ₘ^m Q` sending `[x]` to `p x`. -/
def diffeomorphOfOrbitSubmersion
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (hm : m ≤ ∞) (p : M → Q) (hp : IsSubmersion I' JQ m p) (hp_surj : Surjective p)
    (hfib : ∀ x y : M, p x = p y ↔ ∃ g : G, g • y = x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    _root_.MulAction.orbitRel.Quotient G M ≃ₘ^m⟮𝓘(ℝ, QuotientModelSpace E E'), JQ⟯ Q :=
  letI := orbitRelQuotientChartedSpace I G I' M
  let e : _root_.MulAction.orbitRel.Quotient G M ≃ Q :=
    (Quotient.congrRight fun x y ↦
      (_root_.MulAction.orbitRel_apply.trans _root_.MulAction.mem_orbit_iff).trans
        (hfib x y).symm).trans
      (Setoid.quotientKerEquivOfSurjective p hp_surj)
  e.diffeomorphOfSubmersions
    ((isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)).of_le hm)
    Quotient.mk_surjective hp (funext fun _ ↦ rfl)

variable (I) in
/-- `diffeomorphOfOrbitSubmersion` sends the orbit `[x]` to `p x`. -/
@[simp]
theorem diffeomorphOfOrbitSubmersion_mk
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (hm : m ≤ ∞) (p : M → Q) (hp : IsSubmersion I' JQ m p) (hp_surj : Surjective p)
    (hfib : ∀ x y : M, p x = p y ↔ ∃ g : G, g • y = x) (x : M) :
    letI := orbitRelQuotientChartedSpace I G I' M
    diffeomorphOfOrbitSubmersion I hm p hp hp_surj hfib
      (Quotient.mk (_root_.MulAction.orbitRel G M) x) = p x := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  rw [diffeomorphOfOrbitSubmersion, Equiv.diffeomorphOfSubmersions_apply]
  -- Both `Quotient.congrRight` and `Setoid.quotientKerEquivOfSurjective` compute on `Quotient.mk`
  -- by `Quot.lift_beta`, so `(e ∘ Quotient.mk _) x` is definitionally `p x`.
  rfl

variable (I) in
/-- Composing `diffeomorphOfOrbitSubmersion` with the orbit projection recovers `p`. -/
@[simp]
theorem diffeomorphOfOrbitSubmersion_comp_mk
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (hm : m ≤ ∞) (p : M → Q) (hp : IsSubmersion I' JQ m p) (hp_surj : Surjective p)
    (hfib : ∀ x y : M, p x = p y ↔ ∃ g : G, g • y = x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ⇑(diffeomorphOfOrbitSubmersion I hm p hp hp_surj hfib) ∘
      Quotient.mk (_root_.MulAction.orbitRel G M) = p := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  ext x
  exact diffeomorphOfOrbitSubmersion_mk I hm p hp hp_surj hfib x

variable (I) in
/-- The inverse of `diffeomorphOfOrbitSubmersion` sends `p x` back to `[x]`. -/
@[simp]
theorem diffeomorphOfOrbitSubmersion_symm_apply
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (hm : m ≤ ∞) (p : M → Q) (hp : IsSubmersion I' JQ m p) (hp_surj : Surjective p)
    (hfib : ∀ x y : M, p x = p y ↔ ∃ g : G, g • y = x) (x : M) :
    letI := orbitRelQuotientChartedSpace I G I' M
    (diffeomorphOfOrbitSubmersion I hm p hp hp_surj hfib).symm (p x) =
      Quotient.mk (_root_.MulAction.orbitRel G M) x := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  exact (diffeomorphOfOrbitSubmersion I hm p hp hp_surj hfib).symm_apply_eq.2
    (diffeomorphOfOrbitSubmersion_mk I hm p hp hp_surj hfib x).symm

end ProperSMul

namespace ProperVAdd

open ProperSMul (QuotientModelSpace)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [AddGroup G] [LieAddGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [AddAction G M]
  [ContMDiffVAdd I I' ∞ G M] [ProperVAdd G M] [IsCancelVAdd G M]
  {m : ℕ∞ω}

variable (I) in
/-- For a free proper smooth action of an additive Lie group `G` on a boundaryless manifold `M` and
`m ≤ ∞`, the canonical `C^m` diffeomorphism between `AddAction.orbitRel.Quotient G M` and the
target of any surjective `C^m` submersion `p : M → Q` whose fibres are the additive `G`-orbits. -/
def diffeomorphOfOrbitSubmersion
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (hm : m ≤ ∞) (p : M → Q) (hp : IsSubmersion I' JQ m p) (hp_surj : Surjective p)
    (hfib : ∀ x y : M, p x = p y ↔ ∃ g : G, g +ᵥ y = x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    _root_.AddAction.orbitRel.Quotient G M ≃ₘ^m⟮𝓘(ℝ, QuotientModelSpace E E'), JQ⟯ Q :=
  letI := orbitRelQuotientChartedSpace I G I' M
  letI := ProperSMul.orbitRelQuotientChartedSpace I (Multiplicative G) I' M
  (orbitRelQuotientDiffeomorphMultiplicative I G I' M m).trans
    (ProperSMul.diffeomorphOfOrbitSubmersion I (G := Multiplicative G) hm p hp hp_surj
      fun x y ↦ (hfib x y).trans Multiplicative.ofAdd.exists_congr_left)

variable (I) in
/-- `diffeomorphOfOrbitSubmersion` sends the additive orbit `[x]` to `p x`. -/
@[simp]
theorem diffeomorphOfOrbitSubmersion_mk
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (hm : m ≤ ∞) (p : M → Q) (hp : IsSubmersion I' JQ m p) (hp_surj : Surjective p)
    (hfib : ∀ x y : M, p x = p y ↔ ∃ g : G, g +ᵥ y = x) (x : M) :
    letI := orbitRelQuotientChartedSpace I G I' M
    diffeomorphOfOrbitSubmersion I hm p hp hp_surj hfib
      (Quotient.mk (_root_.AddAction.orbitRel G M) x) = p x := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  simp [diffeomorphOfOrbitSubmersion]

variable (I) in
/-- Composing `diffeomorphOfOrbitSubmersion` with the additive orbit projection recovers `p`. -/
@[simp]
theorem diffeomorphOfOrbitSubmersion_comp_mk
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (hm : m ≤ ∞) (p : M → Q) (hp : IsSubmersion I' JQ m p) (hp_surj : Surjective p)
    (hfib : ∀ x y : M, p x = p y ↔ ∃ g : G, g +ᵥ y = x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ⇑(diffeomorphOfOrbitSubmersion I hm p hp hp_surj hfib) ∘
      Quotient.mk (_root_.AddAction.orbitRel G M) = p := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  ext x
  exact diffeomorphOfOrbitSubmersion_mk I hm p hp hp_surj hfib x

variable (I) in
/-- The inverse of `diffeomorphOfOrbitSubmersion` sends `p x` back to `[x]`. -/
@[simp]
theorem diffeomorphOfOrbitSubmersion_symm_apply
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (hm : m ≤ ∞) (p : M → Q) (hp : IsSubmersion I' JQ m p) (hp_surj : Surjective p)
    (hfib : ∀ x y : M, p x = p y ↔ ∃ g : G, g +ᵥ y = x) (x : M) :
    letI := orbitRelQuotientChartedSpace I G I' M
    (diffeomorphOfOrbitSubmersion I hm p hp hp_surj hfib).symm (p x) =
      Quotient.mk (_root_.AddAction.orbitRel G M) x := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  exact (diffeomorphOfOrbitSubmersion I hm p hp hp_surj hfib).symm_apply_eq.2
    (diffeomorphOfOrbitSubmersion_mk I hm p hp hp_surj hfib x).symm

end ProperVAdd
