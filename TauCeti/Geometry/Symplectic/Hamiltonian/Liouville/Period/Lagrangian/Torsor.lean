/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Class
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Restrict
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The torsor cocycle of a regular Lagrangian torus fibration

Let `σ` be a symplectic form on a boundaryless manifold `M` and let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ_b ⊆ T*_b B`. The cotangent space `T*_b B` acts transitively on the fibre over
`b`, with stabilizer `Λ_b`, so two points `x` and `x'` of a fibre differ by a well-defined class
`[x, x'] ∈ T*_b B ⧸ Λ_b` (`IsLagrangianTorusFibration.fiberDiff`), the class of the covectors `ξ`
with `x' = (-ξ) • x`. With the sign convention of the section map, `x'` is `x` moved by `ξ`.

`π` need not have a global section, but it has smooth Lagrangian sections over a neighbourhood of
every point (`IsLagrangianTorusFibration.exists_isLagrangianSectionOn`); a smooth section over an
open set `V` pulling `σ` back to zero is recorded by `TauCeti.SmoothTwoForm.IsLagrangianSectionOn`.
This file builds Duistermaat's torsor cocycle of such local sections and proves that its class is
the Lagrangian class: the obstruction to a global Lagrangian section, and so to `π` being its model
`T*B/Λ`, with no global section of `π` assumed.

* **Two local Lagrangian sections differ by a local closed one-form**
  (`IsLagrangianTorusFibration.exists_eventually_fiberAction_eq_of_isLagrangianSectionOn`): if `s`
  and `s'` are smooth Lagrangian sections over an open set `V`, near every point of `V` there is a
  smooth one-form `a` on `B`, closed there, with `s'(y) = (-a_y) • s(y)`. Over `V` the sections are
  global sections of the restricted fibration `π⁻¹(V) → V` (`restrictPreimage`), on which the
  section map of `s` lifts `s'` to a local covector field; the cotangent inclusion of `V` into `B`
  and a bump function turn it into a one-form on `B`, which is closed because both sections are
  Lagrangian. Conversely, moving a local Lagrangian section by a one-form closed on `V` gives a
  local Lagrangian section (`exists_isLagrangianSectionOn_fiberAction_eq`).
* **The difference of two local Lagrangian sections** `s, s'` over `V` is therefore a section
  `[s, s']` of the sheaf `Z¹/Λ` of closed one-forms modulo the period lattice
  (`IsLagrangianTorusFibration.sectionDiff`, `TauCeti.closedFormModPresheaf`).
* **The torsor cocycle.** For smooth Lagrangian sections `s i` over the members `U i` of an open
  cover, the differences `t_ij = [s_i, s_j]` on `U i ∩ U j`, so that `s_j = s_i + t_ij`, form a
  Čech one-cocycle (`IsLagrangianTorusFibration.torsorCochain`,
  `IsLagrangianTorusFibration.torsorCocycle`). Other local Lagrangian sections `s' i` change it by
  the coboundary of the `[s_i, s'_i]`
  (`IsLagrangianTorusFibration.d₀₁_sectionDiff_eq_torsorCochain_sub`), so its class does not
  depend on them (`IsLagrangianTorusFibration.toHomology_torsorCocycle_eq`).
* **The class is the obstruction to a Lagrangian section.** A global smooth Lagrangian section `s'`
  makes the cocycle the coboundary of the `[s', s_i]`; conversely, if the cocycle is the coboundary
  of sections `β i` of `Z¹/Λ`, the points `s_i - β_i` agree on the overlaps and glue to a smooth
  global Lagrangian section, being near every point a local Lagrangian section moved by a closed
  one-form (`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_d₀₁_eq_torsorCochain`,
  `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero`).
  With the identification of fibrations having a Lagrangian section with their period torus
  bundle, the class vanishes exactly when `π` is symplectomorphic over `B` to `T*B/Λ`
  (`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_torsorCocycle_eq_zero`).
* **Comparison with a global section.** If `π` has a smooth section `s₀` and `dα_i = s₀^* σ` on
  `U i`, the sections `s₀` moved by `α i` are local Lagrangian sections
  (`IsLagrangianTorusFibration.isLagrangianSectionOn_sectionMapGraph`) whose torsor cochain is the
  primitive cochain `[α j - α i]` (`TauCeti.primitiveCochain`,
  `IsLagrangianTorusFibration.torsorCochain_sectionMapGraph`). So the torsor class of any local
  Lagrangian sections is the section-relative Lagrangian class of that file
  (`IsLagrangianTorusFibration.toHomology_torsorCocycle_eq_toHomology_primitiveCocycle`).

All classes live in the degree one Čech cohomology of a fixed open cover. Independence of the
cover, and the comparison of the connecting image in `H²(B; Λ)` with the Chern class, are not
treated here.

## Main definitions

* `TauCeti.SmoothTwoForm.IsLagrangianSectionOn`: a smooth section over an open set pulling the
  form back to zero.
* `IsLagrangianTorusFibration.fiberDiff`: the difference of two points of a fibre, modulo `Λ`.
* `IsLagrangianTorusFibration.sectionDiff`: the difference of two local Lagrangian sections, a
  section of `Z¹/Λ`.
* `IsLagrangianTorusFibration.torsorCochain`, `IsLagrangianTorusFibration.torsorCocycle`: the
  torsor cocycle `s_j = s_i + t_ij` of local Lagrangian sections.

## Main results

* `IsLagrangianTorusFibration.exists_eventually_fiberAction_eq_of_isLagrangianSectionOn`: two
  local Lagrangian sections differ locally by a closed one-form.
* `IsLagrangianTorusFibration.torsorCochain_mem_cocycles₁`: the torsor cochain is a cocycle.
* `IsLagrangianTorusFibration.toHomology_torsorCocycle_eq`: its class does not depend on the local
  Lagrangian sections.
* `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero`,
  `IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_torsorCocycle_eq_zero`: the
  class vanishes exactly when `π` has a smooth Lagrangian section, and exactly when `π` is
  symplectomorphic over `B` to `T*B/Λ`.
* `IsLagrangianTorusFibration.toHomology_torsorCocycle_eq_toHomology_primitiveCocycle`: when `π`
  has a smooth section, the class is the class of the primitive cocycle of that section.

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, apart from
`TauCeti.SmoothTwoForm.IsLagrangianSectionOn`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the sheaf of local Lagrangian sections and the Lagrangian class).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2.
-/

public section

noncomputable section

open Bundle (TotalSpace)
open CategoryTheory Opposite TopologicalSpace Function Set Filter
open scoped ContDiff Manifold Topology

universe u v

namespace TauCeti.SmoothTwoForm

variable {E H M H' : Type*} {F : Type v} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]

variable (σ : SmoothTwoForm I M) (J) (π : M → B) in
/-- **A smooth Lagrangian section over an open set.** The map `s : B → M` is smooth on `V`, is a
section of `π` over `V`, and pulls `σ` back to zero at every point of `V`. For a regular Lagrangian
torus fibration, a smooth section over `V` pulling `σ` back to zero has Lagrangian tangent images,
since the base has half the dimension of `M`; these are the local Lagrangian sections of
Duistermaat's torsor cocycle. -/
structure IsLagrangianSectionOn (V : Set B) (s : B → M) : Prop where
  /-- The section is smooth on `V`. -/
  contMDiffOn : ContMDiffOn J I ∞ s V
  /-- The section is a section of `π` over `V`. -/
  proj_apply : ∀ b ∈ V, π (s b) = b
  /-- The section pulls `σ` back to zero at every point of `V`. -/
  eval₂_eq_zero : ∀ b ∈ V, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s b) (mfderiv J I s b v) (mfderiv J I s b w) = 0

namespace IsLagrangianSectionOn

variable {σ : SmoothTwoForm I M} {π : M → B} {V W : Set B} {s : B → M}

/-- A Lagrangian section over `V` is a Lagrangian section over every smaller set. -/
theorem mono (hs : σ.IsLagrangianSectionOn J π V s) (hWV : W ⊆ V) :
    σ.IsLagrangianSectionOn J π W s :=
  ⟨hs.contMDiffOn.mono hWV, fun b hb ↦ hs.proj_apply b (hWV hb),
    fun b hb ↦ hs.eval₂_eq_zero b (hWV hb)⟩

end IsLagrangianSectionOn

end TauCeti.SmoothTwoForm

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M H' : Type*} {F : Type v} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-! ### The difference of two points of a fibre -/

/-- **The difference of two points of a fibre.** For points `x` and `x'` of the fibre over `b`, the
class modulo the period lattice `Λ_b` of the covectors `ξ` at `b` with `x' = (-ξ) • x`: the negative
of the class of `x'` under the identification `T*_b B ⧸ Λ_b ≃ₜ π⁻¹(b)` of the orbit map of `x`
(`quotientPeriodLatticeHomeomorph`). With the sign of the section map (`sectionMap`), `x'` is `x`
moved by `ξ`. -/
def fiberDiff {b : B} (x x' : π ⁻¹' {b}) : (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc b :=
  -(h.quotientPeriodLatticeHomeomorph hσc b x).symm x'

/-- The difference of `x` and `x'` is the class of `ξ` exactly when `x' = (-ξ) • x`. -/
theorem fiberDiff_eq_mk_iff {b : B} (x x' : π ⁻¹' {b}) (ξ : F →L[ℝ] ℝ) :
    h.fiberDiff hσc x x' = QuotientAddGroup.mk ξ ↔ h.fiberAction hσc b (-ξ) x = x' := by
  rw [fiberDiff, neg_eq_iff_eq_neg, ← QuotientAddGroup.mk_neg, Homeomorph.symm_apply_eq,
    quotientPeriodLatticeHomeomorph_mk, eq_comm]

/-- The difference of `x` and its image under the action of `-ξ` is the class of `ξ`. -/
@[simp]
theorem fiberDiff_fiberAction {b : B} (x : π ⁻¹' {b}) (ξ : F →L[ℝ] ℝ) :
    h.fiberDiff hσc x (h.fiberAction hσc b (-ξ) x) = QuotientAddGroup.mk ξ :=
  (h.fiberDiff_eq_mk_iff hσc x _ ξ).2 rfl

/-- The difference of a point with itself is zero. -/
@[simp]
theorem fiberDiff_self {b : B} (x : π ⁻¹' {b}) : h.fiberDiff hσc x x = 0 := by
  rw [← QuotientAddGroup.mk_zero, h.fiberDiff_eq_mk_iff, neg_zero, h.fiberAction_zero]

/-- **Differences add up**: the difference of `x` and `x''` is the difference of `x` and `x'` plus
the difference of `x'` and `x''`. -/
theorem fiberDiff_add_fiberDiff {b : B} (x x' x'' : π ⁻¹' {b}) :
    h.fiberDiff hσc x x' + h.fiberDiff hσc x' x'' = h.fiberDiff hσc x x'' := by
  obtain ⟨ξ, hξ⟩ := QuotientAddGroup.mk_surjective (h.fiberDiff hσc x x')
  obtain ⟨η, hη⟩ := QuotientAddGroup.mk_surjective (h.fiberDiff hσc x' x'')
  rw [← hξ, ← hη, ← QuotientAddGroup.mk_add, eq_comm, h.fiberDiff_eq_mk_iff, neg_add, add_comm,
    h.fiberAction_add, (h.fiberDiff_eq_mk_iff hσc x x' ξ).1 hξ.symm,
    (h.fiberDiff_eq_mk_iff hσc x' x'' η).1 hη.symm]

/-- The differences of three points of a fibre satisfy the cocycle identity. -/
theorem fiberDiff_sub_fiberDiff_add_fiberDiff {b : B} (x x' x'' : π ⁻¹' {b}) :
    h.fiberDiff hσc x' x'' - h.fiberDiff hσc x x'' + h.fiberDiff hσc x x' = 0 := by
  rw [← h.fiberDiff_add_fiberDiff hσc x x' x'']
  abel

/-- For points `x, x'` and `y, y'` of one fibre, `[y, y'] - [x, x'] = [x', y'] - [x, y]`, writing
`[x, x']` for the difference of `x` and `x'`. -/
theorem fiberDiff_sub_fiberDiff {b : B} (x x' y y' : π ⁻¹' {b}) :
    h.fiberDiff hσc y y' - h.fiberDiff hσc x x' = h.fiberDiff hσc x' y' - h.fiberDiff hσc x y := by
  rw [sub_eq_sub_iff_add_eq_add, add_comm, h.fiberDiff_add_fiberDiff hσc x y y', add_comm,
    h.fiberDiff_add_fiberDiff]

/-- **A point is determined by its difference with a given point.** -/
theorem fiberDiff_inj {b : B} {x x' x'' : π ⁻¹' {b}} :
    h.fiberDiff hσc x x' = h.fiberDiff hσc x x'' ↔ x' = x'' := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ rfl⟩
  obtain ⟨ξ, hξ⟩ := QuotientAddGroup.mk_surjective (h.fiberDiff hσc x x')
  exact ((h.fiberDiff_eq_mk_iff hσc x x' ξ).1 hξ.symm).symm.trans
    ((h.fiberDiff_eq_mk_iff hσc x x'' ξ).1 (hx.symm.trans hξ.symm))

/-- **Points moved by representatives of a difference agree.** If the difference of `x` and `x'`
is `[ξ'] - [ξ]`, then `x` moved by the action of `ξ` is `x'` moved by the action of `ξ'`. -/
theorem fiberAction_eq_fiberAction_of_fiberDiff_eq {b : B} {x x' : π ⁻¹' {b}} {ξ ξ' : F →L[ℝ] ℝ}
    (hd : h.fiberDiff hσc x x' = QuotientAddGroup.mk ξ' - QuotientAddGroup.mk ξ) :
    h.fiberAction hσc b ξ x = h.fiberAction hσc b ξ' x' := by
  have hx := (h.fiberDiff_eq_mk_iff hσc x (h.fiberAction hσc b ξ x) (-ξ)).2 (by rw [neg_neg])
  have hx' := (h.fiberDiff_eq_mk_iff hσc x' (h.fiberAction hσc b ξ' x') (-ξ')).2 (by rw [neg_neg])
  rw [← h.fiberDiff_inj hσc (x := x), hx,
    ← h.fiberDiff_add_fiberDiff hσc x x' (h.fiberAction hσc b ξ' x'), hd, hx',
    QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg]
  abel

/-! ### Local Lagrangian sections as sections of a restricted fibration -/

section Restrict

variable (V : Opens B) {s : B → M} (hs : σ.IsLagrangianSectionOn J π V s)

/-- A Lagrangian section of `π` over the open set `V`, as a global section of the restriction
`π⁻¹(V) → V`. -/
private def restrictSection (b : V) : V.comap ⟨π, h.contMDiff.continuous⟩ :=
  ⟨s b, by simp [hs.proj_apply b b.property]⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ B] [T2Space M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] in
private theorem proj_restrictSection (b : V) :
    (⟨π (h.restrictSection V hs b), (h.restrictSection V hs b).property⟩ : V) = b :=
  Subtype.ext (hs.proj_apply b b.property)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ B] [T2Space M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] in
private theorem contMDiff_restrictSection : ContMDiff J I ∞ (h.restrictSection V hs) := fun b ↦
  (ContMDiffAt.subtypeVal_comp_iff _ _ b).1 <| contMDiffAt_subtype_iff.2 <|
    hs.contMDiffOn.contMDiffAt (V.isOpen.mem_nhds b.property)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ B] [T2Space M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] in
private theorem mfderiv_restrictSection_apply (b : V) (v : TangentSpace J b) :
    mfderiv J I (h.restrictSection V hs) b v = mfderiv J I s b v :=
  Manifold.mfderiv_apply_of_subtype_val_comp_eq (x := b) (rfl : Subtype.val ∘
    h.restrictSection V hs = s ∘ Subtype.val) v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space B] in
/-- The restricted section pulls the restricted form back to zero. -/
private theorem mpullback_restrictSection :
    SmoothForm.mpullback (h.restrictSection V hs) (h.contMDiff_restrictSection V hs)
      (SmoothForm.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
        contMDiff_subtypeVal σ) = 0 :=
  SmoothBundleForm.ext_eval₂ fun b v w ↦ by
    rw [SmoothForm.eval₂_mpullback, SmoothTwoForm.eval₂_mpullback_subtype_val,
      h.mfderiv_restrictSection_apply, h.mfderiv_restrictSection_apply]
    exact (hs.eval₂_eq_zero b b.property v w).trans (by simp)

/-- The restricted section moved by the restriction of a one-form `γ` on `B` is, in `M`, the
section moved by `γ`. -/
private theorem coe_sectionMapGraph_restrictSection (γ : SmoothForm J B ℝ 1) (b : V) :
    ((h.restrictPreimage V).sectionMapGraph (hσc.mpullback _ _) (h.proj_restrictSection V hs)
        (SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ) b : M) =
      h.fiberAction hσc b (-SmoothForm.degreeOneEquiv γ b) ⟨s b, hs.proj_apply b b.property⟩ := by
  refine (congrArg Subtype.val (((h.restrictPreimage V).sectionMapGraph_apply (hσc.mpullback _ _)
    (h.proj_restrictSection V hs) _ b).trans ((h.restrictPreimage V).sectionMap_mk
      (hσc.mpullback _ _) (h.proj_restrictSection V hs) b _))).trans ?_
  refine (h.coe_fiberAction_restrictPreimage hσc V b _ _).trans ?_
  rw [SmoothForm.degreeOneEquiv_mpullback, ContinuousLinearMap.comp_mfderiv_subtype_val]
  -- The fibre points agree: the restricted section takes the values of `s`.
  rfl

end Restrict

variable [BoundarylessManifold J B]

/-! ### Moving a local Lagrangian section by a closed one-form -/

/-- **Moving a local Lagrangian section by a closed one-form.** Let `s` be a smooth Lagrangian
section of `π` over an open set `V`, and let `γ` be a smooth one-form on `B` which is closed on `V`.
Then `s` moved by `γ`, the section `y ↦ (-γ_y) • s(y)` over `V`, is again a smooth Lagrangian
section over `V`. -/
theorem exists_isLagrangianSectionOn_fiberAction_eq {V : Opens B} {s : B → M}
    (hs : σ.IsLagrangianSectionOn J π V s) (γ : SmoothForm J B ℝ 1)
    (hγ : ∀ y ∈ V, (mextDerivₗ J 1 γ).val y = 0) :
    ∃ s' : B → M, σ.IsLagrangianSectionOn J π V s' ∧ ∀ (y : B) (hy : y ∈ V),
      s' y = h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs.proj_apply y hy⟩ := by
  set W := V.comap ⟨π, h.contMDiff.continuous⟩
  have h' := h.restrictPreimage V
  have hσc' := hσc.mpullback (Subtype.val : W → M) contMDiff_subtypeVal
  set γV := SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ
  -- The restricted section moved by the restriction of `γ`.
  set m := h'.sectionMapGraph hσc' (h.proj_restrictSection V hs) γV
  have hmm : ContMDiff J I ∞ m :=
    h'.contMDiff_sectionMapGraph hσc' _ (h.contMDiff_restrictSection V hs) γV
  -- It pulls the restricted form back to `0 - dγ = 0`.
  have hm0 : SmoothForm.mpullback m hmm
      (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal σ) = 0 := by
    rw [h'.mpullback_sectionMapGraph hσc' _ (h.contMDiff_restrictSection V hs),
      h.mpullback_restrictSection V hs, zero_sub, neg_eq_zero, SmoothForm.mextDerivₗ_mpullback]
    refine Subtype.ext (funext fun z ↦ ?_)
    rw [SmoothForm.coe_mpullback_subtype_val_apply]
    exact hγ z z.property
  have hm0' (z : V) (v w : TangentSpace J z) : SmoothBundleForm.eval₂
      (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal σ) (m z)
      (mfderiv J I m z v) (mfderiv J I m z w) = 0 := by
    rw [← SmoothForm.eval₂_mpullback _ hmm, hm0]
    simp
  -- Its extension to `B` by `s`.
  set s' : B → M := Subtype.val.extend (fun b : V ↦ (m b : M)) s
  have hss' : Subtype.val ∘ m = s' ∘ Subtype.val :=
    funext fun b ↦ (Subtype.val_injective.extend_apply _ _ b).symm
  have hs'b (b : B) (hb : b ∈ V) : s' b = (m ⟨b, hb⟩ : M) :=
    Subtype.val_injective.extend_apply _ _ (⟨b, hb⟩ : V)
  refine ⟨s', ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb v w ↦ ?_⟩, fun y hy ↦ ?_⟩
  · have h1 : ContMDiffAt J I ∞ (Subtype.val ∘ m) (⟨b, hb⟩ : V) :=
      (ContMDiffAt.subtypeVal_comp_iff W m _).2 (hmm _)
    rw [hss'] at h1
    exact (contMDiffAt_subtype_iff.1 h1).contMDiffWithinAt
  · rw [hs'b b hb]
    exact congrArg Subtype.val
      (h'.proj_sectionMapGraph hσc' (h.proj_restrictSection V hs) γV ⟨b, hb⟩)
  · have key (u : TangentSpace J b) : mfderiv J I s' b u = mfderiv J I m (⟨b, hb⟩ : V) u :=
      (Manifold.mfderiv_apply_of_subtype_val_comp_eq (x := (⟨b, hb⟩ : V)) hss' u).symm
    rw [key, key, hs'b b hb, ← SmoothTwoForm.eval₂_mpullback_subtype_val]
    exact hm0' ⟨b, hb⟩ v w
  · rw [hs'b y hy]
    exact h.coe_sectionMapGraph_restrictSection hσc V hs γ ⟨y, hy⟩

/-! ### Two local Lagrangian sections differ by a local closed one-form -/

/-- If near a point `b₀` of `V` the restriction of a Lagrangian section `s'` over `V` is the
restriction of a Lagrangian section `s` over `V` moved by the restriction of a one-form `a` on `B`,
then `a` is closed near `b₀`: moving `s` by `a` changes the pullback of `σ` by `-da`. -/
private theorem eventually_mextDerivₗ_eq_zero {V : Opens B} {s s' : B → M}
    (hs : σ.IsLagrangianSectionOn J π V s) (hs' : σ.IsLagrangianSectionOn J π V s')
    (a : SmoothForm J B ℝ 1) {b₀ : B} (hb₀ : b₀ ∈ V)
    (hA : ∀ᶠ z in 𝓝 (⟨b₀, hb₀⟩ : V), (h.restrictPreimage V).sectionMapGraph (hσc.mpullback _ _)
      (h.proj_restrictSection V hs)
      (SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal a) z =
        h.restrictSection V hs' z) :
    ∀ᶠ y in 𝓝 b₀, (mextDerivₗ J 1 a).val y = 0 := by
  set W := V.comap ⟨π, h.contMDiff.continuous⟩
  have h' := h.restrictPreimage V
  have hσc' := hσc.mpullback (Subtype.val : W → M) contMDiff_subtypeVal
  have hsVm := h.contMDiff_restrictSection V hs
  set aV := SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal a
  -- The moved section pulls the restricted form back to `0 - d aV`, the section `s'` to `0`.
  have hform : SmoothForm.mpullback (h'.sectionMapGraph hσc' (h.proj_restrictSection V hs) aV)
      (h'.contMDiff_sectionMapGraph hσc' _ hsVm aV)
      (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal σ) =
        -mextDerivₗ J 1 aV := by
    rw [h'.mpullback_sectionMapGraph hσc' _ hsVm, h.mpullback_restrictSection V hs, zero_sub]
  have hd : ∀ᶠ z in 𝓝 (⟨b₀, hb₀⟩ : V), (mextDerivₗ J 1 aV).val z = 0 := by
    filter_upwards [eventually_eventually_nhds.2 hA] with z hz
    replace hz : h'.sectionMapGraph hσc' (h.proj_restrictSection V hs) aV =ᶠ[𝓝 z]
      h.restrictSection V hs' := hz
    have h1 := congrArg (fun φ : SmoothForm J V ℝ 2 ↦ φ.val z) hform
    rw [SmoothForm.coe_mpullback, hz.mpullback_eq,
      ← SmoothForm.coe_mpullback _ (h.contMDiff_restrictSection V hs'),
      h.mpullback_restrictSection V hs', NegMemClass.coe_neg, Pi.neg_apply] at h1
    exact neg_eq_zero.1 h1.symm
  -- `d aV` is the restriction of `da`.
  rw [nhds_subtype_eq_comap, eventually_comap] at hd
  refine (hd.and (V.isOpen.mem_nhds hb₀)).mono fun y hy ↦ ?_
  obtain ⟨hy1, hyV⟩ := hy
  have h1 := hy1 ⟨y, hyV⟩ rfl
  rwa [SmoothForm.mextDerivₗ_mpullback, SmoothForm.coe_mpullback_subtype_val_apply] at h1

/-- Two Lagrangian sections `s` and `s'` over `V` differ near a point `b₀` of `V` by a smooth
one-form on `B`: near `b₀` the restriction of `s'` to `π⁻¹(V) → V` is the restriction of `s` moved
by the restriction of a one-form `a` on `B`. The section map of `s` lifts `s'` to a local covector
field of `V`, which the cotangent inclusion of `V` and a bump function extend to `B`. -/
private theorem exists_eventually_sectionMapGraph_eq {V : Opens B} {s s' : B → M}
    (hs : σ.IsLagrangianSectionOn J π V s) (hs' : σ.IsLagrangianSectionOn J π V s') {b₀ : B}
    (hb₀ : b₀ ∈ V) :
    ∃ a : SmoothForm J B ℝ 1, ∀ᶠ z in 𝓝 (⟨b₀, hb₀⟩ : V),
      (h.restrictPreimage V).sectionMapGraph (hσc.mpullback _ _) (h.proj_restrictSection V hs)
        (SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal a) z =
          h.restrictSection V hs' z := by
  classical
  set W := V.comap ⟨π, h.contMDiff.continuous⟩
  have h' := h.restrictPreimage V
  have hσc' := hσc.mpullback (Subtype.val : W → M) contMDiff_subtypeVal
  have hsVm := h.contMDiff_restrictSection V hs
  have hs'Vm := h.contMDiff_restrictSection V hs'
  -- Near `b₀`, a smooth local lift `c` in `T*V` of `s'` through the section map of `s`.
  obtain ⟨U', -, hU'o, hb₀U', c, hc, hcU'⟩ := h'.exists_contMDiffOn_sectionMap_eq hσc'
    (h.proj_restrictSection V hs) hsVm isOpen_univ hs'Vm.contMDiffOn
    (fun y _ ↦ h.proj_restrictSection V hs' y) (mem_univ (⟨b₀, hb₀⟩ : V))
  -- The lift, read as a family of covectors of `B`, is smooth on the image `O` of `U'` in `B`.
  set cf : (y : B) → (TangentSpace J y →L[ℝ] ℝ) := fun y ↦
    if hy : y ∈ V then ((c ⟨y, hy⟩).snd : F →L[ℝ] ℝ) else 0
  have hcfz (z : V) : cf z = ((c z).snd : F →L[ℝ] ℝ) := dite_eq_left z.property
  set O : Set B := Subtype.val '' U'
  have hOo : IsOpen O := V.isOpen.isOpenMap_subtypeVal U' hU'o
  have hcf : ContMDiffOn J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) y (cf y)) O := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (CotangentBundle.openInclusion V ∘ c) z :=
      (CotangentBundle.contMDiffAt_openInclusion_iff V c z).2 (hc.contMDiffAt (hU'o.mem_nhds hz))
    refine (contMDiffAt_subtype_iff.1 (h1.congr_of_eventuallyEq ?_)).contMDiffWithinAt
    filter_upwards [hU'o.mem_nhds hz] with z' hz'
    rw [Function.comp_apply]
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · rw [CotangentBundle.proj_openInclusion, (hcU' z' hz').1]
    · rw [hcfz]
      exact ContinuousLinearMap.ext fun v ↦
        (congrArg (c z').snd
          (Manifold.tangentSpaceOpenEquiv_symm_apply (I := J) (c z').proj v).symm).trans
          (CotangentBundle.openInclusion_snd_apply V (c z') v).symm
  -- A smooth one-form `a` on `B` agreeing with the lift near `b₀`.
  obtain ⟨t, ht, -, -⟩ := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
    (V := fun y : B ↦ TangentSpace J y →L[ℝ] ℝ) (s := cf) isCompact_singleton
    (by rw [nhdsSet_singleton]; exact hOo.mem_nhds ⟨⟨b₀, hb₀⟩, hb₀U', rfl⟩) hcf
  rw [nhdsSet_singleton] at ht
  obtain ⟨a, rfl⟩ := SmoothForm.degreeOneEquiv.surjective t
  set aV := SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal a
  refine ⟨a, ?_⟩
  filter_upwards [hU'o.mem_nhds hb₀U', (continuous_subtypeVal.tendsto _).eventually ht]
    with z hz hzt
  have hmk : TotalSpace.mk' (F →L[ℝ] ℝ) z (SmoothForm.degreeOneEquiv aV z) = c z := by
    refine TotalSpace.ext (hcU' z hz).1.symm (heq_of_eq ?_)
    rw [SmoothForm.degreeOneEquiv_mpullback, ContinuousLinearMap.comp_mfderiv_subtype_val, hzt,
      hcfz]
  rw [sectionMapGraph_apply, hmk]
  exact (hcU' z hz).2

/-- **Two local Lagrangian sections differ locally by a closed one-form.** Let `s` and `s'` be
smooth Lagrangian sections of `π` over an open set `V`. Near every point `b₀` of `V`, the section
`s'` is `s` moved by a smooth one-form `a` on `B` which is closed near `b₀`:
`s'(y) = (-a_y) • s(y)`. -/
theorem exists_eventually_fiberAction_eq_of_isLagrangianSectionOn {V : Opens B} {s s' : B → M}
    (hs : σ.IsLagrangianSectionOn J π V s) (hs' : σ.IsLagrangianSectionOn J π V s') {b₀ : B}
    (hb₀ : b₀ ∈ V) :
    ∃ a : SmoothForm J B ℝ 1, (∀ᶠ y in 𝓝 b₀, (mextDerivₗ J 1 a).val y = 0) ∧
      ∀ᶠ y in 𝓝 b₀, ∀ hy : y ∈ V, h.fiberAction hσc y (-SmoothForm.degreeOneEquiv a y)
        ⟨s y, hs.proj_apply y hy⟩ = ⟨s' y, hs'.proj_apply y hy⟩ := by
  obtain ⟨a, hA⟩ := h.exists_eventually_sectionMapGraph_eq hσc hs hs' hb₀
  have hA' := hA
  rw [nhds_subtype_eq_comap, eventually_comap] at hA
  refine ⟨a, h.eventually_mextDerivₗ_eq_zero hσc hs hs' a hb₀ hA', hA.mono fun y hy hyV ↦ ?_⟩
  refine Subtype.ext ((h.coe_sectionMapGraph_restrictSection hσc V hs a ⟨y, hyV⟩).symm.trans ?_)
  exact congrArg Subtype.val (hy ⟨y, hyV⟩ rfl)

/-! ### The difference of two local Lagrangian sections -/

/-- **The difference of two local Lagrangian sections**, a section of the sheaf `Z¹/Λ` of closed
one-forms modulo the period lattice over `V`: at `y ∈ V`, the difference (`fiberDiff`) of `s(y)` and
`s'(y)`, the class of the covectors `ξ` with `s'(y) = (-ξ) • s(y)`. It is a section of `Z¹/Λ`
because near every point `s'` is `s` moved by a closed one-form
(`exists_eventually_fiberAction_eq_of_isLagrangianSectionOn`). -/
def sectionDiff {V : Opens (TopCat.of B)} {s s' : B → M} (hs : σ.IsLagrangianSectionOn J π V s)
    (hs' : σ.IsLagrangianSectionOn J π V s') :
    (closedFormModPresheaf J (h.periodLattice hσc)).obj (op V) :=
  closedFormModPresheaf.mk (fun y ↦ h.fiberDiff hσc ⟨s y, hs.proj_apply y y.property⟩
    ⟨s' y, hs'.proj_apply y y.property⟩) <| mem_closedFormModSections_iff.2 fun b ↦ by
      obtain ⟨a, ha, hsa⟩ :=
        h.exists_eventually_fiberAction_eq_of_isLagrangianSectionOn hσc hs hs' b.property
      exact ⟨a, ha, ((continuous_subtypeVal.tendsto b).eventually hsa).mono fun y hy ↦
        (h.fiberDiff_eq_mk_iff hσc _ _ _).2 (hy y.property)⟩

/-- The difference of two local Lagrangian sections at a point is the difference of their values. -/
@[simp]
theorem sectionDiff_apply {V : Opens (TopCat.of B)} {s s' : B → M}
    (hs : σ.IsLagrangianSectionOn J π V s) (hs' : σ.IsLagrangianSectionOn J π V s')
    (y : (V : Set B)) :
    closedFormModPresheaf.val (h.sectionDiff hσc hs hs') y =
      h.fiberDiff hσc ⟨s y, hs.proj_apply y y.property⟩ ⟨s' y, hs'.proj_apply y y.property⟩ :=
  closedFormModPresheaf.val_mk _ _ y

include h hσc in
/-- **Local Lagrangian sections exist.** Every point of the base has an open neighbourhood over
which `π` has a smooth Lagrangian section. -/
theorem exists_isLagrangianSectionOn (b₀ : B) :
    ∃ V : Opens B, b₀ ∈ V ∧ ∃ s : B → M, σ.IsLagrangianSectionOn J π V s := by
  obtain ⟨V, hV, hb₀, s, hsm, hs, hsL⟩ :=
    exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero h hσc b₀
  exact ⟨⟨V, hV⟩, hb₀, s, hsm, hs, hsL⟩

/-- **Moving a local Lagrangian section by a section of `Z¹/Λ`.** Let `s` be a smooth Lagrangian
section of `π` over `V` and `τ` a section of `Z¹/Λ` over `V`. Near every point `b` of `V`, the
points `s(y)` moved by the action of representatives of the classes `τ_y` form a smooth section
pulling `σ` back to zero at `b`: near `b`, `τ` is the class of a closed one-form `γ`, and the points
are `s` moved by `-γ`. -/
private theorem exists_eventually_fiberAction_out_eq {V : Opens (TopCat.of B)} {s : B → M}
    (hs : σ.IsLagrangianSectionOn J π V s)
    (τ : (closedFormModPresheaf J (h.periodLattice hσc)).obj (op V)) {b : B} (hb : b ∈ V) :
    ∃ s'' : B → M, ContMDiffAt J I ∞ s'' b ∧ (∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s'' b) (mfderiv J I s'' b v) (mfderiv J I s'' b w) = 0) ∧
      ∀ᶠ y in 𝓝 b, ∀ hy : y ∈ V, (h.fiberAction hσc y (closedFormModPresheaf.val τ ⟨y, hy⟩).out
        ⟨s y, hs.proj_apply y hy⟩ : M) = s'' y := by
  obtain ⟨γ, hγ, hτγ⟩ := closedFormModPresheaf.exists_eventually_val_eq τ ⟨b, hb⟩
  rw [nhds_subtype, eventually_comap] at hτγ
  obtain ⟨O, hO, hOo, hbO⟩ := eventually_nhds_iff.1 ((hγ.and hτγ).and (V.isOpen.mem_nhds hb))
  obtain ⟨s'', hs'', hs''γ⟩ := h.exists_isLagrangianSectionOn_fiberAction_eq hσc
    (V := ⟨O, hOo⟩) (hs.mono fun y hy ↦ (hO y hy).2) (-γ) fun y hy ↦ by
      rw [map_neg, NegMemClass.coe_neg, Pi.neg_apply, (hO y hy).1.1, neg_zero]
  refine ⟨s'', hs''.contMDiffOn.contMDiffAt (hOo.mem_nhds hbO), hs''.eval₂_eq_zero b hbO,
    Filter.mem_of_superset (hOo.mem_nhds hbO) fun y hy hyV ↦ ?_⟩
  have hs''y := hs''γ y hy
  rw [map_neg, ContMDiffSection.coe_neg, Pi.neg_apply, neg_neg] at hs''y
  rw [hs''y]
  -- The representative of `τ_y` and `γ_y` have the same class.
  have hcl : (QuotientAddGroup.mk (closedFormModPresheaf.val τ ⟨y, hyV⟩).out :
      (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc y) = QuotientAddGroup.mk (SmoothForm.degreeOneEquiv γ y) :=
    (QuotientAddGroup.out_eq' _).trans ((hO y hy).1.2 ⟨y, hyV⟩ rfl)
  refine congrArg Subtype.val (h.fiberAction_eq_fiberAction_of_fiberDiff_eq hσc ?_)
  rw [fiberDiff_self, hcl]
  -- Both classes are the class of `γ_y`, read in `T*_y B = F →L[ℝ] ℝ`.
  exact (sub_self _).symm

/-! ### The torsor cocycle -/

section Cochain

variable {ι : Type*} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hs : ∀ i, σ.IsLagrangianSectionOn J π (U i) (s i))

/-- **The torsor cochain** of smooth Lagrangian sections `s i` of `π` over the members `U i` of a
family of opens: on `U i ∩ U j`, the difference (`sectionDiff`) of `s i` and `s j`, a section of
`Z¹/Λ`. Writing `s + ξ = (-ξ) • s` as for the section map, it is the cochain `t` with
`s_j = s_i + t_ij`. -/
def torsorCochain (i j : ι) :
    (closedFormModPresheaf J (h.periodLattice hσc)).obj (op (U i ⊓ U j)) :=
  h.sectionDiff hσc ((hs i).mono fun _ hy ↦ hy.1) ((hs j).mono fun _ hy ↦ hy.2)

/-- The torsor cochain at a point of `U i ∩ U j` is the difference of the values of `s i` and
`s j` there. -/
@[simp]
theorem torsorCochain_apply (i j : ι) (y : ((U i ⊓ U j : Opens (TopCat.of B)) : Set B)) :
    closedFormModPresheaf.val (h.torsorCochain hσc hs i j) y =
      h.fiberDiff hσc ⟨s i y, (hs i).proj_apply y y.property.1⟩
        ⟨s j y, (hs j).proj_apply y y.property.2⟩ :=
  h.sectionDiff_apply hσc _ _ y

/-- **The torsor cochain is a Čech one-cocycle**: on `U i ∩ U j ∩ U k`, the differences satisfy
`t_jk - t_ik + t_ij = 0`, since differences of points of a fibre add up. -/
theorem torsorCochain_mem_cocycles₁ :
    h.torsorCochain hσc hs ∈
      Topology.CechOne.cocycles₁ (closedFormModPresheaf J (h.periodLattice hσc)) U := by
  rw [Topology.CechOne.mem_cocycles₁_iff]
  intro i j k
  refine closedFormModPresheaf.ext fun y ↦ ?_
  have hy := y.property
  simp only [closedFormModPresheaf_add_apply J (h.periodLattice hσc),
    closedFormModPresheaf_sub_apply J (h.periodLattice hσc),
    closedFormModPresheaf_map_apply J (h.periodLattice hσc), torsorCochain_apply,
    closedFormModPresheaf_zero_apply J (h.periodLattice hσc)]
  -- The differences live in `(F →L[ℝ] ℝ) ⧸ Λ_y`, the model of `T*_y B ⧸ Λ_y`.
  exact h.fiberDiff_sub_fiberDiff_add_fiberDiff hσc ⟨s i y, (hs i).proj_apply y hy.1.1⟩
    ⟨s j y, (hs j).proj_apply y hy.1.2⟩ ⟨s k y, (hs k).proj_apply y hy.2⟩

/-- **The torsor cocycle** of smooth Lagrangian sections `s i` of `π` over the members `U i` of a
family of opens. On an open cover of `B`, its class in degree one Čech cohomology with values in
`Z¹/Λ` is Duistermaat's Lagrangian class of `π`. -/
def torsorCocycle : Topology.CechOne.cocycles₁ (closedFormModPresheaf J (h.periodLattice hσc)) U :=
  ⟨h.torsorCochain hσc hs, h.torsorCochain_mem_cocycles₁ hσc hs⟩

@[simp]
theorem coe_torsorCocycle :
    (h.torsorCocycle hσc hs : ∀ i j,
      (closedFormModPresheaf J (h.periodLattice hσc)).obj (op (U i ⊓ U j))) =
      h.torsorCochain hσc hs :=
  (rfl)

/-- The torsor cochain of one section on every member of the family is zero. -/
@[simp]
theorem torsorCochain_const {s₀ : B → M} (hs₀ : ∀ i, σ.IsLagrangianSectionOn J π (U i) s₀) :
    h.torsorCochain hσc hs₀ = 0 := by
  funext i j
  refine closedFormModPresheaf.ext fun y ↦ ?_
  rw [torsorCochain_apply, Pi.zero_apply, Pi.zero_apply,
    closedFormModPresheaf_zero_apply J (h.periodLattice hσc)]
  -- The difference lives in `(F →L[ℝ] ℝ) ⧸ Λ_y`, the model of `T*_y B ⧸ Λ_y`.
  exact h.fiberDiff_self hσc _

/-- **Changing the local Lagrangian sections changes the torsor cochain by a coboundary.** For
second smooth Lagrangian sections `s' i` over the same `U i`, the difference of the two torsor
cochains is the coboundary of the differences of `s i` and `s' i` over the `U i`. -/
theorem d₀₁_sectionDiff_eq_torsorCochain_sub {s' : ι → B → M}
    (hs' : ∀ i, σ.IsLagrangianSectionOn J π (U i) (s' i)) :
    Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U
        (fun i ↦ h.sectionDiff hσc (hs i) (hs' i)) =
      h.torsorCochain hσc hs' - h.torsorCochain hσc hs := by
  funext i j
  refine closedFormModPresheaf.ext fun y ↦ ?_
  have hy := y.property
  rw [closedFormModPresheaf_d₀₁_apply J (h.periodLattice hσc), Pi.sub_apply, Pi.sub_apply,
    closedFormModPresheaf_sub_apply J (h.periodLattice hσc), sectionDiff_apply, sectionDiff_apply,
    torsorCochain_apply, torsorCochain_apply]
  -- The differences live in `(F →L[ℝ] ℝ) ⧸ Λ_y`, the model of `T*_y B ⧸ Λ_y`.
  exact h.fiberDiff_sub_fiberDiff hσc ⟨s i y, (hs i).proj_apply y hy.1⟩
    ⟨s' i y, (hs' i).proj_apply y hy.1⟩ ⟨s j y, (hs j).proj_apply y hy.2⟩
    ⟨s' j y, (hs' j).proj_apply y hy.2⟩

/-- **A global Lagrangian section makes the torsor cochain a coboundary**: of the differences of
the global section and the `s i` over the `U i`. -/
theorem exists_d₀₁_eq_torsorCochain_of_isLagrangianMap {s' : B → M}
    (hs'm : ContMDiff J I ∞ s') (hs' : ∀ b, π (s' b) = b) (hL : hσ.IsLagrangianMap J s') :
    ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
      h.torsorCochain hσc hs := by
  have h0 := (h.isLagrangianMap_iff_mpullback_eq_zero hs' hs'm).1 hL
  have hs'L : σ.IsLagrangianSectionOn J π univ s' :=
    ⟨hs'm.contMDiffOn, fun b _ ↦ hs' b, fun b _ v w ↦ by
      rw [← SmoothForm.eval₂_mpullback _ hs'm, h0]
      simp⟩
  have hs'U (i : ι) : σ.IsLagrangianSectionOn J π (U i) s' := hs'L.mono (subset_univ _)
  exact ⟨_, (h.d₀₁_sectionDiff_eq_torsorCochain_sub hσc hs'U hs).trans
    (by rw [h.torsorCochain_const hσc hs'U, sub_zero])⟩

/-- **A coboundary gives a global Lagrangian section.** If the torsor cochain of smooth Lagrangian
sections `s i` over an open cover `(U i)` of `B` is the coboundary of sections `β i` of `Z¹/Λ`, the
sections `s i - β i` over the `U i` glue to a smooth Lagrangian section of `π`. -/
theorem exists_isLagrangianMap_of_d₀₁_eq_torsorCochain (hU : ∀ b, ∃ i, b ∈ U i)
    {β : ∀ i, (closedFormModPresheaf J (h.periodLattice hσc)).obj (op (U i))}
    (hβ : Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
      h.torsorCochain hσc hs) :
    ∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s' := by
  choose idx hidx using hU
  -- Representatives of the classes `β_i(y)`.
  let r (i : ι) (y : B) (hy : y ∈ U i) : F →L[ℝ] ℝ :=
    (closedFormModPresheaf.val (β i) ⟨y, hy⟩).out
  have hr (i : ι) (y : B) (hy : y ∈ U i) :
      (QuotientAddGroup.mk (r i y hy) : (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc y) =
        closedFormModPresheaf.val (β i) ⟨y, hy⟩ :=
    QuotientAddGroup.out_eq' _
  -- The point `s i - β i` over `y`: `s_i(y)` moved by the action of `r_i(y)`.
  let g (i : ι) (y : B) (hy : y ∈ U i) : π ⁻¹' {y} :=
    h.fiberAction hσc y (r i y hy) ⟨s i y, (hs i).proj_apply y hy⟩
  -- These points do not depend on the index, since `β_k - β_i` is the difference of `s_i` and
  -- `s_k`.
  have hg (i k : ι) (y : B) (hi : y ∈ U i) (hk : y ∈ U k) : g i y hi = g k y hk := by
    have hik := congrArg (fun c ↦ closedFormModPresheaf.val (c i k)
      (⟨y, ⟨hi, hk⟩⟩ : ((U i ⊓ U k : Opens (TopCat.of B)) : Set B))) hβ
    simp only [closedFormModPresheaf_d₀₁_apply J (h.periodLattice hσc), torsorCochain_apply] at hik
    refine h.fiberAction_eq_fiberAction_of_fiberDiff_eq hσc ?_
    rw [hr, hr]
    -- `hik` is the same equation, with the classes read in `T*_y B ⧸ Λ_y`, whose model is
    -- `(F →L[ℝ] ℝ) ⧸ Λ_y`.
    exact hik.symm
  set s' : B → M := fun y ↦ g (idx y) y (hidx y)
  have hs' (b : B) : π (s' b) = b := (g (idx b) b (hidx b)).property
  -- Near each point `b`, `s'` is `s (idx b)` moved by `β (idx b)`, a local Lagrangian section.
  have hloc (b : B) : ∃ s'' : B → M, s' =ᶠ[𝓝 b] s'' ∧ ContMDiffAt J I ∞ s'' b ∧
      ∀ v w : TangentSpace J b,
        SmoothBundleForm.eval₂ σ (s'' b) (mfderiv J I s'' b v) (mfderiv J I s'' b w) = 0 := by
    obtain ⟨s'', hs''m, hs''L, hs''eq⟩ :=
      h.exists_eventually_fiberAction_out_eq hσc (hs (idx b)) (β (idx b)) (hidx b)
    refine ⟨s'', (hs''eq.and ((U (idx b)).isOpen.mem_nhds (hidx b))).mono fun y hy ↦ ?_,
      hs''m, hs''L⟩
    exact (congrArg Subtype.val (hg (idx y) (idx b) y (hidx y) hy.2)).trans (hy.1 hy.2)
  choose s'' hs''eq hs''m hs''L using hloc
  have hs'm : ContMDiff J I ∞ s' := fun b ↦ (hs''m b).congr_of_eventuallyEq (hs''eq b)
  refine ⟨s', hs'm, hs', (h.isLagrangianMap_iff_mpullback_eq_zero hs' hs'm).2 ?_⟩
  refine SmoothBundleForm.ext_eval₂ fun b v w ↦ ?_
  have hd (u : TangentSpace J b) : mfderiv J I s' b u = mfderiv J I (s'' b) b u := by
    rw [(hs''eq b).mfderiv_eq]
    -- `EventuallyEq.mfderiv_eq` composes with `tangentSpaceCast`, the identification of the
    -- tangent spaces at `s' b` and `s'' b`, which is the identity map.
    rfl
  rw [SmoothForm.eval₂_mpullback, hd, hd, (hs''eq b).self_of_nhds, hs''L b v w]
  simp

/-- **The torsor cocycle is the obstruction to a Lagrangian section.** For smooth Lagrangian
sections `s i` of `π` over an open cover `(U i)` of `B`, `π` has a smooth global Lagrangian section
exactly when the torsor cochain is a coboundary in `Z¹/Λ`. -/
theorem exists_isLagrangianMap_iff_exists_d₀₁_eq_torsorCochain (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
        h.torsorCochain hσc hs :=
  ⟨fun ⟨_, hs'm, hs', hL⟩ ↦ h.exists_d₀₁_eq_torsorCochain_of_isLagrangianMap hσc hs hs'm hs' hL,
    fun ⟨_, hβ⟩ ↦ h.exists_isLagrangianMap_of_d₀₁_eq_torsorCochain hσc hs hU hβ⟩

/-! ### Comparison with the primitive cocycle of a global section -/

section Primitive

variable {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b) (hs₀m : ContMDiff J I ∞ s₀)

include hs₀m in
/-- **Moving a smooth section by a local primitive of its pullback gives a local Lagrangian
section.** If `dα = s₀^* σ` on `V`, then `s₀` moved by `α` is a smooth Lagrangian section of `π`
over `V`. -/
theorem isLagrangianSectionOn_sectionMapGraph {V : Set B} {α : SmoothForm J B ℝ 1}
    (hα : ∀ y ∈ V, (mextDerivₗ J 1 α).val y = (SmoothForm.mpullback s₀ hs₀m σ).val y) :
    σ.IsLagrangianSectionOn J π V (h.sectionMapGraph hσc hs₀ α) := by
  refine ⟨(h.contMDiff_sectionMapGraph hσc hs₀ hs₀m α).contMDiffOn,
    fun b _ ↦ h.proj_sectionMapGraph hσc hs₀ α b, fun b hb v w ↦ ?_⟩
  rw [← SmoothForm.eval₂_mpullback _ (h.contMDiff_sectionMapGraph hσc hs₀ hs₀m α),
    h.mpullback_sectionMapGraph hσc hs₀ hs₀m, SmoothBundleForm.eval₂_sub,
    SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, hα b hb, sub_self]

/-- **The torsor cochain of a global section moved by local primitives is the primitive cochain.**
Let `s₀` be a smooth section of `π` and `α i` smooth one-forms with `dα i = s₀^* σ` on `U i`. The
torsor cochain of the local Lagrangian sections `s₀` moved by `α i` is the primitive cochain
`[α j - α i]` of `s₀^* σ`. -/
theorem torsorCochain_sectionMapGraph {ι : Type*} {U : ι → Opens (TopCat.of B)}
    {α : ι → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s₀ hs₀m σ).val y) :
    h.torsorCochain hσc (fun i ↦ h.isLagrangianSectionOn_sectionMapGraph hσc hs₀ hs₀m (hα i)) =
      primitiveCochain (h.periodLattice hσc) U α _ hα := by
  funext i j
  refine closedFormModPresheaf.ext fun y ↦ ?_
  rw [torsorCochain_apply, primitiveCochain_apply (h.periodLattice hσc) hα i j y]
  refine (h.fiberDiff_eq_mk_iff hσc _ _ _).2 (Subtype.ext ?_)
  simp only [sectionMapGraph_apply]
  -- `α j = (α j - α i) + α i` at `y`, and the section map is equivariant.
  have e : SmoothForm.degreeOneEquiv (α j - α i) y + SmoothForm.degreeOneEquiv (α i) y =
      SmoothForm.degreeOneEquiv (α j) y := by
    rw [SmoothForm.degreeOneEquiv_sub_apply, sub_add_cancel]
  exact (h.sectionMap_mk_add hσc hs₀ y _ _).symm.trans
    (congrArg (fun ξ ↦ h.sectionMap hσc hs₀ (TotalSpace.mk' (F →L[ℝ] ℝ) (y : B) ξ)) e)

end Primitive

end Cochain

/-! ### The Lagrangian class -/

section Cohomology

variable {ι : Type u} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hs : ∀ i, σ.IsLagrangianSectionOn J π (U i) (s i))

/-- **The torsor class does not depend on the local Lagrangian sections.** The torsor cocycles of
two families of smooth Lagrangian sections over the same family of opens have the same class in
degree one Čech cohomology with values in `Z¹/Λ`. -/
theorem toHomology_torsorCocycle_eq {s' : ι → B → M}
    (hs' : ∀ i, σ.IsLagrangianSectionOn J π (U i) (s' i)) :
    Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (h.torsorCocycle hσc hs) =
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (h.torsorCocycle hσc hs') := by
  rw [Topology.CechOne.toHomology_eq_iff]
  exact ⟨_, h.d₀₁_sectionDiff_eq_torsorCochain_sub hσc hs' hs⟩

/-- **The Lagrangian class vanishes exactly when there is a Lagrangian section.** For smooth
Lagrangian sections `s i` of `π` over an open cover `(U i)` of `B`, the class of the torsor cocycle
in degree one Čech cohomology with values in `Z¹/Λ` is zero if and only if `π` has a smooth global
Lagrangian section. -/
theorem exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (h.torsorCocycle hσc hs) = 0 := by
  rw [Topology.CechOne.toHomology_eq_zero_iff]
  exact h.exists_isLagrangianMap_iff_exists_d₀₁_eq_torsorCochain hσc hs hU

/-- **The Lagrangian class vanishes exactly when the fibration is its model `T*B/Λ`.** For smooth
Lagrangian sections `s i` of `π` over an open cover `(U i)` of `B`, the class of the torsor cocycle
vanishes if and only if there is a diffeomorphism `T*B/Λ ≃ M` over `B` from the period torus bundle
pulling `σ` back to the symplectic form of `T*B/Λ`. No global section of `π` is assumed. -/
theorem exists_periodTorusBundle_iff_toHomology_torsorCocycle_eq_zero (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = CotangentBundle.TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            CotangentBundle.TorusBundle.symplecticForm _
              (h.isClosedLatticeFamily_periodLatticeFamily hσc)) ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (h.torsorCocycle hσc hs) = 0 := by
  rw [← h.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero hσc hs hU,
    ← h.exists_lagrangian_section_iff_periodTorusBundle hσc]
  -- For a smooth section, being Lagrangian is the vanishing of the pullback of `σ`.
  exact exists_congr fun _ ↦ ⟨fun ⟨hs'm, hs', hL⟩ ↦
      ⟨hs'm, hs', (h.isLagrangianMap_iff_mpullback_eq_zero hs' hs'm).2 hL⟩,
    fun ⟨hs'm, hs', hL⟩ ↦ ⟨hs'm, hs', (h.isLagrangianMap_iff_mpullback_eq_zero hs' hs'm).1 hL⟩⟩

/-- **The torsor class is the Lagrangian class of a global section.** If `π` has a smooth section
`s₀` and `α i` are smooth one-forms with `dα i = s₀^* σ` on `U i`, the class of the torsor cocycle
of any smooth Lagrangian sections over the `U i` is the class of the primitive cocycle
`[α j - α i]` of `s₀^* σ`. -/
theorem toHomology_torsorCocycle_eq_toHomology_primitiveCocycle {s₀ : B → M}
    (hs₀ : ∀ b, π (s₀ b) = b) (hs₀m : ContMDiff J I ∞ s₀) {α : ι → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s₀ hs₀m σ).val y) :
    Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (h.torsorCocycle hσc hs) =
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (primitiveCocycle (h.periodLattice hσc) hα) := by
  rw [h.toHomology_torsorCocycle_eq hσc hs
    (fun i ↦ h.isLagrangianSectionOn_sectionMapGraph hσc hs₀ hs₀m (hα i))]
  exact congrArg _ (Subtype.ext ((h.coe_torsorCocycle hσc _).trans
    ((h.torsorCochain_sectionMapGraph hσc hs₀ hs₀m hα).trans
      (coe_primitiveCocycle (h.periodLattice hσc) hα).symm)))

end Cohomology

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
