/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Family

/-!
# Horizontally constant extensions of holonomy-invariant functions

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` over a preconnected base.
Assume the model space of `G` is complete. Fix a point `x₀` of the total space over `b₀`.
Every point `y` of `P` is a right translate
`y = z · k` of the parallel transport `z` of `x₀` along a smooth path from `b₀` to the base point
of `y` (`TauCeti.PrincipalBundle.IsConnectionForm.exists_op_smul_horizontalLift_eq`). Two paths give
transports differing by the holonomy of the loop that runs out along the first and back along the
second (`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_curveConcat_smul`),
a loop which does not depend on the connection. So the two paths give elements `k` and `h k` with
`h` a based holonomy of `A` at `x₀` (`TauCeti.PrincipalBundle.holonomySet`), and a map `c : G → F`
to any type with `c (h k) = c k` for every such `h` defines a map on the total space,

`s(z · k) = c k`,

the **horizontal extension** of `c` (`TauCeti.PrincipalBundle.horizontalExtension`). It does not
depend on the path (`TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_eq`), takes the
value `c k` at `x₀ · k`
(`TauCeti.PrincipalBundle.horizontalExtension_op_smul_self`), and is invariant
under parallel transport along every `C²` path
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_horizontalLift`). If `c` is
equivariant for a right action `φ` of `G` on `F`, `c (k h) = φ h (c k)`, then so is `s`:
`s(y · h) = φ h (s y)` (`TauCeti.PrincipalBundle.horizontalExtension_op_smul`).

Over an interior point of a Banach base, `s` is `C^n` if `c` is `C^n` at the corresponding
group coordinate (`TauCeti.PrincipalBundle.IsConnectionForm.contMDiffAt_horizontalExtension`).
Over a Banach base without boundary, `s` is `C^n` whenever `c` is, for every `n ≤ ∞`
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiff_horizontalExtension`); it need not be analytic
when `c` is, since the connection need not be. Near any point `y₀`,
transporting `y₀` along smooth paths gives a local section `σ`, smooth at the base point of `y₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiffAt_section_eq_horizontalLift`), and
writing `y = σ(π y) · h(y)` with `h` smooth gives `s(y) = c(k₀ h(y))` for `y₀ = z₀ · k₀`.

Over an interior point of the base, every horizontal vector is the velocity of a horizontal
lift. Since `s` is constant along these lifts, its derivative annihilates horizontal vectors
wherever `s` is differentiable. At points of nondifferentiability, `mfderiv` defaults to zero
(`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_horizontalExtension_apply_eq_zero`).

**Equivariant maps.** Let `G` act on the left on `F`. A differentiable map `u : P → F` with
`u(x₀ · g) = g⁻¹ • u(x₀)` whose derivative vanishes on horizontal vectors has a value at `x₀` fixed
by every based holonomy (`TauCeti.PrincipalBundle.smul_apply_eq_of_mem_holonomySet`). Conversely,
over a finite-dimensional base without boundary, for a smooth action and `v` fixed by the based
holonomies at `x₀`, the choice `c k = k⁻¹ • v` gives a smooth equivariant map with value `v` at `x₀`
whose derivative vanishes on horizontal vectors
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiff_apply_eq_of_forall_smul_eq`), and it is
the only one (`TauCeti.PrincipalBundle.IsConnectionForm.eq_of_apply_eq_of_mfderiv_apply_eq_zero`).
For a linear representation `F` these maps are the parallel sections of `P ×_G F` (in
`TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Parallel`).

## Main definitions

* `TauCeti.PrincipalBundle.horizontalExtension A x₀ c`: the map `z · k ↦ c k` on the total space,
  for `z` a parallel transport of `x₀`.

## Main results

For a smooth fibre bundle over a preconnected base, let `A` be any smooth one-form on the
total space with values in the group model. The coordinate formula
`TauCeti.PrincipalBundle.horizontalExtension_def` uses the same ratio for every coefficient
function `c` and needs no action on the fibres.

For a principal bundle we also have the following, still without assuming that `A` is a
connection form or that the group model is complete.

* `TauCeti.PrincipalBundle.horizontalExtension_op_smul_eq_apply_mul`: one coordinate
  `k = horizontalExtension A x₀ id y` gives `s(y · h) = c(k h)` for every `c` and `h`.
* `TauCeti.PrincipalBundle.horizontalExtension_op_smul`: equivariance for any equivariant `c`.
* `TauCeti.PrincipalBundle.horizontalExtension_op_smul_self`: `s(x₀ · k) = c k`
  if `c` is invariant under left multiplication by the based holonomies of `A` at `x₀`.

For the remaining results suppose that `A` is a connection form and the group model is complete.
Assume `c` is invariant under left multiplication by the based holonomies of `A` at `x₀`.

* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_eq`: the value at `y = z · k` is
  `c k` for the transport `z` of `x₀` along any `C²` path.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_horizontalLift`: the horizontal
  extension is invariant under parallel transport along `C²` paths.
* `TauCeti.PrincipalBundle.IsConnectionForm.contMDiffAt_horizontalExtension`: over an interior
  point of a Banach base, regularity at the corresponding group coordinate suffices.
* `TauCeti.PrincipalBundle.IsConnectionForm.contMDiff_horizontalExtension`: over a
  Banach base without boundary, the extension is `C^n` if `c` is, for `n ≤ ∞`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_horizontalExtension_apply_eq_zero`: over
  interior points of the base, the derivative annihilates horizontal vectors wherever the
  extension is differentiable. At points of nondifferentiability, `mfderiv` defaults to zero.

For a left action of `G` on `F`:

* `TauCeti.PrincipalBundle.smul_apply_eq_of_mem_holonomySet`,
  `TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiff_apply_eq_of_forall_smul_eq`: the values
  at `x₀` of the equivariant maps constant along horizontal vectors are the points fixed by the
  based holonomies.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §§3, 4 and 7 (parallel displacement, the holonomy group and the holonomy bundle).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

variable {B G F : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [PreconnectedSpace B]

variable (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) in
/-- The **horizontal extension** of `c : G → F` from `x₀` evaluates `c` on the ratio `fc(z)⁻¹ fc(y)`
of fibre coordinates in the chart at the base point of `y`. For a connection form on a principal
bundle with complete group model this ratio is the unique `k` with `y = z · k`. Here `z` is the
lift endpoint from `x₀` over `[0, 1]` along a chosen smooth path, resting outside `[0, 1]`, from
the base point of `x₀` to that of `y`. If `c` is invariant under left multiplication by the based
holonomies of this connection at `x₀`, the value is independent of the choice of such a path
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_eq`). -/
def horizontalExtension (x₀ : ManifoldTotalSpace G P) (c : G → F) (y : ManifoldTotalSpace G P) :
    F :=
  let γ := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P x₀) (proj G P y)).choose
  let fc := ManifoldTotalSpace.fiberCoord G P (proj G P y)
  c ((fc (horizontalLift A γ 0 x₀ 1))⁻¹ * fc y)

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {x₀ : ManifoldTotalSpace G P}
  {c : G → F}

variable (A x₀ c) in
/-- **The coordinate formula for horizontal extension.** The chosen smooth path and the
ratio of fibre coordinates are independent of the coefficient function `c`. -/
theorem horizontalExtension_def (y : ManifoldTotalSpace G P) :
    horizontalExtension A x₀ c y =
      let γ := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P x₀) (proj G P y)).choose
      let fc := ManifoldTotalSpace.fiberCoord G P (proj G P y)
      c ((fc (horizontalLift A γ 0 x₀ 1))⁻¹ * fc y) := by
  rw [horizontalExtension]

/-- The chosen path from the base point of `x₀` to that of `y`, its rests and its transport. -/
private theorem horizontalExtension_spec (y : ManifoldTotalSpace G P) :
    ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧ (∀ t ≤ 0, γ t = proj G P x₀) ∧
      (∀ t, 1 ≤ t → γ t = proj G P y) ∧ ∃ k : G,
        k = (ManifoldTotalSpace.fiberCoord G P (proj G P y) (horizontalLift A γ 0 x₀ 1))⁻¹ *
          ManifoldTotalSpace.fiberCoord G P (proj G P y) y ∧
        horizontalExtension A x₀ c y = c k :=
  have h := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P x₀) (proj G P y)).choose_spec
  ⟨_, h.1, h.2.1, h.2.2, _, rfl, horizontalExtension_def A x₀ c y⟩

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

variable (A x₀ c) in
/-- Along the right translates of `y` the horizontal extension of `c` takes the values
`s(y · h) = c(k h)`, where `k` is the horizontal extension of the identity evaluated at `y`. -/
theorem horizontalExtension_op_smul_eq_apply_mul (y : ManifoldTotalSpace G P) (h : G) :
    horizontalExtension A x₀ c (op h • y) = c (horizontalExtension A x₀ id y * h) := by
  have hy := mem_baseSet_trivializationAt G P (proj G P y)
  simp only [horizontalExtension_def, ManifoldTotalSpace.proj_smul,
    fiberCoord_op_smul (x := y) hy, id_eq, mul_assoc]

/-- **Equivariance of the horizontal extension**: if `c (k h) = φ h (c k)` for all `k` and `h`,
then the horizontal extension `s` of `c` satisfies `s(y · h) = φ h (s y)`. -/
theorem horizontalExtension_op_smul (φ : G → F → F) (hφ : ∀ k h, c (k * h) = φ h (c k))
    (y : ManifoldTotalSpace G P) (h : G) :
    horizontalExtension A x₀ c (op h • y) = φ h (horizontalExtension A x₀ c y) := by
  rw [horizontalExtension_op_smul_eq_apply_mul, hφ]
  simp only [horizontalExtension_def, id_eq]

/-- For `c` invariant under left multiplication by the based holonomies at `x₀`, its
horizontal extension satisfies `s(x₀ · k) = c k`. -/
theorem horizontalExtension_op_smul_self (hc : ∀ h ∈ holonomySet A x₀, ∀ k, c (h * k) = c k)
    (k : G) : horizontalExtension A x₀ c (op k • x₀) = c k := by
  obtain ⟨γ, hγ, h₀, h₁, j, hj, he⟩ :=
    horizontalExtension_spec (A := A) (x₀ := x₀) (c := c) (op k • x₀)
  have hloop : γ 1 = γ 0 := by rw [h₁ 1 le_rfl, ManifoldTotalSpace.proj_smul, h₀ 0 le_rfl]
  have hmem : holonomy A γ 0 1 x₀ ∈ holonomySet A x₀ :=
    mem_holonomySet.2 ⟨γ, 0, 1, hγ.of_le (by norm_cast), h₀ 0 le_rfl, hloop, rfl⟩
  have hkj : holonomy A γ 0 1 x₀ * j = k := by
    have hx := mem_baseSet_trivializationAt G P (proj G P x₀)
    simp only [hj, ManifoldTotalSpace.proj_smul, horizontalLift_eq_op_holonomy_smul hloop,
      fiberCoord_op_smul (x := x₀) hx]
    group
  rw [he, ← hc _ hmem j, hkj]

/-- The horizontal extension of a holonomy-invariant `c` at `x₀` is `c 1`. -/
theorem horizontalExtension_self (hc : ∀ h ∈ holonomySet A x₀, ∀ k, c (h * k) = c k) :
    horizontalExtension A x₀ c x₀ = c 1 := by
  simpa only [op_one, one_smul] using horizontalExtension_op_smul_self hc 1

namespace IsConnectionForm

variable [CompleteSpace EG]

/-- The value of the horizontal extension at `y` is `c k` for an element `k` with `y = z · k`, for
the transport `z` of `x₀` along a chosen path. -/
private theorem exists_horizontalExtension_eq (hA : IsConnectionForm A)
    (y : ManifoldTotalSpace G P) :
    ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB 2 γ ∧ (∀ t ≤ 0, γ t = proj G P x₀) ∧
      (∀ t, 1 ≤ t → γ t = proj G P y) ∧ ∃ k : G, op k • horizontalLift A γ 0 x₀ 1 = y ∧
        horizontalExtension A x₀ c y = c k := by
  obtain ⟨γ, hγ, h₀, h₁, k, hkdef, hdef⟩ :=
    horizontalExtension_spec (A := A) (x₀ := x₀) (c := c) y
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_cast)
  have hz : proj G P (horizontalLift A γ 0 x₀ 1) = proj G P y := by
    rw [hA.proj_horizontalLift hγ2 (h₀ 0 le_rfl).symm, h₁ 1 le_rfl]
  refine ⟨γ, hγ2, h₀, h₁, k, ?_, hdef⟩
  rw [hkdef]
  exact op_inv_fiberCoord_mul_fiberCoord_smul hz
    (by rw [hz]; exact mem_baseSet_trivializationAt G P _)

/-- For `c` invariant under left multiplication by the based holonomies of the connection at `x₀`,
its horizontal extension is independent of the `C²` path resting at its endpoints. -/
private theorem horizontalExtension_eq_of_rest (hA : IsConnectionForm A)
    (hc : ∀ h ∈ holonomySet A x₀, ∀ k, c (h * k) = c k)
    {y : ManifoldTotalSpace G P} {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (h₀ : ∀ t ≤ 0, γ t = proj G P x₀) (h₁ : ∀ t, 1 ≤ t → γ t = proj G P y) {k : G}
    (hk : op k • horizontalLift A γ 0 x₀ 1 = y) :
    horizontalExtension A x₀ c y = c k := by
  obtain ⟨γ', hγ', h'₀, h'₁, k', hk', hdef⟩ :=
    exists_horizontalExtension_eq hA (x₀ := x₀) (c := c) y
  -- The transports along `γ` and `γ'` differ by the holonomy of the loop out along `γ` and back
  -- along `γ'`.
  set δ := curveConcat γ fun t ↦ γ' (1 - t)
  set hol := holonomy A δ 0 1 x₀
  have hhol : k' = hol * k := by
    rw [← op_smul_eq_op_smul_iff (x := horizontalLift A γ' 0 x₀ 1), hk', op_mul, mul_smul,
      ← hA.horizontalLift_eq_op_holonomy_curveConcat_smul hγ hγ' (h₀ 0 le_rfl) h₁ (h'₀ 0 le_rfl)
        h'₁, hk]
  rw [hdef, hhol]
  exact hc hol (mem_holonomySet.2 ⟨δ, 0, 1, hγ.curveConcat_reverse hγ' h₁ h'₁,
    by simp only [δ, curveConcat_zero, h₀ 0 le_rfl],
    by simp only [δ, curveConcat_one, curveConcat_zero, sub_self, h₀ 0 le_rfl, h'₀ 0 le_rfl],
    rfl⟩) k

variable (hA : IsConnectionForm A) (hc : ∀ h ∈ holonomySet A x₀, ∀ k, c (h * k) = c k)

include hA hc

/-- For `c` invariant under left multiplication by the based holonomies of the connection at `x₀`,
its horizontal extension is invariant under transport along a `C²` path resting at its endpoints. -/
private theorem horizontalExtension_horizontalLift_of_rest {y : ManifoldTotalSpace G P}
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hγ₀ : ∀ t ≤ 0, γ t = proj G P y) {b : B}
    (hγ₁ : ∀ t, 1 ≤ t → γ t = b) :
    horizontalExtension A x₀ c (horizontalLift A γ 0 y 1) = horizontalExtension A x₀ c y := by
  obtain ⟨γ', hγ', h₀, h₁, k, hk, hy⟩ := exists_horizontalExtension_eq hA (c := c) y
  obtain ⟨hc₀, hc₁, hlift⟩ :=
    hA.op_smul_horizontalLift_curveConcat_of_rest hγ' hγ h₀ h₁ hγ₀ hγ₁ hk
  rw [horizontalExtension_eq_of_rest hA hc (hγ'.curveConcat hγ h₁ hγ₀) hc₀ hc₁ hlift, hy]

/-- If `c` is invariant under left multiplication by the based holonomies of `A` at `x₀`, its
horizontal extension is invariant under parallel transport along any `C²` path between any two
times. -/
theorem horizontalExtension_horizontalLift {y : ManifoldTotalSpace G P} {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s : ℝ} (t : ℝ) :
    horizontalExtension A x₀ c (horizontalLift A γ s y t) = horizontalExtension A x₀ c y := by
  by_cases hy : proj G P y = γ s
  case neg => rw [horizontalLift_of_proj_ne A γ s y hy]
  rw [← hA.horizontalLift_comp_smoothTransition hγ]
  exact horizontalExtension_horizontalLift_of_rest hA hc (hγ.comp_smoothTransition s t)
    (fun _ hτ ↦ (comp_smoothTransition_of_nonpos γ s t hτ).trans hy.symm)
    (fun _ hτ ↦ comp_smoothTransition_of_one_le γ s t hτ)

/-- **Path independence.** Suppose `c` is invariant under left multiplication by the based
holonomies of `A` at `x₀`. If `y` is the right translate by `k` of the transport of `x₀` along
any `C²` path, the horizontal extension of `c` takes the value `c k` at `y`. -/
theorem horizontalExtension_eq {y : ManifoldTotalSpace G P} {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s t : ℝ} {k : G}
    (hk : op k • horizontalLift A γ s x₀ t = y) :
    horizontalExtension A x₀ c y = c k := by
  simpa only [hA.horizontalLift_op_smul, hk, horizontalExtension_op_smul_self hc] using
    horizontalExtension_horizontalLift hA hc (y := op k • x₀) (s := s) hγ t

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F]

/-- **Regularity of the horizontal extension over an interior point.** Let `c` be invariant
under left multiplication by the based holonomies of `A` at `x₀`. For `n ≤ ∞`, the extension is
`C^n` at `y₀` if `c` is `C^n` at the group coordinate of `y₀` given by transport of `x₀`. -/
theorem contMDiffAt_horizontalExtension [CompleteSpace EB] {y₀ : ManifoldTotalSpace G P}
    (hy₀ : IB.IsInteriorPoint (proj G P y₀)) {n : ℕ∞ω} (hn : n ≤ ∞)
    (hcn : ContMDiffAt IG IF n c (horizontalExtension A x₀ id y₀)) :
    ContMDiffAt (IB.prod IG) IF n (horizontalExtension A x₀ c) y₀ := by
  -- Near `y₀`, write `y = σ(π y) · h(y)` for a local section `σ` through transport of `y₀` along
  -- smooth paths and a smooth `h`; then `s(y) = s(y₀ · h(y)) = c(k₀ h(y))` for an element `k₀`
  -- with `y₀ = z₀ · k₀`.
  obtain ⟨σ, hσ₀, hσ, hev⟩ := hA.exists_contMDiffAt_section_eq_horizontalLift y₀ hy₀
  let k₀ := horizontalExtension A x₀ id y₀
  let b₁ := proj G P y₀
  set fc := ManifoldTotalSpace.fiberCoord G P b₁
  -- Near `b₁`, `σ b` lies over `b`, and the extension takes the same values along the right
  -- translates of `σ b` as along those of `y₀`.
  have hev' : ∀ᶠ b in 𝓝 b₁, proj G P (σ b) = b ∧
      ∀ h : G, horizontalExtension A x₀ c (op h • σ b) = c (k₀ * h) := by
    filter_upwards [hev] with b ⟨γ, hγ, h₀, h₁, hσb⟩
    have hγ2 : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_cast)
    have hy₀ : proj G P y₀ = γ 0 := (h₀ 0 le_rfl).symm
    refine ⟨by rw [hσb, hA.proj_horizontalLift hγ2 hy₀, h₁ 1 le_rfl], fun h ↦ ?_⟩
    have hlift : horizontalLift A γ 0 (op h • y₀) 1 = op h • horizontalLift A γ 0 y₀ 1 :=
      congrFun (hA.horizontalLift_op_smul h) 1
    rw [hσb, ← hlift, horizontalExtension_horizontalLift hA hc hγ2,
      horizontalExtension_op_smul_eq_apply_mul]
  have hb₁ : b₁ ∈ (trivializationAt G P b₁).baseSet := mem_baseSet_trivializationAt G P b₁
  have hproj : ContMDiffAt (IB.prod IG) IB ∞ (proj G P) y₀ :=
    ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG y₀
  have hσ₁ : proj G P (σ b₁) ∈ (trivializationAt G P b₁).baseSet := hσ₀.symm ▸ hb₁
  -- The element `h(y)` with `y = σ(π y) · h(y)`, read off the fibre coordinates, is smooth.
  set h : ManifoldTotalSpace G P → G := fun y ↦ (fc (σ (proj G P y)))⁻¹ * fc y
  have hh : ContMDiffAt (IB.prod IG) IG ∞ h y₀ :=
    ((ManifoldTotalSpace.contMDiffAt_fiberCoord hσ₁).comp y₀ (hσ.comp y₀ hproj)).inv.mul
      (ManifoldTotalSpace.contMDiffAt_fiberCoord hb₁)
  have hh₀ : h y₀ = 1 := by
    simp only [h, hσ₀, inv_mul_cancel]
  refine (hcn.comp_of_eq (((contMDiffAt_const (c := k₀)).mul hh).of_le hn)
    (by rw [Pi.mul_apply, hh₀, mul_one])).congr_of_eventuallyEq ?_
  filter_upwards [hproj.continuousAt.tendsto.eventually
    (hev'.and ((trivializationAt G P b₁).open_baseSet.mem_nhds hb₁))] with y ⟨⟨hσy, hσu⟩, hyb⟩
  have hrep : op (h y) • σ (proj G P y) = y :=
    op_inv_fiberCoord_mul_fiberCoord_smul hσy (by rw [hσy]; exact hyb)
  conv_lhs => rw [← hrep]
  exact hσu (h y)

/-- **The horizontal extension of a `C^n` map is `C^n`** over a Banach base without
boundary. Assume `n ≤ ∞` and `c` is invariant under left multiplication by the based holonomies
of `A` at `x₀`. -/
theorem contMDiff_horizontalExtension [BoundarylessManifold IB B] [CompleteSpace EB] {n : ℕ∞ω}
    (hn : n ≤ ∞) (hcn : ContMDiff IG IF n c) :
    ContMDiff (IB.prod IG) IF n (horizontalExtension A x₀ c) :=
  fun _ ↦ hA.contMDiffAt_horizontalExtension hc BoundarylessManifold.isInteriorPoint hn (hcn _)

/-- Suppose `c` is invariant under left multiplication by the based holonomies of `A` at `x₀`.
Over an interior point of the base, the derivative of the horizontal extension annihilates
horizontal vectors wherever the extension is differentiable. Indeed, they are velocities of
horizontal lifts along which the extension is constant. At points where the extension is
not differentiable, `mfderiv` defaults to zero. -/
theorem mfderiv_horizontalExtension_apply_eq_zero
    {x : ManifoldTotalSpace G P} (hx : IB.IsInteriorPoint (proj G P x))
    {v : TangentSpace (IB.prod IG) x} (hv : v ∈ horizontalDistribution A x) :
    mfderiv (IB.prod IG) IF (horizontalExtension A x₀ c) x v = 0 := by
  by_cases hd : MDifferentiableAt (IB.prod IG) IF (horizontalExtension A x₀ c) x
  case neg => rw [mfderiv_zero_of_not_mdifferentiableAt hd, zero_apply]
  obtain ⟨γ, -, hγ, -, hvel⟩ := hA.exists_contMDiff_curveVelocity_comp_horizontalLift_eq hx hv hd 0
  have hconst : horizontalExtension A x₀ c ∘ horizontalLift A γ 0 x =
      fun _ ↦ horizontalExtension A x₀ c x :=
    funext fun t ↦ horizontalExtension_horizontalLift hA hc (hγ.of_le (by norm_cast)) t
  rw [← hvel, hconst, Manifold.curveVelocity_const]

end IsConnectionForm

/-! ### Equivariant maps constant along horizontal vectors -/

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F] [MulAction G F]

omit [PreconnectedSpace B] in
/-- **The values of horizontally constant equivariant maps are fixed by the holonomy.** Let `u` be a
differentiable map on the total space whose derivative vanishes on horizontal vectors, with
`u(x₀ · g) = g⁻¹ • u(x₀)` for every `g`. Then `h • u(x₀) = u(x₀)` for every based holonomy `h` of
`A` at `x₀`. This holds for every one-form `A`. -/
theorem smul_apply_eq_of_mem_holonomySet [IsManifold IF 1 F]
    {u : ManifoldTotalSpace G P → F} (hu : MDifferentiable (IB.prod IG) IF u)
    (huA : ∀ x, ∀ w ∈ horizontalDistribution A x, mfderiv (IB.prod IG) IF u x w = 0)
    (hux : ∀ g : G, u (op g • x₀) = g⁻¹ • u x₀) {h : G} (hh : h ∈ holonomySet A x₀) :
    h • u x₀ = u x₀ := by
  obtain ⟨γ, s, t, -, -, hts, rfl⟩ := mem_holonomySet.1 hh
  -- Transport around the loop takes `x₀` to `x₀ · hol`, and `u` does not change along it.
  have hu₀ := apply_horizontalLift_of_mfderiv_apply_eq_zero A γ s x₀ hu huA t
  rw [horizontalLift_eq_op_holonomy_smul hts, hux, inv_smul_eq_iff] at hu₀
  exact hu₀.symm

namespace IsConnectionForm

variable [CompleteSpace EG]

/-- **Horizontally constant equivariant maps are determined by one value**, over a preconnected
base: two differentiable maps on the total space with `u(y · g) = g⁻¹ • u(y)`, whose derivatives
vanish on horizontal vectors, are equal when they agree at one point. -/
theorem eq_of_apply_eq_of_mfderiv_apply_eq_zero [IsManifold IF 1 F] (hA : IsConnectionForm A)
    {u u' : ManifoldTotalSpace G P → F} (hu : MDifferentiable (IB.prod IG) IF u)
    (hu' : MDifferentiable (IB.prod IG) IF u')
    (huA : ∀ x, ∀ w ∈ horizontalDistribution A x, mfderiv (IB.prod IG) IF u x w = 0)
    (huA' : ∀ x, ∀ w ∈ horizontalDistribution A x, mfderiv (IB.prod IG) IF u' x w = 0)
    (hug : ∀ (y : ManifoldTotalSpace G P) (g : G), u (op g • y) = g⁻¹ • u y)
    (hug' : ∀ (y : ManifoldTotalSpace G P) (g : G), u' (op g • y) = g⁻¹ • u' y)
    (h : u x₀ = u' x₀) : u = u' := by
  funext y
  obtain ⟨γ, -, -, g, rfl⟩ := hA.exists_op_smul_horizontalLift_eq x₀ y
    (by simp [PreconnectedSpace.connectedComponent_eq_univ])
  rw [hug, hug', apply_horizontalLift_of_mfderiv_apply_eq_zero A γ 0 x₀ hu huA,
    apply_horizontalLift_of_mfderiv_apply_eq_zero A γ 0 x₀ hu' huA', h]

/-- **Points fixed by the holonomy extend to horizontally constant equivariant maps.** Let `G` act
smoothly on `F`, and let `v` be fixed by every based holonomy of `A` at `x₀`. Over a preconnected
finite-dimensional base without boundary there is a smooth map `u` on the total space with
`u(y · g) = g⁻¹ • u(y)` and `u(x₀) = v` whose derivative vanishes on horizontal vectors. -/
theorem exists_contMDiff_apply_eq_of_forall_smul_eq [IB.Boundaryless] [FiniteDimensional ℝ EB]
    [ContMDiffSMul IG IF ∞ G F] (hA : IsConnectionForm A) {v : F}
    (hv : ∀ h ∈ holonomySet A x₀, h • v = v) :
    ∃ u : ManifoldTotalSpace G P → F, ContMDiff (IB.prod IG) IF ∞ u ∧
      (∀ (y : ManifoldTotalSpace G P) (g : G), u (op g • y) = g⁻¹ • u y) ∧
      (∀ x, ∀ w ∈ horizontalDistribution A x, mfderiv (IB.prod IG) IF u x w = 0) ∧
      u x₀ = v := by
  -- The horizontal extension of `c k = k⁻¹ • v`.
  obtain ⟨c, hc⟩ : ∃ c : G → F, ∀ k, c k = k⁻¹ • v := ⟨_, fun _ ↦ rfl⟩
  have hcA : ∀ h ∈ holonomySet A x₀, ∀ k, c (h * k) = c k := fun h hh k ↦ by
    rw [hc, hc, mul_inv_rev, mul_smul, inv_smul_eq_iff.2 (hv h hh).symm]
  have hcg : ∀ k h : G, c (k * h) = h⁻¹ • c k := fun k h ↦ by
    rw [hc, hc, mul_inv_rev, mul_smul]
  have hcs : ContMDiff IG IF ∞ c :=
    ((ContMDiffSMul.contMDiff_smul_const (I := IG) (I' := IF) (n := ∞) v).comp
      (contMDiff_inv IG ∞)).congr hc
  refine ⟨horizontalExtension A x₀ c, hA.contMDiff_horizontalExtension hcA le_rfl hcs,
    fun y g ↦ horizontalExtension_op_smul (fun h w ↦ h⁻¹ • w) hcg y g,
    fun x w hw ↦ hA.mfderiv_horizontalExtension_apply_eq_zero hcA
      BoundarylessManifold.isInteriorPoint hw, ?_⟩
  rw [horizontalExtension_self hcA, hc, inv_one, one_smul]

end IsConnectionForm

end PrincipalBundle

end TauCeti
