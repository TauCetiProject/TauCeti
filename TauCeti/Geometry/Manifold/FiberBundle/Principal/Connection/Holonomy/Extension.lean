/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Family
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Horizontally constant extensions of holonomy-invariant functions

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` over a preconnected base, and
fix a point `x₀` of the total space over `b₀`. Every point `y` of `P` is a right translate
`y = z · k` of the parallel transport `z` of `x₀` along a smooth path from `b₀` to the base point
of `y` (`TauCeti.PrincipalBundle.IsConnectionForm.exists_op_smul_horizontalLift_eq`). Two paths give
transports differing by the holonomy of the loop that runs out along the first and back along the
second (`TauCeti.PrincipalBundle.exists_loop_forall_horizontalLift_eq_op_holonomy_smul`), a loop
which does not depend on the connection. So the two paths give elements `k` and `h k` with `h` a
based holonomy of `A` at `x₀` (`TauCeti.PrincipalBundle.holonomySet`), and
a map `c : G → F` to any type with `c (h k) = c k` for every such `h` defines a map on the total
space,

`s(z · k) = c k`,

the **horizontal extension** of `c` (`TauCeti.PrincipalBundle.horizontalExtension`). It does not
depend on the path (`TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_eq`), takes the
value `c k` at `x₀ · k`
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_op_smul_self`), and is invariant
under parallel transport along every `C²` path
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_horizontalLift`). If `c` is
equivariant for a right action `φ` of `G` on `F`, `c (k h) = φ h (c k)`, then so is `s`:
`s(y · h) = φ h (s y)` (`TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_op_smul`).

Over a finite-dimensional base without boundary, `s` is `C^n` whenever `c` is, for every `n ≤ ∞`
(`TauCeti.PrincipalBundle.IsConnectionForm.contMDiff_horizontalExtension`); it need not be analytic
when `c` is, since the connection need not be. Near any point `y₀`,
transporting `y₀` along smooth paths gives a local section `σ`, smooth at the base point of `y₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_contMDiffAt_section_eq_horizontalLift`), and
writing `y = σ(π y) · h(y)` with `h` smooth gives `s(y) = c(k₀ h(y))` for `y₀ = z₀ · k₀`. Being
constant along horizontal lifts, whose velocities exhaust the horizontal vectors, a differentiable
`s` has derivative zero on every horizontal vector
(`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_horizontalExtension_apply_eq_zero`).

For `v` in the Lie algebra fixed by the adjoint action of the holonomies, the choice
`c k = Ad(k⁻¹) v` gives the parallel section of the adjoint bundle with value `v` at `x₀` (in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy`).

## Main definitions

* `TauCeti.PrincipalBundle.horizontalExtension A x₀ c`: the map `z · k ↦ c k` on the total space,
  for `z` a parallel transport of `x₀`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_curveConcat_smul`,
  `TauCeti.PrincipalBundle.exists_loop_forall_horizontalLift_eq_op_holonomy_smul`: transports
  along two paths with the same endpoints differ by the holonomy of a loop, the loop out along one
  path and back along the other, the same loop for every connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_comp_smoothTransition`,
  `TauCeti.PrincipalBundle.exists_rest_forall_horizontalLift_eq`: transport along a path between
  two times is transport from time `0` to time `1` along a reparametrization at rest outside
  `[0, 1]`, the same path for every connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_eq`: the value at `y = z · k` is
  `c k` for the transport `z` of `x₀` along any path.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_horizontalLift`: the horizontal
  extension is invariant under parallel transport.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_op_smul`: equivariance.
* `TauCeti.PrincipalBundle.IsConnectionForm.contMDiff_horizontalExtension`: smoothness.
* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_horizontalExtension_apply_eq_zero`: the
  derivative vanishes on horizontal vectors.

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
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [PreconnectedSpace B]

variable (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) in
/-- The **horizontal extension** of a map `c : G → F` from a point `x₀` of the total space: at `y`,
the value `c k`, where `y = z · k` and `z` is the transport of `x₀` along a chosen smooth path from
the base point of `x₀` to that of `y`. When `c` is invariant under left multiplication by the based
holonomies of `A` at `x₀`, the value does not depend on the path
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalExtension_eq`). -/
def horizontalExtension (x₀ : ManifoldTotalSpace G P) (c : G → F) (y : ManifoldTotalSpace G P) :
    F :=
  let γ := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P x₀) (proj G P y)).choose
  let fc := ManifoldTotalSpace.fiberCoord G P (proj G P y)
  c ((fc (horizontalLift A γ 0 x₀ 1))⁻¹ * fc y)

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {x₀ : ManifoldTotalSpace G P}
  {c : G → F}

omit [CompleteSpace EG] [T2Space G] [BoundarylessManifold IG G] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] in
/-- The chosen path from the base point of `x₀` to that of `y`, its rests and its transport. -/
private theorem horizontalExtension_spec (y : ManifoldTotalSpace G P) :
    ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧ (∀ t ≤ 0, γ t = proj G P x₀) ∧
      (∀ t, 1 ≤ t → γ t = proj G P y) ∧ ∃ k : G,
        k = (ManifoldTotalSpace.fiberCoord G P (proj G P y) (horizontalLift A γ 0 x₀ 1))⁻¹ *
          ManifoldTotalSpace.fiberCoord G P (proj G P y) y ∧
        horizontalExtension A x₀ c y = c k :=
  have h := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P x₀) (proj G P y)).choose_spec
  ⟨_, h.1, h.2.1, h.2.2, _, rfl, rfl⟩

omit [PreconnectedSpace B] in
/-- **Transports along two paths differ by the holonomy of the loop out along one and back along
the other.** Let `γ` and `γ'` be `C²` paths from the base point of `x₀` to a point `b`, resting at
`b` after time `1`. For a connection form `A`, the transport of `x₀` along `γ` is the right
translate of its transport along `γ'` by the holonomy of `A` based at `x₀` around the loop
`curveConcat γ (t ↦ γ' (1 - t))`, which runs out along `γ` and back along `γ'`. -/
theorem IsConnectionForm.horizontalLift_eq_op_holonomy_curveConcat_smul
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    {x₀ : ManifoldTotalSpace G P} {γ γ' : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hγ' : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ') {b : B} (h₀ : γ 0 = proj G P x₀)
    (h₁ : ∀ t, 1 ≤ t → γ t = b) (h'₀ : γ' 0 = proj G P x₀) (h'₁ : ∀ t, 1 ≤ t → γ' t = b) :
    horizontalLift A γ 0 x₀ 1 =
      op (holonomy A (curveConcat γ fun t ↦ γ' (1 - t)) 0 1 x₀) • horizontalLift A γ' 0 x₀ 1 := by
  set rev : ℝ → B := fun t ↦ γ' (1 - t)
  have hrev : ContMDiff 𝓘(ℝ, ℝ) IB 2 rev :=
    hγ'.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ 2 fun t : ℝ ↦ 1 - t))
  have hrev₀ : ∀ t ≤ 0, rev t = b := fun t ht ↦ h'₁ _ (by linarith)
  set δ := curveConcat γ rev with hδdef
  have hδ0 : δ 0 = proj G P x₀ := by rw [hδdef, curveConcat_zero, h₀]
  have hδ1 : δ 1 = δ 0 := by
    rw [hδ0, hδdef, curveConcat_one]
    exact (congrArg γ' (sub_self 1)).trans h'₀
  have hδ : ContMDiff 𝓘(ℝ, ℝ) IB 2 δ := hγ.curveConcat hrev h₁ hrev₀
  set z := horizontalLift A γ 0 x₀ 1 with hzdef
  set z' := horizontalLift A γ' 0 x₀ 1 with hz'def
  have hz : proj G P z = γ' 1 := by
    rw [hA.proj_horizontalLift hγ h₀.symm, h₁ 1 le_rfl, h'₁ 1 le_rfl]
  have hz' : proj G P z' = γ' 1 := hA.proj_horizontalLift hγ' h'₀.symm 1
  obtain ⟨m, hm⟩ := exists_op_smul_eq_of_proj_eq (hz'.trans hz.symm)
  -- Transport around `δ` is `x₀ ↦ x₀ · hol`: transport `x₀` out along `γ` to `z = z' · m`, then
  -- back along `γ'`, which takes `z'` to `x₀` and hence `z' · m` to `x₀ · m`.
  have h1 : horizontalLift A δ 0 x₀ 1 = op (holonomy A δ 0 1 x₀) • x₀ :=
    hA.horizontalLift_eq_op_holonomy_smul hδ hδ0.symm hδ1
  have h2 : horizontalLift A δ 0 x₀ 1 = horizontalLift A γ' 1 z 0 := by
    rw [hA.horizontalLift_curveConcat hγ hrev h₁ hrev₀ h₀.symm, ← hzdef]
    have hc := hA.horizontalLift_comp hγ' (φ := fun t ↦ 1 - t) (by fun_prop) (s := 0)
      (by rw [sub_zero]; exact hz)
    have h := congrFun hc 1
    simp only [comp_apply, sub_zero, sub_self] at h
    exact h
  have h3 : horizontalLift A γ' 1 z 0 = op m • x₀ := by
    rw [← hm, hA.horizontalLift_op_smul hγ' hz', hz'def,
      hA.horizontalLift_horizontalLift hγ' h'₀.symm 1]
    dsimp only
    rw [hA.horizontalLift_self hγ' h'₀.symm]
  rw [← hm, op_smul_eq_op_smul_iff.1 (h1.symm.trans (h2.trans h3))]

omit [PreconnectedSpace B] in
/-- **Transports along two paths differ by a holonomy.** Let `γ` and `γ'` be `C²` paths from the
base point of `x₀` to a point `b`, resting at their endpoints before time `0` and after time `1`.
There is a `C²` loop `δ` at the base point of `x₀`, running out along `γ` and back along `γ'`, such
that for every connection form `A` the transport of `x₀` along `γ` is the right translate of its
transport along `γ'` by the holonomy of `A` around `δ` based at `x₀`. The loop does not depend on
the connection: it is `curveConcat γ (t ↦ γ' (1 - t))`
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_curveConcat_smul`). -/
theorem exists_loop_forall_horizontalLift_eq_op_holonomy_smul {x₀ : ManifoldTotalSpace G P}
    {γ γ' : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hγ' : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ') {b : B}
    (h₀ : ∀ t ≤ 0, γ t = proj G P x₀) (h₁ : ∀ t, 1 ≤ t → γ t = b)
    (h'₀ : ∀ t ≤ 0, γ' t = proj G P x₀) (h'₁ : ∀ t, 1 ≤ t → γ' t = b) :
    ∃ δ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB 2 δ ∧ δ 0 = proj G P x₀ ∧ δ 1 = δ 0 ∧
      ∀ {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}, IsConnectionForm A →
        horizontalLift A γ 0 x₀ 1 = op (holonomy A δ 0 1 x₀) • horizontalLift A γ' 0 x₀ 1 :=
  ⟨curveConcat γ fun t ↦ γ' (1 - t), hγ.curveConcat
      (hγ'.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ 2 fun t : ℝ ↦ 1 - t))) h₁
      fun t ht ↦ h'₁ _ (by linarith),
    by rw [curveConcat_zero, h₀ 0 le_rfl],
    by simp only [curveConcat_one, curveConcat_zero, sub_self, h₀ 0 le_rfl, h'₀ 0 le_rfl],
    fun hA ↦ hA.horizontalLift_eq_op_holonomy_curveConcat_smul hγ hγ' (h₀ 0 le_rfl) h₁
      (h'₀ 0 le_rfl) h'₁⟩

omit [PreconnectedSpace B] in
/-- **Transport between two times is transport from time `0` to time `1` along a
reparametrization.** For a `C²` path `γ`, times `s` and `t` and a point `y` over `γ s`, transport
of `y` along `γ ∘ φ` from time `0` to time `1`, where `φ τ = s + smoothTransition τ * (t - s)` is a
smooth transition from `s` to `t`, is transport of `y` along `γ` from time `s` to time `t`. -/
theorem IsConnectionForm.horizontalLift_comp_smoothTransition
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s : ℝ} {y : ManifoldTotalSpace G P}
    (hy : proj G P y = γ s) (t : ℝ) :
    horizontalLift A (γ ∘ fun τ ↦ s + Real.smoothTransition τ * (t - s)) 0 y 1 =
      horizontalLift A γ s y t := by
  rw [hA.horizontalLift_comp hγ
    (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)) (s := 0)
    (by simpa using hy)]
  simp

variable (G IG P) in
omit [PreconnectedSpace B] in
/-- **Transport between two times is transport along a path at rest outside `[0, 1]`.** For a `C²`
path `γ` and times `s` and `t`, there is a `C²` path `γ'`, resting at `γ s` up to time `0` and at
`γ t` from time `1` on, such that for every connection form `A` and every point `y` over `γ s`,
transport of `y` along `γ'` from time `0` to time `1` is transport of `y` along `γ` from time `s`
to time `t`. The path `γ'` is the reparametrization of `γ` by a smooth transition from `s` to `t`
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_comp_smoothTransition`); it does not
depend on the connection. -/
theorem exists_rest_forall_horizontalLift_eq {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (s t : ℝ) :
    ∃ γ' : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB 2 γ' ∧ (∀ τ ≤ 0, γ' τ = γ s) ∧
      (∀ τ, 1 ≤ τ → γ' τ = γ t) ∧
      ∀ {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}, IsConnectionForm A →
        ∀ y : ManifoldTotalSpace G P, proj G P y = γ s →
          horizontalLift A γ' 0 y 1 = horizontalLift A γ s y t :=
  ⟨_, hγ.comp (contMDiff_iff_contDiff.2
      (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const))),
    fun τ hτ ↦ by simp [Real.smoothTransition.zero_of_nonpos hτ],
    fun τ hτ ↦ by simp [Real.smoothTransition.one_of_one_le hτ],
    fun hA _ hy ↦ hA.horizontalLift_comp_smoothTransition hγ hy t⟩

namespace IsConnectionForm

/-- The horizontal extension does not depend on the path, for paths from time `0` to time `1`
resting at their endpoints. -/
private theorem horizontalExtension_eq_of_rest (hA : IsConnectionForm A)
    (hc : ∀ h ∈ holonomySet A x₀, ∀ k, c (h * k) = c k)
    {y : ManifoldTotalSpace G P} {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (h₀ : ∀ t ≤ 0, γ t = proj G P x₀) (h₁ : ∀ t, 1 ≤ t → γ t = proj G P y) {k : G}
    (hk : op k • horizontalLift A γ 0 x₀ 1 = y) :
    horizontalExtension A x₀ c y = c k := by
  obtain ⟨γ', hγ'i, h'₀, h'₁, k', hk'def, hdef⟩ :=
    horizontalExtension_spec (A := A) (x₀ := x₀) (c := c) y
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ' := hγ'i.of_le (by norm_cast)
  have hx₀γ' : proj G P x₀ = γ' 0 := (h'₀ 0 le_rfl).symm
  set z' := horizontalLift A γ' 0 x₀ 1
  have hz' : proj G P z' = γ' 1 := hA.proj_horizontalLift hγ' hx₀γ' 1
  have hk' : op k' • z' = y := by
    rw [hk'def]
    exact op_inv_fiberCoord_mul_fiberCoord_smul (hz'.trans (h'₁ 1 le_rfl))
      (by rw [hz', h'₁ 1 le_rfl]; exact mem_baseSet_trivializationAt G P _)
  -- The transports along `γ` and `γ'` differ by the holonomy of a loop at the base point of `x₀`.
  obtain ⟨δ, hδ, hδ0, hδ1, hδA⟩ :=
    exists_loop_forall_horizontalLift_eq_op_holonomy_smul (IG := IG) hγ hγ' h₀ h₁ h'₀ h'₁
  set hol := holonomy A δ 0 1 x₀
  have hhol : k' = hol * k := by
    rw [← op_smul_eq_op_smul_iff (x := z'), hk', op_mul, mul_smul, ← hδA hA, hk]
  rw [hdef, hhol]
  exact hc hol (mem_holonomySet.2 ⟨δ, 0, 1, hδ, hδ0, hδ1, rfl⟩) k

/-- **The horizontal extension does not depend on the path.** Let `c` be invariant under left
multiplication by the based holonomies of `A` at `x₀`. If `y = z · k`, where `z` is the transport of
`x₀` along any `C²` path `γ` from a time `s`, where `γ` is at the base point of `x₀`, to a time `t`,
where it is at the base point of `y`, then the horizontal extension of `c` takes the value `c k` at
`y`. -/
theorem horizontalExtension_eq (hA : IsConnectionForm A)
    (hc : ∀ h ∈ holonomySet A x₀, ∀ k, c (h * k) = c k)
    {y : ManifoldTotalSpace G P} {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s t : ℝ}
    (hs : γ s = proj G P x₀) (ht : γ t = proj G P y) {k : G}
    (hk : op k • horizontalLift A γ s x₀ t = y) :
    horizontalExtension A x₀ c y = c k := by
  obtain ⟨γ', hγ', h₀, h₁, hlift⟩ := exists_rest_forall_horizontalLift_eq G IG P hγ s t
  exact horizontalExtension_eq_of_rest hA hc hγ' (fun τ hτ ↦ (h₀ τ hτ).trans hs)
    (fun τ hτ ↦ (h₁ τ hτ).trans ht) (hlift hA x₀ hs.symm ▸ hk)

variable (hA : IsConnectionForm A) (hc : ∀ h ∈ holonomySet A x₀, ∀ k, c (h * k) = c k)

include hA

/-- The value of the horizontal extension at `y` is `c k` for an element `k` with `y = z · k`, for
the transport `z` of `x₀` along a chosen path. -/
private theorem exists_horizontalExtension_eq (y : ManifoldTotalSpace G P) :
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

include hc

/-- **The horizontal extension along the right translates of a point**: there is `k` with
`s(y · h) = c(k h)` for every `h`, where `s` is the horizontal extension of `c`. -/
theorem exists_horizontalExtension_op_smul_eq (y : ManifoldTotalSpace G P) :
    ∃ k : G, ∀ h : G, horizontalExtension A x₀ c (op h • y) = c (k * h) := by
  obtain ⟨γ, hγ, h₀, h₁, k, hk, -⟩ := exists_horizontalExtension_eq hA (c := c) y
  exact ⟨k, fun h ↦ horizontalExtension_eq_of_rest hA hc hγ h₀
    (fun t ht ↦ by rw [h₁ t ht, ManifoldTotalSpace.proj_smul]) (by rw [op_mul, mul_smul, hk])⟩

/-- **The horizontal extension at the right translates of `x₀`**: `s(x₀ · k) = c k`. -/
theorem horizontalExtension_op_smul_self (k : G) :
    horizontalExtension A x₀ c (op k • x₀) = c k :=
  -- Use the constant path, along which `x₀` is its own transport.
  horizontalExtension_eq_of_rest hA hc (γ := fun _ ↦ proj G P x₀) contMDiff_const (fun _ _ ↦ rfl)
    (fun _ _ ↦ by rw [ManifoldTotalSpace.proj_smul]) (by rw [hA.horizontalLift_const rfl])

/-- **The horizontal extension at `x₀`** is `c 1`. -/
theorem horizontalExtension_self : horizontalExtension A x₀ c x₀ = c 1 := by
  simpa only [op_one, one_smul] using horizontalExtension_op_smul_self hA hc 1

/-- **Equivariance of the horizontal extension**: if `c (k h) = φ h (c k)` for all `k` and `h`,
then the horizontal extension `s` of `c` satisfies `s(y · h) = φ h (s y)`. -/
theorem horizontalExtension_op_smul (φ : G → F → F) (hφ : ∀ k h, c (k * h) = φ h (c k))
    (y : ManifoldTotalSpace G P) (h : G) :
    horizontalExtension A x₀ c (op h • y) = φ h (horizontalExtension A x₀ c y) := by
  obtain ⟨k, hk⟩ := exists_horizontalExtension_op_smul_eq hA hc y
  have hy := hk 1
  rw [op_one, one_smul, mul_one] at hy
  rw [hk h, hφ, hy]

/-- The horizontal extension is invariant under transport along a `C²` path from time `0` to time
`1` which rests at its endpoints. -/
private theorem horizontalExtension_horizontalLift_of_rest {y : ManifoldTotalSpace G P}
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hγ₀ : ∀ t ≤ 0, γ t = proj G P y) {b : B}
    (hγ₁ : ∀ t, 1 ≤ t → γ t = b) :
    horizontalExtension A x₀ c (horizontalLift A γ 0 y 1) = horizontalExtension A x₀ c y := by
  obtain ⟨γ', hγ', h₀, h₁, k, hk, hy⟩ := exists_horizontalExtension_eq hA (c := c) y
  have hx₀γ' : proj G P x₀ = γ' 0 := (h₀ 0 le_rfl).symm
  have hz : proj G P (horizontalLift A γ' 0 x₀ 1) = γ 0 := by
    rw [hA.proj_horizontalLift hγ' hx₀γ', h₁ 1 le_rfl, hγ₀ 0 le_rfl]
  -- Concatenate the chosen path of `y` with `γ`.
  have hlift : op k • horizontalLift A (curveConcat γ' γ) 0 x₀ 1 = horizontalLift A γ 0 y 1 := by
    rw [hA.horizontalLift_curveConcat hγ' hγ h₁ hγ₀ hx₀γ', ← hk,
      hA.horizontalLift_op_smul hγ hz]
  rw [horizontalExtension_eq_of_rest hA hc (hγ'.curveConcat hγ h₁ hγ₀) (fun t ht ↦ ?_)
    (fun t ht ↦ ?_) hlift, hy]
  · rw [curveConcat_of_le (by linarith : t ≤ 2⁻¹)]
    exact h₀ _ (by linarith)
  · rw [curveConcat_of_lt (by linarith : 2⁻¹ < t), hA.proj_horizontalLift hγ (hγ₀ 0 le_rfl).symm,
      hγ₁ 1 le_rfl]
    exact hγ₁ _ (by linarith)

/-- **The horizontal extension is invariant under parallel transport** along every `C²` path,
between any two times. -/
theorem horizontalExtension_horizontalLift {y : ManifoldTotalSpace G P} {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s : ℝ} (hy : proj G P y = γ s) (t : ℝ) :
    horizontalExtension A x₀ c (horizontalLift A γ s y t) = horizontalExtension A x₀ c y := by
  obtain ⟨γ', hγ', h₀, h₁, hlift⟩ := exists_rest_forall_horizontalLift_eq G IG P hγ s t
  rw [← hlift hA y hy]
  exact horizontalExtension_horizontalLift_of_rest hA hc hγ' (fun τ hτ ↦ (h₀ τ hτ).trans hy.symm) h₁

variable [IB.Boundaryless] [FiniteDimensional ℝ EB]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  [TopologicalSpace F] [ChartedSpace HF F]

/-- **The horizontal extension of a `C^n` map is `C^n`**, for every `n ≤ ∞`: if `c` is `C^n` and
invariant under left multiplication by the based holonomies of `A` at `x₀`, then its horizontal
extension is `C^n` on the total space. -/
theorem contMDiff_horizontalExtension {n : ℕ∞ω} (hn : n ≤ ∞) (hcn : ContMDiff IG IF n c) :
    ContMDiff (IB.prod IG) IF n (horizontalExtension A x₀ c) := by
  -- Near `y₀`, write `y = σ(π y) · h(y)` for a local section `σ` through transport of `y₀` along
  -- smooth paths and a smooth `h`; then `s(y) = s(y₀ · h(y)) = c(k₀ h(y))` for an element `k₀`
  -- with `y₀ = z₀ · k₀`.
  intro y₀
  obtain ⟨σ, hσ, hev⟩ := hA.exists_contMDiffAt_section_eq_horizontalLift y₀
  obtain ⟨k₀, hk₀⟩ := exists_horizontalExtension_op_smul_eq hA hc y₀
  set b₁ := proj G P y₀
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
      congrFun (hA.horizontalLift_op_smul hγ2 hy₀ h) 1
    have hy₀h : proj G P (op h • y₀) = γ 0 := by rw [ManifoldTotalSpace.proj_smul, hy₀]
    rw [hσb, ← hlift, horizontalExtension_horizontalLift hA hc hγ2 hy₀h, hk₀]
  have hb₁ : b₁ ∈ (trivializationAt G P b₁).baseSet := mem_baseSet_trivializationAt G P b₁
  have hproj : ContMDiffAt (IB.prod IG) IB ∞ (proj G P) y₀ :=
    ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG y₀
  have hσ₁ : proj G P (σ b₁) ∈ (trivializationAt G P b₁).baseSet := by
    rw [hev'.self_of_nhds.1]
    exact hb₁
  -- The element `h(y)` with `y = σ(π y) · h(y)`, read off the fibre coordinates, is smooth.
  set h : ManifoldTotalSpace G P → G := fun y ↦ (fc (σ (proj G P y)))⁻¹ * fc y
  have hh : ContMDiffAt (IB.prod IG) IG ∞ h y₀ :=
    ((ManifoldTotalSpace.contMDiffAt_fiberCoord hσ₁).comp y₀ (hσ.comp y₀ hproj)).inv.mul
      (ManifoldTotalSpace.contMDiffAt_fiberCoord hb₁)
  refine ((hcn _).comp y₀ (((contMDiffAt_const (c := k₀)).mul hh).of_le hn)
    ).congr_of_eventuallyEq ?_
  filter_upwards [hproj.continuousAt.tendsto.eventually
    (hev'.and ((trivializationAt G P b₁).open_baseSet.mem_nhds hb₁))] with y ⟨⟨hσy, hσu⟩, hyb⟩
  have hrep : op (h y) • σ (proj G P y) = y :=
    op_inv_fiberCoord_mul_fiberCoord_smul hσy (by rw [hσy]; exact hyb)
  conv_lhs => rw [← hrep]
  exact hσu (h y)

/-- **The horizontal extension is constant along horizontal vectors**: for a `C¹` map `c`, the
derivative of its horizontal extension vanishes on every horizontal vector, the velocity at time
`0` of a horizontal lift. -/
theorem mfderiv_horizontalExtension_apply_eq_zero (hc₁ : ContMDiff IG IF 1 c)
    {x : ManifoldTotalSpace G P} {v : TangentSpace (IB.prod IG) x}
    (hv : v ∈ horizontalDistribution A x) :
    mfderiv (IB.prod IG) IF (horizontalExtension A x₀ c) x v = 0 := by
  obtain ⟨γ, hγ0, hγ, hvel⟩ := Manifold.exists_contMDiff_curveVelocity_eq (n := ∞) (proj G P x)
    BoundarylessManifold.isInteriorPoint (mfderiv (IB.prod IG) IB (proj G P) x v) 0
  rw [Manifold.curveVelocity_apply] at hvel
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_cast)
  have hx : proj G P x = γ 0 := hγ0.symm
  set L := horizontalLift A γ 0 x
  have hLd := hA.mdifferentiable_horizontalLift hγ2 hx
  have hL0 : L 0 = x := hA.horizontalLift_self hγ2 hx
  -- The velocity of `L` at `0` is `v`, the horizontal vector over `dπ v`.
  have hLv : mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) L 0 1 = v :=
    hA.mfderiv_horizontalLift_self_apply_one hγ2 hx hv hvel
  -- Along `L` the horizontal extension is constant.
  have hconst : horizontalExtension A x₀ c ∘ L = fun _ ↦ horizontalExtension A x₀ c x :=
    funext fun t ↦ horizontalExtension_horizontalLift hA hc hγ2 hx t
  have hsd : MDifferentiableAt (IB.prod IG) IF (horizontalExtension A x₀ c) (L 0) :=
    (contMDiff_horizontalExtension hA hc (by norm_cast) hc₁ (L 0)).mdifferentiableAt
      one_ne_zero
  have hchain : mfderiv 𝓘(ℝ, ℝ) IF (horizontalExtension A x₀ c ∘ L) 0 1 =
      mfderiv (IB.prod IG) IF (horizontalExtension A x₀ c) (L 0)
        (mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) L 0 1) :=
    mfderiv_comp_apply 0 hsd (hLd 0) 1
  rw [hconst, mfderiv_const, hLv, hL0] at hchain
  exact hchain.symm

end IsConnectionForm

end PrincipalBundle

end TauCeti
