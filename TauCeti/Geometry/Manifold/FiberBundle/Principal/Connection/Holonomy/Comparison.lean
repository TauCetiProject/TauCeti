/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Extension
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Family
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Connections with conjugate holonomies are isomorphic

Let `P → B` and `P' → B` be smooth principal `G`-bundles over the same connected
finite-dimensional base without boundary, with connection forms `A` on `P` and `A'` on `P'`, and
fix points `x₀` of `P` and `x₀'` of `P'` over the same point `b₀` of the base. A smooth map
`Φ : P' → P` over the identity of `B` which commutes with the right actions, pulls `A` back to `A'`
and sends `x₀'` to `x₀ · g` changes the holonomy by conjugation:

`hol^(A')_(x₀')(γ) = g⁻¹ hol^A_(x₀)(γ) g` for every `C²` loop `γ` at `b₀`.

This file proves the converse: if the holonomies of `A'` at `x₀'` are the conjugates by `g` of
those of `A` at `x₀`, then such a `Φ` exists, and it is a diffeomorphism
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_diffeomorph_mpullback_eq_of_holonomy_eq`). So a
bundle with a connection is determined up to isomorphism by the holonomies of the connection at one
point (`TauCeti.PrincipalBundle.IsConnectionForm.exists_diffeomorph_mpullback_eq_iff`); for
instance, a bundle with a flat connection is isomorphic to the flat bundle of its holonomy
representation. No flatness and no compactness of `G` or of the base is needed. For `P' = P` such
a `Φ` is a gauge transformation, and the statement says that connections with conjugate holonomies
are gauge equivalent
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_iff`, in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Holonomy`).

**The comparison map.** The map `Φ` to construct sends `A'`-horizontal curves to `A`-horizontal
ones and `x₀'` to `x₀ · g`, so it must send the `A'`-transport of `x₀'` along a path to the
`A`-transport of `x₀ · g` along the same path. For a point `y` of `P'`, choose a smooth path `γ`
from `b₀` to the base point of `y`, let `z'` be the `A'`-transport of `x₀'` and `z` the
`A`-transport of `x₀` along `γ`, write `y = z' · k` and put

`Φ(y) = z · g k`.

Another path `γ'` changes `z'` and `z` by the holonomies `h'` and `h` of one loop, the one running
out along `γ` and back along `γ'`
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_op_holonomy_curveConcat_smul`), so it
replaces `z · g k` by `z h · g h'⁻¹ k`, which is the same point since `h' = g⁻¹ h g`. So `Φ` does
not depend on the path, commutes with the right action, and carries `A'`-transport along every `C²`
path to `A`-transport. Along the chart segments of the base (`TauCeti.chartSegment`), which
depend neither on the bundle nor on the connection, the transports for `A'` and for `A` are both
smooth (`TauCeti.PrincipalBundle.IsConnectionForm.contMDiffAt_horizontalLift_chartSegment`), which
makes `Φ` smooth. Exchanging the roles of the two bundles, with `g⁻¹`
in place of `g`, gives a smooth inverse. Finally `Φ` maps `A'`-horizontal vectors, velocities of
`A'`-horizontal lifts, to `A`-horizontal vectors. Hence `Φ^* A` and `A'` agree on `A'`-horizontal
vectors, where both vanish, and on vertical vectors, where both are connection forms, so they are
equal.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.exists_diffeomorph_mpullback_eq_of_holonomy_eq`:
  connections whose holonomies at `x₀'` and `x₀` are conjugate by `g` are related by an
  equivariant diffeomorphism over the base sending `x₀'` to `x₀ · g`.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_diffeomorph_mpullback_eq_iff`: the
  characterization of the pairs of connections related by such a diffeomorphism.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §§3, 4 and 7 (parallel displacement, the holonomy group, and the holonomy bundle).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 11.7 (holonomy of principal connections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti

namespace PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [T2Space G] [BoundarylessManifold IG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {P' : B → Type*} [TopologicalSpace (TotalSpace G P')] [∀ b, TopologicalSpace (P' b)]
  [FiberBundle G P'] [∀ b, MulAction Gᵐᵒᵖ (P' b)] [PrincipalBundle G P']
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [ContMDiffFiberBundle ∞ G P' IB IG] [PreconnectedSpace B]

/-! ### The comparison map of two connections -/

variable (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
  (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P') EG 1)
  (x₀ : ManifoldTotalSpace G P) (x₀' : ManifoldTotalSpace G P') (g : G) in
/-- The comparison map of the connections `A'` and `A` from `x₀'` to `x₀` with twist `g`: at
`y = z' · k`, where `z'` is the `A'`-transport of `x₀'` along a chosen smooth path from the base
point of `x₀'` to that of `y`, the point `z · g k`, where `z` is the `A`-transport of `x₀` along the
same path. -/
private def holonomyComparison (y : ManifoldTotalSpace G P') : ManifoldTotalSpace G P :=
  let γ := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P' x₀') (proj G P' y)).choose
  let fc := ManifoldTotalSpace.fiberCoord G P' (proj G P' y)
  op (g * ((fc (horizontalLift A' γ 0 x₀' 1))⁻¹ * fc y)) • horizontalLift A γ 0 x₀ 1

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P') EG 1}
  {x₀ : ManifoldTotalSpace G P} {x₀' : ManifoldTotalSpace G P'} {g : G}

omit [PreconnectedSpace B] in
/-- **Transports in two bundles along two paths differ by the holonomies of one loop.** For `C²`
paths `γ` and `γ'` from the common base point of `x₀` and `x₀'` to a point `b`, there is a `C²`
loop `δ` at that base point such that the transports along `γ` and `γ'` differ by the holonomies
around `δ`, both for `A'` from `x₀'` and for `A` from `x₀`. -/
private theorem exists_loop_horizontalLift_eq_op_holonomy_smul (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hx : proj G P x₀ = proj G P' x₀') {γ γ' : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hγ' : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ') {b : B}
    (h₀ : γ 0 = proj G P' x₀') (h₁ : ∀ t, 1 ≤ t → γ t = b) (h'₀ : γ' 0 = proj G P' x₀')
    (h'₁ : ∀ t, 1 ≤ t → γ' t = b) :
    ∃ δ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB 2 δ ∧ δ 0 = proj G P' x₀' ∧ δ 1 = δ 0 ∧
      horizontalLift A' γ 0 x₀' 1 = op (holonomy A' δ 0 1 x₀') • horizontalLift A' γ' 0 x₀' 1 ∧
      horizontalLift A γ 0 x₀ 1 = op (holonomy A δ 0 1 x₀) • horizontalLift A γ' 0 x₀ 1 :=
  ⟨curveConcat γ fun t ↦ γ' (1 - t), hγ.curveConcat
      (hγ'.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ 2 fun t : ℝ ↦ 1 - t))) h₁
      fun t ht ↦ h'₁ _ (by linarith),
    by rw [curveConcat_zero, h₀],
    by simp only [curveConcat_one, curveConcat_zero, sub_self, h₀, h'₀],
    hA'.horizontalLift_eq_op_holonomy_curveConcat_smul hγ hγ' h₀ h₁ h'₀ h'₁,
    hA.horizontalLift_eq_op_holonomy_curveConcat_smul hγ hγ' (h₀.trans hx.symm) h₁
      (h'₀.trans hx.symm) h'₁⟩

omit [PrincipalBundle G P] in
/-- The chosen path of the comparison map at `y`, and its value there. -/
private theorem holonomyComparison_spec (hA' : IsConnectionForm A')
    (y : ManifoldTotalSpace G P') :
    ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB 2 γ ∧ (∀ t ≤ 0, γ t = proj G P' x₀') ∧
      (∀ t, 1 ≤ t → γ t = proj G P' y) ∧ ∃ k : G, op k • horizontalLift A' γ 0 x₀' 1 = y ∧
        holonomyComparison A A' x₀ x₀' g y = op (g * k) • horizontalLift A γ 0 x₀ 1 := by
  have h := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P' x₀') (proj G P' y)).choose_spec
  set γ := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P' x₀') (proj G P' y)).choose
  have hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := h.1.of_le (by norm_cast)
  have hz' : proj G P' (horizontalLift A' γ 0 x₀' 1) = proj G P' y := by
    rw [hA'.proj_horizontalLift hγ (h.2.1 0 le_rfl).symm, h.2.2 1 le_rfl]
  exact ⟨γ, hγ, h.2.1, h.2.2, _, op_inv_fiberCoord_mul_fiberCoord_smul hz'
    (by rw [hz']; exact mem_baseSet_trivializationAt G P' _), rfl⟩

variable (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
  (hx : proj G P x₀ = proj G P' x₀')
  (hhol : ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P' x₀' → γ t = γ s →
    holonomy A' γ s t x₀' = g⁻¹ * holonomy A γ s t x₀ * g)

include hA hA' hx

/-- The comparison map lies over the identity of the base. -/
private theorem proj_holonomyComparison (y : ManifoldTotalSpace G P') :
    proj G P (holonomyComparison A A' x₀ x₀' g y) = proj G P' y := by
  obtain ⟨γ, hγ, h₀, h₁, k, -, hdef⟩ :=
    holonomyComparison_spec (A := A) (x₀ := x₀) (g := g) hA' y
  rw [hdef, ManifoldTotalSpace.proj_smul, hA.proj_horizontalLift hγ (hx.trans (h₀ 0 le_rfl).symm),
    h₁ 1 le_rfl]

include hhol

/-- **The comparison map does not depend on the path.** If `y = z' · k`, where `z'` is the
`A'`-transport of `x₀'` along a `C²` path resting at the base point of `x₀'` before time `0` and at
that of `y` after time `1`, then the comparison map sends `y` to `z · g k`, for the `A`-transport
`z` of `x₀` along the same path. -/
private theorem holonomyComparison_eq {y : ManifoldTotalSpace G P'} {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (h₀ : ∀ t ≤ 0, γ t = proj G P' x₀')
    (h₁ : ∀ t, 1 ≤ t → γ t = proj G P' y) {k : G}
    (hk : op k • horizontalLift A' γ 0 x₀' 1 = y) :
    holonomyComparison A A' x₀ x₀' g y = op (g * k) • horizontalLift A γ 0 x₀ 1 := by
  obtain ⟨γc, hγc, hc₀, hc₁, kc, hkc, hdef⟩ :=
    holonomyComparison_spec (A := A) (x₀ := x₀) (g := g) hA' y
  -- The transports along `γ` and along the chosen path differ by the holonomies of one loop.
  obtain ⟨δ, hδ, hδ0, hδ1, hδA', hδA⟩ := exists_loop_horizontalLift_eq_op_holonomy_smul hA hA' hx
    hγ hγc (h₀ 0 le_rfl) h₁ (hc₀ 0 le_rfl) hc₁
  have hkc' : kc = holonomy A' δ 0 1 x₀' * k := by
    rw [← op_smul_eq_op_smul_iff (x := horizontalLift A' γc 0 x₀' 1), hkc, op_mul, mul_smul,
      ← hδA', hk]
  rw [hdef, hδA, smul_smul, ← op_mul, op_smul_eq_op_smul_iff, hkc', hhol δ 0 1 hδ hδ0 hδ1]
  group

/-- **The comparison map is equivariant.** -/
private theorem holonomyComparison_op_smul (y : ManifoldTotalSpace G P') (h : G) :
    holonomyComparison A A' x₀ x₀' g (op h • y) = op h • holonomyComparison A A' x₀ x₀' g y := by
  obtain ⟨γ, hγ, h₀, h₁, k, hk, hdef⟩ :=
    holonomyComparison_spec (A := A) (x₀ := x₀) (g := g) hA' y
  rw [holonomyComparison_eq hA hA' hx hhol hγ h₀
      (fun t ht ↦ by rw [h₁ t ht, ManifoldTotalSpace.proj_smul]) (k := k * h)
      (by rw [op_mul, mul_smul, hk]),
    hdef, smul_smul, ← op_mul, mul_assoc]

/-- The comparison map carries `A'`-transport along a `C²` path from time `0` to time `1`, which
rests at its endpoints, to `A`-transport. -/
private theorem holonomyComparison_horizontalLift_of_rest {y : ManifoldTotalSpace G P'}
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hγ₀ : ∀ t ≤ 0, γ t = proj G P' y) {b : B}
    (hγ₁ : ∀ t, 1 ≤ t → γ t = b) :
    holonomyComparison A A' x₀ x₀' g (horizontalLift A' γ 0 y 1) =
      horizontalLift A γ 0 (holonomyComparison A A' x₀ x₀' g y) 1 := by
  obtain ⟨γc, hγc, hc₀, hc₁, kc, hkc, hdef⟩ :=
    holonomyComparison_spec (A := A) (x₀ := x₀) (g := g) hA' y
  have hx₀'γc : proj G P' x₀' = γc 0 := (hc₀ 0 le_rfl).symm
  have hzc : proj G P (horizontalLift A γc 0 x₀ 1) = γ 0 := by
    rw [hA.proj_horizontalLift hγc (hx.trans hx₀'γc), hc₁ 1 le_rfl, hγ₀ 0 le_rfl]
  have hz'c : proj G P' (horizontalLift A' γc 0 x₀' 1) = γ 0 := by
    rw [hA'.proj_horizontalLift hγc hx₀'γc, hc₁ 1 le_rfl, hγ₀ 0 le_rfl]
  -- The `A'`-transport of `y` along `γ` is the `A'`-transport of `x₀'` along the chosen path
  -- followed by `γ`, translated by `kc`.
  have hlift : op kc • horizontalLift A' (curveConcat γc γ) 0 x₀' 1 =
      horizontalLift A' γ 0 y 1 := by
    rw [hA'.horizontalLift_curveConcat hγc hγ hc₁ hγ₀ hx₀'γc, ← hkc,
      hA'.horizontalLift_op_smul hγ hz'c]
  rw [holonomyComparison_eq hA hA' hx hhol (hγc.curveConcat hγ hc₁ hγ₀) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_) hlift, hA.horizontalLift_curveConcat hγc hγ hc₁ hγ₀ (hx.trans hx₀'γc), hdef,
    hA.horizontalLift_op_smul hγ hzc]
  · rw [curveConcat_of_le (by linarith : t ≤ 2⁻¹)]
    exact hc₀ _ (by linarith)
  · rw [curveConcat_of_lt (by linarith : 2⁻¹ < t),
      hA'.proj_horizontalLift hγ (hγ₀ 0 le_rfl).symm, hγ₁ 1 le_rfl]
    exact hγ₁ _ (by linarith)

/-- **The comparison map carries `A'`-transport to `A`-transport** along every `C²` path, between
any two times. -/
private theorem holonomyComparison_horizontalLift {y : ManifoldTotalSpace G P'} {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s : ℝ} (hy : proj G P' y = γ s) (t : ℝ) :
    holonomyComparison A A' x₀ x₀' g (horizontalLift A' γ s y t) =
      horizontalLift A γ s (holonomyComparison A A' x₀ x₀' g y) t := by
  rw [← hA'.horizontalLift_comp_smoothTransition hγ hy,
    ← hA.horizontalLift_comp_smoothTransition hγ ((proj_holonomyComparison hA hA' hx y).trans hy)]
  exact holonomyComparison_horizontalLift_of_rest hA hA' hx hhol
    (hγ.comp (contMDiff_iff_contDiff.2
      (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const))))
    (fun τ hτ ↦ by simp [Real.smoothTransition.zero_of_nonpos hτ, hy])
    (b := γ t) fun τ hτ ↦ by simp [Real.smoothTransition.one_of_one_le hτ]

/-- The comparison map sends `x₀'` to `x₀ · g`. -/
private theorem holonomyComparison_self : holonomyComparison A A' x₀ x₀' g x₀' = op g • x₀ := by
  have h := holonomyComparison_eq hA hA' hx hhol (γ := fun _ ↦ proj G P' x₀') (y := x₀') (k := 1)
    contMDiff_const (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (by rw [hA'.horizontalLift_const rfl, op_one, one_smul])
  rwa [mul_one, hA.horizontalLift_const hx] at h

/-- **The comparison map in the opposite direction is its inverse.** -/
private theorem holonomyComparison_holonomyComparison (y : ManifoldTotalSpace G P') :
    holonomyComparison A' A x₀' x₀ g⁻¹ (holonomyComparison A A' x₀ x₀' g y) = y := by
  obtain ⟨γ, hγ, h₀, h₁, k, hk, hdef⟩ :=
    holonomyComparison_spec (A := A) (x₀ := x₀) (g := g) hA' y
  have hhol' : ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ →
      γ t = γ s → holonomy A γ s t x₀ = g⁻¹⁻¹ * holonomy A' γ s t x₀' * g⁻¹ := by
    intro γ s t hγ hs hts
    rw [hhol γ s t hγ (hs.trans hx) hts]
    group
  rw [holonomyComparison_eq hA' hA hx.symm hhol' hγ (fun t ht ↦ (h₀ t ht).trans hx.symm)
      (fun t ht ↦ (h₁ t ht).trans (proj_holonomyComparison hA hA' hx y).symm) hdef.symm,
    inv_mul_cancel_left, hk]

variable [IB.Boundaryless] [FiniteDimensional ℝ EB]

/-- **The comparison map is smooth.** Near `y₀`, write `y = σ'(π y) · h(y)`, where `σ'(b)` is the
`A'`-transport of `y₀` along the chart segment from `π y₀` to `b`; then `Φ(y) = σ(π y) · h(y)`,
where `σ(b)` is the `A`-transport of `Φ(y₀)` along the same chart segment, and both transports are
smooth in `b`. -/
private theorem contMDiff_holonomyComparison :
    ContMDiff (IB.prod IG) (IB.prod IG) ∞ (holonomyComparison A A' x₀ x₀' g) := by
  intro y₀
  set b₁ := proj G P' y₀
  set σ' : B → ManifoldTotalSpace G P' := fun b ↦ horizontalLift A' (chartSegment IB b₁ b) 0 y₀ 1
  set σ : B → ManifoldTotalSpace G P :=
    fun b ↦ horizontalLift A (chartSegment IB b₁ b) 0 (holonomyComparison A A' x₀ x₀' g y₀) 1
  have hσ' : ContMDiffAt IB (IB.prod IG) ∞ σ' b₁ := hA'.contMDiffAt_horizontalLift_chartSegment rfl
  have hσ : ContMDiffAt IB (IB.prod IG) ∞ σ b₁ :=
    hA.contMDiffAt_horizontalLift_chartSegment (proj_holonomyComparison hA hA' hx y₀)
  -- Near `b₁`, `σ' b` lies over `b` and the comparison map carries it to `σ b`.
  have hev : ∀ᶠ b in 𝓝 b₁,
      proj G P' (σ' b) = b ∧ holonomyComparison A A' x₀ x₀' g (σ' b) = σ b := by
    filter_upwards [eventually_contMDiff_chartSegment (I := IB) (n := ⊤) (x := b₁) univ_mem]
      with b hb
    obtain ⟨hγ, h₀, h₁, -⟩ := hb
    have hγ2 : ContMDiff 𝓘(ℝ, ℝ) IB 2 (chartSegment IB b₁ b) := hγ.of_le (by norm_cast)
    exact ⟨by rw [hA'.proj_horizontalLift hγ2 (h₀ 0 le_rfl).symm, h₁ 1 le_rfl],
      holonomyComparison_horizontalLift_of_rest hA hA' hx hhol hγ2 h₀ h₁⟩
  clear_value σ' σ
  have hb₁ : b₁ ∈ (trivializationAt G P' b₁).baseSet := mem_baseSet_trivializationAt G P' b₁
  have hproj : ContMDiffAt (IB.prod IG) IB ∞ (proj G P') y₀ :=
    ManifoldTotalSpace.contMDiff_proj ∞ G P' IB IG y₀
  have hσ'₁ : proj G P' (σ' b₁) ∈ (trivializationAt G P' b₁).baseSet := by
    rw [hev.self_of_nhds.1]
    exact hb₁
  -- The element `h(y)` with `y = σ'(π y) · h(y)`, read off the fibre coordinates, is smooth.
  set fc := ManifoldTotalSpace.fiberCoord G P' b₁
  set h : ManifoldTotalSpace G P' → G := fun y ↦ (fc (σ' (proj G P' y)))⁻¹ * fc y
  have hh : ContMDiffAt (IB.prod IG) IG ∞ h y₀ :=
    ((ManifoldTotalSpace.contMDiffAt_fiberCoord hσ'₁).comp y₀ (hσ'.comp y₀ hproj)).inv.mul
      (ManifoldTotalSpace.contMDiffAt_fiberCoord hb₁)
  refine ((contMDiff_op_smul (n := ∞)).contMDiffAt.comp y₀
    ((hσ.comp y₀ hproj).prodMk hh)).congr_of_eventuallyEq ?_
  filter_upwards [hproj.continuousAt.tendsto.eventually
    (hev.and ((trivializationAt G P' b₁).open_baseSet.mem_nhds hb₁))] with y ⟨⟨hσy, hΦσ⟩, hyb⟩
  have hrep : op (h y) • σ' (proj G P' y) = y :=
    op_inv_fiberCoord_mul_fiberCoord_smul hσy (by rw [hσy]; exact hyb)
  calc holonomyComparison A A' x₀ x₀' g y
      = holonomyComparison A A' x₀ x₀' g (op (h y) • σ' (proj G P' y)) := by rw [hrep]
    _ = op (h y) • σ (proj G P' y) := by rw [holonomyComparison_op_smul hA hA' hx hhol, hΦσ]

/-- **The comparison map carries `A'`-horizontal vectors to `A`-horizontal vectors**: a horizontal
vector is the velocity of a horizontal lift, which the comparison map carries to a horizontal
lift. -/
private theorem mfderiv_holonomyComparison_mem {x : ManifoldTotalSpace G P'}
    {v : TangentSpace (IB.prod IG) x} (hv : v ∈ horizontalDistribution A' x) :
    mfderiv (IB.prod IG) (IB.prod IG) (holonomyComparison A A' x₀ x₀' g) x v ∈
      horizontalDistribution A (holonomyComparison A A' x₀ x₀' g x) := by
  obtain ⟨γ, hγ0, hγ, hvel⟩ := Manifold.exists_contMDiff_curveVelocity_eq (n := ∞) (proj G P' x)
    BoundarylessManifold.isInteriorPoint (mfderiv (IB.prod IG) IB (proj G P') x v) 0
  rw [Manifold.curveVelocity_apply] at hvel
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_cast)
  have hx' : proj G P' x = γ 0 := hγ0.symm
  have hΦx : proj G P (holonomyComparison A A' x₀ x₀' g x) = γ 0 :=
    (proj_holonomyComparison hA hA' hx x).trans hx'
  set L := horizontalLift A' γ 0 x
  have hL0 : L 0 = x := hA'.horizontalLift_self hγ2 hx'
  -- The velocity of `L` at `0` is `v`, and `Φ ∘ L` is the `A`-horizontal lift through `Φ x`.
  have hLv : mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) L 0 1 = v :=
    hA'.mfderiv_horizontalLift_self_apply_one hγ2 hx' hv hvel
  have hΦL : holonomyComparison A A' x₀ x₀' g ∘ L =
      horizontalLift A γ 0 (holonomyComparison A A' x₀ x₀' g x) :=
    funext fun t ↦ holonomyComparison_horizontalLift hA hA' hx hhol hγ2 hx' t
  have hΦd : MDifferentiableAt (IB.prod IG) (IB.prod IG) (holonomyComparison A A' x₀ x₀' g)
      (L 0) :=
    (contMDiff_holonomyComparison hA hA' hx hhol (L 0)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp_apply 0 hΦd (hA'.mdifferentiable_horizontalLift hγ2 hx' 0) 1
  rw [hΦL, hLv, hL0] at hchain
  have hmem := (hA.isHorizontalMap_horizontalLift hγ2 hΦx).mfderiv_mem 0 1
  -- Tangent spaces at all points are the model space, so the velocity of the lift at its starting
  -- point `Φ x` is a vector at `Φ x`.
  rw [hA.horizontalLift_self hγ2 hΦx] at hmem
  rw [← hchain]
  exact hmem

omit hhol in
/-- **Connections with conjugate holonomies are isomorphic.** Let `A` and `A'` be connection forms
on principal `G`-bundles `P` and `P'` over a connected finite-dimensional base without boundary, let
`x₀` and `x₀'` be points of `P` and `P'` over the same point of the base, and let `g ∈ G`. If, for
every `C²` loop `γ` at that point, the holonomy of `A'` based at `x₀'` is the conjugate
`g⁻¹ hol^A_(x₀)(γ) g` of the holonomy of `A` based at `x₀`, then there is a diffeomorphism
`Φ : P' → P` over the identity of the base, commuting with the right actions, with `Φ x₀' = x₀ · g`
and `Φ^* A = A'`. -/
theorem IsConnectionForm.exists_diffeomorph_mpullback_eq_of_holonomy_eq
    (hhol : ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P' x₀' →
      γ t = γ s → holonomy A' γ s t x₀' = g⁻¹ * holonomy A γ s t x₀ * g) :
    ∃ Φ : ManifoldTotalSpace G P' ≃ₘ⟮IB.prod IG, IB.prod IG⟯ ManifoldTotalSpace G P,
      (∀ y, proj G P (Φ y) = proj G P' y) ∧ (∀ (h : G) y, Φ (op h • y) = op h • Φ y) ∧
        Φ x₀' = op g • x₀ ∧ SmoothForm.mpullback Φ Φ.contMDiff A = A' := by
  have hhol' : ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ →
      γ t = γ s → holonomy A γ s t x₀ = g⁻¹⁻¹ * holonomy A' γ s t x₀' * g⁻¹ := by
    intro γ s t hγ hs hts
    rw [hhol γ s t hγ (hs.trans hx) hts]
    group
  let Φ : ManifoldTotalSpace G P' ≃ₘ⟮IB.prod IG, IB.prod IG⟯ ManifoldTotalSpace G P :=
    { toFun := holonomyComparison A A' x₀ x₀' g
      invFun := holonomyComparison A' A x₀' x₀ g⁻¹
      left_inv := holonomyComparison_holonomyComparison hA hA' hx hhol
      right_inv := fun z ↦ by
        simpa only [inv_inv] using holonomyComparison_holonomyComparison hA' hA hx.symm hhol' z
      contMDiff_toFun := contMDiff_holonomyComparison hA hA' hx hhol
      contMDiff_invFun := contMDiff_holonomyComparison hA' hA hx.symm hhol' }
  have hΦg : ∀ (h : G) y, Φ (op h • y) = op h • Φ y :=
    fun h y ↦ holonomyComparison_op_smul hA hA' hx hhol y h
  refine ⟨Φ, proj_holonomyComparison hA hA' hx, hΦg, holonomyComparison_self hA hA' hx hhol, ?_⟩
  refine hA'.smoothForm_ext (fun x v hv ↦ ?_) fun x ξ ↦ ?_
  · -- On `A'`-horizontal vectors both forms vanish.
    rw [SmoothForm.mpullback_apply_one, mem_horizontalDistribution.1 hv]
    exact mem_horizontalDistribution.1 (mfderiv_holonomyComparison_mem hA hA' hx hhol hv)
  · -- On vertical vectors both are connection forms.
    rw [(hA.mpullback Φ.contMDiff hΦg).apply_rightFundamentalVectorField,
      hA'.apply_rightFundamentalVectorField]

omit hA' hhol in
/-- **Isomorphisms of bundles with connections and holonomy.** Over a connected finite-dimensional
base without boundary, connection forms `A` on `P` and `A'` on `P'` are related by a diffeomorphism
`Φ : P' → P` over the identity of the base, commuting with the right actions, with
`Φ x₀' = x₀ · g` and `Φ^* A = A'`, exactly when, for every `C²` loop `γ` at the common base point
of `x₀` and `x₀'`, the holonomy of `A'` based at `x₀'` is the conjugate `g⁻¹ hol^A_(x₀)(γ) g` of the
holonomy of `A` based at `x₀`. -/
theorem IsConnectionForm.exists_diffeomorph_mpullback_eq_iff :
    (∃ Φ : ManifoldTotalSpace G P' ≃ₘ⟮IB.prod IG, IB.prod IG⟯ ManifoldTotalSpace G P,
      (∀ y, proj G P (Φ y) = proj G P' y) ∧ (∀ (h : G) y, Φ (op h • y) = op h • Φ y) ∧
        Φ x₀' = op g • x₀ ∧ SmoothForm.mpullback Φ Φ.contMDiff A = A') ↔
      IsConnectionForm A' ∧ ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ →
        γ s = proj G P' x₀' → γ t = γ s →
          holonomy A' γ s t x₀' = g⁻¹ * holonomy A γ s t x₀ * g := by
  refine ⟨fun ⟨Φ, hproj, hΦg, hΦx, hpull⟩ ↦ ⟨hpull ▸ hA.mpullback Φ.contMDiff hΦg,
    fun γ s t hγ hs hts ↦ ?_⟩, fun ⟨hA', hhol⟩ ↦
      hA.exists_diffeomorph_mpullback_eq_of_holonomy_eq hA' hx hhol⟩
  rw [← hpull, hA.holonomy_mpullback Φ.contMDiff hΦg (h := id) hproj hγ hs.symm hts, id_comp, hΦx,
    hA.holonomy_op_smul hγ (hx.trans hs.symm) hts]

end PrincipalBundle

end TauCeti
