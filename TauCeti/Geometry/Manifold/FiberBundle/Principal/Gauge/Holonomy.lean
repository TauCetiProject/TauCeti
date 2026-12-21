/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.FlatModuli
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Extension
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Family
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Connections with conjugate holonomies are gauge equivalent

Let `A` and `A'` be connection forms on a smooth principal `G`-bundle `P → B` over a connected
finite-dimensional base without boundary, and fix a point `x₀` of the total space over `b₀`. A
gauge function `u` changes the holonomy by conjugation with its value at `x₀`: the holonomy of
`u⁻¹ • A = Φ_u^* A`, where `Φ_u(x) = x · u(x)`, along a `C²` loop `γ` at `b₀` based at `x₀` is
`u(x₀)⁻¹ hol^A_(x₀)(γ) u(x₀)`
(`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback_gaugeMap`). This file proves the
converse: if for some `g ∈ G`

`hol^(A')_(x₀)(γ) = g⁻¹ hol^A_(x₀)(γ) g` for every `C²` loop `γ` at `b₀`,

then `A' = u⁻¹ • A` for a gauge function `u` with `u(x₀) = g`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq`). So a
connection is determined up to gauge by its holonomies at one point, up to conjugation
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_iff`), and up to based
gauge transformations, those with `u(x₀) = 1`, by its holonomies at `x₀` themselves. No flatness
and no compactness of `G` or of the base is needed. For flat connections this identifies the
points of the moduli space of flat connections, and of its framed version, through their
holonomies (`TauCeti.PrincipalBundle.flatModuli_mk_eq_mk_iff`,
`TauCeti.PrincipalBundle.framedFlatModuli_mk_eq_mk_iff`).

**The gauge transformation.** The map `Φ` to construct sends `A'`-horizontal curves to
`A`-horizontal ones and `x₀` to `x₀ · g`, so it must send the `A'`-transport of `x₀` along a path
to the `A`-transport of `x₀ · g` along the same path. For a point `y`, choose a smooth path `γ` from
`b₀` to the base point of `y`, let `z'` and `z` be the transports of `x₀` along `γ` for `A'` and
for `A`, write `y = z' · k` and put

`Φ(y) = z · g k`.

Another path `γ'` changes `z'` and `z` by the holonomies `h'` and `h` of one loop, the one running
out along `γ` and back along `γ'`
(`TauCeti.PrincipalBundle.exists_loop_forall_horizontalLift_eq_op_holonomy_smul`), so it replaces
`z · g k` by `z h · g h'⁻¹ k`, which is the same point since `h' = g⁻¹ h g`. So `Φ` does not depend
on the path, commutes with the right action, and carries `A'`-transport along every `C²` path to
`A`-transport. Along a family of short paths that does not depend on the connection
(`TauCeti.PrincipalBundle.exists_forall_contMDiffAt_horizontalLift`), the transports for `A'` and
for `A` are both smooth, which makes `Φ` smooth. It is then `Φ_u` for the gauge function `u` with
`Φ(y) = y · u(y)`, and it maps `A'`-horizontal vectors, velocities of `A'`-horizontal lifts, to
`A`-horizontal vectors. Hence `Φ_u^* A` and `A'` agree on `A'`-horizontal vectors, where both
vanish, and on vertical vectors, where both are connection forms, so they are equal.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq`:
  connections whose holonomies at `x₀` are conjugate by `g` differ by a gauge transformation with
  value `g` at `x₀`.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_apply_eq_and_inv_smul_eq_iff`: the
  characterization of the pairs of connections related by a gauge transformation with value `g`
  at `x₀`.
* `TauCeti.PrincipalBundle.flatModuli_mk_eq_mk_iff`: two flat connections define the same point of
  the moduli space of flat connections exactly when their holonomies at `x₀` are conjugate.
* `TauCeti.PrincipalBundle.framedFlatModuli_mk_eq_mk_iff`: two flat connections define the same
  point of the framed moduli space at `x₀` exactly when they have the same holonomies at `x₀`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §§3, 4 and 7 (parallel displacement, the holonomy group, and the holonomy bundle).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 11.7 (holonomy of principal connections).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 and Lemma 2.4
  (flat connections modulo gauge and their holonomies).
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
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [PreconnectedSpace B]

/-! ### The comparison map of two connections -/

variable (A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
  (x₀ : ManifoldTotalSpace G P) (g : G) in
/-- The comparison map of the connections `A'` and `A` at `x₀` with twist `g`: at `y = z' · k`,
where `z'` is the `A'`-transport of `x₀` along a chosen smooth path from the base point of `x₀` to
that of `y`, the point `z · g k`, where `z` is the `A`-transport of `x₀` along the same path. -/
private def holonomyGaugeMap (y : ManifoldTotalSpace G P) : ManifoldTotalSpace G P :=
  let γ := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P x₀) (proj G P y)).choose
  let fc := ManifoldTotalSpace.fiberCoord G P (proj G P y)
  op (g * ((fc (horizontalLift A' γ 0 x₀ 1))⁻¹ * fc y)) • horizontalLift A γ 0 x₀ 1

variable {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {x₀ : ManifoldTotalSpace G P} {g : G}

/-- The chosen path of the comparison map at `y`, and its value there. -/
private theorem holonomyGaugeMap_spec (hA' : IsConnectionForm A')
    (y : ManifoldTotalSpace G P) :
    ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB 2 γ ∧ (∀ t ≤ 0, γ t = proj G P x₀) ∧
      (∀ t, 1 ≤ t → γ t = proj G P y) ∧ ∃ k : G, op k • horizontalLift A' γ 0 x₀ 1 = y ∧
        holonomyGaugeMap A A' x₀ g y = op (g * k) • horizontalLift A γ 0 x₀ 1 := by
  have h := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P x₀) (proj G P y)).choose_spec
  set γ := (exists_contMDiff_curve (I := IB) (n := ⊤) (proj G P x₀) (proj G P y)).choose
  have hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := h.1.of_le (by norm_cast)
  have hz' : proj G P (horizontalLift A' γ 0 x₀ 1) = proj G P y := by
    rw [hA'.proj_horizontalLift hγ (h.2.1 0 le_rfl).symm, h.2.2 1 le_rfl]
  exact ⟨γ, hγ, h.2.1, h.2.2, _, op_inv_fiberCoord_mul_fiberCoord_smul hz'
    (by rw [hz']; exact mem_baseSet_trivializationAt G P _), rfl⟩

variable (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
  (hhol : ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ → γ t = γ s →
    holonomy A' γ s t x₀ = g⁻¹ * holonomy A γ s t x₀ * g)

include hA hA'

/-- The comparison map preserves the fibres. -/
private theorem proj_holonomyGaugeMap (y : ManifoldTotalSpace G P) :
    proj G P (holonomyGaugeMap A A' x₀ g y) = proj G P y := by
  obtain ⟨γ, hγ, h₀, h₁, k, -, hdef⟩ := holonomyGaugeMap_spec (A := A) (g := g) hA' y
  rw [hdef, ManifoldTotalSpace.proj_smul, hA.proj_horizontalLift hγ (h₀ 0 le_rfl).symm,
    h₁ 1 le_rfl]

include hhol

/-- **The comparison map does not depend on the path.** If `y = z' · k`, where `z'` is the
`A'`-transport of `x₀` along a `C²` path resting at the base point of `x₀` before time `0` and at
that of `y` after time `1`, then the comparison map sends `y` to `z · g k`, for the `A`-transport
`z` of `x₀` along the same path. -/
private theorem holonomyGaugeMap_eq {y : ManifoldTotalSpace G P} {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (h₀ : ∀ t ≤ 0, γ t = proj G P x₀)
    (h₁ : ∀ t, 1 ≤ t → γ t = proj G P y) {k : G} (hk : op k • horizontalLift A' γ 0 x₀ 1 = y) :
    holonomyGaugeMap A A' x₀ g y = op (g * k) • horizontalLift A γ 0 x₀ 1 := by
  obtain ⟨γc, hγc, hc₀, hc₁, kc, hkc, hdef⟩ := holonomyGaugeMap_spec (A := A) (g := g) hA' y
  -- The transports along `γ` and along the chosen path differ by the holonomies of one loop.
  obtain ⟨δ, hδ, hδ0, hδ1, hδA⟩ :=
    exists_loop_forall_horizontalLift_eq_op_holonomy_smul (IG := IG) hγ hγc h₀ h₁ hc₀ hc₁
  have hkc' : kc = holonomy A' δ 0 1 x₀ * k := by
    rw [← op_smul_eq_op_smul_iff (x := horizontalLift A' γc 0 x₀ 1), hkc, op_mul, mul_smul,
      ← hδA hA', hk]
  rw [hdef, hδA hA, smul_smul, ← op_mul, op_smul_eq_op_smul_iff, hkc', hhol δ 0 1 hδ hδ0 hδ1]
  group

/-- **The comparison map is equivariant.** -/
private theorem holonomyGaugeMap_op_smul (y : ManifoldTotalSpace G P) (h : G) :
    holonomyGaugeMap A A' x₀ g (op h • y) = op h • holonomyGaugeMap A A' x₀ g y := by
  obtain ⟨γ, hγ, h₀, h₁, k, hk, hdef⟩ := holonomyGaugeMap_spec (A := A) (g := g) hA' y
  rw [holonomyGaugeMap_eq hA hA' hhol hγ h₀
      (fun t ht ↦ by rw [h₁ t ht, ManifoldTotalSpace.proj_smul]) (k := k * h)
      (by rw [op_mul, mul_smul, hk]),
    hdef, smul_smul, ← op_mul, mul_assoc]

/-- The comparison map carries `A'`-transport along a `C²` path from time `0` to time `1`, which
rests at its endpoints, to `A`-transport. -/
private theorem holonomyGaugeMap_horizontalLift_of_rest {y : ManifoldTotalSpace G P} {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (hγ₀ : ∀ t ≤ 0, γ t = proj G P y) {b : B}
    (hγ₁ : ∀ t, 1 ≤ t → γ t = b) :
    holonomyGaugeMap A A' x₀ g (horizontalLift A' γ 0 y 1) =
      horizontalLift A γ 0 (holonomyGaugeMap A A' x₀ g y) 1 := by
  obtain ⟨γc, hγc, hc₀, hc₁, kc, hkc, hdef⟩ := holonomyGaugeMap_spec (A := A) (g := g) hA' y
  have hx₀γc : proj G P x₀ = γc 0 := (hc₀ 0 le_rfl).symm
  have hzc : proj G P (horizontalLift A γc 0 x₀ 1) = γ 0 := by
    rw [hA.proj_horizontalLift hγc hx₀γc, hc₁ 1 le_rfl, hγ₀ 0 le_rfl]
  have hz'c : proj G P (horizontalLift A' γc 0 x₀ 1) = γ 0 := by
    rw [hA'.proj_horizontalLift hγc hx₀γc, hc₁ 1 le_rfl, hγ₀ 0 le_rfl]
  -- The `A'`-transport of `y` along `γ` is the `A'`-transport of `x₀` along the chosen path
  -- followed by `γ`, translated by `kc`.
  have hlift : op kc • horizontalLift A' (curveConcat γc γ) 0 x₀ 1 = horizontalLift A' γ 0 y 1 := by
    rw [hA'.horizontalLift_curveConcat hγc hγ hc₁ hγ₀ hx₀γc, ← hkc,
      hA'.horizontalLift_op_smul hγ hz'c]
  rw [holonomyGaugeMap_eq hA hA' hhol (hγc.curveConcat hγ hc₁ hγ₀) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      hlift, hA.horizontalLift_curveConcat hγc hγ hc₁ hγ₀ hx₀γc, hdef,
    hA.horizontalLift_op_smul hγ hzc]
  · rw [curveConcat_of_le (by linarith : t ≤ 2⁻¹)]
    exact hc₀ _ (by linarith)
  · rw [curveConcat_of_lt (by linarith : 2⁻¹ < t), hA'.proj_horizontalLift hγ (hγ₀ 0 le_rfl).symm,
      hγ₁ 1 le_rfl]
    exact hγ₁ _ (by linarith)

/-- **The comparison map carries `A'`-transport to `A`-transport** along every `C²` path, between
any two times. -/
private theorem holonomyGaugeMap_horizontalLift {y : ManifoldTotalSpace G P} {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) {s : ℝ} (hy : proj G P y = γ s) (t : ℝ) :
    holonomyGaugeMap A A' x₀ g (horizontalLift A' γ s y t) =
      horizontalLift A γ s (holonomyGaugeMap A A' x₀ g y) t := by
  obtain ⟨γ', hγ', h₀, h₁, hlift⟩ := exists_rest_forall_horizontalLift_eq G IG P hγ s t
  rw [← hlift hA' y hy, ← hlift hA _ ((proj_holonomyGaugeMap hA hA' y).trans hy)]
  exact holonomyGaugeMap_horizontalLift_of_rest hA hA' hhol hγ' (fun τ hτ ↦ (h₀ τ hτ).trans hy.symm)
    h₁

/-- The comparison map sends `x₀` to `x₀ · g`. -/
private theorem holonomyGaugeMap_self : holonomyGaugeMap A A' x₀ g x₀ = op g • x₀ := by
  have h := holonomyGaugeMap_eq hA hA' hhol (γ := fun _ ↦ proj G P x₀) (y := x₀) (k := 1)
    contMDiff_const (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (by rw [hA'.horizontalLift_const rfl, op_one, one_smul])
  rwa [mul_one, hA.horizontalLift_const rfl] at h

omit [PreconnectedSpace B] hA' hhol in
/-- Gauge equivalence changes the holonomy by conjugation with the value of the gauge function. -/
private theorem holonomy_eq_of_inv_smul_eq {u : gaugeGroup G P IB IG}
    (hu : (u : ManifoldTotalSpace G P → G) x₀ = g) (huA : u⁻¹ • A = A') :
    ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ → γ t = γ s →
      holonomy A' γ s t x₀ = g⁻¹ * holonomy A γ s t x₀ * g := by
  intro γ s t hγ hs hts
  rw [← huA, inv_smul_eq_mpullback, hA.holonomy_mpullback_gaugeMap u.property hγ hs.symm hts, hu]

variable [IB.Boundaryless] [FiniteDimensional ℝ EB]

/-- **The comparison map is smooth.** Near `y₀`, write `y = σ'(π y) · h(y)`, where `σ'(b)` is the
`A'`-transport of `y₀` along a short path to `b`; then `Φ(y) = σ(π y) · h(y)`, where `σ(b)` is the
`A`-transport of `Φ(y₀)` along the same path, and both transports are smooth in `b`. -/
private theorem contMDiff_holonomyGaugeMap :
    ContMDiff (IB.prod IG) (IB.prod IG) ∞ (holonomyGaugeMap A A' x₀ g) := by
  intro y₀
  set b₁ := proj G P y₀
  obtain ⟨Γ, hΓ, hsmooth⟩ := exists_forall_contMDiffAt_horizontalLift G IG P (IB := IB) b₁
  set σ' : B → ManifoldTotalSpace G P := fun b ↦ horizontalLift A' (Γ b) 0 y₀ 1
  set σ : B → ManifoldTotalSpace G P :=
    fun b ↦ horizontalLift A (Γ b) 0 (holonomyGaugeMap A A' x₀ g y₀) 1
  have hσ' : ContMDiffAt IB (IB.prod IG) ∞ σ' b₁ := hsmooth hA' y₀ rfl
  have hσ : ContMDiffAt IB (IB.prod IG) ∞ σ b₁ :=
    hsmooth hA _ (proj_holonomyGaugeMap hA hA' y₀)
  -- Near `b₁`, `σ' b` lies over `b` and the comparison map carries it to `σ b`.
  have hev : ∀ᶠ b in 𝓝 b₁, proj G P (σ' b) = b ∧ holonomyGaugeMap A A' x₀ g (σ' b) = σ b := by
    filter_upwards [hΓ] with b ⟨hγ, h₀, h₁⟩
    have hγ2 : ContMDiff 𝓘(ℝ, ℝ) IB 2 (Γ b) := hγ.of_le (by norm_cast)
    exact ⟨by rw [hA'.proj_horizontalLift hγ2 (h₀ 0 le_rfl).symm, h₁ 1 le_rfl],
      holonomyGaugeMap_horizontalLift_of_rest hA hA' hhol hγ2 h₀ h₁⟩
  clear_value σ' σ
  have hb₁ : b₁ ∈ (trivializationAt G P b₁).baseSet := mem_baseSet_trivializationAt G P b₁
  have hproj : ContMDiffAt (IB.prod IG) IB ∞ (proj G P) y₀ :=
    ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG y₀
  have hσ'₁ : proj G P (σ' b₁) ∈ (trivializationAt G P b₁).baseSet := by
    rw [hev.self_of_nhds.1]
    exact hb₁
  -- The element `h(y)` with `y = σ'(π y) · h(y)`, read off the fibre coordinates, is smooth.
  set fc := ManifoldTotalSpace.fiberCoord G P b₁
  set h : ManifoldTotalSpace G P → G := fun y ↦ (fc (σ' (proj G P y)))⁻¹ * fc y
  have hh : ContMDiffAt (IB.prod IG) IG ∞ h y₀ :=
    ((ManifoldTotalSpace.contMDiffAt_fiberCoord hσ'₁).comp y₀ (hσ'.comp y₀ hproj)).inv.mul
      (ManifoldTotalSpace.contMDiffAt_fiberCoord hb₁)
  refine ((contMDiff_op_smul (n := ∞)).contMDiffAt.comp y₀
    ((hσ.comp y₀ hproj).prodMk hh)).congr_of_eventuallyEq ?_
  filter_upwards [hproj.continuousAt.tendsto.eventually
    (hev.and ((trivializationAt G P b₁).open_baseSet.mem_nhds hb₁))] with y ⟨⟨hσy, hΦσ⟩, hyb⟩
  have hrep : op (h y) • σ' (proj G P y) = y :=
    op_inv_fiberCoord_mul_fiberCoord_smul hσy (by rw [hσy]; exact hyb)
  calc holonomyGaugeMap A A' x₀ g y
      = holonomyGaugeMap A A' x₀ g (op (h y) • σ' (proj G P y)) := by rw [hrep]
    _ = op (h y) • σ (proj G P y) := by rw [holonomyGaugeMap_op_smul hA hA' hhol, hΦσ]

/-- **The comparison map carries `A'`-horizontal vectors to `A`-horizontal vectors**: a horizontal
vector is the velocity of a horizontal lift, which the comparison map carries to a horizontal
lift. -/
private theorem mfderiv_holonomyGaugeMap_mem {x : ManifoldTotalSpace G P}
    {v : TangentSpace (IB.prod IG) x} (hv : v ∈ horizontalDistribution A' x) :
    mfderiv (IB.prod IG) (IB.prod IG) (holonomyGaugeMap A A' x₀ g) x v ∈
      horizontalDistribution A (holonomyGaugeMap A A' x₀ g x) := by
  obtain ⟨γ, hγ0, hγ, hvel⟩ := Manifold.exists_contMDiff_curveVelocity_eq (n := ∞) (proj G P x)
    BoundarylessManifold.isInteriorPoint (mfderiv (IB.prod IG) IB (proj G P) x v) 0
  rw [Manifold.curveVelocity_apply] at hvel
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ := hγ.of_le (by norm_cast)
  have hx : proj G P x = γ 0 := hγ0.symm
  have hΦx : proj G P (holonomyGaugeMap A A' x₀ g x) = γ 0 :=
    (proj_holonomyGaugeMap hA hA' x).trans hx
  set L := horizontalLift A' γ 0 x
  have hL0 : L 0 = x := hA'.horizontalLift_self hγ2 hx
  -- The velocity of `L` at `0` is `v`, and `Φ ∘ L` is the `A`-horizontal lift through `Φ x`.
  have hLv : mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) L 0 1 = v :=
    hA'.mfderiv_horizontalLift_self_apply_one hγ2 hx hv hvel
  have hΦL : holonomyGaugeMap A A' x₀ g ∘ L = horizontalLift A γ 0 (holonomyGaugeMap A A' x₀ g x) :=
    funext fun t ↦ holonomyGaugeMap_horizontalLift hA hA' hhol hγ2 hx t
  have hΦd : MDifferentiableAt (IB.prod IG) (IB.prod IG) (holonomyGaugeMap A A' x₀ g) (L 0) :=
    (contMDiff_holonomyGaugeMap hA hA' hhol (L 0)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp_apply 0 hΦd (hA'.mdifferentiable_horizontalLift hγ2 hx 0) 1
  rw [hΦL, hLv, hL0] at hchain
  have hmem := (hA.isHorizontalMap_horizontalLift hγ2 hΦx).mfderiv_mem 0 1
  -- Tangent spaces at all points are the model space, so the velocity of the lift at its starting
  -- point `Φ x` is a vector at `Φ x`.
  rw [hA.horizontalLift_self hγ2 hΦx] at hmem
  rw [← hchain]
  exact hmem

/-! ### The gauge transformation -/

variable (A A' x₀ g) in
/-- The gauge function of the comparison map: the element `u(y)` with `Φ(y) = y · u(y)`. -/
private def holonomyGauge (y : ManifoldTotalSpace G P) : G :=
  (ManifoldTotalSpace.fiberCoord G P (proj G P y) y)⁻¹ *
    ManifoldTotalSpace.fiberCoord G P (proj G P y) (holonomyGaugeMap A A' x₀ g y)

omit hhol [IB.Boundaryless] [FiniteDimensional ℝ EB] in
/-- The comparison map is `y ↦ y · u(y)`. -/
private theorem op_holonomyGauge_smul (y : ManifoldTotalSpace G P) :
    op (holonomyGauge A A' x₀ g y) • y = holonomyGaugeMap A A' x₀ g y :=
  op_inv_fiberCoord_mul_fiberCoord_smul (proj_holonomyGaugeMap hA hA' y).symm
    (mem_baseSet_trivializationAt G P _)

/-- The gauge function of the comparison map is a gauge function. -/
private theorem holonomyGauge_mem_gaugeGroup :
    holonomyGauge A A' x₀ g ∈ gaugeGroup G P IB IG := by
  refine mem_gaugeGroup_iff.2 ⟨fun y₀ ↦ ?_, fun h y ↦ ?_⟩
  · -- Near `y₀`, the gauge function is read in the fibre coordinates of the trivialization at
    -- the base point of `y₀`, in which the comparison map is smooth.
    set b₁ := proj G P y₀
    have hb₁ : b₁ ∈ (trivializationAt G P b₁).baseSet := mem_baseSet_trivializationAt G P b₁
    have hΦb₁ : proj G P (holonomyGaugeMap A A' x₀ g y₀) ∈ (trivializationAt G P b₁).baseSet := by
      rw [proj_holonomyGaugeMap hA hA' y₀]
      exact hb₁
    refine ((ManifoldTotalSpace.contMDiffAt_fiberCoord hb₁).inv.mul
      ((ManifoldTotalSpace.contMDiffAt_fiberCoord hΦb₁).comp y₀
        (contMDiff_holonomyGaugeMap hA hA' hhol y₀))).congr_of_eventuallyEq ?_
    filter_upwards [(ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG y₀).continuousAt.tendsto
      ((trivializationAt G P b₁).open_baseSet.mem_nhds hb₁)] with y hy
    rw [Pi.mul_apply, comp_apply, ← op_holonomyGauge_smul hA hA' y,
      fiberCoord_op_smul hy, inv_mul_cancel_left]
  · -- `y · h · u(y · h) = Φ(y · h) = Φ(y) · h = y · u(y) · h`.
    have hyh := (op_holonomyGauge_smul hA hA' (op h • y)).trans
      ((holonomyGaugeMap_op_smul hA hA' hhol y h).trans
        (congrArg (op h • ·) (op_holonomyGauge_smul hA hA' y).symm))
    rw [smul_smul, smul_smul, ← op_mul, ← op_mul, op_smul_eq_op_smul_iff] at hyh
    rw [mul_assoc, ← hyh, inv_mul_cancel_left]

/-- **Connections with conjugate holonomies are gauge equivalent.** Let `A` and `A'` be connection
forms over a connected finite-dimensional base without boundary, and `g ∈ G`. If, for every `C²`
loop `γ` at the base point of `x₀`, the holonomy of `A'` based at `x₀` is the conjugate
`g⁻¹ hol^A_(x₀)(γ) g` of the holonomy of `A`, then there is a gauge function `u` with `u(x₀) = g`
and `A' = u⁻¹ • A`, the pullback of `A` along `x ↦ x · u(x)`. -/
theorem IsConnectionForm.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq :
    ∃ u : gaugeGroup G P IB IG, (u : ManifoldTotalSpace G P → G) x₀ = g ∧ u⁻¹ • A = A' := by
  set u : gaugeGroup G P IB IG := ⟨_, holonomyGauge_mem_gaugeGroup hA hA' hhol⟩
  have hΦ : gaugeMap (u : ManifoldTotalSpace G P → G) = holonomyGaugeMap A A' x₀ g :=
    funext fun y ↦ (gaugeMap_apply _ y).trans (op_holonomyGauge_smul hA hA' y)
  refine ⟨u, op_smul_eq_op_smul_iff.1
    ((op_holonomyGauge_smul hA hA' x₀).trans (holonomyGaugeMap_self hA hA' hhol)), ?_⟩
  rw [inv_smul_eq_mpullback]
  refine hA'.smoothForm_ext (fun x v hv ↦ ?_) fun x ξ ↦ ?_
  · -- On `A'`-horizontal vectors both forms vanish.
    rw [SmoothForm.mpullback_apply_one, hΦ, mem_horizontalDistribution.1 hv]
    exact mem_horizontalDistribution.1 (mfderiv_holonomyGaugeMap_mem hA hA' hhol hv)
  · -- On vertical vectors both are connection forms.
    rw [(hA.mpullback_gaugeMap u.property).apply_rightFundamentalVectorField,
      hA'.apply_rightFundamentalVectorField]

omit hhol in
/-- **Gauge equivalence and holonomy.** Over a connected finite-dimensional base without boundary,
two connection forms satisfy `A' = u⁻¹ • A` for a gauge function `u` with `u(x₀) = g` exactly when,
for every `C²` loop `γ` at the base point of `x₀`, the holonomy of `A'` based at `x₀` is the
conjugate `g⁻¹ hol^A_(x₀)(γ) g` of the holonomy of `A`. -/
theorem IsConnectionForm.exists_apply_eq_and_inv_smul_eq_iff :
    (∃ u : gaugeGroup G P IB IG, (u : ManifoldTotalSpace G P → G) x₀ = g ∧ u⁻¹ • A = A') ↔
      ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ → γ t = γ s →
        holonomy A' γ s t x₀ = g⁻¹ * holonomy A γ s t x₀ * g :=
  ⟨fun ⟨_, hu, huA⟩ ↦ holonomy_eq_of_inv_smul_eq hA hu huA,
    fun hhol ↦ hA.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq hA' hhol⟩

/-! ### The moduli spaces of flat connections -/

omit hA hA' hhol

variable [FiniteDimensional ℝ EG] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- **Points of the moduli space of flat connections through holonomy.** Over a connected
finite-dimensional base without boundary, two flat connections define the same point of the
moduli space of flat connections exactly when their holonomies based at a point `x₀` are
conjugate by one element of `G`, along every `C²` loop at the base point of `x₀`. -/
theorem flatModuli_mk_eq_mk_iff (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (x₀ : ManifoldTotalSpace G P) (A A' : flatConnectionForms G P IB IG hβ) :
    (Quotient.mk'' A : flatModuli G P IB IG hβ) = Quotient.mk'' A' ↔
      ∃ g : G, ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ →
        γ t = γ s →
          holonomy (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t x₀ =
            g⁻¹ * holonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t x₀ *
              g := by
  have hA := ((mem_flatConnectionForms_iff hβ).mp A.property).1
  have hA' := ((mem_flatConnectionForms_iff hβ).mp A'.property).1
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u : ManifoldTotalSpace G P → G) x₀, (hA.exists_apply_eq_and_inv_smul_eq_iff hA').1
      ⟨u, rfl, ?_⟩⟩
    rw [← hu]
    exact (congrArg _ (SubMulAction.val_smul _ _)).trans (inv_smul_smul _ _)
  · rintro ⟨g, hg⟩
    obtain ⟨u, -, huA⟩ := hA.exists_apply_eq_and_inv_smul_eq_of_holonomy_eq hA' hg
    exact ⟨u, Subtype.ext ((SubMulAction.val_smul _ _).trans (by rw [← huA, smul_inv_smul]))⟩

/-- **Points of the framed moduli space through holonomy.** Over a connected finite-dimensional
base without boundary, two flat connections define the same point of the framed moduli space at
`x₀`, flat connections modulo the gauge functions with `u(x₀) = 1`, exactly when they have the same
holonomies based at `x₀` along every `C²` loop at the base point of `x₀`. -/
theorem framedFlatModuli_mk_eq_mk_iff (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (x₀ : ManifoldTotalSpace G P) (A A' : flatConnectionForms G P IB IG hβ) :
    (Quotient.mk'' A : framedFlatModuli IB IG hβ x₀) = Quotient.mk'' A' ↔
      ∀ (γ : ℝ → B) (s t : ℝ), ContMDiff 𝓘(ℝ, ℝ) IB 2 γ → γ s = proj G P x₀ → γ t = γ s →
        holonomy (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t x₀ =
          holonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) γ s t x₀ := by
  have hA := ((mem_flatConnectionForms_iff hβ).mp A.property).1
  have hA' := ((mem_flatConnectionForms_iff hβ).mp A'.property).1
  have hiff := hA.exists_apply_eq_and_inv_smul_eq_iff hA' (x₀ := x₀) (g := 1)
  simp only [inv_one, one_mul, mul_one] at hiff
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff, ← hiff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, mem_basedGaugeGroup_iff.mp u.property, ?_⟩
    rw [← hu]
    exact (congrArg _ (SubMulAction.val_smul _ _)).trans (inv_smul_smul _ _)
  · rintro ⟨u, hu1, huA⟩
    exact ⟨⟨u, mem_basedGaugeGroup_iff.mpr hu1⟩,
      Subtype.ext ((SubMulAction.val_smul _ _).trans (by rw [← huA, smul_inv_smul]))⟩

end PrincipalBundle

end TauCeti
