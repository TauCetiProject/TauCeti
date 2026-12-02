/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Section
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge
public import TauCeti.Topology.VectorBundle.Associated.Basic

/-!
# The gauge group acting on associated bundles

Let `P → B` be a principal `G`-bundle and `P ×_G F` the bundle associated with a left action of
`G` on `F` (`TauCeti.AssociatedBundle`). A gauge function `u : P → G`, equivariant for the
conjugation action `u (p · g) = g⁻¹ u(p) g` (`TauCeti.PrincipalBundle.gaugeGroup`), acts on each
fibre of `P ×_G F` by

`u • [p, v] = [p, u(p) • v]`

(`TauCeti.AssociatedBundle.gaugeGroup_smul_mk`). The formula does not depend on the frame `p`:
`[p · g, v] = [p, g • v]` is sent to `[p · g, u(p · g) • v] = [p, g g⁻¹ u(p) g • v]`. This is a
left action of the gauge group on every fibre
(`TauCeti.AssociatedBundle.instMulActionGaugeGroup`), hence on the sections of `P ×_G F`, pointwise.

The underlying fibre map `TauCeti.AssociatedBundle.gaugeSMul` is defined for every map
`u : P → G`, in the frame `p₀` with coordinate `1` in the preferred trivialization of `P` at the
base point. With that choice the action laws `gaugeSMul 1 = id` and
`gaugeSMul (u v) = gaugeSMul u ∘ gaugeSMul v` hold for all maps; the equivariance of `u` is what
makes `gaugeSMul u` independent of the frame (`TauCeti.AssociatedBundle.gaugeSMul_mk`).

**Sections as equivariant functions.** A section `σ` of `P ×_G F` is represented by the function
`φ_σ(p)` with `σ(b) = [p, φ_σ(p)]` (`TauCeti.AssociatedBundle.sectionFunction`). The gauge action
multiplies it pointwise, `φ_{u • σ}(p) = u(p) • φ_σ(p)`
(`TauCeti.AssociatedBundle.sectionFunction_gaugeGroup_smul`). Equivalently, it is the pullback of
`φ_σ` along the automorphism `Φ_{u⁻¹} : p ↦ p · u(p)⁻¹` of `P`
(`TauCeti.PrincipalBundle.gaugeMap`),

`φ_{u • σ} = φ_σ ∘ Φ_{u⁻¹}`

(`TauCeti.AssociatedBundle.sectionFunction_gaugeGroup_smul_eq_gaugeMap`), the left action
`f ↦ ρ(u) f = (Φ_{u⁻¹})^* f` on associated sections of Kolář–Michor–Slovák and Freed. It is the
action matching the left action `u · A = (Φ_{u⁻¹})^* A` on connection forms, for which the induced
covariant derivatives are covariant
(`TauCeti.AssociatedBundle.covariantDerivative_mpullback_gaugeMap_gaugeGroup_smul`, in
`TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge`).

**Linear representations.** If `G` acts linearly on a normed space `F`, each gauge function acts
linearly on the fibres of the associated vector bundle
(`TauCeti.AssociatedBundle.instDistribMulActionGaugeGroup`,
`TauCeti.AssociatedBundle.instSMulCommClassGaugeGroup`), since in a frame it is the linear map
`v ↦ u(p) • v`.

**Smoothness.** The gauge action preserves `C^n` sections, for `n ≤ ∞`
(`TauCeti.AssociatedBundle.contMDiff_gaugeGroup_smul`): the representing function of `u • σ` is
the product of the smooth gauge function and the representing function of `σ`.

## Main definitions

* `TauCeti.AssociatedBundle.gaugeSMul`: the fibre map `[p, v] ↦ [p, u(p) • v]` of a map `u`.
* `TauCeti.AssociatedBundle.instMulActionGaugeGroup`: the gauge group acts on each fibre of an
  associated bundle.
* `TauCeti.AssociatedBundle.instDistribMulActionGaugeGroup`: for a linear representation the action
  is additive, and it commutes with the scalars
  (`TauCeti.AssociatedBundle.instSMulCommClassGaugeGroup`).

## Main results

* `TauCeti.AssociatedBundle.gaugeGroup_smul_mk`: `u • [p, v] = [p, u(p) • v]` in every frame `p`.
* `TauCeti.AssociatedBundle.sectionFunction_gaugeGroup_smul_eq_gaugeMap`: the action on sections is
  the pullback of representing functions along `Φ_{u⁻¹}`.
* `TauCeti.AssociatedBundle.contMDiff_gaugeGroup_smul`: the action preserves `C^n` sections.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.14 (the gauge group and its action on associated bundles).
* D. S. Freed, *Classical Chern–Simons theory, Part 1*, Adv. Math. 113 (1995), equation (1.8)
  and §1 (gauge transformations acting on associated sections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.AssociatedBundle

variable {B G F : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

/-! ### The fibre map of a map into the structure group -/

/-- The fibre map of `P ×_G F` over `b` defined by a map `u` from the principal bundle to its
structure group: in the frame `p₀` with coordinate `1` in the preferred trivialization of `P` at
`b`, it sends `[p₀, v]` to `[p₀, u(p₀) • v]`. When `u` is equivariant for the conjugation action,
as gauge functions are, the same formula holds in every frame
(`TauCeti.AssociatedBundle.gaugeSMul_mk`), and this is the action of the gauge group
(`TauCeti.AssociatedBundle.instMulActionGaugeGroup`). -/
def gaugeSMul (u : ManifoldTotalSpace G P → G) {b : B} (w : AssociatedBundle G P F b) :
    AssociatedBundle G P F b :=
  let p := (FiberBundle.homeomorphAt G P b).symm 1
  mk G p (u (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) •
    (Equiv.ofBijective (mk G p) (mk_bijective p)).symm w)

/-- The fibre map of `u` in the frame used to define it. -/
private theorem gaugeSMul_mk_homeomorphAt_symm_one (u : ManifoldTotalSpace G P → G) {b : B}
    (v : F) :
    gaugeSMul u (mk G ((FiberBundle.homeomorphAt G P b).symm 1) v) =
      mk G ((FiberBundle.homeomorphAt G P b).symm 1)
        (u (ManifoldTotalSpace.homeomorph G P ⟨b, (FiberBundle.homeomorphAt G P b).symm 1⟩) • v) :=
  congrArg (fun v' ↦ mk G _ (_ • v'))
    ((Equiv.ofBijective _ (mk_bijective (F := F) _)).symm_apply_apply v)

/-- **The fibre map in an arbitrary frame.** For a map `u` equivariant for the conjugation action,
`u (x · g) = g⁻¹ u(x) g`, the fibre map of `u` sends `[p, v]` to `[p, u(p) • v]` for every point `p`
of the fibre of `P`. -/
theorem gaugeSMul_mk {u : ManifoldTotalSpace G P → G}
    (hu : ∀ (g : G) (x : ManifoldTotalSpace G P), u (op g • x) = g⁻¹ * u x * g) {b : B}
    (p : P b) (v : F) :
    gaugeSMul u (mk G p v) = mk G p (u (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) • v) := by
  -- Write `p = p₀ · g` in the frame `p₀` used to define the fibre map.
  obtain ⟨g, rfl⟩ : ∃ g : G, op g • (FiberBundle.homeomorphAt G P b).symm 1 = p :=
    ⟨_, PrincipalBundle.smul_division _ p⟩
  rw [mk_smul, gaugeSMul_mk_homeomorphAt_symm_one, mk_smul,
    ← ManifoldTotalSpace.smul_homeomorph (op g) ⟨b, (FiberBundle.homeomorphAt G P b).symm 1⟩, hu,
    smul_smul, smul_smul]
  congr 2
  group

/-- The constant map `1` gives the identity fibre map. -/
@[simp]
theorem gaugeSMul_one {b : B} (w : AssociatedBundle G P F b) :
    gaugeSMul (1 : ManifoldTotalSpace G P → G) w = w := by
  simp only [gaugeSMul, Pi.one_apply, one_smul]
  exact Equiv.ofBijective_apply_symm_apply _ _ w

/-- The fibre maps of maps into the structure group compose as a left action:
`gaugeSMul (u v) = gaugeSMul u ∘ gaugeSMul v`. -/
theorem gaugeSMul_mul (u v : ManifoldTotalSpace G P → G) {b : B} (w : AssociatedBundle G P F b) :
    gaugeSMul (u * v) w = gaugeSMul u (gaugeSMul v w) := by
  simp only [gaugeSMul, Equiv.ofBijective_symm_apply_apply, Pi.mul_apply, mul_smul]

/-! ### The action of the gauge group -/

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [LieGroup IG ∞ G]

/-- **The gauge group acts on the fibres of an associated bundle**, by
`u • [p, v] = [p, u(p) • v]` (`TauCeti.AssociatedBundle.gaugeGroup_smul_mk`). Through the
pointwise action it acts on the sections of the associated bundle. -/
instance instMulActionGaugeGroup (b : B) :
    MulAction (PrincipalBundle.gaugeGroup G P IB IG) (AssociatedBundle G P F b) where
  smul u w := gaugeSMul (u : ManifoldTotalSpace G P → G) w
  one_smul := gaugeSMul_one
  mul_smul u v := gaugeSMul_mul (u : ManifoldTotalSpace G P → G) v

/-- The action of a gauge function on the fibres is its fibre map. -/
theorem gaugeGroup_smul_def (u : PrincipalBundle.gaugeGroup G P IB IG) {b : B}
    (w : AssociatedBundle G P F b) : u • w = gaugeSMul (u : ManifoldTotalSpace G P → G) w :=
  (rfl)

/-- **The gauge action on classes**: `u • [p, v] = [p, u(p) • v]` for every point `p` of the
fibre of `P`. -/
@[simp]
theorem gaugeGroup_smul_mk (u : PrincipalBundle.gaugeGroup G P IB IG) {b : B} (p : P b)
    (v : F) :
    u • mk G p v =
      mk G p ((u : ManifoldTotalSpace G P → G) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) • v) :=
  gaugeSMul_mk (PrincipalBundle.apply_op_smul_of_mem_gaugeGroup u.property) p v

/-- **The representing function of a gauge-transformed section**: if `σ = [p, φ(p)]`, then
`u • σ = [p, u(p) • φ(p)]`. -/
@[simp]
theorem sectionFunction_gaugeGroup_smul (u : PrincipalBundle.gaugeGroup G P IB IG)
    (σ : ∀ b, AssociatedBundle G P F b) {b : B} (p : P b) :
    sectionFunction (u • σ) ⟨b, p⟩ =
      (u : ManifoldTotalSpace G P → G) (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) •
        sectionFunction σ ⟨b, p⟩ := by
  rw [sectionFunction_eq_iff, Pi.smul_apply, ← mk_sectionFunction σ p, gaugeGroup_smul_mk]

/-- **The gauge action on sections is the pullback along `Φ_{u⁻¹}`.** The representing function
of `u • σ` is that of `σ` composed with the automorphism `Φ_{u⁻¹} : x ↦ x · u(x)⁻¹` of the
principal bundle (`TauCeti.PrincipalBundle.gaugeMap`): `φ_{u • σ} = φ_σ ∘ Φ_{u⁻¹}`. This is the
left action `f ↦ (Φ_{u⁻¹})^* f` on associated sections. -/
theorem sectionFunction_gaugeGroup_smul_eq_gaugeMap (u : PrincipalBundle.gaugeGroup G P IB IG)
    (σ : ∀ b, AssociatedBundle G P F b) (x : ManifoldTotalSpace G P) :
    sectionFunction (u • σ) ((ManifoldTotalSpace.homeomorph G P).symm x) =
      sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm
        (PrincipalBundle.gaugeMap (↑u⁻¹ : ManifoldTotalSpace G P → G) x)) := by
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  rw [Homeomorph.symm_apply_apply, sectionFunction_gaugeGroup_smul, PrincipalBundle.gaugeMap_apply,
    ManifoldTotalSpace.smul_homeomorph, Homeomorph.symm_apply_apply, sectionFunction_smul,
    Subgroup.coe_inv, Pi.inv_apply, inv_inv]

/-! ### Linear representations -/

section Linear

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [DistribMulAction G V] [SMulCommClass G 𝕜 V] [ContinuousSMul G V]

/-- **For a linear representation, the gauge group acts additively** on the fibres of the
associated vector bundle: in a frame `p` the action of `u` is the linear map `v ↦ u(p) • v`. -/
instance instDistribMulActionGaugeGroup (b : B) :
    DistribMulAction (PrincipalBundle.gaugeGroup G P IB IG) (AssociatedBundle G P V b) where
  __ := instMulActionGaugeGroup b
  smul_zero u := by
    rw [← mk_zero (G := G) ((FiberBundle.homeomorphAt G P b).symm 1), gaugeGroup_smul_mk,
      smul_zero]
  smul_add u w w' := by
    obtain ⟨v, rfl⟩ := (mk_bijective (G := G) ((FiberBundle.homeomorphAt G P b).symm 1)).2 w
    obtain ⟨v', rfl⟩ := (mk_bijective (G := G) ((FiberBundle.homeomorphAt G P b).symm 1)).2 w'
    rw [← mk_add, gaugeGroup_smul_mk, gaugeGroup_smul_mk, gaugeGroup_smul_mk, smul_add, mk_add]

/-- **For a linear representation, the gauge action commutes with the scalars**, so each gauge
function acts on the fibres of the associated vector bundle by linear maps. -/
instance instSMulCommClassGaugeGroup (b : B) :
    SMulCommClass (PrincipalBundle.gaugeGroup G P IB IG) 𝕜 (AssociatedBundle G P V b) where
  smul_comm u r w := by
    obtain ⟨v, rfl⟩ := (mk_bijective (G := G) ((FiberBundle.homeomorphAt G P b).symm 1)).2 w
    rw [← mk_smul_scalar, gaugeGroup_smul_mk, gaugeGroup_smul_mk, smul_comm, mk_smul_scalar]

end Linear

/-- **The gauge action preserves `C^n` sections**, for `n ≤ ∞`, in the charts of the associated
bundle through the fibre: the representing function of `u • σ` is the product of the smooth gauge
function and the representing function of `σ`. -/
theorem contMDiff_gaugeGroup_smul {EF HF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [ChartedSpace HF F] {n : ℕ∞ω}
    [ContMDiffSMul IG IF n G F] (hn : n ≤ ∞) (u : PrincipalBundle.gaugeGroup G P IB IG)
    {σ : ∀ b, AssociatedBundle G P F b}
    (hσ : ContMDiff IB (IB.prod IF) n fun b ↦
      ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, σ b⟩) :
    ContMDiff IB (IB.prod IF) n fun b ↦
      ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F) ⟨b, (u • σ) b⟩ := by
  have : LieGroup IG n G := LieGroup.of_le hn
  rw [← contMDiff_sectionFunction_iff (IG := IG)]
  refine (((PrincipalBundle.contMDiff_of_mem_gaugeGroup u.property).of_le hn).smul
    (contMDiff_sectionFunction (IG := IG) σ hσ)).congr fun x ↦ ?_
  obtain ⟨⟨b, p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective x
  simp only [Pi.smul_apply', Homeomorph.symm_apply_apply, sectionFunction_gaugeGroup_smul]

end TauCeti.AssociatedBundle
