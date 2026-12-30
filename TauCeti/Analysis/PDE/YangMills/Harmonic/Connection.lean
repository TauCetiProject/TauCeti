/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Harmonic.Basic
public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.SmulAdd
import TauCeti.Analysis.PDE.YangMills.Harmonic.GaugeInvariance

/-!
# Harmonic Yang–Mills connections on rough bundles

A rough connection on an open set `X`, given by local potentials `A i` on the members `U i` of a
cover, is **harmonic Yang–Mills** if every `A i` is a harmonic potential on `U i`
(`TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsHarmonicYangMills`). In dimension `d ≥ 4` the
equation is local and gauge invariant, so this does not depend on the cover or on the local
trivializations: it is invariant under refinements of the cover and under equivalence of rough
connections. It is also invariant under the pullbacks along `x ↦ c x + b`, and flat connections are
harmonic.

## Main declarations

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `ConnectionOn.IsHarmonicYangMills`: harmonic rough connections.
* `ConnectionOn.isHarmonicYangMills_refine_iff`: independence of the cover.
* `ConnectionOn.IsTransport.isHarmonicYangMills_iff`,
  `RoughConnection.IsEquivalent.isHarmonicYangMills_iff`: gauge invariance.
* `RoughConnection.isHarmonicYangMills_ofPotential_iff`: agreement with the equation for global
  potentials.
* `ConnectionOn.IsHarmonicYangMills.compSmulAdd`: translations and dilations.
* `ConnectionOn.isHarmonicYangMills_of_ae_curvatureNorm_eq_zero`: flat connections are harmonic.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

open MeasureTheory Module Set TopologicalSpace ClosedSubgroup

namespace TauCeti.CompactMatrixStructureGroup

universe w₁ w₂ w

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  {X Y : Opens E} {μ : Measure E}

namespace ConnectionOn

variable {P : RoughBundle.{w₁} S.group X μ} {Q : RoughBundle.{w₂} S.group X μ}
  {D : S.ConnectionOn P} {D' : S.ConnectionOn Q}

/-- A rough connection is **harmonic Yang–Mills** if each of its local potentials satisfies the weak
Yang–Mills equation on its member of the cover. -/
def IsHarmonicYangMills (D : S.ConnectionOn P) : Prop :=
  ∀ i, S.IsHarmonicYangMills (P.cover i) (D.potential i) μ

/-- The constructor-and-eliminator form of
`TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsHarmonicYangMills`. -/
theorem isHarmonicYangMills_iff :
    D.IsHarmonicYangMills ↔ ∀ i, S.IsHarmonicYangMills (P.cover i) (D.potential i) μ :=
  Iff.rfl

variable [BorelSpace E]

/-- A harmonic connection is harmonic on every refinement of the cover, or of its trace on a smaller
open set. -/
theorem IsHarmonicYangMills.refine (h : D.IsHarmonicYangMills) {κ : Type w} (r : κ → P.ι)
    (W : κ → Opens E) (hW : ∀ k, W k ≤ P.cover (r k)) (hY : ⨆ k, W k = Y) :
    (D.refine r W hW hY).IsHarmonicYangMills :=
  fun k => (h (r k)).mono (hW k)

/-- Harmonic connections restrict to smaller open sets. -/
theorem IsHarmonicYangMills.restrict (h : D.IsHarmonicYangMills) (hY : Y ≤ X) :
    (D.restrict hY).IsHarmonicYangMills :=
  h.refine _ _ _ _

variable [μ.IsAddHaarMeasure]

/-- **Harmonicity does not depend on the bundle within its equivalence class**: in dimension
`d ≥ 4`, a transport of a harmonic connection along an isomorphism of rough bundles is harmonic. -/
theorem IsTransport.isHarmonicYangMills {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q}
    (hf : D.IsTransport f D') (hd : 4 ≤ finrank ℝ E) (h : D.IsHarmonicYangMills) :
    D'.IsHarmonicYangMills := by
  intro a
  -- The member `a` of the cover of `Q` is covered by its intersections with the common refinement.
  have hcover : ⨆ k, Q.cover a ⊓ f.cover k = Q.cover a := by
    rw [← inf_iSup_eq, f.iSup_cover, inf_eq_left]
    exact Q.cover_le a
  rw [← hcover, isHarmonicYangMills_iSup_iff (by omega)]
  intro k
  have hk : S.IsHarmonicYangMills (f.cover k) (D'.potential (f.right k)) μ :=
    (isTransport_iff.1 hf k).isHarmonicYangMills (f.memWkpLoc_gauge k) hd
      ((h (f.left k)).mono (f.cover_le_left k))
  have hle : Q.cover a ⊓ f.cover k ≤ Q.cover a ⊓ Q.cover (f.right k) :=
    inf_le_inf_left _ (f.cover_le_right k)
  exact ((D'.isGaugeTransformOn a (f.right k)).mono hle).isHarmonicYangMills
    ((Q.memWkpLoc_transition a (f.right k)).mono hle) hd (hk.mono inf_le_right)

/-- **Gauge invariance**: in dimension `d ≥ 4`, a connection is harmonic exactly when its transports
along isomorphisms of rough bundles are. -/
theorem IsTransport.isHarmonicYangMills_iff {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q}
    (hf : D.IsTransport f D') (hd : 4 ≤ finrank ℝ E) :
    D'.IsHarmonicYangMills ↔ D.IsHarmonicYangMills :=
  ⟨(hf.symm (by omega)).isHarmonicYangMills hd, hf.isHarmonicYangMills hd⟩

/-- **Independence of the cover**: in dimension `d ≥ 4`, a connection is harmonic exactly when it is
harmonic on a refinement of the cover. -/
theorem isHarmonicYangMills_refine_iff (D : S.ConnectionOn P) (hd : 4 ≤ finrank ℝ E) {κ : Type w}
    (r : κ → P.ι) (W : κ → Opens E) (hW : ∀ k, W k ≤ P.cover (r k)) (hX : ⨆ k, W k = X) :
    (D.refine r W hW hX).IsHarmonicYangMills ↔ D.IsHarmonicYangMills :=
  (D.isTransport_refine r W hW hX).isHarmonicYangMills_iff hd

/-- **Translations and dilations**: the pullback of a harmonic connection along `x ↦ c x + b`, for
`c ≠ 0`, is harmonic. -/
theorem IsHarmonicYangMills.compSmulAdd (h : D.IsHarmonicYangMills) {c : ℝ} (hc : c ≠ 0) (b : E) :
    (D.compSmulAdd hc b).IsHarmonicYangMills :=
  fun i => ((h i).comp_add_right (mapsTo_add_right_comap_smulAddMap_one ℝ _ b)).dilate
    (mapsTo_smul_comap_smulAddMap_one fun _ => (P.mem_cover_compSmulAdd hc b).1)

/-- **Flat connections are harmonic**: a rough connection whose curvature vanishes almost everywhere
on `X` is harmonic Yang–Mills. -/
theorem isHarmonicYangMills_of_ae_curvatureNorm_eq_zero (hd : 3 ≤ finrank ℝ E)
    (h : ∀ᵐ x ∂μ, x ∈ X → D.curvatureNorm hd x = 0) : D.IsHarmonicYangMills := by
  intro i
  obtain ⟨F, hF⟩ := (D.isRoughPotential i).exists_hasCurvatureOn
  have hF0 : F =ᵐ[μ.restrict (P.cover i)] 0 := by
    refine (ae_restrict_iff' (P.cover i).isOpen.measurableSet).2 ?_
    filter_upwards [h, D.ae_curvatureNorm_eq hd hF] with x hx hxF hi
    have h0 := (Real.sqrt_eq_zero (mul_nonneg (by norm_num)
      (F x).bilinearHilbertSchmidtEnergy_nonneg)).1 ((hxF hi).symm.trans (hx (P.cover_le i hi)))
    have hsq := (F x).sq_norm_le_bilinearHilbertSchmidtEnergy
    have h1 : ‖F x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have h2 : ‖F x‖ = 0 := by simpa using h1
    exact (ContinuousLinearMap.opNorm_zero_iff _).1 h2
  exact (hF.congr_ae_curvature hF0).isHarmonicYangMills (D.isRoughPotential i)

end ConnectionOn

namespace RoughConnection

variable [BorelSpace E] [μ.IsAddHaarMeasure] {A : E → E →L[ℝ] S.NormedLieAlgebra}

/-- **Equivalent rough connections are harmonic simultaneously**, in dimension `d ≥ 4`. -/
theorem IsEquivalent.isHarmonicYangMills_iff {D : RoughConnection.{w₁} S X μ}
    {D' : RoughConnection.{w₂} S X μ} (h : D.IsEquivalent D') (hd : 4 ≤ finrank ℝ E) :
    D'.connection.IsHarmonicYangMills ↔ D.connection.IsHarmonicYangMills :=
  let ⟨_, hf⟩ := isEquivalent_iff.1 h
  hf.isHarmonicYangMills_iff hd

/-- The connection of a global potential is harmonic exactly when the potential is. -/
@[simp]
theorem isHarmonicYangMills_ofPotential_iff (hA : S.IsRoughPotential X A μ) :
    (ofPotential.{w} hA).connection.IsHarmonicYangMills ↔ S.IsHarmonicYangMills X A μ :=
  ⟨fun h => h PUnit.unit, fun h _ => h⟩

end RoughConnection

end TauCeti.CompactMatrixStructureGroup
