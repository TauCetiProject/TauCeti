/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.FlatChart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Taming
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Taming primitives of a totally real submanifold

Let `J` be a field of endomorphisms of a finite-dimensional real normed space `W`, and `L` a subset
of `W` with a flat chart at each point of a compact set `S ⊆ L`, so that `L` is a maximal totally
real submanifold near `S`. There is a one-form `β` on `W`, bounded by a multiple of the distance to
`L`, whose exterior derivative tames `J` near `S`: `c ‖v‖² ≤ dβ_q(v, J q v)` for some `c > 0` and
all `q` in a thickening of `S` (`TauCeti.exists_tamingPrimitive`). By Stokes' formula such a `β`
bounds the energy of a `J`-holomorphic half-disc with boundary on `L`, near the submanifold, by the
square of the length of its boundary arc. No symplectic form is given, and `L` is not assumed to be
Lagrangian for one: `dβ` is a symplectic form near `S`, taming `J`, for which `L` is Lagrangian.

When `L` is orthogonal to its image `J T L` for an inner product on `W`, the tube primitive
`TauCeti.tubePrimitive` has these properties. The form here needs no compatibility of `J` with a
metric.

**Proof.** On the Euclidean product `V × V` the one-form `-⟪y, dx⟫` vanishes along the zero section,
and its exterior derivative is the standard symplectic form, which satisfies `ω₀(v, J₀ v) = ‖v‖²`.
Its pullback `β_e` by the inverse of a flat chart `e` vanishes along `L`, and
`dβ_e(v, J v) = ‖De⁻¹ v‖²` at the points of `L`. If `χ` is a cutoff function, then
`d(χ β_e) = χ dβ_e` along `L`, because `β_e` vanishes there. So the sum of the forms `χ β_e` over
finitely many flat charts covering `S` tames `J` along `S`, and therefore near `S`. It is `C¹` with
compact support, hence Lipschitz, and it vanishes along `L`, which bounds it by the distance to `L`.

## Main results

* `TauCeti.exists_tamingPrimitive`: existence of the form `β`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.5 (the isoperimetric inequality for totally real
  boundary conditions).
-/

public section

open Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {J : W → W →L[ℝ] W} {L S Ω : Set W} {ℓ : ℕ∞}

/-! ### The primitive in one flat chart -/

variable (V) in
/-- The covector field `(x, y) ↦ -⟪y, dx⟫` on the Euclidean product, as a linear map. Its exterior
derivative is the standard symplectic form, and it vanishes along the zero section. This is the
coordinate formula, linear in the base point, of the normal primitive
`TauCeti.IsMaximalTotallyReal.normalPrimitive` of the zero section for the product structure. -/
private noncomputable def stdPrimitive :
    WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) →L[ℝ] ℝ :=
  -((innerSL ℝ).bilinearComp (WithLp.sndL 2 ℝ V V) (WithLp.fstL 2 ℝ V V))

/-- The coordinate formula for the standard primitive. -/
private theorem stdPrimitive_apply (a b : WithLp 2 (V × V)) :
    stdPrimitive V a b = -⟪a.snd, b.fst⟫ := by
  simp [stdPrimitive]

/-- The value `dB_y(v, J y v)` of the exterior derivative of a field `B` of covectors. -/
private noncomputable def tamingValue (J : W → W →L[ℝ] W) (B : W → W →L[ℝ] ℝ) (y v : W) : ℝ :=
  fderiv ℝ B y v (J y v) - fderiv ℝ B y (J y v) v

/-- A `C¹` field of covectors of compact support which vanishes along `L`, and whose exterior
derivative is nonnegative on the complex lines of `J` at the points of `L`, and positive at the
points of `S` which lie on `L`. -/
private structure IsTamingField (J : W → W →L[ℝ] W) (L S : Set W) (B : W → W →L[ℝ] ℝ) : Prop where
  contDiff : ContDiff ℝ 1 B
  hasCompactSupport : HasCompactSupport B
  eq_zero : ∀ y ∈ L, B y = 0
  nonneg : ∀ y ∈ L, ∀ v, 0 ≤ tamingValue J B y v
  pos : ∀ y ∈ L ∩ S, ∀ v, v ≠ 0 → 0 < tamingValue J B y v

/-- Taming fields for two sets add up to a taming field for their union. -/
private theorem IsTamingField.add {S' : Set W} {B B' : W → W →L[ℝ] ℝ} (h : IsTamingField J L S B)
    (h' : IsTamingField J L S' B') : IsTamingField J L (S ∪ S') (B + B') := by
  have hadd (y v : W) :
      tamingValue J (B + B') y v = tamingValue J B y v + tamingValue J B' y v := by
    rw [tamingValue, fderiv_add (h.contDiff.differentiable one_ne_zero y)
      (h'.contDiff.differentiable one_ne_zero y)]
    simp [tamingValue]
    ring
  refine ⟨h.contDiff.add h'.contDiff, h.hasCompactSupport.add h'.hasCompactSupport,
    fun y hy ↦ by simp [h.eq_zero y hy, h'.eq_zero y hy],
    fun y hy v ↦ hadd y v ▸ add_nonneg (h.nonneg y hy v) (h'.nonneg y hy v), ?_⟩
  rintro y ⟨hy, hyS | hyS⟩ v hv
  · exact hadd y v ▸ add_pos_of_pos_of_nonneg (h.pos y ⟨hy, hyS⟩ v hv) (h'.nonneg y hy v)
  · exact hadd y v ▸ add_pos_of_nonneg_of_pos (h.nonneg y hy v) (h'.pos y ⟨hy, hyS⟩ v hv)

/-- In a flat chart `e`, cut off by a function `χ`, the pullback of the standard primitive by `e⁻¹`
satisfies `dB_y(v, J y v) = χ y ‖De⁻¹_y v‖²` at the points `y` of `L`. -/
private theorem IsTotallyRealFlatChart.tamingValue_smul_stdPrimitive
    {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W} (he : IsTotallyRealFlatChart ℓ J L e)
    (hℓ : 1 ≤ ℓ) {χ : W → ℝ} {y : W} (hχ : DifferentiableAt ℝ χ y) (hy : y ∈ e.target)
    (hyL : y ∈ L) (v : W) :
    tamingValue J (fun q ↦ χ q • (stdPrimitive V (e.symm q)).comp (fderiv ℝ e.symm q)) y v =
      χ y * ‖fderiv ℝ e.symm y v‖ ^ 2 := by
  have h2 : (2 : WithTop ℕ∞) ≤ ℓ + 1 := by
    rw [← one_add_one_eq_two]
    gcongr
    exact_mod_cast hℓ
  have hcd : ContDiffAt ℝ 2 e.symm y :=
    (he.contDiffOn_symm.of_le h2).contDiffAt (e.open_target.mem_nhds hy)
  have hsnd : (e.symm y).snd = 0 := (he.mem_iff hy).1 hyL
  have hzero : stdPrimitive V (e.symm y) = 0 := by
    ext b
    simp [stdPrimitive_apply, hsnd]
  have hd := hχ.hasFDerivAt.smul (((stdPrimitive V).hasFDerivAt.comp y
    (hcd.differentiableAt two_ne_zero).hasFDerivAt).clm_comp
      ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt)
  -- The derivative of `e⁻¹` intertwines `J y` with the standard structure.
  have hJ : fderiv ℝ e.symm y (J y v) =
      AlmostComplexStructure.productL2 V (fderiv ℝ e.symm y v) := by
    rw [← he.pullbackEnd_apply_of_snd_eq_zero _ (e.map_target hy) hsnd,
      OpenPartialHomeomorph.pullbackEnd_apply, e.right_inv hy,
      e.fderiv_apply_fderiv_symm_apply hy (he.differentiableAt (e.map_target hy))
        (he.differentiableAt_symm hy)]
  rw [tamingValue, show fderiv ℝ (fun q ↦ χ q •
    (stdPrimitive V (e.symm q)).comp (fderiv ℝ e.symm q)) y = _ from hd.fderiv]
  simp [hzero, hJ, stdPrimitive_apply, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  ring

variable [FiniteDimensional ℝ W]

/-- A taming field near one point, supported in a flat chart. -/
private theorem IsTotallyRealFlatChart.exists_isTamingField
    {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W} (he : IsTotallyRealFlatChart ℓ J L e)
    (hℓ : 1 ≤ ℓ) {p : W} (hp : p ∈ e.target) :
    ∃ N ∈ 𝓝 p, ∃ B, IsTamingField J L N B := by
  obtain ⟨χ, hχe, hχc, hχ, hχ01, hχp⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (e.open_target.mem_nhds hp)
  have h2 : (1 + 1 : WithTop ℕ∞) ≤ ℓ + 1 := by
    gcongr
    exact_mod_cast hℓ
  have hstd : ContDiff ℝ 1 (fun x ↦ stdPrimitive V x) := by fun_prop
  have hs : ContDiffOn ℝ 1 e.symm e.target := he.contDiffOn_symm.of_le (le_self_add.trans h2)
  have hB : ContDiffOn ℝ 1 (fun q ↦ (stdPrimitive V (e.symm q)).comp (fderiv ℝ e.symm q))
      e.target :=
    ContDiffOn.clm_comp (g := fun q ↦ stdPrimitive V (e.symm q))
      (hstd.comp_contDiffOn hs)
      (he.contDiffOn_symm.fderiv_of_isOpen e.open_target h2)
  have hχ0 (y : W) : 0 ≤ χ y := (hχ01 (mem_range_self y)).1
  set B := fun q ↦ χ q • (stdPrimitive V (e.symm q)).comp (fderiv ℝ e.symm q) with hBdef
  have hval (y : W) (hy : y ∈ e.target) (hyL : y ∈ L) (v : W) :
      tamingValue J B y v = χ y * ‖fderiv ℝ e.symm y v‖ ^ 2 :=
    he.tamingValue_smul_stdPrimitive hℓ (hχ.differentiable one_ne_zero y) hy hyL v
  have hsupp : tsupport B ⊆ tsupport χ := closure_mono fun q hq hq0 ↦ hq (by simp [hBdef, hq0])
  refine ⟨{y | 0 < χ y}, (isOpen_lt continuous_const hχ.continuous).mem_nhds (by simp [hχp]), B,
    hB.contDiff_smul_of_tsupport_subset e.open_target hχ.contDiffOn hχe,
    hχc.mono' (subset_closure.trans hsupp), fun y hy ↦ ?_, fun y hy v ↦ ?_, fun y hy v hv ↦ ?_⟩
  · by_cases hyt : y ∈ e.target
    · ext b
      simp [hBdef, stdPrimitive_apply, (he.mem_iff hyt).1 hy]
    · simp [hBdef, image_eq_zero_of_notMem_tsupport fun h ↦ hyt (hχe h)]
  · by_cases hyt : y ∈ e.target
    · rw [hval y hyt hy]
      exact mul_nonneg (hχ0 y) (sq_nonneg _)
    · have : fderiv ℝ B y = 0 := fderiv_of_notMem_tsupport ℝ fun h ↦ hyt (hχe (hsupp h))
      simp [tamingValue, this]
  · have hyt : y ∈ e.target := hχe (subset_closure (ne_of_gt hy.2))
    rw [hval y hyt hy.1]
    refine mul_pos hy.2 (pow_pos (norm_pos_iff.2 fun h ↦ hv ?_) 2)
    rw [← e.fderiv_apply_fderiv_symm_apply hyt (he.differentiableAt (e.map_target hyt))
      (he.differentiableAt_symm hyt) v, h, map_zero]

/-- **Taming primitives of a totally real submanifold.** Let `J` be a continuous field of
endomorphisms on an open subset `Ω` of a finite-dimensional real normed space, and `L` a set with a
flat chart of class `C^(ℓ+1)`, `1 ≤ ℓ`, at each point of a compact set `S ⊆ L ∩ Ω`. There is a `C¹`
one-form `β` with

* `‖β_q‖ ≤ C dist(q, L)` for all `q`; in particular `β` vanishes along `L`;
* `c ‖v‖² ≤ dβ_q(v, J q v)` for some `c > 0`, all `q` in a closed thickening of `S` inside `Ω`, and
  all `v`. -/
theorem exists_tamingPrimitive (hℓ : 1 ≤ ℓ) (hS : IsCompact S) (hSL : S ⊆ L) (hΩ : IsOpen Ω)
    (hSΩ : S ⊆ Ω) (hJ : ContinuousOn J Ω)
    (hchart : ∀ p ∈ S, ∃ e : OpenPartialHomeomorph (WithLp 2 (V × V)) W,
      p ∈ e.target ∧ IsTotallyRealFlatChart ℓ J L e) :
    ∃ β : W → W [⋀^Fin 1]→L[ℝ] ℝ, ContDiff ℝ 1 β ∧
      (∃ C ≥ 0, ∀ q, ‖β q‖ ≤ C * infDist q L) ∧
      ∃ δ > 0, cthickening δ S ⊆ Ω ∧
        ∃ c > 0, ∀ q ∈ cthickening δ S, ∀ v, c * ‖v‖ ^ 2 ≤ extDeriv β q ![v, J q v] := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · obtain rfl := subset_empty_iff.1 hSL
    exact ⟨0, contDiff_const, ⟨0, le_rfl, by simp⟩, 1, one_pos, by simp, 1, one_pos, by simp⟩
  -- Add up the taming fields of finitely many flat charts covering `S`.
  obtain ⟨B, hB⟩ : ∃ B, IsTamingField J L S B := by
    refine hS.induction_on (p := fun S ↦ ∃ B, IsTamingField J L S B) ⟨0, contDiff_const, .zero,
      fun _ _ ↦ rfl, by simp [tamingValue], by simp⟩ ?_ ?_ fun p hp ↦ ?_
    · rintro S T hST ⟨B, hB⟩
      exact ⟨B, hB.contDiff, hB.hasCompactSupport, hB.eq_zero, hB.nonneg,
        fun y hy ↦ hB.pos y ⟨hy.1, hST hy.2⟩⟩
    · rintro S T ⟨B, hB⟩ ⟨B', hB'⟩
      exact ⟨B + B', hB.add hB'⟩
    · obtain ⟨e, hpe, he⟩ := hchart p hp
      obtain ⟨N, hN, hB⟩ := he.exists_isTamingField hℓ hpe
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hB⟩
  obtain ⟨δ, hδ, hδΩ, hc⟩ := hS.exists_pos_cthickening_subset_forall_mul_norm_sq_le_extDeriv hΩ hSΩ
    hB.contDiff.contDiffOn hJ fun y hy v hv ↦ by
      rw [extDeriv_ofSubsingletonLIE_apply_pair]
      exact hB.pos y ⟨hSL hy, hy⟩ v hv
  -- A `C¹` map of compact support is Lipschitz, and `B` vanishes along `L`.
  obtain ⟨C, hC⟩ := hB.contDiff.lipschitzWith_of_hasCompactSupport hB.hasCompactSupport one_ne_zero
  refine ⟨_, (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ)
    (0 : Fin 1)).contDiff.comp hB.contDiff, ⟨C, C.coe_nonneg, fun q ↦ ?_⟩, δ, hδ, hδΩ, hc⟩
  simpa using hC.infDist_le_mul_infDist_of_mapsTo (t := {0}) (fun y hy ↦ hB.eq_zero y hy) hL q

end TauCeti
