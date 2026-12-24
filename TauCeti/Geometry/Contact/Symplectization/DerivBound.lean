/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Energy
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

/-!
# Comparing `dα` with `ω` for a cylindrical almost complex structure

Let `α` be a one-form and `ω` a two-form on a manifold `V`. A **cylindrical almost complex
structure** on `ℝ × V` for `(α, ω)` is a family `J x` of complex structures on `ℝ × T_x V`,
independent of the `ℝ`-coordinate, each of which is cylindrical for `α_x` and `ω_x`
(`TauCeti.SmoothForm.IsCylindricalComplexStructure`): it sends `∂_s` to the characteristic vector
field `R` and is compatible with `ω` on `ker α`.

The ω-energy of a holomorphic curve in `ℝ × V` controls the integral of `ω`, while Stokes' theorem
for `α` involves the integral of `dα`. The two are compared by a constant `C` with

`|dα(v, J v)| ≤ C ω(v, J v)` for all `v ∈ ker α`,

which we call a **derivative bound** (`TauCeti.SmoothForm.IsDerivBound`). For a stable Hamiltonian
structure this inequality on `ker α` passes to the densities of a holomorphic curve `u = (a, f)`:
`|(f^*dα)(∂_s, ∂_t)| ≤ C (f^*ω)(∂_s, ∂_t)`
(`TauCeti.SmoothForm.IsStableHamiltonian.abs_omegaEnergyDensity_mextDerivₗ_le`). This uses the
stability condition `ker ω ⊆ ker dα`, by which the component of `∂_s f` along `R` does not
contribute to either side.

A derivative bound exists in the following cases.

* In the contact case `ω = dα`, the constant is `1`
  (`TauCeti.SmoothForm.IsCylindricalComplexStructure.isDerivBound_mextDerivₗ`).
* If `α` is closed, the constant is `0` (`TauCeti.SmoothForm.IsClosed.isDerivBound_zero`).
* If `V` is compact and `J` is continuous, some constant works
  (`TauCeti.SmoothForm.IsCylindricalComplexStructure.exists_isDerivBound`). Both sides are
  quadratic in `v`, and `ω(v, J v)` is positive on the unit vectors of `ker α`, which form a
  compact set over a compact part of a chart.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §2 and §5.3.
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped Manifold NNReal Topology

namespace TauCeti

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}
  {J : ∀ x : M, AlmostComplexStructure (ℝ × TangentSpace I x)} {C D : ℝ≥0}

variable (α ω J) in
/-- A family `J` of complex structures on the spaces `ℝ × T_x M` is **cylindrical** for a one-form
`α` and a two-form `ω` when each `J x` is cylindrical for the covector `α_x` and the bilinear form
`ω_x` (`Module.Dual.IsCylindricalComplexStructure`). Such a family is an almost complex structure
on `ℝ × M` invariant under translations of the `ℝ` factor. -/
def IsCylindricalComplexStructure : Prop :=
  ∀ x, Module.Dual.IsCylindricalComplexStructure
    (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ) (ω.bilinFormAt x) (J x)

theorem isCylindricalComplexStructure_def :
    α.IsCylindricalComplexStructure ω J ↔
      ∀ x, Module.Dual.IsCylindricalComplexStructure
        (degreeOneEquiv α x : TangentSpace I x →ₗ[ℝ] ℝ) (ω.bilinFormAt x) (J x) :=
  Iff.rfl

variable (α ω J) in
/-- `C` is a **derivative bound** for `α`, `ω` and a family `J` of complex structures on the spaces
`ℝ × T_x M` when `|dα(v, J v)| ≤ C ω(v, J v)` for every tangent vector `v` in the kernel of `α`.
Here `J v` is the component in `T_x M` of `J (0, v)`. -/
def IsDerivBound (C : ℝ≥0) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), α.val x ![v] = 0 →
    |mextDeriv α.val x ![v, (J x (0, v)).2]| ≤ C * ω.val x ![v, (J x (0, v)).2]

theorem isDerivBound_def :
    α.IsDerivBound ω J C ↔ ∀ (x : M) (v : TangentSpace I x), α.val x ![v] = 0 →
      |mextDeriv α.val x ![v, (J x (0, v)).2]| ≤ C * ω.val x ![v, (J x (0, v)).2] :=
  Iff.rfl

/-- For a cylindrical `J`, `ω(v, J v) > 0` for every nonzero `v` in the kernel of `α`. -/
theorem IsCylindricalComplexStructure.apply_pos (hJ : α.IsCylindricalComplexStructure ω J)
    {x : M} {v : TangentSpace I x} (hv : α.val x ![v] = 0) (hv0 : v ≠ 0) :
    0 < ω.val x ![v, (J x (0, v)).2] := by
  rw [← degreeOneEquiv_coe_apply] at hv
  rw [← SmoothBundleForm.eval₂_apply, ← bilinFormAt_apply]
  exact (hJ x).pos v hv hv0

/-- For a cylindrical `J`, `ω(v, J v) ≥ 0` for every `v` in the kernel of `α`. -/
theorem IsCylindricalComplexStructure.apply_nonneg (hJ : α.IsCylindricalComplexStructure ω J)
    {x : M} {v : TangentSpace I x} (hv : α.val x ![v] = 0) :
    0 ≤ ω.val x ![v, (J x (0, v)).2] := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [← SmoothBundleForm.eval₂_apply, ← bilinFormAt_apply, map_zero, LinearMap.zero_apply]
  · exact (hJ.apply_pos hv hv0).le

/-- For a cylindrical `J`, a constant larger than a derivative bound is a derivative bound. -/
theorem IsDerivBound.mono (hC : α.IsDerivBound ω J C) (hJ : α.IsCylindricalComplexStructure ω J)
    (hCD : C ≤ D) : α.IsDerivBound ω J D := fun x v hv ↦
  (hC x v hv).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hCD) (hJ.apply_nonneg hv))

/-- **The contact case.** If `J` is cylindrical for `α` and `dα`, then `1` is a derivative
bound. -/
theorem IsCylindricalComplexStructure.isDerivBound_mextDerivₗ
    (hJ : α.IsCylindricalComplexStructure (mextDerivₗ I 1 α) J) :
    α.IsDerivBound (mextDerivₗ I 1 α) J 1 := fun x v hv ↦ by
  have h := hJ.apply_nonneg hv
  rw [mextDerivₗ_apply] at h ⊢
  rw [abs_of_nonneg h, NNReal.coe_one, one_mul]

/-- If `α` is closed, then `0` is a derivative bound. -/
theorem IsClosed.isDerivBound_zero (hα : α.IsClosed) : α.IsDerivBound ω J 0 := fun x v _ ↦ by
  simp [(isClosed_iff_forall_mextDeriv_apply_eq_zero α).1 hα x]

/-- For a two-form `β` and a continuous family `J`, the function `v ↦ β(v, J v)` is continuous on
the tangent bundle. -/
private theorem continuous_apply_complexStructure (β : SmoothForm I M ℝ 2)
    (hJc : Continuous fun v : TangentBundle I M ↦
      (⟨v.proj, (J v.proj (0, v.snd)).2⟩ : TangentBundle I M)) :
    Continuous fun v : TangentBundle I M ↦ β.val v.proj ![v.snd, (J v.proj (0, v.snd)).2] := by
  refine (β.isSmoothForm.of_le (m := 0) (by simp)).continuous_apply
    (FiberBundle.continuous_proj E _) fun j ↦ ?_
  fin_cases j
  · exact continuous_id
  · exact hJc

/-- The function `v ↦ β(v, J v)` is homogeneous of degree two. -/
private theorem apply_complexStructure_smul (β : SmoothForm I M ℝ 2) {x : M} (r : ℝ)
    (v : TangentSpace I x) :
    β.val x ![r • v, (J x (0, r • v)).2] = r ^ 2 * β.val x ![v, (J x (0, v)).2] := by
  have h : ((0, r • v) : ℝ × TangentSpace I x) = r • (0, v) := by simp
  rw [h, (J x).apply_smul]
  simp only [← SmoothBundleForm.eval₂_apply, ← bilinFormAt_apply, Prod.smul_snd, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

variable [FiniteDimensional ℝ E]

/-- **A derivative bound controls `f^*dα` by the ω-energy density.** Let `(α, ω)` be a stable
Hamiltonian structure with a cylindrical `J` and a derivative bound `C`. If `du(∂_t) = J du(∂_s)`
at `z`, then `|(f^*dα)(∂_s, ∂_t)| ≤ C (f^*ω)(∂_s, ∂_t)` at `z`. -/
theorem IsStableHamiltonian.abs_omegaEnergyDensity_mextDerivₗ_le (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsDerivBound ω J C) {f : ℝ × ℝ → M}
    {du : ∀ z, (ℝ × ℝ) →ₗ[ℝ] ℝ × TangentSpace I (f z)} {z : ℝ × ℝ}
    (hdu : du z stdComplexLineImag = J (f z) (du z stdComplexLineReal)) :
    |(mextDerivₗ I 1 α).omegaEnergyDensity f du z| ≤ C * ω.omegaEnergyDensity f du z := by
  have hc := h.isContact (f z)
  have hR : Module.Dual.reebVector (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ)
      (ω.bilinFormAt (f z)) ∈ LinearMap.ker ((mextDerivₗ I 1 α).bilinFormAt (f z)) :=
    h.ker_le_ker _ (hc.reebVector_mem_ker (isAlt_bilinFormAt _ _))
  obtain ⟨⟨s, v⟩, hsv⟩ : ∃ x, du z stdComplexLineReal = x := ⟨_, rfl⟩
  rw [omegaEnergyDensity_def, omegaEnergyDensity_def, hdu, hsv]
  dsimp only
  rw [(hJ (f z)).apply_apply_snd_eq (isAlt_bilinFormAt _ _) hc,
    (hJ (f z)).apply_apply_snd_eq_of_reebVector_mem_ker hc (isAlt_bilinFormAt _ _) hR]
  have key := hC (f z) (v - (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ) v •
    Module.Dual.reebVector (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ)
      (ω.bilinFormAt (f z))) (by
        rw [← degreeOneEquiv_coe_apply]
        exact hc.apply_sub_smul_reebVector v)
  rwa [mextDeriv_eq_bilinFormAt, ← SmoothBundleForm.eval₂_apply, ← bilinFormAt_apply] at key

/-! ### Existence on a compact manifold -/

omit [IsManifold I 2 M] in
/-- Near every point of `M` the nonzero tangent vectors are, up to nonzero scalars, the elements of
a compact set of nonzero tangent vectors: the unit vectors of a local trivialization over a compact
neighbourhood. -/
private theorem exists_isCompact_forall_smul_mem [IsManifold I 1 M] (x₀ : M) :
    ∃ Z : Set (TangentBundle I M), IsCompact Z ∧ (∀ v ∈ Z, v.snd ≠ 0) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace I x, v ≠ 0 →
        ∃ r : ℝ, r ≠ 0 ∧ (⟨x, r • v⟩ : TangentBundle I M) ∈ Z := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  obtain ⟨K, hK, hKe, hKc⟩ := local_compact_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))
  have hlin {x : M} (hx : x ∈ e.baseSet) : IsLinearMap ℝ fun v : TangentSpace I x ↦
      (e ⟨x, v⟩).2 := e.linear ℝ hx
  refine ⟨e.toOpenPartialHomeomorph.symm '' (K ×ˢ Metric.sphere (0 : E) 1),
    (hKc.prod (isCompact_sphere 0 1)).image_of_continuousOn
      (e.toOpenPartialHomeomorph.continuousOn_symm.mono fun p hp ↦ e.mem_target.2 (hKe hp.1)),
    ?_, mem_of_superset hK fun x hx v hv0 ↦ ?_⟩
  · rintro _ ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩
    rw [← e.mk_symm (hKe hx) w]
    intro h0
    have h1 : (e ⟨x, e.symm x w⟩).2 = w := by rw [e.apply_mk_symm (hKe hx)]
    rw [show e.symm x w = 0 from h0, (hlin (hKe hx)).map_zero] at h1
    simp [← h1] at hw
  · -- Normalize `v` in the coordinates of `e`.
    have hxe := hKe hx
    have hw : (e ⟨x, v⟩).2 ≠ 0 := fun hw ↦ hv0 ((e.linearEquivAt ℝ x hxe).map_eq_zero_iff.1 hw)
    refine ⟨‖(e ⟨x, v⟩).2‖⁻¹, inv_ne_zero (norm_ne_zero_iff.2 hw),
      e ⟨x, ‖(e ⟨x, v⟩).2‖⁻¹ • v⟩, ⟨?_, ?_⟩, ?_⟩
    · rwa [e.coe_fst' hxe]
    · rw [mem_sphere_zero_iff_norm, (hlin hxe).map_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    · exact e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 hxe)

/-- Near every point, a continuous cylindrical `J` has a derivative bound. -/
private theorem IsCylindricalComplexStructure.exists_eventually_bound
    (hJ : α.IsCylindricalComplexStructure ω J)
    (hJc : Continuous fun v : TangentBundle I M ↦
      (⟨v.proj, (J v.proj (0, v.snd)).2⟩ : TangentBundle I M)) (x₀ : M) :
    ∃ C : ℝ≥0, ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace I x, α.val x ![v] = 0 →
      |mextDeriv α.val x ![v, (J x (0, v)).2]| ≤ C * ω.val x ![v, (J x (0, v)).2] := by
  obtain ⟨Z, hZ, hZ0, hZs⟩ := exists_isCompact_forall_smul_mem (I := I) x₀
  let P : TangentBundle I M → ℝ :=
    fun v ↦ (mextDerivₗ I 1 α).val v.proj ![v.snd, (J v.proj (0, v.snd)).2]
  let Q : TangentBundle I M → ℝ := fun v ↦ ω.val v.proj ![v.snd, (J v.proj (0, v.snd)).2]
  have hP : Continuous P := continuous_apply_complexStructure _ hJc
  have hQ : Continuous Q := continuous_apply_complexStructure _ hJc
  have hα : Continuous fun v : TangentBundle I M ↦ α.val v.proj ![v.snd] :=
    (α.isSmoothForm.of_le (m := 0) (by simp)).continuous_apply
      (FiberBundle.continuous_proj E _) fun j ↦ by fin_cases j; exact continuous_id
  -- `Q` is positive on the compact set `Z ∩ ker α`, so `P / Q` is bounded there.
  have hpos : ∀ v ∈ Z ∩ {v | α.val v.proj ![v.snd] = 0}, 0 < Q v :=
    fun v hv ↦ hJ.apply_pos hv.2 (hZ0 v hv.1)
  obtain ⟨C, hC⟩ := (hZ.inter_right (isClosed_eq hα continuous_const)).exists_bound_of_continuousOn
    (f := fun v ↦ P v / Q v)
    (hP.continuousOn.div hQ.continuousOn fun v hv ↦ (hpos v hv).ne')
  refine ⟨C.toNNReal, hZs.mono fun x hx v hv ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [mextDeriv_eq_bilinFormAt, ← SmoothBundleForm.eval₂_apply, ← bilinFormAt_apply]
    simp
  -- Rescale `v` into `Z`: both sides are homogeneous of degree two.
  obtain ⟨r, hr, hrZ⟩ := hx v hv0
  have hrv : (⟨x, r • v⟩ : TangentBundle I M) ∈ Z ∩ {v | α.val v.proj ![v.snd] = 0} := by
    refine ⟨hrZ, ?_⟩
    change α.val x ![r • v] = 0
    rw [← degreeOneEquiv_coe_apply] at hv ⊢
    rw [map_smul, hv, smul_zero]
  have hq := hpos _ hrv
  have hb := hC _ hrv
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hq, div_le_iff₀ hq] at hb
  have hPv : P ⟨x, r • v⟩ = r ^ 2 * mextDeriv α.val x ![v, (J x (0, v)).2] := by
    rw [← mextDerivₗ_apply]
    exact apply_complexStructure_smul _ r v
  have hQv : Q ⟨x, r • v⟩ = r ^ 2 * ω.val x ![v, (J x (0, v)).2] :=
    apply_complexStructure_smul _ r v
  rw [hPv, hQv, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2), mul_left_comm] at hb
  exact (le_of_mul_le_mul_left hb (by positivity)).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (hJ.apply_nonneg hv))

/-- **Existence of derivative bounds.** On a compact manifold every continuous cylindrical `J` has a
derivative bound. Continuity is required of the map `v ↦ J v` of the tangent bundle to itself,
where `J v` is the component in `T_x M` of `J (0, v)`. -/
theorem IsCylindricalComplexStructure.exists_isDerivBound [CompactSpace M]
    (hJ : α.IsCylindricalComplexStructure ω J)
    (hJc : Continuous fun v : TangentBundle I M ↦
      (⟨v.proj, (J v.proj (0, v.snd)).2⟩ : TangentBundle I M)) :
    ∃ C : ℝ≥0, α.IsDerivBound ω J C := by
  have key : ∃ C : ℝ≥0, ∀ x ∈ (univ : Set M), ∀ v : TangentSpace I x, α.val x ![v] = 0 →
      |mextDeriv α.val x ![v, (J x (0, v)).2]| ≤ C * ω.val x ![v, (J x (0, v)).2] := by
    refine isCompact_univ.induction_on ⟨0, by simp⟩ (fun s t hst ⟨C, hC⟩ ↦
      ⟨C, fun x hx ↦ hC x (hst hx)⟩) (fun s t ⟨C, hC⟩ ⟨D, hD⟩ ↦ ⟨max C D, fun x hx v hv ↦ ?_⟩)
      fun x _ ↦ ?_
    · have h0 := hJ.apply_nonneg hv
      rcases hx with hx | hx
      · exact (hC x hx v hv).trans
          (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_left _ _)) h0)
      · exact (hD x hx v hv).trans
          (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_right _ _)) h0)
    · obtain ⟨C, hC⟩ := hJ.exists_eventually_bound hJc x
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun y hy ↦ hy⟩
  exact key.imp fun C hC x ↦ hC x (mem_univ x)

end SmoothForm

end TauCeti
