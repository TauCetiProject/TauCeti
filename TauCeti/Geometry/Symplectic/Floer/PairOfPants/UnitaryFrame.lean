/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Frame
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Frame
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.VectorBundle.Complex.ThricePuncturedSphere

/-!
# Unitary frames along a pair of pants with prescribed ends

Let `σ` be a nondegenerate two-form on a manifold `M`, let `u : S → M` be a `Cⁿ` map of the pair of
pants `S = ℂ ∖ {0, 1}`, and let `J z` be complex structures on `T_(u z) M` compatible with `σ`,
depending in a `Cⁿ` way on `z ∈ S`; they may depend on the domain point `z` and not only on `u z`.
A **unitary frame** along `u` is a family of real-linear isomorphisms `χ z : F ≃ T_(u z) M`, for a
complex inner product space `F`, with `χ z (i v) = J z (χ z v)` and
`σ(χ z v, χ z w) = Im ⟪v, w⟫`.

Suppose that unitary frames `ψ_q` along the three ends of `S` are given. This file constructs a `Cⁿ`
unitary frame `χ` along all of `u` which far out agrees with `ψ_0` and `ψ_1` on the two input ends,
and on the output end agrees with `ψ_∞` up to a loop: `χ z = ψ_∞ z ∘ g(t)`, where `t` is the angular
coordinate and `g` a `Cⁿ` periodic family of unitary automorphisms of `F`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_unitary_frame_pairOfPants`).

The loop `g` cannot be removed in general. The obstruction to extending the three given frames is
the winding number of `det g`, which is, up to sign, the first Chern number of `u^* TM` relative to
the frames `ψ_q`; it is the term through which the first Chern class enters the index of the
linearized Floer equation on `S`.

## The construction

* **Continuous frames.** A complex vector bundle along `S` has a continuous global frame
  (`TauCeti.ThricePuncturedSphere.exists_continuous_frame`). It differs from `ψ_0` and `ψ_1` by
  continuous families of complex automorphisms near the punctures `0` and `1`, and these extend
  together to all of `S`, since two of the three boundary loops of `S` can be prescribed freely.
* **Smoothing.** The corrected frame is smoothed relative to the input ends, where it is already
  smooth, and normalized fibrewise to a unitary frame, which does not change it where it is unitary
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiff_unitary_frame_eqOn_of_frame`).
* **The output end.** There the result is `ψ_∞ z ∘ k(s, t)` for a `Cⁿ` family `k` of unitary
  automorphisms. Replacing the height `s` by a smooth function of `s` which is the identity at first
  and constant from some height on makes `k` independent of `s` far out.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_unitary_frame_pairOfPants`: unitary
  frames with prescribed ends, up to a loop at the output.
* `TauCeti.Floer.isPairOfPantsFrame_of_eq_ends`: if the frames `ψ_q` converge along the ends to
  frames `ρ_q` along the asymptotic loops, a frame which agrees with them far out, up to a loop `g`
  at the output, is a frame with asymptotic frames `ρ_0`, `ρ_1` and `ρ_∞ t ∘ g(-t)`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_isPairOfPantsFrame_unitary`: the resulting existence
  of `Cⁿ` unitary frames with asymptotic frames (`TauCeti.Floer.IsPairOfPantsFrame`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Appendix C, on complex vector bundles over surfaces with boundary.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, thesis, ETH Zürich
  (1995), on trivializations along surfaces with cylindrical ends.
-/

public section

noncomputable section

open Bundle Filter Module Set TauCeti.Floer TauCeti.ThricePuncturedSphere Topology
open scoped ContDiff Manifold

-- The real inner product `Re ⟪·, ·⟫` of the model fibre.
attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {u : ℝ × ℝ → M} {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))} {n : ℕ∞} {T T' : ℝ}

/-! ### Transitions between frames -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] in
/-- **Two unitary frames of a tangent space differ by a unitary automorphism.** If `φ` and `ψ` are
complex linear for `K` and carry `Im ⟪·, ·⟫` to `σ`, then `φ = ψ ∘ k` for a unitary automorphism `k`
of the model. -/
private theorem exists_linearIsometryEquiv (h : σ.IsNondegenerate) {x : M}
    {K : AlmostComplexStructure (TangentSpace I x)} {φ ψ : F ≃L[ℝ] TangentSpace I x}
    (hφK : ∀ v, φ (Complex.I • v) = K (φ v)) (hψK : ∀ v, ψ (Complex.I • v) = K (ψ v))
    (hφσ : ∀ v w, σ.eval₂ x (φ v) (φ w) = (inner ℂ v w).im)
    (hψσ : ∀ v w, σ.eval₂ x (ψ v) (ψ w) = (inner ℂ v w).im) :
    ∃ k : F ≃ₗᵢ[ℂ] F, ∀ v, ψ (k v) = φ v := by
  -- On a unitary frame the metric of `(σ, K)` is `Re ⟪·, ·⟫`.
  have hre {χ : F ≃L[ℝ] TangentSpace I x} (hχK : ∀ v, χ (Complex.I • v) = K (χ v))
      (hχσ : ∀ v w, σ.eval₂ x (χ v) (χ w) = (inner ℂ v w).im) (v w : F) :
      h.symplecticFormAt x (χ v) (K (χ w)) = (inner ℂ v w).re := by
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, ← hχK, hχσ, inner_smul_right,
      Complex.I_mul_im]
  have hcomm (v : F) : φ.trans ψ.symm (Complex.I • v) = Complex.I • φ.trans ψ.symm v :=
    ψ.injective (by simp [hφK, hψK])
  let k : F ≃L[ℂ] F := (φ.trans ψ.symm).complexOfMapISmul hcomm
  have hk (v : F) : k v = ψ.symm (φ v) := ContinuousLinearEquiv.complexOfMapISmul_apply _ hcomm v
  refine ⟨⟨k.toLinearEquiv, fun v ↦ ?_⟩, fun v ↦
    (congrArg ψ (hk v)).trans (ψ.apply_symm_apply (φ v))⟩
  have hkv : inner ℂ (k v) (k v) = inner ℂ v v := by
    rw [hk]
    exact SymplecticForm.inner_symm_apply_symm_apply_of_unitary (J := K)
      (ψ₁ := (φ : F →ₗ[ℝ] TangentSpace I x)) (ψ₂ := ψ.toLinearEquiv) (hre hφK hφσ)
      (fun v w ↦ (h.symplecticFormAt_apply _ _ _).trans (hφσ v w)) (hre hψK hψσ)
      (fun v w ↦ (h.symplecticFormAt_apply _ _ _).trans (hψσ v w)) v v
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) v, ← hkv]
  exact norm_eq_sqrt_re_inner (𝕜 := ℂ) (k v)

omit [FiniteDimensional ℂ F] in
/-- **Two complex frames differ by a continuous family of complex automorphisms.** Let `φ` be a
continuous frame along `f`, complex linear for `K`, and `ψ` a frame with the same properties over a
set `A`. Then `ψ y = φ y ∘ g y` over `A` for complex automorphisms `g y` of the model which depend
continuously on `y ∈ A`. -/
private theorem exists_continuousOn_transition {Y : Type*} [TopologicalSpace Y] {f : Y → M}
    {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))}
    {φ ψ : ∀ y, F ≃L[ℝ] TangentSpace I (f y)} {A : Set Y}
    (hφ : Continuous fun p : Y × F ↦ (⟨f p.1, φ p.1 p.2⟩ : TangentBundle I M))
    (hφK : ∀ y v, φ y (Complex.I • v) = K y (φ y v))
    (hψ : ContinuousOn (fun p : Y × F ↦ (⟨f p.1, ψ p.1 p.2⟩ : TangentBundle I M)) (A ×ˢ univ))
    (hψK : ∀ y ∈ A, ∀ v, ψ y (Complex.I • v) = K y (ψ y v)) :
    ∃ g : Y → F ≃L[ℂ] F, ContinuousOn (fun y ↦ (g y : F →L[ℂ] F)) A ∧
      ∀ y ∈ A, ∀ v, φ y (g y v) = ψ y v := by
  classical
  -- Over the subspace `A` this is the change between two continuous frames.
  obtain ⟨k, hk, hkψ⟩ := exists_continuous_complex_frame_change_of_intertwine (f := fun y : A ↦ f y)
    (K := fun y ↦ K y) (φ := fun y ↦ ψ y) (φ' := fun y ↦ φ y)
    (hψ.comp_continuous (continuous_subtypeVal.prodMap continuous_id) fun p ↦
      ⟨p.1.property, mem_univ _⟩)
    (hφ.comp (continuous_subtypeVal.prodMap continuous_id)) (fun y ↦ hψK y y.property)
    fun y ↦ hφK y
  let g (y : Y) : F ≃L[ℂ] F := if hy : y ∈ A then k ⟨y, hy⟩ else .refl ℂ F
  have hg (y : A) : g y = k y := dite_eq_left y.property
  refine ⟨g, ?_, fun y hy v ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hk.congr fun y ↦ congrArg (fun e : F ≃L[ℂ] F ↦ (e : F →L[ℂ] F)) (hg y).symm
  · exact (congrArg (fun e : F ≃L[ℂ] F ↦ φ y (e v)) (hg ⟨y, hy⟩)).trans (hkψ ⟨y, hy⟩ v).symm

/-! ### Heights along the ends -/

/-- The points beyond a nonnegative height of an end form an open set. -/
private theorem isOpen_setOf_lt_fst_positiveEndCoord (q : Puncture) (hT : 0 ≤ T) :
    IsOpen {z | T < (positiveEndCoord q z).1} :=
  isOpen_iff_mem_nhds.2 fun _ hz ↦ (contDiffAt_fst_positiveEndCoord_of_mem q (n := 0)
    (mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord
      (hT.trans_lt hz))).continuousAt.eventually (lt_mem_nhds hz)

/-- Near the center of an input end `q` the height of that end is large. -/
private theorem lt_fst_positiveEndCoord_of_norm_sub_endCenter_le {q : Puncture} (hq : q ≠ .inf)
    {T₁ : ℝ} (hT₁ : T < T₁) (w : ThricePuncturedSphere)
    (hw : ‖(w : ℂ) - q.endCenter‖ ≤ Real.exp (-(2 * Real.pi * T₁)) / 2) :
    T < (positiveEndCoord q (Complex.equivRealProdCLM w)).1 := by
  rw [fst_positiveEndCoord, Puncture.endSign_eq_one hq, one_mul,
    ContinuousLinearEquiv.symm_apply_apply]
  exact hT₁.trans_le
    (Puncture.le_re_endCoord_of_norm_sub_endCenter_le hq (Puncture.ne_endCenter w.property q) hw)

/-- Beyond a height of an input end `q`, points are near the center of that end. -/
private theorem norm_sub_endCenter_le_of_lt_fst_positiveEndCoord {q : Puncture} (hq : q ≠ .inf)
    {T₁ : ℝ} (w : ThricePuncturedSphere)
    (hw : T₁ < (positiveEndCoord q (Complex.equivRealProdCLM w)).1) :
    ‖(w : ℂ) - q.endCenter‖ ≤ Real.exp (-(2 * Real.pi * T₁)) / 2 := by
  rw [fst_positiveEndCoord, Puncture.endSign_eq_one hq, one_mul,
    ContinuousLinearEquiv.symm_apply_apply] at hw
  by_contra! hlt
  exact hw.not_ge ((Puncture.re_endCoord_le_iff hq (Puncture.ne_endCenter w.property q)).2 hlt.le)

/-! ### Continuous complex frames with prescribed inputs -/

/-- **Changing a complex frame over the discs about `0` and `1`.** Let `φ` be a continuous frame
along a map `f` from `ℂ ∖ {0, 1}`, complex linear for the complex structures `K w`, and let `ψ_q`,
for `q = 0, 1`, be frames with the same properties over the points at distance at most `ε < 1 / 2`
from `q`. There is a continuous complex frame along `f` which is `ψ_0` and `ψ_1` over these discs.
-/
private theorem exists_continuous_complex_frame_eq_on_discs {f : ThricePuncturedSphere → M}
    {K : ∀ w, AlmostComplexStructure (TangentSpace I (f w))}
    {φ : ∀ w, F ≃L[ℝ] TangentSpace I (f w)}
    (hφ : Continuous fun p : ThricePuncturedSphere × F ↦ (⟨f p.1, φ p.1 p.2⟩ : TangentBundle I M))
    (hφK : ∀ w v, φ w (Complex.I • v) = K w (φ w v)) {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2)
    {ψ : Puncture → ∀ w, F ≃L[ℝ] TangentSpace I (f w)}
    (hψ : ∀ q, q ≠ .inf → ContinuousOn
      (fun p : ThricePuncturedSphere × F ↦ (⟨f p.1, ψ q p.1 p.2⟩ : TangentBundle I M))
      ({w : ThricePuncturedSphere | ‖(w : ℂ) - q.endCenter‖ ≤ ε} ×ˢ univ))
    (hψK : ∀ q, q ≠ .inf → ∀ w : ThricePuncturedSphere, ‖(w : ℂ) - q.endCenter‖ ≤ ε →
      ∀ v, ψ q w (Complex.I • v) = K w (ψ q w v)) :
    ∃ χ : ∀ w, F ≃L[ℝ] TangentSpace I (f w),
      Continuous (fun p : ThricePuncturedSphere × F ↦ (⟨f p.1, χ p.1 p.2⟩ : TangentBundle I M)) ∧
      (∀ w v, χ w (Complex.I • v) = K w (χ w v)) ∧
      ∀ q, q ≠ .inf → ∀ w : ThricePuncturedSphere, ‖(w : ℂ) - q.endCenter‖ ≤ ε → χ w = ψ q w := by
  have hg (q : Puncture) (hq : q ≠ .inf) :=
    exists_continuousOn_transition hφ hφK (hψ q hq) (hψK q hq)
  obtain ⟨g₀, hg₀, hg₀ψ⟩ := hg .zero (by simp)
  obtain ⟨g₁, hg₁, hg₁ψ⟩ := hg .one (by simp)
  simp only [Puncture.endCenter_zero, Puncture.endCenter_one, sub_zero] at hg₀ hg₀ψ hg₁ hg₁ψ
  obtain ⟨G, hG, hG₀, hG₁⟩ := exists_continuous_eq_of_norm_le_of_norm_sub_one_le hε₀ hε hg₀ hg₁
  let χ (w : ThricePuncturedSphere) : F ≃L[ℝ] TangentSpace I (f w) :=
    ((G w).restrictScalars' ℝ).trans (φ w)
  have hχ (w : ThricePuncturedSphere) (v : F) : χ w v = φ w (G w v) := by simp [χ]
  refine ⟨χ, ?_, fun w v ↦ by rw [hχ, hχ, map_smul, hφK], fun q hq w hw ↦ ?_⟩
  · simp only [hχ]
    exact hφ.comp (continuous_fst.prodMk ((hG.comp continuous_fst).clm_apply continuous_snd))
  · ext v
    rw [hχ]
    cases q with
    | zero => rw [Puncture.endCenter_zero, sub_zero] at hw; rw [hG₀ w hw, hg₀ψ w hw]
    | one => rw [Puncture.endCenter_one] at hw; rw [hG₁ w hw, hg₁ψ w hw]
    | inf => exact absurd rfl hq

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] in
/-- **Frames on `ℂ ∖ {0, 1}` as frames in real coordinates.** A continuous frame of `u^* TM` over
`ℂ ∖ {0, 1}`, whose values have a property `P`, gives a family of frames at the points of the plane
which is continuous on `S` and has the property `P` there. The family `φ₀` gives the values off
`S`. -/
private theorem exists_continuousOn_of_continuous_comp_equivRealProdCLM
    {P : ∀ z, (F ≃L[ℝ] TangentSpace I (u z)) → Prop} (φ₀ : ∀ z, F ≃L[ℝ] TangentSpace I (u z))
    {χ : ∀ w : ThricePuncturedSphere, F ≃L[ℝ] TangentSpace I (u (Complex.equivRealProdCLM w))}
    (hχ : Continuous fun p : ThricePuncturedSphere × F ↦
      (⟨u (Complex.equivRealProdCLM p.1), χ p.1 p.2⟩ : TangentBundle I M))
    (hP : ∀ w : ThricePuncturedSphere, P (Complex.equivRealProdCLM w) (χ w)) :
    ∃ φ : ∀ z, F ≃L[ℝ] TangentSpace I (u z),
      ContinuousOn (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, φ p.1 p.2⟩ : TangentBundle I M))
        (thricePuncturedSphereReal ×ˢ univ) ∧ ∀ z ∈ thricePuncturedSphereReal, P z (φ z) := by
  let s (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : ThricePuncturedSphere :=
    ⟨Complex.equivRealProdCLM.symm z, mem_thricePuncturedSphereReal_iff.1 hz⟩
  -- At each point `z` of `S`, transport the frame along `z = equivRealProdCLM (s z)`.
  have hback (w : ThricePuncturedSphere) (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM w = z) :
      ∃ φ : F ≃L[ℝ] TangentSpace I (u z), P z φ ∧
        ∀ v, (⟨u z, φ v⟩ : TangentBundle I M) = ⟨u (Complex.equivRealProdCLM w), χ w v⟩ := by
    subst hz
    exact ⟨χ w, hP w, fun _ ↦ rfl⟩
  have hall (z : ℝ × ℝ) : ∃ φ : F ≃L[ℝ] TangentSpace I (u z),
      ∀ hz : z ∈ thricePuncturedSphereReal, P z φ ∧ ∀ v, (⟨u z, φ v⟩ : TangentBundle I M) =
        ⟨u (Complex.equivRealProdCLM (s z hz)), χ (s z hz) v⟩ := by
    by_cases hz : z ∈ thricePuncturedSphereReal
    · obtain ⟨φ, hφ⟩ := hback (s z hz) z (Complex.equivRealProdCLM.apply_symm_apply z)
      exact ⟨φ, fun _ ↦ hφ⟩
    · exact ⟨φ₀ z, fun hz' ↦ absurd hz' hz⟩
  choose φ hφ using hall
  refine ⟨φ, ?_, fun z hz ↦ (hφ z hz).1⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hs : Continuous fun p : (thricePuncturedSphereReal ×ˢ univ : Set ((ℝ × ℝ) × F)) ↦
      (s p.val.1 p.property.1, p.val.2) :=
    ((Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.comp continuous_subtypeVal)).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtypeVal)
  exact (hχ.comp hs).congr fun p ↦ ((hφ p.val.1 p.property.1).2 p.val.2).symm

/-- **Complex frames along a pair of pants with prescribed inputs.** Given complex frames `ψ_q`
along the ends of a continuous map `u : S → M`, continuous beyond the height `T`, there is a
continuous complex frame along all of `u` which agrees with `ψ_0` and `ψ_1` beyond every height
`T' > T` of the two input ends. -/
private theorem exists_continuousOn_complex_frame_eq_input [T2Space M] [SigmaCompactSpace M]
    [Fact (finrank ℝ E = 2 * finrank ℂ F)] (h : σ.IsNondegenerate)
    (hu : ContinuousOn u thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (h.symplecticFormAt (u z)).Compatible (J z))
    (hJc : ContinuousOn (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (u z)
        (J z).toLinearMap.toContinuousLinearMap) thricePuncturedSphereReal)
    (hT : 0 ≤ T) (hTT' : T < T') {ψ : Puncture → ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hψ : ∀ q, ContinuousOn (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, ψ q p.1 p.2⟩ : TangentBundle I M))
      ({z | T < (positiveEndCoord q z).1} ×ˢ univ))
    (hψJ : ∀ q z, T < (positiveEndCoord q z).1 → ∀ v, ψ q z (Complex.I • v) = J z (ψ q z v)) :
    ∃ φ : ∀ z, F ≃L[ℝ] TangentSpace I (u z),
      ContinuousOn (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, φ p.1 p.2⟩ : TangentBundle I M))
        (thricePuncturedSphereReal ×ˢ univ) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ v, φ z (Complex.I • v) = J z (φ z v)) ∧
      ∀ q, q ≠ .inf → ∀ z, T' ≤ (positiveEndCoord q z).1 → φ z = ψ q z := by
  -- A continuous complex frame over all of `ℂ ∖ {0, 1}`.
  let e : ThricePuncturedSphere → ℝ × ℝ := fun w ↦ Complex.equivRealProdCLM w
  have hec : Continuous e := Complex.equivRealProdCLM.continuous.comp continuous_subtypeVal
  have he (w : ThricePuncturedSphere) : e w ∈ thricePuncturedSphereReal :=
    mem_thricePuncturedSphereReal_iff.2 (by
      simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using w.property)
  have hf : Continuous fun w ↦ u (e w) := hu.comp_continuous hec he
  obtain ⟨J₀, hJ₀⟩ := h.exists_compatible
  obtain ⟨L₀, hL₀⟩ := ThricePuncturedSphere.exists_continuous_frame (F := F)
    (E := (J₀.toContMDiff 0).toContinuousComplexStructure.Fiber) hf
  obtain ⟨L, hL, hLJ⟩ := (J₀.toContMDiff 0).exists_continuous_frame_of_fiber (G := F)
    (f := fun w ↦ u (e w)) hL₀
  obtain ⟨φ, hφ, hφJ, -, -⟩ := hJ₀.exists_continuous_unitary_frame_of_family hf hL
    (fun y v ↦ (hLJ y v).trans (J₀.toContMDiff_apply 0 _ _)) (K := fun w ↦ J (e w))
    (fun w ↦ hJ _ (he w)) fun hv ↦
      (hJc.comp_continuous (hec.comp continuous_fst) fun p ↦ he p.1).clm_bundle_apply hv
  -- Correct it over the discs about `0` and `1` bounded by the circles at a height `T₁ < T'`.
  obtain ⟨T₁, hT₁, hT₁'⟩ := exists_between hTT'
  have hε : Real.exp (-(2 * Real.pi * T₁)) / 2 < 1 / 2 := by
    have : Real.exp (-(2 * Real.pi * T₁)) < 1 :=
      Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by have := hT.trans_lt hT₁; positivity))
    linarith
  obtain ⟨χ, hχ, hχJ, hχψ⟩ := exists_continuous_complex_frame_eq_on_discs hφ hφJ (by positivity) hε
    (ψ := fun q w ↦ ψ q (e w))
    (fun q hq ↦ (hψ q).comp (f := fun p : ThricePuncturedSphere × F ↦ (e p.1, p.2)) (by fun_prop)
      fun p hp ↦ ⟨lt_fst_positiveEndCoord_of_norm_sub_endCenter_le hq hT₁ p.1 hp.1, mem_univ _⟩)
    fun q hq w hw ↦ hψJ q _ (lt_fst_positiveEndCoord_of_norm_sub_endCenter_le hq hT₁ w hw)
  obtain ⟨Φ, hΦ, hΦP⟩ := exists_continuousOn_of_continuous_comp_equivRealProdCLM (u := u)
    (P := fun z φ ↦ (∀ v, φ (Complex.I • v) = J z (φ v)) ∧
      ∀ q, q ≠ .inf → T' ≤ (positiveEndCoord q z).1 → φ = ψ q z) (ψ .zero) hχ
    fun w ↦ ⟨hχJ w, fun q hq hw ↦ hχψ q hq w
      (norm_sub_endCenter_le_of_lt_fst_positiveEndCoord hq w (hT₁'.trans_le hw))⟩
  exact ⟨Φ, hΦ, fun z hz ↦ (hΦP z hz).1, fun q hq z hz ↦
    (hΦP z (mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord
      ((hT.trans_lt hTT').trans_le hz))).2 q hq hz⟩

/-! ### Smooth unitary frames with prescribed inputs -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] in
/-- **Extending frames from the open submanifold `S` of the plane.** A `Cⁿ` frame of `u^* TM` over
`S`, as a manifold, gives a family of frames at the points of the plane which is `Cⁿ` on `S`. The
family `φ₀` gives the values off `S`. -/
private theorem exists_contMDiffOn_extension (φ₀ : ∀ z, F ≃L[ℝ] TangentSpace I (u z))
    {Y : TopologicalSpace.Opens (ℝ × ℝ)} {χ : ∀ y : Y, F ≃L[ℝ] TangentSpace I (u y)}
    (hχ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      fun p : Y × F ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M)) :
    ∃ φ : ∀ z, F ≃L[ℝ] TangentSpace I (u z),
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, φ p.1 p.2⟩ : TangentBundle I M))
        ((Y : Set (ℝ × ℝ)) ×ˢ univ) ∧ ∀ y : Y, φ y = χ y := by
  classical
  let φ (z : ℝ × ℝ) : F ≃L[ℝ] TangentSpace I (u z) := if hz : z ∈ Y then χ ⟨z, hz⟩ else φ₀ z
  have hφ {z : ℝ × ℝ} (hz : z ∈ Y) : φ z = χ ⟨z, hz⟩ := dite_eq_left hz
  refine ⟨φ, ?_, fun y ↦ hφ y.property⟩
  rintro ⟨z, v⟩ ⟨hz, -⟩
  -- A section of the inclusion of `Y`, smooth at `z`.
  let s (w : ℝ × ℝ) : Y := if hw : w ∈ Y then ⟨w, hw⟩ else ⟨z, hz⟩
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n s z := by
    refine (contMDiffAt_subtype_iff (U := Y) (x := ⟨z, hz⟩)).1 ?_
    exact contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun y ↦ dite_eq_left y.property)
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine ((hχ (s z, v)).comp (z, v)
    ((hs.comp (z, v) contMDiffAt_fst).prodMk contMDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [(Y.isOpen.prod isOpen_univ).mem_nhds
    (⟨hz, mem_univ v⟩ : (z, v) ∈ (Y : Set (ℝ × ℝ)) ×ˢ univ)] with p hp
  have hsp : s p.1 = ⟨p.1, hp.1⟩ := dite_eq_left hp.1
  simp only [Function.comp_apply, hφ hp.1]
  exact congrArg (fun y : Y ↦ (⟨u y, χ y p.2⟩ : TangentBundle I M)) hsp.symm

/-- **Smooth unitary frames along a pair of pants with prescribed inputs.** Given `Cⁿ` unitary
frames `ψ_q` along the ends of `u : S → M` beyond the height `T`, there is a `Cⁿ` unitary frame
along all of `u` which agrees with `ψ_0` and `ψ_1` beyond the height `T' > T` of the two input ends.
-/
private theorem exists_contMDiffOn_unitary_frame_eq_input [T2Space M] [SigmaCompactSpace M]
    [Fact (finrank ℝ E = 2 * finrank ℂ F)] (h : σ.IsNondegenerate)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (h.symplecticFormAt (u z)).Compatible (J z))
    (hJs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (u z)
        (J z).toLinearMap.toContinuousLinearMap) thricePuncturedSphereReal)
    (hT : 0 ≤ T) (hTT' : T < T') {ψ : Puncture → ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hψ : ∀ q, ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, ψ q p.1 p.2⟩ : TangentBundle I M))
      ({z | T < (positiveEndCoord q z).1} ×ˢ univ))
    (hψJ : ∀ q z, T < (positiveEndCoord q z).1 → ∀ v, ψ q z (Complex.I • v) = J z (ψ q z v))
    (hψσ : ∀ q z, T < (positiveEndCoord q z).1 → ∀ v w,
      σ.eval₂ (u z) (ψ q z v) (ψ q z w) = (inner ℂ v w).im) :
    ∃ χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z),
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M))
        (thricePuncturedSphereReal ×ˢ univ) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ v, χ z (Complex.I • v) = J z (χ z v)) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ v w,
        σ.eval₂ (u z) (χ z v) (χ z w) = (inner ℂ v w).im) ∧
      ∀ q, q ≠ .inf → ∀ z, T' ≤ (positiveEndCoord q z).1 → χ z = ψ q z := by
  obtain ⟨T₁, hT₁, hT₁'⟩ := exists_between hTT'
  obtain ⟨φ, hφ, hφJ, hφψ⟩ := exists_continuousOn_complex_frame_eq_input h hu.continuousOn hJ
    hJs.continuousOn hT hT₁ (fun q ↦ (hψ q).continuousOn) hψJ
  -- Smooth and unitarize on the open submanifold `S` of the plane, relative to the inputs.
  let Y : TopologicalSpace.Opens (ℝ × ℝ) :=
    ⟨thricePuncturedSphereReal, isOpen_thricePuncturedSphereReal⟩
  have : LocallyCompactSpace Y := Y.isOpen.locallyCompactSpace
  have hval : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n (Subtype.val : Y → ℝ × ℝ) := contMDiff_subtypeVal
  have hvalF : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) n
      (fun p : Y × F ↦ ((p.1 : ℝ × ℝ), p.2)) :=
    (hval.comp contMDiff_fst).prodMk contMDiff_snd
  have hcoord (q : Puncture) : Continuous fun y : Y ↦ (positiveEndCoord q y).1 :=
    continuous_iff_continuousAt.2 fun y ↦
      (contDiffAt_fst_positiveEndCoord_of_mem q (n := 0) y.property).continuousAt.comp
        continuous_subtypeVal.continuousAt
  let U : Set Y := ⋃ q ∈ {q : Puncture | q ≠ .inf}, {y | T₁ < (positiveEndCoord q y).1}
  let C : Set Y := ⋃ q ∈ {q : Puncture | q ≠ .inf}, {y | T' ≤ (positiveEndCoord q y).1}
  have hU : IsOpen U := isOpen_biUnion fun q _ ↦ isOpen_lt continuous_const (hcoord q)
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun q _ ↦
    isClosed_le continuous_const (hcoord q)
  have hCU : C ⊆ U := biUnion_mono subset_rfl fun q _ y hy ↦ hT₁'.trans_le hy
  have hφU : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : Y × F ↦ (⟨u p.1, φ p.1 p.2⟩ : TangentBundle I M)) (U ×ˢ univ) := by
    rintro ⟨y, v⟩ ⟨hy, -⟩
    obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hW := ((isOpen_setOf_lt_fst_positiveEndCoord q hT).prod isOpen_univ).mem_nhds
      (⟨hT₁.trans hy, mem_univ v⟩ : ((y : ℝ × ℝ), v) ∈ _ ×ˢ univ)
    refine (((hψ q).contMDiffAt hW).comp (y, v) (hvalF (y, v))).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_lt continuous_const (hcoord q)).prod isOpen_univ).mem_nhds
      (⟨hy, mem_univ v⟩ : (y, v) ∈ {y : Y | T₁ < (positiveEndCoord q y).1} ×ˢ univ)] with p hp
    simp only [Function.comp_apply, hφψ q hq _ (le_of_lt hp.1)]
  obtain ⟨χ, hχ, hχJ, hχσ, hχC⟩ := h.exists_contMDiff_unitary_frame_eqOn_of_frame
    (f := fun y : Y ↦ u y) (K := fun y ↦ J y) (φ₀ := fun y ↦ φ y) (G := F)
    (hu.comp_contMDiff hval fun y ↦ y.property) (fun y ↦ hJ y y.property)
    (hJs.comp_contMDiff hval fun y ↦ y.property)
    (hφ.comp_continuous hvalF.continuous fun p ↦ ⟨p.1.property, mem_univ _⟩)
    (fun y ↦ hφJ y y.property) hU hC hCU hφU fun y hy v w ↦ by
      obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hy
      rw [hφψ q hq y (hT₁'.le.trans hy)]
      exact hψσ q y (hTT'.trans_le hy) v w
  obtain ⟨X, hX, hXχ⟩ := exists_contMDiffOn_extension φ hχ
  refine ⟨X, hX, fun z hz ↦ hXχ ⟨z, hz⟩ ▸ hχJ ⟨z, hz⟩, fun z hz ↦ hXχ ⟨z, hz⟩ ▸ hχσ ⟨z, hz⟩,
    fun q hq z hz ↦ ?_⟩
  have hzS := mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord
    ((hT.trans_lt hTT').trans_le hz)
  exact (hXχ ⟨z, hzS⟩).trans ((hχC ⟨z, hzS⟩ (mem_biUnion hq hz)).trans
    (hφψ q hq z (hT₁'.le.trans hz)))

/-! ### Matching a frame on one end up to a loop -/

/-- A smooth function of the height which is the identity on `[b, c]`, constant from `T'` on, and
greater than `T` everywhere. -/
private theorem exists_contDiff_clamp (hTT' : T < T') : ∃ (c : ℝ) (b : ℝ) (p : ℝ → ℝ),
    T < b ∧ b < c ∧ c < T' ∧ ContDiff ℝ n p ∧ (∀ s, T < p s) ∧ (∀ s ∈ Icc b c, p s = s) ∧
      ∀ s, T' ≤ s → p s = T' := by
  obtain ⟨a, haT, haT'⟩ := exists_between hTT'
  obtain ⟨b, hab, hbT'⟩ := exists_between haT'
  obtain ⟨c, hbc, hcT'⟩ := exists_between hbT'
  refine ⟨c, b, fun s ↦ smoothLowerTruncation T' c (smoothLowerTruncation a b s),
    haT.trans hab, hbc, hcT', (contDiff_smoothLowerTruncation _ _).comp
      (contDiff_smoothLowerTruncation _ _), fun s ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact haT.trans_le ((le_min haT'.le (le_smoothLowerTruncation hab.le s)).trans
      (smoothLowerTruncation_mem_uIcc T' c _).1)
  · dsimp only
    rw [smoothLowerTruncation_of_right_le hab hs.1, smoothLowerTruncation_of_one_le_div]
    rw [one_le_div_of_neg (by linarith)]
    linarith [hs.2]
  · dsimp only
    rw [smoothLowerTruncation_of_right_le hab (hbT'.le.trans hs),
      smoothLowerTruncation_of_div_nonpos]
    exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] in
/-- A `Cⁿ` frame over an open set of the plane is `Cⁿ` at each of its points. -/
private theorem contMDiffAt_frame_of_isOpen {φ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, φ p.1 p.2⟩ : TangentBundle I M)) (V ×ˢ univ))
    {z : ℝ × ℝ} (hz : z ∈ V) (v : F) : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, φ p.1 p.2⟩ : TangentBundle I M)) (z, v) :=
  hφ.contMDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨hz, mem_univ v⟩)

omit [FiniteDimensional ℝ E] in
/-- **The transition between two unitary frames over an open set.** Two `Cⁿ` unitary frames `χ₁` and
`ψ` over an open set `V` differ there by a `Cⁿ` family of unitary automorphisms, `χ₁ = ψ ∘ k`. -/
private theorem exists_contDiffAt_unitary_transition (h : σ.IsNondegenerate) {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) {χ₁ ψ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hχ₁ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ₁ p.1 p.2⟩ : TangentBundle I M)) (V ×ˢ univ))
    (hχ₁J : ∀ z ∈ V, ∀ v, χ₁ z (Complex.I • v) = J z (χ₁ z v))
    (hχ₁σ : ∀ z ∈ V, ∀ v w, σ.eval₂ (u z) (χ₁ z v) (χ₁ z w) = (inner ℂ v w).im)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, ψ p.1 p.2⟩ : TangentBundle I M)) (V ×ˢ univ))
    (hψJ : ∀ z ∈ V, ∀ v, ψ z (Complex.I • v) = J z (ψ z v))
    (hψσ : ∀ z ∈ V, ∀ v w, σ.eval₂ (u z) (ψ z v) (ψ z w) = (inner ℂ v w).im) :
    ∃ k : ℝ × ℝ → F ≃ₗᵢ[ℂ] F, (∀ z ∈ V, ∀ v, ψ z (k z v) = χ₁ z v) ∧
      ∀ z ∈ V, ∀ v, ContDiffAt ℝ n (fun z ↦ k z v) z := by
  have hk (z : ℝ × ℝ) : ∃ k : F ≃ₗᵢ[ℂ] F, z ∈ V → ∀ v, ψ z (k v) = χ₁ z v := by
    by_cases hz : z ∈ V
    · obtain ⟨k, hk⟩ := exists_linearIsometryEquiv h (hχ₁J z hz) (hψJ z hz) (hχ₁σ z hz) (hψσ z hz)
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨.refl ℂ F, fun h ↦ absurd h hz⟩
  choose k hk using hk
  refine ⟨k, hk, fun z hz v ↦ ?_⟩
  have hK := contMDiffAt_iff_contDiffAt.1 (contMDiffAt_trans_symm_of_contMDiffAt_frame (F := E)
    (E := (TangentSpace I : M → Type _)) (f := u) (φ := χ₁) (ψ := ψ)
    (fun v ↦ (contMDiffAt_frame_of_isOpen hV hχ₁ hz v).comp z
      (contMDiffAt_id.prodMk contMDiffAt_const))
    fun v ↦ (contMDiffAt_frame_of_isOpen hV hψ hz v).comp z
      (contMDiffAt_id.prodMk contMDiffAt_const))
  refine (hK.clm_apply (contDiffAt_const (c := v))).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hz] with y hy
  exact ((ψ y).symm_apply_eq.2 (hk y hy v).symm).symm

omit [FiniteDimensional ℝ E] in
/-- **Smoothness of a frame glued along an end.** A frame `χ` along `u : S → M` which agrees with a
`Cⁿ` frame `χ₁` below the height `c` of the end `q`, and with `ψ z ∘ κ(s, t)` beyond a height
`b < c`, for a `Cⁿ` frame `ψ` and a `Cⁿ` family `κ` on the cylinder of period one in `t`, is
`Cⁿ`. -/
private theorem contMDiffOn_of_eq_of_eq_comp (q : Puncture) (hT : 0 ≤ T) {b c : ℝ} (hTb : T < b)
    (hbc : b < c) {χ χ₁ ψ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hχ₁ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ₁ p.1 p.2⟩ : TangentBundle I M))
      (thricePuncturedSphereReal ×ˢ univ))
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, ψ p.1 p.2⟩ : TangentBundle I M))
      ({z | T < (positiveEndCoord q z).1} ×ˢ univ))
    {κ : ℝ × ℝ → F ≃ₗᵢ[ℂ] F} (hκ : ∀ v, ContDiff ℝ n fun ζ ↦ κ ζ v)
    (hκ1 : ∀ ζ, κ (ζ + (0, 1)) = κ ζ)
    (hχχ₁ : ∀ z, (positiveEndCoord q z).1 < c → χ z = χ₁ z)
    (hχψ : ∀ z, b < (positiveEndCoord q z).1 → ∀ v, χ z v = ψ z (κ (positiveEndCoord q z) v)) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M))
      (thricePuncturedSphereReal ×ˢ univ) := by
  rintro ⟨z, v⟩ ⟨hz, -⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases lt_or_ge (positiveEndCoord q z).1 c with hzc | hzc
  · refine (contMDiffAt_frame_of_isOpen isOpen_thricePuncturedSphereReal hχ₁ hz
      v).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually
      ((contDiffAt_fst_positiveEndCoord_of_mem q (n := 0) hz).continuousAt.eventually
        (gt_mem_nhds hzc))] with y hy
    rw [hχχ₁ _ hy]
  · have hzb : b < (positiveEndCoord q z).1 := hbc.trans_le hzc
    let K (ζ : ℝ × ℝ) : F →L[ℝ] F := (κ ζ).toContinuousLinearEquiv.restrictScalars' ℝ
    have hK : ContDiff ℝ n K := contDiff_clm_apply_iff.2 fun v ↦ by simpa [K] using hκ v
    have hKz : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) n
        (fun y : (ℝ × ℝ) × F ↦ K (positiveEndCoord q y.1) y.2) (z, v) :=
      ((contDiffAt_comp_positiveEndCoord q hK (fun ζ ↦ by simp only [K, hκ1])
        (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)).contMDiffAt.comp
          (z, v) contMDiffAt_fst).clm_apply contMDiffAt_snd
    refine ((contMDiffAt_frame_of_isOpen (isOpen_setOf_lt_fst_positiveEndCoord q hT) hψ
      (hTb.trans hzb) _).comp (z, v) (contMDiffAt_fst.prodMk hKz)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually
      ((isOpen_setOf_lt_fst_positiveEndCoord q (hT.trans hTb.le)).mem_nhds hzb)] with y hy
    simp [hχψ _ hy, K]

omit [FiniteDimensional ℝ E] in
/-- **Matching a unitary frame on one end up to a loop.** Let `χ₁` be a `Cⁿ` unitary frame along
`u : S → M`, and `ψ` a `Cⁿ` unitary frame beyond the height `T` of the end `q`. Then `χ₁` can be
changed beyond the height `T` of that end to a `Cⁿ` unitary frame `χ` with `χ z = ψ z ∘ g(t)` beyond
the height `T' > T`, for the angular coordinate `t` and a `Cⁿ` loop `g` of unitary automorphisms. -/
private theorem exists_contMDiffOn_unitary_frame_eq_comp_loop (h : σ.IsNondegenerate) (q : Puncture)
    (hT : 0 ≤ T) (hTT' : T < T') {χ₁ ψ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hχ₁ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ₁ p.1 p.2⟩ : TangentBundle I M))
      (thricePuncturedSphereReal ×ˢ univ))
    (hχ₁J : ∀ z ∈ thricePuncturedSphereReal, ∀ v, χ₁ z (Complex.I • v) = J z (χ₁ z v))
    (hχ₁σ : ∀ z ∈ thricePuncturedSphereReal, ∀ v w,
      σ.eval₂ (u z) (χ₁ z v) (χ₁ z w) = (inner ℂ v w).im)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, ψ p.1 p.2⟩ : TangentBundle I M))
      ({z | T < (positiveEndCoord q z).1} ×ˢ univ))
    (hψJ : ∀ z, T < (positiveEndCoord q z).1 → ∀ v, ψ z (Complex.I • v) = J z (ψ z v))
    (hψσ : ∀ z, T < (positiveEndCoord q z).1 → ∀ v w,
      σ.eval₂ (u z) (ψ z v) (ψ z w) = (inner ℂ v w).im) :
    ∃ (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)) (g : ℝ → F ≃ₗᵢ[ℂ] F),
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M))
        (thricePuncturedSphereReal ×ˢ univ) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ v, χ z (Complex.I • v) = J z (χ z v)) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ v w,
        σ.eval₂ (u z) (χ z v) (χ z w) = (inner ℂ v w).im) ∧
      (∀ z, (positiveEndCoord q z).1 ≤ T → χ z = χ₁ z) ∧
      (∀ v, ContDiff ℝ n fun t ↦ g t v) ∧ Function.Periodic g 1 ∧
      ∀ z, T' ≤ (positiveEndCoord q z).1 → ∀ v, χ z v = ψ z (g (positiveEndCoord q z).2 v) := by
  classical
  have hS {z : ℝ × ℝ} (hz : T < (positiveEndCoord q z).1) : z ∈ thricePuncturedSphereReal :=
    mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord (hT.trans_lt hz)
  have hW := isOpen_setOf_lt_fst_positiveEndCoord q hT
  obtain ⟨k, hk, hkn⟩ := exists_contDiffAt_unitary_transition h hW
    (hχ₁.mono (prod_mono_left fun _ hz ↦ hS hz)) (fun z hz ↦ hχ₁J z (hS hz))
    (fun z hz ↦ hχ₁σ z (hS hz)) hψ hψJ hψσ
  -- Read `k` on the cylinder at the clamped height `p s`, so that it is constant in `s ≥ T'`.
  obtain ⟨c, b, p, hTb, hbc, hcT', hp, hpT, hpid, hpT'⟩ := exists_contDiff_clamp (n := n) hTT'
  let κ (ζ : ℝ × ℝ) : F ≃ₗᵢ[ℂ] F := k (positiveEndChart q (p ζ.1, ζ.2))
  have hκ (v : F) : ContDiff ℝ n fun ζ ↦ κ ζ v := contDiff_iff_contDiffAt.2 fun ζ ↦
    (hkn _ (by simpa using hpT ζ.1) v).comp ζ ((contDiff_positiveEndChart q n).comp
      ((hp.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt
  have hκ1 (ζ : ℝ × ℝ) : κ (ζ + (0, 1)) = κ ζ := by
    simp only [κ, Prod.fst_add, Prod.snd_add, add_zero, positiveEndChart_add_one]
  have hκT' (s t : ℝ) (hs : T' ≤ s) : κ (s, t) = κ (T', t) := by
    simp only [κ, hpT' s hs, hpT' T' le_rfl]
  let χ (z : ℝ × ℝ) : F ≃L[ℝ] TangentSpace I (u z) :=
    if (positiveEndCoord q z).1 ≤ c then χ₁ z
    else ((κ (positiveEndCoord q z)).toContinuousLinearEquiv.restrictScalars' ℝ).trans (ψ z)
  have hχ₀ {z : ℝ × ℝ} (hz : (positiveEndCoord q z).1 ≤ c) : χ z = χ₁ z := ite_eq_left hz
  have hχ {z : ℝ × ℝ} (hz : b ≤ (positiveEndCoord q z).1) (v : F) :
      χ z v = ψ z (κ (positiveEndCoord q z) v) := by
    by_cases hzc : (positiveEndCoord q z).1 ≤ c
    · have hκz : κ (positiveEndCoord q z) = k z := by
        simp only [κ, hpid _ ⟨hz, hzc⟩]
        exact congrArg k (positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord
          (hT.trans_lt (hTb.trans_le hz)))
      rw [hχ₀ hzc, hκz, hk z (hTb.trans_le hz)]
    · simp [χ, hzc]
  refine ⟨χ, fun t ↦ κ (T', t), ?_, fun z hz v ↦ ?_, fun z hz v w ↦ ?_,
    fun z hz ↦ hχ₀ (hz.trans (hTb.trans hbc).le),
    fun v ↦ (hκ v).comp (contDiff_const.prodMk contDiff_id),
    fun t ↦ by simpa using hκ1 (T', t), fun z hz v ↦ ?_⟩
  · exact contMDiffOn_of_eq_of_eq_comp q hT hTb hbc hχ₁ hψ hκ hκ1 (fun z hz ↦ hχ₀ hz.le)
      fun z hz ↦ hχ hz.le
  · by_cases hzc : (positiveEndCoord q z).1 ≤ c
    · rw [hχ₀ hzc, hχ₁J z hz]
    · have hzb := hbc.le.trans (not_le.1 hzc).le
      rw [hχ hzb, hχ hzb, map_smul, hψJ z (hTb.trans_le hzb)]
  · by_cases hzc : (positiveEndCoord q z).1 ≤ c
    · rw [hχ₀ hzc, hχ₁σ z hz]
    · have hzb := hbc.le.trans (not_le.1 hzc).le
      rw [hχ hzb, hχ hzb, hψσ z (hTb.trans_le hzb), LinearIsometryEquiv.inner_map_map]
  · exact (hχ (hbc.le.trans (hcT'.le.trans hz)) v).trans
      (congrArg (fun k : F ≃ₗᵢ[ℂ] F ↦ ψ z (k v)) (hκT' _ _ hz))

/-! ### Unitary frames with prescribed ends -/

/-- **Unitary frames along a pair of pants with prescribed ends.** Let `σ` be a nondegenerate
two-form on `M`, `u : S → M` a `Cⁿ` map of the pair of pants, and `J z` complex structures on
`T_(u z) M` compatible with `σ` which depend in a `Cⁿ` way on `z ∈ S`. Let `ψ_q` be frames of
`u^* TM` over the part of each end `q` beyond the height `T ≥ 0`, which are `Cⁿ`, complex linear for
`J` and carry `Im ⟪·, ·⟫` to `σ`. Then for every `T' > T` there is a frame `χ` of `u^* TM` with the
same properties on all of `S` such that, beyond the height `T'`,

* `χ z = ψ_q z` on the input ends `q = 0, 1`;
* `χ z = ψ_∞ z ∘ g(t)` on the output end, where `t` is the angular coordinate of the positive end
  coordinates `TauCeti.Floer.positiveEndCoord` and `g` a `Cⁿ` family of unitary automorphisms of `F`
  of period one.

The loop `g` cannot be dropped in general: the winding number of its determinant is determined by
`u` and the three given frames. -/
theorem SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_unitary_frame_pairOfPants
    [T2Space M] [SigmaCompactSpace M] [Fact (finrank ℝ E = 2 * finrank ℂ F)]
    (h : σ.IsNondegenerate) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (h.symplecticFormAt (u z)).Compatible (J z))
    (hJs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (u z)
        (J z).toLinearMap.toContinuousLinearMap) thricePuncturedSphereReal)
    (hT : 0 ≤ T) (hTT' : T < T') {ψ : Puncture → ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hψ : ∀ q, ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, ψ q p.1 p.2⟩ : TangentBundle I M))
      ({z | T < (positiveEndCoord q z).1} ×ˢ univ))
    (hψJ : ∀ q z, T < (positiveEndCoord q z).1 → ∀ v, ψ q z (Complex.I • v) = J z (ψ q z v))
    (hψσ : ∀ q z, T < (positiveEndCoord q z).1 → ∀ v w,
      σ.eval₂ (u z) (ψ q z v) (ψ q z w) = (inner ℂ v w).im) :
    ∃ (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z)) (g : ℝ → F ≃ₗᵢ[ℂ] F),
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M))
        (thricePuncturedSphereReal ×ˢ univ) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ v, χ z (Complex.I • v) = J z (χ z v)) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ v w,
        σ.eval₂ (u z) (χ z v) (χ z w) = (inner ℂ v w).im) ∧
      (∀ q, q ≠ .inf → ∀ z, T' ≤ (positiveEndCoord q z).1 → χ z = ψ q z) ∧
      (∀ v, ContDiff ℝ n fun t ↦ g t v) ∧ Function.Periodic g 1 ∧
      ∀ z, T' ≤ (positiveEndCoord .inf z).1 → ∀ v,
        χ z v = ψ .inf z (g (positiveEndCoord .inf z).2 v) := by
  obtain ⟨χ₁, hχ₁, hχ₁J, hχ₁σ, hχ₁ψ⟩ :=
    exists_contMDiffOn_unitary_frame_eq_input h hu hJ hJs hT hTT' hψ hψJ hψσ
  obtain ⟨χ, g, hχ, hχJ, hχσ, hχχ₁, hg, hg1, hχg⟩ :=
    exists_contMDiffOn_unitary_frame_eq_comp_loop h .inf hT hTT' hχ₁ hχ₁J hχ₁σ (hψ .inf)
      (hψJ .inf) (hψσ .inf)
  refine ⟨χ, g, hχ, hχJ, hχσ, fun q hq z hz ↦ ?_, hg, hg1, hχg⟩
  rw [hχχ₁ z ((fst_positiveEndCoord_nonpos_of_ne hq ((hT.trans_lt hTT').trans_le hz)).trans hT),
    hχ₁ψ q hq z hz]

/-! ### Asymptotic frames -/

section Asymptotic

variable {y : Puncture → M} {γ : ∀ q, Path (y q) (y q)}

omit [FiniteDimensional ℝ E] in
/-- If symplectic frames `φ a` converge at every fixed vector to a symplectic frame `φ₀`, and
vectors `v a` converge to `v₀`, then `φ a (v a)` converges to `φ₀ v₀`. -/
private theorem tendsto_totalSpaceMk_frame_apply {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W} {α : Type*} {l : Filter α}
    {f : α → M} {φ : ∀ a, W ≃L[ℝ] TangentSpace I (f a)} {x : M} {φ₀ : W ≃L[ℝ] TangentSpace I x}
    (hφω : ∀ᶠ a in l, ∀ v w, σ.eval₂ (f a) (φ a v) (φ a w) = ω₀ v w)
    (hφ₀ω : ∀ v w, σ.eval₂ x (φ₀ v) (φ₀ w) = ω₀ v w)
    (hφ : ∀ w, Tendsto (fun a ↦ (⟨f a, φ a w⟩ : TangentBundle I M)) l (𝓝 ⟨x, φ₀ w⟩))
    {v : α → W} {v₀ : W} (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a ↦ (⟨f a, φ a (v a)⟩ : TangentBundle I M)) l (𝓝 ⟨x, φ₀ v₀⟩) := by
  classical
  let P (a : α) : SmoothTwoForm.SymplecticFrameSpace σ ω₀ :=
    if ha : ∀ v w, σ.eval₂ (f a) (φ a v) (φ a w) = ω₀ v w then ⟨f a, φ a, ha⟩ else ⟨x, φ₀, hφ₀ω⟩
  have hP : ∀ᶠ a in l, ∀ w,
      (⟨(P a).point, (P a).frame w⟩ : TangentBundle I M) = ⟨f a, φ a w⟩ := by
    filter_upwards [hφω] with a ha w
    have hPa : P a = ⟨f a, φ a, ha⟩ := dite_eq_left ha
    rw [hPa]
  have hPt : Tendsto P l (𝓝 ⟨x, φ₀, hφ₀ω⟩) :=
    SmoothTwoForm.SymplecticFrameSpace.tendsto_nhds_iff.2 fun w ↦
      (hφ w).congr' (hP.mono fun _ ha ↦ (ha w).symm)
  exact ((SmoothTwoForm.SymplecticFrameSpace.continuous_totalSpaceMk_frame_apply.tendsto _).comp
    (hPt.prodMk_nhds hv)).congr' (hP.mono fun a ha ↦ ha (v a))

omit [FiniteDimensional ℝ E] in
/-- **Asymptotics of a frame with prescribed ends.** Let `χ` be a continuous symplectic frame along
a map `u : S → M` of the pair of pants. Suppose that beyond the height `T` it agrees on the input
ends with families `ψ_q`, and on the output end with `ψ_∞ z ∘ g(t)`, for the angular coordinate `t`
of the positive end coordinates and a continuous family `g` of symplectic automorphisms of the model
of period one. If the `ψ_q` converge along the ends to symplectic frames `ρ_q` along the loops
`γ_q`, then `χ` is a frame with asymptotic frames `ρ_0`, `ρ_1` and `t ↦ ρ_∞ t ∘ g(-t)`. The sign is
there because the end chart of the output end and its positive end coordinates have opposite angular
coordinates. -/
theorem Floer.isPairOfPantsFrame_of_eq_ends {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W} {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
    {ψ : Puncture → ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {g : ℝ → W ≃L[ℝ] W}
    {ρ ρ' : ∀ q (t : unitInterval), W ≃L[ℝ] TangentSpace I (γ q t)}
    (hχ : ContinuousOn (fun p : (ℝ × ℝ) × W ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M))
      (thricePuncturedSphereReal ×ˢ univ))
    (hχσ : ∀ z ∈ thricePuncturedSphereReal, ∀ v w, σ.eval₂ (u z) (χ z v) (χ z w) = ω₀ v w)
    (hχψ : ∀ q, q ≠ .inf → ∀ z, T ≤ (positiveEndCoord q z).1 → χ z = ψ q z)
    (hχg : ∀ z, T ≤ (positiveEndCoord .inf z).1 → ∀ v,
      χ z v = ψ .inf z (g (positiveEndCoord .inf z).2 v))
    (hg : ∀ v, Continuous fun t ↦ g t v) (hg1 : Function.Periodic g 1)
    (hgω : ∀ t v w, ω₀ (g t v) (g t w) = ω₀ v w)
    (hρ : ∀ q, SmoothTwoForm.IsSymplecticFrame σ ω₀ (γ q) (ρ q))
    (hψ_input : ∀ q, q ≠ .inf → ∀ (t : unitInterval) v,
      Tendsto (fun z ↦ (⟨u (endChart q z), ψ q (endChart q z) v⟩ : TangentBundle I M))
        (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ q t, ρ q t v⟩))
    (hψ_output : ∀ (t : unitInterval) v,
      Tendsto (fun z ↦ (⟨u (endChart .inf z), ψ .inf (endChart .inf z) v⟩ : TangentBundle I M))
        (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ .inf t, ρ .inf t v⟩))
    (hρ' : ∀ q, q ≠ .inf → ρ' q = ρ q) (hρ'g : ∀ t v, ρ' .inf t v = ρ .inf t (g (-t) v)) :
    IsPairOfPantsFrame σ ω₀ u γ χ ρ' := by
  classical
  refine ⟨hχ, hχσ, fun q ↦ ?_, fun q hq t v ↦ ?_, fun t v ↦ ?_⟩
  · by_cases hq : q = .inf
    · subst hq
      have hgc : Continuous fun t : unitInterval ↦ (g (-t) : W →L[ℝ] W) :=
        continuous_clm_apply.2 fun v ↦ (hg v).comp (by fun_prop)
      have h := (hρ .inf).trans_of_continuous hgc fun t ↦ hgω (-t)
      rwa [show ρ' .inf = fun t : unitInterval ↦ (g (-t)).trans (ρ .inf t) from
        funext fun t ↦ ContinuousLinearEquiv.ext (funext (hρ'g t))]
    · exact hρ' q hq ▸ hρ q
  · rw [hρ' q hq]
    refine (hψ_input q hq t v).congr' ?_
    filter_upwards [(eventually_ge_atTop T).prod_inl (𝓝 (t : ℝ))] with z hz
    rw [hχψ q hq]
    simpa [Puncture.endSign_eq_one hq] using hz
  · have hfar : ∀ᶠ z : ℝ × ℝ in atBot ×ˢ 𝓝 (t : ℝ),
        0 < (positiveEndCoord .inf (endChart .inf z)).1 ∧
          T ≤ (positiveEndCoord .inf (endChart .inf z)).1 := by
      filter_upwards [((eventually_lt_atBot 0).and (eventually_le_atBot (-T))).prod_inl
        (𝓝 (t : ℝ))] with z hz
      rw [fst_positiveEndCoord_endChart, Puncture.endSign_inf]
      constructor <;> linarith [hz.1, hz.2]
    have hgt : Tendsto (fun z : ℝ × ℝ ↦ g (-z.2) v) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (g (-t) v)) :=
      (((hg v).comp continuous_neg).tendsto _).comp tendsto_snd
    rw [hρ'g]
    refine (tendsto_totalSpaceMk_frame_apply ?_ ((hρ .inf).apply_apply t) (hψ_output t)
      hgt).congr' ?_
    · -- Far out on the output end `ψ` consists of symplectic frames, as `χ` and `g` do.
      filter_upwards [hfar] with z hz v w
      have hsymm (v : W) : ψ .inf (endChart .inf z) v =
          χ (endChart .inf z) ((g (positiveEndCoord .inf (endChart .inf z)).2).symm v) := by
        rw [hχg _ hz.2, ContinuousLinearEquiv.apply_symm_apply]
      rw [hsymm, hsymm, hχσ _ (mem_thricePuncturedSphereReal_of_pos_fst_positiveEndCoord hz.1),
        ← hgω (positiveEndCoord .inf (endChart .inf z)).2, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    · filter_upwards [hfar] with z hz
      -- The loop is read at the angular coordinate `-t`, up to an integer.
      obtain ⟨m, hm⟩ := exists_positiveEndCoord_positiveEndChart .inf (-z)
      have hz' : positiveEndChart .inf (-z) = endChart .inf z := by simp [positiveEndChart_apply]
      have hgz : g (positiveEndCoord .inf (endChart .inf z)).2 = g (-z.2) := by
        rw [← hz', hm]
        simpa using hg1.int_mul m (-z.2)
      rw [hχg _ hz.2, hgz]

/-- **Existence of unitary frames with asymptotic frames along a pair of pants.** In the situation
of `TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiffOn_unitary_frame_pairOfPants`, suppose
that the given frames `ψ_q` converge along the ends to symplectic frames `ρ_q` along loops `γ_q`.
Then `u` has a `Cⁿ` frame `χ`, complex linear for `J`, which is a symplectic frame with asymptotic
frames in the sense of `TauCeti.Floer.IsPairOfPantsFrame`. Its asymptotic frames are `ρ_0` and `ρ_1`
at the inputs and `t ↦ ρ_∞ t ∘ g(-t)` at the output, for a `Cⁿ` loop `g` of unitary automorphisms.
-/
theorem SmoothTwoForm.IsNondegenerate.exists_isPairOfPantsFrame_unitary
    [T2Space M] [SigmaCompactSpace M] [Fact (finrank ℝ E = 2 * finrank ℂ F)]
    (h : σ.IsNondegenerate) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (h.symplecticFormAt (u z)).Compatible (J z))
    (hJs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (u z)
        (J z).toLinearMap.toContinuousLinearMap) thricePuncturedSphereReal)
    (hT : 0 ≤ T) (hTT' : T < T') {ψ : Puncture → ∀ z, F ≃L[ℝ] TangentSpace I (u z)}
    (hψ : ∀ q, ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
      (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, ψ q p.1 p.2⟩ : TangentBundle I M))
      ({z | T < (positiveEndCoord q z).1} ×ˢ univ))
    (hψJ : ∀ q z, T < (positiveEndCoord q z).1 → ∀ v, ψ q z (Complex.I • v) = J z (ψ q z v))
    (hψσ : ∀ q z, T < (positiveEndCoord q z).1 → ∀ v w,
      σ.eval₂ (u z) (ψ q z v) (ψ q z w) = (inner ℂ v w).im)
    {ρ : ∀ q (t : unitInterval), F ≃L[ℝ] TangentSpace I (γ q t)}
    (hρ : ∀ q, IsSymplecticFrame σ (imInnerSymplecticForm F) (γ q) (ρ q))
    (hψ_input : ∀ q, q ≠ .inf → ∀ (t : unitInterval) v,
      Tendsto (fun z ↦ (⟨u (endChart q z), ψ q (endChart q z) v⟩ : TangentBundle I M))
        (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ q t, ρ q t v⟩))
    (hψ_output : ∀ (t : unitInterval) v,
      Tendsto (fun z ↦ (⟨u (endChart .inf z), ψ .inf (endChart .inf z) v⟩ : TangentBundle I M))
        (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ .inf t, ρ .inf t v⟩)) :
    ∃ (χ : ∀ z, F ≃L[ℝ] TangentSpace I (u z))
      (ρ' : ∀ q (t : unitInterval), F ≃L[ℝ] TangentSpace I (γ q t)) (g : ℝ → F ≃ₗᵢ[ℂ] F),
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, F)) I.tangent n
        (fun p : (ℝ × ℝ) × F ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M))
        (thricePuncturedSphereReal ×ˢ univ) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ v, χ z (Complex.I • v) = J z (χ z v)) ∧
      IsPairOfPantsFrame σ (imInnerSymplecticForm F) u γ χ ρ' ∧
      (∀ q, q ≠ .inf → ρ' q = ρ q) ∧ (∀ t v, ρ' .inf t v = ρ .inf t (g (-t) v)) ∧
      (∀ v, ContDiff ℝ n fun t ↦ g t v) ∧ Function.Periodic g 1 := by
  classical
  obtain ⟨χ, g, hχ, hχJ, hχσ, hχψ, hg, hg1, hχg⟩ :=
    h.exists_contMDiffOn_unitary_frame_pairOfPants hu hJ hJs hT hTT' hψ hψJ hψσ
  let G (t : ℝ) : F ≃L[ℝ] F := (g t).toContinuousLinearEquiv.restrictScalars' ℝ
  have hG (t : ℝ) (v : F) : G t v = g t v := by simp [G]
  let ρ' (q : Puncture) (t : unitInterval) : F ≃L[ℝ] TangentSpace I (γ q t) :=
    if q = .inf then (G (-t)).trans (ρ q t) else ρ q t
  have hρ' (q : Puncture) (hq : q ≠ .inf) : ρ' q = ρ q := funext fun t ↦ ite_eq_right hq
  have hρ'g (t : unitInterval) (v : F) : ρ' .inf t v = ρ .inf t (g (-t) v) := by simp [ρ', hG]
  refine ⟨χ, ρ', g, hχ, hχJ, ?_, hρ', hρ'g, hg, hg1⟩
  refine Floer.isPairOfPantsFrame_of_eq_ends (T := T') (ψ := ψ) (g := G) hχ.continuousOn
    (fun z hz v w ↦ ?_) hχψ (fun z hz v ↦ ?_) (fun v ↦ ?_) (fun t ↦ ?_) (fun t v w ↦ ?_) hρ hψ_input
    hψ_output hρ' fun t v ↦ ?_
  · rw [hχσ z hz, imInnerSymplecticForm_apply]
  · rw [hχg z hz, hG]
  · simpa only [hG] using (hg v).continuous
  · simp only [G, hg1 t]
  · rw [hG, hG, imInnerSymplecticForm_apply, imInnerSymplecticForm_apply,
      LinearIsometryEquiv.inner_map_map]
  · rw [hρ'g, hG]

end Asymptotic

end TauCeti
