/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.Manifold.Affine
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Ends of the pair of pants read through affine maps

An end of a sphere whose punctures move, such as an input end with centre `c` and scale `a` of a
sphere with moving input ends, is the image of an end of the pair of pants under the affine map
`A(w) = c + a w`. This file records how the ends of the pair of pants and the data on them behave
under such a map, for use both by compactness arguments on spheres with moving input ends and by
the asymptotic analysis of their ends.

* `TauCeti.Floer.endRegion q T` is the part `s > T` of the end of the puncture `q`, in real
  coordinates: the points off the centre of `q` whose positive longitudinal coordinate exceeds `T`
  (`TauCeti.Floer.mem_endRegion`), which for `T ≥ 0` are all the points beyond the height `T`
  (`TauCeti.Floer.mem_endRegion_of_lt_fst_positiveEndCoord`). It is open
  (`TauCeti.Floer.isOpen_endRegion`) and contains the part `s > T` of the positive end chart
  (`TauCeti.Floer.positiveEndChart_mem_endRegion`).
* Read through `A⁻¹`, the part `s > T` of the end of `q` moved by `A(w) = c + a w` lies off the
  moved centre `c + a c_q` (`TauCeti.Floer.equivRealProdCLM_symm_ne_add_mul_endCenter`) and is
  covered by the moved end chart `A ∘ φ'_q`
  (`TauCeti.Floer.realChart_add_mul_positiveEndChart_positiveEndCoord`); a function with compact
  support there vanishes in that chart outside a finite band `(T, b) × ℝ`
  (`TauCeti.Floer.exists_forall_realChart_add_mul_positiveEndChart_eq_zero`).
* The end chart of `0` moved by `A` is the end lift `z ↦ c + a φ₀(z)` of the input end with centre
  `c` and scale `a` (`TauCeti.Floer.realChart_add_mul_endChart_zero`,
  `TauCeti.Floer.realChart_add_mul_positiveEndChart_zero`, and as maps
  `TauCeti.Floer.realChart_add_mul_comp_positiveEndChart_zero`); for `c = 0` and `a = 1` it is the
  end chart of `0` (`TauCeti.Floer.realChart_zero_add_one_mul_cylindricalEndLift_zero`). The end
  chart `φ'_q` moved by a real translation `w ↦ c + 1 w` is the translate `ζ ↦ φ'_q(ζ) + (c, 0)`
  (`TauCeti.Floer.realChart_ofReal_add_one_mul_comp_positiveEndChart`).
* The moved positive end chart `A ∘ φ'_q` is holomorphic
  (`TauCeti.Floer.isComplexLinearMap_fderiv_realChart_add_mul_comp_positiveEndChart`), with
  Jacobian `4π² |z - (c + a c_q)|²` at the point `z` it reaches, where `c_q` is the centre of `q`
  (`TauCeti.Floer.det_fderiv_realChart_add_mul_comp_positiveEndChart`): the Jacobian of `φ'_q`
  times `|a|²`. So for `a ≠ 0` its derivative vanishes nowhere
  (`TauCeti.Floer.fderiv_realChart_add_mul_comp_positiveEndChart_ne_zero`).
* The pullback of a datum `K` along `A ∘ φ'_q` is the pullback along `φ'_q` of the datum
  `w ↦ K(A w) ∘ (a ·)`
  (`TauCeti.Floer.perturbationPullback_realChart_add_mul_comp_positiveEndChart`).
* If the datum `w ↦ K(A w) ∘ (a ·)` is `H_q(t) dt` beyond `T₀` on the end `q`, the pullback of `K`
  along `A ∘ φ'_q` is the cylindrical datum `H'_q(t) dt` of the positive end there
  (`perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineReal_of_le` and
  `perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineImag_of_le`, in the
  namespace `TauCeti.Floer`).
* If the pullback of a datum `K` along `A ∘ φ_q` is `H(t) dt` beyond `T`, then `K(A w) ∘ (a ·)` is
  `H(t(w))` times the angular form of `q` there
  (`TauCeti.Floer.comp_mul_eq_smul_endAngularForm`). In particular, if the pullback of `K` along
  the end lift `z ↦ c + a φ₀(z)` of an input end, or along `φ_∞`, is `H(t) dt` beyond `T₀`, this
  holds beyond every positive `T ≥ T₀` on the end `0` read through `A`, respectively on the end `∞`
  read through `w ↦ 0 + 1 w`
  (`TauCeti.Floer.comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_zero` and
  `TauCeti.Floer.comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_inf`). If the pullback
  of `K` along `φ_∞` is `H_∞(t) dt` beyond the height `2`, then beyond the height `2` of the end
  `∞` the datum `K` is the pair-of-pants datum whose only nonzero Hamiltonian is `H_∞`, at `∞`
  (`TauCeti.Floer.eq_pairOfPantsPerturbation_single_inf_of_cylindricalEndLift_inf`).
* A map `u` which is `Cⁿ`, `n ≥ 1`, on an open set containing the image under `A` of the part
  `s > T` of the end of `q` is differentiable on that image, so are the components of a datum `K`
  read as `H_q(t) dt` there, and the reading `u ∘ A` is `Cⁿ` on the part `s > T` of the end
  (`TauCeti.Floer.mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul`).
* If the datum `w ↦ K(A w) ∘ (a ·)` is `H_q(t) dt` far out on the end `q`, a solution `u` of the
  Floer equation for `K` there reads in the moved end chart `A ∘ φ'_q` as a solution of the
  cylindrical equation of the end
  (`TauCeti.SymplecticForm.floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero`),
  and conversely a map whose reading in the moved end chart solves the cylindrical equation of the
  end there solves the Floer equation for `K`
  (`floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero_iff` in the namespace
  `TauCeti.SymplecticForm`).
-/

public section

open Complex Function Set
open scoped Manifold
open TauCeti.Complex (realChart realChart_apply)
open TauCeti.ThricePuncturedSphere

namespace TauCeti.Floer

/-- The part `s > T` of the end of `q` in real coordinates: the points off the centre of `q`
whose positive longitudinal coordinate exceeds `T`. -/
def endRegion (q : Puncture) (T : ℝ) : Set (ℝ × ℝ) :=
  {z | equivRealProdCLM.symm z ≠ q.endCenter ∧ T < (positiveEndCoord q z).1}

/-- A point lies in the part `s > T` of the end of `q` when it is off the centre of `q` and its
positive longitudinal coordinate exceeds `T`. -/
@[simp] theorem mem_endRegion {q : Puncture} {T : ℝ} {z : ℝ × ℝ} :
    z ∈ endRegion q T ↔ equivRealProdCLM.symm z ≠ q.endCenter ∧ T < (positiveEndCoord q z).1 :=
  .rfl

/-- The part `s > T` of the end of `q` is open. -/
theorem isOpen_endRegion (q : Puncture) (T : ℝ) : IsOpen (endRegion q T) :=
  isOpen_iff_mem_nhds.2 fun _ hz ↦ by
    obtain ⟨hc, hT⟩ := mem_endRegion.1 hz
    exact (equivRealProdCLM.symm.continuous.continuousAt.eventually_ne hc).and
      (continuousAt_const.eventually_lt (continuousAt_fst_positiveEndCoord q hc) hT)

/-- Beyond a nonnegative height `T` of the end `q`, every point lies in the part `s > T` of that
end: a positive height keeps it off the centre. -/
theorem mem_endRegion_of_lt_fst_positiveEndCoord {q : Puncture} {T : ℝ} (hT : 0 ≤ T)
    {z : ℝ × ℝ} (hz : T < (positiveEndCoord q z).1) : z ∈ endRegion q T :=
  mem_endRegion.2 ⟨q.ne_endCenter_of_endSign_mul_re_endCoord_pos
    (by rw [← fst_positiveEndCoord]; exact hT.trans_lt hz), hz⟩

/-- The positive end chart of `q` sends the part `s > T` of the half-plane into the part `s > T`
of the end of `q`. -/
theorem positiveEndChart_mem_endRegion (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T < ζ.1) : positiveEndChart q ζ ∈ endRegion q T := by
  refine mem_endRegion.2 ⟨?_, ?_⟩
  · rw [positiveEndChart_apply]
    exact equivRealProdCLM_symm_endChart_ne_endCenter q _
  · rwa [fst_positiveEndCoord_positiveEndChart]

/-- A point whose image under `w ↦ (w - c) / a` lies off the centre `c_q` of the end `q` lies off
the moved centre `c + a c_q`. -/
theorem equivRealProdCLM_symm_ne_add_mul_endCenter {q : Puncture} {c a : ℂ} (ha : a ≠ 0)
    {z : ℝ × ℝ} (hz : equivRealProdCLM.symm (realChart (fun w ↦ (w - c) / a) z) ≠ q.endCenter) :
    equivRealProdCLM.symm z ≠ c + a * q.endCenter := fun h ↦ hz (by
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart, h, add_sub_cancel_left,
    mul_div_cancel_left₀ _ ha])

/-- A point of the part `s > T` of the end `q` moved by `A(w) = c + a w` is the image under the
moved end chart `A ∘ φ'_q` of its end coordinates read through `A⁻¹`. -/
theorem realChart_add_mul_positiveEndChart_positiveEndCoord {q : Puncture} {c a : ℂ} (ha : a ≠ 0)
    {T : ℝ} {z : ℝ × ℝ} (hz : realChart (fun w ↦ (w - c) / a) z ∈ endRegion q T) :
    realChart (fun w ↦ c + a * w)
      (positiveEndChart q (positiveEndCoord q (realChart (fun w ↦ (w - c) / a) z))) = z := by
  rw [positiveEndChart_positiveEndCoord q (mem_endRegion.1 hz).1,
    TauCeti.Complex.realChart_add_mul_realChart_sub_div ha]

/-- A function with compact support in the part `s > T` of the end `q` moved by `A(w) = c + a w`
vanishes in the moved end chart `A ∘ φ'_q` outside a finite band `(T, b) × ℝ`. -/
theorem exists_forall_realChart_add_mul_positiveEndChart_eq_zero {M : Type*} [Zero M]
    {q : Puncture} {c a : ℂ} (ha : a ≠ 0) {T : ℝ} {f : ℝ × ℝ → M} (hfc : HasCompactSupport f)
    (hfT : tsupport f ⊆ realChart (fun w ↦ (w - c) / a) ⁻¹' endRegion q T) :
    ∃ b, ∀ s t, s ∉ Ioo T b →
      f (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) = 0 := by
  -- The longitudinal coordinate of the moved end is bounded on the support of `f`.
  obtain ⟨N, hN⟩ := hfc.isCompact.exists_bound_of_continuousOn fun z hz ↦
    ((continuousAt_fst_positiveEndCoord q (mem_endRegion.1 (hfT hz)).1).comp
      (TauCeti.Complex.contDiff_realChart (n := 0)
        (by fun_prop)).continuous.continuousAt).continuousWithinAt
  refine ⟨max N T + 1, fun s t hs ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hs ?_⟩
  have hfst : (positiveEndCoord q (realChart (fun w ↦ (w - c) / a)
      (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))))).1 = s := by
    rw [TauCeti.Complex.realChart_sub_div_realChart_add_mul ha,
      fst_positiveEndCoord_positiveEndChart]
  have hT := (mem_endRegion.1 (hfT h)).2
  have hNs := (Real.le_norm_self _).trans (hN _ h)
  simp only [comp_apply, hfst] at hT hNs
  exact ⟨hT, by linarith [le_max_left N T]⟩

/-- If an affine map sends the part `s > T` of the positive end chart of `q` into `U`, it sends the
part `s > T` of the end of `q` into `U`. -/
private theorem mapsTo_realChart_endRegion {q : Puncture} {c a : ℂ} {T : ℝ} {U : Set (ℝ × ℝ)}
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U) :
    MapsTo (realChart fun w ↦ c + a * w) (endRegion q T) U := fun z hz ↦ by
  simpa only [positiveEndChart_positiveEndCoord q (mem_endRegion.1 hz).1] using
    hUq _ (mem_endRegion.1 hz).2

/-- The end chart of `0` moved by `w ↦ c + a w` is the end lift `z ↦ c + a φ₀(z)` of the input end
with centre `c` and scale `a`. -/
theorem realChart_add_mul_endChart_zero (c a : ℂ) (z : ℝ × ℝ) :
    realChart (fun w ↦ c + a * w) (endChart .zero z) =
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) z := by
  rw [realChart_apply, realChart_apply, equivRealProdCLM_symm_endChart]

/-- The end lift `z ↦ 0 + 1 φ₀(z)` of the input end with centre `0` and scale `1` is the end chart
of `0`. -/
theorem realChart_zero_add_one_mul_cylindricalEndLift_zero :
    realChart (fun z ↦ (0 : ℂ) + 1 * Puncture.zero.cylindricalEndLift z) = endChart .zero := by
  funext z
  rw [← realChart_add_mul_endChart_zero, TauCeti.Complex.realChart_zero_add_one_mul]

/-- The positive end chart of `0` moved by `w ↦ c + a w` is the end lift `z ↦ c + a φ₀(z)` of the
input end with centre `c` and scale `a`. -/
theorem realChart_add_mul_positiveEndChart_zero (c a : ℂ) (ζ : ℝ × ℝ) :
    realChart (fun w ↦ c + a * w) (positiveEndChart .zero ζ) =
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ := by
  rw [positiveEndChart_apply, Puncture.endSign_zero, one_smul, realChart_add_mul_endChart_zero]

/-- The positive end chart of `0` moved by `w ↦ c + a w` is the end lift `z ↦ c + a φ₀(z)` of the
input end with centre `c` and scale `a`, as maps. -/
theorem realChart_add_mul_comp_positiveEndChart_zero (c a : ℂ) :
    (realChart fun w ↦ c + a * w) ∘ positiveEndChart .zero =
      realChart fun z ↦ c + a * Puncture.zero.cylindricalEndLift z :=
  funext (realChart_add_mul_positiveEndChart_zero c a)

/-- The end chart `φ'_q` moved by the real translation `w ↦ c + 1 w` is `ζ ↦ φ'_q(ζ) + (c, 0)`: the
translated ends are moved ends. -/
theorem realChart_ofReal_add_one_mul_comp_positiveEndChart (q : Puncture) (c : ℝ) :
    realChart (fun w ↦ (c : ℂ) + 1 * w) ∘ positiveEndChart q =
      fun ζ ↦ positiveEndChart q ζ + (c, 0) :=
  funext fun _ ↦ TauCeti.Complex.realChart_ofReal_add_one_mul c _

/-- The derivative of the moved positive end chart `A ∘ φ'_q`, `A(w) = c + a w`, is that of `A`
at `φ'_q(ζ)` after that of `φ'_q`. -/
theorem fderiv_realChart_add_mul_comp_positiveEndChart (q : Puncture) (c a : ℂ)
    (ζ : ℝ × ℝ) :
    fderiv ℝ (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ =
      (fderiv ℝ (realChart fun w ↦ c + a * w) (positiveEndChart q ζ)).comp
        (fderiv ℝ (positiveEndChart q) ζ) :=
  fderiv_comp ζ
    (TauCeti.Complex.hasFDerivAt_realChart ((hasDerivAt_const_mul a).const_add c)).differentiableAt
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)

/-- The derivative of the moved chart `A ∘ φ'_q` along `(1, 0)` is `a` times that of `φ'_q`, read as
complex numbers. -/
theorem fderiv_realChart_add_mul_comp_positiveEndChart_one_zero (q : Puncture) (c a : ℂ)
    (ζ : ℝ × ℝ) :
    fderiv ℝ (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ (1, 0) =
      Complex.equivRealProdCLM
        (a * Complex.equivRealProdCLM.symm (fderiv ℝ (positiveEndChart q) ζ (1, 0))) := by
  rw [fderiv_realChart_add_mul_comp_positiveEndChart, ContinuousLinearMap.comp_apply,
    TauCeti.Complex.fderiv_realChart_apply ((hasDerivAt_const_mul a).const_add c)]

/-- The positive end chart of `q` moved by `w ↦ c + a w` is holomorphic. -/
theorem isComplexLinearMap_fderiv_realChart_add_mul_comp_positiveEndChart (q : Puncture)
    (c a : ℂ) (ζ : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product ℝ)
      (fderiv ℝ (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ :
        ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  rw [fderiv_realChart_add_mul_comp_positiveEndChart, ContinuousLinearMap.toLinearMap_comp]
  exact (isComplexLinearMap_fderiv_realChart ((hasDerivAt_const_mul a).const_add c)).comp
    (isComplexLinearMap_fderiv_positiveEndChart q ζ)

/-- The Jacobian of the positive end chart of `q` moved by `w ↦ c + a w` at `ζ` is
`4π² |z - (c + a c_q)|²` at its image `z`, where `c_q` is the centre of the end: the Jacobian of
the positive end chart times `|a|²`. -/
theorem det_fderiv_realChart_add_mul_comp_positiveEndChart (q : Puncture) (c a : ℂ)
    (ζ : ℝ × ℝ) :
    (fderiv ℝ (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ).det =
      4 * Real.pi ^ 2 * ‖equivRealProdCLM.symm
        ((realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ) - (c + a * q.endCenter)‖ ^ 2 := by
  -- The Jacobian of a composition is the product of the Jacobians.
  rw [fderiv_realChart_add_mul_comp_positiveEndChart, ContinuousLinearMap.det_comp,
    TauCeti.Complex.det_fderiv_realChart ((hasDerivAt_const_mul a).const_add c),
    det_fderiv_positiveEndChart]
  -- It remains to see `|a|² · 4π² |φ'_q(ζ) - c_q|² = 4π² |(c + a φ'_q(ζ)) - (c + a c_q)|²`.
  simp [TauCeti.Complex.equivRealProdCLM_symm_realChart, ← mul_sub, Complex.normSq_eq_norm_sq]
  ring

/-- The derivative of the positive end chart of `q` moved by `w ↦ c + a w`, `a ≠ 0`, vanishes
nowhere: its Jacobian `4π² |a|² |φ'_q(ζ) - c_q|²` is positive. -/
theorem fderiv_realChart_add_mul_comp_positiveEndChart_ne_zero (q : Puncture) (c : ℂ) {a : ℂ}
    (ha : a ≠ 0) (ζ : ℝ × ℝ) :
    fderiv ℝ (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ ≠ 0 := by
  intro h0
  have hdet := det_fderiv_realChart_add_mul_comp_positiveEndChart q c a ζ
  have hp : equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter ≠ 0 := by
    rw [sub_ne_zero, positiveEndChart_apply]
    exact equivRealProdCLM_symm_endChart_ne_endCenter q _
  have h2 : (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ).det = 0 := by
    simp [ContinuousLinearMap.det, LinearMap.det_zero, Module.finrank_prod]
  rw [h0, h2, comp_apply, TauCeti.Complex.equivRealProdCLM_symm_realChart,
    add_sub_add_left_eq_sub, ← mul_sub, norm_mul] at hdet
  have : 0 < 4 * Real.pi ^ 2 *
      (‖a‖ * ‖equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖) ^ 2 := by
    positivity
  linarith

variable {M : Type*}

/-- **From end lifts to angular forms.** Let `q` be a puncture and `A(w) = c + a w`, `a ≠ 0`. If the
pullback of `K` along `A ∘ φ_q` is `H(t) dt` for `±s ≥ T₀`, then for `w` off the centre of `q`
with `±s(w) ≥ T₀` the datum `K(A w) ∘ (a ·)` is `H(t(w))` times the angular form of `q`. -/
theorem comp_mul_eq_smul_endAngularForm {K : ℂ → M → ℂ →L[ℝ] ℝ} {q : Puncture} {c a : ℂ}
    {Hq : ℝ → M → ℝ} {T₀ : ℝ}
    (h : ∀ z x v, T₀ ≤ q.endSign * z.re →
      K (c + a * q.cylindricalEndLift z) x (a * (deriv q.cylindricalEndLift z * v)) =
        v.im * Hq z.im x)
    {w : ℂ} (hw0 : w ≠ q.endCenter) (hw : T₀ ≤ q.endSign * (q.endCoord w).re) (x : M) :
    (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
      Hq (q.endCoord w).im x • q.endAngularForm w := by
  have hwz : q.cylindricalEndLift (q.endCoord w) = w := q.cylindricalEndLift_endCoord hw0
  refine Puncture.eq_of_forall_apply_mul_deriv_cylindricalEndLift one_ne_zero (q := q)
    (z := q.endCoord w) fun v ↦ ?_
  have hK := h (q.endCoord w) x v hw
  rw [hwz] at hK
  have hA := q.endAngularForm_cylindricalEndLift (q.endCoord w) v
  rw [hwz] at hA
  rw [one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', hK,
    smul_apply, smul_eq_mul, hA, mul_comm]

/-- **From the end lift of an input end to angular forms.** If the pullback of `K` along the end
lift `z ↦ c + a φ₀(z)` of the input end with centre `c` and scale `a` is `H(t) dt` for `s ≥ T₀`,
then for every `T ≥ T₀` with `T > 0` and every `w` with `s(w) ≥ T` on the end `0`, the datum
`K(c + a w) ∘ (a ·)` is `H(t(w))` times the angular form of `0`. -/
theorem comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_zero {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {c a : ℂ} {Hq : ℝ → M → ℝ} {T₀ T : ℝ}
    (h : ∀ z x v, T₀ ≤ z.re →
      K (c + a * Puncture.zero.cylindricalEndLift z) x
          (a * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * Hq z.im x)
    (hT : 0 < T) (hT₀ : T₀ ≤ T) {w : ℂ}
    (hw : T ≤ Puncture.zero.endSign * (Puncture.zero.endCoord w).re) (x : M) :
    (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
      Hq (Puncture.zero.endCoord w).im x • Puncture.zero.endAngularForm w :=
  comp_mul_eq_smul_endAngularForm
    (fun z x v hz ↦ h z x v (by simpa only [Puncture.endSign_zero, one_mul] using hz))
    (fun hw0 ↦ by
      rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
      linarith)
    (hT₀.trans hw) x

/-- **From the end lift of the output end to angular forms.** If the pullback of `K` along the end
lift `φ_∞` of the output end is `H(t) dt` for `s ≤ -T₀`, then for every `T ≥ T₀` with `T > 0` and
every `w` with `-s(w) ≥ T` on the end `∞`, the datum `K(0 + 1 w) ∘ (1 ·)`, read through the
identity `w ↦ 0 + 1 w`, is `H(t(w))` times the angular form of `∞`. -/
theorem comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_inf {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {Hq : ℝ → M → ℝ} {T₀ T : ℝ}
    (h : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hq z.im x)
    (hT : 0 < T) (hT₀ : T₀ ≤ T) {w : ℂ}
    (hw : T ≤ Puncture.inf.endSign * (Puncture.inf.endCoord w).re) (x : M) :
    (K (0 + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
      Hq (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w :=
  comp_mul_eq_smul_endAngularForm
    (fun z x v hz ↦ by
      simpa only [zero_add, one_mul] using
        h z x v (by simp only [Puncture.endSign_inf] at hz; linarith))
    (fun hw0 ↦ by
      rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
      linarith)
    (hT₀.trans hw) x

/-- **On the output end a cylindrical datum is a pair-of-pants datum.** If the pullback of `K` along
the end lift `φ_∞` of the output end is `H_∞(t) dt` for `s ≤ -2`, then at every point `w` beyond
the height `2` of the end `∞`, `K` is the pair-of-pants datum whose only nonzero Hamiltonian is
`H_∞`, at the end `∞`: both are `H_∞(t(w))` times the angular form of `∞` there. -/
theorem eq_pairOfPantsPerturbation_single_inf_of_cylindricalEndLift_inf {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {Hq : ℝ → M → ℝ}
    (h : ∀ z x v, z.re ≤ -2 →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hq z.im x)
    {w : ℂ} (hw : 2 ≤ Puncture.inf.endSign * (Puncture.inf.endCoord w).re) :
    K w = pairOfPantsPerturbation (Pi.single Puncture.inf Hq) w := by
  funext x
  rw [pairOfPantsPerturbation_eq_smul_endAngularForm hw, Pi.single_eq_same,
    ← comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_inf h two_pos le_rfl hw x]
  ext v
  simp

/-- The pullback of a datum `K` on `ℂ` along the positive end chart of `q` moved by
`w ↦ c + a w` is the pullback along the positive end chart of the datum `w ↦ K(c + a w) ∘ (a ·)`. -/
theorem perturbationPullback_realChart_add_mul_comp_positiveEndChart (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (q : Puncture) (c a : ℂ) (v ζ : ℝ × ℝ) :
    perturbationPullback (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v ζ =
      perturbationPullback (positiveEndChart q)
        (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a) 1)
        (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp
          (ContinuousLinearMap.mul ℝ ℂ a) Complex.I) v ζ := by
  rw [perturbationPullback_comp _ _
    (TauCeti.Complex.hasFDerivAt_realChart ((hasDerivAt_const_mul a).const_add c)).differentiableAt
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ),
    perturbationPullback_realChart_add_mul_stdComplexLineReal,
    perturbationPullback_realChart_add_mul_stdComplexLineImag]

/-- Where the datum `w ↦ K(c + a w) ∘ (a ·)` is `H_q(t) dt` on the end `q`, the pullback of `K`
along the positive end chart moved by `w ↦ c + a w` sends `∂_s` to `0`. -/
theorem perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineReal_of_le
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ} {q : Puncture} {c a : ℂ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    perturbationPullback (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal ζ = 0 := by
  rw [perturbationPullback_realChart_add_mul_comp_positiveEndChart]
  funext x
  exact perturbationPullback_positiveEndChart_stdComplexLineReal_of_le
    (K := fun w x ↦ (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a)) hKH hζ x

/-- Where the datum `w ↦ K(c + a w) ∘ (a ·)` is `H_q(t) dt` on the end `q`, the pullback of `K`
along the positive end chart moved by `w ↦ c + a w` sends `∂_t` to the end Hamiltonian `H'_q(t)` of
the positive end. -/
theorem perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineImag_of_le
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ : ℝ} {q : Puncture} {c a : ℂ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    perturbationPullback (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag ζ =
      positiveEndHamiltonian H q ζ.2 := by
  rw [perturbationPullback_realChart_add_mul_comp_positiveEndChart]
  funext x
  exact perturbationPullback_positiveEndChart_stdComplexLineImag_of_le
    (K := fun w x ↦ (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a)) hKH hH hζ x

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- If the datum `w ↦ K(c + a w) ∘ (a ·)` at `w` is `H(t) R` for a target-differentiable `H(t)`,
then the components of `K` at `c + a w` are target-differentiable. -/
private theorem mdifferentiableAt_apply_of_comp_mul_eq {K : ℂ → M → ℂ →L[ℝ] ℝ} {c a w : ℂ}
    (ha : a ≠ 0) {Hq : ℝ → M → ℝ} {t : ℝ} (hHd : MDifferentiable I 𝓘(ℝ) (Hq t))
    {R : ℂ →L[ℝ] ℝ} (h : ∀ x, (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) = Hq t x • R)
    (v : ℂ) (x : M) : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (c + a * w) x v) x := by
  have heq : (fun x ↦ K (c + a * w) x v) = fun x ↦ Hq t x * R (a⁻¹ * v) := funext fun x ↦ by
    simpa [mul_inv_cancel_left₀ ha] using congrArg (fun L ↦ L (a⁻¹ * v)) (h x)
  rw [heq]
  exact (hHd x).mul mdifferentiableAt_const

/-- On the image of the part `s > T` of the end of `q` under `A(w) = c + a w`, a map `C¹` on an
open set containing it is differentiable, and so are the components of a datum `K` which, read
through `A`, is `H_q(t) dt` beyond `T`. -/
private theorem forall_mem_image_endRegion_mdifferentiableAt {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {Hq : ℝ → M → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (Hq t))
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        Hq (q.endCoord w).im x • q.endAngularForm w)
    {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M} (hU : IsOpen U)
    (hmaps : MapsTo (realChart fun w ↦ c + a * w) (endRegion q T) U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) :
    ∀ z ∈ (realChart fun w ↦ c + a * w) '' endRegion q T,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z ∧
      MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (equivRealProdCLM.symm z) x 1) (u z) ∧
      MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u z) := by
  rintro _ ⟨w, hw, rfl⟩
  have hKw (x : M) := hKH (equivRealProdCLM.symm w) x (by
    rw [← fst_positiveEndCoord]; exact (mem_endRegion.1 hw).2.le)
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart]
  exact ⟨(hu.contMDiffAt (hU.mem_nhds (hmaps hw))).mdifferentiableAt one_ne_zero,
    mdifferentiableAt_apply_of_comp_mul_eq ha (hHd _) hKw _ _,
    mdifferentiableAt_apply_of_comp_mul_eq ha (hHd _) hKw _ _⟩

/-- **Solutions read through an affine map on an end.** Let `A(w) = c + a w`, `a ≠ 0`, send the
part `s > T` of the positive end chart of `q` into an open set `U`, let the datum
`w ↦ K(A w) ∘ (a ·)` be `H_q(t) dt` beyond `T`, and let `u` be `Cⁿ`, `n ≥ 1`, on `U`. Then `A` sends
the part `s > T` of the end of `q` into `U`, on its image `u` and the components of `K` are
differentiable, and the reading `u ∘ A` is `Cⁿ` on it. -/
theorem mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {Hq : ℝ → M → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0)
    {T : ℝ} (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (Hq t))
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        Hq (q.endCoord w).im x • q.endAngularForm w)
    {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M} (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {n : WithTop ℕ∞} (hn : 1 ≤ n) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u U) :
    MapsTo (realChart fun w ↦ c + a * w) (endRegion q T) U ∧
      (∀ z ∈ (realChart fun w ↦ c + a * w) '' endRegion q T,
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z ∧
        MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (equivRealProdCLM.symm z) x 1) (u z) ∧
        MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u z)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ realChart fun w ↦ c + a * w) (endRegion q T) := by
  have hmaps := mapsTo_realChart_endRegion hUq
  exact ⟨hmaps, forall_mem_image_endRegion_mdifferentiableAt ha hHd hKH hU hmaps (hu.of_le hn),
    hu.comp (TauCeti.Complex.contDiff_realChart (by fun_prop)).contMDiff.contMDiffOn hmaps⟩

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Solutions read in a moved end chart.** Let `A(w) = c + a w`, `a ≠ 0`, and let the datum
`w ↦ K(A w) ∘ (a ·)` be `H_q(t) dt` beyond `T₀` on the end `q`, for a period-one Hamiltonian `H_q`
differentiable in the target point. Let `u` be differentiable at the image under the moved end chart
`A ∘ φ'_q` of a point `ζ` with `s ≥ T₀`, where the almost complex structure is `J_q(t)`. Then
`u ∘ A ∘ φ'_q` solves the Floer equation of the end data `(J_q(t), 0, H'_q(t))` at `ζ` exactly when
`u` solves the Floer equation `(du - X_K)^{0,1} = 0` at `A(φ'_q(ζ))`: the moved end chart is
holomorphic with nonzero derivative, and pulls `K` back to the cylindrical datum of the end. -/
theorem floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero_iff
    (ω : SymplecticForm V) {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {q : Puncture}
    {c a : ℂ} (ha : a ≠ 0) {T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1)
    (hJq : J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) = Jq ζ.2)
    (hu : DifferentiableAt ℝ u (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))) :
    ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2)
        (u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ = 0 ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))
          (u (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
          (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) : ℝ × ℝ →ₗ[ℝ] V) := by
  set p := positiveEndChart q ζ
  -- At `p`, the datum read through `A` is `H_q(t)` times the angular form of `q`, so the
  -- components of `K` at `A p` are differentiable in the target point.
  have hKp (x : V) := hKH (Complex.equivRealProdCLM.symm p) x (by
    rw [endSign_mul_re_endCoord_positiveEndChart]
    exact hζ)
  have hK (v : ℂ) : DifferentiableAt ℝ
      (fun x ↦ K (Complex.equivRealProdCLM.symm (realChart (fun w ↦ c + a * w) p)) x v)
      (u (realChart (fun w ↦ c + a * w) p)) := by
    rw [TauCeti.Complex.equivRealProdCLM_symm_realChart]
    exact (mdifferentiableAt_apply_of_comp_mul_eq ha (hHd _).mdifferentiable hKp v
      _).differentiableAt
  -- The pulled-back data are the cylindrical data of the end at `ζ`, so this is the invariance of
  -- the Floer equation under holomorphic charts with nonzero derivative.
  rw [← ω.floerOperator_eq_zero_iff J _ _ u _]
  refine Iff.trans ?_ (ω.floerOperator_perturbationPullback_eq_zero_iff (J := J)
    (φ := realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) (w := ζ)
    (isComplexLinearMap_fderiv_realChart_add_mul_comp_positiveEndChart q c a ζ)
    (fderiv_realChart_add_mul_comp_positiveEndChart_ne_zero q c ha ζ) hu (hK 1) (hK Complex.I))
  refine Eq.congr (ω.floerOperator_congr_data _ ?_
    (perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineReal_of_le hKH hζ)
    (perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineImag_of_le hKH hH
      hζ)).symm rfl
  simp only [comp_apply, p, hJq]

/-- **A solution read in a moved end chart.** Let `A(w) = c + a w`, `a ≠ 0`, and let the datum
`w ↦ K(A w) ∘ (a ·)` be `H_q(t) dt` beyond `T₀` on the end `q`, for a period-one Hamiltonian `H_q`
differentiable in the target point. If `u` solves the Floer equation `(du - X_K)^{0,1} = 0` at the
image under the moved end chart `A ∘ φ'_q` of a point `ζ` with `s ≥ T₀`, for an almost complex
structure equal to `J_q(t)` there, then `u ∘ A ∘ φ'_q` solves the Floer equation of the end data
`(J_q(t), 0, H'_q(t))` at `ζ`. -/
theorem floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero
    (ω : SymplecticForm V) {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {q : Puncture}
    {c a : ℂ} (ha : a ≠ 0) {T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1)
    (hJq : J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) = Jq ζ.2)
    (hu : DifferentiableAt ℝ u (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)))
    (hfloer : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))
        (u (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian H q p.2)
      (u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) ζ = 0 :=
  (floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero_iff ω ha hKH hH hHd hζ hJq
    hu).2 hfloer

end TauCeti.SymplecticForm
