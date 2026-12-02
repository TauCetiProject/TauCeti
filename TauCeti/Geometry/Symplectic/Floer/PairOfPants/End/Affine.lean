/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold.Affine

/-!
# Ends of the pair of pants read through affine maps

An end of a sphere whose punctures move, such as an input end with centre `c` and scale `a` of a
sphere with moving input ends, is the image of an end of the pair of pants under the affine map
`A(w) = c + a w`. This file records how the ends of the pair of pants and the data on them behave
under such a map, for use both by compactness arguments on spheres with moving input ends and by
the asymptotic analysis of their ends.

* `TauCeti.Floer.endRegion q T` is the part `s > T` of the end of the puncture `q`, in real
  coordinates: the points off the centre of `q` whose positive longitudinal coordinate exceeds `T`
  (`TauCeti.Floer.mem_endRegion`). It is open (`TauCeti.Floer.isOpen_endRegion`) and contains the
  part `s > T` of the positive end chart (`TauCeti.Floer.positiveEndChart_mem_endRegion`).
* The end chart of `0` moved by `A` is the end lift `z ↦ c + a φ₀(z)` of the input end with centre
  `c` and scale `a` (`TauCeti.Floer.realChart_add_mul_endChart_zero`,
  `TauCeti.Floer.realChart_add_mul_positiveEndChart_zero`).
* If the pullback of a datum `K` along `A ∘ φ_q` is `H(t) dt` beyond `T`, then `K(A w) ∘ (a ·)` is
  `H(t(w))` times the angular form of `q` there
  (`TauCeti.Floer.comp_mul_eq_smul_endAngularForm`), and when that datum is `H(t) R` at a point
  for a target-differentiable `H(t)`, the components of `K` at its image under `A` are
  target-differentiable (`TauCeti.Floer.mdifferentiableAt_apply_of_comp_mul_eq`).
* A map `u` which is `Cⁿ`, `n ≥ 1`, on an open set containing the image under `A` of the part
  `s > T` of the end of `q` is differentiable on that image, so are the components of a datum `K`
  read as `H_q(t) dt` there, and the reading `u ∘ A` is `Cⁿ` on the part `s > T` of the end
  (`TauCeti.Floer.mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul`).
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

/-- The positive end chart of `q` sends the part `s > T` of the half-plane into the part `s > T`
of the end of `q`. -/
theorem positiveEndChart_mem_endRegion (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T < ζ.1) : positiveEndChart q ζ ∈ endRegion q T := by
  refine mem_endRegion.2 ⟨?_, ?_⟩
  · rw [positiveEndChart_apply]
    exact equivRealProdCLM_symm_endChart_ne_endCenter q _
  · rwa [fst_positiveEndCoord_positiveEndChart]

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

/-- The positive end chart of `0` moved by `w ↦ c + a w` is the end lift `z ↦ c + a φ₀(z)` of the
input end with centre `c` and scale `a`. -/
theorem realChart_add_mul_positiveEndChart_zero (c a : ℂ) (ζ : ℝ × ℝ) :
    realChart (fun w ↦ c + a * w) (positiveEndChart .zero ζ) =
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ := by
  rw [positiveEndChart_apply, Puncture.endSign_zero, one_smul, realChart_add_mul_endChart_zero]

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
  have hd := q.deriv_cylindricalEndLift_ne_zero (q.endCoord w)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨v, rfl⟩ : ∃ v', v = deriv q.cylindricalEndLift (q.endCoord w) * v' :=
    ⟨v / deriv q.cylindricalEndLift (q.endCoord w), (mul_div_cancel₀ v hd).symm⟩
  have hK := h (q.endCoord w) x v hw
  rw [hwz] at hK
  have hA := q.endAngularForm_cylindricalEndLift (q.endCoord w) v
  rw [hwz] at hA
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', hK,
    smul_apply, smul_eq_mul, hA, mul_comm]

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- If the datum `w ↦ K(c + a w) ∘ (a ·)` at `w` is `H(t) R` for a target-differentiable `H(t)`,
then the components of `K` at `c + a w` are target-differentiable. -/
theorem mdifferentiableAt_apply_of_comp_mul_eq {K : ℂ → M → ℂ →L[ℝ] ℝ} {c a w : ℂ}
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
