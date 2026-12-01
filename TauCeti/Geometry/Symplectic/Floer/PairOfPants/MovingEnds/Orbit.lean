/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Geometry.Symplectic.Floer.Manifold.Affine
import TauCeti.Topology.Separation.Basic

/-!
# Asymptotic orbits at the ends of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞`. The family of Floer data comparing the two
compositions of the pair-of-pants product, whose input ends move along a path, is a family of data
on such spheres. Every end is the end of a puncture `q` of the pair of pants read through an affine
map `A(w) = c + a w`: the end of `0` through `w ↦ c i + a i w` for the input end `i`, and the end of
`∞` through the identity for the output end. This file proves that a Floer solution of finite
energy on such a sphere, possibly off finitely many points such as the bubbling points of a limit
of Floer solutions, breaks off a `1`-periodic orbit at each of its ends.

**Reading an end through an affine map.** If the datum `K`, pulled back along the end lift
`z ↦ c + a φ_q(z)`, is `H_q(t) dt` beyond a height, then the datum `w ↦ K(A w) ∘ (a ·)` read
through `A` is `H_q(t)` times the angular form of `q` there
(`TauCeti.Floer.comp_mul_eq_smul_endAngularForm`), so its components are differentiable in the
target as soon as `H_q(t)` is (`TauCeti.Floer.mdifferentiableAt_apply_of_comp_mul_eq`). A map `u`
of class `Cⁿ`, `n ≥ 1`, on an open set containing the end beyond the height then reads through `A`
as a map of class `Cⁿ` on the part of the end of `q` beyond the height
(`TauCeti.Floer.mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul`), and the
Floer equation and its energy move along `A`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul`,
`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_realChart_add_mul`).

**Orbits at an end.** Read through `A`, a finite-energy Floer solution on an open set containing
the end beyond a height is a finite-energy Floer solution on the part of the end of `q` of the
pair of pants beyond that height, for the datum `H_q(t) dt` and structures that are the end
structures `J_q(t)` there. So it breaks off a `1`-periodic orbit of `H_q` along the end, by the
theorem for the ends of the pair of pants
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`).
For a sphere with moving input ends minus a finite set `Z`, the end beyond a large height avoids
`Z` and the other centers (`TauCeti.Floer.exists_forall_realChart_add_mul_positiveEndChart_notMem`),
and the end structures are the structures on one circle of the end, a compact subset of the
sphere, so they are uniformly tame.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_of_floer`: a
  finite-energy Floer solution on an open set containing the end of `q` beyond some height, read
  through an affine map, breaks off a `1`-periodic orbit along that end.
* `exists_mem_periodicSolutions_tendstoUniformly_of_floer_of_movingEnds`: a finite-energy Floer
  solution on a sphere with moving input ends minus a finite set, in a closed manifold, breaks off
  a `1`-periodic orbit at each input end and at the output end.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  periodic orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with
  moving input ends.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold
open TauCeti.Complex (realChart realChart_apply)

namespace TauCeti.Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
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

omit [TopologicalSpace M] in
/-- **From end lifts to angular forms.** Let `q` be a puncture and `A(w) = c + a w`. If the
pullback of `K` along `A ∘ φ_q` is `H(t) dt` for `±s ≥ T₀`, then for `w` off the center of `q`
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
  have hKw (x : M) := hKH (equivRealProdCLM.symm w) x
    (by rw [← fst_positiveEndCoord]; exact (mem_endRegion.1 hw).2.le)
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

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {e : M → F}

/-- **A finite-energy Floer solution breaks off an orbit along an end read through an affine
map.** Let `ω` be a nondegenerate two-form on a manifold `M`, let `q` be a puncture of the pair of
pants and `A(w) = c + a w` with `a ≠ 0`, and let the pullback of `K` along the end lift
`z ↦ c + a φ_q(z)` be `H_q(t) dt` beyond `T₀`, for a `1`-periodic `C¹` Hamiltonian `H_q`. Let `u`
be `C¹` on an open set `U` containing the part `s > b` of the end of `q` read through `A`, with
image in a compact set `B`, solving the Floer equation `(du - X_K)^{0,1} = 0` on `U` for structures
`J(z, u)` with finite energy over `U`. Let `e : M → F` be a `C¹` map into a finite-dimensional
normed space, injective on `B` and with injective differential at the points of `B`. Suppose that
beyond `T₀` on the end, read through `A`, the structures are end structures `J_q(t, x)`, which are
uniformly tame with respect to `e` on `B`: `κ ‖d e v‖² ≤ ω(v, J_q(t, x) v)` with `κ > 0`. Then there
are a `1`-periodic orbit `y` of the Hamiltonian vector field of `H_q` in `B` and `s_n → ∞` such
that the loops `t ↦ u(A(φ_q(±s_n, t)))`, with the sign of the end, converge to `y`, pointwise in `M`
and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_of_floer
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} (q : Puncture) {c a : ℂ} (ha : a ≠ 0)
    {Hq : ℝ → M → ℝ} {T₀ : ℝ}
    (hKH : ∀ z x v, T₀ ≤ q.endSign * z.re →
      K (c + a * q.cylindricalEndLift z) x (a * (deriv q.cylindricalEndLift z * v)) =
        v.im * Hq z.im x)
    (hH : Periodic Hq 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry Hq))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {B : Set M} (hB : IsCompact B) (he_inj : InjOn e B)
    (hde : ∀ p ∈ B, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) (huB : ∀ z ∈ U, u z ∈ B)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s →
      J (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t))) x = Jq t x)
    {κ : ℝ} (hκ : 0 < κ)
    (hJc : ∀ t, ∀ x ∈ B, ∀ v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v))
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {b : ℝ}
    (hbU : ∀ ζ : ℝ × ℝ, b < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hq t)) 1, (∀ t, y t ∈ B) ∧
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (u (realChart (fun w ↦ c + a * w)
          (endChart q (q.endSign * σ n, t))))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ u (realChart (fun w ↦ c + a * w)
          (endChart q (q.endSign * σ n, t)))) atTop (𝓝 (y t)) := by
  set A : ℝ × ℝ → ℝ × ℝ := realChart fun w ↦ c + a * w
  -- Read through `A`, the end beyond `T` is the part `s > T` of the end of `q` of the pair of
  -- pants, where the datum is `H_q(t) dt` and the structures are the end structures.
  set T := max (max T₀ 1) b
  have hT₀ : T₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hKH' : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        Hq (q.endCoord w).im x • q.endAngularForm w := fun w x hw ↦ by
    refine comp_mul_eq_smul_endAngularForm hKH ?_ (hT₀.trans hw) x
    rintro rfl
    rw [Puncture.re_endCoord_endCenter, mul_zero] at hw
    linarith [(le_max_right T₀ 1).trans (le_max_left _ b)]
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (Hq t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  obtain ⟨hmaps, hd, hu'⟩ := mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul
    ha hHd hKH' hU (fun ζ hζ ↦ hbU ζ ((le_max_right _ _).trans_lt hζ)) le_rfl hu
  -- The reading solves the Floer equation for the datum read through `A`, with finite energy.
  have hfloer' : ∀ w ∈ endRegion q T,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (A w) (u (A w)))
        (ω.perturbedMFDeriv
          (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a)
            1)
          (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a)
            Complex.I) (u ∘ A) w).toLinearMap := fun w hw ↦ by
    obtain ⟨hdu, hd1, hdI⟩ := hd _ (mem_image_of_mem _ hw)
    rw [TauCeti.Complex.equivRealProdCLM_symm_realChart] at hd1 hdI
    exact isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul hdu hd1 hdI
      (hfloer _ (hmaps hw))
  have hE' : ∫⁻ w in endRegion q T, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a) 1)
      (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a)
        Complex.I) (u ∘ A) w) ≠ ⊤ := by
    rw [setLIntegral_floerEnergyDensity_comp_realChart_add_mul ha
      (isOpen_endRegion q T).measurableSet hd]
    exact ne_top_of_le_ne_top hE (lintegral_mono_set (image_subset_iff.2 hmaps))
  -- On the part `s > T` of the end the structures are the end structures, which are tame.
  have hJU : ∀ w ∈ endRegion q T, ∀ v, κ * ‖mvfderiv I e (u (A w)) v‖ ^ 2 ≤
      hω.symplecticFormAt (u (A w)) v (J (A w) (u (A w)) v) := fun w hw v ↦ by
    have h := hJe (positiveEndCoord q w).1 (q.endSign * (positiveEndCoord q w).2) (u (A w))
      (hT₀.trans (mem_endRegion.1 hw).2.le)
    rw [← positiveEndChart_mk, Prod.mk.eta,
      positiveEndChart_positiveEndCoord q (mem_endRegion.1 hw).1] at h
    rw [h]
    exact hJc _ _ (huB _ (hmaps hw)) v
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen
    (H := fun _ ↦ Hq) q hKH' hH hHs he hB he_inj hde (isOpen_endRegion q T) hu'
    (fun w hw ↦ huB _ (hmaps hw)) (fun w ↦ J (A w) (u (A w))) hκ hJU hfloer' hE'
    fun ζ hζ ↦ positiveEndChart_mem_endRegion q hζ

/-- **One end of a sphere with moving input ends.** A finite-energy Floer solution on the plane
minus the centers `c i` and a finite set `Z` breaks off an orbit along the end of `q` read through
`A(w) = c' + a' w`, when the datum and the structures are cylindrical on that end and the
structures are uniformly tame over compact subsets of the plane minus the centers. Far out, the end
avoids `Z` and the centers, and the end structures are the structures on one circle of the end. -/
private theorem exists_mem_periodicSolutions_tendstoUniformly_of_floer_of_movingEnds_aux
    [CompactSpace M] {ι : Type*} [Finite ι] (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {c : ι → ℂ} (q : Puncture) {c' a' : ℂ} (ha' : a' ≠ 0) {Hq : ℝ → M → ℝ} {T₀ : ℝ}
    (hKH : ∀ z x v, T₀ ≤ q.endSign * z.re →
      K (c' + a' * q.cylindricalEndLift z) x (a' * (deriv q.cylindricalEndLift z * v)) =
        v.im * Hq z.im x)
    (hH : Periodic Hq 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry Hq))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s →
      J (realChart (fun w ↦ c' + a' * w) (endChart q (q.endSign * s, t))) x = Jq t x)
    (hJc : ∀ D : Set (ℝ × ℝ), IsCompact D →
      D ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} →
      ∃ κ > 0, ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {Z : Finset (ℝ × ℝ)} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u)
      ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z)) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hq t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (u (realChart (fun w ↦ c' + a' * w)
          (endChart q (q.endSign * σ n, t))))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ u (realChart (fun w ↦ c' + a' * w)
          (endChart q (q.endSign * σ n, t)))) atTop (𝓝 (y t)) := by
  set A : ℝ × ℝ → ℝ × ℝ := realChart fun w ↦ c' + a' * w
  set S := {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
  -- Far out, the end avoids `Z` and the centers.
  obtain ⟨b, hb⟩ := exists_forall_realChart_add_mul_positiveEndChart_notMem q (c := c') ha'
    (Z.finite_toSet.union (finite_range fun i ↦ equivRealProdCLM (c i)))
  have hbU : ∀ ζ : ℝ × ℝ, b < ζ.1 → A (positiveEndChart q ζ) ∈ S \ ↑Z := fun ζ hζ ↦ by
    have h := hb ζ hζ
    simp only [mem_union, mem_range, not_or, not_exists] at h
    exact ⟨fun i hi ↦ h.2 i (by rw [← hi, ContinuousLinearEquiv.apply_symm_apply]), h.1⟩
  -- The end structures are the structures on the circle `s = max T₀ b + 1` of the end, a compact
  -- subset of the plane minus the centers, since the end chart has period one in `t`.
  set f : ℝ → ℝ × ℝ := fun t ↦ A (endChart q (q.endSign * (max T₀ b + 1), t))
  have hf : Periodic f 1 := fun t ↦ by simp only [f, endChart_add_one]
  have hD : IsCompact (range f) := hf.compact_of_continuous one_ne_zero
    ((TauCeti.Complex.contDiff_realChart (n := 0) (by fun_prop)).continuous.comp
      ((contDiff_endChart q 0).continuous.comp (continuous_const.prodMk continuous_id)))
  have hDS : range f ⊆ S := by
    rintro _ ⟨t, rfl⟩
    have h := hbU (max T₀ b + 1, q.endSign * t) (by simp only; linarith [le_max_right T₀ b])
    rw [positiveEndChart_mk, ← mul_assoc, Puncture.endSign_mul_self, one_mul] at h
    exact h.1
  obtain ⟨κ, hκ, hκD⟩ := hJc _ hD hDS
  have hJq : ∀ t, ∀ x ∈ univ, ∀ v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (Jq t x v) := fun t x _ v ↦ by
    rw [← hJe (max T₀ b + 1) t x (by linarith [le_max_left T₀ b])]
    exact hκD _ ⟨t, rfl⟩ x v
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_of_floer q ha' hKH
      hH hHs he isCompact_univ he_inj.injOn (fun p _ ↦ hde p)
      ((isOpen_forall_ne equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed) hu
      (fun _ _ ↦ mem_univ _) hJe hκ hJq hfloer hE.setLIntegral_lt_top.ne hbU
  exact ⟨y, hy, h⟩

/-- **A finite-energy Floer solution on a sphere with moving input ends breaks off an orbit at
each end.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K` and `J(z, x)`
be a perturbation datum and structures on a sphere with input ends of centers `c i` and nonzero
scales `a i` and output end at `∞`, cylindrical on the ends: beyond `T₀` on the input end `i`, read
through its end lift `z ↦ c i + a i φ₀(z)`, `K` is `H_i(t) dt` and `J` is `J_i(t, x)`, and beyond
`T₀` on the output end, read through `φ_∞`, `K` is `H_∞(t) dt` and `J` is `J_∞(t, x)`, for
`1`-periodic `C¹` Hamiltonians `H_i` and `H_∞`. Suppose that the structures are uniformly tame
with respect to `e` over every compact subset of the plane minus the centers, for an injective
`C¹` map `e : M → F` into a finite-dimensional normed space with injective differential. Let `Z` be
a finite set and `u` a `C¹` map on the plane minus the centers and `Z`, solving the Floer equation
`(du - X_K)^{0,1} = 0` there for the structures `J(z, u)`, with integrable energy density. Then at
each input end `i` there are a `1`-periodic orbit `y_i` of the Hamiltonian vector field of `H_i`
and `s_n → ∞` such that the loops `t ↦ u(c i + a i φ₀(s_n + i t))` converge to `y_i`, and at the
output end there are a `1`-periodic orbit `y_∞` of the Hamiltonian vector field of `H_∞` and
`s_n → ∞` such that the loops `t ↦ u(φ_∞(-s_n + i t))` converge to `y_∞`, in both cases pointwise
in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_of_floer_of_movingEnds [CompactSpace M]
    {ι : Type*} [Finite ι] (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {c a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) {T₀ : ℝ} {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
    (hKH : ∀ i z x v, T₀ ≤ z.re →
      K (c i + a i * Puncture.zero.cylindricalEndLift z) x
          (a i * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKH' : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry Hout))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jin : ι → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ i s t x, T₀ ≤ s →
      J (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) (s, t)) x = Jin i t x)
    (hJe' : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    (hJc : ∀ D : Set (ℝ × ℝ), IsCompact D →
      D ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} →
      ∃ κ > 0, ∀ z ∈ D, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {Z : Finset (ℝ × ℝ)} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u)
      ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z)) :
    (∀ i, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (u (realChart (fun z ↦ c i + a i *
          Puncture.zero.cylindricalEndLift z) (σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ u (realChart (fun z ↦ c i + a i *
          Puncture.zero.cylindricalEndLift z) (σ n, t))) atTop (𝓝 (y t))) ∧
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (u (endChart .inf (-σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ u (endChart .inf (-σ n, t))) atTop (𝓝 (y t)) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · -- The input end `i` is the end of `0` read through `w ↦ c i + a i w`.
    have h := exists_mem_periodicSolutions_tendstoUniformly_of_floer_of_movingEnds_aux hω .zero
      (ha i) (T₀ := T₀) (fun z x v hz ↦ hKH i z x v (by simpa using hz)) (hH i) (hHs i)
      (Jq := Jin i) (fun s t x hs ↦ by
        rw [Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero]
        exact hJe i s t x hs) hJc he he_inj hde hu hfloer hE
    simpa only [Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero] using h
  · -- The output end is the end of `∞` read through the identity.
    have hid (z : ℝ × ℝ) : realChart (fun w ↦ (0 : ℂ) + 1 * w) z = z := by
      simp [realChart_apply]
    have h := exists_mem_periodicSolutions_tendstoUniformly_of_floer_of_movingEnds_aux hω .inf
      one_ne_zero (c' := 0) (T₀ := T₀)
      (fun z x v hz ↦ by simpa using hKH' z x v (by simp at hz; linarith)) hHout hHouts
      (Jq := Jout) (fun s t x hs ↦ by
        rw [hid, Puncture.endSign_inf, neg_one_mul]
        exact hJe' s t x hs) hJc he he_inj hde hu hfloer hE
    simpa only [hid, Puncture.endSign_inf, neg_one_mul] using h

end TauCeti.SmoothTwoForm.IsNondegenerate
