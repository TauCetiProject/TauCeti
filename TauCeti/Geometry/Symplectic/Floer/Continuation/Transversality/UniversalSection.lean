/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Transversality.Perturbation
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Sobolev
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Regularity
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section.Smooth
import TauCeti.Geometry.Symplectic.Floer.Transversality.TimeVariation
import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.Carrier

/-!
# The universal section of the perturbations of a homotopy

Let `H` be a homotopy of Hamiltonians and `J` a family of almost complex structures on a symplectic
vector space `(V, ω)`, of period one in `t` and cylindrical near the ends. Perturb `H` by the
functions `h` of the separable Banach carrier `TauCeti.SupportedInCarrier` of smooth functions
supported in a compact set `C` over the open rectangle `(-R, R) × (0, 1)`, as in
`TauCeti.Floer.perturbHomotopy`. This file constructs the universal section of this family: a map
`Φ : W^{1,p}(ℝ × S¹, V) × carrier → Lᵖ(ℝ × S¹, V)`, `2 < p < ∞`, of class `C^n` for every `n`,
with the following properties around a Floer cylinder `w` of one of the perturbed homotopies
(`TauCeti.SymplecticForm.exists_universalSection_perturbHomotopy`). Whenever `u = w + ξ` is a Floer
cylinder of the homotopy perturbed by `h`, with values in the compact set `B` and with the same
limits as `w`,

* `Φ (ξ, h) = 0`;
* the derivative of `Φ` at `(ξ, h)` in `ξ` is the linearized operator `D_u` of the perturbed data;
* the derivative of `Φ` at `(ξ, h)` in the direction `k` of the carrier is `-J(u) X_k(u)`.

Up to a constant, `Φ` is the sum of the Floer section of the unperturbed data around `w`, truncated
outside a neighbourhood of `B`, and of the variation `-J(w + ξ) X_h(w + ξ)`. The truncated data are
pulled back from a compact rectangle of the domain, by the projection of the strip to it, so the
calculus of `TauCeti.Geometry.Symplectic.Floer.Sobolev.Section.Smooth` applies.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2, on universal moduli spaces.
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Distributions

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (jet stripMeasure ae_mem_openStrip)

variable {V : Type*} [NormedAddCommGroup V]

/-- The projection of the plane to the rectangle `[-|R|, |R|] × [0, 1]`. -/
private noncomputable def rectangleProj (R : ℝ) : ℝ × ℝ →ᵇ ℝ × ℝ :=
  .ofNormedAddCommGroup (fun z ↦
      (projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) z.1, projIcc 0 1 zero_le_one z.2))
    (by fun_prop) (max |R| 1) fun z ↦ max_le_max
      (abs_le.2 (projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) z.1).property)
      (abs_le.2 ⟨by linarith [(projIcc (0 : ℝ) 1 zero_le_one z.2).property.1],
        (projIcc (0 : ℝ) 1 zero_le_one z.2).property.2⟩)

private theorem rectangleProj_apply (R : ℝ) {z : ℝ × ℝ} (hz : z.2 ∈ Ioo (0 : ℝ) 1) :
    rectangleProj R z = (↑(projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) z.1), z.2) := by
  rw [rectangleProj, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
    projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hz)]

section Data

variable [NormedSpace ℝ V] {C : Compacts ((ℝ × ℝ) × V)} {R : ℝ}

/-- Functions supported over the rectangle `(-R, R) × (0, 1)` take the same values at a point of the
open strip and at its projection to the rectangle. -/
private theorem apply_rectangleProj
    (hC : (C : Set ((ℝ × ℝ) × V)) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ)
    (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) {z : ℝ × ℝ} (hz : z.2 ∈ Ioo (0 : ℝ) 1) (y : V) :
    h (rectangleProj R z, y) = h (z, y) := by
  have h0 {z : ℝ × ℝ} (hz : z.1 ∉ Ioo (-R) R) : h (z, y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy ↦ hz (hC (h.tsupport_subset hy)).1.1
  have hR := le_abs_self R
  rw [rectangleProj_apply R hz]
  rcases lt_or_ge z.1 (-|R|) with hs | hs
  · rw [projIcc_of_le_left _ hs.le, h0 fun h ↦ absurd h.1 (by simpa using hR),
      h0 fun h ↦ absurd h.1 (by linarith)]
  rcases lt_or_ge |R| z.1 with hs' | hs'
  · rw [projIcc_of_right_le _ hs'.le, h0 fun h ↦ absurd h.2 (by simpa using hR),
      h0 fun h ↦ absurd h.2 (by linarith)]
  · rw [projIcc_of_mem _ ⟨hs, hs'⟩]

variable [FiniteDimensional ℝ V] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {B : Set V} {u₀ : ℝ × ℝ → V}

/-- **Truncated data.** There are smooth families `J'` and `K' h`, vanishing for target points off
one compact set, such that over the open strip the data `(J, H)` with `H` perturbed by `h` are, for
target points near `B`, the families `J'` and `K' h` pulled back by the projection to the rectangle,
and such that the Hamiltonian vector field of `K' h` is that of `K' 0` plus `X_h`. -/
private theorem exists_truncatedData
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hB : IsCompact B)
    (hC : (C : Set ((ℝ × ℝ) × V)) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ) :
    ∃ (S : Set V) (J' : ℝ × ℝ → V → V →L[ℝ] V) (K' : 𝓓_{C}((ℝ × ℝ) × V, ℝ) → ℝ × ℝ → V → ℝ),
      IsCompact S ∧ ContDiff ℝ (⊤ : ℕ∞) (uncurry J') ∧ (∀ z, ∀ y ∉ S, J' z y = 0) ∧
      (∀ h, ContDiff ℝ (⊤ : ℕ∞) (uncurry (K' h)) ∧ ∀ z, ∀ y ∉ S, K' h z y = 0) ∧
      (∀ h z y, ω.hamiltonianVectorField (K' h z) y =
        ω.hamiltonianVectorField (K' 0 z) y +
          ω.hamiltonianVectorField (fun y ↦ h (z, y)) y) ∧
      ∀ z : ℝ × ℝ, z.2 ∈ Ioo (0 : ℝ) 1 → J' (rectangleProj R z) = J' z ∧ ∀ y ∈ B,
        J' z =ᶠ[𝓝 y] (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) ∧
        ∀ h, K' h (rectangleProj R z) =ᶠ[𝓝 y] perturbHomotopy H h z := by
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ :=
    hB.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ B)
  have hχs : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × V ↦ χ q.2 := hχ.comp contDiff_snd
  have hχ0 {y : V} (hy : y ∉ tsupport χ ∪ Prod.snd '' (C : Set ((ℝ × ℝ) × V))) : χ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (.inl h)
  have hχH : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z y ↦ χ y * H z y) := hχs.mul hH
  have hslice {f : (ℝ × ℝ) × V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℝ × ℝ) (y : V) :
      DifferentiableAt ℝ (fun y ↦ f (z, y)) y :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y
  have hh (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) : ContDiff ℝ (⊤ : ℕ∞) h := h.contDiff
  refine ⟨tsupport χ ∪ Prod.snd '' (C : Set ((ℝ × ℝ) × V)),
    fun z y ↦ χ y • (J z y).toLinearMap.toContinuousLinearMap, fun h z y ↦ χ y * H z y + h (z, y),
    hχc.isCompact.union (C.isCompact.image continuous_snd), hχs.smul hJ,
    fun z y hy ↦ by simp only [hχ0 hy, zero_smul],
    fun h ↦ ⟨hχH.add (hh h), fun z y hy ↦ ?_⟩, fun h z y ↦ ?_, fun z hz ↦ ⟨?_, fun y hy ↦ ⟨?_,
      fun h ↦ ?_⟩⟩⟩
  · beta_reduce
    rw [hχ0 hy, zero_mul, zero_add, image_eq_zero_of_notMem_tsupport fun hzy ↦
      hy (.inr ⟨_, h.tsupport_subset hzy, rfl⟩)]
  · simp only [FunLike.coe_zero, Pi.zero_apply, add_zero]
    exact ω.hamiltonianVectorField_add (hslice hχH z y) (hslice (hh h) z y)
  · beta_reduce
    rw [rectangleProj_apply R hz, ← (hcyl.eq_projIcc z.1 z.2).1]
  · filter_upwards [hχ1 y hy] with y' hy'
    rw [hy', one_smul]
  · filter_upwards [hχ1 y hy] with y' hy'
    rw [perturbHomotopy_of_mem H h (Ioo_subset_Ico_self hz), hy', one_mul,
      apply_rectangleProj hC h hz, rectangleProj_apply R hz, ← (hcyl.eq_projIcc z.1 z.2).2.2]

end Data

section Calculus

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {C : Compacts ((ℝ × ℝ) × V)} {J' : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V}
  {N : CylinderSobolev.W1p V p × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C → Lp V p stripMeasure}

/-- **The derivative in the perturbation.** A map that is, up to a function of `x`, the variation
`-J'(w + ξ) X_h(w + ξ)`, has the variation of `k` as its derivative in the direction `k`. -/
private theorem fderiv_apply_inr_eq
    (hN : ∀ x h, N (x, h) =ᵐ[stripMeasure] fun z ↦
      -J' z (w z + continuousValue p x z) (ω.hamiltonianVectorField
        (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, y)) (w z + continuousValue p x z)))
    {Φ : CylinderSobolev.W1p V p × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C → Lp V p stripMeasure}
    {A : CylinderSobolev.W1p V p → Lp V p stripMeasure} (hΦ : ∀ x h, Φ (x, h) = A x + N (x, h))
    {x : CylinderSobolev.W1p V p} {h : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C}
    (hd : DifferentiableAt ℝ Φ (x, h))
    (k : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) : fderiv ℝ Φ (x, h) (0, k) = N (x, k) := by
  -- The variation is affine along the line in the direction `k`.
  have hline (t : ℝ) : Φ ((x, h) + t • (0, k)) = Φ (x, h) + t • N (x, k) := by
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hΦ, hΦ, add_assoc]
    refine congrArg (A x + ·) (Lp.ext ?_)
    filter_upwards [hN x (h + t • k), hN x h, hN x k, Lp.coeFn_add (N (x, h)) (t • N (x, k)),
      Lp.coeFn_smul t (N (x, k))] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₅, Pi.smul_apply, h₂, h₃, map_add, map_smul]
    simp only [ω.hamiltonianVectorField_slice_add (n := ⊤) le_top, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hamiltonianVectorField_const_mul, map_add, map_smul, neg_add, smul_neg]
  refine HasLineDerivAt.unique (hd.hasFDerivAt.hasLineDerivAt (0, k)) ?_
  simp only [HasLineDerivAt, hline]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (N (x, k))).const_add (Φ (x, h))

variable {K' : 𝓓_{C}((ℝ × ℝ) × V, ℝ) → ℝ × ℝ → V → ℝ} {S : Set V} {R M₁ : ℝ}

/-- **The section of the perturbed data.** The Floer section of the truncated data with the
perturbation `h` is that of the unperturbed data plus the change of the variation of `h`. -/
private theorem floerSection_eq_add
    (hC : (C : Set ((ℝ × ℝ) × V)) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ) (hS : IsCompact S)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJ' : ContDiff ℝ (⊤ : ℕ∞) (uncurry J'))
    (hJS : ∀ z, ∀ y ∉ S, J' z y = 0)
    (hK' : ∀ h, ContDiff ℝ (⊤ : ℕ∞) (uncurry (K' h)) ∧ ∀ z, ∀ y ∉ S, K' h z y = 0)
    (hX : ∀ h z y, ω.hamiltonianVectorField (K' h z) y = ω.hamiltonianVectorField (K' 0 z) y +
      ω.hamiltonianVectorField (fun y ↦ h (z, y)) y)
    (hJR : ∀ z : ℝ × ℝ, z.2 ∈ Ioo (0 : ℝ) 1 → J' (rectangleProj R z) = J' z)
    (hw : ContDiff ℝ 1 w) (hwM₁ : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ M₁)
    (hN : ∀ x h, N (x, h) =ᵐ[stripMeasure] fun z ↦
      -J' z (w z + continuousValue p x z) (ω.hamiltonianVectorField
        (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, y)) (w z + continuousValue p x z)))
    (x : CylinderSobolev.W1p V p) (h : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :
    ω.floerSection (continuousValue p) (fun z ↦ J' (rectangleProj R z)) (fun _ _ ↦ 0)
        (fun z ↦ K' (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h) (rectangleProj R z)) w x =
      ω.floerSection (continuousValue p) (fun z ↦ J' (rectangleProj R z)) (fun _ _ ↦ 0)
        (fun z ↦ K' 0 (rectangleProj R z)) w x + (N (x, h) - N (0, h)) := by
  have hae (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) := floerSection_comp_apply_ae (ω := ω)
    (Ks := fun _ _ ↦ 0) hJ' contDiff_const (hK' h).1 hS hJS (fun _ _ _ ↦ rfl) (hK' h).2 hw hwM₁
    (fst_ae_eq_continuousValue hp hpt) (rectangleProj R) x
  refine Lp.ext ?_
  filter_upwards [hae (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h), hae 0, hN x h, hN 0 h,
    ae_mem_openStrip, Lp.coeFn_add (ω.floerSection (continuousValue p)
      (fun z ↦ J' (rectangleProj R z)) (fun _ _ ↦ 0) (fun z ↦ K' 0 (rectangleProj R z)) w x)
      (N (x, h) - N (0, h)), Lp.coeFn_sub (N (x, h)) (N (0, h))] with z h₁ h₂ h₃ h₄ hz h₅ h₆
  rw [h₁, h₅, Pi.add_apply, h₂, h₆, Pi.sub_apply, h₃, h₄]
  simp only [floerZerothOrder_def, hX (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h),
    apply_rectangleProj hC _ hz.2, hJR z hz.2, map_add, map_zero,
    FunLike.coe_zero, Pi.zero_apply, add_zero]
  abel

end Calculus

section Localization

variable [NormedSpace ℝ V] {ω : SymplecticForm V}

/-- **The algebra of the universal section at a solution.** Let `J₁`, `J₂` be the values of `J` at
`u` and at `w`, let `Y`, `X₀` be the Hamiltonian vector fields of the homotopies perturbed by `h` at
`u` and by `h₀` at `w`, and `b`, `a`, `a₀` those of the homotopy, of `h` and of `h₀` at `w`. If the
jets `(w_s + ξ_s, w_t + ξ_t)` and `(w_s, w_t)` solve the two Floer equations, the value of the
universal section vanishes. -/
private theorem universal_value_eq_zero {J₁ J₂ : V →L[ℝ] V} {ws wt ξs ξt Y X₀ a a₀ b : V}
    (hu : ws + ξs - 0 + J₁ (wt + ξt - Y) = 0) (hw : ws - 0 + J₂ (wt - X₀) = 0)
    (hb : b + a₀ = X₀) :
    ξs + (J₁ (wt + ξt) - J₂ wt) + (-0 - J₁ Y - (-0 - J₂ (b + a))) + (-J₂ a - -J₂ a₀) = 0 := by
  refine Eq.trans ?_ ((congrArg₂ (· - ·) hu hw).trans (sub_zero 0))
  simp only [← hb, map_add, map_sub]
  abel

variable [FiniteDimensional ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)] {J J' : ℝ × ℝ → V → V →L[ℝ] V}
  {K H' : ℝ × ℝ → V → ℝ} {κ : ℝ × ℝ → ℝ × ℝ} {B : Set V}

/-- Along a map into `B`, the linearized operator only depends on the germs of the data at the
points of `B`, over the open strip. -/
private theorem floerSobolevOperator_eq_of_local
    (hloc : ∀ z : ℝ × ℝ, z.2 ∈ Ioo (0 : ℝ) 1 → J' (κ z) = J' z ∧ ∀ y ∈ B,
      J' z =ᶠ[𝓝 y] J z ∧ K (κ z) =ᶠ[𝓝 y] H' z) {u : ℝ × ℝ → V} (hu : ∀ z, u z ∈ B) :
    ω.floerSobolevOperator p (fun z ↦ J' (κ z)) (fun _ _ ↦ 0) (fun z ↦ K (κ z)) u =
      ω.floerSobolevOperator p J (fun _ _ ↦ 0) H' u := by
  rw [floerSobolevOperator_def, floerSobolevOperator_def, jetOperator_congr_ae]
  filter_upwards [ae_mem_openStrip] with z hz
  obtain ⟨h₁, h₂⟩ := hloc z hz.2
  exact ω.floerJetCoeff_congr_data_of_eventuallyEq u (h₁ ▸ (h₂ _ (hu z)).1) .rfl (h₂ _ (hu z)).2

end Localization

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ w : ℝ × ℝ → V} {xm xp : ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Compacts ((ℝ × ℝ) × V)}

/-- Floer cylinders in a compact set of the homotopy `H` perturbed by a function supported over
`(-R, R) × (0, 1)` are smooth, of period one, with bounded derivative, and zeros of the Floer
operator. -/
private theorem smooth_and_bounded_of_mem_connectingCylinderSet_perturbHomotopy
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hC : (C : Set ((ℝ × ℝ) × V)) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ)
    {h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)} {u : ℝ × ℝ → V}
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) (perturbHomotopy H h) B xm xp) :
    ContDiff ℝ 1 u ∧ (∃ M, ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ M) ∧
      (∀ s t, u (s, t + 1) = u (s, t)) ∧ (∀ z, u z ∈ B) ∧ ∀ z,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (perturbHomotopy H h) u z = 0 := by
  obtain ⟨⟨E, hu⟩, -, -⟩ := mem_connectingCylinderSet.1 hu
  have hs := h.tsupport_subset.trans hC
  have hH₂ : ContDiff ℝ 2 (uncurry H) := hH.of_le (by simp)
  have hh₂ : ContDiff ℝ 2 h := h.contDiff.of_le (by simp)
  obtain ⟨M, hM⟩ := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet
    (hcyl.perturbHomotopy hH₂ hh₂ h.hasCompactSupport hs) contDiff_const
    (contDiff_uncurry_perturbHomotopy hH₂ hh₂ h.hasCompactSupport hs)
    (hJ.of_le (by simp)) (fun _ _ ↦ rfl) (perturbHomotopy_add_one hHper) hB hJt E
  exact ⟨contDiff_of_mem_floerCylinderSet (n := 1) hu, ⟨M, fun z ↦
      (ContinuousLinearMap.unit_le_opNorm _ (0, 1) (by simp)).trans (hM u hu z)⟩,
    periodic_of_mem_floerCylinderSet hu, mem_of_mem_floerCylinderSet hu, fun z ↦
      (ω.floerOperator_eq_zero_iff J _ _ u z).2 (isComplexLinearMap_of_mem_floerCylinderSet hu z)⟩

/-- **The universal section vanishes at the solutions.** Let `w` and `u = w + ξ` be zeros with
values in `B` of the Floer operators of the homotopy `H` perturbed by `h₀` and by `h`. Then the
Floer section of the truncated data with the perturbation `h` at `ξ` is the difference of the
variations of `h₀` and of `h` at `w`. -/
private theorem floerSection_add_eq_zero {J' : ℝ × ℝ → V → V →L[ℝ] V}
    {K' : 𝓓_{C}((ℝ × ℝ) × V, ℝ) → ℝ × ℝ → V → ℝ} {S : Set V} {M₁ : ℝ}
    {N : CylinderSobolev.W1p V p × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C → Lp V p stripMeasure}
    (hC : (C : Set ((ℝ × ℝ) × V)) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ) (hS : IsCompact S)
    (hp : 2 < p) (hpt : p ≠ ∞) (hJ' : ContDiff ℝ (⊤ : ℕ∞) (uncurry J'))
    (hJS : ∀ z, ∀ y ∉ S, J' z y = 0)
    (hK' : ∀ h, ContDiff ℝ (⊤ : ℕ∞) (uncurry (K' h)) ∧ ∀ z, ∀ y ∉ S, K' h z y = 0)
    (hX : ∀ h z y, ω.hamiltonianVectorField (K' h z) y = ω.hamiltonianVectorField (K' 0 z) y +
      ω.hamiltonianVectorField (fun y ↦ h (z, y)) y)
    (hloc : ∀ z : ℝ × ℝ, z.2 ∈ Ioo (0 : ℝ) 1 → J' (rectangleProj R z) = J' z ∧ ∀ y ∈ B,
      J' z =ᶠ[𝓝 y] (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) ∧
      ∀ h, K' h (rectangleProj R z) =ᶠ[𝓝 y] perturbHomotopy H h z)
    (hw : ContDiff ℝ 1 w) (hwM₁ : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ M₁)
    (hN : ∀ x h, N (x, h) =ᵐ[stripMeasure] fun z ↦
      -J' z (w z + continuousValue p x z) (ω.hamiltonianVectorField
        (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, y)) (w z + continuousValue p x z)))
    (hwper : ∀ s t, w (s, t + 1) = w (s, t)) (hwB : ∀ z, w z ∈ B)
    {h h₀ : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C} {x : CylinderSobolev.W1p V p}
    (hwfl : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h₀)) w z = 0)
    (hu : ContDiff ℝ 1 fun z ↦ w z + continuousValue p x z)
    (huper : ∀ s t, w (s, t + 1) + continuousValue p x (s, t + 1) =
      w (s, t) + continuousValue p x (s, t))
    (huB : ∀ z, w z + continuousValue p x z ∈ B)
    (hufl : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h))
      (fun z ↦ w z + continuousValue p x z) z = 0)
    (hξ : (x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      jet ((fun z ↦ w z + continuousValue p x z) - w)) :
    ω.floerSection (continuousValue p) (fun z ↦ J' (rectangleProj R z)) (fun _ _ ↦ 0)
        (fun z ↦ K' (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h) (rectangleProj R z)) w x +
      (N (0, h) - N (0, h₀)) = 0 := by
  let ι := supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C
  let T := ω.floerSection (continuousValue p) (fun z ↦ J' (rectangleProj R z)) (fun _ _ ↦ 0)
    (fun z ↦ K' (ι h) (rectangleProj R z)) w
  refine Lp.ext ?_
  filter_upwards [floerSection_comp_apply_ae (ω := ω) (Ks := fun _ _ ↦ 0) hJ' contDiff_const
    (hK' (ι h)).1 hS hJS (fun _ _ _ ↦ rfl) (hK' (ι h)).2 hw hwM₁
    (fst_ae_eq_continuousValue hp hpt) (rectangleProj R) x, hN 0 h, hN 0 h₀, ae_mem_openStrip,
    ω.ae_floer_add_of_floerOperator_eq_zero hp hpt (hw.differentiable one_ne_zero)
      (hu.differentiable one_ne_zero) hwper huper (fun z _ ↦ hufl z) hξ,
    Lp.coeFn_add (T x) (N (0, h) - N (0, h₀)), Lp.coeFn_sub (N (0, h)) (N (0, h₀)),
    Lp.coeFn_zero V p stripMeasure] with z h₁ h₂ h₃ hz h₄ h₅ h₆ h₇
  obtain ⟨hJz, hBz⟩ := hloc z hz.2
  have hwz := hwfl z
  rw [floerOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq] at hwz
  rw [h₅, h₇, Pi.add_apply, h₆, Pi.sub_apply, h₁, h₂, h₃]
  simp only [floerZerothOrder_def, hJz, (hBz _ (huB z)).1.eq_of_nhds, (hBz _ (hwB z)).1.eq_of_nhds,
    ω.hamiltonianVectorField_congr_of_eventuallyEq ((hBz _ (huB z)).2 (ι h)),
    hamiltonianVectorField_const, Pi.zero_apply, map_zero, FunLike.coe_zero, add_zero,
    hX (ι h) _ (w z), apply_rectangleProj hC _ hz.2] at h₄ hwz ⊢
  refine universal_value_eq_zero h₄ hwz ?_
  rw [← ω.hamiltonianVectorField_congr_of_eventuallyEq ((hBz _ (hwB z)).2 (ι h₀)), hX (ι h₀)]
  simp only [apply_rectangleProj hC _ hz.2, ι]

/-- **The universal section of the perturbations of a homotopy.** Let `H` be a smooth homotopy and
`J` a smooth family of almost complex structures, of period one in `t` and cylindrical near the ends
with radius `R`, with `J` tamed by `ω` on the compact set `B`. Let `C` be a compact set over the
open rectangle `(-R, R) × (0, 1)`, and let `w` be a Floer cylinder in `B` with limits `x₋` and `x₊`
for the homotopy perturbed by the element `h₀` of the separable Banach carrier of smooth functions
supported in `C`. For `2 < p < ∞` there is a map `Φ` on `W^{1,p}(ℝ × S¹, V)` times the carrier, with
values in `Lᵖ(ℝ × S¹, V)` and of class `C^n` for every `n`, with the following properties at every
`(ξ, h)` such that `u = w + ξ` is a Floer cylinder in `B` with limits `x₋` and `x₊` for the homotopy
perturbed by `h`: it vanishes there, its derivative in `ξ` is the linearized operator `D_u` of the
perturbed data, and its derivative in the direction of `k` is `-J(u) X_k(u)`. -/
theorem exists_universalSection_perturbHomotopy (hp : 2 < p) (hpt : p ≠ ∞)
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : ∀ s t, H (s, t + 1) = H (s, t))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hC : (C : Set ((ℝ × ℝ) × V)) ⊆ (Ioo (-R) R ×ˢ Ioo (0 : ℝ) 1) ×ˢ univ)
    {h₀ : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C}
    (hw : w ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0)
      (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h₀)) B xm xp) :
    ∃ Φ : CylinderSobolev.W1p V p × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C → Lp V p stripMeasure,
      (∀ n : ℕ, ContDiff ℝ n Φ) ∧ ∀ x h,
        (fun z ↦ w z + continuousValue p x z) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0)
          (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h)) B xm xp →
        Φ (x, h) = 0 ∧
        HasFDerivAt (fun x' ↦ Φ (x', h))
          (ω.floerSobolevOperator p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (perturbHomotopy H (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h))
            fun z ↦ w z + continuousValue p x z) x ∧
        ∀ k, fderiv ℝ Φ (x, h) (0, k) =ᵐ[stripMeasure] fun z ↦
          -(J z (w z + continuousValue p x z)).toLinearMap.toContinuousLinearMap
            (ω.hamiltonianVectorField
              (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k (z, y))
              (w z + continuousValue p x z)) := by
  let ι := supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C
  have hbd {h} {u} := smooth_and_bounded_of_mem_connectingCylinderSet_perturbHomotopy (h := h)
    (u := u) (xm := xm) (xp := xp) hcyl hH hHper hJ hB hJt hC
  obtain ⟨hw₁, ⟨M₁, hwM₁⟩, hwper, hwB, hwfl⟩ := hbd hw
  obtain ⟨M₀, hM₀⟩ := hB.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨S, J', K', hS, hJ', hJS, hK', hX, hloc⟩ :=
    exists_truncatedData (ω := ω) hcyl hH hJ hB hC
  obtain ⟨N, hNs, hN⟩ := exists_contDiff_ae_eq_hamiltonianTimeVariation (p := p) ω hJ' C
    hw₁.continuous (X := CylinderSobolev.W1p V p) (continuousValue p) stripMeasure
  -- The Floer section of the truncated data with the perturbation `h`.
  let T (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) := ω.floerSection (continuousValue p)
    (fun z ↦ J' (rectangleProj R z)) (fun _ _ ↦ 0) (fun z ↦ K' h (rectangleProj R z)) w
  have hT (x h) : T (ι h) x = T 0 x + (N (x, h) - N (0, h)) :=
    floerSection_eq_add hC hS hp hpt hJ' hJS hK' hX (fun z hz ↦ (hloc z hz).1) hw₁ hwM₁ hN x h
  have hΦ (x h) : T 0 x + N (x, h) - N (0, h₀) = T (ι h) x + (N (0, h) - N (0, h₀)) := by
    rw [hT]
    abel
  have hΦs (n : ℕ) : ContDiff ℝ n fun r : CylinderSobolev.W1p V p ×
      SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C ↦ T 0 r.1 + N r - N (0, h₀) :=
    (((contDiff_floerSection_comp (Ks := fun _ _ ↦ 0) hJ' contDiff_const (hK' 0).1 hS hJS
      (fun _ _ _ ↦ rfl) (hK' 0).2 hw₁ hwM₁ (fst_ae_eq_continuousValue hp hpt)
      (fun z ↦ hM₀ _ (hwB z)) (rectangleProj R) n).comp contDiff_fst).add
        (hNs.of_le (by exact_mod_cast le_top))).sub contDiff_const
  refine ⟨_, hΦs, fun x h hu ↦ ?_⟩
  obtain ⟨hu₁, ⟨M, hM⟩, huper, huB, hufl⟩ := hbd hu
  have hcv : (fun z ↦ w z + continuousValue p x z) - w = continuousValue p x :=
    funext fun z ↦ add_sub_cancel_left _ _
  have hξ : (x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      jet ((fun z ↦ w z + continuousValue p x z) - w) := by
    rw [hcv]
    exact ae_eq_jet_continuousValue hp hpt x (hcv ▸ hu₁.sub hw₁)
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · exact (hΦ x h).trans (floerSection_add_eq_zero hC hS hp hpt hJ' hJS hK' hX hloc hw₁ hwM₁ hN
      hwper hwB hwfl hu₁ huper huB hufl hξ)
  · simp only [hΦ]
    rw [← floerSobolevOperator_eq_of_local (K := K' (ι h)) (fun z hz ↦ ⟨(hloc z hz).1, fun y hy ↦
      ⟨((hloc z hz).2 y hy).1, ((hloc z hz).2 y hy).2 (ι h)⟩⟩) huB]
    exact (hasStrictFDerivAt_floerSection_comp (Ks := fun _ _ ↦ 0) hJ' contDiff_const
      (hK' (ι h)).1 hS hJS (fun _ _ _ ↦ rfl) (hK' (ι h)).2 hw₁ hwM₁ hp hpt (rectangleProj R)
      (hu₁.differentiable one_ne_zero) hM hξ fun _ ↦ rfl).hasFDerivAt.add_const _
  · rw [fderiv_apply_inr_eq hN (A := fun x ↦ T 0 x - N (0, h₀)) (fun x h ↦ by abel)
      ((hΦs 1).differentiable one_ne_zero _) k]
    filter_upwards [hN x k, ae_mem_openStrip] with z hz hzΩ
    rw [hz, ((hloc z hzΩ.2).2 _ (huB z)).1.eq_of_nhds]

end TauCeti.SymplecticForm
