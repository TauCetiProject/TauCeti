/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WittenLaplacian.Coordinates
public import TauCeti.Analysis.Calculus.WittenLaplacian.Gap
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Euclidean
import TauCeti.Analysis.InnerProductSpace.Covector
import TauCeti.Analysis.InnerProductSpace.Euclidean.Basis
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# The harmonic-oscillator model of the Witten Laplacian of a Euclidean space

Let `V` be a finite-dimensional real inner product space of dimension `n`, regarded as a
manifold with its standard Riemannian metric and the constant orientation of an orientation `o`
of `V`, and let `b = (eᵢ)` be an orthonormal basis of `V`, indexed by a finite linearly ordered
type `ι`. A form `α` on `V` has the coordinate form

`φ(y) = b.alternatingFormCoeffs k (α (∑ᵢ yᵢ eᵢ))`

on `ℝ^ι`, and a function `f` on `V` the coordinate function `f (∑ᵢ yᵢ eᵢ)`. This file reads the
Witten Laplacian `Δ_t` of `V` (`TauCeti.wittenLaplacian`) and the `L²` pairing of forms on `V`
in these coordinates:

* in every degree, the coordinate form of `Δ_t α` is the coordinate Witten Laplacian
  `TauCeti.euclideanWittenLaplacian` of the coordinate form of `α`
  (`OrthonormalBasis.euclideanWittenLaplacian_alternatingFormCoeffs_model`);
* the `L²` pairing `∫_V ⟨β, α⟩ vol` of a form `β` with a compactly supported form `α` is the
  integral over `ℝ^ι` of the standard pairing of their coordinate forms
  (`OrthonormalBasis.integralTopForm_alternatingFormInner_model_eq_integral`), since the linear
  coordinates of an orthonormal basis carry the volume of `V` to Lebesgue measure;
* hence the quadratic form `∫_V ⟨Δ_t α, α⟩ vol` is that of the coordinate Witten Laplacian
  (`OrthonormalBasis.integralTopForm_inner_wittenLaplacian_model_eq_integral`).

Through these identities the harmonic-oscillator estimates of
`TauCeti.Analysis.Calculus.WittenLaplacian.Gap` hold for the Witten Laplacian of `V`. Let `f` be,
near every point where a compactly supported form `α` does not vanish, the quadratic model
`f₀ + ∑ᵢ aᵢ ⟨eᵢ, x - p⟩² / 2` centred at `p`, with every `|aᵢ| ≥ c`, whose Morse index at `p` is
the number of negative `aᵢ`. For `t ≥ 0`:

* if the degree of `α` is not the Morse index, then `2 t c ∫_V |α|² vol ≤ ∫_V ⟨Δ_t α, α⟩ vol`
  (`OrthonormalBasis.two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model`);
* in every degree, the same bound holds when `α` is orthogonal to the Gaussian ground state of the
  model in the degree of the Morse index (the variant `..._of_orthogonal` of the previous
  theorem).

This is the local model of Witten's proof of the Morse inequalities near a critical point at
which the metric is Euclidean. There the quadratic form of the Witten Laplacian of a Riemannian
manifold is split along a partition of unity by the IMS formula
(`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`), and a piece supported in an
isometric chart has the quadratic form of its pullback
(`TauCeti.IsLocalRiemannianIsometry.integralTopForm_inner_wittenLaplacian_mpullback`); on `V`
the bounds above estimate it.

## Main results

* `TauCeti.alternatingFormInner_tangentSpace_model`: the pointwise inner product of forms on the
  tangent spaces of `V` is that of forms on `V`.
* `OrthonormalBasis.euclideanWittenLaplacian_alternatingFormCoeffs_model`: the Witten Laplacian
  of `V` in coordinates, in every degree.
* `OrthonormalBasis.integralTopForm_alternatingFormInner_model_eq_integral`,
  `OrthonormalBasis.integralTopForm_inner_wittenLaplacian_model_eq_integral`: the `L²` pairing and
  the quadratic form of the Witten Laplacian in coordinates.
* `OrthonormalBasis.two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model`
  and its variant `..._of_orthogonal`: the harmonic-oscillator gap.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped Manifold ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] {k l : ℕ}

namespace TauCeti

/-- The pointwise inner product of alternating forms on a tangent space of `V`, for its standard
Riemannian metric, is the inner product `TauCeti.alternatingFormInner` of forms on `V`. -/
@[simp]
theorem alternatingFormInner_tangentSpace_model (x : V)
    (a c : TangentSpace 𝓘(ℝ, V) x [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k a c =
      alternatingFormInner V k (a : V [⋀^Fin k]→L[ℝ] ℝ) (c : V [⋀^Fin k]→L[ℝ] ℝ) := by
  -- The standard metric makes the identity of `V` an isometry from the tangent space at `x`, and
  -- the inner product of forms is natural under isometries.
  let D : TangentSpace 𝓘(ℝ, V) x ≃ₗᵢ[ℝ] V :=
    { toLinearEquiv := LinearEquiv.refl ℝ V
      norm_map' := fun _ ↦ norm_tangentSpace_vectorSpace.symm }
  -- Pulling `a` and `c` back along `D`, which is the identity of `V`, gives `a` and `c` themselves
  -- by definition.
  exact D.alternatingFormInner_compContinuousLinearMap (a : V [⋀^Fin k]→L[ℝ] ℝ)
    (c : V [⋀^Fin k]→L[ℝ] ℝ)

end TauCeti

namespace OrthonormalBasis

open TauCeti

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (b : OrthonormalBasis ι ℝ V)
  (o : _root_.Orientation ℝ V (Fin n))

/-- **The Witten Laplacian of a Euclidean space in coordinates**, in every degree: the coordinate
Witten Laplacian `TauCeti.euclideanWittenLaplacian` of the coordinate form of `α`, for the
coordinate function of `f`, is the coordinate form of the Witten Laplacian `Δ_t α` of `V`, for the
constant orientation `o` and the standard Riemannian metric. -/
theorem euclideanWittenLaplacian_alternatingFormCoeffs_model
    (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ) (hkl : k + l = n) (α : SmoothForm 𝓘(ℝ, V) V ℝ k)
    (y : ι → ℝ) :
    euclideanWittenLaplacian (fun z ↦ f (b.toBasis.equivFunL.symm z)) t
        (fun z ↦ b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm z))) y =
      b.alternatingFormCoeffs k ((wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl α).val
          (b.toBasis.equivFunL.symm y)) := by
  have hV : finrank ℝ V = n := Fact.out
  -- Split into dimension `0`, degree `0`, the top degree and the intermediate degrees.
  rcases k with _ | k <;> rcases l with _ | l
  · -- In dimension `0` there are no coordinates, and both Witten Laplacians vanish.
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by
      rw [← finrank_eq_card_basis b.toBasis]; omega)
    simp only [euclideanWittenLaplacian_def, euclideanWittenExtDeriv_apply,
      euclideanWittenCodifferential_apply, Finset.univ_eq_empty, Finset.sum_empty, Pi.add_apply,
      add_zero, wittenLaplacian_zero_zero, ZeroMemClass.coe_zero, Pi.zero_apply]
    exact (map_zero _).symm
  · rw [wittenLaplacian_model_zero_add_one_apply o f t hkl α]
    exact b.euclideanWittenLaplacian_alternatingFormCoeffs_of_degree_zero o (by omega) f t α.val y
  · rw [wittenLaplacian_model_add_one_zero_apply o f t hkl α]
    exact b.euclideanWittenLaplacian_alternatingFormCoeffs_of_eq_finrank o (by omega) f t α.val y
  · rw [wittenLaplacian_model_add_one_add_one_apply o f t hkl α]
    exact b.euclideanWittenLaplacian_alternatingFormCoeffs o (by omega) (by omega) f t α.val y

/-- **The `L²` pairing of forms on a Euclidean space in coordinates.** For a smooth form `β` and a
compactly supported smooth form `α` on `V`, the integral `∫_V ⟨β, α⟩ vol`, for the constant
orientation `o` and the standard Riemannian metric, is the integral over `ℝ^ι` of the standard
pairing of the coordinate forms of `β` and `α`. -/
theorem integralTopForm_alternatingFormInner_model_eq_integral [MeasurableSpace V] [BorelSpace V]
    {α β : SmoothForm 𝓘(ℝ, V) V ℝ k} (hα : α ∈ compactlySupportedForms 𝓘(ℝ, V) V k) :
    integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (β.val x) (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) =
      ∫ y, ∑ s, b.alternatingFormCoeffs k (β.val (b.toBasis.equivFunL.symm y)) s *
        b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm y)) s := by
  set g : V → ℝ := fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (β.val x) (α.val x)
  -- The integrand is continuous and vanishes wherever `α` does.
  have hg : Continuous g :=
    (β.isSmoothForm.contMDiff_alternatingFormInner α.isSmoothForm).continuous
  have hgc : HasCompactSupport g := by
    refine ((mem_compactlySupportedForms 𝓘(ℝ, V)).1 hα).of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun x hx h ↦ hx ?_)
    simp only [g, h]
    exact LinearMap.map_zero _
  have : IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, V)) (n := ∞)
  -- Integrate against the Riemannian volume, which is Lebesgue measure, and change variables
  -- along the linear coordinates, which preserve it.
  rw [integralTopForm_smul_riemannianVolumeForm _ hg hgc, riemannianVolume_eq_volume,
    ← b.measurePreserving_toBasis_equivFunL_symm.integral_comp
      b.toBasis.equivFunL.symm.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [g, alternatingFormInner_tangentSpace_model]
  exact (b.sum_alternatingFormCoeffs_mul _ _).symm

/-- **The quadratic form of the Witten Laplacian of a Euclidean space in coordinates.** For a
compactly supported smooth form `α` on `V`, the integral `∫_V ⟨Δ_t α, α⟩ vol`, for the constant
orientation `o` and the standard Riemannian metric, is the integral over `ℝ^ι` of the standard
pairing of the coordinate Witten Laplacian of the coordinate form `φ` of `α` with `φ`. -/
theorem integralTopForm_inner_wittenLaplacian_model_eq_integral [MeasurableSpace V] [BorelSpace V]
    (f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯) (t : ℝ) (hkl : k + l = n)
    {α : SmoothForm 𝓘(ℝ, V) V ℝ k} (hα : α ∈ compactlySupportedForms 𝓘(ℝ, V) V k) :
    integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k
          ((wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl α).val x)
          (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) =
      ∫ y, ∑ s, euclideanWittenLaplacian (fun z ↦ f (b.toBasis.equivFunL.symm z)) t
          (fun z ↦ b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm z))) y s *
        b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm y)) s := by
  simp only [b.integralTopForm_alternatingFormInner_model_eq_integral o hα,
    b.euclideanWittenLaplacian_alternatingFormCoeffs_model o f t hkl α]

/-! ### The harmonic-oscillator gap -/

/-- The coordinate form of a smooth form on `V` is smooth. -/
private theorem contDiff_alternatingFormCoeffs_comp (α : SmoothForm 𝓘(ℝ, V) V ℝ k) :
    ContDiff ℝ 2 fun z ↦ b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm z)) :=
  (LinearMap.toContinuousLinearMap (b.alternatingFormCoeffs k)).contDiff.comp
    (((isSmoothForm_modelSpace_iff.1 α.isSmoothForm).of_le (by simp)).comp
      b.toBasis.equivFunL.symm.contDiff)

/-- The coordinate form of a compactly supported form on `V` is compactly supported. -/
private theorem hasCompactSupport_alternatingFormCoeffs_comp {α : SmoothForm 𝓘(ℝ, V) V ℝ k}
    (hα : α ∈ compactlySupportedForms 𝓘(ℝ, V) V k) :
    HasCompactSupport fun z ↦ b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm z)) :=
  (HasCompactSupport.comp_left (g := b.alternatingFormCoeffs k)
    ((mem_compactlySupportedForms 𝓘(ℝ, V)).1 hα) (map_zero _)).comp_homeomorph
      b.toBasis.equivFunL.symm.toHomeomorph

/-- If `f` is the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, x - p⟩² / 2` near every point where `α` does
not vanish, then its coordinate function is the translated diagonal model near every point where
the coordinate form of `α` does not vanish. -/
private theorem eventuallyEq_diagonalQuadratic_comp {f : V → ℝ} {α : SmoothForm 𝓘(ℝ, V) V ℝ k}
    {a : ι → ℝ} {p : V} {f₀ : ℝ}
    (hf : ∀ x, α.val x ≠ 0 →
      f =ᶠ[𝓝 x] fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p)))
    (y : ι → ℝ) (hy : b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm y)) ≠ 0) :
    (fun z ↦ f (b.toBasis.equivFunL.symm z)) =ᶠ[𝓝 y]
      fun z ↦ f₀ + diagonalQuadratic a (z - b.toBasis.equivFunL p) := by
  have hα : α.val (b.toBasis.equivFunL.symm y) ≠ 0 := fun h ↦ hy (by rw [h]; exact map_zero _)
  filter_upwards [(hf _ hα).comp_tendsto (b.toBasis.equivFunL.symm.continuous.tendsto y)]
    with z hz
  simp only [Function.comp_apply] at hz
  rw [hz, map_sub, ContinuousLinearEquiv.apply_symm_apply]

/-- **The harmonic-oscillator gap of the Witten Laplacian of a Euclidean space.** Let `α` be a
compactly supported smooth `k`-form on `V` such that, near every point where `α` does not vanish,
`f` is the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, x - p⟩² / 2` in the orthonormal basis `(eᵢ)`, with
`c ≤ |aᵢ|` for every `i`. If `k` is not the Morse index `#{i | aᵢ < 0}` of the model and `t ≥ 0`,
then `2 t c ∫_V |α|² vol ≤ ∫_V ⟨Δ_t α, α⟩ vol`, for the Witten Laplacian `Δ_t` of `V` with the
constant orientation `o` and the standard Riemannian metric. -/
theorem two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model
    [MeasurableSpace V] [BorelSpace V] {f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} {a : ι → ℝ} {p : V}
    {f₀ t c : ℝ} (ht : 0 ≤ t) (hc : ∀ i, c ≤ |a i|) (hkl : k + l = n)
    (hk : (Finset.univ.filter fun i ↦ a i < 0).card ≠ k) {α : SmoothForm 𝓘(ℝ, V) V ℝ k}
    (hα : α ∈ compactlySupportedForms 𝓘(ℝ, V) V k)
    (hf : ∀ x, α.val x ≠ 0 →
      (f : V → ℝ) =ᶠ[𝓝 x] fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p))) :
    2 * t * c * integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (α.val x) (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) ≤
      integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k
          ((wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl α).val x)
          (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) := by
  rw [b.integralTopForm_alternatingFormInner_model_eq_integral o hα,
    b.integralTopForm_inner_wittenLaplacian_model_eq_integral o f t hkl hα]
  -- The coordinate form has degree `k`, so its component at the multi-index of the Morse index
  -- vanishes, and the harmonic-oscillator gap in coordinates applies to all of it.
  refine le_of_eq_of_le ?_
    (two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_mul_of_eventuallyEq ht hc
      (b.contDiff_alternatingFormCoeffs_comp α) (b.hasCompactSupport_alternatingFormCoeffs_comp hα)
      (b.eventuallyEq_diagonalQuadratic_comp hf))
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  exact ((Finset.sum_erase Finset.univ
    (f := fun s ↦ b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm y)) s ^ 2)
    ((pow_eq_zero_iff two_ne_zero).2 (b.alternatingFormCoeffs_apply_of_card_ne _ hk))).trans
      (Finset.sum_congr rfl fun s _ ↦ sq _)).symm

/-- **The harmonic-oscillator gap above the ground state, for the Witten Laplacian of a Euclidean
space.** Let `α` be a compactly supported smooth form on `V` such that, near every point where `α`
does not vanish, `f` is the quadratic model `f₀ + ∑ᵢ aᵢ ⟨eᵢ, x - p⟩² / 2` in the orthonormal basis
`(eᵢ)`, with `c ≤ |aᵢ|` for every `i`. If `t ≥ 0` and the coordinate form of `α` is orthogonal to
the Gaussian ground state `Ψ_{0,s₀}` of the model (`TauCeti.diagonalQuadraticWittenEigenform`),
centred at `p`, in the degree `s₀ = {i | aᵢ < 0}` of its Morse index, then
`2 t c ∫_V |α|² vol ≤ ∫_V ⟨Δ_t α, α⟩ vol`, for the Witten Laplacian `Δ_t` of `V` with the
constant orientation `o` and the standard Riemannian metric. -/
theorem two_mul_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian_model_of_orthogonal
    [MeasurableSpace V] [BorelSpace V] {f : C^∞⟮𝓘(ℝ, V), V; ℝ⟯} {a : ι → ℝ} {p : V}
    {f₀ t c : ℝ} (ht : 0 ≤ t) (hc : ∀ i, c ≤ |a i|) (hkl : k + l = n)
    {α : SmoothForm 𝓘(ℝ, V) V ℝ k} (hα : α ∈ compactlySupportedForms 𝓘(ℝ, V) V k)
    (hf : ∀ x, α.val x ≠ 0 →
      (f : V → ℝ) =ᶠ[𝓝 x] fun y ↦ f₀ + diagonalQuadratic a (b.toBasis.equivFunL (y - p)))
    (horth : ∫ x, ∑ s, diagonalQuadraticWittenEigenform a t 0
      (Finset.univ.filter fun i ↦ a i < 0) (b.toBasis.equivFunL (x - p)) s *
        b.alternatingFormCoeffs k (α.val x) s = 0) :
    2 * t * c * integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k (α.val x) (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) ≤
      integralTopForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm))
        (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, V) x) k
          ((wittenLaplacian (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) f t hkl α).val x)
          (α.val x) •
          riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o
            ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)) x) := by
  rw [b.integralTopForm_alternatingFormInner_model_eq_integral o hα,
    b.integralTopForm_inner_wittenLaplacian_model_eq_integral o f t hkl hα]
  -- Read the orthogonality in the linear coordinates, which preserve the volume.
  have horth' : ∫ y, ∑ s, diagonalQuadraticWittenEigenform a t 0
      (Finset.univ.filter fun i ↦ a i < 0) (y - b.toBasis.equivFunL p) s *
        b.alternatingFormCoeffs k (α.val (b.toBasis.equivFunL.symm y)) s = 0 := by
    refine Eq.trans ?_ horth
    rw [← b.measurePreserving_toBasis_equivFunL_symm.integral_comp
      b.toBasis.equivFunL.symm.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  refine le_of_eq_of_le ?_
    (two_mul_mul_integral_le_integral_sum_euclideanWittenLaplacian_of_eventuallyEq_of_orthogonal
      ht hc (b.contDiff_alternatingFormCoeffs_comp α)
      (b.hasCompactSupport_alternatingFormCoeffs_comp hα)
      (b.eventuallyEq_diagonalQuadratic_comp hf) horth')
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun y ↦ Finset.sum_congr rfl fun s _ ↦
    (sq _).symm))

end OrthonormalBasis
