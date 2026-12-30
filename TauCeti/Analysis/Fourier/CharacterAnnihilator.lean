/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Ring.Periodic
public import TauCeti.Topology.Algebra.Group.CharacterAnnihilator

/-!
# Fourier identities for subgroups and character annihilators

Let `ψ : AddChar R Circle`, `L : V →ₗ[R] W →ₗ[R] R` and `μ` a measure on `V`, and write
`𝓕 f = VectorFourier.fourierIntegral ψ μ L f`, so that `𝓕 f w = ∫ ψ (-L v w) • f v ∂μ`. This file
relates periods of `f` and the support of `𝓕 f` through the character annihilator
`U.characterAnnihilator ψ L` of an additive subgroup `U` of `V`, and computes the transform of the
indicator of `U` and of its cosets. These are the identities behind Fourier analysis on a
nonarchimedean local field, where a Schwartz–Bruhat function is a finite combination of indicators
of cosets of a compact open lattice, and the self-dual measure is normalized by the volumes of a
lattice and of its annihilator. Here `R` is any commutative ring and `V`, `W` any modules: no
topology, nondegeneracy or Haar normalization is assumed beyond what each statement uses.

All transforms are Mathlib's totalized Bochner integrals, so none of the identities carries an
integrability hypothesis. Translation invariance of `μ` is needed only where a period of `f` is
used.

## Main results

* `VectorFourier.fourierIntegral_eq_zero_of_periodic`: a period `u` of `f` kills `𝓕 f` at every
  frequency `w` with `ψ (L u w) ≠ 1`.
* `VectorFourier.support_fourierIntegral_subset`: if every element of `U` is a period of `f`, then
  `𝓕 f` is supported in the annihilator of `U`.
* `VectorFourier.fourierIntegral_indicator_addSubgroup`: `𝓕 (1_U · c) = 1_(U⊥) · μ.real U • c`.
* `VectorFourier.fourierIntegral_indicator_addSubgroup_comp_sub_right`: the transform of the
  indicator of the coset `a + U`.
* `VectorFourier.fourierIntegral_char_smul`: modulation by `ψ (L · w₀)` translates the transform
  by `w₀`.
* `VectorFourier.periodic_fourierIntegral`: if `f` is supported in `U`, every element of the
  annihilator of `U` is a period of `𝓕 f`.
* `VectorFourier.isLocallyConstant_fourierIntegral`: the transform of a function supported in a
  compact subgroup is locally constant.
* `VectorFourier.hasCompactSupport_fourierIntegral`: if `f` is `U`-periodic and the annihilator of
  `U` is compact, `𝓕 f` has compact support.
* `VectorFourier.fourierIntegral_fourierIntegral_indicator_addSubgroup`: Fourier inversion for the
  indicator of `U`, when `U` is the annihilator of its annihilator and the two volumes are
  reciprocal.
* `VectorFourier.fourierIntegral_fourierIntegral_of_periodic`: under the same duality and volume
  hypotheses, Fourier inversion `𝓕 (𝓕 f) v = f (-v)` for every integrable `U`-periodic `f`.
* `VectorFourier.fourierIntegral_inv_dotProductBilin`: on `R^ι` with the dot product, the
  transform for `ψ⁻¹` has the positive kernel `ψ (x · y)`.
* `Fourier.fourierIntegral_eq_vectorFourierIntegral`: the transform `Fourier.fourierIntegral` on
  the ring `R` itself is the case `L = LinearMap.mul R R`, so the results above apply to it.
* `Fourier.fourierIntegral_inv_apply`: on `R`, the transform for `ψ⁻¹` has the positive kernel
  `ψ (x y)`.
* `TauCeti.integral_indicator_mul_addChar_star_mul`,
  `TauCeti.lintegral_enorm_integral_indicator_mul_addChar_star_mul`: in a ring with involution, the
  indicator of a self-dual subring `O` is, up to the factor `μ(O)`, its own transform for the kernel
  `ψ (star v * w)`, and its transform has `L¹` norm one when `μ(O) = 1`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, Thesis (1950), in
  Cassels–Fröhlich, *Algebraic Number Theory*, §2.2.
-/

public section

open MeasureTheory Function Set
open scoped ENNReal

namespace VectorFourier

variable {R V W E : Type*} [CommRing R] [AddCommGroup V] [Module R V] [MeasurableSpace V]
  [AddCommGroup W] [Module R W] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (ψ : AddChar R Circle) (μ : Measure V) (L : V →ₗ[R] W →ₗ[R] R)

section Period

variable [MeasurableAdd V] [μ.IsAddRightInvariant]

/-- **Fourier vanishing from a period.** If `u` is a period of `f` and the phase `ψ (L u w)` is
nontrivial, the Fourier transform of `f` vanishes at `w`. -/
theorem fourierIntegral_eq_zero_of_periodic {f : V → E} {u : V} (hf : Periodic f u) {w : W}
    (hw : ψ (L u w) ≠ 1) : fourierIntegral ψ μ L f w = 0 := by
  have hfu : (f ∘ fun v ↦ v + u) = f := funext hf
  have h := congrFun (fourierIntegral_comp_add_right ψ μ L f u) w
  rw [hfu, Circle.smul_def] at h
  -- `h` says that `𝓕 f w` is fixed by the scalar `ψ (L u w) ≠ 1`.
  have hsub : ((ψ (L u w) : ℂ) - 1) • fourierIntegral ψ μ L f w = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  refine (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h1 ↦ hw ?_)
  exact Circle.ext (by simpa using h1)

/-- **Fourier support lies in the period annihilator.** If every element of `U` is a period of
`f`, the Fourier transform of `f` is supported in `U.characterAnnihilator ψ L`. -/
theorem support_fourierIntegral_subset {f : V → E} {U : AddSubgroup V}
    (hf : ∀ u ∈ U, Periodic f u) :
    support (fourierIntegral ψ μ L f) ⊆ U.characterAnnihilator ψ L := by
  intro w hw
  rw [SetLike.mem_coe, AddSubgroup.mem_characterAnnihilator]
  intro u hu
  by_contra h
  exact hw (fourierIntegral_eq_zero_of_periodic ψ μ L (hf u hu) h)

variable [CompleteSpace E]

/-- **Fourier transform of a subgroup indicator.** For a measurable additive subgroup `U` and a
right-invariant measure `μ`, the transform of `1_U · c` is `μ.real U • c` times the indicator of
the annihilator of `U`. No normalization of `μ` is assumed. -/
theorem fourierIntegral_indicator_addSubgroup {U : AddSubgroup V}
    (hU : MeasurableSet (U : Set V)) (c : E) :
    fourierIntegral ψ μ L ((U : Set V).indicator fun _ ↦ c) =
      (U.characterAnnihilator ψ L : Set W).indicator fun _ ↦ μ.real U • c := by
  ext w
  by_cases hw : w ∈ U.characterAnnihilator ψ L
  · rw [indicator_of_mem hw, ← integral_indicator_const c hU, fourierIntegral]
    -- On `U` the phase `ψ (-L v w)` is trivial, so the integrand is the indicator itself.
    congr 1 with v
    by_cases hv : v ∈ U
    · rw [indicator_of_mem hv, ← LinearMap.neg_apply, ← map_neg,
        AddSubgroup.mem_characterAnnihilator.mp hw _ (neg_mem hv), one_smul]
    · rw [indicator_of_notMem hv, smul_zero]
  · rw [indicator_of_notMem hw]
    exact notMem_support.mp fun h ↦ hw <| support_fourierIntegral_subset ψ μ L
      (fun _ ↦ Periodic.indicator_addSubgroup fun _ ↦ rfl) h

/-- **Fourier transform of a coset indicator.** The transform of `v ↦ 1_U (v - a) · c`, the
indicator of the coset `a + U`, is the subgroup formula multiplied by the phase `ψ (-L a w)`. -/
theorem fourierIntegral_indicator_addSubgroup_comp_sub_right {U : AddSubgroup V}
    (hU : MeasurableSet (U : Set V)) (c : E) (a : V) :
    fourierIntegral ψ μ L (fun v ↦ (U : Set V).indicator (fun _ ↦ c) (v - a)) =
      fun w ↦ ψ (-L a w) •
        (U.characterAnnihilator ψ L : Set W).indicator (fun _ ↦ μ.real U • c) w := by
  have h := fourierIntegral_comp_add_right ψ μ L ((U : Set V).indicator fun _ ↦ c) (-a)
  simp only [fourierIntegral_indicator_addSubgroup ψ μ L hU, map_neg, LinearMap.neg_apply] at h
  simpa [comp_def, sub_eq_add_neg] using h

end Period

/-- **Fourier transform of a character modulation.** Multiplying `f` by the character
`ψ (L · w₀)` translates its Fourier transform by `w₀`. No invariance of `μ` is needed. -/
theorem fourierIntegral_char_smul (f : V → E) (w₀ : W) :
    fourierIntegral ψ μ L (fun v ↦ ψ (L v w₀) • f v) =
      fun w ↦ fourierIntegral ψ μ L f (w - w₀) := by
  ext w
  simp only [fourierIntegral, smul_smul, ← AddChar.map_add_eq_mul, map_sub, neg_sub,
    neg_add_eq_sub]

/-- **Frequency periods from support containment.** If `f` is supported in `U`, every element of
the annihilator of `U` is a period of the Fourier transform of `f`. No invariance of `μ` is
needed. -/
theorem periodic_fourierIntegral {f : V → E} {U : AddSubgroup V} (hf : support f ⊆ U) {a : W}
    (ha : a ∈ U.characterAnnihilator ψ L) : Periodic (fourierIntegral ψ μ L f) a := fun w ↦ by
  -- Modulation by `ψ (L · a)` fixes `f`: the phase is trivial on `U` and `f` vanishes off `U`.
  have hmod : (fun v ↦ ψ (L v a) • f v) = f := funext fun v ↦ by
    by_cases hv : v ∈ U
    · rw [AddSubgroup.mem_characterAnnihilator.mp ha v hv, one_smul]
    · rw [notMem_support.mp fun h ↦ hv (hf h), smul_zero]
  simpa [hmod] using congrFun (fourierIntegral_char_smul ψ μ L f a) (w + a)

/-- **Local constancy of the Fourier transform.** For a jointly continuous pairing, the Fourier
transform of a function supported in a compact additive subgroup is locally constant. No
compatibility between the topology and the addition of `W` is needed. -/
theorem isLocallyConstant_fourierIntegral [TopologicalSpace V] [TopologicalSpace W]
    {f : V → E} {U : AddSubgroup V}
    (hU : IsCompact (U : Set V)) (hψL : Continuous fun p : V × W ↦ ψ (L p.1 p.2))
    (hf : support f ⊆ U) : IsLocallyConstant (fourierIntegral ψ μ L f) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun w ↦
    ⟨_, U.isOpen_setOf_sub_mem_characterAnnihilator hU hψL w, by simp, fun w' hw' ↦ ?_⟩
  simpa using periodic_fourierIntegral ψ μ L hf hw' w

/-- **Compact support from a compact period annihilator.** If every element of `U` is a period of
`f` and the annihilator of `U` is compact in the `R₁` space `W`, the Fourier transform of `f` has
compact support. -/
theorem hasCompactSupport_fourierIntegral [MeasurableAdd V] [μ.IsAddRightInvariant]
    [TopologicalSpace W] [R1Space W] {f : V → E} {U : AddSubgroup V}
    (hf : ∀ u ∈ U, Periodic f u) (hU : IsCompact (U.characterAnnihilator ψ L : Set W)) :
    HasCompactSupport (fourierIntegral ψ μ L f) :=
  HasCompactSupport.of_support_subset_isCompact hU (support_fourierIntegral_subset ψ μ L hf)

/-- **Fourier inversion for a subgroup indicator.** Let `μ` on `V` and `ν` on `W` be
right-invariant, and let `A = U.characterAnnihilator ψ L`. If the annihilator of `A` for the
transposed pairing `L.flip` is contained in `U` (it always contains `U`), and the volumes satisfy
`μ.real U * ν.real A = 1`, then transforming `1_U · c` first for `(μ, L)` and then for
`(ν, L.flip)` returns `1_U · c`. Since `U = -U`, this is the inversion formula `𝓕 (𝓕 f) v = f (-v)`
for `f = 1_U · c`. -/
theorem fourierIntegral_fourierIntegral_indicator_addSubgroup [MeasurableAdd V]
    [μ.IsAddRightInvariant] [CompleteSpace E] [MeasurableSpace W] [MeasurableAdd W]
    (ν : Measure W) [ν.IsAddRightInvariant] {U : AddSubgroup V} (hU : MeasurableSet (U : Set V))
    (hA : MeasurableSet (U.characterAnnihilator ψ L : Set W))
    (hdual : (U.characterAnnihilator ψ L).characterAnnihilator ψ L.flip ≤ U)
    (hvol : μ.real U * ν.real (U.characterAnnihilator ψ L) = 1) (c : E) :
    fourierIntegral ψ ν L.flip (fourierIntegral ψ μ L ((U : Set V).indicator fun _ ↦ c)) =
      (U : Set V).indicator fun _ ↦ c := by
  rw [fourierIntegral_indicator_addSubgroup ψ μ L hU, fourierIntegral_indicator_addSubgroup ψ ν
    L.flip hA, le_antisymm hdual (U.le_characterAnnihilator_characterAnnihilator_flip ψ L),
    smul_smul, mul_comm, hvol, one_smul]

section Inversion

variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace V] [BorelSpace V]
  [MeasurableAdd V] [μ.IsAddRightInvariant] [SigmaFinite μ] [TopologicalSpace W]
  [MeasurableSpace W] [BorelSpace W] [MeasurableAdd W] [SecondCountableTopologyEither W V]
  (ν : Measure W) [ν.IsAddRightInvariant] [SigmaFinite ν] [CompleteSpace E]

/-- **Fourier inversion for a periodic function.** Let `μ` on `V` and `ν` on `W` be
right-invariant, let `U` be an additive subgroup of `V` and `A = U.characterAnnihilator ψ L`. If
the annihilator of `A` for the transposed pairing `L.flip` is contained in `U` and the volumes
satisfy `μ.real U * ν.real A = 1`, then every integrable `U`-periodic `f` satisfies
`𝓕 (𝓕 f) v = f (-v)`, the first transform taken for `(μ, L)` and the second for `(ν, L.flip)`.

On a nonarchimedean local field every locally constant compactly supported function is periodic
under a compact open subgroup, so this is Fourier inversion on its Schwartz–Bruhat space for the
self-dual measure. -/
theorem fourierIntegral_fourierIntegral_of_periodic (hψ : Continuous ψ)
    (hL : Continuous fun p : V × W ↦ L p.1 p.2) {U : AddSubgroup V}
    (hU : MeasurableSet (U : Set V)) (hA : MeasurableSet (U.characterAnnihilator ψ L : Set W))
    (hdual : (U.characterAnnihilator ψ L).characterAnnihilator ψ L.flip ≤ U)
    (hvol : μ.real U * ν.real (U.characterAnnihilator ψ L) = 1) {f : V → E}
    (hf : Integrable f μ) (hper : ∀ u ∈ U, Periodic f u) (v : V) :
    fourierIntegral ψ ν L.flip (fourierIntegral ψ μ L f) v = f (-v) := by
  set A := U.characterAnnihilator ψ L
  have hAfin : ν A ≠ ∞ := fun h ↦ by simp [Measure.real, h] at hvol
  -- The test function `g = ψ (-L v ·) 1_A`, modulated so that its transform is a translate.
  set g : W → ℂ := fun ξ ↦ ψ (L.flip ξ (-v)) • (A : Set W).indicator (fun _ ↦ (1 : ℂ)) ξ
  have hg : Integrable g ν := by
    have hg' : g = (A : Set W).indicator fun ξ ↦ (ψ (L.flip ξ (-v)) : ℂ) := by
      ext ξ
      by_cases hξ : ξ ∈ A <;> simp [g, hξ, Circle.smul_def]
    rw [hg', integrable_indicator_iff hA]
    refine Measure.integrableOn_of_bounded (M := 1) hAfin ?_ (by simp)
    exact (continuous_subtypeVal.comp
      (hψ.comp (hL.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  -- Since `𝓕 f` vanishes off `A`, the outer transform at `v` is the pairing of `𝓕 f` with `g`.
  have hpair : fourierIntegral ψ ν L.flip (fourierIntegral ψ μ L f) v =
      ∫ ξ, (ContinuousLinearMap.lsmul ℂ ℂ).flip (fourierIntegral ψ μ L f ξ) (g ξ) ∂ν := by
    rw [fourierIntegral]
    congr 1 with ξ
    by_cases hξ : ξ ∈ A
    · simp [g, hξ, Circle.smul_def]
    · have h0 := notMem_support.mp fun h ↦ hξ (support_fourierIntegral_subset ψ μ L hper h)
      simp [h0]
  -- The transform of `g` is `ν.real A` times the indicator of `U - v`, as `A`'s annihilator is `U`.
  have hgT (x : V) : fourierIntegral ψ ν L.flip g x =
      (U : Set V).indicator (fun _ ↦ ν.real A • (1 : ℂ)) (x + v) := by
    rw [congrFun (fourierIntegral_char_smul ψ ν L.flip _ (-v)) x,
      fourierIntegral_indicator_addSubgroup ψ ν L.flip hA, sub_neg_eq_add,
      le_antisymm hdual (U.le_characterAnnihilator_characterAnnihilator_flip ψ L)]
  -- On `U - v`, periodicity gives `f x = f (-v)`.
  have hint (x : V) : (ContinuousLinearMap.lsmul ℂ ℂ).flip (f x)
      (fourierIntegral ψ ν L.flip g x) =
      ((fun x ↦ x + v) ⁻¹' (U : Set V)).indicator (fun _ ↦ ν.real A • f (-v)) x := by
    rw [hgT]
    by_cases hx : x + v ∈ U
    · have hfx : f x = f (-v) := by simpa using hper _ hx (-v)
      simp [hx, hfx]
    · simp [hx]
  rw [hpair, integral_bilin_fourierIntegral_eq_flip _ hψ hL hf hg]
  simp_rw [hint]
  rw [integral_indicator_const _ (hU.preimage (measurable_add_const v)), measureReal_def,
    measure_preimage_add_right, ← measureReal_def, smul_smul, hvol, one_smul]

end Inversion

section DotProduct

variable {ι : Type*} [Fintype ι] [MeasurableSpace R]

/-- **The positive Fourier kernel on `R^ι`.** For the character `ψ⁻¹` and the dot product, the
Fourier transform has kernel `ψ (x · y)`: `f^ (x) = ∫ ψ (x · y) f y dy`. -/
theorem fourierIntegral_inv_dotProductBilin (μ : Measure (ι → R)) (f : (ι → R) → E) (x : ι → R) :
    fourierIntegral ψ⁻¹ μ (dotProductBilin R R) f x = ∫ y, ψ (x ⬝ᵥ y) • f y ∂μ := by
  simp only [fourierIntegral, dotProductBilin_apply_apply, AddChar.inv_apply, neg_neg,
    dotProduct_comm x]

end DotProduct

end VectorFourier

namespace Fourier

variable {R E : Type*} [CommRing R] [MeasurableSpace R] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Fourier transform of a function on the ring `R` is the transform for the multiplication
pairing `LinearMap.mul R R`. This holds by definition. -/
theorem fourierIntegral_eq_vectorFourierIntegral (ψ : AddChar R Circle) (μ : Measure R)
    (f : R → E) :
    fourierIntegral ψ μ f = VectorFourier.fourierIntegral ψ μ (LinearMap.mul R R) f :=
  rfl

/-- **The positive Fourier kernel on `R`.** For the character `ψ⁻¹`, the Fourier transform has
kernel `ψ (x y)`: `f^ (x) = ∫ ψ (x y) f y dy`. -/
theorem fourierIntegral_inv_apply (ψ : AddChar R Circle) (μ : Measure R) (f : R → E) (x : R) :
    fourierIntegral ψ⁻¹ μ f x = ∫ y, ψ (x * y) • f y ∂μ := by
  simp only [fourierIntegral_def, AddChar.inv_apply, neg_neg, mul_comm _ x]

end Fourier

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] [MeasurableSpace A] [MeasurableAdd A]

/-- **The indicator function of a self-dual subring is its own transform.** Let `O` be a measurable
subring of `A`, stable under the involution and self-dual for the additive character `ψ`: `ψ` is
trivial on `O a` exactly when `a ∈ O`. For an invariant measure `μ` on `A`, the transform
`w ↦ ∫ 1_O(v) ψ(star v * w) dμ(v)` is `μ(O)` times the indicator function of `O`. -/
theorem integral_indicator_mul_addChar_star_mul {O : Subring A} (hO : MeasurableSet (O : Set A))
    (hstar : ∀ a ∈ O, star a ∈ O) {ψ : AddChar A Circle}
    (hψ : ∀ a, (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O) (μ : Measure A) [μ.IsAddRightInvariant] (w : A) :
    ∫ v, (((O : Set A).indicator 1 v : ℝ) : ℂ) * ψ (star v * w) ∂μ =
      (O : Set A).indicator (fun _ ↦ (μ.real O : ℂ)) w := by
  have hstar_iff {a : A} : star a ∈ O ↔ a ∈ O := ⟨fun h ↦ star_star a ▸ hstar _ h, hstar a⟩
  -- For the character `ψ ∘ star` the kernel is bilinear in `v` and `star w`.
  let ψ' : AddChar A Circle := ψ.compAddMonoidHom (starAddEquiv : A ≃+ A).toAddMonoidHom
  have hψ' (a : A) : ψ' a = ψ (star a) := rfl
  have hann : O.toAddSubgroup.characterAnnihilator ψ' (LinearMap.mul A A) = O.toAddSubgroup := by
    ext a
    rw [AddSubgroup.mem_characterAnnihilator, Subring.mem_toAddSubgroup, ← hstar_iff, ← hψ]
    refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
    · simpa [hψ', mul_comm] using h (star r) (hstar r hr)
    · simpa [hψ', mul_comm] using h (star r) (hstar r hr)
  have h := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup ψ' μ (LinearMap.mul A A)
    (U := O.toAddSubgroup) hO (1 : ℂ)) (-star w)
  rw [hann] at h
  refine .trans (integral_congr_ae (.of_forall fun v ↦ ?_)) (h.trans ?_)
  · by_cases hv : v ∈ O <;> simp [hψ', hv, Circle.smul_def, mul_comm]
  · by_cases hw : w ∈ O <;> simp [hstar_iff, hw]

/-- The transform of the indicator function of a self-dual subring `O` with `μ(O) = 1` has
`L¹` norm one. -/
theorem lintegral_enorm_integral_indicator_mul_addChar_star_mul {O : Subring A}
    (hO : MeasurableSet (O : Set A)) (hstar : ∀ a ∈ O, star a ∈ O) {ψ : AddChar A Circle}
    (hψ : ∀ a, (∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O) (μ : Measure A) [μ.IsAddRightInvariant]
    (hμ : μ O = 1) :
    ∫⁻ w, ‖∫ v, (((O : Set A).indicator 1 v : ℝ) : ℂ) * ψ (star v * w) ∂μ‖ₑ ∂μ = 1 := by
  simp_rw [integral_indicator_mul_addChar_star_mul hO hstar hψ μ,
    eNorm_indicator_eq_indicator_eNorm]
  rw [lintegral_indicator_const hO]
  simp [Measure.real, hμ]

end TauCeti
