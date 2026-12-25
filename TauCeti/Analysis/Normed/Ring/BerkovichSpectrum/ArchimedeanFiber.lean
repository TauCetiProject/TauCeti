/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Analytification
public import TauCeti.Topology.Algebra.PointTopology.Basic

import TauCeti.Analysis.AbsoluteValue.Complex
import TauCeti.Analysis.Normed.Field.Archimedean

/-!
# The archimedean fibre of an affine Berkovich analytification over `ℤ`

Let `A` be a commutative ring, viewed as a `ℤ`-algebra, so that `Spec A` is a scheme over `ℤ`. Its
complex points are the ring homomorphisms `A →ₐ[ℤ] ℂ`, with the point topology
`TauCeti.PointTopology.topology` of pointwise convergence. Each complex point `φ` gives the
point `a ↦ ‖φ a‖` of the analytification `(Spec A / ℤ)^an`
(`TauCeti.AffineAnalytification.ofComplexPoint`), which lies over the usual absolute value
`|·|_∞` of `ℤ`, the point `TauCeti.Spectrum.normPoint` of `M(ℤ)`. This file shows that
these are all the points over `|·|_∞`, and that two complex points give the same point exactly when
they are equal or complex conjugate. So the fibre of `(Spec A / ℤ)^an` over the archimedean point is
`Spec A (ℂ)` modulo complex conjugation, as a topological space:

* `TauCeti.AffineAnalytification.toSpectrum_ofComplexPoint`: `a ↦ ‖φ a‖` lies over `|·|_∞`.
* `TauCeti.AffineAnalytification.exists_ofComplexPoint_eq`: every point over `|·|_∞` is of this
  form. Its completed residue field is a complete normed field in which `‖2‖ = 2`, hence `ℝ` or `ℂ`
  with the usual absolute value by Ostrowski's theorem
  (`NormedField.exists_ringEquiv_real_or_complex_norm_eq_rpow`), and the complex point is the
  residue map followed by an isometric embedding into `ℂ`.
* `TauCeti.AffineAnalytification.ofComplexPoint_eq_ofComplexPoint_iff`: `φ` and `ψ` give the same
  point exactly when `ψ = φ` or `ψ = conj ∘ φ`, by `RingHom.forall_norm_apply_eq_iff`.
* `TauCeti.AffineAnalytification.isProperMap_ofComplexPoint`: the map from complex points to the
  analytification is proper, with no finiteness hypothesis on `A`. Along an ultrafilter whose image
  converges, every `φ a` stays in a bounded disc, so the ultrafilter converges in `A → ℂ`, and its
  limit is again a complex point.
* `TauCeti.AffineAnalytification.archimedeanFiberHomeomorph`: the resulting homeomorphism from the
  quotient of the complex points by complex conjugation (`TauCeti.AffineAnalytification.conjSetoid`)
  onto the fibre of the structure map `TauCeti.AffineAnalytification.toSpectrum` over `|·|_∞`.

The other points `|·|_∞ ^ t`, `0 < t < 1`, of the archimedean branch of `M(ℤ)` are not treated here.

## References

* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.5.
* X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*, §3.1.
-/

public section

open Set Filter Topology
open scoped TauCeti.PointTopology

namespace TauCeti.AffineAnalytification

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The point `a ↦ ‖φ a‖` of the analytification `(Spec A / ℤ)^an` given by a complex point
`φ : A →ₐ[ℤ] ℂ` of `Spec A`. It lies over the usual absolute value of `ℤ`
(`TauCeti.AffineAnalytification.toSpectrum_ofComplexPoint`). -/
noncomputable def ofComplexPoint (φ : A →ₐ[ℤ] ℂ) : AffineAnalytification ℤ A where
  toMulRingSeminorm := (Spectrum.normPoint : Spectrum ℂ).toMulRingSeminorm.comp φ.toRingHom
  apply_algebraMap_le' c := by simp [Int.norm_eq_abs]

@[simp]
theorem ofComplexPoint_apply (φ : A →ₐ[ℤ] ℂ) (a : A) : ofComplexPoint φ a = ‖φ a‖ := by
  simp [ofComplexPoint]

/-- The point `a ↦ ‖φ a‖` lies over the usual absolute value `|·|_∞` of `ℤ`. -/
@[simp]
theorem toSpectrum_ofComplexPoint (φ : A →ₐ[ℤ] ℂ) :
    toSpectrum (ofComplexPoint φ) = Spectrum.normPoint :=
  Spectrum.eq_normPoint_iff.2 fun c ↦ by simp [Int.norm_eq_abs]

/-- `TauCeti.AffineAnalytification.ofComplexPoint` is natural: composing with a ring homomorphism
`f : A →ₐ[ℤ] B` on complex points corresponds to `TauCeti.AffineAnalytification.comap f`. -/
@[simp]
theorem comap_ofComplexPoint (f : A →ₐ[ℤ] B) (φ : B →ₐ[ℤ] ℂ) :
    comap f (ofComplexPoint φ) = ofComplexPoint (φ.comp f) :=
  ext fun a ↦ by simp

/-- The map from complex points to the analytification is continuous for the point topology. -/
@[fun_prop, continuity]
theorem continuous_ofComplexPoint : Continuous (ofComplexPoint (A := A)) :=
  continuous_iff.2 fun a ↦ by simpa using (PointTopology.continuous_eval a).norm

/-- A complex point and its complex conjugate give the same point of the analytification. -/
@[simp]
theorem ofComplexPoint_conj (φ : A →ₐ[ℤ] ℂ) :
    ofComplexPoint ((Complex.conjAe.toAlgHom.restrictScalars ℤ).comp φ) = ofComplexPoint φ :=
  ext fun a ↦ by simp

/-- Two complex points give the same point of the analytification exactly when they are equal or
complex conjugate. -/
theorem ofComplexPoint_eq_ofComplexPoint_iff {φ ψ : A →ₐ[ℤ] ℂ} :
    ofComplexPoint φ = ofComplexPoint ψ ↔
      ψ = φ ∨ ψ = (Complex.conjAe.toAlgHom.restrictScalars ℤ).comp φ := by
  have hconj : ((Complex.conjAe.toAlgHom.restrictScalars ℤ).comp φ : A →+* ℂ) =
      (starRingEnd ℂ).comp (φ : A →+* ℂ) :=
    RingHom.ext fun a ↦ by simp
  rw [← AlgHom.toRingHom_injective.eq_iff, ← AlgHom.toRingHom_injective.eq_iff, hconj,
    ← RingHom.forall_norm_apply_eq_iff, DFunLike.ext_iff]
  simp

/-- **Points over the archimedean point.** Every point of `(Spec A / ℤ)^an` over the usual absolute
value of `ℤ` is `a ↦ ‖φ a‖` for a complex point `φ` of `Spec A`. -/
theorem exists_ofComplexPoint_eq {x : AffineAnalytification ℤ A}
    (hx : toSpectrum x = Spectrum.normPoint) : ∃ φ : A →ₐ[ℤ] ℂ, ofComplexPoint φ = x := by
  set p := x.toMulRingSeminorm
  -- The completed residue field `ℋ(x)` is a complete normed field with `‖2‖ = 2`.
  have h2 : ‖(2 : p.ResidueField)‖ = 2 := by
    have h := congrArg (fun y : Spectrum ℤ ↦ y 2) hx
    simp only [toSpectrum_apply, Spectrum.normPoint_apply, map_ofNat] at h
    rw [← map_ofNat p.residueMap 2, MulRingSeminorm.norm_residueMap, coe_toMulRingSeminorm, h]
    norm_num [Int.norm_eq_abs]
  -- By Ostrowski's theorem it embeds isometrically in `ℂ`.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : p.ResidueField →+* ℂ, ∀ z, ‖ψ z‖ = ‖z‖ := by
    have hα : Real.logb 2 ‖(2 : p.ResidueField)‖ = 1 := by
      rw [h2, Real.logb_self_eq_one one_lt_two]
    rcases NormedField.exists_ringEquiv_real_or_complex_norm_eq_rpow (h2 ▸ one_lt_two) with
      ⟨e, he⟩ | ⟨e, he⟩
    · exact ⟨Complex.ofRealHom.comp e.toRingHom, fun z ↦ by simp [he z, hα]⟩
    · exact ⟨e.toRingHom, fun z ↦ by simp [he z, hα]⟩
  exact ⟨(ψ.comp p.residueMap).toIntAlgHom, ext fun a ↦ by simp [hψ, p]⟩

/-- The image of the complex points in `(Spec A / ℤ)^an` is the fibre of the structure map over the
usual absolute value of `ℤ`. -/
theorem range_ofComplexPoint :
    range (ofComplexPoint (A := A)) = toSpectrum ⁻¹' {Spectrum.normPoint} := by
  ext x
  exact ⟨by rintro ⟨φ, rfl⟩; exact toSpectrum_ofComplexPoint φ, exists_ofComplexPoint_eq⟩

/-- The map from complex points to `(Spec A / ℤ)^an` is proper, so in particular closed. -/
theorem isProperMap_ofComplexPoint : IsProperMap (ofComplexPoint (A := A)) := by
  refine isProperMap_iff_ultrafilter.2 ⟨continuous_ofComplexPoint, fun 𝒰 y h ↦ ?_⟩
  -- Along `𝒰` each `φ a` eventually lies in a closed disc, so it converges.
  have hc (a : A) : ∃ z : ℂ, Tendsto (fun φ : A →ₐ[ℤ] ℂ ↦ φ a) 𝒰 (𝓝 z) := by
    have hy : Tendsto (fun φ : A →ₐ[ℤ] ℂ ↦ ofComplexPoint φ a) 𝒰 (𝓝 (y a)) :=
      ((continuous_eval a).tendsto y).comp h
    have hb : ∀ᶠ φ : A →ₐ[ℤ] ℂ in 𝒰, φ a ∈ Metric.closedBall (0 : ℂ) (y a + 1) := by
      filter_upwards [hy.eventually (gt_mem_nhds (lt_add_one (y a)))] with φ hφ
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (ofComplexPoint_apply φ a ▸ hφ).le
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) (y a + 1)).ultrafilter_le_nhds
      (𝒰.map fun φ : A →ₐ[ℤ] ℂ ↦ φ a) (le_principal_iff.2 (Ultrafilter.mem_map.2 hb))
    exact ⟨z, hz⟩
  choose z hz using hc
  -- The pointwise limit `z` is again a complex point, since the points are closed in `A → ℂ`.
  obtain ⟨φ, rfl⟩ : z ∈ range fun φ : A →ₐ[ℤ] ℂ ↦ (φ : A → ℂ) :=
    (PointTopology.isClosedEmbedding_eval_generators (k := ℤ) (R := ℂ) (a := id)
      (by simp)).isClosed_range.mem_of_tendsto (tendsto_pi_nhds.2 hz)
      (Eventually.of_forall fun φ ↦ ⟨φ, rfl⟩)
  have hU : (𝒰 : Filter (A →ₐ[ℤ] ℂ)) ≤ 𝓝 φ := by
    rw [← tendsto_id', PointTopology.isEmbedding_coeFn.tendsto_nhds_iff]
    exact tendsto_pi_nhds.2 hz
  exact ⟨φ, tendsto_nhds_unique ((continuous_ofComplexPoint.tendsto φ).mono_left hU) h, hU⟩

/-- The equivalence relation on the complex points of `Spec A` identifying a point `φ` with its
complex conjugate `conj ∘ φ`. -/
def conjSetoid (A : Type*) [CommRing A] : Setoid (A →ₐ[ℤ] ℂ) where
  r φ ψ := ψ = φ ∨ ψ = (Complex.conjAe.toAlgHom.restrictScalars ℤ).comp φ
  iseqv := by
    have h (φ ψ : A →ₐ[ℤ] ℂ) := (ofComplexPoint_eq_ofComplexPoint_iff (φ := φ) (ψ := ψ)).symm
    exact ⟨fun φ ↦ (h φ φ).2 rfl, fun hφψ ↦ (h _ _).2 ((h _ _).1 hφψ).symm,
      fun hφψ hψχ ↦ (h _ _).2 (((h _ _).1 hφψ).trans ((h _ _).1 hψχ))⟩

/-- Two complex points are related by `TauCeti.AffineAnalytification.conjSetoid` exactly when they
are equal or complex conjugate. -/
theorem conjSetoid_r_iff {φ ψ : A →ₐ[ℤ] ℂ} :
    (conjSetoid A).r φ ψ ↔ ψ = φ ∨ ψ = (Complex.conjAe.toAlgHom.restrictScalars ℤ).comp φ :=
  Iff.rfl

/-- The map from the complex points modulo conjugation to the fibre over `|·|_∞`. -/
private noncomputable def archimedeanFiberMap : Quotient (conjSetoid A) →
    {x : AffineAnalytification ℤ A // toSpectrum x = Spectrum.normPoint} :=
  Quotient.lift (fun φ ↦ ⟨ofComplexPoint φ, toSpectrum_ofComplexPoint φ⟩) fun _ _ hφψ ↦
    Subtype.ext (ofComplexPoint_eq_ofComplexPoint_iff.2 hφψ)

private theorem isHomeomorph_archimedeanFiberMap : IsHomeomorph (archimedeanFiberMap (A := A)) := by
  let g : (A →ₐ[ℤ] ℂ) → {x : AffineAnalytification ℤ A // toSpectrum x = Spectrum.normPoint} :=
    fun φ ↦ ⟨ofComplexPoint φ, toSpectrum_ofComplexPoint φ⟩
  -- The corestriction `g` of the proper map `ofComplexPoint` to the fibre is a quotient map.
  have hg : IsQuotientMap g :=
    (isProperMap_ofComplexPoint.isClosedMap.codRestrict
      (s := {x | toSpectrum x = Spectrum.normPoint}) toSpectrum_ofComplexPoint).isQuotientMap
      (continuous_ofComplexPoint.subtype_mk _)
      (fun x ↦ (exists_ofComplexPoint_eq x.property).imp fun _ h ↦ Subtype.ext h)
  refine isHomeomorph_iff_isQuotientMap_injective.2
    ⟨IsQuotientMap.of_comp_isQuotientMap isQuotientMap_quotient_mk' hg, ?_⟩
  rintro ⟨φ⟩ ⟨ψ⟩ h
  exact Quotient.sound (ofComplexPoint_eq_ofComplexPoint_iff.1 (congrArg Subtype.val h))

/-- **The archimedean fibre.** The fibre of the structure map `(Spec A / ℤ)^an → M(ℤ)` over the
usual absolute value `|·|_∞` of `ℤ` is homeomorphic to the complex points of `Spec A` modulo complex
conjugation, the class of `φ` going to `a ↦ ‖φ a‖`. -/
noncomputable def archimedeanFiberHomeomorph :
    Quotient (conjSetoid A) ≃ₜ
      {x : AffineAnalytification ℤ A // toSpectrum x = Spectrum.normPoint} :=
  isHomeomorph_archimedeanFiberMap.homeomorph

/-- `TauCeti.AffineAnalytification.archimedeanFiberHomeomorph` sends the class of a complex point
`φ` to `a ↦ ‖φ a‖`. -/
@[simp]
theorem coe_archimedeanFiberHomeomorph_mk (φ : A →ₐ[ℤ] ℂ) :
    (archimedeanFiberHomeomorph (Quotient.mk _ φ) : AffineAnalytification ℤ A) =
      ofComplexPoint φ := by
  simp [archimedeanFiberHomeomorph, archimedeanFiberMap]

/-- The inverse of `TauCeti.AffineAnalytification.archimedeanFiberHomeomorph` sends `a ↦ ‖φ a‖`
to the class of `φ`. -/
@[simp]
theorem archimedeanFiberHomeomorph_symm_apply (φ : A →ₐ[ℤ] ℂ) :
    archimedeanFiberHomeomorph.symm ⟨ofComplexPoint φ, toSpectrum_ofComplexPoint φ⟩ =
      Quotient.mk (conjSetoid A) φ :=
  archimedeanFiberHomeomorph.symm_apply_eq.2 <|
    Subtype.ext (coe_archimedeanFiberHomeomorph_mk φ).symm

end TauCeti.AffineAnalytification
