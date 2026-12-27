/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Levi
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.SiegelParabolic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Slice
import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic

/-!
# Invariance of theta values under rational points of a split space

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`. A rational
Heisenberg translation by `y` shifts the theta values of the rational slices by `kᴴ J y`.

When `E` contains primitive fourth and seventh roots of unity, rational points act on the
rational slices by substitution. A rational Levi element `m(a, γ₀)` sends `f[ξ]` to
`ω₀(γ₀)(f[a* ξ])`, and a rational unipotent element `n(0, b)` fixes `f[ξ]` for rational `ξ`.

When `V` is split (the core is the standard space on the empty index type), every bounded form
`θ` on `𝒮(V)` invariant under the rational vectors is the sum `θ(f) = ∑_{ξ ∈ E^p} θ₀(f[ξ])` of its
rational slices. Rational elements `n(0, b) m(a, 1)` of the Siegel parabolic subgroup of `D`
permute these terms, so they fix `θ`; as the two opposite Siegel parabolics generate the rational
unitary group, `θ(ω(γ) f) = θ(f)` for every rational point `γ`.

## Main results

* `TauCeti.IsotropicSplitting.apply_slice_rationalVectors_dataHeisenbergRep`:
  `θ₀((ϱ(y) f)[ξ]) = θ₀(f[ξ + kᴴ J y])` for rational `ξ` and `y`.
* `TauCeti.IsotropicSplitting.slice_rationalVectors_dataWeilRep_rationalEmbedding_levi`:
  `(ω(m(a, γ₀)) f)[ξ] = ω₀(γ₀)(f[a* ξ])` for rational `a`, `γ₀` and `ξ`.
* `TauCeti.IsotropicSplitting.slice_rationalVectors_dataWeilRep_rationalEmbedding_unipotent_zero`:
  `(ω(n(0, b)) f)[ξ] = f[ξ]` for rational `b` and `ξ`.
* `TauCeti.IsotropicSplitting.apply_dataWeilRep_rationalEmbedding`: for a split space, every
  rational point fixes `θ`.

## References

Ported from `New.Space.thetaStabilizer`, `New.Space.theta_omega_ratEmbed_of_mul_k` and
`New.Space.theta_omega_ratEmbed_of_splitting` in `src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the slices of `ω(γ) f` along `D` are
compared with those of `f` along the moved splitting `γ D`; here the terms of the slice sum along
`D` are compared directly, through the Levi and unipotent formulas.

The rational Heisenberg translation law extends the invariance for matrix slices in
`New.Space.Splitting.theta_homSlice_rho_ratMap` of `src/Lib/Weil/DualPair/ThetaIntegrals.lean`
in the same repository to arbitrary splittings and arbitrary shifts.
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

open ReproducingModel WeilData GlobalNumberFields

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

section Slices

variable (D : IsotropicSplitting V.gram V₀.gram p)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

variable (θ₀) in
omit [μ.IsAddRightInvariant] in
include hθ in
/-- A rational Heisenberg translation by `y` shifts the theta values of the rational slices by
`kᴴ J y`. Here `θ` is lattice-invariant, and the measure `μ` and bounded core form `θ₀` are
arbitrary. -/
theorem apply_slice_rationalVectors_dataHeisenbergRep (ξ : p → E) (y : n → E)
    (f : W.spaceOfData s) :
    θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ)
      (W.dataHeisenbergRep s (V.rationalVectors y) f)) =
      θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors
        (ξ + D.lCoord *ᵥ y)) f) := by
  -- Only the l-coordinate contributes to the shift. The remaining translation fixes θ₀ ∘ ev_D.
  let z := D.k *ᵥ (D.kCoord *ᵥ y) + D.ι *ᵥ (D.ιCoord *ᵥ y)
  have hz : V.rationalVectors z =
      D.kVec ((FramedHermitianSpace.standard E p).rationalVectors (D.kCoord *ᵥ y)) +
        D.coreVec (V₀.rationalVectors (D.ιCoord *ᵥ y)) := by
    rw [kVec_rationalVectors, coreVec_rationalVectors, ← map_add]
  have hadd : D.l *ᵥ ξ + y = z + D.l *ᵥ (ξ + D.lCoord *ᵥ y) := by
    rw [mulVec_add, add_left_comm z, show z + D.l *ᵥ (D.lCoord *ᵥ y) = y from
      D.k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_add_l_mulVec_lCoord_mulVec y]
  have hβ := (W.isSelfDualLattice_rationalVectors V).apply_eq_one
  simp only [slice_apply, lVec_rationalVectors]
  rw [← HeisenbergDatum.Representation.apply_add_of_apply_eq_one _ (hβ _ _), ← map_add,
    hadd, map_add V.rationalVectors]
  rw [HeisenbergDatum.Representation.apply_add_of_apply_eq_one _ (hβ _ _), hz,
    D.apply_zeroTerm_dataHeisenbergRep_kVec_add_coreVec W μ θ₀ hθ]

include hθ h₄ h₇ hθ₀ in
/-- **Rational Levi elements act on the slices by substitution**: for `a ∈ GL_p(E)`, a rational
point `γ₀` of `V₀` and `ξ ∈ E^p`, `(ω(m(a, γ₀)) f)[ξ] = ω₀(γ₀)(f[a* ξ])`. Here `θ` is invariant
under the rational vectors of `V`, `θ₀` is a theta functional of `V₀` for a finite right-invariant
measure on the core quotient, `μ` is a right-invariant measure on `𝔸^p / E^p` and `E` contains
primitive fourth and seventh roots of unity. -/
theorem slice_rationalVectors_dataWeilRep_rationalEmbedding_levi (a : GL p E)
    (γ₀ : unitaryGroupOf V₀.gram) (ξ : p → E) (f : W.spaceOfData s) :
    D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ)
        (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding (D.levi (a, γ₀))) f) =
      W.dataWeilRep s₀ h₄ h₇ (V₀.rationalEmbedding γ₀) (D.slice W μ θ θ₀
        ((FramedHermitianSpace.standard E p).rationalVectors ((a : Matrix p p E)ᴴ *ᵥ ξ)) f) := by
  rw [← D.adelicLevi_eq_rationalEmbedding, D.slice_dataWeilRep_adelicLevi W μ hθ h₄ h₇ hθ₀,
    GeneralLinearGroup.map_det, GeneralLinearGroup.map_det,
    NumberField.IdeleClassGroup.coe_ofInfiniteIdele_map_mul_coe_ofFiniteIdele_map (𝓞 E),
    map_one, Units.val_one, inv_one, one_smul,
    ← FramedHermitianSpace.adelicMulVec_map_rationalVectors_standard]
  simp only [GeneralLinearGroup.val_map_apply,
    conjTranspose_map _ fun x ↦ algebraMap_star_comm x]

include hθ h₄ h₇ hθ₀ in
/-- **Rational unipotent elements fix the rational slices**: for `b ∈ M_p(E)` and `ξ ∈ E^p`,
`(ω(n(0, b)) f)[ξ] = f[ξ]`. Here `j` is a unit of `E` with `conj j = −j`, `θ` is invariant under
the rational vectors of `V`, `θ₀` is a theta functional of `V₀` for a finite right-invariant measure
on the core quotient, `μ` is a right-invariant measure on `𝔸^p / E^p` and `E` contains primitive
fourth and seventh roots of unity. -/
theorem slice_rationalVectors_dataWeilRep_rationalEmbedding_unipotent_zero {j : Eˣ}
    (hj : star (j : E) = -j) (b : Matrix p p E) (ξ : p → E) (f : W.spaceOfData s) :
    D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ)
        (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding (D.unipotent hj 0 b)) f) =
      D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ) f := by
  -- `n(0, b) = n(0, j Z)` for the skew-hermitian `Z = (2 j)⁻¹ (b + bᴴ)`.
  set Z : Matrix p p E := ((2 : E) * j)⁻¹ • (b + bᴴ) with hZ_def
  have hZ : Zᴴ = -Z := by
    -- `Zᴴ = (conj (2 j))⁻¹ (bᴴ + b) = (−2 j)⁻¹ (b + bᴴ)`, as `conj j = −j`.
    rw [hZ_def, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, star_inv₀,
      star_mul', hj, star_ofNat]
    module
  have hb : D.unipotent hj 0 b = D.unipotent hj 0 ((j : E) • Z) := by
    refine (D.unipotent_eq_unipotent_iff hj).2 ⟨rfl, ?_⟩
    -- `j Z + (j Z)ᴴ = 2 j Z = b + bᴴ`.
    rw [conjTranspose_smul, hZ, hj, neg_smul_neg, hZ_def]
    match_scalars <;> field_simp [j.ne_zero] <;> norm_num
  -- The images of `Z` in `M_p(E_∞)` and `M_p(𝔸_f)` are skew-hermitian.
  obtain ⟨hZ₁, hZ₂⟩ : (Z.map (algebraMap E (InfiniteAdeleRing E)))ᴴ = -Z.map (algebraMap E _) ∧
      (Z.map (algebraMap E 𝔸ᶠ[E]))ᴴ = -Z.map (algebraMap E _) := by
    constructor <;>
      rw [← conjTranspose_map _ fun x ↦ algebraMap_star_comm x, hZ, Matrix.map_neg _ (map_neg _)]
  -- In adelic terms `n(0, b) = n(0, j Z)`, which multiplies `f[ξ]` by `β_1(ξ, Z ξ) = ψ(r) = 1`
  -- for a rational `r`.
  have hn : V.rationalEmbedding (D.unipotent hj 0 ((j : E) • Z)) = D.adelicUnipotent hj 0
      (algebraMap E (InfiniteAdeleRing E) j • Z.map (algebraMap E _),
        algebraMap E 𝔸ᶠ[E] j • Z.map (algebraMap E _)) := by
    rw [← D.adelicUnipotent_eq_rationalEmbedding]
    simp [Matrix.map_smul', Prod.mk_zero_zero]
  rw [hb, hn, D.slice_dataWeilRep_adelicUnipotent_zero W μ hθ h₄ h₇ hθ₀ hj
      (Z := (Z.map _, Z.map _)) hZ₁ hZ₂,
    FramedHermitianSpace.adelicMulVec_map_rationalVectors_standard,
    FramedHermitianSpace.adelicHeisenbergDatum_rationalVectors,
    FramedHermitianSpace.frameCoords_rationalVectors]
  simp only [Function.comp_apply, ← map_mul, ← map_sum, adeleAddChar_algebraMap, Circle.coe_one,
    one_smul]

end Slices

section Split

variable {θ : W.spaceOfData s →L[ℂ] ℂ} (hθ : IsLatticeInvariant V.rationalVectors θ)
  (D : IsotropicSplitting V.gram (FramedHermitianSpace.standard E Empty).gram p)

include hθ h₄ h₇ in
/-- If `V` is split by `D` over the empty core, every rational point `γ` of the Siegel parabolic
subgroup of `D` fixes every bounded form `θ` on `𝒮(V)` invariant under the rational vectors. -/
private theorem apply_dataWeilRep_rationalEmbedding_of_mem_parabolic {γ : unitaryGroupOf V.gram}
    (hγ : γ ∈ D.parabolic) (f : W.spaceOfData s) :
    θ (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding γ) f) = θ f := by
  -- The slices along `D`, for the Haar probability and a theta functional `θ₀` of the core.
  let μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  obtain ⟨ν₀, θ₀, _, _, hθ₀⟩ :=
    W.exists_isProbabilityMeasure_isThetaFunctional (FramedHermitianSpace.standard E Empty)
  -- `γ = n(0, b) m(a, γ₀)`, the core having no coordinates.
  have hj : star ((Units.mk0 W.j W.j_ne_zero : Eˣ) : E) = -(Units.mk0 W.j W.j_ne_zero : Eˣ) :=
    W.star_j
  obtain ⟨c, b, x, rfl⟩ := (D.mem_parabolic_iff_exists_unipotent_mul_levi hj).1 hγ
  obtain rfl : c = 0 := Subsingleton.elim _ _
  -- The term of `ξ` in the slice sum of `ω(γ) f` is the term of `a* ξ` in that of `f`.
  have h_term (ξ : p → E) : θ₀ (D.slice W μ θ θ₀
      ((FramedHermitianSpace.standard E p).rationalVectors ξ)
        (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding (D.unipotent hj 0 b * D.levi x)) f)) =
      θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors
        ((x.1 : Matrix p p E)ᴴ *ᵥ ξ)) f) := by
    rw [map_mul, map_mul, mul_apply_eq_comp,
      D.slice_rationalVectors_dataWeilRep_rationalEmbedding_unipotent_zero W h₄ h₇ μ hθ hθ₀ hj,
      D.slice_rationalVectors_dataWeilRep_rationalEmbedding_levi W h₄ h₇ μ hθ hθ₀,
      Subsingleton.elim ((FramedHermitianSpace.standard E Empty).rationalEmbedding x.2) 1]
    simp
  -- `ξ ↦ a* ξ` is a bijection of `E^p`.
  let e := (x.1 : Matrix p p E)ᴴ.toLinearEquiv' inferInstance
  refine (D.hasSum_apply_slice_rationalVectors W μ hθ h₄ h₇ hθ₀ _).unique ?_
  simp_rw [h_term]
  exact (e.toEquiv.hasSum_iff (f := fun ξ ↦ θ₀ (D.slice W μ θ θ₀
    ((FramedHermitianSpace.standard E p).rationalVectors ξ) f))).2
      (D.hasSum_apply_slice_rationalVectors W μ hθ h₄ h₇ hθ₀ f)

include hθ h₄ h₇ D in
/-- **Rational invariance for a split space**: if `V` is split by `D` over the empty core, every
rational point `γ` fixes every bounded form `θ` on `𝒮(V)` invariant under the rational vectors:
`θ(ω(γ) f) = θ(f)`. Here `E` contains primitive fourth and seventh roots of unity. -/
theorem apply_dataWeilRep_rationalEmbedding (γ : unitaryGroupOf V.gram) (f : W.spaceOfData s) :
    θ (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding γ) f) = θ f := by
  -- The rational points fixing `θ` form a subgroup, which contains both Siegel parabolics.
  let H : Subgroup (unitaryGroupOf V.gram) :=
    { carrier := {γ | ∀ f, θ (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding γ) f) = θ f}
      mul_mem' := fun {γ δ} hγ hδ f ↦ by
        rw [map_mul, map_mul, mul_apply_eq_comp, hγ, hδ]
      one_mem' := fun f ↦ by simp
      -- `θ(ω(γ⁻¹) f) = θ(ω(γ) ω(γ⁻¹) f) = θ(f)`.
      inv_mem' := fun {γ} hγ f ↦ by
        rw [← hγ, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_inv_cancel]
        simp }
  have hle (D' : IsotropicSplitting V.gram (FramedHermitianSpace.standard E Empty).gram p) :
      D'.parabolic ≤ H :=
    fun δ hδ ↦ D'.apply_dataWeilRep_rationalEmbedding_of_mem_parabolic W h₄ h₇ hθ hδ
  have hj : star ((Units.mk0 W.j W.j_ne_zero : Eˣ) : E) = -(Units.mk0 W.j W.j_ne_zero : Eˣ) :=
    W.star_j
  exact sup_le (hle D) (hle D.swap)
    ((D.parabolic_sup_swap_parabolic_eq_top hj).ge (Subgroup.mem_top γ)) f

end Split

end IsotropicSplitting

end TauCeti
