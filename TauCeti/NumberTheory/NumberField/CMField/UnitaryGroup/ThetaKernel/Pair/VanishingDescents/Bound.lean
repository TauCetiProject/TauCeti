/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom.Basic
import TauCeti.Analysis.HeisenbergModel.IsotropicMean
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RankOneMap
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ConstantTerm.ZeroTerm
public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.ShortPair
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.WittOrbit

/-!
# Theta minus its zero term along hyperbolic planes is bounded

Let `D` be an isotropic splitting of a framed hermitian space `V` of signs `s` over `V₀` along
`p`, with isotropic frame `k`, and let `T` be a framed hermitian space of signs `s′`. The splitting
induces a splitting of `Hom(V, T)` over `Hom(V₀, T)` (`TauCeti.IsotropicSplitting.homSource`),
with zero term `ev` for a probability measure `μ`. For a lattice-invariant functional `θ` on
`Hom(V, T)` and a theta functional `θ₀` on `Hom(V₀, T)`, this file bounds `θ - θ₀ ∘ ev`.

The difference `θ - θ₀ ∘ ev` is controlled by the differences `θ(f) - θ(ϱ(x⁻¹ k b) f)`
(`TauCeti.IsotropicSplitting.norm_sub_apply_zeroTerm_le`), so it grows at most like a power of the
height of `g` on the theta kernel. It is invariant under the rational rank-one maps
`z ⟨k_j, ·⟩_V` and has mean zero along them, so it is a short pair with respect to that span. When
`D` splits a single plane off `V`, the Witt theorem and a short isotropic vector put the column of
`k` in the lattice of `V · γ g`, with length `ht_V(g)⁻¹`, for a rational `γ`; then the decay of the
theta kernel of a short pair (`TauCeti.WeilData.exists_norm_apply_pairWeilRep_mul_pow_le`) turns
the growth into a bound that does not depend on `g`.

This is the second step of the vanishing of descents from `V₀` to `V₀` plus hyperbolic planes,
item 5.2 (a) of the roadmap: the descent of a bounded function to `V₀` plus one plane is bounded.

## Main results

* `TauCeti.IsotropicSplitting.norm_sub_apply_zeroTerm_le`: theta minus its zero term is bounded by
  the differences along `k`.
* `TauCeti.IsotropicSplitting.quotientMean_sub_zeroTerm_eq_zero`: theta minus its zero term has
  mean zero along the rank-one maps of `k`.
* `TauCeti.IsotropicSplitting.exists_norm_sub_zeroTerm_pairWeilRep_le`: polynomial growth of theta
  minus its zero term on the theta kernel.
* `TauCeti.IsotropicSplitting.exists_k_col_mem_lattice_rationalEmbedding_mul`: the isotropic vector
  of a plane is short at a rational translate.
* `TauCeti.IsotropicSplitting.exists_norm_sub_zeroTerm_pairWeilRep_schrodingerOp_le`: along one
  plane, theta minus its zero term is bounded after a rational translation.

## References

Adapted from `New.SiegelWeil.norm_theta_sub_zeroTerm_le`,
`New.SiegelWeil.theta_sub_zeroTerm_rho_ratMap`, `New.SiegelWeil.exists_col_k_mem_latticeBall`,
`New.SiegelWeil.subspaceMean_theta_sub_zeroTerm_eq_zero` and
`New.SiegelWeil.exists_norm_theta_sub_zeroTerm_le` in
`src/New/OneLift/FalseLifts/HyperbolicPlaneStep.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range)) [IsProbabilityMeasure μ]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **Theta minus its zero term is bounded by the differences along `k`**: for a probability
measure `μ`, if `‖θ(f) - θ(ϱ(x⁻¹ k b) f)‖ ≤ B` for every `b ∈ 𝔸^p`, then
`‖θ(f) - θ₀(ev_D f)‖ ≤ B`. -/
theorem norm_sub_apply_zeroTerm_le (f : W.spaceOfData s) {B : ℝ}
    (hB : ∀ b, ‖θ f - θ (W.dataHeisenbergRep s (D.kVec b) f)‖ ≤ B) :
    ‖θ f - θ₀ (D.zeroTerm W μ θ θ₀ f)‖ ≤ B := by
  have h := D.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀ f 0
  simp only [HeisenbergDatum.Representation.zero_apply, map_zero] at h
  have h_mean : D.kMean W μ hθ f = (W.dataHeisenbergRep s).isotropicMean μ
      (D.adelicHeisenbergDatum_kVec_kVec _ _) (D.apply_dataHeisenbergRep_kVec_of_mem W hθ) f := by
    rw [kMean_apply, HeisenbergDatum.Representation.isotropicMean_apply]
  rw [h, h_mean, ← _root_.sub_apply]
  exact (W.dataHeisenbergRep s).norm_sub_isotropicMean_apply_le μ
    (D.adelicHeisenbergDatum_kVec_kVec _ _) (D.apply_dataHeisenbergRep_kVec_of_mem W hθ) f hB

end IsotropicSplitting

namespace IsotropicSplitting

open ReproducingModel WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')

/-- **Rational `k`-vectors of `Hom(V, T)`**: the rational vector of `Hom(V, T)` of the rational map
`z lCoord = z k* J`, for `z ∈ M_{n′ × p}(E)`, is the vector `x⁻¹ k (J_T z)` of the induced
splitting at the rational vector `J_T z` of `E^{n′ × p}`. -/
theorem rationalVectors_hom_mul_lCoord (z : Matrix n' p E) :
    (V.hom T).rationalVectors (vec (z * D.lCoord)ᵀ) =
      (D.homSource T).kVec ((FramedHermitianSpace.standard E (n' × p)).rationalVectors
        (vec (T.gram * z)ᵀ)) := by
  have h_arg : (FramedHermitianSpace.standard E (n' × p)).rationalVectors (vec (T.gram * z)ᵀ) =
      adelicUncurry E n' p
        (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)) *
          (((T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)))⁻¹ * z.map (algebraMap E _)),
         T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' 𝔸ᶠ[E]) *
          (((T.frame.2 : Matrix n' n' 𝔸ᶠ[E]))⁻¹ * z.map (algebraMap E _))) := by
    rw [FramedHermitianSpace.rationalVectors_standard, ← adelicUncurry_map, Matrix.map_mul,
      Matrix.map_mul,
      Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _),
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnits_det_units _)]
  have h := D.homSource_kVec T
    (((T.frame.1 : Matrix n' n' (InfiniteAdeleRing E)))⁻¹ * z.map (algebraMap E _),
      ((T.frame.2 : Matrix n' n' 𝔸ᶠ[E]))⁻¹ * z.map (algebraMap E _))
  dsimp only at h
  rw [FramedHermitianSpace.rationalVectors_hom, h_arg, h]
  simp only [Matrix.map_mul, Matrix.mul_assoc]

omit [Fintype n'] [DecidableEq n'] in
/-- The sum of the rank-one maps `z_j ⟨k_j, ·⟩_V` of the columns `k_j` of the frame `k` is the
map `Z lCoord`, with `Z` the matrix of columns `z_j`. -/
theorem sum_rankOneMap_k_col (z : p → n' → E) :
    ∑ j, V.rankOneMap (z j) (D.k.col j) = vec ((of fun i j ↦ z j i) * D.lCoord)ᵀ := by
  funext x
  simp only [Finset.sum_apply, FramedHermitianSpace.rankOneMap_apply, vec, transpose_apply,
    Matrix.mul_apply, of_apply, lCoord_def, vecMul, dotProduct, conjTranspose_apply, col_apply,
    Pi.star_apply]

omit [Fintype n'] [DecidableEq n'] in
/-- The span of the rank-one maps `u_i ⟨c_j, ·⟩_V` of a spanning family `u` of `E^{n′}` is the span
of all the rank-one maps `x ⟨c_j, ·⟩_V`, `x ∈ E^{n′}`. -/
theorem span_rankOneMap_eq_of_span_eq_top {ι q : Type*} {u : ι → n' → E}
    (hu : Submodule.span E (Set.range u) = ⊤) (c : q → n → E) :
    Submodule.span E (Set.range fun ij : ι × q ↦ V.rankOneMap (u ij.1) (c ij.2)) =
      Submodule.span E (Set.range fun xj : (n' → E) × q ↦ V.rankOneMap xj.1 (c xj.2)) := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨ij, rfl⟩
    exact ⟨(u ij.1, ij.2), rfl⟩
  rintro _ ⟨⟨x, j⟩, rfl⟩
  have hx : x ∈ Submodule.span E (Set.range u) := hu ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  | zero =>
    have h0 : V.rankOneMap (0 : n' → E) (c j) = 0 := funext fun r ↦ by simp
    change V.rankOneMap 0 (c j) ∈ _
    rw [h0]
    exact Submodule.zero_mem _
  | add y y' _ _ hy hy' =>
    change V.rankOneMap (y + y') (c j) ∈ _
    rw [FramedHermitianSpace.rankOneMap_add_left]
    exact Submodule.add_mem _ hy hy'
  | smul a y _ hy =>
    change V.rankOneMap (a • y) (c j) ∈ _
    rw [FramedHermitianSpace.rankOneMap_smul_left]
    exact Submodule.smul_mem _ a hy

/-- The span of the columns of the frame `k` of the induced splitting of `Hom(V, T)` is the span of
the rank-one maps `u_i ⟨k_j, ·⟩_V`, for every spanning family `u` of `E^{n′}`. -/
theorem range_homSource_k_mulVecLin {ι : Type*} {u : ι → n' → E}
    (hu : Submodule.span E (Set.range u) = ⊤) :
    LinearMap.range (D.homSource T).k.mulVecLin =
      Submodule.span E (Set.range fun ij : ι × p ↦ V.rankOneMap (u ij.1) (D.k.col ij.2)) := by
  have h_cols : Submodule.span E (Set.range T.gram⁻¹.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.isUnit_nonsing_inv_iff.2 T.isUnit_gram)
  rw [Matrix.range_mulVecLin, span_rankOneMap_eq_of_span_eq_top hu,
    ← span_rankOneMap_eq_of_span_eq_top h_cols]
  congr 1
  ext x
  simp only [Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, rfl⟩
    refine ⟨i, j, funext fun ⟨r₁, r₂⟩ ↦ ?_⟩
    simp only [col_apply, homSource_k, kronecker_apply, transpose_apply,
      FramedHermitianSpace.rankOneMap_apply, lCoord_def, Matrix.mul_apply, vecMul, dotProduct,
      conjTranspose_apply, Pi.star_apply]
  · rintro ⟨i, j, rfl⟩
    refine ⟨i, j, funext fun ⟨r₁, r₂⟩ ↦ ?_⟩
    simp only [col_apply, homSource_k, kronecker_apply, transpose_apply,
      FramedHermitianSpace.rankOneMap_apply, lCoord_def, Matrix.mul_apply, vecMul, dotProduct,
      conjTranspose_apply, Pi.star_apply]

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ)
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)

include hθ in
/-- **Theta minus its zero term is invariant along the rank-one maps of `k`**: for a form `θ`
invariant under the rational vectors of `Hom(V, T)`, the form `θ - θ₀ ∘ ev` is invariant under the
Heisenberg operators of the rational maps `∑_j z_j ⟨k_j, ·⟩_V`, where `ev` is the zero term of the
induced splitting of `Hom(V, T)`. -/
theorem apply_sub_zeroTerm_dataHeisenbergRep_sum_rankOneMap (z : p → n' → E)
    (f : W.spaceOfData (pairSigns s' s)) :
    (θ - θ₀ ∘L (D.homSource T).zeroTerm W μ θ θ₀) (W.dataHeisenbergRep (pairSigns s' s)
      ((V.hom T).rationalVectors (∑ j, V.rankOneMap (z j) (D.k.col j))) f) =
      (θ - θ₀ ∘L (D.homSource T).zeroTerm W μ θ θ₀) f := by
  have h_zero := (D.homSource T).apply_zeroTerm_dataHeisenbergRep_kVec_add_coreVec W μ θ₀ hθ
    (vec (T.gram * of fun i j ↦ z j i)ᵀ) 0 f
  rw [map_zero, map_zero, add_zero] at h_zero
  rw [_root_.sub_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, D.sum_rankOneMap_k_col, D.rationalVectors_hom_mul_lCoord,
    h_zero, ← D.rationalVectors_hom_mul_lCoord, dataHeisenbergRep_eq, hθ.apply_heisenbergRep]

omit [DecidableEq n'] in
/-- The columns of the frame `k` are pairwise orthogonal. -/
theorem gramForm_k_col_k_col (i j : p) : V.gramForm (D.k.col i) (D.k.col j) = 0 := by
  have h := congrFun (congrFun D.gram_kk i) j
  rw [FramedHermitianSpace.gramForm_apply]
  refine Eq.trans ?_ (h.trans (Matrix.zero_apply i j))
  simp only [Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, col_apply, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

section Mean

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **Theta minus its zero term has mean zero along the rank-one maps of `k`**: for a spanning
family `u` of `E^{n′}` and `Z` the span of the rank-one maps `u_i ⟨k_j, ·⟩_V`, the mean over
`Z(𝔸) / Z(E)` of `(θ - θ₀ ∘ ev)(ϱ(a) f)` is zero, where `ev` is the zero term of the induced
splitting of `Hom(V, T)` for a right-invariant probability measure `μ`. -/
theorem quotientMean_sub_zeroTerm_eq_zero {ι : Type*} {u : ι → n' → E}
    (hu : Submodule.span E (Set.range u) = ⊤) (f : W.spaceOfData (pairSigns s' s)) :
    (Submodule.span E (Set.range fun ij : ι × p ↦
        V.rankOneMap (u ij.1) (D.k.col ij.2))).rationalPoints.quotientMean
      (fun a ↦ (θ - θ₀ ∘L (D.homSource T).zeroTerm W μ θ θ₀) (W.dataHeisenbergRep
        (pairSigns s' s) ((V.hom T).frameCoords.symm a) f)) = 0 := by
  set Z := Submodule.span E (Set.range fun ij : ι × p ↦ V.rankOneMap (u ij.1) (D.k.col ij.2))
  set D' := D.homSource T
  have hZ : LinearMap.range D'.k.mulVecLin = Z := D.range_homSource_k_mulVecLin T hu
  have hiso : ∀ γ ∈ Z, ∀ η ∈ Z, (V.hom T).gramForm γ η = 0 := fun _ hγ _ hη ↦
    V.gramForm_hom_eq_zero_of_mem_span_rankOneMap T (.inr D.gramForm_k_col_k_col) hγ hη
  have hθZ : ∀ γ ∈ Z, ∀ f, θ (W.dataHeisenbergRep (pairSigns s' s)
      ((V.hom T).rationalVectors γ) f) = θ f := fun γ _ f ↦ by
    rw [dataHeisenbergRep_eq, hθ.apply_heisenbergRep]
  -- On `Z(𝔸)`, the vectors `x⁻¹ a` are the `x⁻¹ k b`, on which `θ₀ ∘ ev` is the mean along `k`.
  have h_const (a : Z.adelicPoints) : θ₀ (D'.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep
      (pairSigns s' s) ((V.hom T).frameCoords.symm a) f)) = D'.kMean W μ hθ f := by
    have ha : (a : n' × n → 𝔸[E]) ∈ (LinearMap.range D'.k.mulVecLin).adelicPoints := by
      rw [hZ]
      exact a.property
    obtain ⟨b, hb⟩ := D'.mem_adelicPoints_range_k_iff.1 ha
    have h := D'.apply_dataHeisenbergRep_zeroTerm_eq_kMean W μ hθ h₄ h₇ hθ₀
      (W.dataHeisenbergRep (pairSigns s' s) (D'.kVec b) f) 0
    simp only [HeisenbergDatum.Representation.zero_apply, map_zero] at h
    rw [← hb, ContinuousAddEquiv.symm_apply_apply, h, D'.kMean_dataHeisenbergRep_kVec]
  let _ : MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints) := borel _
  have : BorelSpace (Z.adelicPoints ⧸ Z.rationalPoints) := ⟨rfl⟩
  set ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints) := Measure.addHaarMeasure ⊤
  rw [Z.rationalPoints.quotientMean_eq_integral_out ν]
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, h_const]
  rw [integral_sub ((V.hom T).integrable_apply_dataHeisenbergRep_out W hiso hθZ ν f)
    (integrable_const _), integral_const, probReal_univ, one_smul,
    ← (V.hom T).subspaceMean_apply W hiso hθZ ν f, D'.subspaceMean_eq_kMean W hZ hiso hθZ hθ ν μ,
    sub_self]

omit [μ.IsAddRightInvariant] in
include hθ h₄ h₇ hθ₀ in
/-- **Growth of theta minus its zero term**: if `T` has height `1` everywhere, for instance if `T`
is definite, there are `Y` and `A` with
`‖(θ - θ₀ ∘ ev)(ω_{a,b}(g, h) f)‖ ≤ Y ‖f‖ ht_V(g)^A` for all `g`, `h` and `f`. -/
theorem exists_norm_sub_zeroTerm_pairWeilRep_le (a b : normOneAutomorphicCharacters E)
    (hT : ∀ h, T.height h = 1) :
    ∃ (Y : ℝ) (A : ℕ), ∀ (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
      (f : W.spaceOfData (pairSigns s' s)),
      ‖(θ - θ₀ ∘L (D.homSource T).zeroTerm W μ θ θ₀) (W.pairWeilRep s s' a b h₄ h₇ (g, h) f)‖ ≤
        Y * ‖f‖ * V.height g ^ A := by
  obtain ⟨C, A, hC⟩ := (W.pairThetaKernel a b h₄ h₇ hθ).exists_norm_theta_omega_le
  refine ⟨C + C, A, fun g h f ↦ ?_⟩
  have hC' (f' : W.spaceOfData (pairSigns s' s)) :
      ‖θ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f')‖ ≤ C * ‖f'‖ * V.height g ^ A := by
    simpa [pairThetaKernel_omega, pairThetaKernel_theta, hT h] using hC g h f'
  -- The Heisenberg operators move past `ω(g, h)`.
  have h_comm (x : (n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) :
      W.dataHeisenbergRep (pairSigns s' s) x (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) =
        W.pairWeilRep s s' a b h₄ h₇ (g, h) (W.dataHeisenbergRep (pairSigns s' s)
          ((adelicUnitaryGroup.onHom E s s' (g, h))⁻¹ • x) f) := by
    rw [pairWeilRep_apply, pairWeilRep_apply, map_smul, dataWeilRep_dataHeisenbergRep,
      smul_inv_smul]
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply]
  refine (D.homSource T).norm_sub_apply_zeroTerm_le W μ hθ h₄ h₇ hθ₀ _ fun y ↦ ?_
  rw [h_comm]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := hC' f
  have h₂ := hC' (W.dataHeisenbergRep (pairSigns s' s)
    ((adelicUnitaryGroup.onHom E s s' (g, h))⁻¹ • (D.homSource T).kVec y) f)
  rw [HeisenbergDatum.Representation.norm_apply] at h₂
  linarith

end Mean

omit [Fintype n'] [DecidableEq n'] in
/-- **The isotropic vector of a plane is short at a rational translate**: if `D` splits one
hyperbolic plane off `V` and `g ∈ G(s)` has height `ht_V(g) > 1`, there is a rational point `γ` such
that the isotropic vector `k` of `D` lies in the lattice of `V · γ g`, with length `ht_V(g)⁻¹`. -/
theorem exists_k_col_mem_lattice_rationalEmbedding_mul (D : IsotropicSplitting V.gram V₀.gram Unit)
    {g : adelicUnitaryGroup E s} (hg : 1 < V.height g) :
    ∃ γ : unitaryGroupOf V.gram,
      D.k.col () ∈ (MulOpposite.op (V.rationalEmbedding γ * g) • V).lattice ∧
        (MulOpposite.op (V.rationalEmbedding γ * g) • V).vectorLength (D.k.col ()) =
          (V.height g)⁻¹ := by
  obtain ⟨x, hx, hx0, hiso, hlen⟩ := V.exists_isotropic_vectorLength_eq_inv_height hg
  set X : Matrix n Unit E := of fun i _ ↦ x i
  have hX : Function.Injective X.mulVec := by
    intro a b hab
    have h := congrFun (congrArg (fun v ↦ v) hab)
    funext u
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    have hi' := h i
    simp only [X, mulVec, dotProduct, of_apply, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit] at hi'
    exact mul_left_cancel₀ hi hi'
  have hXX : Xᴴ * V.gram * X = 0 := by
    ext u u'
    simp only [X, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.zero_apply]
    simp only [mulVec, dotProduct, Finset.mul_sum] at hiso
    rw [← hiso, Finset.sum_comm]
    simp only [Finset.sum_mul, mul_assoc, Pi.star_apply]
  obtain ⟨γ, hγ⟩ := D.exists_mul_eq_k (NumberField.IsCMField.exists_star_ne_self E) hX hXX
  have hk : D.k.col () = ((γ : GL n E) : Matrix n n E) *ᵥ x := by
    rw [← hγ]
    ext i
    simp [X, Matrix.mul_apply, mulVec, dotProduct]
  set U := MulOpposite.op g • V
  have hU : MulOpposite.op (U.rationalEmbedding γ) • U =
      MulOpposite.op (V.rationalEmbedding γ * g) • V := by
    rw [smul_smul, ← MulOpposite.op_mul, FramedHermitianSpace.rationalEmbedding_smul,
      MulOpposite.unop_op, MulAut.conj_apply, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
      one_mul]
  refine ⟨γ, ?_, ?_⟩
  · rw [← hU, hk]
    exact (U.mulVec_mem_lattice_smul_rationalEmbedding_iff γ).2 hx
  · rw [← hU, hk, U.vectorLength_smul_rationalEmbedding_mulVec, hlen]

section OnePlane

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum

variable [DecidableEq (InfinitePlace E)] (D₁ : IsotropicSplitting V.gram V₀.gram Unit)
  (μ₁ : Measure (((n' × Unit → InfiniteAdeleRing E) × (n' × Unit → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × Unit)).rationalVectors.range))
  [IsProbabilityMeasure μ₁] [μ₁.IsAddRightInvariant]
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀) (a b : normOneAutomorphicCharacters E)

include hθ h₄ h₇ hθ₀ in
/-- **Theta minus its zero term along one plane is bounded after a rational translation.** Let
`D₁` split one hyperbolic plane off `V`, let `T` have height `1` everywhere, for instance a definite
space, and let `F = v ⊗ Ψ·f₀` be the datum made of a Fock vector `v`, a Schwartz–Bruhat function `Ψ`
above a set `P` of finite places disjoint from its conjugate, and `f₀` in the finite part. There are
`M` and `K` such that for every `v` of finite moment `M_M(v)` and every `g ∈ G(s)` there is a
rational point `γ` with `‖(θ - θ₀ ∘ ev)(ω_{a,b}(γ g, h) F)‖ ≤ K M_M(v)` for all `h ∈ G(s′)`. -/
theorem exists_norm_sub_zeroTerm_pairWeilRep_schrodingerOp_le (hT : ∀ h, T.height h = 1)
    {P : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    {f₀ : W.spaceOfData (pairSigns s' s)} (hf₀ : f₀ ∈ W.finitePart (pairSigns s' s)) :
    ∃ (M : ℕ) (K : ℝ), ∀ (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s))),
      Fock.moment M v ≠ ⊤ → ∀ g : adelicUnitaryGroup E s, ∃ γ : unitaryGroupOf V.gram,
        ∀ h : adelicUnitaryGroup E s',
          ‖(θ - θ₀ ∘L (D₁.homSource T).zeroTerm W μ₁ θ θ₀) (W.pairWeilRep s s' a b h₄ h₇
            (V.rationalEmbedding γ * g, h) (W.realIntegrated (pairSigns s' s) v
              (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
                f₀)))‖ ≤ K * (Fock.moment M v).toReal := by
  set ℓ := θ - θ₀ ∘L (D₁.homSource T).zeroTerm W μ₁ θ θ₀
  obtain ⟨Y, A, h_growth⟩ := D₁.exists_norm_sub_zeroTerm_pairWeilRep_le T W μ₁ hθ h₄ h₇ hθ₀ a b hT
  obtain ⟨Z, hZ, h_basis⟩ := T.exists_basis_mem_lattice_vectorLength_le_mul_height
  obtain ⟨C, h_decay⟩ := W.exists_norm_apply_pairWeilRep_mul_pow_le h₄ h₇ a b hc hΨ hf₀ 0 A Y Z
    n' Unit
  refine ⟨0 + A, C, fun v hv g ↦ ?_⟩
  -- A rational point making the isotropic vector `k` short, when the height exceeds `1`.
  obtain ⟨γ, hγ⟩ : ∃ γ : unitaryGroupOf V.gram, 1 < V.height g →
      D₁.k.col () ∈ (MulOpposite.op (V.rationalEmbedding γ * g) • V).lattice ∧
        (MulOpposite.op (V.rationalEmbedding γ * g) • V).vectorLength (D₁.k.col ()) =
          (V.height g)⁻¹ := by
    by_cases hg : 1 < V.height g
    · obtain ⟨γ, hγ⟩ := D₁.exists_k_col_mem_lattice_rationalEmbedding_mul hg
      exact ⟨γ, fun _ ↦ hγ⟩
    · exact ⟨1, fun h ↦ absurd h hg⟩
  refine ⟨γ, fun h ↦ ?_⟩
  set g' := V.rationalEmbedding γ * g
  have hH : V.height g' = V.height g := V.height_rationalEmbedding_mul γ g
  obtain ⟨d, hd⟩ := h_basis h
  have h_pair (hH2 : 2 < V.height g') : ∃ (d : n' → n' → E) (c : Unit → n → E) (x y : ℝ),
      W.IsShortPair V T g' h ℓ Ψ d c x y (Z * 1 * (2 / V.height g')) := by
    have hg1 : 1 < V.height g := by linarith
    obtain ⟨hk_mem, hk_len⟩ := hγ hg1
    have hpos : 0 < V.height g := V.height_pos g
    refine ⟨d, D₁.k.col, Z, (V.height g)⁻¹,
      { mem_lattice_target := fun i ↦ (hd i).1
        vectorLength_target_le := fun i ↦ by simpa [hT h] using (hd i).2
        mem_lattice_source := fun _ ↦ hk_mem
        vectorLength_source_le := fun _ ↦ hk_len.le
        mul_le := ?_
        isotropic := .inr D₁.gramForm_k_col_k_col
        invariant := fun z f ↦ D₁.apply_sub_zeroTerm_dataHeisenbergRep_sum_rankOneMap T W μ₁ θ₀ hθ
          z f
        support_or_mean_eq_zero := .inr fun f ↦ D₁.quotientMean_sub_zeroTerm_eq_zero T W μ₁ hθ h₄
          h₇ hθ₀ d.span_eq f }⟩
    rw [hH, mul_one, mul_div_assoc']
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hpos.le)
  have h_bound := h_decay V T v g' h ℓ 1 (V.height g') hv le_rfl (V.height_pos g')
    (fun f ↦ by rw [one_mul]; exact h_growth g' h f) h_pair
  simpa using h_bound

end OnePlane

end IsotropicSplitting

end TauCeti
