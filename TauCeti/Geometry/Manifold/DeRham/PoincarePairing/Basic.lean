/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OpenSubset
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ByParts
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Integration on compactly supported cohomology and the Poincaré pairing

On an oriented boundaryless manifold, Stokes' theorem says that the exterior derivative of a
compactly supported form integrates to zero. Hence integration of compactly supported closed
top forms descends to a linear map `∫_M : H^n_c(M) → ℝ` on compactly supported de Rham
cohomology, computed on classes by integrating a representative.

Composing it with the wedge product `H^k_dR(M) → H^l_c(M) → H^(k+l)_c(M)` gives the Poincaré
pairing `⟨[φ], [ψ]⟩ = ∫_M φ ∧ ψ` between de Rham cohomology and compactly supported de Rham
cohomology in complementary degrees `k + l = n`. Poincaré duality asserts that this pairing
identifies `H^k_dR(M)` with the dual of `H^l_c(M)`; it is proved in
`TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality` (`TauCeti.bijective_poincarePairing`).

Both maps need the manifold to be boundaryless. On `M = [0, 1]` the form `dx` is exact, yet the
representative formula pairs it with the class of the constant function `1` to give
`∫₀¹ dx = 1`; integration does not descend to cohomology there.

## Main definitions and results

* `TauCeti.integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms`: on a boundaryless
  manifold, the exterior derivative of a compactly supported form integrates to zero.
* `TauCeti.integralTopForm_eq_zero_of_mem_exactForms`: on a compact boundaryless manifold, every
  exact top form integrates to zero.
* `TauCeti.integralTopForm_wedge_eq_zero_of_mem_exactForms`: the wedge of an exact form with a
  compactly supported closed form integrates to zero.
* `TauCeti.integralTopForm_add_of_mem_compactlySupportedForms` and
  `TauCeti.integralTopForm_sub_of_mem_compactlySupportedForms`: the integral is additive on
  compactly supported smooth top forms.
* `TauCeti.integralTopForm_wedge_sub_left`: wedging with a fixed compactly supported form and
  integrating is additive in the other form, `∫ (A - B) ∧ θ = ∫ A ∧ θ - ∫ B ∧ θ`.
* `TauCeti.integralTopForm_wedge_eq_of_sub_mem_exactForms`: forms whose difference is exact have
  the same pairing `∫ A ∧ φ = ∫ B ∧ φ` with a compactly supported closed form `φ`.
* `TauCeti.integralTopForm_cast_mextDerivₗ_wedge`: integration by parts,
  `∫ dα ∧ a = -(-1)^k ∫ α ∧ da` for a compactly supported form `a`.
* `TauCeti.integralTopForm_wedge_extendByZero`: for open subsets `U ≤ W`,
  `∫_W φ ∧ ext ψ = ∫_U φ|_U ∧ ψ`, from `φ ∧ ext ψ = ext (φ|_U ∧ ψ)`
  (`TauCeti.RoughForm.extendByZero_mpullback_inclusion_wedge`).
* `TauCeti.compactlySupportedDeRhamCohomology.integral`: integration `H^n_c(M) → ℝ`, computed on
  classes by `TauCeti.compactlySupportedDeRhamCohomology.integral_mk`.
* `TauCeti.compactlySupportedDeRhamCohomology.integral_extendByZero` and
  `TauCeti.compactlySupportedDeRhamCohomology.integral_extendByZeroTop`: integration commutes with
  extension by zero `H^n_c(U) → H^n_c(W)` along open subsets `U ≤ W`, and with extension by zero
  `H^n_c(U) → H^n_c(M)` into the whole manifold.
* `TauCeti.compactlySupportedDeRhamCohomology.integral_map_diffeomorph`: integration is
  preserved by orientation-preserving diffeomorphisms.
* `TauCeti.deRhamCohomology.integral`: integration `H^n_dR(M) → ℝ` on a compact manifold, where
  the comparison map `H^n_c(M) → H^n_dR(M)` is bijective, computed on classes by
  `TauCeti.deRhamCohomology.integral_mk`.
* `TauCeti.poincarePairing`: the pairing `H^k_dR(M) → H^l_c(M) → ℝ`, the wedge product followed
  by integration (`TauCeti.poincarePairing_apply`), computed on classes by
  `TauCeti.poincarePairing_mk`.
* `TauCeti.poincarePairing_extendByZero`: for open subsets `U ≤ W`, the pairing intertwines
  restriction `H^k_dR(W) → H^k_dR(U)` and extension by zero `H^l_c(U) → H^l_c(W)`.
* `TauCeti.poincarePairing_map_map`: an orientation-preserving diffeomorphism intertwines the
  Poincaré pairings.
* `TauCeti.poincarePairing_extendByZeroTop`: the pairing on `M` with an extension by zero from an
  open subset `U` is the pairing on `U` with the restriction.
* `TauCeti.bijective_poincarePairing_iff_of_diffeomorph`: the pairing of `M` is bijective exactly
  when that of an orientation-preservingly diffeomorphic manifold is.
* `TauCeti.integralTopForm_wedge_self_eq_of_sub_mem_exactForms`: in every middle degree, the
  integral `∫_M φ ∧ φ` of a compactly supported closed form depends only on its de Rham class.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17, the integration map on
  compactly supported top-degree cohomology, and Problems 18-6 to 18-8 (Poincaré duality).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §5.
-/

public section

noncomputable section

open TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] {k l n : ℕ}

/-- On an oriented boundaryless manifold, the exterior derivative of a compactly supported smooth
form integrates to zero. This is Stokes' theorem for compactly supported exact top forms. -/
theorem integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms
    (o : Manifold.Orientation I M (Fin n)) {φ : SmoothForm I M ℝ n}
    (hφ : φ ∈ exactCompactlySupportedForms I M n) : integralTopForm o φ.val = 0 := by
  cases n with
  | zero =>
    rw [exactCompactlySupportedForms_zero, Submodule.mem_bot] at hφ
    rw [hφ]
    exact integralTopForm_zero o
  | succ n =>
    rw [exactCompactlySupportedForms_succ, Submodule.mem_map] at hφ
    obtain ⟨β, hβ, rfl⟩ := hφ
    rw [mextDerivₗ_apply]
    exact integralTopForm_mextDeriv_eq_zero o (β.isSmoothForm.of_le (by simp))
      ((mem_compactlySupportedForms I).mp hβ)

omit [SigmaCompactSpace M] in
/-- **Stokes' theorem on a closed manifold**: on a compact oriented boundaryless manifold, every
exact top form integrates to zero. -/
theorem integralTopForm_eq_zero_of_mem_exactForms [CompactSpace M]
    (o : Manifold.Orientation I M (Fin n)) {φ : SmoothForm I M ℝ n}
    (hφ : φ ∈ exactForms I M n) : integralTopForm o φ.val = 0 := by
  cases n with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ
    rw [hφ]
    exact integralTopForm_zero o
  | succ n =>
    rw [exactForms_succ] at hφ
    obtain ⟨β, rfl⟩ := hφ
    rw [← SmoothForm.integralTopFormₗ_apply]
    exact SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero o β

/-- On an oriented boundaryless manifold, the wedge `ψ ∧ φ` of an exact form `ψ` with a compactly
supported closed form `φ` integrates to zero. The primitive of `ψ` need not be compactly
supported. -/
theorem integralTopForm_wedge_eq_zero_of_mem_exactForms
    (o : Manifold.Orientation I M (Fin (k + l))) {ψ : SmoothForm I M ℝ k}
    (hψ : ψ ∈ exactForms I M k) {φ : SmoothForm I M ℝ l}
    (hφ : φ ∈ compactlySupportedClosedForms I M l) :
    integralTopForm o (SmoothForm.wedge ψ φ).val = 0 :=
  integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms o
    (SmoothForm.wedge_mem_exactCompactlySupportedForms_of_left_mem hψ hφ)

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The integral is additive on compactly supported smooth top forms. -/
theorem integralTopForm_add_of_mem_compactlySupportedForms (o : Manifold.Orientation I M (Fin n))
    {A B : SmoothForm I M ℝ n} (hA : A ∈ compactlySupportedForms I M n)
    (hB : B ∈ compactlySupportedForms I M n) :
    integralTopForm o (A + B).val = integralTopForm o A.val + integralTopForm o B.val := by
  rw [Submodule.coe_add]
  exact integralTopForm_add o (A.isSmoothForm.of_le bot_le) (B.isSmoothForm.of_le bot_le)
    ((mem_compactlySupportedForms I).mp hA) ((mem_compactlySupportedForms I).mp hB)

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The integral is additive on compactly supported smooth top forms: the form of subtraction. -/
theorem integralTopForm_sub_of_mem_compactlySupportedForms (o : Manifold.Orientation I M (Fin n))
    {A B : SmoothForm I M ℝ n} (hA : A ∈ compactlySupportedForms I M n)
    (hB : B ∈ compactlySupportedForms I M n) :
    integralTopForm o (A - B).val = integralTopForm o A.val - integralTopForm o B.val := by
  rw [Submodule.coe_sub]
  exact integralTopForm_sub o (A.isSmoothForm.of_le bot_le) (B.isSmoothForm.of_le bot_le)
    ((mem_compactlySupportedForms I).mp hA) ((mem_compactlySupportedForms I).mp hB)

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Wedging with a fixed compactly supported form and integrating is additive in the other form:
the form of subtraction. -/
theorem integralTopForm_wedge_sub_left (o : Manifold.Orientation I M (Fin (k + l)))
    (A B : SmoothForm I M ℝ k) {θ : SmoothForm I M ℝ l} (hθ : θ ∈ compactlySupportedForms I M l) :
    integralTopForm o (RoughForm.wedge (A - B).val θ.val) =
      integralTopForm o (RoughForm.wedge A.val θ.val) -
        integralTopForm o (RoughForm.wedge B.val θ.val) := by
  simp only [← SmoothForm.coe_wedge, map_sub, LinearMap.sub_apply]
  exact integralTopForm_sub_of_mem_compactlySupportedForms o
    (SmoothForm.wedge_mem_compactlySupportedForms _ hθ)
    (SmoothForm.wedge_mem_compactlySupportedForms _ hθ)

/-- On an oriented boundaryless manifold, forms `A` and `B` whose difference is exact have the same
pairing `∫ A ∧ φ = ∫ B ∧ φ` with every compactly supported closed form `φ`. The primitive of
`A - B` need not be compactly supported. -/
theorem integralTopForm_wedge_eq_of_sub_mem_exactForms
    (o : Manifold.Orientation I M (Fin (k + l))) {A B : SmoothForm I M ℝ k}
    (hAB : A - B ∈ exactForms I M k) {φ : SmoothForm I M ℝ l}
    (hφ : φ ∈ compactlySupportedClosedForms I M l) :
    integralTopForm o (RoughForm.wedge A.val φ.val) =
      integralTopForm o (RoughForm.wedge B.val φ.val) := by
  have hz := integralTopForm_wedge_eq_zero_of_mem_exactForms o hAB hφ
  rw [SmoothForm.coe_wedge,
    integralTopForm_wedge_sub_left o A B ((mem_compactlySupportedClosedForms I).1 hφ).1] at hz
  exact sub_eq_zero.1 hz

/-- **Integration by parts against a compactly supported form.** On an oriented boundaryless
manifold of dimension `k + l + 1`, a smooth `k`-form `α` and a compactly supported smooth `l`-form
`a` satisfy `∫ dα ∧ a = -(-1)^k ∫ α ∧ da`, the first integrand being transported to degree
`k + l + 1`. This is the smooth case of the `C¹` integration by parts
`TauCeti.integralTopForm_wedge_mextDeriv`, itself Stokes' theorem for the compactly supported form
`α ∧ a`. -/
theorem integralTopForm_cast_mextDerivₗ_wedge (o : Manifold.Orientation I M (Fin (k + l + 1)))
    (α : SmoothForm I M ℝ k) {a : SmoothForm I M ℝ l} (ha : a ∈ compactlySupportedForms I M l) :
    integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (add_right_comm k 1 l) (SmoothForm.wedge (mextDerivₗ I k α) a)).val =
      -((-1 : ℝ) ^ k * integralTopForm o (SmoothForm.wedge α (mextDerivₗ I l a)).val) := by
  -- The smooth degree transport has the rough degree transport as its underlying form.
  have hcast : (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (add_right_comm k 1 l) (SmoothForm.wedge (mextDerivₗ I k α) a)).val =
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ RoughForm I M ℝ q) (add_right_comm k 1 l)
          ((mextDeriv α.val).wedge a.val) := by
    funext x
    ext v
    rw [SmoothForm.cast_apply, RoughForm.cast_apply, SmoothForm.coe_wedge, mextDerivₗ_apply]
  have hbp := integralTopForm_wedge_mextDeriv (j := k) (k := l) o (α.isSmoothForm.of_le (by simp))
    (a.isSmoothForm.of_le (by simp)) ((mem_compactlySupportedForms ..).mp ha)
  rw [hcast, ← integralTopForm_reindex_finCongr (add_right_comm k 1 l).symm, SmoothForm.coe_wedge,
    mextDerivₗ_apply, hbp]
  have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-integralTopForm (o.reindex (finCongr (add_right_comm k 1 l).symm))
    ((mextDeriv α.val).wedge a.val)) * hsq

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- **Integration against an extension by zero.** For open subsets `U ≤ W`, a smooth form `φ` on
`W` and a compactly supported smooth form `ψ` on `U`, `∫_W φ ∧ ext ψ = ∫_U φ|_U ∧ ψ`, for the
orientations restricted from `M`. -/
theorem integralTopForm_wedge_extendByZero (o : Manifold.Orientation I M (Fin (k + l)))
    {U W : Opens M} (h : U ≤ W) (φ : SmoothForm I W ℝ k) {ψ : SmoothForm I U ℝ l}
    (hψ : ψ ∈ compactlySupportedForms I U l) :
    integralTopForm (o.restrict W) (RoughForm.wedge φ.val (RoughForm.extendByZero W ψ.val)) =
      integralTopForm (o.restrict U) (RoughForm.wedge
        (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) φ).val ψ.val) := by
  have hc := (mem_compactlySupportedForms I).mp (SmoothForm.wedge_mem_compactlySupportedForms
    (SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) φ) hψ)
  rw [SmoothForm.coe_wedge] at hc
  rw [← RoughForm.extendByZero_mpullback_inclusion_wedge h, integralTopForm_extendByZero o h
    (by rwa [SmoothForm.coe_mpullback] at hc), SmoothForm.coe_mpullback]

namespace compactlySupportedDeRhamCohomology

/-- Integration of compactly supported closed top forms, as a linear map. -/
private def integralClosedForms (o : Manifold.Orientation I M (Fin n)) :
    compactlySupportedClosedForms I M n →ₗ[ℝ] ℝ where
  toFun φ := integralTopForm o φ.val.val
  map_add' φ ψ := integralTopForm_add_of_mem_compactlySupportedForms o
    ((mem_compactlySupportedClosedForms I).mp φ.property).1
    ((mem_compactlySupportedClosedForms I).mp ψ.property).1
  map_smul' c φ := integralTopForm_smul o c φ.val.val

/-- Compactly supported exact top forms are killed by integration. -/
private theorem ker_mk_le_ker_integralClosedForms (o : Manifold.Orientation I M (Fin n)) :
    LinearMap.ker (mk I (M := M) n) ≤ LinearMap.ker (integralClosedForms o) := by
  intro φ hφ
  rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
  exact integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms o hφ

/-- Integration `H^n_c(M) → ℝ` over an oriented boundaryless manifold, induced by integrating
compactly supported closed top forms. -/
def integral (o : Manifold.Orientation I M (Fin n)) :
    compactlySupportedDeRhamCohomology I M n →ₗ[ℝ] ℝ :=
  LinearMap.liftOfSurjective (R := ℝ) (M := compactlySupportedClosedForms I M n)
    (M₂ := compactlySupportedDeRhamCohomology I M n) (M₃ := ℝ) (f := mk I (M := M) n)
    (mk_surjective I n) ⟨integralClosedForms o, ker_mk_le_ker_integralClosedForms o⟩

/-- The integral of the class of a compactly supported closed top form is the integral of the
form. -/
@[simp]
theorem integral_mk (o : Manifold.Orientation I M (Fin n))
    (φ : compactlySupportedClosedForms I M n) :
    integral o (mk I n φ) = integralTopForm o φ.val.val :=
  LinearMap.equivOfSurjective_apply _ _

/-- Reversing the orientation negates integration on compactly supported cohomology. -/
@[simp]
theorem integral_neg (o : Manifold.Orientation I M (Fin n)) : integral (-o) = -integral o := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective I n x
  rw [LinearMap.neg_apply, integral_mk, integral_mk, integralTopForm_neg]

omit [SigmaCompactSpace M] in
/-- Integration on compactly supported cohomology commutes with extension by zero: for open
subsets `U ≤ W`, `∫_W ext x = ∫_U x` for the orientations restricted from `M`. -/
@[simp]
theorem integral_extendByZero (o : Manifold.Orientation I M (Fin n)) {U W : Opens M}
    [SigmaCompactSpace U] [SigmaCompactSpace W] (h : U ≤ W)
    (x : compactlySupportedDeRhamCohomology I U n) :
    integral (o.restrict W) (extendByZero h n x) = integral (o.restrict U) x := by
  obtain ⟨φ, rfl⟩ := mk_surjective I n x
  rw [extendByZero_mk, integral_mk, integral_mk, compactlySupportedClosedForms.coe_extendByZero]
  exact integralTopForm_extendByZero o h ((mem_compactlySupportedForms I).mp
    ((mem_compactlySupportedClosedForms I).mp φ.property).1)

/-- Identifying the top open subset with the ambient manifold preserves integration on
compactly supported cohomology, with the restricted orientation. -/
theorem integral_equivOfDiffeomorph_ofTop (o : Manifold.Orientation I M (Fin n))
    (c : compactlySupportedDeRhamCohomology I M n) :
    integral (o.restrict ⊤) (equivOfDiffeomorph (Diffeomorph.ofTop ⊤ rfl) n c) =
      integral o c := by
  let Φ : (⊤ : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop ⊤ rfl
  obtain ⟨φ, rfl⟩ := mk_surjective I n c
  have h : integralTopForm (o.restrict ⊤) (mpullback I I Φ φ.val.val) = integralTopForm o φ.val.val
      := by
    rw [Diffeomorph.coe_ofTop]
    exact integralTopForm_mpullback_subtypeVal o ⊤ (by simp)
  rw [equivOfDiffeomorph_mk, integral_mk, integral_mk, ← h]
  exact congrArg _ (compactlySupportedClosedForms.coe_coe_mpullback _ _ _ n φ)

/-- Integration on compactly supported cohomology commutes with extension by zero from an open
subset `U` into `M`: `∫_M ext x = ∫_U x` for the orientation restricted to `U`. -/
@[simp]
theorem integral_extendByZeroTop (o : Manifold.Orientation I M (Fin n)) (U : Opens M)
    [SigmaCompactSpace U] (x : compactlySupportedDeRhamCohomology I U n) :
    integral o (extendByZeroTop U n x) = integral (o.restrict U) x := by
  rw [← integral_extendByZero o (le_top : U ≤ ⊤), ← equivOfDiffeomorph_extendByZeroTop,
    integral_equivOfDiffeomorph_ofTop]

/-- An orientation-preserving diffeomorphism preserves integration on compactly supported
cohomology. No integrability hypothesis is needed: representatives are smooth and compactly
supported. The target orientation must be specified explicitly, so this is not a simp lemma. -/
theorem integral_map_diffeomorph
    {H' N : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N]
    (o : Manifold.Orientation I M (Fin n)) (o' : Manifold.Orientation J N (Fin n))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : ∀ x, o.IsOrientationPreservingAt o' Φ x)
    (c : compactlySupportedDeRhamCohomology J N n) :
    integral o (map Φ Φ.contMDiff
      (by simpa only [Diffeomorph.coe_toHomeomorph] using Φ.toHomeomorph.isProperMap) n c) =
      integral o' c := by
  obtain ⟨φ, rfl⟩ := mk_surjective J n c
  rw [map_mk, integral_mk, integral_mk, compactlySupportedClosedForms.coe_mpullback,
    SmoothForm.coe_mpullback]
  simpa only [Diffeomorph.coe_toHomeomorph] using
    Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
      hΦ (fun y _ ↦ ⟨Φ.symm y, Φ.apply_symm_apply y⟩)

end compactlySupportedDeRhamCohomology

variable (I M) in
/-- The Poincaré pairing `H^k_dR(M) → H^l_c(M) → ℝ` on an oriented boundaryless manifold of
dimension `k + l`, sending classes `[φ]` and `[ψ]` to `∫_M φ ∧ ψ`. It is the wedge product
`H^k_dR(M) → H^l_c(M) → H^(k+l)_c(M)` followed by integration. -/
def poincarePairing (o : Manifold.Orientation I M (Fin (k + l))) :
    deRhamCohomology I M k →ₗ[ℝ] compactlySupportedDeRhamCohomology I M l →ₗ[ℝ] ℝ :=
  (compactlySupportedDeRhamCohomology.wedge I M k l).compr₂
    (compactlySupportedDeRhamCohomology.integral o)

/-- The Poincaré pairing of two classes is the integral of their wedge product. -/
theorem poincarePairing_apply (o : Manifold.Orientation I M (Fin (k + l)))
    (x : deRhamCohomology I M k) (y : compactlySupportedDeRhamCohomology I M l) :
    poincarePairing I M o x y =
      compactlySupportedDeRhamCohomology.integral o
        (compactlySupportedDeRhamCohomology.wedge I M k l x y) :=
  (rfl)

/-- The Poincaré pairing of the classes of a closed form `φ` and a compactly supported closed
form `ψ` is `∫_M φ ∧ ψ`. -/
@[simp]
theorem poincarePairing_mk (o : Manifold.Orientation I M (Fin (k + l)))
    (φ : closedForms I M k) (ψ : compactlySupportedClosedForms I M l) :
    poincarePairing I M o (deRhamCohomology.mk I k φ)
        (compactlySupportedDeRhamCohomology.mk I l ψ) =
      integralTopForm o (RoughForm.wedge (φ.val : RoughForm I M ℝ k) ψ.val.val) := by
  rw [poincarePairing_apply, compactlySupportedDeRhamCohomology.wedge_mk,
    compactlySupportedDeRhamCohomology.integral_mk, SmoothForm.coe_wedge]

omit [SigmaCompactSpace M] in
/-- **The Poincaré pairing intertwines restriction and extension by zero.** For open subsets
`U ≤ W` of an oriented boundaryless manifold of dimension `k + l`, a de Rham class `x` on `W` and
a compactly supported class `y` on `U`, `⟨x, ext y⟩_W = ⟨x|_U, y⟩_U` for the orientations
restricted from `M`. -/
theorem poincarePairing_extendByZero (o : Manifold.Orientation I M (Fin (k + l))) {U W : Opens M}
    [SigmaCompactSpace U] [SigmaCompactSpace W] (h : U ≤ W) (x : deRhamCohomology I W k)
    (y : compactlySupportedDeRhamCohomology I U l) :
    poincarePairing I W (o.restrict W) x (compactlySupportedDeRhamCohomology.extendByZero h l y) =
      poincarePairing I U (o.restrict U)
        (deRhamCohomology.map (Opens.inclusion h) (contMDiff_inclusion h) k x) y := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k x
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I l y
  rw [compactlySupportedDeRhamCohomology.extendByZero_mk, deRhamCohomology.map_mk,
    poincarePairing_mk, poincarePairing_mk, compactlySupportedClosedForms.coe_extendByZero,
    closedForms.coe_mpullback]
  exact integralTopForm_wedge_extendByZero o h φ.val
    (compactlySupportedClosedForms_le_compactlySupportedForms I l ψ.property)

section Diffeomorph

open Function

variable {H' N : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N]
  [SigmaCompactSpace N]

/-- **Naturality of the Poincaré pairing.** An orientation-preserving diffeomorphism `Φ : M ≃ N`
intertwines the Poincaré pairings: `⟨Φ^* x, Φ^* y⟩_M = ⟨x, y⟩_N`. -/
theorem poincarePairing_map_map (o : Manifold.Orientation I M (Fin (k + l)))
    (o' : Manifold.Orientation J N (Fin (k + l))) (Φ : M ≃ₘ⟮I, J⟯ N)
    (hΦ : ∀ x, o.IsOrientationPreservingAt o' Φ x) (x : deRhamCohomology J N k)
    (y : compactlySupportedDeRhamCohomology J N l) :
    poincarePairing I M o (deRhamCohomology.map Φ Φ.contMDiff k x)
        (compactlySupportedDeRhamCohomology.map Φ Φ.contMDiff
          (by simpa only [Diffeomorph.coe_toHomeomorph] using Φ.toHomeomorph.isProperMap) l y) =
      poincarePairing J N o' x y := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective J k x
  obtain ⟨ψ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective J l y
  rw [deRhamCohomology.map_mk, compactlySupportedDeRhamCohomology.map_mk, poincarePairing_mk,
    poincarePairing_mk, closedForms.coe_mpullback,
    compactlySupportedClosedForms.coe_mpullback, ← SmoothForm.coe_wedge,
    ← SmoothForm.mpullback_wedge, SmoothForm.coe_mpullback, SmoothForm.coe_wedge]
  simpa only [Diffeomorph.coe_toHomeomorph] using
    Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
      hΦ (fun y _ ↦ ⟨Φ.symm y, Φ.apply_symm_apply y⟩)

/-- **The Poincaré pairing intertwines restriction and extension by zero into the manifold.** For an
open subset `U` of an oriented boundaryless manifold `M` of dimension `k + l`, a de Rham class `x`
on `M` and a compactly supported class `y` on `U`, `⟨x, ext y⟩_M = ⟨x|_U, y⟩_U` for the orientation
restricted to `U`. -/
theorem poincarePairing_extendByZeroTop (o : Manifold.Orientation I M (Fin (k + l))) (U : Opens M)
    [SigmaCompactSpace U] (x : deRhamCohomology I M k)
    (y : compactlySupportedDeRhamCohomology I U l) :
    poincarePairing I M o x (compactlySupportedDeRhamCohomology.extendByZeroTop U l y) =
      poincarePairing I U (o.restrict U)
        (deRhamCohomology.map ((↑) : U → M) contMDiff_subtypeVal k x) y := by
  -- Pass to the open subset `⊤`, identified with `M` by the diffeomorphism `Φ`.
  let Φ : (⊤ : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop ⊤ rfl
  have hval : Φ ∘ Opens.inclusion (le_top : U ≤ ⊤) = Subtype.val :=
    funext fun _ ↦ Diffeomorph.ofTop_apply _
  rw [← poincarePairing_map_map (o.restrict ⊤) o Φ fun x ↦ by
      rw [Diffeomorph.coe_ofTop]
      exact o.isOrientationPreservingAt_restrict ⊤ x,
    ← compactlySupportedDeRhamCohomology.equivOfDiffeomorph_apply,
    compactlySupportedDeRhamCohomology.equivOfDiffeomorph_extendByZeroTop,
    poincarePairing_extendByZero, deRhamCohomology.map_map]
  simp only [hval]

/-- **Poincaré duality is invariant under orientation-preserving diffeomorphisms.** If
`Φ : M ≃ N` preserves the orientations `o` of `M` and `o'` of `N`, the Poincaré pairing of `M` is
bijective exactly when that of `N` is. -/
theorem bijective_poincarePairing_iff_of_diffeomorph
    (o : Manifold.Orientation I M (Fin (k + l))) (o' : Manifold.Orientation J N (Fin (k + l)))
    (Φ : M ≃ₘ⟮I, J⟯ N) (hΦ : ∀ x, o.IsOrientationPreservingAt o' Φ x) :
    Bijective (poincarePairing I M o) ↔ Bijective (poincarePairing J N o') := by
  set eA := deRhamCohomology.equivOfDiffeomorph Φ k with heA
  set eC := compactlySupportedDeRhamCohomology.equivOfDiffeomorph Φ l with heC
  have key : ⇑(poincarePairing I M o) =
      ⇑eC.symm.dualMap ∘ ⇑(poincarePairing J N o') ∘ ⇑eA.symm := by
    funext x
    refine LinearMap.ext fun y ↦ ?_
    rw [comp_apply, comp_apply, LinearEquiv.dualMap_apply, ← eA.apply_symm_apply x,
      ← eC.apply_symm_apply y, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, heA,
      heC, deRhamCohomology.equivOfDiffeomorph_apply,
      compactlySupportedDeRhamCohomology.equivOfDiffeomorph_apply]
    exact poincarePairing_map_map o o' Φ hΦ _ _
  rw [key, EquivLike.comp_bijective, EquivLike.bijective_comp]

end Diffeomorph

/-- **The integral of a wedge square depends only on the de Rham class**: on an oriented
boundaryless manifold of dimension `k + k`, compactly supported `k`-forms `φ` and `ψ` with
`φ` closed and `ψ - φ` exact satisfy `∫_M ψ ∧ ψ = ∫_M φ ∧ φ`. The primitive of `ψ - φ`
need not be compactly supported. For the curvature forms of two connections on a line bundle
over a closed four-manifold, this is the independence of `∫_M F ∧ F` from the connection. -/
theorem integralTopForm_wedge_self_eq_of_sub_mem_exactForms
    (o : Manifold.Orientation I M (Fin (k + k))) {φ ψ : SmoothForm I M ℝ k}
    (hφ : φ ∈ compactlySupportedClosedForms I M k)
    (hψ : ψ ∈ compactlySupportedForms I M k) (hψφ : ψ - φ ∈ exactForms I M k) :
    integralTopForm o (RoughForm.wedge ψ.val ψ.val) = integralTopForm o
        (RoughForm.wedge φ.val φ.val) := by
  rcases Nat.even_or_odd k with hk | hk
  · have hclosed : ψ ∈ closedForms I M k := by
      simpa using (closedForms I M k).add_mem (exactForms_le_closedForms I k hψφ)
        ((mem_compactlySupportedClosedForms I).mp hφ).2
    have hψc := (mem_compactlySupportedClosedForms I).mpr ⟨hψ, hclosed⟩
    -- Forms of even degree commute, so `ψ ∧ ψ - φ ∧ φ = (ψ - φ) ∧ ψ + (ψ - φ) ∧ φ`, which is
    -- compactly supported exact.
    have hsub : SmoothForm.wedge ψ ψ - SmoothForm.wedge φ φ =
        SmoothForm.wedge (ψ - φ) ψ + SmoothForm.wedge (ψ - φ) φ := by
      simp only [map_sub, LinearMap.sub_apply, SmoothForm.wedge_comm_of_even hk φ ψ]
      abel
    have hmk := (compactlySupportedDeRhamCohomology.mk_eq_mk_iff I (k + k)
      ⟨_, SmoothForm.wedge_mem_compactlySupportedClosedForms
        hclosed hψc⟩
      ⟨_, SmoothForm.wedge_mem_compactlySupportedClosedForms
        ((mem_compactlySupportedClosedForms I).mp hφ).2 hφ⟩).mpr <| by
        rw [hsub]
        exact add_mem (SmoothForm.wedge_mem_exactCompactlySupportedForms_of_left_mem hψφ hψc)
          (SmoothForm.wedge_mem_exactCompactlySupportedForms_of_left_mem hψφ hφ)
    simpa [SmoothForm.coe_wedge] using
      congrArg (compactlySupportedDeRhamCohomology.integral o) hmk
  · rw [RoughForm.wedge_self_of_odd hk, RoughForm.wedge_self_of_odd hk]

end TauCeti

namespace TauCeti.deRhamCohomology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [CompactSpace M] {n : ℕ}

/-- Integration `H^n_dR(M) → ℝ` on a compact oriented boundaryless manifold: on a compact manifold
de Rham cohomology is compactly supported de Rham cohomology, on which integration is defined. -/
def integral (o : Manifold.Orientation I M (Fin n)) : deRhamCohomology I M n →ₗ[ℝ] ℝ :=
  compactlySupportedDeRhamCohomology.integral o ∘ₗ (LinearEquiv.ofBijective _
    (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I n)).symm.toLinearMap

/-- Integration on de Rham cohomology extends integration on compactly supported de Rham
cohomology along the comparison map, which is bijective on a compact manifold. -/
@[simp]
theorem integral_toDeRhamCohomology (o : Manifold.Orientation I M (Fin n))
    (c : compactlySupportedDeRhamCohomology I M n) :
    integral o (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M n c) =
      compactlySupportedDeRhamCohomology.integral o c := by
  rw [integral, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.ofBijective_symm_apply_apply]

/-- The integral of the class of a closed top form on a compact manifold is the integral of the
form. -/
@[simp]
theorem integral_mk (o : Manifold.Orientation I M (Fin n)) (φ : closedForms I M n) :
    integral o (mk I n φ) = integralTopForm o φ.val.val := by
  -- On a compact manifold the closed form `φ` is a compactly supported closed form.
  let ψ : compactlySupportedClosedForms I M n :=
    ⟨φ.val, (mem_compactlySupportedClosedForms I).mpr
      ⟨by simp [compactlySupportedForms_eq_top], φ.property⟩⟩
  have hψ : compactlySupportedDeRhamCohomology.toDeRhamCohomology I M n
      (compactlySupportedDeRhamCohomology.mk I n ψ) = mk I n φ :=
    compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk I n ψ
  rw [← hψ, integral_toDeRhamCohomology, compactlySupportedDeRhamCohomology.integral_mk]

end TauCeti.deRhamCohomology
