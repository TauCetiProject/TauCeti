/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Liouville.ContactType
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Symplectic.Manifold.Rescale

/-!
# Liouville domains

A **Liouville domain** is a compact exact symplectic manifold with boundary whose Liouville vector
field points outwards along the boundary. Here it is a compact domain `W` with smooth boundary
in the interior of an ambient manifold `M`, carrying a nondegenerate two-form `ω` and a primitive
`α`, `dα = ω` (`TauCeti.IsLiouvilleDomain`):

* the smooth vector field `Z` with `ι_Z ω = α`, the **Liouville field** of `α`, exists;
* `W = {f ≤ c}` for a continuous function `f`, smooth at the points of the level `f⁻¹(c)`, with
  `df(Z) > 0` along that level.

The last condition says that `Z` points strictly outwards along `f⁻¹(c)`, and makes `c` a regular
value of `f`. So `f⁻¹(c)` is a smooth hypersurface, and it is the boundary of `W`: on a manifold
without boundary, the frontier of `W` is exactly the level
(`TauCeti.frontier_setOf_le_eq_of_mvfderiv_pos`). The primitive is part of the data, as for
hypersurfaces of contact type, and the ambient form `ω` is then symplectic
(`TauCeti.IsLiouvilleDomain.isSymplectic`). Since `ω` is smooth and closed, the Liouville field
of `α` is a Liouville vector field of `ω`, `L_Z ω = ω`
(`TauCeti.IsLiouvilleDomain.isLiouvilleVectorField`, from
`TauCeti.isLiouvilleVectorField_mextDeriv_of_interior_eq`).

The boundary of a Liouville domain, with the atlas of a regular level, is a hypersurface of
restricted contact type with primitive `α`
(`TauCeti.IsLiouvilleDomain.exists_isRestrictedContactType`). The basic example is the unit
codisc bundle of a compact Riemannian manifold, with the canonical symplectic form and the
primitive `-λ` of the cotangent bundle
(`TauCeti.CotangentBundle.isLiouvilleDomain_codiscBundle`).

## Main definitions

* `TauCeti.IsLiouvilleDomain`: a compact domain whose boundary is crossed outwards by the
  Liouville field of an explicit primitive of a nondegenerate form.

## Main results

* `TauCeti.IsLiouvilleDomain.isSymplectic`: the ambient form is symplectic.
* `TauCeti.IsLiouvilleDomain.mextDeriv_hamiltonianVectorField`: `ι_{X_F} dα = dF` for the
  Hamiltonian vector field `X_F` of `ω`.
* `TauCeti.IsLiouvilleDomain.isLiouvilleVectorField`: the Liouville field of `α` is a Liouville
  vector field of `ω`.
* `TauCeti.IsLiouvilleDomain.exists_sublevel_of_interior_eq`: every vector field `Z` with
  `ι_Z ω = α` points strictly out of a Liouville domain along its boundary.
* `TauCeti.isLiouvilleDomain_smul_iff`: rescaling the form and its primitive by a nonzero constant
  does not change the Liouville domains.
* `TauCeti.IsLiouvilleDomain.finiteDimensional`: a manifold with a nonempty Liouville domain is
  finite-dimensional.
* `TauCeti.IsLiouvilleDomain.exists_isRestrictedContactType`: the boundary is a regular level of
  a defining function, and is of restricted contact type.
* `TauCeti.not_isLiouvilleDomain_neg_of_mextDeriv_eq`: if `dα = ω`, then `-α` is not the primitive
  of any Liouville domain for `ω`.

## References

* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Section 11.1 (Liouville domains).
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Liouville domains and their completions).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.2.
-/

public section

open Bundle Module Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {Z : (x : M) → TangentSpace I x}

/-- A subset `W` of a manifold `M` is a **Liouville domain** for the smooth two-form `ω`, with
primitive `α`, when `ω` is nondegenerate, `dα = ω`, `W` is compact and lies in the interior of
`M`, and the Liouville field of `α` points strictly outwards along the boundary of `W`: some smooth
vector field `Z` with `ι_Z ω = α` and some continuous function `f` and value `c` satisfy
`W = {f ≤ c}`, with `f` smooth and `df(Z) > 0` at every point of the level `f⁻¹(c)`. The
nondegeneracy of `ω` makes `Z` unique, and the condition along `f⁻¹(c)` makes `c` a regular value
of `f`, so that `W` is a compact domain with smooth boundary `f⁻¹(c)`. -/
structure IsLiouvilleDomain (ω : SmoothTwoForm I M) (α : SmoothForm I M ℝ 1) (W : Set M) :
    Prop where
  /-- The two-form of a Liouville domain is nondegenerate. -/
  isNondegenerate : ω.IsNondegenerate
  /-- The one-form of a Liouville domain is a primitive of its two-form. -/
  mextDeriv_eq : mextDeriv α.val = ω.val
  /-- A Liouville domain is compact. -/
  isCompact : IsCompact W
  /-- A Liouville domain lies in the interior of the ambient manifold. -/
  subset_interior : W ⊆ I.interior M
  /-- The Liouville field of the primitive points strictly outwards along the boundary, the level
  `f⁻¹(c)` of a continuous function `f` with `W = {f ≤ c}` that is smooth along the level. -/
  exists_liouville_outward : ∃ Z : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) ∧ RoughForm.interior Z ω.val = α.val ∧
      ∃ (f : M → ℝ) (c : ℝ), Continuous f ∧ W = {x | f x ≤ c} ∧
        ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) (⊤ : ℕ∞) f x ∧ 0 < mvfderiv I f x (Z x)

namespace IsLiouvilleDomain

/-- **The ambient form of a Liouville domain is symplectic**: it is nondegenerate by definition,
and closed because it is exact. -/
theorem isSymplectic (h : IsLiouvilleDomain ω α W) : ω.IsSymplectic where
  isClosed := by rw [SmoothForm.isClosed_def, ← h.mextDeriv_eq, SmoothForm.mextDeriv_mextDeriv]
  isNondegenerate := h.isNondegenerate

/-- For a Liouville domain with primitive `α`, the Hamiltonian vector field `X_F` of `ω`
satisfies `ι_{X_F} dα = dF`, written as `dα(v, X_F) = -dF(v)`. -/
theorem mextDeriv_hamiltonianVectorField [FiniteDimensional ℝ E] (h : IsLiouvilleDomain ω α W)
    (F : M → ℝ) (x : M) (v : TangentSpace I x) :
    mextDeriv α.val x ![v, ω.hamiltonianVectorField F x] = -mvfderiv I F x v := by
  rw [h.mextDeriv_eq, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_swap,
    h.isNondegenerate.eval₂_hamiltonianVectorField]

/-- A Liouville domain is closed, as a sublevel set of a continuous function. -/
theorem isClosed (h : IsLiouvilleDomain ω α W) : IsClosed W := by
  obtain ⟨-, -, -, f, c, hf, rfl, -⟩ := h.exists_liouville_outward
  exact isClosed_le hf continuous_const

/-- **The Liouville field of a Liouville domain is smooth**: the vector field `Z` with
`ι_Z ω = α`, unique since `ω` is nondegenerate, is a smooth section of the tangent bundle. -/
theorem contMDiff_of_interior_eq (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) := by
  obtain ⟨Z', hZ's, hZ', -⟩ := h.exists_liouville_outward
  rwa [h.isNondegenerate.interior_injective (hZ.trans hZ'.symm)]

/-- **The Liouville field of a Liouville domain is a Liouville vector field** of the ambient form,
`L_Z ω = ω`: the form is exact, `ω = dα`, and `ι_Z dα = α`. -/
theorem isLiouvilleVectorField (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) : IsLiouvilleVectorField ω.val Z := by
  have := isLiouvilleVectorField_mextDeriv_of_interior_eq (α.isSmoothForm.of_le (by simp))
    ((h.contMDiff_of_interior_eq hZ).mdifferentiable (by simp)) (by rw [h.mextDeriv_eq, hZ])
  rwa [h.mextDeriv_eq] at this

/-- **The Liouville field points out of a Liouville domain.** If `ι_Z ω = α`, then `W = {f ≤ c}`
for a continuous function `f`, smooth along the level `f⁻¹(c)`, with `df(Z) > 0` there. -/
theorem exists_sublevel_of_interior_eq (h : IsLiouvilleDomain ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    ∃ (f : M → ℝ) (c : ℝ), Continuous f ∧ W = {x | f x ≤ c} ∧
      ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) (⊤ : ℕ∞) f x ∧ 0 < mvfderiv I f x (Z x) := by
  obtain ⟨Z', -, hZ', hout⟩ := h.exists_liouville_outward
  rwa [h.isNondegenerate.interior_injective (hZ.trans hZ'.symm)]

/-- **Rescaling a Liouville domain.** A Liouville domain for `ω` with primitive `α` is one for `c ω`
with primitive `c α`, for every real number `c ≠ 0`, also negative: the Liouville field is the
same. -/
theorem smul (h : IsLiouvilleDomain ω α W) {c : ℝ} (hc : c ≠ 0) :
    IsLiouvilleDomain (c • ω) (c • α) W := by
  obtain ⟨Z, hZ, hZα, hout⟩ := h.exists_liouville_outward
  refine ⟨h.isNondegenerate.smul c hc, ?_, h.isCompact, h.subset_interior, Z, hZ, ?_, hout⟩
  · rw [← mextDerivₗ_apply, map_smul, Submodule.coe_smul, mextDerivₗ_apply, h.mextDeriv_eq,
      Submodule.coe_smul]
  · rw [Submodule.coe_smul, Submodule.coe_smul, RoughForm.interior_smul, hZα]

/-- **A manifold with a nonempty Liouville domain is finite-dimensional**: the domain is a compact
regular sublevel set. -/
theorem finiteDimensional [T2Space M] [I.Boundaryless] (h : IsLiouvilleDomain ω α W)
    (hW : W.Nonempty) : FiniteDimensional ℝ E := by
  obtain ⟨Z, -, -, f, c, hf, rfl, hfc⟩ := h.exists_liouville_outward
  have := hW.to_subtype
  -- The positive number `df(Z)` is a nonzero value of the differential of `f`.
  have hreg : IsRegularValue I 𝓘(ℝ) f c := isRegularValue_iff.2 fun x hx ↦
    isRegularPoint_iff_mvfderiv_ne_zero.2 fun h0 ↦ (hfc x hx).2.ne' (by simp [h0])
  exact finiteDimensional_of_isCompact_sublevel hf h.isCompact hreg

/-- **The boundary of a Liouville domain is of restricted contact type.** On a finite-dimensional
manifold without boundary, a Liouville domain `W` is the sublevel set `{f ≤ c}` of a function `f`,
`C¹` along the level `f⁻¹(c)`, of which `c` is a regular value; the frontier of `W` is exactly the
level; and the level, with its atlas `TauCeti.regularLevelChartedSpace`, is a hypersurface
of restricted contact type for the primitive `α`. -/
theorem exists_isRestrictedContactType [I.Boundaryless] [FiniteDimensional ℝ E]
    (h : IsLiouvilleDomain ω α W) :
    ∃ (f : M → ℝ) (c : ℝ) (hf : ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) 1 f x)
      (hreg : IsRegularValue I 𝓘(ℝ) f c), W = {x | f x ≤ c} ∧ frontier W = {x | f x = c} ∧
        letI := regularLevelChartedSpace (n := finrank ℝ E - 1) hf hreg (by rw [finrank_self])
        IsRestrictedContactType 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ) ω.val α.val
          (Subtype.val : {x : M // f x = c} → M) := by
  obtain ⟨Z, hZ, hZα, f, c, hfc, rfl, hf⟩ := h.exists_liouville_outward
  have hf1 : ∀ x, f x = c → ContMDiffAt I 𝓘(ℝ) 1 f x := fun x hx ↦ (hf x hx).1.of_le (by simp)
  -- The positive number `df(Z)` is a nonzero value of the differential of `f`.
  have hreg : IsRegularValue I 𝓘(ℝ) f c := isRegularValue_iff.2 fun x hx ↦
    isRegularPoint_iff_mvfderiv_ne_zero.2 fun h0 ↦ (hf x hx).2.ne' (by simp [h0])
  refine ⟨f, c, hf1, hreg, rfl, frontier_setOf_le_eq_of_mvfderiv_pos hfc
    (fun x hx ↦ (hf x hx).2), ?_⟩
  let := regularLevelChartedSpace (n := finrank ℝ E - 1) hf1 hreg (by rw [finrank_self])
  -- `mvfderiv` is `mfderiv` read in `ℝ`, so `df(Z) > 0` is transversality to the level.
  exact isRestrictedContactType_iff.2 ⟨h.mextDeriv_eq, Z, hZ, hZα,
    (isTransverseAlong_coe_scalarRegularLevel_iff hf1 hreg).2 fun x hx ↦ by
      rw [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
        NormedSpace.fromTangentSpace_symm_apply]
      exact (hf x hx).2.ne'⟩

end IsLiouvilleDomain

/-- For a constant `c ≠ 0`, `W` is a Liouville domain for `c ω` with primitive `c α` exactly when it
is one for `ω` with primitive `α`. -/
@[simp]
theorem isLiouvilleDomain_smul_iff {c : ℝ} (hc : c ≠ 0) :
    IsLiouvilleDomain (c • ω) (c • α) W ↔ IsLiouvilleDomain ω α W :=
  ⟨fun h ↦ by simpa [smul_smul, hc] using h.smul (inv_ne_zero hc), fun h ↦ h.smul hc⟩

/-- `W` is a Liouville domain for `-ω` with primitive `-α` exactly when it is one for `ω` with
primitive `α`. -/
@[simp]
theorem isLiouvilleDomain_neg_iff : IsLiouvilleDomain (-ω) (-α) W ↔ IsLiouvilleDomain ω α W := by
  rw [← neg_one_smul ℝ ω, ← neg_one_smul ℝ α, isLiouvilleDomain_smul_iff (by simp)]

/-- **The sign of the primitive matters.** If `dα = ω` for a two-form `ω` on a nonempty manifold of
positive dimension, then no set is a Liouville domain for `ω` with the primitive `-α`: its
differential is `-ω`, which is not `ω` since the two-form of a Liouville domain is
nondegenerate. -/
theorem not_isLiouvilleDomain_neg_of_mextDeriv_eq [Nonempty M] [Nontrivial E]
    (hα : mextDeriv α.val = ω.val) (W : Set M) :
    ¬ IsLiouvilleDomain ω (-α) W := by
  intro h
  have hneg := h.mextDeriv_eq
  rw [NegMemClass.coe_neg, mextDeriv_neg, hα] at hneg
  -- Some tangent vector `v ≠ 0` pairs nontrivially with some `w`, which contradicts `-ω = ω`.
  set x := Classical.arbitrary M
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x, v ≠ 0 := exists_ne (0 : E)
  obtain ⟨w, hw⟩ : ∃ w, SmoothBundleForm.eval₂ ω x v w ≠ 0 := by
    by_contra! h0
    exact hv (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 h.isNondegenerate x v h0)
  have hvw := congrArg (fun φ ↦ φ x ![v, w]) hneg
  simp only [Pi.neg_apply, _root_.neg_apply] at hvw
  rw [SmoothBundleForm.eval₂_apply] at hw
  exact hw (by linarith)

end TauCeti
