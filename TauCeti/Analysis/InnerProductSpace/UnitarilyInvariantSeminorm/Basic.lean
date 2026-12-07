/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Module

/-!
# Unitarily invariant seminorms on rectangular linear maps

A seminorm `N` on the linear maps `E →ₗ[𝕜] F` between two inner product spaces is *unitarily
invariant* when `N (U A V) = N A` for all unitaries `U` of `F` and `V` of `E`, acting
independently on the target and the source. Square operators are the case `E = F`. Unitaries are
represented as linear isometric equivalences `F ≃ₗᵢ[𝕜] F` and `E ≃ₗᵢ[𝕜] E`. The structure
itself assumes neither finite-dimensionality nor boundedness: it is a seminorm on all algebraic
linear maps `E →ₗ[𝕜] F`.

When `E` and `F` are finite-dimensional, the operator norm, the Frobenius norm, the Ky Fan norms
and the nuclear norm are the standard examples; they are constructed in the neighbouring files
`OpNorm`, `Frobenius` and `KyFan` of this directory.

This file sets up the structure together with the elementary vocabulary for comparing its
values:

* the two-sided unitary orbit `U C V` of a map `C`, on which every unitarily invariant seminorm
  is constant; when `E` and `F` are finite-dimensional, the orbit of `C` consists exactly of the
  maps with the same singular values as `C`, so a unitarily invariant seminorm depends only on the
  singular values of its argument;
* the convex hull of the two-sided unitary orbit, on which every unitarily invariant seminorm is
  bounded by its value at `C`;
* finite orbit certificates, which write `X` as a combination `∑ᵢ aᵢ • Uᵢ C Vᵢ` of points of the
  orbit of `C`, and bound `N X` by the coefficient mass `∑ᵢ ‖aᵢ‖` times `N C`;
* transport of a unitarily invariant seminorm along isometric isomorphisms of the source and the
  target, and, for finite-dimensional `E` and `F`, to the adjoint maps;
* invariance under replacing an endomorphism `A` by its operator modulus `|A| = √(A† A)`, which
  has the same singular values as `A`.

## Main declarations

* `TauCeti.UnitarilyInvariantSeminorm`: seminorms on `E →ₗ[𝕜] F` invariant under unitaries of
  the source and of the target.
* `LinearMap.twoSidedUnitaryOrbit`: the set of maps `U C V` with `U`, `V` unitary.
* `LinearMap.mem_twoSidedUnitaryOrbit_iff_singularValues_eq`: two maps lie in the same orbit
  exactly when they have the same singular values.
* `TauCeti.UnitarilyInvariantSeminorm.map_eq_of_singularValues_eq`: a unitarily invariant
  seminorm is determined by the singular values of its argument.
* `LinearMap.twoSidedUnitaryOrbitHull`: the convex combinations of points of the orbit;
  `LinearMap.twoSidedUnitaryOrbitHull_eq_convexHull` identifies it with `convexHull ℝ` of the orbit
  whenever the latter makes sense.
* `LinearMap.twoSidedUnitaryOrbitHull_subset`: the orbit hull is the smallest set containing the
  orbit and closed under convex combinations.
* `TauCeti.UnitaryOrbitCertificate`: a representation `X = ∑ᵢ aᵢ • Uᵢ C Vᵢ`, with its
  coefficient mass `TauCeti.UnitaryOrbitCertificate.mass`.
* `TauCeti.UnitaryOrbitCertificate.apply_le_mass_mul`: `N X ≤ mass * N C`.
* `TauCeti.UnitaryOrbitCertificate.exists_mass_eq_one_of_mem_twoSidedUnitaryOrbitHull`: points of
  the orbit hull have certificates of mass one, so
  `TauCeti.UnitarilyInvariantSeminorm.map_le_of_mem_twoSidedUnitaryOrbitHull`: `N X ≤ N C` on the
  hull.
* `TauCeti.UnitarilyInvariantSeminorm.map_le_of_eigenvalues_mem_convexHull`: eigenvalue
  majorization between self-adjoint operators gives the inequality in every unitarily invariant
  seminorm.
* `TauCeti.UnitarilyInvariantSeminorm.arrowCongr`: transport along isometric isomorphisms of the
  source and the target.
* `TauCeti.UnitarilyInvariantSeminorm.compAdjoint`: the seminorm `B ↦ N B†` on the adjoint maps.
* `TauCeti.UnitarilyInvariantSeminorm.map_operatorAbs`: on endomorphisms, `N |A| = N A` for the
  operator modulus `|A| = √(A† A)`.
* `TauCeti.UnitarilyInvariantSeminorm.map_comp_starProjection_sub_starProjection_comp_le`: the
  checkerboard contraction `N (H P_U - P_V H) ≤ N H`; composing with an orthogonal projection on
  either side does not increase `N`
  (`TauCeti.UnitarilyInvariantSeminorm.map_starProjection_comp_le`,
  `TauCeti.UnitarilyInvariantSeminorm.map_comp_starProjection_le`).

## Source

The structure `UnitarilyInvariantSeminorm`, the two-sided unitary orbit and the finite orbit
certificates are adapted from the
[AIQ-Kitware DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization)
(`ForTauCeti/Analysis/InnerProductSpace/UnitarilyInvariantSeminorm/Basic.lean`).
Original copyright (c) 2026 Kitware, Inc.; Apache-2.0.

The checkerboard contraction was factored from the symmetric two-orientation proof adapted from
`ForTauCeti/Analysis/InnerProductSpace/SinTheta/Perturbation.lean` in the same formalization
(Apache-2.0; copyright 2026 Kitware, Inc.; Jon Crall, GPT-6).

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Section IV.2.
* L. Mirsky, *Symmetric gauge functions and unitarily invariant norms*, Quart. J. Math. Oxford
  Ser. (2) **11** (1960), 50–59.
-/

public section

open Module

variable {𝕜 E F E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [NormedAddCommGroup F']
  [InnerProductSpace 𝕜 F']

namespace LinearMap

/-- The **two-sided unitary orbit** of `C : E →ₗ[𝕜] F`: the maps `U ∘ C ∘ V` for unitaries `U`
of the target and `V` of the source. -/
def twoSidedUnitaryOrbit (C : E →ₗ[𝕜] F) : Set (E →ₗ[𝕜] F) :=
  {X | ∃ (U : F ≃ₗᵢ[𝕜] F) (V : E ≃ₗᵢ[𝕜] E), (U : F →ₗ[𝕜] F) ∘ₗ C ∘ₗ (V : E →ₗ[𝕜] E) = X}

theorem mem_twoSidedUnitaryOrbit {C X : E →ₗ[𝕜] F} :
    X ∈ C.twoSidedUnitaryOrbit ↔
      ∃ (U : F ≃ₗᵢ[𝕜] F) (V : E ≃ₗᵢ[𝕜] E), (U : F →ₗ[𝕜] F) ∘ₗ C ∘ₗ (V : E →ₗ[𝕜] E) = X :=
  Iff.rfl

theorem linearIsometryEquiv_comp_comp_mem_twoSidedUnitaryOrbit (C : E →ₗ[𝕜] F)
    (U : F ≃ₗᵢ[𝕜] F) (V : E ≃ₗᵢ[𝕜] E) :
    (U : F →ₗ[𝕜] F) ∘ₗ C ∘ₗ (V : E →ₗ[𝕜] E) ∈ C.twoSidedUnitaryOrbit :=
  ⟨U, V, rfl⟩

@[simp]
theorem self_mem_twoSidedUnitaryOrbit (C : E →ₗ[𝕜] F) : C ∈ C.twoSidedUnitaryOrbit :=
  ⟨.refl 𝕜 F, .refl 𝕜 E, rfl⟩

/-- Two-sided unitary orbits are equivalence classes: the orbit of any of its points is the whole
orbit. -/
theorem twoSidedUnitaryOrbit_eq_of_mem {C X : E →ₗ[𝕜] F} (h : X ∈ C.twoSidedUnitaryOrbit) :
    X.twoSidedUnitaryOrbit = C.twoSidedUnitaryOrbit := by
  obtain ⟨U, V, rfl⟩ := h
  ext Y
  constructor
  · rintro ⟨U', V', rfl⟩
    exact ⟨U.trans U', V'.trans V, by ext; simp⟩
  · rintro ⟨U', V', rfl⟩
    exact ⟨U.symm.trans U', V'.trans V.symm, by ext; simp⟩

/-- Maps in the same two-sided unitary orbit have the same singular values. -/
theorem singularValues_eq_of_mem_twoSidedUnitaryOrbit [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] {C X : E →ₗ[𝕜] F} (h : X ∈ C.twoSidedUnitaryOrbit) :
    X.singularValues = C.singularValues := by
  obtain ⟨U, V, rfl⟩ := h
  simp

/-- **Determination of the orbit by singular values.** Two maps between finite-dimensional inner
product spaces lie in the same two-sided unitary orbit exactly when they have the same singular
values. -/
theorem mem_twoSidedUnitaryOrbit_iff_singularValues_eq [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] {C X : E →ₗ[𝕜] F} :
    X ∈ C.twoSidedUnitaryOrbit ↔ X.singularValues = C.singularValues := by
  refine ⟨singularValues_eq_of_mem_twoSidedUnitaryOrbit, fun h ↦ ?_⟩
  -- Both maps are unitary multiples of the same rectangular diagonal map.
  obtain ⟨U, V, hC⟩ := C.exists_linearIsometryEquiv_eq_comp_toLin_comp
    (stdOrthonormalBasis 𝕜 E) (stdOrthonormalBasis 𝕜 F)
  obtain ⟨U', V', hX⟩ := X.exists_linearIsometryEquiv_eq_comp_toLin_comp
    (stdOrthonormalBasis 𝕜 E) (stdOrthonormalBasis 𝕜 F)
  rw [h] at hX
  refine ⟨U.symm.trans U', V'.trans V.symm, ?_⟩
  conv_lhs => rw [hC]
  rw [hX]
  ext x
  simp

/-! ### The convex hull of the two-sided unitary orbit -/

/-- The **convex hull of the two-sided unitary orbit** of `C`: the convex combinations
`∑ᵢ tᵢ • Xᵢ` of maps `Xᵢ` in the two-sided unitary orbit of `C`, with real weights `tᵢ ≥ 0`
summing to `1`. The weights act through `ℝ → 𝕜`: for a general `RCLike` field `𝕜` the space
`E →ₗ[𝕜] F` carries no `ℝ`-module instance to which `convexHull ℝ` could be applied. -/
def twoSidedUnitaryOrbitHull (C : E →ₗ[𝕜] F) : Set (E →ₗ[𝕜] F) :=
  {X | ∃ (n : ℕ) (t : Fin n → ℝ) (Y : Fin n → E →ₗ[𝕜] F), (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
    (∀ i, Y i ∈ C.twoSidedUnitaryOrbit) ∧ ∑ i, (t i : 𝕜) • Y i = X}

theorem mem_twoSidedUnitaryOrbitHull {C X : E →ₗ[𝕜] F} :
    X ∈ C.twoSidedUnitaryOrbitHull ↔
      ∃ (n : ℕ) (t : Fin n → ℝ) (Y : Fin n → E →ₗ[𝕜] F), (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
        (∀ i, Y i ∈ C.twoSidedUnitaryOrbit) ∧ ∑ i, (t i : 𝕜) • Y i = X :=
  Iff.rfl

theorem twoSidedUnitaryOrbit_subset_twoSidedUnitaryOrbitHull (C : E →ₗ[𝕜] F) :
    C.twoSidedUnitaryOrbit ⊆ C.twoSidedUnitaryOrbitHull :=
  fun X hX ↦ mem_twoSidedUnitaryOrbitHull.mpr
    ⟨1, fun _ ↦ 1, fun _ ↦ X, fun _ ↦ zero_le_one, by simp, fun _ ↦ hX, by simp⟩

@[simp]
theorem self_mem_twoSidedUnitaryOrbitHull (C : E →ₗ[𝕜] F) : C ∈ C.twoSidedUnitaryOrbitHull :=
  C.twoSidedUnitaryOrbit_subset_twoSidedUnitaryOrbitHull C.self_mem_twoSidedUnitaryOrbit

/-- When `F` is also a real vector space compatibly with its `𝕜`-structure (for instance when `𝕜`
is `ℝ` or `ℂ`), the orbit hull is the convex hull `convexHull ℝ` of the two-sided unitary orbit. -/
theorem twoSidedUnitaryOrbitHull_eq_convexHull [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (C : E →ₗ[𝕜] F) : C.twoSidedUnitaryOrbitHull = convexHull ℝ C.twoSidedUnitaryOrbit := by
  have hsmul (t : ℝ) (Y : E →ₗ[𝕜] F) : (t : 𝕜) • Y = t • Y := by
    ext x
    exact (RCLike.real_smul_eq_coe_smul t (Y x)).symm
  ext X
  rw [mem_twoSidedUnitaryOrbitHull, mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨n, t, Y, ht, htsum, hY, rfl⟩
    exact ⟨Fin n, inferInstance, t, Y, ht, htsum, hY, by simp only [hsmul]⟩
  · rintro ⟨ι, _, t, Y, ht, htsum, hY, rfl⟩
    let e := Fintype.equivFin ι
    refine ⟨Fintype.card ι, t ∘ e.symm, Y ∘ e.symm, fun i ↦ ht _, ?_, fun i ↦ hY _, ?_⟩
    · rw [← htsum]
      exact e.symm.sum_comp t
    · simp only [Function.comp_apply, hsmul]
      exact e.symm.sum_comp fun i ↦ t i • Y i

/-- The orbit hull depends only on the orbit: it is the same for every point of the orbit. -/
theorem twoSidedUnitaryOrbitHull_eq_of_mem {C X : E →ₗ[𝕜] F} (h : X ∈ C.twoSidedUnitaryOrbit) :
    X.twoSidedUnitaryOrbitHull = C.twoSidedUnitaryOrbitHull := by
  ext
  simp only [mem_twoSidedUnitaryOrbitHull, twoSidedUnitaryOrbit_eq_of_mem h]

/-- The orbit hull is convex: it is closed under convex combinations of two of its points. -/
theorem smul_add_smul_mem_twoSidedUnitaryOrbitHull {C X Y : E →ₗ[𝕜] F}
    (hX : X ∈ C.twoSidedUnitaryOrbitHull) (hY : Y ∈ C.twoSidedUnitaryOrbitHull) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a : 𝕜) • X + (b : 𝕜) • Y ∈ C.twoSidedUnitaryOrbitHull := by
  obtain ⟨n, t, X', ht, htsum, hX', rfl⟩ := mem_twoSidedUnitaryOrbitHull.mp hX
  obtain ⟨m, s, Y', hs, hssum, hY', rfl⟩ := mem_twoSidedUnitaryOrbitHull.mp hY
  refine mem_twoSidedUnitaryOrbitHull.mpr ⟨n + m, Fin.append (a • t) (b • s), Fin.append X' Y',
    fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · cases i using Fin.addCases <;> simp [mul_nonneg, *]
  · simp [Fin.sum_univ_add, ← Finset.mul_sum, htsum, hssum, hab]
  · cases i using Fin.addCases <;> simp [*]
  · simp [Fin.sum_univ_add, Finset.smul_sum, smul_smul]

/-- The orbit hull is invariant under unitaries of the source and of the target. -/
theorem linearIsometryEquiv_comp_comp_mem_twoSidedUnitaryOrbitHull {C X : E →ₗ[𝕜] F}
    (h : X ∈ C.twoSidedUnitaryOrbitHull) (U : F ≃ₗᵢ[𝕜] F) (V : E ≃ₗᵢ[𝕜] E) :
    (U : F →ₗ[𝕜] F) ∘ₗ X ∘ₗ (V : E →ₗ[𝕜] E) ∈ C.twoSidedUnitaryOrbitHull := by
  obtain ⟨n, t, Y, ht, htsum, hY, rfl⟩ := mem_twoSidedUnitaryOrbitHull.mp h
  refine mem_twoSidedUnitaryOrbitHull.mpr
    ⟨n, t, fun i ↦ (U : F →ₗ[𝕜] F) ∘ₗ Y i ∘ₗ (V : E →ₗ[𝕜] E), ht, htsum, fun i ↦ ?_, ?_⟩
  · rw [← twoSidedUnitaryOrbit_eq_of_mem (hY i)]
    exact (Y i).linearIsometryEquiv_comp_comp_mem_twoSidedUnitaryOrbit U V
  · ext x
    simp

/-- **Minimality of the orbit hull.** The orbit hull of `C` is contained in every set that contains
the two-sided unitary orbit of `C` and is closed under convex combinations of two of its points. -/
theorem twoSidedUnitaryOrbitHull_subset {C : E →ₗ[𝕜] F} {S : Set (E →ₗ[𝕜] F)}
    (hS : C.twoSidedUnitaryOrbit ⊆ S)
    (hconv : ∀ X ∈ S, ∀ Y ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : 𝕜) • X + (b : 𝕜) • Y ∈ S) :
    C.twoSidedUnitaryOrbitHull ⊆ S := by
  rintro _ ⟨n, t, Y, ht, htsum, hY, rfl⟩
  induction n with
  | zero => simp at htsum
  | succ n ih =>
    -- Split off the first point and rescale the remaining weights to sum to `1`.
    rw [Fin.sum_univ_succ] at htsum ⊢
    set s := ∑ i : Fin n, t i.succ
    have hs : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ ht _
    rcases hs.eq_or_lt with hs | hs
    · have ht' (i : Fin n) : t i.succ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ht _).mp hs.symm i (Finset.mem_univ _)
      have ht0 : t 0 = 1 := by simpa [← hs] using htsum
      simpa [ht', ht0] using hS (hY 0)
    · have hmem := ih (fun i ↦ t i.succ / s) (fun i ↦ Y i.succ) (fun i ↦ div_nonneg (ht _) hs.le)
        (by rw [← Finset.sum_div, div_self hs.ne']) fun i ↦ hY _
      convert hconv _ (hS (hY 0)) _ hmem (t 0) s (ht 0) hs.le htsum using 2
      simp only [Finset.smul_sum, smul_smul, RCLike.ofReal_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr hs.ne')]

/-- The orbit hull of a point of the orbit hull of `C` is contained in the orbit hull of `C`. -/
theorem twoSidedUnitaryOrbitHull_subset_of_mem {C X : E →ₗ[𝕜] F}
    (h : X ∈ C.twoSidedUnitaryOrbitHull) :
    X.twoSidedUnitaryOrbitHull ⊆ C.twoSidedUnitaryOrbitHull := by
  refine twoSidedUnitaryOrbitHull_subset (fun Y hY ↦ ?_)
    fun _ hX _ hY _ _ ha hb hab ↦ smul_add_smul_mem_twoSidedUnitaryOrbitHull hX hY ha hb hab
  obtain ⟨U, V, rfl⟩ := mem_twoSidedUnitaryOrbit.mp hY
  exact linearIsometryEquiv_comp_comp_mem_twoSidedUnitaryOrbitHull h U V

end LinearMap

namespace TauCeti

/-- A **unitarily invariant seminorm** on the linear maps `E →ₗ[𝕜] F`: a seminorm `N` with
`N (U ∘ A ∘ V) = N A` for every unitary `U` of the target `F` and every unitary `V` of the source
`E`, acting independently. Square operators are the case `E = F`. -/
structure UnitarilyInvariantSeminorm (𝕜 E F : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] extends Seminorm 𝕜 (E →ₗ[𝕜] F) where
  /-- Invariance under unitaries of the target and of the source. -/
  map_linearIsometryEquiv_comp_comp' (U : F ≃ₗᵢ[𝕜] F) (V : E ≃ₗᵢ[𝕜] E) (A : E →ₗ[𝕜] F) :
    toSeminorm ((U : F →ₗ[𝕜] F) ∘ₗ A ∘ₗ (V : E →ₗ[𝕜] E)) = toSeminorm A

namespace UnitarilyInvariantSeminorm

instance : FunLike (UnitarilyInvariantSeminorm 𝕜 E F) (E →ₗ[𝕜] F) ℝ where
  coe N := N.toFun
  coe_injective := by
    rintro ⟨N, _⟩ ⟨M, _⟩ h
    congr
    exact Seminorm.ext (congrFun h)

instance : SeminormClass (UnitarilyInvariantSeminorm 𝕜 E F) 𝕜 (E →ₗ[𝕜] F) where
  map_zero N := N.map_zero'
  map_add_le_add N := N.add_le'
  map_neg_eq_map N := N.neg'
  map_smul_eq_mul N := N.smul'

@[ext]
theorem ext {N M : UnitarilyInvariantSeminorm 𝕜 E F} (h : ∀ A, N A = M A) : N = M :=
  DFunLike.ext N M h

@[simp]
theorem coe_toSeminorm (N : UnitarilyInvariantSeminorm 𝕜 E F) : ⇑N.toSeminorm = N :=
  (rfl)

variable (N : UnitarilyInvariantSeminorm 𝕜 E F)

/-- **Unitary invariance**: `N (U ∘ A ∘ V) = N A` for unitaries `U` of the target and `V` of the
source. -/
theorem map_linearIsometryEquiv_comp_comp (U : F ≃ₗᵢ[𝕜] F) (V : E ≃ₗᵢ[𝕜] E)
    (A : E →ₗ[𝕜] F) : N ((U : F →ₗ[𝕜] F) ∘ₗ A ∘ₗ (V : E →ₗ[𝕜] E)) = N A :=
  N.map_linearIsometryEquiv_comp_comp' U V A

@[simp]
theorem map_linearIsometryEquiv_comp (U : F ≃ₗᵢ[𝕜] F) (A : E →ₗ[𝕜] F) :
    N ((U : F →ₗ[𝕜] F) ∘ₗ A) = N A := by
  convert N.map_linearIsometryEquiv_comp_comp U (.refl 𝕜 E) A using 2
  ext; simp

@[simp]
theorem map_comp_linearIsometryEquiv (V : E ≃ₗᵢ[𝕜] E) (A : E →ₗ[𝕜] F) :
    N (A ∘ₗ (V : E →ₗ[𝕜] E)) = N A := by
  convert N.map_linearIsometryEquiv_comp_comp (.refl 𝕜 F) V A using 2
  ext; simp

/-- A unitarily invariant seminorm is constant on each two-sided unitary orbit. -/
theorem map_eq_of_mem_twoSidedUnitaryOrbit {C X : E →ₗ[𝕜] F}
    (h : X ∈ C.twoSidedUnitaryOrbit) : N X = N C := by
  obtain ⟨U, V, rfl⟩ := h
  exact N.map_linearIsometryEquiv_comp_comp U V C

/-- **Determination by singular values.** On maps between finite-dimensional inner product spaces,
a unitarily invariant seminorm takes equal values at maps with the same singular values. -/
theorem map_eq_of_singularValues_eq [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    {A B : E →ₗ[𝕜] F} (h : A.singularValues = B.singularValues) : N A = N B :=
  N.map_eq_of_mem_twoSidedUnitaryOrbit
    (LinearMap.mem_twoSidedUnitaryOrbit_iff_singularValues_eq.mpr h)

/-! ### Transport along isometric isomorphisms -/

/-- The value of `N` on maps `E' →ₗ[𝕜] F'` read through isometric isomorphisms `E ≃ E'` and
`F ≃ F'`; `UnitarilyInvariantSeminorm.arrowCongr` packages it as an equivalence. -/
private noncomputable def transport (eE : E ≃ₗᵢ[𝕜] E') (eF : F ≃ₗᵢ[𝕜] F')
    (N : UnitarilyInvariantSeminorm 𝕜 E F) : UnitarilyInvariantSeminorm 𝕜 E' F' where
  toSeminorm := N.toSeminorm.comp
    (LinearEquiv.arrowCongr eE.toLinearEquiv eF.toLinearEquiv).symm.toLinearMap
  map_linearIsometryEquiv_comp_comp' U V A := by
    -- Conjugating `U` and `V` back to `F` and `E` turns `U ∘ A ∘ V` into a two-sided unitary
    -- multiple of the transported map.
    have h := N.map_linearIsometryEquiv_comp_comp (eF.trans (U.trans eF.symm))
      (eE.trans (V.trans eE.symm)) ((eF.symm : F' →ₗ[𝕜] F) ∘ₗ A ∘ₗ (eE : E →ₗ[𝕜] E'))
    rw [Seminorm.comp_apply, Seminorm.comp_apply, coe_toSeminorm]
    convert h using 2 <;> ext <;> simp

private theorem transport_apply (eE : E ≃ₗᵢ[𝕜] E') (eF : F ≃ₗᵢ[𝕜] F')
    (N : UnitarilyInvariantSeminorm 𝕜 E F) (A : E' →ₗ[𝕜] F') :
    transport eE eF N A = N ((eF.symm : F' →ₗ[𝕜] F) ∘ₗ A ∘ₗ (eE : E →ₗ[𝕜] E')) :=
  (rfl)

/-- **Transport** of unitarily invariant seminorms along isometric isomorphisms `eE : E ≃ E'` of
the sources and `eF : F ≃ F'` of the targets: `N` corresponds to the seminorm
`A ↦ N (eF⁻¹ ∘ A ∘ eE)` on `E' →ₗ[𝕜] F'`, which is again unitarily invariant. -/
noncomputable def arrowCongr (eE : E ≃ₗᵢ[𝕜] E') (eF : F ≃ₗᵢ[𝕜] F') :
    UnitarilyInvariantSeminorm 𝕜 E F ≃ UnitarilyInvariantSeminorm 𝕜 E' F' where
  toFun := transport eE eF
  invFun := transport eE.symm eF.symm
  left_inv N := by ext; rw [transport_apply, transport_apply]; congr 1; ext; simp
  right_inv N := by ext; rw [transport_apply, transport_apply]; congr 1; ext; simp

@[simp]
theorem arrowCongr_apply (eE : E ≃ₗᵢ[𝕜] E') (eF : F ≃ₗᵢ[𝕜] F') (A : E' →ₗ[𝕜] F') :
    arrowCongr eE eF N A = N ((eF.symm : F' →ₗ[𝕜] F) ∘ₗ A ∘ₗ (eE : E →ₗ[𝕜] E')) :=
  transport_apply eE eF N A

@[simp]
theorem arrowCongr_symm (eE : E ≃ₗᵢ[𝕜] E') (eF : F ≃ₗᵢ[𝕜] F') :
    (arrowCongr (𝕜 := 𝕜) eE eF).symm = arrowCongr eE.symm eF.symm :=
  (rfl)

/-- Transport along unitaries of the source and the target leaves every unitarily invariant
seminorm unchanged. -/
@[simp]
theorem arrowCongr_eq_self (U : E ≃ₗᵢ[𝕜] E) (V : F ≃ₗᵢ[𝕜] F) : arrowCongr U V N = N := by
  ext A
  rw [arrowCongr_apply, map_linearIsometryEquiv_comp_comp]

/-! ### Transport to the adjoint maps -/

section Adjoint

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- The **adjoint transport** of a unitarily invariant seminorm `N` on `E →ₗ[𝕜] F`: the seminorm
`B ↦ N B†` on `F →ₗ[𝕜] E`, again unitarily invariant. -/
noncomputable def compAdjoint : UnitarilyInvariantSeminorm 𝕜 F E where
  toSeminorm := N.toSeminorm.comp (LinearMap.adjoint (𝕜 := 𝕜) (E := F) (F := E)).toLinearMap
  map_linearIsometryEquiv_comp_comp' U V B := by
    rw [Seminorm.comp_apply, Seminorm.comp_apply]
    simpa [LinearMap.adjoint_comp, LinearMap.comp_assoc] using
      N.map_linearIsometryEquiv_comp_comp V.symm U.symm (LinearMap.adjoint B)

@[simp]
theorem compAdjoint_apply (B : F →ₗ[𝕜] E) : N.compAdjoint B = N (LinearMap.adjoint B) :=
  (rfl)

@[simp]
theorem compAdjoint_compAdjoint : N.compAdjoint.compAdjoint = N := by
  ext A
  simp

end Adjoint

/-! ### The operator modulus -/

/-- **Modulus invariance.** A unitarily invariant seminorm on the endomorphisms of a
finite-dimensional inner product space takes the same value at an endomorphism `A` and at its
modulus `|A| = √(A† A)`. -/
@[simp]
theorem map_operatorAbs [FiniteDimensional 𝕜 E] (N : UnitarilyInvariantSeminorm 𝕜 E E)
    (A : E →ₗ[𝕜] E) : N A.operatorAbs = N A :=
  N.map_eq_of_singularValues_eq A.singularValues_operatorAbs

/-! ### Orthogonal projections -/

/-- **Checkerboard contraction.** For any `H`, the off-diagonal difference
`H P_U - P_V H` has no larger unitarily invariant seminorm than `H`.
No symmetry, invariance or spectral-gap hypotheses on `H` are needed. -/
theorem map_comp_starProjection_sub_starProjection_comp_le
    (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (U : Submodule 𝕜 E) (V : Submodule 𝕜 F)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (H : E →ₗ[𝕜] F) :
    N (H ∘ₗ (U.starProjection : E →ₗ[𝕜] E) -
      (V.starProjection : F →ₗ[𝕜] F) ∘ₗ H) ≤ N H := by
  let JU : E ≃ₗᵢ[𝕜] E := U.reflection
  let JV : F ≃ₗᵢ[𝕜] F := V.reflection
  -- Two reflections turn the checkerboard into a difference of isometric multiples.
  have hdouble :
      (2 : 𝕜) • (H ∘ₗ (U.starProjection : E →ₗ[𝕜] E) -
          (V.starProjection : F →ₗ[𝕜] F) ∘ₗ H) =
        H ∘ₗ (JU : E →ₗ[𝕜] E) - (JV : F →ₗ[𝕜] F) ∘ₗ H := by
    ext x
    simp [JU, JV, Submodule.reflection_apply, LinearMap.comp_apply]
    module
  have hscaled :
      2 * N (H ∘ₗ (U.starProjection : E →ₗ[𝕜] E) -
          (V.starProjection : F →ₗ[𝕜] F) ∘ₗ H) ≤ 2 * N H := by
    calc
      _ = N ((2 : 𝕜) • (H ∘ₗ (U.starProjection : E →ₗ[𝕜] E) -
          (V.starProjection : F →ₗ[𝕜] F) ∘ₗ H)) := by
        simp only [map_smul_eq_mul, RCLike.norm_ofNat]
      _ = N (H ∘ₗ (JU : E →ₗ[𝕜] E) - (JV : F →ₗ[𝕜] F) ∘ₗ H) := by
        rw [hdouble]
      _ ≤ N (H ∘ₗ (JU : E →ₗ[𝕜] E)) + N (-((JV : F →ₗ[𝕜] F) ∘ₗ H)) := by
        simpa [sub_eq_add_neg] using
          map_add_le_add N (H ∘ₗ (JU : E →ₗ[𝕜] E))
            (-((JV : F →ₗ[𝕜] F) ∘ₗ H))
      _ = N H + N H := by
        rw [map_neg_eq_map N, N.map_comp_linearIsometryEquiv JU H,
          N.map_linearIsometryEquiv_comp JV H]
      _ = 2 * N H := by ring
  exact le_of_mul_le_mul_left hscaled (by norm_num : (0 : ℝ) < 2)

/-- Composing with an orthogonal projection on the left does not increase a unitarily invariant
seminorm. -/
theorem map_starProjection_comp_le (N : UnitarilyInvariantSeminorm 𝕜 E F) (U : Submodule 𝕜 F)
    [U.HasOrthogonalProjection] (A : E →ₗ[𝕜] F) :
    N ((U.starProjection : F →ₗ[𝕜] F) ∘ₗ A) ≤ N A := by
  have h := N.map_comp_starProjection_sub_starProjection_comp_le (⊥ : Submodule 𝕜 E) U A
  simpa [Submodule.starProjection_bot, map_neg_eq_map] using h

/-- Composing with an orthogonal projection on the right does not increase a unitarily invariant
seminorm. -/
theorem map_comp_starProjection_le (N : UnitarilyInvariantSeminorm 𝕜 E F) (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] (A : E →ₗ[𝕜] F) :
    N (A ∘ₗ (U.starProjection : E →ₗ[𝕜] E)) ≤ N A := by
  have h := N.map_comp_starProjection_sub_starProjection_comp_le U (⊥ : Submodule 𝕜 F) A
  simpa [Submodule.starProjection_bot] using h

end UnitarilyInvariantSeminorm

/-! ### Finite orbit certificates -/

/-- A **finite unitary orbit certificate** for `X` over `C`, indexed by a finite type `ι`: a
representation `X = ∑ᵢ aᵢ • Uᵢ ∘ C ∘ Vᵢ` of `X` as a linear combination of points of the
two-sided unitary orbit of `C`. Its coefficient mass `∑ᵢ ‖aᵢ‖` bounds every unitarily invariant
seminorm of `X` by the same seminorm of `C`
(`TauCeti.UnitaryOrbitCertificate.apply_le_mass_mul`). -/
@[ext]
structure UnitaryOrbitCertificate (ι : Type*) [Fintype ι] (C X : E →ₗ[𝕜] F) where
  /-- The coefficients `aᵢ`. -/
  coeff : ι → 𝕜
  /-- The unitaries `Uᵢ` of the target. -/
  left : ι → F ≃ₗᵢ[𝕜] F
  /-- The unitaries `Vᵢ` of the source. -/
  right : ι → E ≃ₗᵢ[𝕜] E
  /-- The representation `∑ᵢ aᵢ • Uᵢ ∘ C ∘ Vᵢ = X`. -/
  sum_smul_comp_comp_eq :
    ∑ i, coeff i • ((left i : F →ₗ[𝕜] F) ∘ₗ C ∘ₗ (right i : E →ₗ[𝕜] E)) = X

namespace UnitaryOrbitCertificate

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {C X : E →ₗ[𝕜] F}
  (c : UnitaryOrbitCertificate ι C X)

/-- The **coefficient mass** `∑ᵢ ‖aᵢ‖` of an orbit certificate. -/
noncomputable def mass : ℝ :=
  ∑ i, ‖c.coeff i‖

theorem mass_def : c.mass = ∑ i, ‖c.coeff i‖ :=
  (rfl)

theorem mass_nonneg : 0 ≤ c.mass :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- **Certificate bound**: if `X` has an orbit certificate over `C` of mass `m`, then
`N X ≤ m * N C` for every unitarily invariant seminorm `N`. -/
theorem apply_le_mass_mul (N : UnitarilyInvariantSeminorm 𝕜 E F) : N X ≤ c.mass * N C := by
  calc N X = N (∑ i, c.coeff i • ((c.left i : F →ₗ[𝕜] F) ∘ₗ C ∘ₗ (c.right i : E →ₗ[𝕜] E))) := by
        rw [c.sum_smul_comp_comp_eq]
    _ ≤ ∑ i, N (c.coeff i • ((c.left i : F →ₗ[𝕜] F) ∘ₗ C ∘ₗ (c.right i : E →ₗ[𝕜] E))) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ = c.mass * N C := by
        simp [mass_def, Finset.sum_mul, map_smul_eq_mul, N.map_linearIsometryEquiv_comp_comp]

/-- **Reindexing** an orbit certificate along an equivalence of its finite index types. -/
def reindex (e : ι ≃ κ) : UnitaryOrbitCertificate κ C X where
  coeff := c.coeff ∘ e.symm
  left := c.left ∘ e.symm
  right := c.right ∘ e.symm
  sum_smul_comp_comp_eq := (e.symm.sum_comp fun i ↦
    c.coeff i • ((c.left i : F →ₗ[𝕜] F) ∘ₗ C ∘ₗ (c.right i : E →ₗ[𝕜] E))).trans
      c.sum_smul_comp_comp_eq

@[simp]
theorem coeff_reindex (e : ι ≃ κ) (k : κ) : (c.reindex e).coeff k = c.coeff (e.symm k) :=
  (rfl)

@[simp]
theorem left_reindex (e : ι ≃ κ) (k : κ) : (c.reindex e).left k = c.left (e.symm k) :=
  (rfl)

@[simp]
theorem right_reindex (e : ι ≃ κ) (k : κ) : (c.reindex e).right k = c.right (e.symm k) :=
  (rfl)

@[simp]
theorem mass_reindex (e : ι ≃ κ) : (c.reindex e).mass = c.mass := by
  simp only [mass_def, coeff_reindex]
  exact e.symm.sum_comp fun i ↦ ‖c.coeff i‖

end UnitaryOrbitCertificate

/-- **Certificates from convex combinations.** Every point `X = ∑ᵢ tᵢ • Uᵢ C Vᵢ` of the convex hull
of the two-sided unitary orbit of `C` has an orbit certificate over `C` of mass one. -/
theorem UnitaryOrbitCertificate.exists_mass_eq_one_of_mem_twoSidedUnitaryOrbitHull
    {C X : E →ₗ[𝕜] F} (h : X ∈ C.twoSidedUnitaryOrbitHull) :
    ∃ (n : ℕ) (c : UnitaryOrbitCertificate (Fin n) C X), c.mass = 1 := by
  obtain ⟨n, t, Y, ht, htsum, hY, rfl⟩ := LinearMap.mem_twoSidedUnitaryOrbitHull.mp h
  choose U V hUV using fun i ↦ LinearMap.mem_twoSidedUnitaryOrbit.mp (hY i)
  refine ⟨n, ⟨fun i ↦ (t i : 𝕜), U, V, by simp only [hUV]⟩, ?_⟩
  simp [mass_def, abs_of_nonneg (ht _), htsum]

/-- A unitarily invariant seminorm is bounded on the convex hull of the two-sided unitary orbit of
`C` by its value at `C`. -/
theorem UnitarilyInvariantSeminorm.map_le_of_mem_twoSidedUnitaryOrbitHull
    (N : UnitarilyInvariantSeminorm 𝕜 E F) {C X : E →ₗ[𝕜] F}
    (h : X ∈ C.twoSidedUnitaryOrbitHull) : N X ≤ N C := by
  obtain ⟨n, c, hc⟩ := UnitaryOrbitCertificate.exists_mass_eq_one_of_mem_twoSidedUnitaryOrbitHull h
  simpa [hc] using c.apply_le_mass_mul N

/-- **Eigenvalue majorization gives the norm inequality.** If `P` and `H` are self-adjoint and
the eigenvalues of `P` lie in the convex hull of the rearrangements of the eigenvalues of `H`,
then `N P ≤ N H` for every unitarily invariant seminorm `N`. -/
theorem UnitarilyInvariantSeminorm.map_le_of_eigenvalues_mem_convexHull
    [FiniteDimensional 𝕜 E] (N : UnitarilyInvariantSeminorm 𝕜 E E)
    {P H : E →ₗ[𝕜] E} (hP : P.IsSymmetric) (hH : H.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)
    (h : hP.eigenvalues hn ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ hH.eigenvalues hn ∘ σ)) :
    N P ≤ N H := by
  obtain ⟨κ, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 h
  choose τ hτ using hz
  -- `U k` maps the eigenvector of `H` for `λ (τ k j)` to the eigenvector of `P` for `μ j`.
  let U : κ → E ≃ₗᵢ[𝕜] E := fun k ↦
    (hH.eigenvectorBasis hn).equiv (hP.eigenvectorBasis hn) (τ k).symm
  have hU (k : κ) (j : Fin n) :
      ((U k : E →ₗ[𝕜] E) ∘ₗ H ∘ₗ ((U k).symm : E →ₗ[𝕜] E)) (hP.eigenvectorBasis hn j) =
        (hH.eigenvalues hn (τ k j) : 𝕜) • hP.eigenvectorBasis hn j := by
    simp [U, hH.apply_eigenvectorBasis]
  have hμ (j : Fin n) : ∑ k, w k * hH.eigenvalues hn (τ k j) = hP.eigenvalues hn j := by
    simpa [← hτ] using congrFun hsum j
  let c : UnitaryOrbitCertificate κ H P :=
    { coeff := fun k ↦ (w k : 𝕜)
      left := U
      right := fun k ↦ (U k).symm
      sum_smul_comp_comp_eq := (hP.eigenvectorBasis hn).toBasis.ext fun j ↦ by
        rw [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply, hP.apply_eigenvectorBasis, ← hμ]
        simp only [LinearMap.smul_apply, hU, smul_smul, ← Finset.sum_smul]
        simp only [RCLike.ofReal_sum, RCLike.ofReal_mul] }
  have hc : c.mass = 1 := by
    simp [c, UnitaryOrbitCertificate.mass_def, abs_of_nonneg (hw₀ _), hw₁]
  simpa [hc] using c.apply_le_mass_mul N

end TauCeti
