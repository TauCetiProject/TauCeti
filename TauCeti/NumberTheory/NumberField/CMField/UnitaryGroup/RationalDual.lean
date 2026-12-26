/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.Algebra.Module.Lattice
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.TraceDual.Bound
import TauCeti.NumberTheory.NumberField.Discriminant.TraceDual.Pairing
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Length bounds for the trace dual of a rational Hermitian frame lattice

For a frame of any signs and an element `d` of the different, `d` carries the trace dual of the
frame lattice into the frame lattice
(`TauCeti.FramedHermitianSpace.smul_mem_lattice_of_mem_traceForm_dualSubmodule`). Hence, for an
integer `N` in the different, nonzero vectors of the Euclidean dual of the frame lattice in trace
coordinates have length at least `√2 λ(V) / N`, where `λ(V)` is the first minimum
(`TauCeti.FramedHermitianSpace.le_norm_of_mem_dual_map_traceCoords_lattice`). For a nonzero
`d` in the different, nonzero vectors of the Euclidean dual of `d⁻¹ Λ_V` in trace coordinates
have length at least `√2 λ(V)`
(`TauCeti.FramedHermitianSpace.le_norm_of_mem_dual_map_traceCoords_inv_smul_lattice`).

For a definite frame, nonzero vectors of the Euclidean dual of a lattice in trace coordinates
are bounded below in two ways.

* `TauCeti.FramedHermitianSpace.one_le_mul_norm_traceCoords_sq_of_mem_dual`: for the frame
  lattice and a positive integer `N` in the different, the squared length is at least `1 / N`.
* `FramedHermitianSpace.finrank_mul_discr_sq_mul_relIndex_rpow_neg_inv_le_norm_sq_of_mem_dual`:
  for any `𝓞 E`-lattice `L` spanning `E^n`, the squared length is at least
  `[E : ℚ] · (|disc E|² [L∨ : L ∩ L∨])^(−1/[E : ℚ])`, where `L∨` is the Hermitian dual of `L`
  (`TauCeti.FramedHermitianSpace.gramDual`). This transports
  `LinearMap.finrank_mul_discr_sq_mul_relIndex_rpow_neg_inv_le_trace_apply_self` to the Euclidean
  dual, using that the Gram matrix is positive definite at every complex embedding
  (`TauCeti.FramedHermitianSpace.posDef_map_gram`).

The Hermitian dual of `L` lies in its trace dual
(`TauCeti.FramedHermitianSpace.gramDual_le_traceForm_dualSubmodule`), so for a full lattice the
index `[L∨ : L ∩ L∨]` is finite (`TauCeti.FramedHermitianSpace.relIndex_gramDual_ne_zero`), even
when `L` is not integral. The discriminant carries the trace dual into the Hermitian dual,
so the latter is itself a full lattice (`TauCeti.FramedHermitianSpace.isFullLattice_gramDual`).

The three results for frames of any signs follow `New.Space.smul_mem_baseLattice_of_trace_int` and
`New.Space.firstMinimum_le_norm_of_inner_int` in
`src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean)
at `bc0e48a9c6` (Apache 2.0, descended from lsernau/grh-lean).

The two definite bounds are the dual-side input of the short-basis argument of
`New.Space.exists_short_basis_stdSpace` in
`grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC); the formalization of those two bounds is independent
of that code.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped ComplexOrder NumberField.AdeleRing nonZeroDivisors Pointwise RealInnerProductSpace

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- Multiplying an element of the trace dual by an element of the different places it in the
Hermitian dual. This holds for any submodule and any frame signs. -/
theorem smul_mem_gramDual_of_mem_traceForm_dualSubmodule {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (L : Submodule (𝓞 E) (ι → E)) {d : E}
    (hd : d ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) {x : ι → E}
    (hx : x ∈ V.traceForm.dualSubmodule (L.restrictScalars ℤ)) : d • x ∈ V.gramDual L := by
  rw [V.gramDual_def]
  refine V.gramForm.smul_mem_dualSubmodule_of_forall_trace_mem (fun z hz ↦ ?_) ?_
  · rw [LinearMap.BilinForm.mem_dualSubmodule] at hx
    obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hx z hz)
    exact ⟨k, by rw [hk, V.traceForm_apply, V.gramForm_apply]⟩
  · exact ((complexConj E).restrictScalars ℚ).apply_mem_coeIdeal_differentIdeal_iff.mpr hd

/-- For a frame of any signs, an element `d` of the different carries the trace dual of `Λ_V`
into `Λ_V`: it carries the trace dual into the Hermitian dual, which equals `Λ_V`. -/
theorem smul_mem_lattice_of_mem_traceForm_dualSubmodule {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) {d : E}
    (hd : d ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) {x : ι → E}
    (hx : x ∈ V.traceForm.dualSubmodule (V.lattice.restrictScalars ℤ)) : d • x ∈ V.lattice :=
  V.gramDual_lattice.le (V.smul_mem_gramDual_of_mem_traceForm_dualSubmodule V.lattice hd hx)

/-- If an integer `N` lies in the different of `E`, every nonzero vector of the Euclidean dual of
the trace-coordinate image of `Λ_V` has length at least `√2 λ(V) / N`. -/
theorem le_norm_of_mem_dual_map_traceCoords_lattice {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) {N : ℕ}
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {u : EuclideanSpace ℂ (ι × InfinitePlace E)}
    (hu : u ∈ ZLattice.dual ((V.lattice.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ)))
    (hu₀ : u ≠ 0) :
    √2 * V.firstMinimum / N ≤ ‖u‖ := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  rw [V.dual_map_traceCoords _
    (Submodule.IsFullLattice.span_eq_top (M := V.lattice.restrictScalars ℤ))] at hu
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
  have hx₀ : x ≠ 0 := by
    rintro rfl
    exact hu₀ (map_zero _)
  have hNx := V.smul_mem_lattice_of_mem_traceForm_dualSubmodule
    (by simpa using FractionalIdeal.mem_coeIdeal_of_mem (𝓞 E)⁰ hNd) hx
  rw [Nat.cast_smul_eq_nsmul] at hNx
  have hlen := V.firstMinimum_le_vectorLength hNx (smul_ne_zero hN.ne' hx₀)
  rw [vectorLength_nsmul] at hlen
  rw [LinearMap.restrictScalars_apply, norm_signedTraceCoords, div_le_iff₀ (by positivity),
    mul_assoc]
  gcongr
  linarith

/-- For a frame of any signs and a unit `d` of `E` in the different, every nonzero vector of the
Euclidean dual of the trace-coordinate image of `d⁻¹ Λ_V` has length at least `√2 λ(V)`. -/
theorem le_norm_of_mem_dual_map_traceCoords_inv_smul_lattice {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) {d : Eˣ}
    (hd : (d : E) ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))
    {u : EuclideanSpace ℂ (ι × InfinitePlace E)}
    (hu : u ∈ ZLattice.dual ((d⁻¹ • V.lattice.restrictScalars ℤ).map
      (V.traceCoords.restrictScalars ℤ)))
    (hu₀ : u ≠ 0) :
    √2 * V.firstMinimum ≤ ‖u‖ := by
  have : (d⁻¹ • V.lattice.restrictScalars ℤ).IsFullLattice ℚ :=
    Submodule.IsFullLattice.pointwise_smul _ _
  rw [V.dual_map_traceCoords _
    (Submodule.IsFullLattice.span_eq_top (M := d⁻¹ • V.lattice.restrictScalars ℤ))] at hu
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
  have hx₀ : x ≠ 0 := by
    rintro rfl
    exact hu₀ (map_zero _)
  -- `x` pairs integrally with `d⁻¹ Λ_V`, so `(conj d)⁻¹ x` pairs integrally with `Λ_V`.
  have hdual : (complexConj E d)⁻¹ • x ∈
      V.traceForm.dualSubmodule (V.lattice.restrictScalars ℤ) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule] at hx ⊢
    intro y hy
    convert hx (d⁻¹ • y) (Submodule.smul_mem_pointwise_smul _ _ _ hy) using 1
    simp [traceForm_apply, Units.smul_def, mulVec_smul, dotProduct_smul, smul_eq_mul]
  -- The element `conj d` of the different carries it back to `x`, which lies in `Λ_V`.
  have hmem := V.smul_mem_lattice_of_mem_traceForm_dualSubmodule
    (((complexConj E).restrictScalars ℚ).apply_mem_coeIdeal_differentIdeal_iff.mpr hd) hdual
  rw [AlgEquiv.restrictScalars_apply,
    smul_inv_smul₀ ((map_ne_zero (complexConj E)).2 d.ne_zero)] at hmem
  rw [LinearMap.restrictScalars_apply, norm_signedTraceCoords]
  gcongr
  exact V.firstMinimum_le_vectorLength hmem hx₀

/-- For a definite frame, if a positive integer `N` lies in the different, every nonzero vector
whose trace coordinates lie in the dual of the trace-coordinate lattice has squared
trace-coordinate length at least `1 / N`. -/
theorem one_le_mul_norm_traceCoords_sq_of_mem_dual
    (W : FramedHermitianSpace E (1 : ι → ℤˣ)) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {x : ι → E} (hx₀ : x ≠ 0)
    (hx : W.traceCoords x ∈ ZLattice.dual
      ((W.lattice.restrictScalars ℤ).map (W.traceCoords.restrictScalars ℤ))) :
    1 ≤ (N : ℝ) * ‖W.traceCoords x‖ ^ 2 := by
  have hNx : (N : E) • x ∈ W.lattice := W.smul_mem_lattice_of_mem_traceForm_dualSubmodule
    (by simpa using FractionalIdeal.mem_coeIdeal_of_mem (𝓞 E)⁰ hN)
    ((W.signedTraceCoords_mem_dual_iff (W.lattice.restrictScalars ℤ) x).mp
      (by simpa only [signedTraceCoords_one] using hx))
  obtain ⟨k, hk⟩ := ZLattice.mem_dual.mp hx (W.traceCoords ((N : E) • x))
    (Submodule.mem_map_of_mem hNx)
  have heq : ⟪W.traceCoords x, W.traceCoords ((N : E) • x)⟫ =
      (N : ℝ) * ‖W.traceCoords x‖ ^ 2 := by
    simp only [Nat.cast_smul_eq_nsmul, map_nsmul]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [heq] at hk
  have hne : W.traceCoords x ≠ 0 := fun h ↦
    hx₀ (W.traceCoords_injective (h.trans W.traceCoords.map_zero.symm))
  have hpos : 0 < (N : ℝ) * ‖W.traceCoords x‖ ^ 2 := by positivity
  rw [hk] at hpos ⊢
  exact_mod_cast (Int.add_one_le_iff.mpr (Int.cast_pos.mp hpos))

/-- **Discriminant–index bound on the Euclidean dual.** For a definite frame and an
`𝓞 E`-lattice `L` spanning `E^n`, every nonzero vector `u` of the Euclidean dual of the image of
`L` under the trace coordinates has `‖u‖² ≥ [E : ℚ] · (|disc E|² q)^(−1/[E : ℚ])`, where
`q = [L∨ : L ∩ L∨]` and `L∨` is the Hermitian dual of `L`. For an infinite index the left side
is zero. The real dual vector need not be supplied as the image of a rational vector. -/
theorem finrank_mul_discr_sq_mul_relIndex_rpow_neg_inv_le_norm_sq_of_mem_dual
    (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) (hL : Submodule.span ℚ (L : Set (ι → E)) = ⊤)
    {u : EuclideanSpace ℂ (ι × InfinitePlace E)} (hu₀ : u ≠ 0)
    (hu : u ∈ ZLattice.dual ((L.restrictScalars ℤ).map (V.traceCoords.restrictScalars ℤ))) :
    (Module.finrank ℚ E : ℝ) * ((NumberField.discr E).natAbs ^ 2 *
        (L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup) : ℝ) ^
      (-(Module.finrank ℚ E : ℝ)⁻¹) ≤ ‖u‖ ^ 2 := by
  rw [V.dual_map_traceCoords (L.restrictScalars ℤ) hL, signedTraceCoords_one] at hu
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
  have hx₀ : x ≠ 0 := by
    rintro rfl
    exact hu₀ (map_zero _)
  have htrace (y : ι → E) (hy : y ∈ L) :
      Algebra.trace ℚ E (V.gramForm x y) ∈ (algebraMap ℤ ℚ).range := by
    simpa only [V.gramForm_apply, ← V.traceForm_apply, Submodule.mem_one, RingHom.mem_range] using
      ((LinearMap.BilinForm.mem_dualSubmodule V.traceForm).mp hx y hy)
  have hpos (φ : E →+* ℂ) : 0 < φ (V.gramForm x x) := by
    have hne : (φ ∘ x) ≠ 0 := fun h ↦ hx₀ (funext fun i ↦
      φ.injective ((congrFun h i).trans (map_zero φ).symm))
    have hstar : φ ∘ star x = star (φ ∘ x) := funext fun i ↦ by
      simp [Function.comp_apply, star_eq_complexConj, complexEmbedding_complexConj]
    have hmul : φ ∘ (V.gram *ᵥ x) = V.gram.map φ *ᵥ (φ ∘ x) :=
      (Matrix.map_mulVec_comp φ V.gram x).symm
    rw [V.gramForm_apply, RingHom.map_dotProduct, hstar, hmul]
    exact (V.posDef_map_gram φ).dotProduct_mulVec_pos hne
  have hne : V.gramForm x x ≠ 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
    exact fun h ↦ (hpos w.embedding).ne' ((congrArg w.embedding h).trans (map_zero _))
  have h := LinearMap.finrank_mul_discr_sq_mul_relIndex_rpow_neg_inv_le_trace_apply_self
    (σ := (complexConj E).restrictScalars ℚ) V.gramForm complexConj_algebraMap_mem_one L hne
    (fun φ ↦ (hpos φ).le) htrace
  have hnorm : (Algebra.trace ℚ E (V.gramForm x x) : ℝ) = ‖V.traceCoords x‖ ^ 2 := by
    rw [V.gramForm_apply, ← V.inner_traceCoords, real_inner_self_eq_norm_sq]
  simpa only [gramDual_def, LinearMap.restrictScalars_apply] using h.trans_eq hnorm

/-- The Hermitian dual lies in the trace dual, since the trace of an algebraic integer is an
integer. Neither integrality nor fullness of the original submodule is needed. -/
theorem gramDual_le_traceForm_dualSubmodule {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    (L : Submodule (𝓞 E) (ι → E)) :
    (V.gramDual L).restrictScalars ℤ ≤ V.traceForm.dualSubmodule (L.restrictScalars ℤ) := by
  intro x hx
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  obtain ⟨z, hz⟩ := (V.mem_gramDual_iff L x).mp hx y hy
  have hz' : IsIntegral ℤ (V.gramForm x y) := hz ▸ z.property
  simpa only [V.traceForm_apply, ← V.gramForm_apply, Submodule.mem_one] using
    IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hz')

/-- For a full lattice `L`, the intersection with its Hermitian dual `Lᵛ` has finite index in
`Lᵛ`: the latter is contained in the trace dual, itself a full rational lattice. -/
theorem relIndex_gramDual_ne_zero (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) [(L.restrictScalars ℤ).IsFullLattice ℚ] :
    L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup ≠ 0 := by
  let B := L.restrictScalars ℤ
  let D := V.traceForm.dualSubmodule B
  have : Module.Free ℤ B := Submodule.IsLattice.free ℚ B
  have : D.IsFullLattice ℚ :=
    V.traceForm.isFullLattice_dualSubmodule V.nondegenerate_traceForm B
  have hidx : B.toAddSubgroup.relIndex D.toAddSubgroup ≠ 0 :=
    AddSubgroup.relIndex_ne_zero
  have hle : ((V.gramDual L).restrictScalars ℤ).toAddSubgroup ≤ D.toAddSubgroup :=
    Submodule.toAddSubgroup_mono (V.gramDual_le_traceForm_dualSubmodule L)
  exact mt (AddSubgroup.relIndex_eq_zero_of_le_right hle) hidx

/-- For a full lattice `L`, the discriminant-index quantity `|disc E|² * [Lᵛ : L ∩ Lᵛ]`
is positive: the discriminant is nonzero and the dual index is finite and nonzero. -/
theorem discr_sq_mul_relIndex_gramDual_pos (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (L : Submodule (𝓞 E) (ι → E)) [(L.restrictScalars ℤ).IsFullLattice ℚ] :
    (0 : ℝ) < (discr E).natAbs ^ 2 *
      L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup :=
  mul_pos (pow_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero E))) _)
    (Nat.cast_pos.mpr (V.relIndex_gramDual_ne_zero L).bot_lt)

/-- If an `𝓞 E`-submodule `L` contains its Hermitian dual `Lᵛ`, then
`(|disc E|² * [Lᵛ : L ∩ Lᵛ]) ^ (1 / [E : ℚ])` is `rd(E)²`, since the index is `1`. -/
theorem discr_sq_mul_relIndex_gramDual_rpow_eq_rootDiscr_sq {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) (L : Submodule (𝓞 E) (ι → E))
    (hdual : V.gramDual L ≤ L) :
    ((discr E).natAbs ^ 2 * L.toAddSubgroup.relIndex (V.gramDual L).toAddSubgroup : ℝ) ^
      ((Module.finrank ℚ E : ℝ)⁻¹) = rootDiscr E ^ 2 := by
  have hindex := AddSubgroup.relIndex_eq_one.mpr (Submodule.toAddSubgroup_mono hdual)
  simpa only [hindex, Nat.cast_one, mul_one, rootDiscr_def, Int.abs_eq_natAbs, Int.cast_natCast]
    using (Real.rpow_pow_comm (Nat.cast_nonneg (α := ℝ) (discr E).natAbs)
      ((Module.finrank ℚ E : ℝ)⁻¹) 2).symm

/-- For any frame signs, the Hermitian dual of a full lattice is a full lattice, even if the
original lattice is not integral. -/
theorem isFullLattice_gramDual {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
    (L : Submodule (𝓞 E) (ι → E)) [(L.restrictScalars ℤ).IsFullLattice ℚ] :
    ((V.gramDual L).restrictScalars ℤ).IsFullLattice ℚ := by
  let D := V.traceForm.dualSubmodule (L.restrictScalars ℤ)
  have : Module.Free ℤ (L.restrictScalars ℤ) := Submodule.IsLattice.free ℚ _
  have : D.IsFullLattice ℚ :=
    V.traceForm.isFullLattice_dualSubmodule V.nondegenerate_traceForm _
  have : Module.Finite ℤ D := Submodule.IsLattice.finite ℚ D
  let d : ℚˣ := Units.mk0 (discr E : ℚ) (Int.cast_ne_zero.mpr (discr_ne_zero E))
  refine Submodule.IsFullLattice.of_le_of_fg ℚ (M := d • D) ?_
    (Submodule.FG.of_le_of_isNoetherian (V.gramDual_le_traceForm_dualSubmodule L))
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have hd : (discr E : E) ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) :=
    (FractionalIdeal.mem_coeIdeal _).mpr
      ⟨(discr E : 𝓞 E), discr_mem_differentIdeal E (𝓞 E), map_intCast _ _⟩
  simpa only [Submodule.restrictScalars_mem, Units.smul_def, d, Units.val_mk0,
    Int.cast_smul_eq_zsmul] using V.smul_mem_gramDual_of_mem_traceForm_dualSubmodule L hd hy

end TauCeti.FramedHermitianSpace
