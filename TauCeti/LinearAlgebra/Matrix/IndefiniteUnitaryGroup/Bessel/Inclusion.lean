/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.Graph
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.SiegelTransvection

/-!
# The inclusion of the unitary group of `X₀` in the split unitary group, and frame blocks

Let `R` be a commutative ring with involution and `N ∈ R`. The split form of
`T = diag(1_κ, -N)` (`TauCeti.splitGram ϱ (TauCeti.middleGram N)`) on the basis
`e₀, …, e_{ϱ-1}, x_i (i ∈ κ), z, e*₀, …, e*_{ϱ-1}` is the sum of `ϱ` hyperbolic planes, the
identity form on `X₀ = R^κ` (spanned by the `x_i`) and a line `R z` of norm `-N`. Over `ℂ` with
`N = 1` its unitary group `G` is the real group `G₁` of the second moments of Poincaré series,
of signature `(ϱ + #κ, ϱ + 1)`.

This file embeds the unitary group `U(κ)` of `X₀` in that unitary group and relates it to the
Bessel subgroups of `TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic`. It is the
split model of the graded inclusion `TauCeti.gradedInclusion`, for the reordering of the basis in
`TauCeti.gradedGram_eq_submatrix_splitGram`; the Bessel subgroups `U`, `U⁰` and `H_l` are stated in
the split basis.

* `TauCeti.splitInclusion ϱ N : U(κ) →* G`, written `ι`: `ι(h)` acts by `h` on the
  `x_i` and fixes `e_a`, `z`, `e*_a`. It is injective, and its matrix is unitary for the standard
  form (`TauCeti.coe_splitInclusion_mem_unitaryGroup`). Over `ℝ` or `ℂ` it follows that left
  multiplication by `ι(h)` preserves the `ℓ²` operator norm; that consequence is
  `TauCeti.norm_splitInclusion_mul`, in the module
  `TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion`.
* `TauCeti.splitInclusion_mul_besselInclusionMatrix`: `ι(h)` acts by `h` on the standard
  inclusion of `X₀`.
* When `N` is not a zero divisor, the group `H = H_{ϱ+1}` of elements fixing `e_a`, `e*_a` and
  `z` is exactly `ι(U(κ))` (`TauCeti.range_splitInclusion`).
* The block on the `x_i` of an element of the Bessel subgroup `S` is unitary
  (`TauCeti.submatrix_mem_unitaryGroup_of_mem_besselS`).
* `ι(U(κ))` lies in the Bessel subgroup `S` (`TauCeti.splitInclusion_mem_besselS`). Hence it
  normalises the unipotent Bessel group `U` (`TauCeti.splitInclusion_mem_normalizer_besselU`), so
  `U(κ)` acts on `U` by conjugation through `ι` (`Subgroup.semidirectGraphAction`), and left
  multiplication by `ι(h)` intertwines the action of `U` on `G` with this conjugation
  (`TauCeti.splitInclusion_mul_smul`).
* The unipotent Bessel group `U` meets `ι(U(κ))` only in `1`
  (`TauCeti.splitInclusion_mem_besselU_iff`, `TauCeti.disjoint_besselU_range_splitInclusion`),
  hence so does `U⁰ ⊆ U` (`TauCeti.disjoint_besselU0_range_splitInclusion`).
* When `N` is not a zero divisor, every element fixing the frame `e₀, …, e_{ϱ-1}, z` is `v ι(h)`
  with `v ∈ U⁰` (`TauCeti.exists_mem_besselU0_mul_splitInclusion`, an existence statement). The
  factors are unique, as a separate consequence of the previous point and
  `TauCeti.splitInclusion_injective`.
* If `R` has an element `τ` with `τ + star τ = 1` and `N` is a self-adjoint unit, every upper
  unitriangular `(ϱ + 1) × (ϱ + 1)` matrix is the block on the frame of some element of `U`
  (`TauCeti.exists_mem_besselU_submatrix_besselFrame_eq`). For the frame block `[[A, c], [0, 1]]`
  with `A` upper unitriangular and `c` a column, the element is the Levi element
  `diag(A, 1, 1, (A⁻¹)ᴴ)` times the Siegel transformation `S(Σ y_a e_a, N⁻¹ z, τ N⁻¹)` of
  `TauCeti.LinearAlgebra.Matrix.UnitaryGroup.SiegelTransvection` with `y = A⁻¹ c`. The Siegel
  factor moves `z` to `z + Σ y_a e_a`, and the Levi factor then moves it to `z + Σ (A y)_a e_a`,
  whose coefficients are `c`.
* The block on the frame of a product `M G` is the product of the blocks, for `G` block
  unitriangular for the levels (`TauCeti.submatrix_mul_besselFrame`). So left multiplication by an
  element of `U⁰` does not change the frame block of an element of `U`
  (`TauCeti.submatrix_besselFrame_mul_of_mem_besselU0`).

These facts describe the Bessel subgroups of `G₁` through their actions on the frame and on
`X₀`: Bessel functions of a type transform under `U` and under `ι(U(κ))`, and the Haar measures
on `U⁰` and `U` are built from the frame fixers and from the frame blocks.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), Section 12, for the Bessel subgroups.
* The statements and several of the proof arguments follow the Lean project grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/DiscreteSeries/Bessel/Basic.lean`, declarations `New.toBesselH`, `New.toBesselH_mem`,
  `New.exists_eq_toBesselH`, `New.exists_mem_besselU_frameMatrix_eq`,
  `New.RealPlace.liftUnitriangular`, `New.RealPlace.exists_embedH_eq_of_fix_frameCols`,
  `New.RealPlace.embedH_eq_one_of_mem_besselU0` and `New.RealPlace.norm_embedH_mul`. In
  particular, reading the rows of an isometry at `e*_a` and at `z` off its fixed columns follows
  the proofs there, and the frame lift realises the matrix of `New.RealPlace.liftUnitriangular`,
  the complex instance of the construction, as a Levi element times a Siegel transformation. Here
  `R` is a commutative ring with involution and `N` satisfies the hypotheses stated with each
  result above, rather than `R = ℂ` and `N = 1`. The norm equality `New.RealPlace.norm_embedH_mul`
  is not restated here; it is the consequence of
  `TauCeti.coe_splitInclusion_mem_unitaryGroup` described above.
* The multiplicativity of the frame block follows the community repository
  https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC) at revision `bc0e48a9c6`,
  file `src/Lib/Adelic/Witt/WittTheorem.lean`, declarations `New.submatrix_mul_besselFrame` and
  `New.frameMatrix_mul`. There `G` is an isometry in `U`; here it is any block unitriangular matrix.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] (ϱ : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The embedding `ι` of the unitary group `U(κ)` of `X₀ = R^κ` into the unitary group of the
split form of `diag(1_κ, -N)`: `ι(h)` acts by `h` on the `x_i` and fixes `e_a`, `z` and `e*_a`. -/
noncomputable def splitInclusion (N : R) :
    unitaryGroup κ R →* unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)) :=
  (Unitary.toUnits.comp (UnitaryGroup.sum.comp ((MonoidHom.inr _ _).comp
    (UnitaryGroup.sum.comp ((MonoidHom.inl _ _).comp
      (UnitaryGroup.sum.comp (MonoidHom.inl _ (unitaryGroup Unit R)))))))).codRestrict _
    fun h ↦ by
      have hh (i j : κ) := congrFun₂ (Unitary.coe_star_mul_self h) i j
      simp only [Matrix.mul_apply, star_apply] at hh
      rw [mem_unitaryGroupOf_iff]
      ext (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hh, apply_ite star,
          eq_comm]

variable {ϱ}

/-- The matrix of `ι(h)` is `diag(1, h, 1, 1)` in the blocks `e`, `x`, `z`, `e*`. -/
@[simp]
theorem coe_splitInclusion (N : R) (h : unitaryGroup κ R) :
    ((splitInclusion ϱ N h : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      fromBlocks 1 0 0 (fromBlocks (fromBlocks (h : Matrix κ κ R) 0 0 1) 0 0 1) := by
  simp [splitInclusion]

/-- `ι(h)` acts by `h` on the `x_i`. -/
@[simp↓]
theorem splitInclusion_mul_besselInclusionMatrix (N : R) (h : unitaryGroup κ R) :
    ((splitInclusion ϱ N h : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) * besselInclusionMatrix =
      besselInclusionMatrix * (h : Matrix κ κ R) := by
  ext (a | (i | ⟨⟩) | a) j <;> simp [Matrix.mul_apply]

/-- `ι(h)` fixes every basis vector of floor at most `ϱ`, so it lies in `H = H_{ϱ+1}`. The high
`simp` priority takes precedence over the entrywise expansion `TauCeti.mem_floorFixingSubgroup`. -/
@[simp high]
theorem splitInclusion_mem_floorFixingSubgroup (N : R) (h : unitaryGroup κ R) :
    splitInclusion ϱ N h ∈ floorFixingSubgroup ϱ (middleGram N) (ϱ + 1) := by
  rw [mem_floorFixingSubgroup]
  rintro i (b | (j | ⟨⟩) | b) hj
  · rcases i with a | (k | ⟨⟩) | a <;> simp [Matrix.one_apply]
  · simp at hj
  all_goals rcases i with a | (k | ⟨⟩) | a <;> simp [Matrix.one_apply]

/-- The embedding `ι` of `U(κ)` takes values in the Bessel subgroup `S`. -/
theorem splitInclusion_mem_besselS (N : R) (h : unitaryGroup κ R) :
    splitInclusion ϱ N h ∈ besselS ϱ (middleGram (κ := κ) N) :=
  besselH_le_besselS (splitInclusion_mem_floorFixingSubgroup N h)

/-- `ι` is injective. -/
theorem splitInclusion_injective (N : R) :
    Function.Injective (splitInclusion (κ := κ) ϱ N) := by
  intro h h' hh
  ext i j
  simpa using congrFun₂ (congrArg (fun g : unitaryGroupOf _ ↦
    ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)) hh)
      (.inr (.inl (.inl i))) (.inr (.inl (.inl j)))

variable {N : R}

section BesselS

variable {s : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
  (hs : s ∈ besselS ϱ (middleGram N))
include hs

local notation:max "mat" s:max => ((s : GL (BesselIndex ϱ κ) R) :
  Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)

/-- The column at `z` of an element of the Bessel subgroup is that of `1`, except at the `e_a`. -/
theorem apply_inr_z_of_mem_besselS (k : (κ ⊕ Unit) ⊕ Fin ϱ) :
    mat s (.inr k) (BesselIndex.z ϱ κ) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr k) (BesselIndex.z ϱ κ) := by
  rw [← besselFrame_last]
  refine apply_besselFrame_of_mem_partialUnitriangularSubgroup hs (b := Fin.last ϱ) (by simp) ?_
  rcases k with k | k
  · simp
  · simp only [Fin.val_last, splitLevel_eStar]
    omega

/-- The entries at the rows `e*_a` and the columns of the middle block vanish on the Bessel
subgroup. -/
theorem apply_eStar_middle_of_mem_besselS (a : Fin ϱ) (j : κ ⊕ Unit) :
    mat s (.inr (.inr a)) (.inr (.inl j)) = 0 :=
  blockTriangular_of_mem_besselS hs (by simp only [splitLevel_eStar, splitLevel_middle]; omega)

/-- The entries at `(z, x_j)` of an element of the Bessel subgroup are killed by `N`. -/
theorem mul_apply_z_x_of_mem_besselS (j : κ) :
    N * mat s (BesselIndex.z ϱ κ) (.inr (.inl (.inl j))) = 0 := by
  have h := congrFun₂ (mem_unitaryGroupOf_iff.1 s.property) (BesselIndex.z ϱ κ)
    (.inr (.inl (.inl j)))
  have hz := apply_inr_z_of_mem_besselS hs
  have he := apply_eStar_middle_of_mem_besselS hs
  -- `simp` writes the index `z` as `inr (inl (inr ()))`, so unfold the abbreviation.
  simp only [BesselIndex.z] at hz h ⊢
  simpa [Matrix.mul_apply, Fintype.sum_sum_type, hz, he, Matrix.one_apply] using h

/-- The block on the `x_i` of an element of the Bessel subgroup is unitary. -/
theorem submatrix_mem_unitaryGroup_of_mem_besselS :
    (mat s).submatrix (fun i : κ ↦ .inr (.inl (.inl i))) (fun i ↦ .inr (.inl (.inl i))) ∈
      unitaryGroup κ R := by
  rw [mem_unitaryGroup_iff']
  ext i j
  have h := congrFun₂ (mem_unitaryGroupOf_iff.1 s.property) (.inr (.inl (.inl i)))
    (.inr (.inl (.inl j)))
  have hz := mul_apply_z_x_of_mem_besselS hs
  have he := apply_eStar_middle_of_mem_besselS hs
  simp only [BesselIndex.z] at hz
  simpa [Matrix.mul_apply, Fintype.sum_sum_type, he, hz, mul_assoc, Matrix.one_apply] using h

end BesselS

/-- **The fixer of the floors below `ϱ + 1` is the unitary group of `X₀`.** When `N` is not a zero
divisor, the elements of the unitary group of the split form of `diag(1_κ, -N)` that fix `e_a`,
`e*_a` and `z` are exactly the images `ι(h)` of the unitary matrices `h`. -/
theorem range_splitInclusion (hN : IsLeftRegular N) :
    (splitInclusion ϱ N).range =
      floorFixingSubgroup ϱ (middleGram (κ := κ) N) (ϱ + 1) := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨h, rfl⟩
    exact splitInclusion_mem_floorFixingSubgroup N h
  set G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R :=
    ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) with hGdef
  have hfix := (mem_floorFixingSubgroup ϱ (middleGram N)).1 hg
  have he a i := hfix i (.inl a) (by simp)
  have hes' a i := hfix i (.inr (.inr a)) (by simp)
  have hz' i := hfix i (BesselIndex.z ϱ κ) (by simp)
  -- The frame has floors at most `ϱ`, so `g` fixes it.
  have hframe : g ∈ frameFixingSubgroup ϱ (middleGram N) :=
    (mem_frameFixingSubgroup ϱ _).2 fun i _ ⟨b, hb⟩ ↦ hfix i _ (by
      subst hb; induction b using Fin.lastCases <;> simp)
  have hes a j : G (.inr (.inr a)) j = _ := apply_eStar_of_mem_frameFixingSubgroup hframe a j
  have hinl (a : Fin ϱ) (j : BesselIndex ϱ κ) : G (.inl a) j = _ :=
    apply_inl_row_of_mem_floorFixingSubgroup hg (by omega) j
  have hz j : G (BesselIndex.z ϱ κ) j = _ := apply_z_row_of_mem_frameFixingSubgroup hN hframe j
  refine ⟨⟨_, submatrix_mem_unitaryGroup_of_mem_besselS (besselH_le_besselS hg)⟩, ?_⟩
  -- `simp` writes the index `z` as `inr (inl (inr ()))`, so unfold the abbreviation.
  simp only [BesselIndex.z] at hz hz'
  ext (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b)
  all_goals simp [← hGdef, he, hes, hes', hinl, hz, hz', Matrix.one_apply]

/-- **The unipotent Bessel group meets `ι(U(κ))` only in `1`**: the diagonal block of an element
of `U` on the `x_i`, which have one level, is the identity. In particular `U⁰ ∩ ι(U(κ)) = 1`. The
high `simp` priority takes precedence over the entrywise expansion `TauCeti.mem_besselU`. -/
@[simp high]
theorem splitInclusion_mem_besselU_iff {a : unitaryGroup κ R} :
    splitInclusion ϱ N a ∈ besselU ϱ (middleGram N) ↔ a = 1 := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by rw [h, map_one]; exact one_mem _⟩
  ext i j
  simpa [Matrix.one_apply] using ((mem_besselU ϱ (middleGram N)).1 h).apply_of_eq
    (i := .inr (.inl (.inl i))) (j := .inr (.inl (.inl j))) (by simp)

/-- The unipotent Bessel group `U` and the image `ι(U(κ))` intersect in `1`. -/
theorem disjoint_besselU_range_splitInclusion :
    Disjoint (besselU ϱ (middleGram N)) (splitInclusion (κ := κ) ϱ N).range := by
  rw [Subgroup.disjoint_def]
  rintro _ hu ⟨a, rfl⟩
  rw [splitInclusion_mem_besselU_iff.1 hu, map_one]

/-- The group `U⁰` of frame fixers in the unipotent Bessel group and the image `ι(U(κ))`
intersect in `1`. -/
theorem disjoint_besselU0_range_splitInclusion :
    Disjoint (besselU0 ϱ (middleGram N)) (splitInclusion (κ := κ) ϱ N).range :=
  disjoint_besselU_range_splitInclusion.mono_left (besselU0_le_besselU ϱ _)

/-- **Frame fixers in the Bessel unipotent group times the unitary group of `X₀`.** When `N` is
not a zero divisor, every element `s` of the unitary group of the split form of `diag(1_κ, -N)`
that fixes the frame `e₀, …, e_{ϱ-1}, z` is `v ι(h)` with `v` in `U⁰` (the frame fixers in the
unipotent Bessel group) and `h` a unitary matrix. This is an existence statement; the factors are
also unique, as a consequence of `TauCeti.disjoint_besselU0_range_splitInclusion` and
`TauCeti.splitInclusion_injective`. -/
theorem exists_mem_besselU0_mul_splitInclusion (hN : IsLeftRegular N)
    {s : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))}
    (hs : s ∈ frameFixingSubgroup ϱ (middleGram N)) :
    ∃ v ∈ besselU0 ϱ (middleGram N), ∃ a, s = v * splitInclusion ϱ N a := by
  set G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R :=
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
  have he a i : G i (.inl a) = _ := apply_inl_of_mem_frameFixingSubgroup hs i a
  have hz' i : G i (BesselIndex.z ϱ κ) = _ := apply_z_of_mem_frameFixingSubgroup hs i
  have hes a j : G (.inr (.inr a)) j = _ := apply_eStar_of_mem_frameFixingSubgroup hs a j
  have hz j : G (BesselIndex.z ϱ κ) j = _ := apply_z_row_of_mem_frameFixingSubgroup hN hs j
  have hsS : s ∈ besselS ϱ (middleGram N) :=
    (mem_partialUnitriangularSubgroup_iff_frame le_rfl).2 fun b _ i _ ↦
      (mem_frameFixingSubgroup ϱ _).1 hs i _ ⟨b, rfl⟩
  set h : unitaryGroup κ R := ⟨_, submatrix_mem_unitaryGroup_of_mem_besselS hsS⟩
  refine ⟨s * (splitInclusion ϱ N h)⁻¹, ?_, h, (inv_mul_cancel_right _ _).symm⟩
  -- The matrix of `s ι(h)⁻¹` agrees with `G` outside the columns of the `x_i`, and there it is
  -- `G` times `star h`.
  have hV : ((s * (splitInclusion ϱ N h)⁻¹ : unitaryGroupOf _) :
      GL (BesselIndex ϱ κ) R) =
      (G * fromBlocks 1 0 0 (fromBlocks (fromBlocks (star (h : Matrix κ κ R)) 0 0 1) 0 0 1) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
    have hinv : (splitInclusion ϱ N h)⁻¹ = splitInclusion ϱ N (star h) := by
      rw [Unitary.star_eq_inv, map_inv]
    simp [G, hinv]
  have hhh : (h : Matrix κ κ R) * star (h : Matrix κ κ R) = 1 := Unitary.coe_mul_star_self h
  -- `simp` writes the index `z` as `inr (inl (inr ()))`, so unfold the abbreviation.
  simp only [BesselIndex.z] at hz hz'
  refine (mem_besselU0 ϱ _).2 ⟨(mem_besselU ϱ (middleGram N)).2
    (blockUnitriangular_of_apply_eq_one_apply_of_not_lt ?_),
    (mem_frameFixingSubgroup ϱ (middleGram N)).2 ?_⟩
  · rw [hV]
    rintro (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) hlev
    all_goals simp [Matrix.mul_apply, Fintype.sum_sum_type, he, hes, hz, hz', Matrix.one_apply]
      at hlev ⊢
    all_goals try omega
    -- On the `x_i` the matrix is `h * star h = 1`.
    simpa [Matrix.mul_apply, Matrix.one_apply, h] using congrFun₂ hhh i j
  · rw [hV]
    rintro i _ ⟨b, rfl⟩
    induction b using Fin.lastCases <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, he, hz', Matrix.one_apply]

/-- The matrix of `ι(h)` is unitary for the standard hermitian form: `ι(h)` acts by the unitary
matrix `h` on the span of the `x_i` and fixes the other basis vectors. -/
theorem coe_splitInclusion_mem_unitaryGroup (h : unitaryGroup κ R) :
    ((splitInclusion ϱ N h : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) ∈ unitaryGroup (BesselIndex ϱ κ) R :=
  (UnitaryGroup.sum (1, UnitaryGroup.sum (UnitaryGroup.sum (h, 1), 1))).property

/-- The embedding `ι` of `U(κ)` normalises the unipotent Bessel group `U`, since its image lies in
the Bessel subgroup `S`. -/
theorem splitInclusion_mem_normalizer_besselU (h : unitaryGroup κ R) :
    splitInclusion ϱ N h ∈
      Subgroup.normalizer (besselU ϱ (middleGram (κ := κ) N) :
        Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))) :=
  besselS_le_normalizer_besselU (splitInclusion_mem_besselS N h)

/-- Left multiplication by `ι(h)` intertwines the action of `U` on `G` with its conjugate by
`ι(h)`: `ι(h) (n y) = (ι(h) n ι(h)⁻¹) (ι(h) y)`. -/
theorem splitInclusion_mul_smul (h : unitaryGroup κ R) (n : besselU ϱ (middleGram (κ := κ) N))
    (y : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N))) :
    splitInclusion ϱ N h * (n • y) =
      (besselU ϱ (middleGram N)).semidirectGraphAction (splitInclusion ϱ N)
        splitInclusion_mem_normalizer_besselU h n • (splitInclusion ϱ N h * y) := by
  simp [Subgroup.smul_def, mul_assoc]

section FrameBlock

/-- The block matrix `diag(A, 1, (A⁻¹)ᴴ)`, acting by `A` on the `e_a` and by `(A⁻¹)ᴴ` on the
`e*_a`. For invertible `A` it is a Levi element of the split form
(`star_leviMatrix_mul_mul_eq`). -/
private noncomputable def leviMatrix (A : Matrix (Fin ϱ) (Fin ϱ) R) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R :=
  fromBlocks A 0 0 (fromBlocks 1 0 0 (A⁻¹)ᴴ)

/-- For invertible `A`, the matrix `diag(A, 1, (A⁻¹)ᴴ)` preserves the split form for any middle
Gram matrix `J₀`. -/
private theorem star_leviMatrix_mul_mul_eq {J₀ : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}
    {A : Matrix (Fin ϱ) (Fin ϱ) R} (hA : IsUnit A.det) :
    star (leviMatrix (κ := κ) A) * splitGram ϱ J₀ * leviMatrix A = splitGram ϱ J₀ := by
  have h₁ : A⁻¹ * A = 1 := nonsing_inv_mul A hA
  have h₂ : Aᴴ * (A⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, h₁, conjTranspose_one]
  rw [star_eq_conjTranspose, splitGram, hyperbolicGram_eq_fromBlocks]
  simp [leviMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, fromCols_mul_fromBlocks,
    fromBlocks_mul_fromRows, h₁, h₂]

omit [Fintype κ] in
/-- The matrix `diag(A, 1, (A⁻¹)ᴴ)` is block upper unitriangular for the levels when `A` is
upper unitriangular. -/
private theorem blockUnitriangular_leviMatrix {A : Matrix (Fin ϱ) (Fin ϱ) R}
    (hA : A.BlockUnitriangular fun a ↦ (a : ℕ)) :
    (leviMatrix (κ := κ) A).BlockUnitriangular splitLevel := by
  have hA' := hA.inv
  refine blockUnitriangular_of_apply_eq_one_apply_of_not_lt ?_
  rintro (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) hlev
  all_goals simp only [splitLevel_inl, splitLevel_middle, splitLevel_eStar, not_lt] at hlev
  · rcases hlev.lt_or_eq with hlt | heq
    · have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ hlt
      simp [leviMatrix, hne, hA.blockTriangular hlt]
    · obtain rfl : b = a := Fin.ext heq
      simp [leviMatrix, hA.apply_of_eq rfl]
  rotate_right
  · have hba : (a : ℕ) ≤ b := by omega
    rcases hba.lt_or_eq with hlt | heq
    · have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ hlt
      simp [leviMatrix, hne, hA'.blockTriangular hlt]
    · obtain rfl : a = b := Fin.ext heq
      simp [leviMatrix, hA'.apply_of_eq rfl]
  all_goals simp [leviMatrix, Matrix.one_apply]

/-- The Siegel transformation `S(Σ y_a e_a, n z, c)` is block upper unitriangular for the levels:
it moves `z` by a combination of the `e_a`, and `e*_b` by a combination of `z` and the `e_a`. -/
private theorem blockUnitriangular_siegelTransvection (y : Fin ϱ → R) (n c : R) :
    (Matrix.siegelTransvection (splitGram ϱ (middleGram (κ := κ) N)) (starRingEnd R) 1
      (Sum.elim y 0) (Pi.single (BesselIndex.z ϱ κ) n) c).BlockUnitriangular splitLevel := by
  refine blockUnitriangular_of_apply_eq_one_apply_of_not_lt ?_
  rintro (a | (i | ⟨⟩) | a) (b | (j | ⟨⟩) | b) hlev
  all_goals simp only [splitLevel_inl, splitLevel_middle, splitLevel_eStar, not_lt] at hlev
  all_goals simp [siegelTransvection_def, vecMulVec_apply, vecMul, dotProduct, Fintype.sum_sum_type,
    Matrix.one_apply]
  all_goals omega

/-- A combination `Σ y_a e_a` of the `e_a` is isotropic for the split form. -/
private theorem star_elim_dotProduct_splitGram_mulVec_elim_eq_zero (y : Fin ϱ → R) :
    star (Sum.elim y 0 : BesselIndex ϱ κ → R) ⬝ᵥ
      splitGram ϱ (middleGram (κ := κ) N) *ᵥ Sum.elim y 0 = 0 := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type]

/-- A combination `Σ y_a e_a` of the `e_a` is orthogonal to every multiple of `z` for the split
form. -/
private theorem star_elim_dotProduct_splitGram_mulVec_single_z_eq_zero (y : Fin ϱ → R) (w : R) :
    star (Sum.elim y 0 : BesselIndex ϱ κ → R) ⬝ᵥ
      splitGram ϱ (middleGram (κ := κ) N) *ᵥ Pi.single (BesselIndex.z ϱ κ) w = 0 := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type]

/-- For `τ + star τ = 1` and a unit `n` with self-adjoint inverse, the parameters `c = τ n⁻¹` and
`w = n⁻¹ z` of a Siegel transformation balance: `c + star c + ⟨w, w⟩ = 0`, since
`⟨z, z⟩ = -n`. -/
private theorem mul_inv_add_star_add_star_single_z_dotProduct_eq_zero {τ : R}
    (hτ : τ + star τ = 1) (n : Rˣ) (hn : star ((n⁻¹ : Rˣ) : R) = (n⁻¹ : Rˣ)) :
    τ * ((n⁻¹ : Rˣ) : R) + star (τ * ((n⁻¹ : Rˣ) : R)) +
      star (Pi.single (BesselIndex.z ϱ κ) ((n⁻¹ : Rˣ) : R)) ⬝ᵥ
        splitGram ϱ (middleGram (κ := κ) (n : R)) *ᵥ
          Pi.single (BesselIndex.z ϱ κ) ((n⁻¹ : Rˣ) : R) = 0 := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type]
  simp [hn, ← add_mul, hτ]

/-- Lift an upper unitriangular `ϱ × ϱ` matrix `A` to the Levi element `diag(A, 1, (A⁻¹)ᴴ)` in
`besselU ϱ J₀`, for any middle Gram matrix `J₀`. -/
private noncomputable def leviBesselU (J₀ : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)
    {A : Matrix (Fin ϱ) (Fin ϱ) R} (hA : A.BlockUnitriangular fun a ↦ (a : ℕ)) :
    besselU ϱ J₀ :=
  have hL : (leviMatrix (κ := κ) A).BlockUnitriangular splitLevel :=
    blockUnitriangular_leviMatrix hA
  ⟨⟨GeneralLinearGroup.mk'' (leviMatrix A) hL.isUnit_det,
    mem_unitaryGroupOf_iff.mpr (star_leviMatrix_mul_mul_eq hA.isUnit_det)⟩,
    (mem_besselU ϱ _).mpr hL⟩

/-- **Every upper unitriangular matrix is the frame block of an element of the unipotent Bessel
group.** Let `R` have an element `τ` with `τ + star τ = 1`, and let `N` be a self-adjoint unit. For
every upper unitriangular `(ϱ + 1) × (ϱ + 1)` matrix `M` there is `u` in the unipotent Bessel
group `U` of the split form of `diag(1_κ, -N)` whose block `(u_{f_a f_b})` on the frame
`f = (e₀, …, e_{ϱ-1}, z)` is `M`. -/
theorem exists_mem_besselU_submatrix_besselFrame_eq {τ : R} (hτ : τ + star τ = 1)
    (hN : IsUnit N) (hNs : star N = N) {M : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) R}
    (hM : M.BlockUnitriangular id) :
    ∃ u ∈ besselU ϱ (middleGram (κ := κ) N),
      ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix
        besselFrame besselFrame = M := by
  obtain ⟨n, rfl⟩ := hN
  -- The frame block is `[[A, c], [0, 1]]`; the element is `diag(A, 1, (A⁻¹)ᴴ)` times a Siegel
  -- transformation moving `z` by `Σ y_a e_a`, where `A y = c`.
  set A : Matrix (Fin ϱ) (Fin ϱ) R := M.submatrix Fin.castSucc Fin.castSucc
  set c : Fin ϱ → R := fun a ↦ M a.castSucc (Fin.last ϱ)
  have hA : A.BlockUnitriangular fun a ↦ (a : ℕ) := hM.submatrix_castSucc
  set y : Fin ϱ → R := A⁻¹ *ᵥ c
  have hAy : A *ᵥ y = c := by
    rw [mulVec_mulVec, mul_nonsing_inv A hA.isUnit_det, one_mulVec]
  have hJ : (splitGram ϱ (middleGram (κ := κ) (n : R))).IsHermitian :=
    isHermitian_hyperbolicGram (isHermitian_middleGram hNs)
  have hn : star ((n⁻¹ : Rˣ) : R) = (n⁻¹ : Rˣ) :=
    (IsSelfAdjoint.of_mul_eq_one (hNs : IsSelfAdjoint (n : R)) (Units.mul_inv n)).star_eq
  have hx := star_elim_dotProduct_splitGram_mulVec_elim_eq_zero (κ := κ) (N := (n : R)) y
  have hxw := star_elim_dotProduct_splitGram_mulVec_single_z_eq_zero (κ := κ) (N := (n : R)) y
    ((n⁻¹ : Rˣ) : R)
  have hc := mul_inv_add_star_add_star_single_z_dotProduct_eq_zero (ϱ := ϱ) (κ := κ) hτ n hn
  let L := leviBesselU (middleGram (κ := κ) (n : R)) hA
  refine ⟨L.val * unitaryGroupOf.siegelTransvection hJ hx hxw hc,
    mul_mem L.property ((mem_besselU ϱ _).2 (by
      rw [unitaryGroupOf.val_siegelTransvection]
      exact blockUnitriangular_siegelTransvection _ _ _)), ?_⟩
  have hcancel : (starRingEnd R) ((n⁻¹ : Rˣ) : R) * n = 1 := by
    rw [starRingEnd_apply, hn, Units.inv_mul]
  -- The four blocks of the frame: `A`, the column `A y = c`, and the last row of `1`.
  ext a b
  induction a using Fin.lastCases <;> induction b using Fin.lastCases
  · simp [L, leviBesselU, leviMatrix, siegelTransvection_def, Matrix.mul_apply,
      Fintype.sum_sum_type, vecMulVec_apply, vecMul, dotProduct,
      hM.apply_of_eq (rfl : id (Fin.last ϱ) = _)]
  · rename_i b
    have h0 : M (Fin.last ϱ) b.castSucc = 0 := hM.blockTriangular (Fin.castSucc_lt_last b)
    simp [L, leviBesselU, leviMatrix, siegelTransvection_def, Matrix.mul_apply,
      Fintype.sum_sum_type, vecMulVec_apply, vecMul, dotProduct, h0]
  · simpa [L, leviBesselU, leviMatrix, siegelTransvection_def, Matrix.mul_apply,
      Fintype.sum_sum_type, vecMulVec_apply, vecMul, dotProduct, Matrix.one_apply, hcancel,
      mulVec] using congrFun hAy _
  · simp [L, leviBesselU, leviMatrix, siegelTransvection_def, Matrix.mul_apply,
      Fintype.sum_sum_type, vecMulVec_apply, vecMul, dotProduct, Matrix.one_apply, A]

/-- Every upper unitriangular matrix `M` on `Fin (ϱ + 1)` whose off-diagonal entries in the last
column vanish is the frame block of an element of `besselU ϱ J₀`, for any middle Gram matrix
`J₀`. -/
theorem exists_mem_besselU_submatrix_besselFrame_eq_of_castSucc_last_eq_zero
    {J₀ : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {M : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) R}
    (hM : M.BlockUnitriangular id) (hcol : ∀ a : Fin ϱ, M a.castSucc (Fin.last ϱ) = 0) :
    ∃ u ∈ besselU ϱ J₀,
      ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix
        besselFrame besselFrame = M := by
  let L := leviBesselU J₀ hM.submatrix_castSucc
  refine ⟨L.val, L.property, ?_⟩
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp [L, leviBesselU, leviMatrix, hM.apply_of_eq (rfl : id (Fin.last ϱ) = _)]
  · rename_i b
    have h0 : M (Fin.last ϱ) b.castSucc = 0 := hM.blockTriangular (Fin.castSucc_lt_last b)
    simp [L, leviBesselU, leviMatrix, h0]
  · simp [L, leviBesselU, leviMatrix, hcol]
  · simp [L, leviBesselU, leviMatrix]

/-- **The frame block is multiplicative.** If `G` is block unitriangular for the levels, it maps the
frame `e_0, …, e_{ϱ-1}, z` into its span, so the frame columns of `M G` are those of `M` times the
block of `G` on the frame. The map `e` selects rows of `M`. -/
theorem submatrix_mul_besselFrame {S m n : Type*} [Semiring S]
    (M : Matrix m (BesselIndex ϱ κ) S) (e : n → m)
    {G : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S} (hG : G.BlockUnitriangular splitLevel) :
    (M * G).submatrix e besselFrame =
      M.submatrix e besselFrame * G.submatrix besselFrame besselFrame := by
  ext a b
  simp only [submatrix_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective besselFrame besselFrame_injective _ _ (fun k hk ↦ ?_)
    fun _ ↦ rfl).symm
  rw [blockUnitriangular_iff_forall_le.1 hG k _
    ((splitLevel_le_of_mem_range_besselFrame ⟨b, rfl⟩).trans
      (le_splitLevel_of_notMem_range_besselFrame hk)),
    one_apply_ne fun h ↦ hk ⟨b, h.symm⟩, mul_zero]

/-- Left multiplication by an element of `U⁰` does not change the frame block of an element of
`U`. -/
theorem submatrix_besselFrame_mul_of_mem_besselU0
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {u g : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU0 ϱ T) (hg : g ∈ besselU ϱ T) :
    (((u * g : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix besselFrame besselFrame =
      ((g : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix
        besselFrame besselFrame := by
  have hu1 : ((u : GL (BesselIndex ϱ κ) R) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix besselFrame besselFrame = 1 := by
    rw [← submatrix_one besselFrame (besselFrame_injective (ϱ := ϱ) (κ := κ))]
    ext a b
    exact (mem_frameFixingSubgroup ϱ T).1 (besselU0_le_frameFixingSubgroup ϱ T hu) _ _ ⟨b, rfl⟩
  rw [Subgroup.coe_mul, Units.val_mul, submatrix_mul_besselFrame _ _ ((mem_besselU ϱ T).1 hg), hu1,
    one_mul]

end FrameBlock

end TauCeti
