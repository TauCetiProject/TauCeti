/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Levi
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MahlerCriterion
import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient

/-!
# The rational points of the adelic Bessel group are cocompact

For `V = (J, x)` over a CM field `E` and a grading `Y` of `J` with `X`-block and scalar `N ≠ 0`,
the rational points `R(E)` of the adelic Bessel group `R(𝔸) ⊆ G(s)` are cocompact. The Levi part
`p(g) ∈ G(1) = U(X)(𝔸)` of `g ∈ R(𝔸)` is moved into a compact set by a rational point of the
definite group `U(X)`; the unipotent part, unitriangular in rational coordinates, is then moved
into bounded frames by a rational unitriangular matrix
(`TauCeti.exists_mem_unitriangularSubgroup_mul_map_apply_mem`) and into a compact set by a
rational unitriangular isometry
(`TauCeti.FramedHermitianSpace.exists_isCompact_forall_exists_rationalEmbedding_mul_mem`).

## Main results

* `TauCeti.FramedHermitianSpace.ext_gradedCoords`: an element of `G(s)` is determined by its
  graded coordinates.
* `TauCeti.FramedHermitianSpace.besselLeviSection_mem_besselRationalPoints`: the section
  `σ : G(1) → R(𝔸)` carries the rational points of the standard space into `R(E)`.
* `…_besselRationalPoints_mul_mem_of_mem_gradedUnipotent`: the unipotent step, a compact
  `K ⊆ G(s)` containing some `β μ`, `β ∈ R(E)`, for every `μ` with unipotent graded coordinates.
* `TauCeti.FramedHermitianSpace.exists_isCompact_forall_exists_besselRationalPoints_mul_mem`:
  a compact set `K ⊆ G(s)` such that every `g ∈ R(𝔸)` has a rational `γ ∈ R(E)` with `γ g ∈ K`.

## Attribution

Ported from `New.Grading.isCocompact_ratBessel` in `src/Lib/Weil/Periods/BesselIntegral.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), where the adele ring is a single ring; here the
infinite and finite components are shifted by the same rational number.
-/

public section
noncomputable section

open Matrix NumberField TauCeti
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- An element of `G(s)` is determined by its graded coordinates. -/
theorem ext_gradedCoords {a b : adelicUnitaryGroup E s}
    (h₁ : V.infiniteGradedCoords Y a = V.infiniteGradedCoords Y b)
    (h₂ : V.finiteGradedCoords Y a = V.finiteGradedCoords Y b) : a = b := by
  have h₁' := Units.ext_iff.1 (Subtype.ext_iff.1 h₁)
  have h₂' := Units.ext_iff.1 (Subtype.ext_iff.1 h₂)
  simp only [coe_infiniteGradedCoords, coe_finiteGradedCoords, ← reindex_apply] at h₁' h₂'
  exact Subtype.ext (Prod.ext (mul_left_cancel (mul_right_cancel (Units.ext
    ((reindex _ _).injective h₁')))) (mul_left_cancel (mul_right_cancel (Units.ext
      ((reindex _ _).injective h₂')))))

/-- The section `σ : a ↦ x⁻¹ diag(a, 1) x` carries the rational points of the standard space
`I_X` into the rational points `R(E)` of the adelic Bessel group. -/
theorem besselLeviSection_mem_besselRationalPoints {a : adelicUnitaryGroup E (1 : X → ℤˣ)}
    (ha : a ∈ (standard E X).rationalPoints) :
    V.besselLeviSection Y a ∈ V.besselRationalPoints Y := by
  rw [rationalPoints_def] at ha
  obtain ⟨γ, rfl⟩ := ha
  -- The entries of `1` over the infinite and finite adeles are the images of those over `E`.
  have h₁ (i j : Fin m) : algebraMap E (InfiniteAdeleRing E) ((1 : Matrix (Fin m) _ E) i j) =
      (1 : Matrix (Fin m) _ _) i j := by
    rw [← Matrix.map_apply (f := algebraMap E _), Matrix.map_one _ (map_zero _) (map_one _)]
  have h₂ (i j : Fin m) : algebraMap E 𝔸ᶠ[E] ((1 : Matrix (Fin m) _ E) i j) =
      (1 : Matrix (Fin m) _ _) i j := by
    rw [← Matrix.map_apply (f := algebraMap E _), Matrix.map_one _ (map_zero _) (map_one _)]
  refine (V.mem_besselRationalPoints_iff Y).2 ⟨Y.unitaryGroupEquiv.symm (gradedInclusion X m N
    (unitaryEquivOfEq (by rw [gram_standard]; exact unitaryGroupOf_one) γ)), by simp,
    V.ext_gradedCoords Y ?_ ?_⟩ <;>
    refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_)) <;>
    simp only [infiniteGradedCoords_besselLeviSection, finiteGradedCoords_besselLeviSection,
      coe_infiniteGradedCoords, coe_finiteGradedCoords, coe_rationalEmbedding, mul_assoc,
      mul_inv_cancel, mul_one, mul_inv_cancel_left] <;>
    rcases i with i | i <;> rcases j with j | j <;>
    simp only [GeneralLinearGroup.val_map_apply, Grading.coe_unitaryGroupEquiv_symm,
      coe_gradedInclusion, coe_unitaryEquivOfEq, submatrix_apply, map_apply,
      Equiv.apply_symm_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, infinitePart_rationalEmbedding, coe_infiniteRationalEmbedding,
      finitePart_rationalEmbedding, coe_finiteRationalEmbedding, frame_standard, Prod.fst_one,
      Prod.snd_one, inv_one, one_mul, mul_one] <;>
    simp [h₁, h₂]

omit [NumberField E] [IsCMField E] [DecidableEq ι] in
private theorem map_mul_map_prod {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (f₁ : E →+* R₁)
    (f₂ : E →+* R₂) (A : Matrix ι ι R₁) (B : Matrix ι ι R₂) (r : Matrix ι ι E) :
    (Matrix.of (fun i l ↦ (A i l, B i l)) * r.map (f₁.prod f₂)).map Prod.fst = A * r.map f₁ ∧
      (Matrix.of (fun i l ↦ (A i l, B i l)) * r.map (f₁.prod f₂)).map Prod.snd = B * r.map f₂ :=
  ⟨by ext; simp [Matrix.mul_apply, Prod.fst_sum], by ext; simp [Matrix.mul_apply, Prod.snd_sum]⟩

/-- If the graded coordinates of `μ` are unipotent, the pair of its framed components minus `1`
is strictly block triangular for the level `-grade`. -/
private theorem strictBlockTriangular_of_mem_gradedUnipotent {μ : adelicUnitaryGroup E s}
    (hμ₁ : V.infiniteGradedCoords Y μ ∈ gradedUnipotent X m _)
    (hμ₂ : V.finiteGradedCoords Y μ ∈ gradedUnipotent X m _) :
    (Matrix.of (fun i l ↦ (((V.frame.1 * (μ : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 *
      V.frame.1⁻¹ : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)) i l,
      ((V.frame.2 * (μ : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 * V.frame.2⁻¹ :
        GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i l)) - 1).StrictBlockTriangular
      fun i ↦ -gradedGrade X m (Y.indexEquiv i) := fun i l h ↦ by
  have h' : gradedGrade X m (Y.indexEquiv i) ≤ gradedGrade X m (Y.indexEquiv l) := by
    simp only at h; omega
  have h₁ := mem_gradedUnipotent_iff.1 hμ₁ _ _ h'
  have h₂ := mem_gradedUnipotent_iff.1 hμ₂ _ _ h'
  rw [coe_infiniteGradedCoords] at h₁
  rw [coe_finiteGradedCoords] at h₂
  simp only [submatrix_apply, Equiv.symm_apply_apply] at h₁ h₂
  rw [Matrix.sub_apply, sub_eq_zero, Matrix.of_apply]
  rcases eq_or_ne i l with rfl | hil
  · exact Prod.ext (by simpa using h₁) (by simpa using h₂)
  · exact Prod.ext (by simpa [one_apply, hil] using h₁) (by simpa [one_apply, hil] using h₂)

/-- **The unipotent step.** Some compact `K ⊆ G(s)` contains a rational translate `β μ`,
`β ∈ R(E)`, of every `μ ∈ G(s)` whose graded coordinates are unipotent. -/
theorem exists_isCompact_forall_exists_besselRationalPoints_mul_mem_of_mem_gradedUnipotent :
    ∃ K : Set (adelicUnitaryGroup E s), IsCompact K ∧ ∀ μ : adelicUnitaryGroup E s,
      V.infiniteGradedCoords Y μ ∈ gradedUnipotent X m _ →
        V.finiteGradedCoords Y μ ∈ gradedUnipotent X m _ →
          ∃ β ∈ V.besselRationalPoints Y, β * μ ∈ K := by
  -- `q a` shifts an adele `a = (a_∞, a_f)` into the compact set `D` by a rational number.
  obtain ⟨D, hD, hcover⟩ := GlobalNumberFields.exists_isCompact_forall_exists_sub_algebraMap_mem E
  choose q hq using fun a : InfiniteAdeleRing E × 𝔸ᶠ[E] ↦ hcover a
  let f : E →+* InfiniteAdeleRing E × 𝔸ᶠ[E] := (algebraMap E _).prod (algebraMap E _)
  have hfq (a : InfiniteAdeleRing E × 𝔸ᶠ[E]) : f (-q a) + a ∈ D := by
    rw [map_neg, neg_add_eq_sub]; exact hq a
  -- The matrices `B` with entries in `D ∪ {0, 1}` and the frames `x⁻¹ M` of their components are
  -- compact; the unipotent group is unitriangular for the level `-grade`.
  let B : Set (Matrix ι ι (InfiniteAdeleRing E × 𝔸ᶠ[E])) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ insert 0 (insert 1 D)
  have hB : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ (hD.insert 1).insert 0
  let lev (i : ι) : ℤ := -gradedGrade X m (Y.indexEquiv i)
  obtain ⟨K, hK, hKmem⟩ := V.exists_isCompact_forall_exists_rationalEmbedding_mul_mem
    (hB.image (continuous_const.matrix_mul (continuous_id.matrix_map continuous_fst)) :
      IsCompact ((fun M ↦ (↑V.frame.1⁻¹ : Matrix ι ι _) * M.map Prod.fst) '' B))
    (hB.image (continuous_const.matrix_mul (continuous_id.matrix_map continuous_snd)) :
      IsCompact ((fun M ↦ (↑V.frame.2⁻¹ : Matrix ι ι _) * M.map Prod.snd) '' B))
    (unitriangularSubgroup lev E)
  refine ⟨K, hK, fun μ hμ₁ hμ₂ ↦ ?_⟩
  -- A rational unitriangular `r` bounds the frames `(x μ)⁻¹ r = x⁻¹ n r` of the moved space, and
  -- a rational unitriangular isometry `β` then moves `μ` into `K`.
  rw [← inv_mem_iff, ← map_inv] at hμ₁ hμ₂
  obtain ⟨r, hr, hrB⟩ := exists_mem_unitriangularSubgroup_mul_map_apply_mem f (map_zero f)
    (map_one f) hfq (V.strictBlockTriangular_of_mem_gradedUnipotent Y hμ₁ hμ₂)
  obtain ⟨β, hβH, hβK⟩ := hKmem μ r hr
    ⟨_, fun i _ k _ ↦ hrB i k, by beta_reduce; rw [(map_mul_map_prod ..).1]; simp [mul_assoc]⟩
    ⟨_, fun i _ k _ ↦ hrB i k, by beta_reduce; rw [(map_mul_map_prod ..).2]; simp [mul_assoc]⟩
  refine ⟨V.rationalEmbedding β, ?_, hβK⟩
  -- `β` is unitriangular, so it lies in the unipotent group and hence in `R(E)`.
  refine (V.mem_besselRationalPoints_iff Y).2 ⟨β, gradedUnipotent_le_gradedBesselGroup
    (mem_gradedUnipotent_iff.2 fun i j h ↦ ?_), rfl⟩
  rw [Grading.coe_unitaryGroupEquiv, submatrix_apply, blockUnitriangular_iff_forall_le.1
    ((mem_unitriangularSubgroup _).1 hβH) _ _ (by simpa [lev] using h)]
  exact congrFun (congrFun (submatrix_one_equiv Y.indexEquiv.symm) i) j

/-- **The rational Bessel group is cocompact.** For `N ≠ 0` there is a compact set `K ⊆ G(s)`
such that every `g ∈ R(𝔸)` has a rational point `γ ∈ R(E)` with `γ g ∈ K`. -/
theorem exists_isCompact_forall_exists_besselRationalPoints_mul_mem (hN : N ≠ 0) :
    ∃ K : Set (adelicUnitaryGroup E s), IsCompact K ∧
      ∀ g ∈ V.besselGroup Y, ∃ γ ∈ V.besselRationalPoints Y, γ * g ∈ K := by
  obtain ⟨K, hK, hKmem⟩ :=
    V.exists_isCompact_forall_exists_besselRationalPoints_mul_mem_of_mem_gradedUnipotent Y
  -- The definite group `U(X)` has a compact set `C` whose rational translates cover it.
  obtain ⟨C, hC, hΓC⟩ := (standard E X).exists_isCompact_rationalPoints_mul_eq_univ
  refine ⟨K * (V.besselLeviSection Y '' C), hK.mul (hC.image (V.continuous_besselLeviSection Y)),
    fun g hg ↦ ?_⟩
  -- `γ = σ(δ⁻¹)` moves the Levi part of `g` to `c ∈ C`.
  obtain ⟨δ, hδ, c, hc, hδc⟩ := hΓC.ge (Set.mem_univ (V.besselLevi Y ⟨g, hg⟩))
  let γ := V.besselLeviSection Y δ⁻¹
  have hγ : γ ∈ V.besselRationalPoints Y :=
    V.besselLeviSection_mem_besselRationalPoints Y (inv_mem hδ)
  have hγg : γ * g ∈ V.besselGroup Y := mul_mem (V.besselRationalPoints_le_besselGroup Y hγ) hg
  have hlevi : V.besselLevi Y ⟨γ * g, hγg⟩ = c := by
    rw [show (⟨γ * g, hγg⟩ : V.besselGroup Y) =
      ⟨γ, V.besselLeviSection_mem_besselGroup Y _⟩ * ⟨g, hg⟩ from Subtype.ext rfl, map_mul,
      besselLevi_besselLeviSection, ← hδc, inv_mul_cancel_left]
  -- The unipotent part `μ = γ g σ(c)⁻¹` is moved into `K` by some `β ∈ R(E)`.
  obtain ⟨hμ₁, hμ₂⟩ := V.mul_inv_besselLeviSection_besselLevi_mem_gradedUnipotent Y hN ⟨γ * g, hγg⟩
  rw [hlevi] at hμ₁ hμ₂
  obtain ⟨β, hβ, hβK⟩ := hKmem _ hμ₁ hμ₂
  refine ⟨β * γ, mul_mem hβ hγ, ?_⟩
  rw [show β * γ * g = β * (γ * g * (V.besselLeviSection Y c)⁻¹) * V.besselLeviSection Y c by
    group]
  exact Set.mul_mem_mul hβK ⟨c, hc, rfl⟩

end TauCeti.FramedHermitianSpace
