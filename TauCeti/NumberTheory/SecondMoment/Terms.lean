/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors.Adjugate
public import TauCeti.NumberTheory.SecondMoment.LatticeGroup
public import TauCeti.NumberTheory.SecondMoment.LevelForms
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# Terms over a block, class unipotent groups, and integrality of frame products

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ`, prime `N = π conj(π)`, level `M = p₀ p₁`, and a distinguished
index `k₀ : κ`. For each rational class `c : S.Classes` (`U(X₀)(E) \ U(X₀)(𝔸_f) / K_X`), let
`h_c = S.classRep k₀ c` be the image in `S.latticeUnitaryGroup k₀` of the chosen representative
`c.out`.

A rational element `γ ∈ G(E)` is a **term over `(c, s, c')`** (`S.termsOver k₀ c s c'`) when
`h_c⁻¹ γ h_c'` lies in the lattice stabiliser `K = S.latticeStabilizer k₀` and has reduction
`s : S.ResidueGL`. The **class unipotent group** `S.classUnipotent k₀ c` consists of the rational
unipotent elements `u ∈ U` with `h_c⁻¹ u h_c ∈ K(M)`, and `S.classUnipotent₀ k₀ c` is its
subgroup of elements fixing every vector of the standard frame `f = (e₀, …, e_{ϱ-1}, z)` — the
moves used when counting frames over a lattice.

In the lattice basis `S.classBasis k₀ c = ι(c.out) · besselLatticeBasis`, the translate
`h_c⁻¹ γ h_c'` has the same frame Gram matrix as `γ` (`frameGram_translateByClassReps`), and its
isotropic rows agree with those of `γ`. Consequently, for every term `γ ∈ S.termsOver k₀ c s c'`,
both the frame Gram matrix `frameGram (middleGram S.N) γ` and the shared-vectors matrix
`besselSharedVectors (middleGram S.N) j γ` have entries integral over `ℤ`.

## Main definitions

* `TauCeti.SecondMoment.Filling.classRep`: the image `h_c` in `GFin` of `c.out`.
* `TauCeti.SecondMoment.Filling.classBasis`: the change-of-basis matrix
  `ι(c.out) · besselLatticeBasis`.
* `TauCeti.SecondMoment.Filling.translateByClassReps`: `h_c⁻¹ γ h_c' ∈ GFin`.
* `TauCeti.SecondMoment.Filling.termsOver`: rational terms over a block `(c, s, c')`.
* `TauCeti.SecondMoment.Filling.classUnipotent`: the congruence unipotent group `U_c(M)`.
* `TauCeti.SecondMoment.Filling.classUnipotent₀`: the frame-fixing moves `U⁰_c(M)`.

## Main results

* `TauCeti.SecondMoment.Filling.mul_mem_termsOver`, `inv_mem_termsOver`, `one_mem_termsOver`:
  groupoid-like closure of terms over blocks.
* `TauCeti.SecondMoment.Filling.mul_mem_termsOver_of_mem_classUnipotent`,
  `mul_mem_termsOver_of_mem_classUnipotent₀`: moves preserve the set of terms over `(c, s, c')`.
* `TauCeti.SecondMoment.Filling.submatrix_besselFrame_translateByClassReps`,
  `frameGram_translateByClassReps`: the frame image and frame Gram matrix of `h_c⁻¹ γ h_c'`.
* `TauCeti.SecondMoment.Filling.isIntegral_frameGram_of_mem_termsOver`: the frame Gram entries of
  a term are algebraic integers.
* `TauCeti.SecondMoment.Filling.isIntegral_besselSharedVectors_of_mem_termsOver`: the shared-vector
  entries of a term are algebraic integers.

## References

* Adapted from `New.Filling.classRep`, `New.Filling.translateByClassReps`, `New.Filling.termsOver`,
  `New.Filling.classUnipotent`, and `New.Filling.classUnipotent₀` in
  `grh/src/New/Spanning/Unfolding/Setup.lean`; from `New.Filling.termsOver.mul`,
  `New.Filling.termsOver.inv`, `New.Filling.frameImage_translateByClassReps`,
  `New.Filling.frameGram_translateByClassReps`, and `New.Filling.isIntegral_frameProducts` in
  `grh/src/New/Spanning/Unfolding/Terms.lean`; and from
  `New.Filling.mul_mem_termsOver_of_mem_classUnipotent₀` and `New.Filling.isIntegral_sharedVectors`
  in `grh/src/New/Spanning/RemainingTerms/FramesOverLattice.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-! ### Class representatives, class basis, and translates -/

/-- The image `h_c` in `S.latticeUnitaryGroup k₀` of the chosen representative `c.out` of a class
`c : S.Classes`. -/
def classRep (k₀ : κ) (c : S.Classes) : S.latticeUnitaryGroup k₀ :=
  S.inclHFin k₀ (Quotient.out c)

/-- Unfolding lemma for `TauCeti.SecondMoment.Filling.classRep`. -/
theorem classRep_def (k₀ : κ) (c : S.Classes) :
    S.classRep k₀ c = S.inclHFin k₀ (Quotient.out c) :=
  (rfl)

/-- The change-of-basis matrix `ι(c.out) · besselLatticeBasis` in `GL_r(𝔸_f)` for the lattice
`h_c Λ₀` of a class `c`. -/
def classBasis (k₀ : κ) (c : S.Classes) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E] :=
  (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv (Quotient.out c)) :
    GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * besselLatticeBasis κ k₀ ϱ S.π

/-- Unfolding lemma for `TauCeti.SecondMoment.Filling.classBasis`. -/
theorem classBasis_def (k₀ : κ) (c : S.Classes) :
    S.classBasis k₀ c =
      (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv (Quotient.out c)) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * besselLatticeBasis κ k₀ ϱ S.π :=
  (rfl)

/-- The matrix of `S.classRep k₀ c` in `GL_r(𝔸_f)` is `besselLatticeBasis⁻¹ * classBasis`. -/
theorem coe_classRep (k₀ : κ) (c : S.Classes) :
    (S.classRep k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ * S.classBasis k₀ c := by
  rw [classRep_def, coe_inclHFin, classBasis_def, mul_assoc]

/-- The change of basis `S.classBasis k₀ c` intertwines the standard and lattice Gram matrices. -/
theorem conjTranspose_classBasis_mul_splitGram_mul (k₀ : κ) (c : S.Classes) :
    ((S.classBasis k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])ᴴ *
        splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])) *
      ((S.classBasis k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      splitGram ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) := by
  have hh :
      ((splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv (Quotient.out c)) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])ᴴ *
      splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])) *
      ((splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv (Quotient.out c)) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])) := by
    simpa [star_eq_conjTranspose] using
      (mem_unitaryGroupOf_iff.1
        (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv (Quotient.out c))).property)
  have hB := conjTranspose_besselLatticeBasis_mul_splitGram_mul κ k₀ ϱ S.π (S.N : 𝔸ᶠ[E])
    (by rw [mul_comm, S.π_mul_star])
  have hconj (H B J : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (hH : Hᴴ * J * H = J) :
      (H * B)ᴴ * J * (H * B) = Bᴴ * J * B := by
    calc
      (H * B)ᴴ * J * (H * B) = Bᴴ * (Hᴴ * J * H) * B := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Bᴴ * J * B := by rw [hH]
  rw [classBasis_def, Units.val_mul, hconj _ _ _ hh, hB]

/-- The translate `h_c⁻¹ γ h_c'` of a rational element `γ ∈ G(E)` by the representatives of two
classes `c, c'`, in `S.latticeUnitaryGroup k₀`. -/
def translateByClassReps (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.latticeUnitaryGroup k₀ :=
  (S.classRep k₀ c)⁻¹ * S.ratToFin k₀ γ * S.classRep k₀ c'

/-- Unfolding lemma for `TauCeti.SecondMoment.Filling.translateByClassReps`. -/
theorem translateByClassReps_def (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.translateByClassReps k₀ c c' γ =
      (S.classRep k₀ c)⁻¹ * S.ratToFin k₀ γ * S.classRep k₀ c' :=
  (rfl)

/-- Translating `1` between equal classes gives `1`. -/
@[simp]
theorem translateByClassReps_one (k₀ : κ) (c : S.Classes) :
    S.translateByClassReps k₀ c c 1 = 1 := by
  simp [translateByClassReps_def]

/-- Translates compose along matching intermediate classes. -/
theorem translateByClassReps_mul (k₀ : κ) (c c' c'' : S.Classes)
    (γ₁ γ₂ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.translateByClassReps k₀ c c' γ₁ * S.translateByClassReps k₀ c' c'' γ₂ =
      S.translateByClassReps k₀ c c'' (γ₁ * γ₂) := by
  simp [translateByClassReps_def, mul_assoc]

/-- Taking the inverse swaps the two classes. -/
@[simp]
theorem translateByClassReps_inv (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    (S.translateByClassReps k₀ c c' γ)⁻¹ = S.translateByClassReps k₀ c' c γ⁻¹ := by
  simp [translateByClassReps_def, mul_assoc]

/-- In `GL_r(𝔸_f)`, `h_c⁻¹ γ h_c'` is `(classBasis c)⁻¹ * γ * classBasis c'`. -/
theorem coe_translateByClassReps (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    (S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (S.classBasis k₀ c)⁻¹ *
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL (BesselIndex ϱ κ) E) *
        S.classBasis k₀ c' := by
  simp [translateByClassReps_def, coe_classRep, coe_ratToFin, mul_assoc]

/-! ### Terms over a block and class unipotent groups -/

/-- The **terms over a block** `(c, s, c')`: the rational elements `γ ∈ G(E)` for which
`h_c⁻¹ γ h_c'` lies in the lattice stabiliser `K = S.latticeStabilizer k₀` and has reduction
`s : S.ResidueGL`. -/
def termsOver (k₀ : κ) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :=
  {γ | ∃ k : S.latticeStabilizer k₀,
    S.reduction k₀ k = s ∧ (k : S.latticeUnitaryGroup k₀) = S.translateByClassReps k₀ c c' γ}

/-- Unfolding lemma for `TauCeti.SecondMoment.Filling.termsOver`. -/
theorem termsOver_def (k₀ : κ) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    S.termsOver k₀ c s c' =
      {γ | ∃ k : S.latticeStabilizer k₀,
        S.reduction k₀ k = s ∧ (k : S.latticeUnitaryGroup k₀) = S.translateByClassReps k₀ c c' γ} :=
  (rfl)

/-- Membership in `S.termsOver k₀ c s c'`. -/
theorem mem_termsOver_iff {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    γ ∈ S.termsOver k₀ c s c' ↔
      ∃ k : S.latticeStabilizer k₀,
        S.reduction k₀ k = s ∧ (k : S.latticeUnitaryGroup k₀) = S.translateByClassReps k₀ c c' γ :=
  Iff.rfl

/-- `1` is a term over `(c, 1, c)`. -/
@[simp]
theorem one_mem_termsOver (k₀ : κ) (c : S.Classes) : (1 : _) ∈ S.termsOver k₀ c 1 c :=
  ⟨1, map_one _, by simp⟩

/-- Multiplying a term over `(c, s₁, c')` by a term over `(c', s₂, c'')` gives a term over
`(c, s₁ * s₂, c'')`. -/
theorem mul_mem_termsOver {k₀ : κ} {c c' c'' : S.Classes} {s₁ s₂ : S.ResidueGL}
    {γ₁ γ₂ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (h₁ : γ₁ ∈ S.termsOver k₀ c s₁ c') (h₂ : γ₂ ∈ S.termsOver k₀ c' s₂ c'') :
    γ₁ * γ₂ ∈ S.termsOver k₀ c (s₁ * s₂) c'' := by
  obtain ⟨k₁, rfl, hk₁⟩ := h₁
  obtain ⟨k₂, rfl, hk₂⟩ := h₂
  refine ⟨k₁ * k₂, map_mul _ _ _, ?_⟩
  simp [hk₁, hk₂, translateByClassReps_mul]

/-- The inverse of a term over `(c, s, c')` is a term over `(c', s⁻¹, c)`. -/
theorem inv_mem_termsOver {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (h : γ ∈ S.termsOver k₀ c s c') : γ⁻¹ ∈ S.termsOver k₀ c' s⁻¹ c := by
  obtain ⟨k, rfl, hk⟩ := h
  refine ⟨k⁻¹, map_inv _ _, ?_⟩
  simp [hk]

/-- The translate `h_c⁻¹ γ h_c'` of a term over `(c, s, c')` lies in `S.latticeStabilizer k₀`. -/
theorem mem_latticeStabilizer_of_mem_termsOver {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (h : γ ∈ S.termsOver k₀ c s c') :
    S.translateByClassReps k₀ c c' γ ∈ S.latticeStabilizer k₀ := by
  obtain ⟨k, -, hk⟩ := h
  rw [← hk]
  exact k.property

/-- Every entry of `h_c⁻¹ γ h_c'` is an integral finite adele for `γ ∈ S.termsOver k₀ c s c'`. -/
theorem entries_mem_integralAdeles_of_mem_termsOver {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (h : γ ∈ S.termsOver k₀ c s c') (i j : BesselIndex ϱ κ) :
    ((S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) i j ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E :=
  S.mem_latticeStabilizer_iff.1 (S.mem_latticeStabilizer_of_mem_termsOver h) i j

/-- The **class unipotent group** `U_c(M)`: the rational unipotent elements `u ∈ besselU` with
`h_c⁻¹ u h_c ∈ K(M)`. -/
def classUnipotent (k₀ : κ) (c : S.Classes) :
    Subgroup (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :=
  besselU ϱ (middleGram (κ := κ) (S.N : E)) ⊓
    ((S.principalLevel k₀).comap (MulAut.conj (S.classRep k₀ c)⁻¹).toMonoidHom).comap
      (S.ratToFin k₀)

/-- Unfolding lemma for `TauCeti.SecondMoment.Filling.classUnipotent`. -/
theorem classUnipotent_def (k₀ : κ) (c : S.Classes) :
    S.classUnipotent k₀ c =
      besselU ϱ (middleGram (κ := κ) (S.N : E)) ⊓
        ((S.principalLevel k₀).comap (MulAut.conj (S.classRep k₀ c)⁻¹).toMonoidHom).comap
          (S.ratToFin k₀) :=
  (rfl)

/-- Membership in `U_c(M)`: `u ∈ besselU` and `h_c⁻¹ u h_c ∈ K(M)`. -/
theorem mem_classUnipotent_iff {k₀ : κ} {c : S.Classes}
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    u ∈ S.classUnipotent k₀ c ↔
      u ∈ besselU ϱ (middleGram (κ := κ) (S.N : E)) ∧
        S.translateByClassReps k₀ c c u ∈ S.principalLevel k₀ := by
  simp [classUnipotent_def, translateByClassReps_def]

/-- The **frame-fixing class unipotent group** `U⁰_c(M)` (the moves for the class `c`): the
elements of `U_c(M)` that fix every vector of the standard frame. -/
def classUnipotent₀ (k₀ : κ) (c : S.Classes) :
    Subgroup (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :=
  S.classUnipotent k₀ c ⊓ besselU0 ϱ (middleGram (κ := κ) (S.N : E))

/-- Unfolding lemma for `TauCeti.SecondMoment.Filling.classUnipotent₀`. -/
theorem classUnipotent₀_def (k₀ : κ) (c : S.Classes) :
    S.classUnipotent₀ k₀ c =
      S.classUnipotent k₀ c ⊓ besselU0 ϱ (middleGram (κ := κ) (S.N : E)) :=
  (rfl)

/-- Membership in `U⁰_c(M)`: `u ∈ U_c(M)` and `u ∈ besselU0`. -/
theorem mem_classUnipotent₀_iff {k₀ : κ} {c : S.Classes}
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    u ∈ S.classUnipotent₀ k₀ c ↔
      u ∈ S.classUnipotent k₀ c ∧ u ∈ besselU0 ϱ (middleGram (κ := κ) (S.N : E)) :=
  Iff.rfl

/-- `U⁰_c(M) ≤ U_c(M)`. -/
theorem classUnipotent₀_le_classUnipotent (k₀ : κ) (c : S.Classes) :
    S.classUnipotent₀ k₀ c ≤ S.classUnipotent k₀ c :=
  inf_le_left

/-- Every move in `U⁰_c(M)` lies in `besselU0` and hence fixes the standard frame. -/
theorem classUnipotent₀_le_besselU0 (k₀ : κ) (c : S.Classes) :
    S.classUnipotent₀ k₀ c ≤ besselU0 ϱ (middleGram (κ := κ) (S.N : E)) :=
  inf_le_right

/-- Every element of `U_c(M)` is a term over `(c, 1, c)`. -/
theorem mem_termsOver_one_of_mem_classUnipotent {k₀ : κ} {c : S.Classes}
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ S.classUnipotent k₀ c) : u ∈ S.termsOver k₀ c 1 c := by
  obtain ⟨hk, hred⟩ := S.mem_principalLevel_iff.1 (S.mem_classUnipotent_iff.1 hu).2
  exact ⟨⟨S.translateByClassReps k₀ c c u, hk⟩, hred, rfl⟩

/-- Left multiplication by `u ∈ U_c(M)` preserves the set of terms over `(c, s, c')`. -/
theorem mul_mem_termsOver_of_mem_classUnipotent {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {u γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ S.classUnipotent k₀ c) (hγ : γ ∈ S.termsOver k₀ c s c') :
    u * γ ∈ S.termsOver k₀ c s c' := by
  simpa using S.mul_mem_termsOver (S.mem_termsOver_one_of_mem_classUnipotent hu) hγ

/-- Right multiplication by `u ∈ U_c'(M)` preserves the set of terms over `(c, s, c')`. -/
theorem mul_right_mem_termsOver_of_mem_classUnipotent {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') (hu : u ∈ S.classUnipotent k₀ c') :
    γ * u ∈ S.termsOver k₀ c s c' := by
  simpa using S.mul_mem_termsOver hγ (S.mem_termsOver_one_of_mem_classUnipotent hu)

/-- Left multiplication by a move `u ∈ U⁰_c(M)` preserves the set of terms over `(c, s, c')`. -/
theorem mul_mem_termsOver_of_mem_classUnipotent₀ {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {u γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ S.classUnipotent₀ k₀ c) (hγ : γ ∈ S.termsOver k₀ c s c') :
    u * γ ∈ S.termsOver k₀ c s c' :=
  S.mul_mem_termsOver_of_mem_classUnipotent (S.classUnipotent₀_le_classUnipotent k₀ c hu) hγ

/-- Right multiplication by a move `u ∈ U⁰_c'(M)` preserves the set of terms over `(c, s, c')`. -/
theorem mul_right_mem_termsOver_of_mem_classUnipotent₀ {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') (hu : u ∈ S.classUnipotent₀ k₀ c') :
    γ * u ∈ S.termsOver k₀ c s c' :=
  S.mul_right_mem_termsOver_of_mem_classUnipotent hγ (S.classUnipotent₀_le_classUnipotent k₀ c' hu)

/-! ### Frame images, frame Gram matrices, and integrality for terms -/

/-- `S.classBasis k₀ c` fixes every vector of the standard frame `besselFrame`. -/
private theorem classBasis_apply_besselFrame (k₀ : κ) (c : S.Classes) (i : BesselIndex ϱ κ)
    (a : Fin (ϱ + 1)) :
    ((S.classBasis k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) i (besselFrame a) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) i (besselFrame a) := by
  rw [classBasis_def, Units.val_mul, coe_splitInclusion, coe_besselLatticeBasis]
  induction a using Fin.lastCases with
  | last =>
    rcases i with b | (m | ⟨⟩) | b <;>
      simp [besselFrame_last, BesselIndex.z, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply]
  | cast a =>
    rcases i with b | (m | ⟨⟩) | b <;>
      simp [besselFrame_castSucc, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- The inverse `(S.classBasis k₀ c)⁻¹` acts as the identity on the first isotropic block `.inl`. -/
private theorem classBasis_inv_apply_inl (k₀ : κ) (c : S.Classes) (i : Fin ϱ)
    (j : BesselIndex ϱ κ) :
    (((S.classBasis k₀ c)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (.inl i) j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (.inl i) j := by
  rw [classBasis_def, _root_.mul_inv_rev, Units.val_mul, coe_besselLatticeBasis_inv]
  have hinv :
      ((splitInclusion ϱ (S.N : 𝔸ᶠ[E])
          (unitarySubgroupUnitsEquiv (Quotient.out c)) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])⁻¹) =
      (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv (Quotient.out c))⁻¹ :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) := by
    rw [← InvMemClass.coe_inv, ← map_inv]
  have hfb (A B : Matrix ((κ ⊕ Unit) ⊕ Fin ϱ) ((κ ⊕ Unit) ⊕ Fin ϱ) 𝔸ᶠ[E]) :
      (Matrix.fromBlocks (1 : Matrix (Fin ϱ) (Fin ϱ) 𝔸ᶠ[E]) 0 0 A *
        Matrix.fromBlocks (1 : Matrix (Fin ϱ) (Fin ϱ) 𝔸ᶠ[E]) 0 0 B) (.inl i) j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (.inl i) j := by
    rw [fromBlocks_multiply]
    rcases j with b | (m | ⟨⟩) | b <;> simp [Matrix.one_apply]
  rw [hinv, coe_splitInclusion]
  exact hfb _ _

/-- The frame image of `h_c⁻¹ γ h_c'` in the lattice basis is `(classBasis c)⁻¹` times the
finite adelic image of the frame image of `γ`. -/
theorem submatrix_besselFrame_translateByClassReps (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    ((S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]).submatrix id besselFrame =
      (((S.classBasis k₀ c)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        (((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).submatrix
          id besselFrame).map (algebraMap E 𝔸ᶠ[E]) := by
  refine Matrix.ext fun i a ↦ ?_
  rw [submatrix_apply, coe_translateByClassReps, Units.val_mul, Units.val_mul, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, id_eq, Matrix.map_apply, submatrix_apply,
    GeneralLinearGroup.map_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg
    ((((S.classBasis k₀ c)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) i j * ·) ?_
  calc
    ∑ l, algebraMap E 𝔸ᶠ[E] (((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) j l) *
        ((S.classBasis k₀ c' : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) l (besselFrame a)
      = ∑ l, algebraMap E 𝔸ᶠ[E] (((γ : GL (BesselIndex ϱ κ) E) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) j l) *
          (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) l (besselFrame a) :=
        Finset.sum_congr rfl fun l _ ↦ congrArg _ (S.classBasis_apply_besselFrame k₀ c' l a)
    _ = algebraMap E 𝔸ᶠ[E] (((γ : GL (BesselIndex ϱ κ) E) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) j (besselFrame a)) := by
        simp [Matrix.one_apply]

/-- The frame Gram matrix of `h_c⁻¹ γ h_c'` in the lattice basis is the finite adelic image of the
frame Gram matrix of `γ`. -/
theorem frameGram_translateByClassReps (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    frameGram (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E]))
        ((S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (frameGram (middleGram (κ := κ) (S.N : E))
        ((γ : GL (BesselIndex ϱ κ) E) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)).map (algebraMap E 𝔸ᶠ[E]) := by
  refine Matrix.ext fun a b ↦ ?_
  have hgram :
      splitGram ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) *
        (((S.classBasis k₀ c)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
        ((S.classBasis k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])ᴴ *
          splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])) := by
    rw [← S.conjTranspose_classBasis_mul_splitGram_mul k₀ c, Matrix.mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have hframe := S.submatrix_besselFrame_translateByClassReps k₀ c c' γ
  have hcol : ∀ j,
      ((S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) j (besselFrame b) =
      ((((S.classBasis k₀ c)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        (((γ : GL (BesselIndex ϱ κ) E) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).submatrix id besselFrame).map
            (algebraMap E 𝔸ᶠ[E])) j b :=
    fun j ↦ congrFun (congrFun hframe j) b
  rw [frameGram_apply, Matrix.mul_apply, Matrix.map_apply, frameGram_apply]
  trans ((splitGram ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) *
      (((S.classBasis k₀ c)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])) *
      (((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).submatrix id besselFrame).map
          (algebraMap E 𝔸ᶠ[E]))
      (besselFrame a) b
  · rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hcol j)
  rw [hgram, Matrix.mul_apply]
  have hrow : ∀ j, (((S.classBasis k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])ᴴ) (besselFrame a) j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (besselFrame a) j := fun j ↦ by
    rw [conjTranspose_apply, S.classBasis_apply_besselFrame]
    by_cases h : j = besselFrame a <;> simp [Matrix.one_apply, h, eq_comm]
  simp_rw [Matrix.mul_apply, hrow]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.map_apply, submatrix_apply, id_eq, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
  have hs := congrFun (congrFun (map_splitGram (algebraMap E 𝔸ᶠ[E]) ϱ
    (middleGram (κ := κ) (S.N : E))) (besselFrame a)) j
  simpa [map_middleGram] using hs.symm

/-- The entries of `splitGram ϱ (latticeMiddleGram κ k₀ S.N)` are integral finite adeles. -/
private theorem splitGram_latticeMiddleGram_mem_integralAdeles (k₀ : κ)
    (i j : BesselIndex ϱ κ) :
    splitGram ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) i j ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  have h0 : (0 : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := zero_mem _
  have h1 : (1 : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := one_mem _
  have hm1 : (-1 : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := neg_mem h1
  have hN : (-(S.N : 𝔸ᶠ[E])) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    neg_mem (natCast_mem _ S.N)
  rcases i with a | (m | ⟨⟩) | a <;> rcases j with b | (n | ⟨⟩) | b <;>
    simp [-FiniteAdeleRing.mem_integralAdeles, Matrix.one_apply,
      apply_ite (· ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E), h0, h1, hm1, hN]

/-- If `γ` is a term over `(c, s, c')`, then every entry of its frame Gram matrix
`frameGram (middleGram S.N) γ` is integral over `ℤ`. -/
theorem isIntegral_frameGram_of_mem_termsOver {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') (a b : Fin (ϱ + 1)) :
    IsIntegral ℤ (frameGram (middleGram (κ := κ) (S.N : E))
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a b) := by
  have hmap := congrFun (congrFun (S.frameGram_translateByClassReps k₀ c c' γ) a) b
  rw [Matrix.map_apply] at hmap
  have hint : algebraMap E 𝔸ᶠ[E] (frameGram (middleGram (κ := κ) (S.N : E))
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a b) ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    rw [← hmap, frameGram_apply]
    exact Matrix.mul_apply_mem (S.splitGram_latticeMiddleGram_mem_integralAdeles k₀)
      (S.entries_mem_integralAdeles_of_mem_termsOver hγ) (besselFrame a) (besselFrame b)
  obtain ⟨z, hz⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff _).1 hint
  rw [← hz]
  exact z.property

/-- If `γ` is a term over `(c, s, c')`, then every entry of its shared-vectors matrix
`besselSharedVectors (middleGram S.N) j γ` is integral over `ℤ`. -/
theorem isIntegral_besselSharedVectors_of_mem_termsOver {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') (j : Fin (ϱ + 2)) (a : Fin ϱ) (b : Fin (ϱ + 1)) :
    IsIntegral ℤ (besselSharedVectors (middleGram (κ := κ) (S.N : E)) j
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a b) := by
  rw [besselSharedVectors_apply]
  split_ifs with hjb
  · obtain ⟨Y', hY'⟩ := Matrix.exists_map_subtype_val_eq (s := (integralClosure ℤ E : Set E))
      (M := rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j)
        (frameGram (middleGram (κ := κ) (S.N : E))
          ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)))
      fun p q ↦ by
        rw [rowPad_apply]
        split_ifs
        · exact S.isIntegral_frameGram_of_mem_termsOver hγ p q
        · simp only [Matrix.one_apply]
          split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
    have hadj (p q : Fin (ϱ + 1)) :
        (rowPad (fun i : Fin (ϱ + 1) ↦ i.val < j)
          (frameGram (middleGram (κ := κ) (S.N : E))
            ((γ : GL (BesselIndex ϱ κ) E) :
              Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E))).adjugate p q ∈
          integralClosure ℤ E := by
      have hmap : (integralClosure ℤ E).val.toRingHom.mapMatrix Y' = _ := hY'
      rw [← hmap, ← RingHom.map_adjugate]
      exact (Y'.adjugate p q).property
    have hframe (p : Fin ϱ) (q : Fin (ϱ + 1)) :
        ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).submatrix
          id besselFrame (.inl p) q ∈ integralClosure ℤ E := by
      have hentry := S.entries_mem_integralAdeles_of_mem_termsOver hγ (.inl p) (besselFrame q)
      have hsub := congrFun
        (congrFun (S.submatrix_besselFrame_translateByClassReps k₀ c c' γ) (.inl p)) q
      simp only [submatrix_apply, id_eq, Matrix.mul_apply, S.classBasis_inv_apply_inl,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Matrix.map_apply] at hsub
      rw [hsub] at hentry
      obtain ⟨z, hz⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff _).1 hentry
      rw [submatrix_apply, id_eq, ← hz]
      exact z.property
    rw [Matrix.mul_apply]
    exact IsIntegral.sum _ fun k _ ↦ (hframe a k).mul (hadj k b)
  · exact isIntegral_zero

end TauCeti.SecondMoment.Filling
