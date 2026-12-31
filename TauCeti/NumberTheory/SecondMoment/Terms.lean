/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors.Adjugate
public import TauCeti.NumberTheory.SecondMoment.LatticeGroup
public import TauCeti.NumberTheory.SecondMoment.LevelForms
import TauCeti.Data.Matrix.Basic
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
`h_c⁻¹ γ h_c'` has the same frame Gram matrix as `γ` (`frameGram_translateByClassReps`), and the
`e_a`-rows of its frame image `(h_c⁻¹ γ h_c').submatrix id besselFrame` (the columns
`e₀, …, e_{ϱ-1}, z`) agree with those of the frame image of `γ`. Consequently, for every term
`γ ∈ S.termsOver k₀ c s c'`, both the frame Gram matrix `frameGram (middleGram S.N) γ` and the
shared-vectors matrix `besselSharedVectors (middleGram S.N) j γ` have entries integral over `ℤ`.

## Main definitions

* `TauCeti.SecondMoment.Filling.classRep`: the image `h_c` in `S.latticeUnitaryGroup k₀` of
  `c.out`.
* `TauCeti.SecondMoment.Filling.classBasis`: the change-of-basis matrix
  `ι(c.out) · besselLatticeBasis`.
* `TauCeti.SecondMoment.Filling.translateByClassReps`: `h_c⁻¹ γ h_c' ∈ S.latticeUnitaryGroup k₀`.
* `TauCeti.SecondMoment.Filling.termsOver`: rational terms over a block `(c, s, c')`.
* `TauCeti.SecondMoment.Filling.classUnipotent`: the congruence unipotent group `U_c(M)`.
* `TauCeti.SecondMoment.Filling.classUnipotent₀`: the frame-fixing moves `U⁰_c(M)`.

## Main results

* `TauCeti.SecondMoment.Filling.mem_termsOver_iff`, `mem_termsOver_one_iff`: characterizations of
  terms over `(c, s, c')` and over the identity block `(c, 1, c')`.
* `TauCeti.SecondMoment.Filling.mul_mem_termsOver`, `inv_mem_termsOver`, `one_mem_termsOver`:
  groupoid-like closure of terms over blocks.
* `TauCeti.SecondMoment.Filling.translateByClassReps_mem_latticeStabilizer_of_mem_termsOver`,
  `translateByClassReps_apply_mem_integralAdeles_of_mem_termsOver`: integrality of translates of
  terms.
* `TauCeti.SecondMoment.Filling.mul_mem_termsOver_of_mem_classUnipotent`,
  `mul_mem_termsOver_of_mem_classUnipotent₀`: moves preserve the set of terms over `(c, s, c')`.
* `TauCeti.SecondMoment.Filling.classBasis_mem_columnRowFixingSubgroup`,
  `classBasis_mem_columnRowFixingSubgroup_range_besselFrame`,
  `classBasis_apply_inl`, `classBasis_inv_apply_inl`: action of `classBasis` on the standard frame
  and isotropic rows.
* `TauCeti.SecondMoment.Filling.submatrix_besselFrame_translateByClassReps`,
  `frameGram_translateByClassReps`: the frame image and frame Gram matrix of `h_c⁻¹ γ h_c'`.
* `TauCeti.SecondMoment.Filling.isIntegral_frameGram_of_mem_termsOver`,
  `isIntegral_apply_inl_besselFrame_of_mem_termsOver`,
  `isIntegral_besselSharedVectors_of_mem_termsOver`: integrality over `ℤ` of the frame Gram
  entries, isotropic frame coordinates, and shared-vector entries of a term.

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

/-- The matrix `ι(c.out) · besselLatticeBasis` in `GL_r(𝔸_f)` whose columns, in standard
coordinates, are the translates by `ι(c.out)` of the lattice basis `besselLatticeBasis κ k₀ ϱ S.π`;
their integral span is the translate by `ι(c.out)` of the lattice stabilised by
`S.latticeStabilizer k₀`. -/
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
@[simp]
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
  have hh := mem_unitaryGroupOf_iff.1
    (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv (Quotient.out c))).property
  rw [classBasis_def, Units.val_mul,
    Matrix.conjTranspose_mul_mul_mul_of_star_mul_mul_eq hh,
    conjTranspose_besselLatticeBasis_mul_splitGram_mul κ k₀ ϱ S.π (S.N : 𝔸ᶠ[E])
      (by rw [mul_comm, S.π_mul_star])]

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
@[simp]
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
@[simp]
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

/-- Membership in `S.termsOver k₀ c s c'`: `h_c⁻¹ γ h_c'` lies in `S.latticeStabilizer k₀` and
reduces to `s`. -/
theorem mem_termsOver_iff {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    γ ∈ S.termsOver k₀ c s c' ↔
      ∃ hk : S.translateByClassReps k₀ c c' γ ∈ S.latticeStabilizer k₀,
        S.reduction k₀ ⟨S.translateByClassReps k₀ c c' γ, hk⟩ = s :=
  ⟨fun ⟨k, hs, hk⟩ ↦ ⟨hk ▸ k.property, by simpa [← hk] using hs⟩,
    fun ⟨hk, hs⟩ ↦ ⟨⟨_, hk⟩, hs, rfl⟩⟩

/-- A rational element `γ` is a term over the identity block `(c, 1, c')` if and only if its
translate `h_c⁻¹ γ h_c'` lies in the principal level subgroup `K(M)`. -/
theorem mem_termsOver_one_iff {k₀ : κ} {c c' : S.Classes}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    γ ∈ S.termsOver k₀ c 1 c' ↔ S.translateByClassReps k₀ c c' γ ∈ S.principalLevel k₀ := by
  rw [mem_termsOver_iff, S.mem_principalLevel_iff]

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
  simp [hk₁, hk₂]

/-- The inverse of a term over `(c, s, c')` is a term over `(c', s⁻¹, c)`. -/
theorem inv_mem_termsOver {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (h : γ ∈ S.termsOver k₀ c s c') : γ⁻¹ ∈ S.termsOver k₀ c' s⁻¹ c := by
  obtain ⟨k, rfl, hk⟩ := h
  refine ⟨k⁻¹, map_inv _ _, ?_⟩
  simp [hk]

/-- The translate `h_c⁻¹ γ h_c'` of a term over `(c, s, c')` lies in `S.latticeStabilizer k₀`. -/
theorem translateByClassReps_mem_latticeStabilizer_of_mem_termsOver {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (h : γ ∈ S.termsOver k₀ c s c') :
    S.translateByClassReps k₀ c c' γ ∈ S.latticeStabilizer k₀ :=
  (S.mem_termsOver_iff.1 h).1

/-- Every entry of `h_c⁻¹ γ h_c'` is an integral finite adele for `γ ∈ S.termsOver k₀ c s c'`. -/
theorem translateByClassReps_apply_mem_integralAdeles_of_mem_termsOver {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (h : γ ∈ S.termsOver k₀ c s c') (i j : BesselIndex ϱ κ) :
    ((S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) i j ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E :=
  S.mem_latticeStabilizer_iff.1
    (S.translateByClassReps_mem_latticeStabilizer_of_mem_termsOver h) i j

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
@[simp]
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
@[simp]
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
    (hu : u ∈ S.classUnipotent k₀ c) : u ∈ S.termsOver k₀ c 1 c :=
  S.mem_termsOver_one_iff.2 (S.mem_classUnipotent_iff.1 hu).2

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

/-- `S.classBasis k₀ c` fixes every basis vector of floor at most `ϱ` (in particular every vector
of the standard frame `besselFrame`) and acts as the identity on the isotropic rows `.inl`. -/
theorem classBasis_mem_columnRowFixingSubgroup (k₀ : κ) (c : S.Classes) :
    S.classBasis k₀ c ∈
      columnRowFixingSubgroup 𝔸ᶠ[E] {j : BesselIndex ϱ κ | besselFloor j < ϱ + 1}
        (Set.range Sum.inl) := by
  rw [mem_columnRowFixingSubgroup_iff]
  refine ⟨?_, ?_⟩
  · have hcol : S.classBasis k₀ c ∈
        columnRowFixingSubgroup 𝔸ᶠ[E] {j : BesselIndex ϱ κ | besselFloor j < ϱ + 1} ∅ := by
      rw [classBasis_def]
      refine Subgroup.mul_mem _ (mem_columnRowFixingSubgroup_iff.2 ⟨fun j hj i ↦ ?_, by simp⟩)
        (besselLatticeBasis_mem_columnRowFixingSubgroup κ k₀ ϱ S.π)
      exact (mem_floorFixingSubgroup ϱ _).1
        (splitInclusion_mem_floorFixingSubgroup (S.N : 𝔸ᶠ[E])
          (unitarySubgroupUnitsEquiv (Quotient.out c))) i j hj
    exact (mem_columnRowFixingSubgroup_iff.1 hcol).1
  · rintro _ ⟨i, rfl⟩ j
    rw [classBasis_def, Units.val_mul, coe_splitInclusion, coe_besselLatticeBasis,
      fromBlocks_multiply]
    rcases j with b | j <;> simp [Matrix.one_apply]

/-- `S.classBasis k₀ c` fixes every vector of the standard frame `besselFrame` and acts as the
identity on the isotropic rows `.inl`. -/
theorem classBasis_mem_columnRowFixingSubgroup_range_besselFrame (k₀ : κ) (c : S.Classes) :
    S.classBasis k₀ c ∈
      columnRowFixingSubgroup 𝔸ᶠ[E] (Set.range besselFrame) (Set.range Sum.inl) :=
  columnRowFixingSubgroup_le
    (by rintro _ ⟨b, rfl⟩; rw [Set.mem_ofPred_eq, besselFloor_besselFrame]; exact b.isLt)
    subset_rfl (S.classBasis_mem_columnRowFixingSubgroup k₀ c)

/-- `S.classBasis k₀ c` acts as the identity on the first isotropic block `.inl`. -/
@[simp]
theorem classBasis_apply_inl (k₀ : κ) (c : S.Classes) (i : Fin ϱ) (j : BesselIndex ϱ κ) :
    ((S.classBasis k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (.inl i) j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (.inl i) j :=
  (mem_columnRowFixingSubgroup_iff.1 (S.classBasis_mem_columnRowFixingSubgroup k₀ c)).2
    (.inl i) ⟨i, rfl⟩ j

/-- The inverse `(S.classBasis k₀ c)⁻¹` acts as the identity on the first isotropic block `.inl`. -/
theorem classBasis_inv_apply_inl (k₀ : κ) (c : S.Classes) (i : Fin ϱ) (j : BesselIndex ϱ κ) :
    (((S.classBasis k₀ c)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (.inl i) j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (.inl i) j :=
  (mem_columnRowFixingSubgroup_iff.1 (inv_mem (S.classBasis_mem_columnRowFixingSubgroup k₀ c))).2
    (.inl i) ⟨i, rfl⟩ j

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
  rw [submatrix_apply, id_eq, coe_translateByClassReps, Units.val_mul, Units.val_mul,
    mul_coe_apply_of_mem_columnRowFixingSubgroup
      (S.classBasis_mem_columnRowFixingSubgroup_range_besselFrame k₀ c') _ i ⟨a, rfl⟩]
  simp [Matrix.mul_apply]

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
  have hmem (d : S.Classes) :
      S.classBasis k₀ d ∈ columnRowFixingSubgroup 𝔸ᶠ[E] (Set.range besselFrame) ∅ :=
    columnRowFixingSubgroup_le subset_rfl (Set.empty_subset _)
      (S.classBasis_mem_columnRowFixingSubgroup_range_besselFrame k₀ d)
  rw [← frameGram_map (f := algebraMap E 𝔸ᶠ[E]), map_middleGram, map_natCast,
    coe_translateByClassReps, Units.val_mul, Units.val_mul, GeneralLinearGroup.val_map_apply]
  exact frameGram_inv_mul_mul_of_mem_columnRowFixingSubgroup
    (by simpa [star_eq_conjTranspose] using S.conjTranspose_classBasis_mul_splitGram_mul k₀ c)
    (hmem c) (hmem c') _

/-- If `γ` is a term over `(c, s, c')`, then every entry of its frame Gram matrix
`frameGram (middleGram S.N) γ` is integral over `ℤ`. -/
theorem isIntegral_frameGram_of_mem_termsOver {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') (a b : Fin (ϱ + 1)) :
    IsIntegral ℤ (frameGram (middleGram (κ := κ) (S.N : E))
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a b) := by
  refine (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff_isIntegral (R := 𝓞 E) ℤ).1 ?_
  have hmap := congrFun (congrFun (S.frameGram_translateByClassReps k₀ c c' γ) a) b
  rw [Matrix.map_apply] at hmap
  rw [← hmap, frameGram_apply]
  have hgram : ∀ i j, splitGram ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) i j ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    Subring.mem_matrix.1 <|
      hyperbolicGram_mem_matrix
        (𝒪 := (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring)
        (latticeMiddleGram_mem_matrix κ k₀ (natCast_mem _ S.N))
  exact Matrix.mul_apply_mem hgram
    (S.translateByClassReps_apply_mem_integralAdeles_of_mem_termsOver hγ)
    (besselFrame a) (besselFrame b)

/-- If `γ` is a term over `(c, s, c')`, then the isotropic coordinates `γ (.inl a) (besselFrame b)`
of its frame image are integral over `ℤ`. -/
theorem isIntegral_apply_inl_besselFrame_of_mem_termsOver {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') (a : Fin ϱ) (b : Fin (ϱ + 1)) :
    IsIntegral ℤ (((γ : GL (BesselIndex ϱ κ) E) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) (.inl a) (besselFrame b)) := by
  refine (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff_isIntegral (R := 𝓞 E) ℤ).1 ?_
  have hentry :=
    S.translateByClassReps_apply_mem_integralAdeles_of_mem_termsOver hγ (.inl a) (besselFrame b)
  have hsub := congrFun
    (congrFun (S.submatrix_besselFrame_translateByClassReps k₀ c c' γ) (.inl a)) b
  rw [submatrix_apply, id_eq,
    coe_mul_apply_of_mem_columnRowFixingSubgroup
      (inv_mem (S.classBasis_mem_columnRowFixingSubgroup k₀ c)) _ ⟨a, rfl⟩ b,
    Matrix.map_apply, submatrix_apply, id_eq] at hsub
  rwa [← hsub]

/-- If `γ` is a term over `(c, s, c')`, then every entry of its shared-vectors matrix
`besselSharedVectors (middleGram S.N) j γ` is integral over `ℤ`. -/
theorem isIntegral_besselSharedVectors_of_mem_termsOver {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') (j : Fin (ϱ + 2)) (a : Fin ϱ) (b : Fin (ϱ + 1)) :
    IsIntegral ℤ (besselSharedVectors (middleGram (κ := κ) (S.N : E)) j
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a b) :=
  (mem_integralClosure_iff ℤ E).1 <| besselSharedVectors_apply_mem (O := integralClosure ℤ E)
    (fun a b ↦ (mem_integralClosure_iff ℤ E).2 (S.isIntegral_frameGram_of_mem_termsOver hγ a b))
    (fun a b ↦ (mem_integralClosure_iff ℤ E).2
      (S.isIntegral_apply_inl_besselFrame_of_mem_termsOver hγ a b)) a b

end TauCeti.SecondMoment.Filling
