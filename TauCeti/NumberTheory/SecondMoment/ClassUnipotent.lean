/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.NumberTheory.SecondMoment.LatticeGroup
public import TauCeti.NumberTheory.SecondMoment.LevelForms
public import TauCeti.NumberTheory.SecondMoment.Scales
import Mathlib.Topology.DiscreteSubset
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.CMType.InfinitePlace
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Archimedean rescaling, terms over classes, and class unipotent lattices of filling data

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ` with distinguished element `k₀`, prime `N`, level primes `p₀, p₁`
and a CM type `Φ`.

At the infinite places, embedding the rational unitary group `G(E)` at each `v` via `Φ.embedding v`
and conjugating by the diagonal rescaling `S.basisScaleGL Φ v` yields the injective homomorphism
`S.ratToInf Φ : G(E) →* ∏_v G₁` into the product of normalised real unitary groups.

At the finite places, choosing a representative `c.out` for each rational class `c : S.Classes`
defines the lattice-basis class point `h_c = S.classRep k₀ c = S.inclHFin k₀ c.out`. For classes
`c, c'` and a rational point `γ ∈ G(E)`, the conjugate `h_c⁻¹ γ_f h_{c'}` is
`S.translateByClassReps k₀ c c' γ`. The **terms over `(c, s, c')`** (`S.termsOver k₀ c s c'`) are
the rational `γ` for which this translate lies in the lattice stabiliser `K` and reduces to
`s ∈ S.ResidueGL`. The **class unipotent lattice** `U_c(M) = S.classUnipotent k₀ c` is the
subgroup of rational unipotent elements `u ∈ U(E)` with `h_c⁻¹ u_f h_c ∈ K(M)`, and
`U⁰_c(M) = S.classUnipotent₀ k₀ c` is its subgroup fixing every frame vector.

Because `E` is discrete in `𝔸[E]` and `K` is entrywise integral, only finitely many rational `γ`
with `h_c⁻¹ γ_f h_{c'} ∈ K` have a given submatrix of `S.ratToInf Φ γ` inside a compact set. In
particular, the image of any subgroup of `U_c(M)` under `S.ratToInf Φ` is discrete in `∏_v G₁`
and therefore admits a measurable orbit cutoff for counting measure.

## Main definitions

* `TauCeti.SecondMoment.Filling.ratToInf`: the rescaled embedding `G(E) →* ∏_v G₁`.
* `TauCeti.SecondMoment.Filling.classRep`: the finite-adelic class representative `h_c ∈ GFin`.
* `TauCeti.SecondMoment.Filling.translateByClassReps`: the translate `h_c⁻¹ γ_f h_{c'}`.
* `TauCeti.SecondMoment.Filling.termsOver`: the set of rational terms over `(c, s, c')`.
* `TauCeti.SecondMoment.Filling.classUnipotent`: the level-restricted unipotent group `U_c(M)`.
* `TauCeti.SecondMoment.Filling.classUnipotent₀`: the frame-fixing subgroup `U⁰_c(M)`.

## Main results

* `TauCeti.SecondMoment.Filling.coe_ratToInf`, `ratToInf_apply`, `ratToInf_injective`: matrix
  formulas and injectivity of `ratToInf`.
* `TauCeti.SecondMoment.Filling.finite_inter_compact_of_mem_latticeStabilizer`,
  `finite_classUnipotent_inter_compact`: compactness bounds at infinity meet the rational elements
  with integral class translates (and in particular `U_c(M)`) in finitely many matrices.
* `TauCeti.SecondMoment.Filling.discreteTopology_map_ratToInf`: the image of any subgroup of
  `U_c(M)` in `∏_v G₁` is discrete.
* `TauCeti.SecondMoment.Filling.exists_cutoff_classUnipotent`: existence of a measurable orbit
  cutoff on `∏_v G₁` for the image of any subgroup of `U_c(M)`.

## References

* Adapted from `New.Filling.ratToInf`, `New.Filling.ratToInf_apply`, `New.Filling.classRep`,
  `New.Filling.translateByClassReps`, `New.Filling.termsOver`, `New.Filling.classUnipotent`,
  `New.Filling.classUnipotent₀`, `New.Filling.finite_classUnipotent_inter_compact`,
  `New.Filling.discreteTopology_map_ratToInf` and `New.Filling.exists_cutoff_classUnipotent` in
  `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
  revision `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `grh/src/New/Spanning/Unfolding/Setup.lean`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix MeasureTheory NumberField NumberField.IsCMField
open scoped ENNReal NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-! ### The rescaled archimedean embedding `ratToInf` -/

/-- The homomorphism `G(E) →* ∏_v G₁` sending a rational element of the unitary group to its tuple
of rescaled images at all infinite places of `E`, embedded via the CM type `Φ` and conjugated by
`S.basisScaleGL Φ v`. -/
def ratToInf (Φ : CMType E) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))) →*
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
  MonoidHom.pi fun v ↦
    (unitaryGroupOf.frameEquiv
      (by
        rw [star_eq_conjTranspose]
        exact S.conjTranspose_basisScaleGL_mul_splitGram_mul Φ v)).toMonoidHom.comp <|
    (MulEquiv.subgroupCongr (congrArg unitaryGroupOf <| by
      rw [map_splitGram, map_middleGram, map_natCast])).toMonoidHom.comp
      (unitaryGroupOf.map (f := Φ.embedding v) (complexEmbedding_star (Φ.embedding v)))

/-- The matrix of `S.ratToInf Φ γ v` in `GL_r(ℂ)` is the conjugate by `S.basisScaleGL Φ v` of the
image of `γ` under `Φ.embedding v`. -/
theorem coe_ratToInf (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) (v : InfinitePlace E) :
    (S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) =
      (S.basisScaleGL Φ v)⁻¹ *
        GeneralLinearGroup.map (Φ.embedding v) (γ : GL (BesselIndex ϱ κ) E) *
        S.basisScaleGL Φ v := by
  rw [ratToInf, MonoidHom.pi_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    unitaryGroupOf.coe_frameEquiv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.subgroupCongr_apply, unitaryGroupOf.coe_map]

/-- The `(i, j)` entry of `S.ratToInf Φ γ v` is `Φ.embedding v (γ i j)` times the ratio
`S.basisScale Φ v j / S.basisScale Φ v i`. -/
@[simp]
theorem ratToInf_apply (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))))
    (v : InfinitePlace E) (i j : BesselIndex ϱ κ) :
    ((S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) i j =
      Φ.embedding v (((γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) i j) *
        (S.basisScale Φ v j / S.basisScale Φ v i) := by
  rw [coe_ratToInf, Units.val_mul, Units.val_mul]
  have hD : ((S.basisScaleGL Φ v : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) = diagonal (S.basisScale Φ v) :=
    S.coe_basisScaleGL Φ v
  have hDinv : (((S.basisScaleGL Φ v)⁻¹ : GL (BesselIndex ϱ κ) ℂ) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) =
      diagonal (fun a ↦ (S.basisScale Φ v a)⁻¹) := by
    have hmul : diagonal (fun a ↦ (S.basisScale Φ v a)⁻¹) * diagonal (S.basisScale Φ v) = 1 := by
      rw [diagonal_mul_diagonal]
      convert diagonal_one with a
      exact inv_mul_cancel₀ (S.basisScale_ne_zero Φ v a)
    calc (((S.basisScaleGL Φ v)⁻¹ : GL (BesselIndex ϱ κ) ℂ) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
        = (diagonal (fun a ↦ (S.basisScale Φ v a)⁻¹) * diagonal (S.basisScale Φ v)) *
            (((S.basisScaleGL Φ v)⁻¹ : GL (BesselIndex ϱ κ) ℂ) :
              Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) := by rw [hmul, Matrix.one_mul]
      _ = diagonal (fun a ↦ (S.basisScale Φ v a)⁻¹) := by
          rw [Matrix.mul_assoc, ← hD, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mul_one]
  rw [hD, hDinv, mul_diagonal, diagonal_mul]
  simp only [GeneralLinearGroup.map_apply]
  ring

/-- The rescaled archimedean embedding `ratToInf` is injective. -/
theorem ratToInf_injective (Φ : CMType E) : Function.Injective (S.ratToInf Φ) := by
  intro γ₁ γ₂ h
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have hv := congrArg (fun f ↦ (f v : GL (BesselIndex ϱ κ) ℂ)) h
  simp only [coe_ratToInf, mul_left_inj, mul_right_inj] at hv
  exact Subtype.ext <| GeneralLinearGroup.map_injective (Φ.embedding v).injective hv

/-! ### Class representatives, translates, terms and class unipotent groups -/

/-- For a double coset class `c : S.Classes`, the image `h_c ∈ GFin` of its chosen representative
`c.out` in the lattice-basis finite adelic unitary group. -/
def classRep (k₀ : κ) (c : S.Classes) : S.latticeUnitaryGroup k₀ :=
  S.inclHFin k₀ c.out

/-- Unfolds `classRep` as `S.inclHFin k₀ c.out`. -/
theorem classRep_def (k₀ : κ) (c : S.Classes) :
    S.classRep k₀ c = S.inclHFin k₀ c.out :=
  (rfl)

/-- The element `h_c⁻¹ γ_f h_{c'}` of the lattice-basis finite adelic unitary group, for classes
`c, c'` and a rational element `γ ∈ G(E)`. -/
def translateByClassReps (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.latticeUnitaryGroup k₀ :=
  (S.classRep k₀ c)⁻¹ * S.ratToFin k₀ γ * S.classRep k₀ c'

/-- Unfolds `translateByClassReps` as `h_c⁻¹ γ_f h_{c'}`. -/
theorem translateByClassReps_def (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.translateByClassReps k₀ c c' γ =
      (S.classRep k₀ c)⁻¹ * S.ratToFin k₀ γ * S.classRep k₀ c' :=
  (rfl)

/-- The translate of `1` between equal classes is `1`. -/
@[simp]
theorem translateByClassReps_one (k₀ : κ) (c : S.Classes) :
    S.translateByClassReps k₀ c c 1 = 1 := by
  simp [translateByClassReps_def]

/-- Translates compose along a product of rational elements. -/
theorem translateByClassReps_mul (k₀ : κ) (c c' c'' : S.Classes)
    (γ₁ γ₂ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.translateByClassReps k₀ c c'' (γ₁ * γ₂) =
      S.translateByClassReps k₀ c c' γ₁ * S.translateByClassReps k₀ c' c'' γ₂ := by
  simp only [translateByClassReps_def, map_mul]
  group

/-- The set of **terms over `(c, s, c')`**: rational elements `γ ∈ G(E)` whose class translate
`h_c⁻¹ γ_f h_{c'}` lies in the lattice stabiliser `K` and reduces to `s ∈ S.ResidueGL`. -/
def termsOver (k₀ : κ) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :=
  {γ | ∃ k : S.latticeStabilizer k₀,
    S.reduction k₀ k = s ∧ (k : S.latticeUnitaryGroup k₀) = S.translateByClassReps k₀ c c' γ}

/-- Membership in `termsOver k₀ c s c'`. -/
theorem mem_termsOver_iff {k₀ : κ} {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    γ ∈ S.termsOver k₀ c s c' ↔
      ∃ k : S.latticeStabilizer k₀,
        S.reduction k₀ k = s ∧ (k : S.latticeUnitaryGroup k₀) = S.translateByClassReps k₀ c c' γ :=
  Iff.rfl

/-- The **class unipotent lattice** `U_c(M)`: the subgroup of rational unipotent elements
`u ∈ U(E)` such that `h_c⁻¹ u_f h_c ∈ K(M)`. -/
def classUnipotent (k₀ : κ) (c : S.Classes) :
    Subgroup (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :=
  besselU ϱ (middleGram (κ := κ) (S.N : E)) ⊓
    ((S.principalLevel k₀).comap (MulAut.conj (S.classRep k₀ c)⁻¹).toMonoidHom).comap
      (S.ratToFin k₀)

/-- Membership in `U_c(M)`: `u` is rational unipotent and `h_c⁻¹ u_f h_c ∈ K(M)`. -/
theorem mem_classUnipotent_iff {k₀ : κ} {c : S.Classes}
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    u ∈ S.classUnipotent k₀ c ↔
      u ∈ besselU ϱ (middleGram (κ := κ) (S.N : E)) ∧
        S.translateByClassReps k₀ c c u ∈ S.principalLevel k₀ := by
  simp [classUnipotent, translateByClassReps_def]

/-- The frame-fixing subgroup `U⁰_c(M)` of `U_c(M)`. -/
def classUnipotent₀ (k₀ : κ) (c : S.Classes) :
    Subgroup (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :=
  S.classUnipotent k₀ c ⊓ besselU0 ϱ (middleGram (κ := κ) (S.N : E))

/-- Membership in `U⁰_c(M)`: `u ∈ U_c(M)` and `u ∈ U⁰(E)`. -/
theorem mem_classUnipotent₀_iff {k₀ : κ} {c : S.Classes}
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    u ∈ S.classUnipotent₀ k₀ c ↔
      u ∈ S.classUnipotent k₀ c ∧ u ∈ besselU0 ϱ (middleGram (κ := κ) (S.N : E)) :=
  Iff.rfl

/-- `U⁰_c(M) ≤ U_c(M)`. -/
theorem classUnipotent₀_le_classUnipotent (k₀ : κ) (c : S.Classes) :
    S.classUnipotent₀ k₀ c ≤ S.classUnipotent k₀ c :=
  inf_le_left

/-! ### Discreteness and orbit cutoffs -/

private theorem translateByClassReps_recover_fin (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    ((besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
      ((S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
      (((besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c' : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]))⁻¹ :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) := by
  have hGL : (besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])) *
      (S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
      (besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c' : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]))⁻¹ =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL (BesselIndex ϱ κ) E) := by
    simp only [translateByClassReps_def, Subgroup.coe_mul, Subgroup.coe_inv, coe_ratToFin]
    group
  simpa only [← Units.val_mul] using congrArg Units.val hGL

/-- For fixed `i, j : m`, the `(f i, f j)`-entries of rational `γ ∈ G(E)` with
`h_c⁻¹ γ_f h_{c'} ∈ K` whose `f`-submatrix of `S.ratToInf Φ γ` lies in a compact set `C` form a
finite set in `E`. -/
private theorem finite_entry_of_mem_latticeStabilizer (Φ : CMType E) (k₀ : κ) (c c' : S.Classes)
    {m : Type*} (f : m → BesselIndex ϱ κ)
    {C : Set (InfinitePlace E → Matrix m m ℂ)} (hC : IsCompact C) (i j : m) :
    {x : E | ∃ γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))),
      S.translateByClassReps k₀ c c' γ ∈ S.latticeStabilizer k₀ ∧
      (fun v : InfinitePlace E ↦ ((S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ).submatrix f f) ∈ C ∧
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)
        (f i) (f j) = x}.Finite := by
  let L : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E] :=
    (besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      GL (BesselIndex ϱ κ) 𝔸ᶠ[E])
  let R : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E] :=
    (((besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c' : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]))⁻¹ :
      GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])
  let Kmat : Set (Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ FiniteAdeleRing.integralAdeles (𝓞 E) E
  have (w : HeightOneSpectrum (𝓞 E)) : CompactSpace (w.adicCompletionIntegers E) :=
    w.compactSpace_adicCompletionIntegers
  have hKmat : IsCompact Kmat :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ FiniteAdeleRing.isCompact_integralAdeles
  let entry (p : (InfinitePlace E → Matrix m m ℂ) ×
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) : 𝔸[E] :=
    (fun v ↦ (Φ.completionRingEquiv v).symm
      (p.1 v i j * S.basisScale Φ v (f i) / S.basisScale Φ v (f j)),
      (L * p.2 * R) (f i) (f j))
  have hcont : Continuous entry :=
    (continuous_pi fun v ↦ (Φ.isometry_completionRingEquiv_symm v).continuous.comp <|
      ((((continuous_apply v).comp continuous_fst).matrix_elem i j).mul
        continuous_const).div_const _).prodMk
      (((continuous_const.mul continuous_snd).mul continuous_const).matrix_elem (f i) (f j))
  refine (GlobalNumberFields.finite_preimage_algebraMap_of_isCompact
    ((hC.prod hKmat).image hcont)).subset ?_
  rintro _ ⟨γ, hγK, hC_mem, rfl⟩
  refine ⟨(_, ((S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])),
    ⟨hC_mem, fun r _ s _ ↦ (S.mem_latticeStabilizer_iff).1 hγK r s⟩, Prod.ext ?_ ?_⟩
  · funext w
    apply (Φ.completionRingEquiv w).injective
    rw [RingEquiv.apply_symm_apply, AdeleRing.algebraMap_fst_def (𝓞 E) E,
      InfiniteAdeleRing.algebraMap_apply, CMType.completionRingEquiv_apply,
      CMType.completionEmbedding_coe]
    simp only [Matrix.of_apply, ratToInf_apply]
    field_simp [S.basisScale_ne_zero Φ w (f i), S.basisScale_ne_zero Φ w (f j)]
  · dsimp only [entry, L, R]
    rw [S.translateByClassReps_recover_fin k₀ c c' γ, GeneralLinearGroup.map_apply,
      AdeleRing.algebraMap_snd_def (𝓞 E) E]

/-- Only finitely many tuples of `m × m` complex matrices in a compact set `C` arise as submatrices
on rows and columns `f` of `S.ratToInf Φ γ` for rational `γ ∈ G(E)` whose class translate
`h_c⁻¹ γ_f h_{c'}` lies in the lattice stabiliser `K`. -/
theorem finite_inter_compact_of_mem_latticeStabilizer (Φ : CMType E) (k₀ : κ) (c c' : S.Classes)
    {m : Type*} (f : m → BesselIndex ϱ κ)
    {C : Set (InfinitePlace E → Matrix m m ℂ)} (hC : IsCompact C) :
    (C ∩ Set.range fun (γ : {γ | S.translateByClassReps k₀ c c' γ ∈ S.latticeStabilizer k₀})
      (v : InfinitePlace E) ↦
        ((S.ratToInf Φ γ.val v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ).submatrix f f).Finite := by
  let pre (a : Set.range f) : m := a.property.choose
  have hpre (a : Set.range f) : f (pre a) = a.val := a.property.choose_spec
  let build (g : Set.range f → Set.range f → E) (v : InfinitePlace E) (i j : m) : ℂ :=
    Φ.embedding v (g ⟨f i, i, rfl⟩ ⟨f j, j, rfl⟩) *
      (S.basisScale Φ v (f j) / S.basisScale Φ v (f i))
  refine ((Set.Finite.pi' fun a : Set.range f ↦ Set.Finite.pi' fun b : Set.range f ↦
    S.finite_entry_of_mem_latticeStabilizer Φ k₀ c c' f hC (pre a) (pre b)).image build).subset ?_
  rintro _ ⟨hC_mem, ⟨γ, hγK⟩, rfl⟩
  refine ⟨fun a b ↦ ((γ : GL (BesselIndex ϱ κ) E) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a.val b.val,
    fun a b ↦ ⟨γ, hγK, hC_mem, by simp [hpre]⟩, ?_⟩
  funext v i j
  simp only [build, Matrix.submatrix_apply, ratToInf_apply]

/-- Only finitely many tuples of `m × m` complex matrices in a compact set `C` arise as submatrices
on rows and columns `f` of `S.ratToInf Φ u` for `u ∈ U_c(M)`. -/
theorem finite_classUnipotent_inter_compact (Φ : CMType E) (k₀ : κ) (c : S.Classes)
    {m : Type*} (f : m → BesselIndex ϱ κ)
    {C : Set (InfinitePlace E → Matrix m m ℂ)} (hC : IsCompact C) :
    (C ∩ Set.range fun (u : S.classUnipotent k₀ c) (v : InfinitePlace E) ↦
      ((S.ratToInf Φ u v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ).submatrix f f).Finite := by
  refine (S.finite_inter_compact_of_mem_latticeStabilizer Φ k₀ c c f hC).subset ?_
  rintro _ ⟨hC_mem, u, rfl⟩
  exact ⟨hC_mem, ⟨u.val, S.principalLevel_le_latticeStabilizer k₀
    ((S.mem_classUnipotent_iff).1 u.property).2⟩, rfl⟩

/-- The image of any subgroup `K` of `U_c(M)` under `S.ratToInf Φ` is discrete in `∏_v G₁`. -/
theorem discreteTopology_map_ratToInf (Φ : CMType E) (k₀ : κ) {c : S.Classes}
    (K : Subgroup (S.classUnipotent k₀ c)) :
    DiscreteTopology (K.map ((S.ratToInf Φ).domRestrict (S.classUnipotent k₀ c))) := by
  let Γ : Subgroup (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
    K.map ((S.ratToInf Φ).domRestrict (S.classUnipotent k₀ c))
  let toMatrices (γ : Γ) (v : InfinitePlace E) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ :=
    ((γ.val v : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
  have h_inj : Function.Injective toMatrices := fun γ γ' h ↦
    Subtype.ext (funext fun v ↦ Subtype.ext (Units.ext (congrFun h v)))
  have h_cont : Continuous toMatrices :=
    continuous_pi fun v ↦ Units.continuous_val.comp
      (continuous_subtypeVal.comp ((continuous_apply v).comp continuous_subtypeVal))
  refine h_cont.discrete_of_tendsto_cofinite_cocompact
    (tendsto_cofinite_cocompact_iff.2 fun C hC ↦ ?_)
  refine (S.finite_classUnipotent_inter_compact Φ k₀ c id hC).of_injOn (f := toMatrices) ?_
    h_inj.injOn
  rintro ⟨_, u, hu, rfl⟩ hγ
  exact ⟨hγ, u, rfl⟩

/-- For any subgroup `K` of `U_c(M)`, its image `Γ` in `∏_v G₁` under `S.ratToInf Φ` is discrete
and admits a measurable orbit cutoff `β : (∏_v G₁) → ℝ≥0∞` for counting measure, so that
`∑' u : K, β (S.ratToInf Φ u * y) = 1` for every `y`. -/
theorem exists_cutoff_classUnipotent
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (Φ : CMType E) (k₀ : κ) {c : S.Classes} (K : Subgroup (S.classUnipotent k₀ c)) :
    let Γ := K.map ((S.ratToInf Φ).domRestrict (S.classUnipotent k₀ c))
    ∃ β : (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞,
      Measurable β ∧
      (∀ y, ∑' u : K, β (S.ratToInf Φ u * y) = 1) ∧
      DiscreteTopology Γ ∧
      IsOrbitCutoff (H := Γ) Measure.count β := by
  intro Γ
  have h_disc : DiscreteTopology Γ := S.discreteTopology_map_ratToInf Φ k₀ K
  have : DiscreteTopology Γ := h_disc
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : BorelSpace Γ :=
    ⟨le_antisymm (by rw [borel_eq_top_of_discrete]; exact le_top) OpensMeasurableSpace.borel_le⟩
  have : IsClosed (Γ : Set (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))) :=
    Γ.isClosed_of_discreteTopology
  have h_cut : HasOrbitCutoff (Measure.count : Measure Γ)
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
    Subgroup.hasOrbitCutoff_of_isClosed (Measure.count : Measure Γ)
  have h_inj : Function.Injective ((S.ratToInf Φ).domRestrict (S.classUnipotent k₀ c)) :=
    (S.ratToInf_injective Φ).comp Subtype.val_injective
  obtain ⟨β, hβ⟩ := h_cut.exists_isOrbitCutoff
  refine ⟨β, hβ.measurable, fun y ↦ ?_, h_disc, hβ⟩
  calc ∑' u : K, β (S.ratToInf Φ u * y)
      = ∑' γ : Γ, β (γ • y) := (K.equivMapOfInjective _ h_inj).tsum_eq fun γ ↦ β (γ • y)
    _ = 1 := (isOrbitCutoff_count_iff.1 hβ).2 y

end TauCeti.SecondMoment.Filling
