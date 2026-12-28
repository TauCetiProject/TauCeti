/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.RealAndFinitePoints
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice.FiniteRepresentatives
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Conjugation
public import TauCeti.Topology.Algebra.Group.CoverMultiplicity
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic

/-!
# Finite stage cuts for graded Bessel subgroups

Let `V = (J, x)` be a framed hermitian space over a CM field `E` containing primitive fourth and
seventh roots of unity, with a grading `Y` presenting its basis as a definite block `X` and a
string of length `m`, and let `R_f = V.besselFinite Y` be the finite Bessel subgroup. Write
`W = V.gradedStringSubmodule Y` for the `𝔸_f`-submodule `X^⊥` of vectors supported on the string
coordinates.

Given a conjugation-stable set `T` of finite places and units `a, b ∈ 𝔸_f` with integral inverses
away from `T`, only finitely many points supported on `T` are needed to represent, modulo `R_f` on
the left and `K₀` on the right, every point `g ∈ G_f` whose `R_f`-orbit contains a point `r₀ g`
satisfying the two-sided lattice bounds `a (Λ_1 ∩ W) ⊆ Λ_{r₀ g} ∩ W` and
`b (Λ_{r₀ g} ∩ W) ⊆ Λ_1 ∩ W` (`TauCeti.FramedHermitianSpace.exists_finite_besselFinite_mul_mem`).
This specializes `TauCeti.FramedHermitianSpace.exists_finite_mul_mem_mul_integralAdelicUnitaryGroup`
to `W = X^⊥` and the matrix `B` whose columns are the string basis vectors of grade `≥ 0`: any
element fixing the columns of `B` in rational coordinates lies in `R_f`.

Combining these finite representatives with
`TauCeti.finiteAdelicUnitaryGroup.exists_conj_pow_mem_integralAdelicUnitaryGroup` and
`Subgroup.exists_finset_coverMultiplicity_dvd_pow_of_le` constructs a finite set `T` of left cosets
of an open level `J ≤ K₀` reducing to `1` on a finite set `Q` of places: `T` is stable under
`R_f ∩ K₀`, its points are integral away from `Q ∪ conj Q`, and its cover multiplicity is nonzero
and divides a power of `q` at every point in `T` and every point with a bounded `R_f`-orbit
(`TauCeti.FramedHermitianSpace.exists_besselFinite_cut`). These are the stage cuts fed into
`TauCeti.ThetaLift.stageCutSum` and `TauCeti.WeilData.seesawDatum`.

## Main definitions

* `TauCeti.FramedHermitianSpace.gradedStringSubmodule`: the `𝔸_f`-submodule `X^⊥` of vectors
  supported on the string coordinates of a grading `Y`.

## Main results

* `TauCeti.FramedHermitianSpace.mem_gradedStringSubmodule_iff`: membership in `X^⊥` is vanishing on
  the definite block `X`.
* `TauCeti.FramedHermitianSpace.exists_finite_besselFinite_mul_mem`: finitely many points supported
  on `T` represent, up to `R_f` and `K₀`, all points with a bounded `R_f`-orbit.
* `TauCeti.FramedHermitianSpace.exists_besselFinite_cut`: existence of a finite stage cut `T` for
  `R_f`, `K₀`, and `J` with cover multiplicities dividing powers of `q`.

## Attribution

Adapted from `New.Grading.exists_finite_representatives` in
`src/Lib/Weil/Periods/LatticeBounds.lean` and `New.Data.exists_isStageCut` in
`src/New/UpperBound/Seesaw/Cut.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC). Here
the construction is stated for an arbitrary graded framed hermitian space `(V, Y)`, arbitrary
two-sided lattice bounds `a, b`, and an arbitrary open level `J ≤ K₀` reducing to `1` on `Q`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
open NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*}
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The `𝔸_f`-submodule `X^⊥` of `ι → 𝔸_f` consisting of vectors supported on the string
coordinates of the grading `Y` (equivalently, vanishing on the definite block `X`). -/
def gradedStringSubmodule : Submodule 𝔸ᶠ[E] (ι → 𝔸ᶠ[E]) where
  carrier := {v | ∀ x : X, v (Y.indexEquiv.symm (.inl x)) = 0}
  add_mem' ha hb x := by simp [ha x, hb x]
  zero_mem' _ := rfl
  smul_mem' a _ hv x := by simp [hv x]

/-- A vector lies in `V.gradedStringSubmodule Y` exactly when it vanishes on the definite block
`X`. -/
@[simp]
theorem mem_gradedStringSubmodule_iff {v : ι → 𝔸ᶠ[E]} :
    v ∈ V.gradedStringSubmodule Y ↔ ∀ x : X, v (Y.indexEquiv.symm (.inl x)) = 0 :=
  Iff.rfl

variable [Fintype X]

/-- **Finitely many representatives modulo `R_f` and `K₀` under two-sided lattice bounds.** Let `E`
contain primitive fourth and seventh roots of unity, `T` be a conjugation-stable set of finite
places, and `a, b ∈ 𝔸_f` be units with `c_a * a = e_{Tᶜ}` and `c_b * b = e_{Tᶜ}` for integral
`c_a, c_b`. Then there is a finite set `S ⊆ supportedOn E ι T` such that every `g ∈ G_f` whose
`V.besselFinite Y`-orbit contains a point `r₀ * g` with
`a • (Λ_1 ∩ X^⊥) ≤ Λ_{r₀ * g} ∩ X^⊥` and `b • (Λ_{r₀ * g} ∩ X^⊥) ≤ Λ_1 ∩ X^⊥` satisfies
`r * g ∈ S * K₀` for some `r ∈ V.besselFinite Y`. -/
theorem exists_finite_besselFinite_mul_mem {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {T : Set (HeightOneSpectrum (𝓞 E))} (hT : conjPlace ⁻¹' T = T)
    {a b : 𝔸ᶠ[E]} (ha : IsUnit a) (hb : IsUnit b)
    (ha' : ∃ c_a ∈ integralAdeles (𝓞 E) E, c_a * a = indicatorOne Tᶜ)
    (hb' : ∃ c_b ∈ integralAdeles (𝓞 E) E, c_b * b = indicatorOne Tᶜ) :
    ∃ S : Set (finiteAdelicUnitaryGroup E ι), S.Finite ∧
      S ⊆ finiteAdelicUnitaryGroup.supportedOn E ι T ∧
      ∀ g : finiteAdelicUnitaryGroup E ι,
        (∃ r₀ ∈ V.besselFinite Y,
          a • (V.finiteLattice 1 ⊓ (V.gradedStringSubmodule Y).restrictScalars _) ≤
            V.finiteLattice (r₀ * g) ⊓ (V.gradedStringSubmodule Y).restrictScalars _ ∧
          b • (V.finiteLattice (r₀ * g) ⊓ (V.gradedStringSubmodule Y).restrictScalars _) ≤
            V.finiteLattice 1 ⊓ (V.gradedStringSubmodule Y).restrictScalars _) →
        ∃ r ∈ V.besselFinite Y,
          r * g ∈ S * (integralAdelicUnitaryGroup E ι : Set (finiteAdelicUnitaryGroup E ι)) := by
  let κ := {k : Fin m // 0 ≤ gradedGrade X m (.inr k)}
  -- `B` has as columns the standard basis vectors of the string indices of grade `≥ 0`.
  let emb : κ → ι := fun k ↦ Y.indexEquiv.symm (.inr k.val)
  have hemb : Function.Injective emb := fun k₁ k₂ h ↦
    Subtype.ext (Sum.inr.inj (Y.indexEquiv.symm.injective h))
  let B : Matrix ι κ 𝔸ᶠ[E] := Matrix.of fun i k ↦ if i = emb k then 1 else 0
  let M : Matrix κ ι 𝔸ᶠ[E] := Bᵀ
  have hMB : M * B = 1 := by
    ext k₁ k₂
    simp only [M, B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (emb k₁)]
    · by_cases h : k₁ = k₂
      · subst h; simp
      · simp [h, hemb.ne h]
    · intro i _ hi
      simp [hi]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hBW : ∀ v : κ → 𝔸ᶠ[E], B *ᵥ v ∈ V.gradedStringSubmodule Y := by
    intro v x
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : Y.indexEquiv.symm (.inl x) ≠ emb k := by
      intro h
      exact Sum.inl_ne_inr (Y.indexEquiv.symm.injective h)
    simp [B, hne]
  obtain ⟨S, hSfin, hSsupp, hS⟩ :=
    V.exists_finite_mul_mem_mul_integralAdelicUnitaryGroup h₄ h₇ hMB hBW hT ha hb ha' hb'
  refine ⟨S, hSfin, hSsupp, fun g ⟨r₀, hr₀, hlow, hup⟩ ↦ ?_⟩
  obtain ⟨r₁, hr₁B, hr₁g⟩ := hS (r₀ * g) hlow hup
  have hr₁ : r₁ ∈ V.besselFinite Y := by
    rw [mem_besselFinite_iff, mem_besselGroup_iff]
    refine ⟨by simp, mem_gradedBesselGroup_iff.mpr fun i k hk _ ↦ ?_⟩
    have hcol := congrFun (congrFun hr₁B (Y.indexEquiv.symm i)) ⟨k, hk⟩
    simp only [Matrix.mul_apply, B, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
    dsimp only [emb] at hcol
    rw [coe_finiteGradedCoords, Matrix.submatrix_apply]
    simpa only [adelicUnitaryGroup.coe_ofFinite, Matrix.one_apply,
      Y.indexEquiv.symm.injective.eq_iff] using hcol
  exact ⟨r₁ * r₀, mul_mem hr₁ hr₀, by rwa [mul_assoc]⟩

/-- **Existence of a finite stage cut for a graded Bessel subgroup.** Let `E` contain primitive
fourth and seventh roots of unity, `Q` be a finite set of finite places, `q : ℕ` lie in `w.asIdeal`
for every `w ∈ Q`, `J ≤ K₀` be an open level whose elements reduce to `1` at every `w ∈ Q`, and
`a, b ∈ 𝔸_f` be units with integral inverses away from `Q ∪ conj Q`. Then there is a finite set
`T : Finset (G_f ⧸ J)` such that:
* `T` is stable under `V.besselFinite Y ⊓ K₀`;
* every `x ∈ G_f` with `x J ∈ T` is integral away from `Q ∪ conj Q`;
* whenever `x J ∈ T` or the `V.besselFinite Y`-orbit of `x` satisfies the `(a, b)`-lattice bounds
  on `V.gradedStringSubmodule Y`, the cover multiplicity
  `(V.besselFinite Y).coverMultiplicity K₀ T (x J)` is nonzero and divides a power of `q`. -/
theorem exists_besselFinite_cut {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {Q : Finset (HeightOneSpectrum (𝓞 E))} {q : ℕ}
    (hq : ∀ w ∈ Q, (q : 𝓞 E) ∈ w.asIdeal)
    {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJo : IsOpen (J : Set (finiteAdelicUnitaryGroup E ι)))
    (hJ : J ≤ integralAdelicUnitaryGroup E ι)
    (hJ_res : ∀ u (hu : u ∈ J), ∀ w ∈ Q,
      integralAdelicUnitaryGroup.residueProj E ι w ⟨u, hJ hu⟩ = 1)
    {a b : 𝔸ᶠ[E]} (ha : IsUnit a) (hb : IsUnit b)
    (ha' : ∃ c_a ∈ integralAdeles (𝓞 E) E,
      c_a * a = indicatorOne ((Q : Set (HeightOneSpectrum (𝓞 E))) ∪
        conjPlace ⁻¹' (Q : Set (HeightOneSpectrum (𝓞 E))))ᶜ)
    (hb' : ∃ c_b ∈ integralAdeles (𝓞 E) E,
      c_b * b = indicatorOne ((Q : Set (HeightOneSpectrum (𝓞 E))) ∪
        conjPlace ⁻¹' (Q : Set (HeightOneSpectrum (𝓞 E))))ᶜ) :
    ∃ T : Finset (finiteAdelicUnitaryGroup E ι ⧸ J),
      (∀ g ∈ V.besselFinite Y ⊓ integralAdelicUnitaryGroup E ι, ∀ t ∈ T, g • t ∈ T) ∧
      (∀ x : finiteAdelicUnitaryGroup E ι, (x : finiteAdelicUnitaryGroup E ι ⧸ J) ∈ T →
        x ∈ finiteAdelicUnitaryGroup.integralOn E ι
          ((Q : Set (HeightOneSpectrum (𝓞 E))) ∪
            conjPlace ⁻¹' (Q : Set (HeightOneSpectrum (𝓞 E))))ᶜ) ∧
      ∀ x : finiteAdelicUnitaryGroup E ι,
        ((x : finiteAdelicUnitaryGroup E ι ⧸ J) ∈ T ∨
          ∃ r₀ ∈ V.besselFinite Y,
            a • (V.finiteLattice 1 ⊓ (V.gradedStringSubmodule Y).restrictScalars _) ≤
              V.finiteLattice (r₀ * x) ⊓ (V.gradedStringSubmodule Y).restrictScalars _ ∧
            b • (V.finiteLattice (r₀ * x) ⊓ (V.gradedStringSubmodule Y).restrictScalars _) ≤
              V.finiteLattice 1 ⊓ (V.gradedStringSubmodule Y).restrictScalars _) →
        (V.besselFinite Y).coverMultiplicity (integralAdelicUnitaryGroup E ι)
            (T : Set (finiteAdelicUnitaryGroup E ι ⧸ J)) x ≠ 0 ∧
          ∃ n : ℕ, (V.besselFinite Y).coverMultiplicity (integralAdelicUnitaryGroup E ι)
            (T : Set (finiteAdelicUnitaryGroup E ι ⧸ J)) x ∣ q ^ n := by
  let S₀ : Set (HeightOneSpectrum (𝓞 E)) :=
    (Q : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' (Q : Set (HeightOneSpectrum (𝓞 E)))
  have hS₀ : conjPlace ⁻¹' S₀ = S₀ := by
    ext w
    simp [S₀, or_comm]
  obtain ⟨S, hSfin, hSsupp, hS⟩ :=
    V.exists_finite_besselFinite_mul_mem Y h₄ h₇ hS₀ ha hb ha' hb'
  let D : Set (finiteAdelicUnitaryGroup E ι) :=
    S * (integralAdelicUnitaryGroup E ι : Set (finiteAdelicUnitaryGroup E ι))
  have hD_compact : IsCompact D :=
    hSfin.isCompact.mul (isCompact_integralAdelicUnitaryGroup E ι)
  have hD_sub : D ⊆ (finiteAdelicUnitaryGroup.integralOn E ι S₀ᶜ :
      Set (finiteAdelicUnitaryGroup E ι)) := by
    rintro _ ⟨s, hs, k, hk, rfl⟩
    exact mul_mem (finiteAdelicUnitaryGroup.supportedOn_le_integralOn_compl S₀ (hSsupp hs))
      (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn S₀ᶜ hk)
  exact (V.besselFinite Y).exists_finset_coverMultiplicity_dvd_pow_of_le
    (isCompact_integralAdelicUnitaryGroup E ι) hJo hJ
    (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn S₀ᶜ)
    hD_compact hD_sub
    (fun x hx u hu ↦ by
      obtain ⟨n, hn⟩ :=
        finiteAdelicUnitaryGroup.exists_conj_pow_mem_integralAdelicUnitaryGroup hq hJ hJ_res
          (hD_sub hx)
      exact ⟨n, hn u hu⟩)
    hS

end TauCeti.FramedHermitianSpace
