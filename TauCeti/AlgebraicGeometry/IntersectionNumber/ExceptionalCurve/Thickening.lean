/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Cohomology
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.Cohomology.ConstantField
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.RingTheory.Length.Free

/-!
# The thickenings of an exceptional curve

Let `E ⊆ X` be an exceptional curve of the first kind, with ideal sheaf `I = 𝒪_X(-E)`, so that
`E ≅ ℙ¹_κ` and the conormal bundle `𝒪_X(-E)|_E` is `𝒪(1)`. Its `n`-th infinitesimal thickening
`nE` is the closed subscheme cut out by `I ^ n`. Consecutive thickenings differ by the exact
sequence

`0 ⟶ 𝒪_X(-nE)|_E ⟶ 𝒪_{(n+1)E} ⟶ 𝒪_{nE} ⟶ 0`

(`AlgebraicGeometry.Scheme.IdealSheafData.shortExact_mulSequence` for `I * I ^ n = I ^ (n + 1)`),
whose kernel is `𝒪(n)` on `ℙ¹_κ` and so has no higher cohomology for `n ≥ 0`. Induction on `n`
gives:

* the restriction `𝒪_X(-dE)|_E ≅ 𝒪(d)` has no higher cohomology for `d ≥ 0`
  (`IsExceptionalCurveOfFirstKind.subsingleton_cohomology_succ_pullback_pow`), and neither has
  the structure sheaf of any thickening `nE`
  (`IsExceptionalCurveOfFirstKind.subsingleton_cohomology_succ_trivial_thickening`);
* regular functions on a thickening restrict surjectively to every smaller thickening
  (`IsExceptionalCurveOfFirstKind.appTop_inclusion_pow_surjective`);
* over the constant field `Γ(E, 𝒪_E)`, with no base field required, the restriction
  `𝒪_X(-dE)|_E` has `d + 1` independent sections
  (`IsExceptionalCurveOfFirstKind.finrank_globalSections_cohomology_zero_pullback_pow`);
* over a commutative ring `R` over which `X` lies, with `ℓ` the length of `H⁰(E, 𝒪_E)` over `R`,
  the sections of `𝒪_X(-dE)|_E` have length `(d + 1) · ℓ`
  (`IsExceptionalCurveOfFirstKind.length_cohomology_zero_pullback_pow`), and those of its
  restriction to `nE` have length `ℓ · ∑_{j < n} (d + j + 1)`, the layers being `𝒪(d + j)`
  (`IsExceptionalCurveOfFirstKind.length_cohomology_zero_pullback_pow_thickening`); in particular
  the ring of regular functions on `nE` has length `ℓ · (n + 1).choose 2`
  (`IsExceptionalCurveOfFirstKind.length_cohomology_zero_trivial_thickening`);
* consequently, over a field `k` over which `X` lies, with `w = dim_k H⁰(E, 𝒪_E)` finite, the
  restriction of `𝒪_X(-dE)` to `E` has `(d + 1) · w` independent sections
  (`IsExceptionalCurveOfFirstKind.finrank_cohomology_zero_pullback_pow`), and its restriction to
  `nE` has `w · ∑_{j < n} (d + j + 1)`
  (`IsExceptionalCurveOfFirstKind.finrank_cohomology_zero_pullback_pow_thickening`); the ring of
  regular functions on `nE` has dimension `w · (n + 1).choose 2`
  (`IsExceptionalCurveOfFirstKind.finrank_cohomology_zero_trivial_thickening`).

For Castelnuovo's contractibility criterion, surjectivity gives the Mittag-Leffler condition
for the inverse system of rings `Γ(nE, 𝒪)`. Over a field `k` with `w = 1`, the dimension formula
gives these rings the same dimensions as `k[[x, y]]/(x, y)ⁿ` in the comparison with the completed
local ring of the contracted point.

## References

* The Stacks Project, [Lemma 54.16.3](https://stacks.math.columbia.edu/tag/0C2K), on the
  thickenings of an exceptional curve of the first kind.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.3.2, Castelnuovo's criterion.
* The statements and the induction over the layers `𝒪_X(-nE)|_E` are adapted from
  [QPainleve's exceptional-curve thickenings](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Thickening.lean)
  and
  [Hilbert function](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/HilbertFunction.lean)
  (Apache-2.0).
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

variable {X : Scheme.{u}} {I : X.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
include hE

/-- An exceptional curve is isomorphic over its constant field `κ` to `ℙ¹_κ`, with
`𝒪_X(-dE)|_E` corresponding to `𝒪(d)` for every `d`. The isomorphism induces the
`κ`-scheme structure on the exceptional curve. -/
theorem exists_iso_twistingSheaf :
    ∃ (κ : Type u) (_ : Field κ) (e : projectiveLine κ ≅ I.subscheme)
      (hOver : I.subscheme.Over (Spec (.of κ))),
      letI := hOver
      e.hom.IsOver (Spec (.of κ)) ∧ ∀ d : ℕ,
        Nonempty ((Scheme.Modules.pullback e.hom).obj ((InvertibleSheaf.pullback I.subschemeι).obj
          (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj ≅
            Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)) d) := by
  obtain ⟨κ, _, e, he⟩ := hE.exists_iso
  let hOver : I.subscheme.Over (Spec (.of κ)) := ⟨e.inv ≫ (projectiveLine κ ↘ Spec (.of κ))⟩
  have heOver : e.hom.IsOver (Spec (.of κ)) := ⟨e.hom_inv_id_assoc _⟩
  let f := e.hom ≫ I.subschemeι
  have hconormal : ((InvertibleSheaf.pullback f).obj
      hE.isEffectiveCartier.toInvertibleSheaf).eulerDegree κ = 1 :=
    (projectiveLine.nonempty_iso_twistingSheaf_iff κ _ 1).mp he
  have hdegree (d : ℕ) : ((InvertibleSheaf.pullback f).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).eulerDegree κ = d := by
    calc
      _ = LineBundleClass.eulerDegree κ
          (LineBundleClass.pullback f (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)
            ^ d) := by
        simp only [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
          LineBundleClass.mk_toInvertibleSheaf_pow hE.isEffectiveCartier,
          LineBundleClass.pullback_pow]
      _ = d := by
        simp only [LineBundleClass.eulerDegree_pow_of_isIntegral, LineBundleClass.pullback_mk,
          LineBundleClass.eulerDegree_mk, hconormal, mul_one]
  refine ⟨κ, inferInstance, e, hOver, heOver, fun d ↦ ?_⟩
  rw [← InvertibleSheaf.pullback_obj_obj, projectiveLine.nonempty_iso_twistingSheaf_iff]
  simpa only [f, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp] using hdegree d

/-- **The restrictions of `𝒪_X(-dE)` to an exceptional curve have no higher cohomology.** For an
exceptional curve of the first kind `E ≅ ℙ¹_κ` and `d ≥ 0`, the restriction `𝒪_X(-dE)|_E` is
`𝒪(d)` on `ℙ¹_κ`, so `Hᵠ(E, 𝒪_X(-dE)|_E) = 0` for `q ≥ 1`. -/
theorem subsingleton_cohomology_succ_pullback_pow (d q : ℕ) :
    Subsingleton (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj (q + 1)) := by
  obtain ⟨κ, _, e, hOver, heOver, he⟩ := hE.exists_iso_twistingSheaf
  let : I.subscheme.Over (Spec (.of κ)) := hOver
  have : e.hom.IsOver (Spec (.of κ)) := heOver
  have h : Subsingleton (Cohomology (Proj.twistingSheaf
      (SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)) d) (q + 1)) :=
    (Pi.basisFun κ (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (by simp only [Fintype.card_fin]; omega) q.succ_pos
  exact (e.hom.cohomologyPullbackBaseLinearEquivOfIsIso κ _ (q + 1)).toEquiv.subsingleton_congr.mp
    ((cohomologyBaseLinearEquivOfIso κ (he d).some (q + 1)).toEquiv.subsingleton_congr.mpr h)

/-- The restriction of `𝒪_X(-dE) ⊗ 𝒪_X(-nE)` to `E` has no higher cohomology. -/
private lemma subsingleton_cohomology_succ_pullback_tensorProduct_pow (d n q : ℕ) :
    Subsingleton (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj
      ((isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf.tensorProduct
        (isEffectiveCartier_pow hE.isEffectiveCartier n).toInvertibleSheaf)).obj (q + 1)) := by
  obtain ⟨t⟩ := LineBundleClass.nonempty_iso_pullback_obj_of_mk_eq I.subschemeι
    (LineBundleClass.mk_tensorProduct_pow hE.isEffectiveCartier d n)
  exact (subsingleton_cohomology_congr t (q + 1)).mpr
    (hE.subsingleton_cohomology_succ_pullback_pow (d + n) q)

/-- The kernel `𝒪_X(-nE)|_E` of the restriction from `(n + 1)E` to `nE`, the first term of the
sequence of `I * I ^ n`, has no higher cohomology. -/
private lemma subsingleton_cohomology_succ_mulSequence_X₁ (n q : ℕ) :
    Subsingleton (Cohomology (mulSequence I (I ^ n)).X₁ (q + 1)) := by
  have h := hE.subsingleton_cohomology_succ_pullback_pow n q
  rw [← InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj,
    ← I.subsingleton_cohomology_tensor_pushforwardSubscheme_iff] at h
  rwa [mulSequence_X₁,
    ← IsEffectiveCartier.toInvertibleSheaf_obj (isEffectiveCartier_pow hE.isEffectiveCartier n)]

/-- **The thickenings of an exceptional curve have no higher cohomology.** For an exceptional
curve of the first kind `E` and every `n`, the `n`-th thickening `nE`, the closed subscheme cut out
by `I ^ n`, satisfies `Hᵠ(nE, 𝒪_{nE}) = 0` for `q ≥ 1`. Its successive layers are the
restrictions `𝒪_X(-jE)|_E`, the positive twists `𝒪(j)` on `E ≅ ℙ¹_κ`. -/
theorem subsingleton_cohomology_succ_trivial_thickening (n q : ℕ) :
    Subsingleton (Cohomology (InvertibleSheaf.trivial (I ^ n).subscheme).obj (q + 1)) := by
  suffices h : Subsingleton (Cohomology (I ^ n).pushforwardSubscheme (q + 1)) by
    exact (subsingleton_cohomology_congr (InvertibleSheaf.trivialObjIsoUnit _) (q + 1)).mpr
      ((cohomologyPushforwardIso (I ^ n).subschemeι (SheafOfModules.unit _)
        (q + 1)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h)
  induction n with
  | zero =>
    rw [pow_zero, one_eq_top]
    exact (cohomologyPushforwardIso _ _
      (q + 1)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
        (subsingleton_cohomology_of_isEmpty _ _)
  | succ n ih =>
    -- The middle term of `𝒪_X(-nE)|_E ⟶ 𝒪_{(n+1)E} ⟶ 𝒪_{nE}` has vanishing cohomology since the
    -- outer terms do.
    rw [pow_succ']
    have h₃ : Subsingleton (Cohomology (mulSequence I (I ^ n)).X₃ (q + 1)) := by
      simpa only [mulSequence_X₃] using ih
    simpa only [mulSequence_X₂] using
      subsingleton_cohomology_X₂ (shortExact_mulSequence I (I ^ n)) (q + 1)
        (hE.subsingleton_cohomology_succ_mulSequence_X₁ n q) h₃

/-- Regular functions on `(n + 1)E` restrict surjectively to `nE`: the kernel `𝒪_X(-nE)|_E` of
the restriction has no first cohomology. -/
private lemma pushforwardSubschemeMap_pow_succ_app_top_surjective (n : ℕ) :
    Function.Surjective
      ((pushforwardSubschemeMap (I.pow_le_pow_right n.le_succ)).app ⊤) := by
  -- Generalize the ideal together with its inequality, which depends on the ideal being
  -- rewritten by `pow_succ'`.
  have key : ∀ (J : X.IdealSheafData) (_ : J = I * I ^ n) (h : J ≤ I ^ n),
      Function.Surjective ((pushforwardSubschemeMap h).app ⊤) := by
    rintro _ rfl h
    have hg : (mulSequence I (I ^ n)).g = pushforwardSubschemeMap h := mulSequence_g I (I ^ n)
    rw [← hg]
    exact sections_surjective (shortExact_mulSequence I (I ^ n))
      (hE.subsingleton_cohomology_succ_mulSequence_X₁ n 0)
  exact key _ (pow_succ' I n) _

/-- **Regular functions on the thickenings of an exceptional curve lift.** For an exceptional curve
of the first kind `E` and `m ≤ n`, every regular function on the thickening `mE` extends to the
larger thickening `nE`: the restriction `Γ(nE, 𝒪) ⟶ Γ(mE, 𝒪)` is surjective. -/
theorem appTop_inclusion_pow_surjective {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (inclusion (I.pow_le_pow_right hmn)).appTop := by
  have hsurj : Function.Surjective ((pushforwardSubschemeMap (I.pow_le_pow_right hmn)).app ⊤) := by
    induction n, hmn using Nat.le_induction with
    | base =>
      rw [pushforwardSubschemeMap_refl, Scheme.Modules.Hom.id_app]
      exact fun y ↦ ⟨y, rfl⟩
    | succ n hmn ih =>
      rw [← pushforwardSubschemeMap_comp (I.pow_le_pow_right n.le_succ)
        (I.pow_le_pow_right hmn), Scheme.Modules.Hom.comp_app, ConcreteCategory.coe_comp]
      exact ih.comp (hE.pushforwardSubschemeMap_pow_succ_app_top_surjective n)
  -- On global sections, the restriction is pullback of functions along the inclusion.
  intro z
  obtain ⟨s, hs⟩ := hsurj z
  refine ⟨s, ?_⟩
  have h := pushforwardSubschemeMap_app (I.pow_le_pow_right hmn) ⊤ s
  have htop := Scheme.Hom.appLE_eq_app (f := inclusion (I.pow_le_pow_right hmn))
    (U := (⊤ : (I ^ n).subscheme.Opens))
  exact (ConcreteCategory.congr_hom htop s).symm.trans (h.symm.trans hs)

/-- The `d`-th conormal power has `d + 1` independent sections over the constant field of the
exceptional curve. -/
theorem finrank_globalSections_cohomology_zero_pullback_pow (d : ℕ) :
    finrank Γ(I.subscheme, ⊤) (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) = d + 1 := by
  obtain ⟨κ, _, e, hOver, heOver, he⟩ := hE.exists_iso_twistingSheaf
  let : I.subscheme.Over (Spec (.of κ)) := hOver
  have : e.hom.IsOver (Spec (.of κ)) := heOver
  let M := ((InvertibleSheaf.pullback I.subschemeι).obj
    (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj
  have hκ := finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul κ
    hE.isField_globalSections M 0
  rw [← e.hom.finrank_cohomology_trivial_of_isIso κ 0,
    projectiveLine.finrank_cohomology_zero_trivial, one_mul,
    ← e.hom.finrank_cohomology_pullback_of_isIso κ M 0,
    (cohomologyBaseLinearEquivOfIso κ (he d).some 0).finrank_eq,
    projectiveLine.finrank_cohomology_zero_twistingSheaf] at hκ
  have hcast : ((d : ℤ) + 1).toNat = d + 1 := by omega
  rw [hcast] at hκ
  exact hκ.symm

section Ring

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- The sections of the `d`-th conormal power have length `d + 1` times the length of the
constant field of the exceptional curve. -/
theorem length_cohomology_zero_pullback_pow (d : ℕ) :
    Module.length R (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) =
      (d + 1) * Module.length R (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  let K : Type u := Γ(I.subscheme, ⊤)
  let : Field K := hE.isField_globalSections.toField
  let : Algebra R K := (baseRingToGlobalSections R I.subscheme).toAlgebra
  have hlength (M : I.subscheme.Modules) (hM : 0 < finrank K (Cohomology M 0)) :
      Module.length R (Cohomology M 0) =
        (finrank K (Cohomology M 0) : ℕ∞) * Module.length R K := by
    have := Module.finite_of_finrank_pos hM
    -- The base ring acts through the global functions on the curve.
    have : IsScalarTower R K (Cohomology M 0) :=
      .of_algebraMap_smul fun r x ↦ by
        rw [RingHom.algebraMap_toAlgebra, Scheme.Modules.base_smul_cohomology]
    rw [Module.length_eq_rank_mul_length_of_free R K, ← Module.finrank_eq_rank,
      Cardinal.toENat_nat]
  have hdim := hE.finrank_globalSections_cohomology_zero_pullback_pow d
  have := hE.isIntegral_subscheme
  rw [hlength _ (hdim.symm ▸ Nat.succ_pos d), hlength _ (by simp [K]),
    hdim, finrank_globalSections_cohomology_zero_trivial_eq_one, Nat.cast_one, one_mul,
    Nat.cast_add, Nat.cast_one]

/-- The restriction of `𝒪_X(-dE) ⊗ 𝒪_X(-nE)` to `E` has sections of length `d + n + 1` times
that of `H⁰(E, 𝒪_E)`. -/
private lemma length_cohomology_zero_pullback_tensorProduct_pow (d n : ℕ) :
    Module.length R (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj
      ((isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf.tensorProduct
        (isEffectiveCartier_pow hE.isEffectiveCartier n).toInvertibleSheaf)).obj 0) =
      ((d + n + 1 : ℕ) : ℕ∞) *
        Module.length R (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  obtain ⟨t⟩ := LineBundleClass.nonempty_iso_pullback_obj_of_mk_eq I.subschemeι
    (LineBundleClass.mk_tensorProduct_pow hE.isEffectiveCartier d n)
  rw [(cohomologyBaseLinearEquivOfIso R t 0).length_eq,
    hE.length_cohomology_zero_pullback_pow R (d + n)]
  simp only [Nat.cast_add, Nat.cast_one]

/-- Vanishing of higher cohomology and the length formula for the sections on thickenings, proved
together by induction on the thickening. -/
private lemma subsingleton_and_length_cohomology_pullback_pow_thickening (d n : ℕ) :
    (∀ q, Subsingleton (Cohomology ((InvertibleSheaf.pullback (I ^ n).subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj (q + 1))) ∧
    Module.length R (Cohomology ((InvertibleSheaf.pullback (I ^ n).subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) =
      ((∑ j ∈ Finset.range n, (d + j + 1) : ℕ) : ℕ∞) *
        Module.length R (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_top]
    have := subsingleton_cohomology_of_isEmpty
      ((InvertibleSheaf.pullback (⊤ : X.IdealSheafData).subschemeι).obj
        (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0
    exact ⟨fun q ↦ subsingleton_cohomology_of_isEmpty _ _, by simp [Module.length_eq_zero]⟩
  | succ n ih =>
    have hJ := isEffectiveCartier_pow hE.isEffectiveCartier n
    -- The layer `𝒪_X(-(d + n)E)|_E` and the smaller thickening have no higher cohomology, so
    -- neither has the larger thickening.
    have hhigher (q : ℕ) : Subsingleton (Cohomology
        ((InvertibleSheaf.pullback (I ^ (n + 1)).subschemeι).obj
          (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj (q + 1)) := by
      have hle := InvertibleSheaf.length_cohomology_pullback_subschemeι_mul_le
        (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf I hJ R (q + 1)
      rw [← pow_succ'] at hle
      rw [(Module.length_eq_zero_iff (R := R)).mpr
          (hE.subsingleton_cohomology_succ_pullback_tensorProduct_pow d n q),
        (Module.length_eq_zero_iff (R := R)).mpr (ih.1 q), add_zero, nonpos_iff_eq_zero,
        Module.length_eq_zero_iff] at hle
      exact hle
    refine ⟨hhigher, ?_⟩
    have h := InvertibleSheaf.length_cohomology_pullback_subschemeι_mul
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf I hJ R
      (hE.subsingleton_cohomology_succ_pullback_tensorProduct_pow d n 1)
    rw [← pow_succ'] at h
    have := ih.1 0
    have := hhigher 0
    have := hE.subsingleton_cohomology_succ_pullback_tensorProduct_pow d n 0
    simp only [Module.length_eq_zero, add_zero] at h
    rw [← h, hE.length_cohomology_zero_pullback_tensorProduct_pow R d n, ih.2,
      Finset.sum_range_succ, ← add_mul, ← Nat.cast_add, add_comm (d + n + 1)]

/-- **The lengths of the sections of `𝒪_X(-dE)` on the thickenings of an exceptional curve.**
Over a commutative ring `R` over which `X` lies, the restriction of `𝒪_X(-dE)` to the `n`-th
thickening `nE` has sections of length `ℓ · ∑_{j < n} (d + j + 1)` over `R`, where
`ℓ = ℓ_R H⁰(E, 𝒪_E)`: the layer `𝒪_X(-(d + j)E)|_E` contributes `(d + j + 1) · ℓ`. -/
theorem length_cohomology_zero_pullback_pow_thickening (d n : ℕ) :
    Module.length R (Cohomology ((InvertibleSheaf.pullback (I ^ n).subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) =
      ((∑ j ∈ Finset.range n, (d + j + 1) : ℕ) : ℕ∞) *
        Module.length R (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) :=
  (hE.subsingleton_and_length_cohomology_pullback_pow_thickening R d n).2

/-- The ideal sheaf of `0 • E` is trivial, so its restriction to `nE` is the structure sheaf. -/
private lemma mk_pullback_pow_zero_eq_mk_trivial (n : ℕ) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (I ^ n).subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier 0).toInvertibleSheaf) =
      LineBundleClass.mk (InvertibleSheaf.trivial (I ^ n).subscheme) := by
  rw [← LineBundleClass.pullback_mk,
    LineBundleClass.mk_toInvertibleSheaf_pow hE.isEffectiveCartier, pow_zero,
    LineBundleClass.pullback_one, LineBundleClass.mk_trivial]

omit hE in
/-- `∑_{j < n} (j + 1) = (n + 1).choose 2`. -/
private lemma sum_range_zero_add_add_one_eq_choose (n : ℕ) :
    ∑ j ∈ Finset.range n, (0 + j + 1) = (n + 1).choose 2 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range_succ']
  simp

/-- **The length of the functions on the thickenings of an exceptional curve.** Over a
commutative ring `R` over which `X` lies, the global functions on the `n`-th thickening `nE` of an
exceptional curve of the first kind `E` have length over `R` equal to `(n + 1).choose 2` times the
length of the global functions on `E`. -/
theorem length_cohomology_zero_trivial_thickening (n : ℕ) :
    Module.length R (Cohomology (InvertibleSheaf.trivial (I ^ n).subscheme).obj 0) =
      ((n + 1).choose 2 : ℕ) *
        Module.length R (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  obtain ⟨t⟩ := LineBundleClass.mk_eq_mk_iff.mp (hE.mk_pullback_pow_zero_eq_mk_trivial n)
  rw [← (cohomologyBaseLinearEquivOfIso R t 0).length_eq,
    hE.length_cohomology_zero_pullback_pow_thickening R 0 n,
    sum_range_zero_add_add_one_eq_choose]

end Ring

section Field

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- **The sections of `𝒪_X(-dE)` on an exceptional curve.** Over a field `k` over which `X` lies,
the restriction of `𝒪_X(-dE)` to an exceptional curve of the first kind `E ≅ ℙ¹_κ` is `𝒪(d)`,
with `d + 1` sections over `κ`, so
`dim_k H⁰(E, 𝒪_X(-dE)|_E) = (d + 1) · dim_k H⁰(E, 𝒪_E)`. -/
theorem finrank_cohomology_zero_pullback_pow (d : ℕ) :
    finrank k (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) =
      (d + 1) * finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  rw [finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul k hE.isField_globalSections,
    hE.finrank_globalSections_cohomology_zero_pullback_pow, mul_comm]

variable [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0)]

/-- Finiteness and the dimension formula for the sections on thickenings, read off from the
length formula over `k`. -/
private lemma finiteDimensional_and_finrank_cohomology_zero_pullback_pow_thickening (d n : ℕ) :
    FiniteDimensional k (Cohomology ((InvertibleSheaf.pullback (I ^ n).subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) ∧
    finrank k (Cohomology ((InvertibleSheaf.pullback (I ^ n).subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) =
      (∑ j ∈ Finset.range n, (d + j + 1)) *
        finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  have h := hE.length_cohomology_zero_pullback_pow_thickening k d n
  rw [Module.length_eq_finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0),
    ← Nat.cast_mul] at h
  -- Finite length over a field means finite dimension.
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (Module.length_ne_top_iff.mp (h.trans_ne (ENat.natCast_ne_top _)))).1
  rw [Module.length_eq_finrank] at h
  exact ⟨inferInstance, by exact_mod_cast h⟩

/-- The sections of `𝒪_X(-dE)` on the thickenings of an exceptional curve `E` are
finite-dimensional over a field `k` over which `X` lies, provided that `H⁰(E, 𝒪_E)` is. -/
theorem finiteDimensional_cohomology_zero_pullback_pow_thickening (d n : ℕ) :
    FiniteDimensional k (Cohomology ((InvertibleSheaf.pullback (I ^ n).subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) :=
  (hE.finiteDimensional_and_finrank_cohomology_zero_pullback_pow_thickening k d n).1

/-- **The sections of `𝒪_X(-dE)` on the thickenings of an exceptional curve.** Over a field `k`
over which `X` lies, with `w = dim_k H⁰(E, 𝒪_E)` finite, the restriction of `𝒪_X(-dE)` to the
`n`-th thickening `nE` has `w · ∑_{j < n} (d + j + 1)` independent sections: the layer
`𝒪_X(-(d + j)E)|_E` contributes `(d + j + 1) · w`. -/
theorem finrank_cohomology_zero_pullback_pow_thickening (d n : ℕ) :
    finrank k (Cohomology ((InvertibleSheaf.pullback (I ^ n).subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) =
      (∑ j ∈ Finset.range n, (d + j + 1)) *
        finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) :=
  (hE.finiteDimensional_and_finrank_cohomology_zero_pullback_pow_thickening k d n).2

/-- **The Hilbert function of an exceptional curve.** Over a field `k` over which `X` lies, with
`w = dim_k H⁰(E, 𝒪_E)` finite, the ring of regular functions on the `n`-th thickening `nE` of an
exceptional curve of the first kind `E` has dimension `w · (n + 1).choose 2` over `k`. For
`w = 1` these are the dimensions of the truncations `k[[x, y]]/(x, y)ⁿ` of a power series ring in
two variables. -/
theorem finrank_cohomology_zero_trivial_thickening (n : ℕ) :
    finrank k (Cohomology (InvertibleSheaf.trivial (I ^ n).subscheme).obj 0) =
      (n + 1).choose 2 * finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  obtain ⟨t⟩ := LineBundleClass.mk_eq_mk_iff.mp (hE.mk_pullback_pow_zero_eq_mk_trivial n)
  rw [← (cohomologyBaseLinearEquivOfIso k t 0).finrank_eq,
    hE.finrank_cohomology_zero_pullback_pow_thickening k 0 n,
    sum_range_zero_add_add_one_eq_choose]

end Field

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
