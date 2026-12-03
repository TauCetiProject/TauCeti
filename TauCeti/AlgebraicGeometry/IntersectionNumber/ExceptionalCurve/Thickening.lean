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
  (`IsExceptionalCurveOfFirstKind.surjective_appTop_inclusion_pow`);
* over a field `k` over which `X` lies, with `w = dim_k H⁰(E, 𝒪_E)` finite, the restriction of
  `𝒪_X(-dE)` to `E` has `(d + 1) · w` independent sections
  (`IsExceptionalCurveOfFirstKind.finrank_cohomology_zero_pullback_pow`), and its restriction to
  `nE` has `w · ∑_{j < n} (d + j + 1)`, the layers being `𝒪(d + j)`
  (`IsExceptionalCurveOfFirstKind.finrank_cohomology_zero_pullback_pow_thickening`); in
  particular the ring of regular functions on `nE` has dimension `w · (n + 1).choose 2`
  (`IsExceptionalCurveOfFirstKind.finrank_cohomology_zero_trivial_thickening`).

These are the inputs of Castelnuovo's contractibility criterion: the surjectivity makes the
inverse system of the rings `Γ(nE, 𝒪)` satisfy the Mittag-Leffler condition, and the dimensions
`(n + 1).choose 2 = dim_k k[[x, y]]/(x, y)ⁿ` are those of the truncations of a power series ring
in two variables, the completed local ring of the regular point to which `E` contracts.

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

omit hE in
/-- Line bundles with the same class have isomorphic pullbacks. -/
private lemma nonempty_iso_pullback_obj_of_mk_eq {Y : Scheme.{u}} (f : Y ⟶ X)
    {L L' : InvertibleSheaf X} (h : LineBundleClass.mk L = LineBundleClass.mk L') :
    Nonempty
      (((InvertibleSheaf.pullback f).obj L).obj ≅ ((InvertibleSheaf.pullback f).obj L').obj) := by
  rw [← LineBundleClass.mk_eq_mk_iff, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
    h]

omit hE in
/-- The ideal sheaf of `(d + n)E` is the tensor product of those of `dE` and `nE`, up to
isomorphism. -/
private lemma mk_tensorProduct_pow (hI : I.IsEffectiveCartier) (d n : ℕ) :
    LineBundleClass.mk ((isEffectiveCartier_pow hI d).toInvertibleSheaf.tensorProduct
      (isEffectiveCartier_pow hI n).toInvertibleSheaf) =
      LineBundleClass.mk (isEffectiveCartier_pow hI (d + n)).toInvertibleSheaf := by
  rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_toInvertibleSheaf_pow hI d,
    LineBundleClass.mk_toInvertibleSheaf_pow hI n, LineBundleClass.mk_toInvertibleSheaf_pow hI,
    pow_add]

/-- An exceptional curve is a projective line `ℙ¹_κ` on which `𝒪_X(-dE)` restricts to `𝒪(d)` for
every `d`, the conormal bundle `𝒪_X(-E)|_E` being `𝒪(1)`. -/
private lemma exists_iso_twistingSheaf :
    ∃ (κ : Type u) (_ : Field κ) (e : projectiveLine κ ≅ I.subscheme), ∀ d : ℕ,
      Nonempty ((Scheme.Modules.pullback e.hom).obj ((InvertibleSheaf.pullback I.subschemeι).obj
        (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj ≅
          Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)) d) := by
  obtain ⟨κ, _, e, he⟩ := hE.exists_iso
  refine ⟨κ, inferInstance, e, fun d ↦ ?_⟩
  rw [← InvertibleSheaf.pullback_obj_obj, projectiveLine.nonempty_iso_twistingSheaf_iff,
    ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp, LineBundleClass.mk_toInvertibleSheaf_pow hE.isEffectiveCartier,
    LineBundleClass.pullback_pow, LineBundleClass.eulerDegree_pow_of_isIntegral,
    LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk,
    (projectiveLine.nonempty_iso_twistingSheaf_iff κ _ 1).mp he, mul_one]

/-- **The restrictions of `𝒪_X(-dE)` to an exceptional curve have no higher cohomology.** For an
exceptional curve of the first kind `E ≅ ℙ¹_κ` and `d ≥ 0`, the restriction `𝒪_X(-dE)|_E` is
`𝒪(d)` on `ℙ¹_κ`, so `Hᵠ(E, 𝒪_X(-dE)|_E) = 0` for `q ≥ 1`. -/
theorem subsingleton_cohomology_succ_pullback_pow (d q : ℕ) :
    Subsingleton (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj (q + 1)) := by
  obtain ⟨κ, _, e, he⟩ := hE.exists_iso_twistingSheaf
  -- Regard `E` as a scheme over `κ` through `e`, so that `e` is an isomorphism over `κ`.
  let : I.subscheme.Over (Spec (.of κ)) := ⟨e.inv ≫ (projectiveLine κ ↘ Spec (.of κ))⟩
  have : e.hom.IsOver (Spec (.of κ)) := ⟨e.hom_inv_id_assoc _⟩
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
  obtain ⟨t⟩ := nonempty_iso_pullback_obj_of_mk_eq I.subschemeι
    (mk_tensorProduct_pow hE.isEffectiveCartier d n)
  exact ((cohomologyFunctor _ (q + 1)).mapIso
    t).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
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
    let t : (InvertibleSheaf.trivial (I ^ n).subscheme).obj ≅
        SheafOfModules.unit (I ^ n).subscheme.ringCatSheaf :=
      eqToIso (InvertibleSheaf.trivial_obj _) ≪≫ TauCeti.SheafOfModules.freePUnitIsoUnit _
    exact ((cohomologyFunctor _ (q + 1)).mapIso
      t).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
      ((cohomologyPushforwardIso (I ^ n).subschemeι _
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
    exact subsingleton_cohomology_X₂ (shortExact_mulSequence I (I ^ n)) (q + 1)
      (hE.subsingleton_cohomology_succ_mulSequence_X₁ n q) ih

/-- Regular functions on `(n + 1)E` restrict surjectively to `nE`: the kernel `𝒪_X(-nE)|_E` of
the restriction has no first cohomology. -/
private lemma surjective_app_top_pushforwardSubschemeMap_pow_succ (n : ℕ) :
    Function.Surjective
      ((pushforwardSubschemeMap (I.pow_le_pow_right n.le_succ)).app ⊤) := by
  have key : ∀ (J : X.IdealSheafData) (_ : J = I * I ^ n) (h : J ≤ I ^ n),
      Function.Surjective ((pushforwardSubschemeMap h).app ⊤) := by
    rintro _ rfl _
    exact sections_surjective (shortExact_mulSequence I (I ^ n))
      (hE.subsingleton_cohomology_succ_mulSequence_X₁ n 0)
  exact key _ (pow_succ' I n) _

/-- **Regular functions on the thickenings of an exceptional curve lift.** For an exceptional curve
of the first kind `E` and `m ≤ n`, every regular function on the thickening `mE` extends to the
larger thickening `nE`: the restriction `Γ(nE, 𝒪) ⟶ Γ(mE, 𝒪)` is surjective. -/
theorem surjective_appTop_inclusion_pow {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (inclusion (I.pow_le_pow_right hmn)).appTop := by
  have hsurj : Function.Surjective ((pushforwardSubschemeMap (I.pow_le_pow_right hmn)).app ⊤) := by
    induction n, hmn using Nat.le_induction with
    | base =>
      rw [pushforwardSubschemeMap_refl, Scheme.Modules.Hom.id_app]
      exact fun y ↦ ⟨y, rfl⟩
    | succ n hmn ih =>
      rw [← pushforwardSubschemeMap_comp (I.pow_le_pow_right n.le_succ)
        (I.pow_le_pow_right hmn), Scheme.Modules.Hom.comp_app, ConcreteCategory.coe_comp]
      exact ih.comp (hE.surjective_app_top_pushforwardSubschemeMap_pow_succ n)
  -- On global sections, the restriction is pullback of functions along the inclusion.
  intro z
  obtain ⟨s, hs⟩ := hsurj z
  refine ⟨s, ?_⟩
  have h := pushforwardSubschemeMap_app (I.pow_le_pow_right hmn) ⊤ s
  have htop := Scheme.Hom.appLE_eq_app (f := inclusion (I.pow_le_pow_right hmn))
    (U := (⊤ : (I ^ n).subscheme.Opens))
  exact (ConcreteCategory.congr_hom htop s).symm.trans (h.symm.trans hs)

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
  obtain ⟨κ, _, e, he⟩ := hE.exists_iso_twistingSheaf
  -- Regard `E` as a scheme over `κ` through `e`, so that `e` is an isomorphism over `κ`.
  let : I.subscheme.Over (Spec (.of κ)) := ⟨e.inv ≫ (projectiveLine κ ↘ Spec (.of κ))⟩
  have : e.hom.IsOver (Spec (.of κ)) := ⟨e.hom_inv_id_assoc _⟩
  let M := ((InvertibleSheaf.pullback I.subschemeι).obj
    (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj
  -- Both dimensions are multiples of the dimension over the constant field `Γ(E, 𝒪_E)`.
  have hk := finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul k
    hE.isField_globalSections M 0
  have hκ := finrank_cohomology_eq_finrank_cohomology_zero_trivial_mul κ
    hE.isField_globalSections M 0
  rw [← e.hom.finrank_cohomology_trivial_of_isIso κ 0,
    projectiveLine.finrank_cohomology_zero_trivial, one_mul,
    ← e.hom.finrank_cohomology_pullback_of_isIso κ M 0,
    (cohomologyBaseLinearEquivOfIso κ (he d).some 0).finrank_eq,
    projectiveLine.finrank_cohomology_zero_twistingSheaf] at hκ
  rw [hk, ← hκ, mul_comm, show ((d : ℤ) + 1).toNat = d + 1 by omega]

/-- The restriction of `𝒪_X(-dE) ⊗ 𝒪_X(-nE)` to `E` has `(d + n + 1) · dim_k H⁰(E, 𝒪_E)`
sections. -/
private lemma finrank_cohomology_zero_pullback_tensorProduct_pow (d n : ℕ) :
    finrank k (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj
      ((isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf.tensorProduct
        (isEffectiveCartier_pow hE.isEffectiveCartier n).toInvertibleSheaf)).obj 0) =
      (d + n + 1) * finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  obtain ⟨t⟩ := nonempty_iso_pullback_obj_of_mk_eq I.subschemeι
    (mk_tensorProduct_pow hE.isEffectiveCartier d n)
  rw [(cohomologyBaseLinearEquivOfIso k t 0).finrank_eq,
    hE.finrank_cohomology_zero_pullback_pow k (d + n)]

variable [FiniteDimensional k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0)]

/-- `dim_k H⁰(E, 𝒪_E)` is positive once finite, `E` being nonempty. -/
private lemma finrank_cohomology_zero_trivial_pos :
    0 < finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  have := hE.isIntegral_subscheme
  have : Nontrivial (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) :=
    Module.nontrivial_of_finrank_pos (R := Γ(I.subscheme, ⊤))
      (by rw [finrank_globalSections_cohomology_zero_trivial_eq_one]; exact Nat.one_pos)
  exact Module.finrank_pos

/-- Finiteness and the dimension formula for the sections on thickenings, proved together by
induction on the thickening. -/
private lemma finiteDimensional_and_finrank_cohomology_zero_pullback_pow_thickening (d n : ℕ) :
    FiniteDimensional k (Cohomology ((InvertibleSheaf.pullback (I ^ n).subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) ∧
    finrank k (Cohomology ((InvertibleSheaf.pullback (I ^ n).subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0) =
      (∑ j ∈ Finset.range n, (d + j + 1)) *
        finrank k (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) := by
  induction n with
  | zero =>
    rw [pow_zero, one_eq_top]
    have := subsingleton_cohomology_of_isEmpty
      ((InvertibleSheaf.pullback (⊤ : X.IdealSheafData).subschemeι).obj
        (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf).obj 0
    exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    have hJ := isEffectiveCartier_pow hE.isEffectiveCartier n
    -- The layer `𝒪_X(-(d + n)E)|_E` has finite-dimensional sections and no first cohomology.
    have hlayer : FiniteDimensional k (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj
        ((isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf.tensorProduct
          hJ.toInvertibleSheaf)).obj 0) :=
      Module.finite_of_finrank_pos (by
        rw [hE.finrank_cohomology_zero_pullback_tensorProduct_pow k d n]
        exact Nat.mul_pos (by omega) (hE.finrank_cohomology_zero_trivial_pos k))
    have hfin := InvertibleSheaf.finiteDimensional_cohomology_pullback_subschemeι_mul k
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf I hJ hlayer ih.1
    have hχ := InvertibleSheaf.eulerCharBelow_pullback_subschemeι_mul k
      (isEffectiveCartier_pow hE.isEffectiveCartier d).toInvertibleSheaf I hJ 1
      (fun i hi ↦ by obtain rfl : i = 0 := (by omega); exact hlayer)
      (fun i hi ↦ by obtain rfl : i = 0 := (by omega); exact ih.1)
      (hE.subsingleton_cohomology_succ_pullback_tensorProduct_pow d n 0)
    rw [← pow_succ'] at hfin hχ
    refine ⟨hfin, ?_⟩
    simp only [eulerCharBelow_succ, eulerCharBelow_zero, pow_zero, one_mul, zero_add] at hχ
    rw [hE.finrank_cohomology_zero_pullback_tensorProduct_pow k d n, ih.2] at hχ
    rw [Finset.sum_range_succ]
    zify
    rw [hχ]
    push_cast
    ring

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
  -- The ideal sheaf of `0 • E` is trivial, so its restriction to `nE` is the structure sheaf.
  have h : LineBundleClass.mk ((InvertibleSheaf.pullback (I ^ n).subschemeι).obj
      (isEffectiveCartier_pow hE.isEffectiveCartier 0).toInvertibleSheaf) =
      LineBundleClass.mk (InvertibleSheaf.trivial (I ^ n).subscheme) := by
    rw [← LineBundleClass.pullback_mk,
      LineBundleClass.mk_toInvertibleSheaf_pow hE.isEffectiveCartier, pow_zero,
      LineBundleClass.pullback_one, LineBundleClass.mk_trivial]
  obtain ⟨t⟩ := LineBundleClass.mk_eq_mk_iff.mp h
  rw [← (cohomologyBaseLinearEquivOfIso k t 0).finrank_eq,
    hE.finrank_cohomology_zero_pullback_pow_thickening k 0 n]
  congr 1
  rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range_succ']
  simp

end Field

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
