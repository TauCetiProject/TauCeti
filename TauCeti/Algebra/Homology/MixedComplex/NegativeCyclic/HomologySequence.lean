/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.Embedding.Restriction.Surjective
public import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic.Basic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# The long exact sequence of negative cyclic homology

For a mixed complex `(M, b, B)`, multiplication by `u` identifies the negative cyclic complex
`CC⁻(M) = (M⟦u⟧, b + u B)`, reindexed by `n ↦ n + 2`, with the subcomplex `u CC⁻(M)` of families
whose `u ^ 0`-coefficient vanishes, and the quotient by it is the `u ^ 0`-coefficient, the
`b`-complex `(M, b)`. This gives a short exact sequence of chain complexes
`0 ⟶ CC⁻(M)[-2] ⟶ CC⁻(M) ⟶ (M, b) ⟶ 0`, split in each degree. Its long exact homology sequence
is
`⋯ ⟶ HC⁻_n(M) ⟶ HC⁻_{n - 2}(M) ⟶ HH_{n - 2}(M) ⟶ HC⁻_{n - 1}(M) ⟶ HC⁻_{n - 3}(M) ⟶ ⋯`,
with `HH_n(M)` the `b`-homology. The first map is induced by multiplication by `u`, the second by
the projection onto the `u ^ 0`-coefficient, and the connecting map
`HH_{n - 1}(M) ⟶ HC⁻_n(M)` is induced by Connes' operator: it sends the class of a `b`-cycle `x`
to the class of the family with `u ^ 0`-coefficient `B x` and all other coefficients zero. All
three maps are natural in `M`.

Multiplication by `u` is therefore injective on `HC⁻_n(M)` when `HH_{n - 1}(M)` vanishes,
surjective onto `HC⁻_{n - 2}(M)` when `HH_{n - 2}(M)` vanishes, and an isomorphism when both do.

## Main definitions

* `TauCeti.MixedComplex.negativeCyclicShiftTwo`: the complex `CC⁻(M)[-2]`, with `CC⁻(M)_{n + 2}`
  in degree `n`, the restriction of `CC⁻(M)` along the renumbering `n ↦ n + 2`.
* `TauCeti.MixedComplex.negativeCyclicU`: the chain map `CC⁻(M)[-2] ⟶ CC⁻(M)`, multiplication
  by `u`.
* `TauCeti.MixedComplex.negativeCyclicιZero`: the inclusion `M_n ⟶ CC⁻(M)_n` of the
  `u ^ 0`-coefficient.
* `TauCeti.MixedComplex.fromNegativeCyclic`: the projection `CC⁻(M) ⟶ (M, b)` onto the
  `u ^ 0`-coefficient.
* `TauCeti.MixedComplex.negativeCyclicShortComplex`: the short complex
  `CC⁻(M)[-2] ⟶ CC⁻(M) ⟶ (M, b)`.
* `TauCeti.MixedComplex.negativeCyclicHomologyU`: the map `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)`.
* `TauCeti.MixedComplex.negativeCyclicHomologyB`: the connecting map
  `HH_{n - 1}(M) ⟶ HC⁻_n(M)`.
* `TauCeti.MixedComplex.fromNegativeCyclicNatTrans`: the projection onto the `u ^ 0`-coefficient,
  as a natural transformation `CC⁻ ⟶ (-, b)`.
* `TauCeti.MixedComplex.toNegativeCyclicOfBEqZero`: for `B = 0`, the inclusion of `(M, b)` in
  `CC⁻(M)`, which splits the projection onto the `u ^ 0`-coefficient.

## Main results

* `TauCeti.MixedComplex.negativeCyclicShortComplex_shortExact`: the short complex is short exact.
* `TauCeti.MixedComplex.exact_negativeCyclicHomologyU_homologyMap_fromNegativeCyclic`,
  `TauCeti.MixedComplex.exact_homologyMap_fromNegativeCyclic_negativeCyclicHomologyB`,
  `TauCeti.MixedComplex.exact_negativeCyclicHomologyB_negativeCyclicHomologyU`: exactness of the
  sequence at `HC⁻_{n - 2}(M)`, at `HH_{n - 1}(M)` and at `HC⁻_n(M)`.
* `TauCeti.MixedComplex.liftCycles_homologyπ_negativeCyclicHomologyU`,
  `TauCeti.MixedComplex.homologyπ_negativeCyclicHomologyU`: `u` sends the class of a cycle `z` to
  the class of `u z`.
* `TauCeti.MixedComplex.liftCycles_homologyπ_negativeCyclicHomologyB`: the connecting map sends
  the class of a `b`-cycle `x` to the class of `B x` in the `u ^ 0`-coefficient.
* `TauCeti.MixedComplex.negativeCyclicHomologyU_naturality`,
  `TauCeti.MixedComplex.negativeCyclicHomologyB_naturality`: naturality.
* `TauCeti.MixedComplex.mono_negativeCyclicHomologyU`,
  `TauCeti.MixedComplex.epi_negativeCyclicHomologyU`,
  `TauCeti.MixedComplex.isIso_negativeCyclicHomologyU`: `u` is injective, surjective or bijective
  when the adjacent Hochschild homology vanishes.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), Theorem 1.6 and its proof, p. 570.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, pp. 4–5.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe v u

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasProductsOfShape ℕ C]
  (M : MixedComplex C)

/-- The complex `CC⁻(M)[-2]`: its term in degree `n` is `CC⁻(M)_{n + 2}`, with the differential
of `CC⁻(M)`. It is the restriction of `CC⁻(M)` along the renumbering `n ↦ n + 2` of chain
complexes indexed by `ℤ`, and the source of multiplication by `u`. It is an abbreviation, so that
its terms and differentials unfold to those of `CC⁻(M)`. -/
noncomputable abbrev negativeCyclicShiftTwo : ChainComplex C ℤ :=
  M.negativeCyclic.restriction (ComplexShape.embeddingDown'Add 1 2)

/-- Multiplication by `u`, the chain map `CC⁻(M)[-2] ⟶ CC⁻(M)` with zero `u ^ 0`-coefficient,
moving the coefficient of `u ^ i` to that of `u ^ (i + 1)`. -/
noncomputable def negativeCyclicU : M.negativeCyclicShiftTwo ⟶ M.negativeCyclic where
  f n := M.negativeCyclicLift n fun i ↦ match i with
    | 0 => 0
    | i + 1 => M.negativeCyclicπ (n + 2) i ≫ (M.complex.XIsoOfEq (by omega)).hom
  comm' n m _ := by
    refine M.negativeCyclic_hom_ext fun i ↦ ?_
    rcases i with _ | _ | i <;>
      simp only [ChainComplex.restriction_embeddingDown'Add_d, Category.assoc, negativeCyclicLift_π,
        negativeCyclicLift_π_assoc, negativeCyclic_d_π_zero, negativeCyclic_d_π_succ,
        negativeCyclic_d_π_zero_assoc, negativeCyclic_d_π_succ_assoc, Preadditive.comp_add,
        Preadditive.add_comp, comp_zero, zero_comp, add_zero,
        HomologicalComplex.XIsoOfEq_hom_comp_d, HomologicalComplex.d_comp_XIsoOfEq_hom,
        XIsoOfEq_hom_comp_B, B_comp_XIsoOfEq_hom]

/-- Multiplication by `u` has zero `u ^ 0`-coefficient. -/
@[reassoc (attr := simp)]
lemma negativeCyclicU_f_π_zero (n : ℤ) :
    M.negativeCyclicU.f n ≫ M.negativeCyclicπ n 0 = 0 :=
  M.negativeCyclicLift_π _ _ _

/-- Multiplication by `u` moves the coefficient of `u ^ i` to that of `u ^ (i + 1)`. -/
@[reassoc (attr := simp)]
lemma negativeCyclicU_f_π_succ (n : ℤ) (i : ℕ) :
    M.negativeCyclicU.f n ≫ M.negativeCyclicπ n (i + 1) =
      M.negativeCyclicπ (n + 2) i ≫ (M.complex.XIsoOfEq (by omega)).hom :=
  M.negativeCyclicLift_π _ _ _

/-- The inclusion `M_n ⟶ CC⁻(M)_n` of the `u ^ 0`-coefficient: the family with `u ^ 0`-coefficient
the given element and all other coefficients zero. -/
noncomputable def negativeCyclicιZero (n : ℤ) : M.complex.X n ⟶ M.negativeCyclic.X n :=
  M.negativeCyclicLift _ fun i ↦ match i with
    | 0 => (M.complex.XIsoOfEq (by simp)).hom
    | _ + 1 => 0

/-- The `u ^ 0`-coefficient of `negativeCyclicιZero` is the identity. -/
@[reassoc (attr := simp)]
lemma negativeCyclicιZero_π_zero (n : ℤ) :
    M.negativeCyclicιZero n ≫ M.negativeCyclicπ n 0 = (M.complex.XIsoOfEq (by simp)).hom :=
  M.negativeCyclicLift_π _ _ _

/-- The coefficients of `negativeCyclicιZero` at `u ^ (i + 1)` vanish. -/
@[reassoc (attr := simp)]
lemma negativeCyclicιZero_π_succ (n : ℤ) (i : ℕ) :
    M.negativeCyclicιZero n ≫ M.negativeCyclicπ n (i + 1) = 0 :=
  M.negativeCyclicLift_π _ _ _

/-- The boundary of the family with `u ^ 0`-coefficient `x` and all other coefficients zero is `b x`
in the `u ^ 0`-coefficient plus `u` times `B x`. -/
@[reassoc]
lemma negativeCyclicιZero_d (n m : ℤ) :
    M.negativeCyclicιZero n ≫ M.negativeCyclic.d n m =
      M.complex.d n m ≫ M.negativeCyclicιZero m +
        M.B n (m + 2) ≫ M.negativeCyclicιZero (m + 2) ≫ M.negativeCyclicU.f m := by
  ext (_ | _ | i) <;> simp [negativeCyclic_d_π_succ]

/-- Transporting along an equality of degrees commutes with the inclusion of the
`u ^ 0`-coefficient. -/
@[reassoc]
lemma negativeCyclicιZero_XIsoOfEq_hom {n n' : ℤ} (h : n = n') :
    M.negativeCyclicιZero n ≫ (M.negativeCyclic.XIsoOfEq h).hom =
      (M.complex.XIsoOfEq h).hom ≫ M.negativeCyclicιZero n' := by
  subst h
  simp

/-- The projection `CC⁻(M) ⟶ (M, b)` onto the `u ^ 0`-coefficient, a chain map since the
`u ^ 0`-coefficient of `b + u B` is `b`. -/
noncomputable def fromNegativeCyclic : M.negativeCyclic ⟶ M.complex where
  f n := M.negativeCyclicπ n 0 ≫ (M.complex.XIsoOfEq (by simp)).hom
  comm' n m _ := by
    rw [Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d, negativeCyclic_d_π_zero_assoc,
      HomologicalComplex.d_comp_XIsoOfEq_hom]

/-- The component of `fromNegativeCyclic` in degree `n`. -/
@[simp, reassoc]
lemma fromNegativeCyclic_f (n : ℤ) :
    M.fromNegativeCyclic.f n =
      M.negativeCyclicπ n 0 ≫ (M.complex.XIsoOfEq (by simp)).hom :=
  (rfl)

/-- The projection onto the `u ^ 0`-coefficient is a retraction of its inclusion. -/
@[reassoc]
lemma negativeCyclicιZero_fromNegativeCyclic_f (n : ℤ) :
    M.negativeCyclicιZero n ≫ M.fromNegativeCyclic.f n = 𝟙 _ := by
  simp [fromNegativeCyclic_f]

/-- Projecting onto the `u ^ 0`-coefficient after multiplying by `u` gives zero. -/
@[reassoc (attr := simp)]
lemma negativeCyclicU_fromNegativeCyclic : M.negativeCyclicU ≫ M.fromNegativeCyclic = 0 := by
  ext n : 1
  simp [fromNegativeCyclic_f]

/-- The short complex `CC⁻(M)[-2] ⟶ CC⁻(M) ⟶ (M, b)` of chain complexes, given by multiplication
by `u` and the projection onto the `u ^ 0`-coefficient. -/
noncomputable abbrev negativeCyclicShortComplex : ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk M.negativeCyclicU M.fromNegativeCyclic M.negativeCyclicU_fromNegativeCyclic

/-- The inverse of multiplication by `u` in degree `n`, the morphism `CC⁻(M)_n ⟶ CC⁻(M)_{n + 2}`
moving the coefficient of `u ^ (i + 1)` to that of `u ^ i` and forgetting the
`u ^ 0`-coefficient. -/
private noncomputable def negativeCyclicShiftTwoπ (n : ℤ) :
    M.negativeCyclic.X n ⟶ M.negativeCyclic.X (n + 2) :=
  M.negativeCyclicLift _ fun i ↦ M.negativeCyclicπ n (i + 1) ≫
    (M.complex.XIsoOfEq (by omega)).hom

@[reassoc (attr := simp)]
private lemma negativeCyclicShiftTwoπ_π (n : ℤ) (i : ℕ) :
    M.negativeCyclicShiftTwoπ n ≫ M.negativeCyclicπ (n + 2) i =
      M.negativeCyclicπ n (i + 1) ≫ (M.complex.XIsoOfEq (by omega)).hom :=
  M.negativeCyclicLift_π _ _ _

/-- In each degree, the short complex `CC⁻(M)[-2] ⟶ CC⁻(M) ⟶ (M, b)` is split by the inverse of
multiplication by `u` and the inclusion of the `u ^ 0`-coefficient. -/
private noncomputable def negativeCyclicShortComplexSplitting (n : ℤ) :
    (ShortComplex.mk (M.negativeCyclicU.f n) (M.fromNegativeCyclic.f n)
      (by rw [← HomologicalComplex.comp_f, negativeCyclicU_fromNegativeCyclic,
        HomologicalComplex.zero_f])).Splitting where
  r := M.negativeCyclicShiftTwoπ n
  s := M.negativeCyclicιZero n
  f_r := by
    refine M.negativeCyclic_hom_ext fun i ↦ ?_
    simp
  s_g := M.negativeCyclicιZero_fromNegativeCyclic_f n
  id := by
    refine M.negativeCyclic_hom_ext fun i ↦ ?_
    rcases i with _ | i <;> simp [fromNegativeCyclic_f, Preadditive.add_comp]

/-- For a `b`-cycle `x` of `M_{n - 1}`, the family with `u ^ 0`-coefficient `B x` and all other
coefficients zero is a cycle of `CC⁻(M)_n`. -/
lemma comp_B_negativeCyclicιZero_d_eq_zero {n : ℤ} {A : C} (x : A ⟶ M.complex.X (n - 1))
    (hx : x ≫ M.complex.d (n - 1) (n - 2) = 0) :
    (x ≫ M.B (n - 1) n ≫ M.negativeCyclicιZero n) ≫ M.negativeCyclic.d n (n - 1) = 0 := by
  -- the `u ^ 0`-coefficient of the boundary is `b B x = -B b x = 0`, the `u ^ 1`-coefficient is
  -- `B B x = 0`, and the higher ones vanish
  have h := M.d_B_add_B_d_of_eq (i := n - 1) (j := n - 2) (j' := n) (k := n - 1) (by omega)
    (by omega) (by omega)
  have h' : x ≫ M.B (n - 1) n ≫ M.complex.d n (n - 1) = 0 := by
    rw [eq_neg_of_add_eq_zero_right h, Preadditive.comp_neg, reassoc_of% hx, zero_comp, neg_zero]
  simp [negativeCyclicιZero_d, reassoc_of% h', B_B_assoc]

/-- For a cycle `z` of `CC⁻(M)_n`, its image `u z` in `CC⁻(M)_{n - 2}` is a cycle. -/
lemma comp_negativeCyclicU_f_d_eq_zero {n : ℤ} {A : C} (z : A ⟶ M.negativeCyclic.X n)
    (hz : z ≫ M.negativeCyclic.d n (n - 1) = 0) :
    (z ≫ (M.negativeCyclic.XIsoOfEq (by omega : n = n - 2 + 2)).hom ≫
        M.negativeCyclicU.f (n - 2)) ≫ M.negativeCyclic.d (n - 2) (n - 3) = 0 := by
  have h : (z ≫ (M.negativeCyclic.XIsoOfEq (by omega : n = n - 2 + 2)).hom) ≫
      M.negativeCyclicShiftTwo.d (n - 2) (n - 3) = 0 :=
    (M.negativeCyclic.comp_restriction_embeddingDown'Add_d_eq_zero_iff 2 (sub_add_cancel n 2)
      (by omega : n - 3 + 2 = n - 1) _).2 (by simpa using hz)
  rw [Category.assoc, Category.assoc, M.negativeCyclicU.comm, ← Category.assoc,
    ← Category.assoc, h, zero_comp]

variable {M} {N P : MixedComplex C}

/-- Multiplication by `u` is natural: `CC⁻(f)[-2] ≫ u_N = u_M ≫ CC⁻(f)`, where `CC⁻(f)[-2]` is
the restriction of `CC⁻(f)`. -/
@[reassoc]
lemma negativeCyclicU_naturality (f : M ⟶ N) :
    HomologicalComplex.restrictionMap (negativeCyclicMap f) _ ≫ N.negativeCyclicU =
      M.negativeCyclicU ≫ negativeCyclicMap f := by
  ext n : 1
  refine N.negativeCyclic_hom_ext fun i ↦ ?_
  rcases i with _ | i <;>
    simp [negativeCyclicMap_f_π_assoc, HomologicalComplex.XIsoOfEq_hom_naturality]

/-- The projection onto the `u ^ 0`-coefficient is natural: `CC⁻(f) ≫ π₀ = π₀ ≫ f`. -/
@[reassoc]
lemma fromNegativeCyclic_naturality (f : M ⟶ N) :
    negativeCyclicMap f ≫ N.fromNegativeCyclic = M.fromNegativeCyclic ≫ f.hom := by
  ext n : 1
  simp [fromNegativeCyclic_f, negativeCyclicMap_f_π_assoc,
    HomologicalComplex.XIsoOfEq_hom_naturality]

variable (C) in
/-- The projection onto the `u ^ 0`-coefficient as a natural transformation from `CC⁻` to the
forgetful functor. -/
noncomputable def fromNegativeCyclicNatTrans : negativeCyclicFunctor C ⟶ forget C where
  app M := M.fromNegativeCyclic
  naturality _ _ f := fromNegativeCyclic_naturality f

variable (M) in
@[simp]
lemma fromNegativeCyclicNatTrans_app :
    (fromNegativeCyclicNatTrans C).app M = M.fromNegativeCyclic := (rfl)

variable (M) in
/-- For a mixed complex with `B = 0`, the inclusion of `(M, b)` in `CC⁻(M)` as the
`u ^ 0`-coefficients. In general the inclusions `negativeCyclicιZero` do not form a chain map. -/
noncomputable def toNegativeCyclicOfBEqZero (hB : ∀ i j, M.B i j = 0) :
    M.complex ⟶ M.negativeCyclic where
  f n := M.negativeCyclicιZero n
  comm' n m _ := by
    refine M.negativeCyclic_hom_ext fun i ↦ ?_
    rcases i with _ | _ | i <;> simp [hB]

variable (M) in
@[simp]
lemma toNegativeCyclicOfBEqZero_f (hB : ∀ i j, M.B i j = 0) (n : ℤ) :
    (M.toNegativeCyclicOfBEqZero hB).f n = M.negativeCyclicιZero n := (rfl)

variable (M) in
/-- If `B = 0`, the projection of `CC⁻(M)` onto the `u ^ 0`-coefficient is split by the inclusion of
the `u ^ 0`-coefficients. -/
@[reassoc (attr := simp)]
lemma toNegativeCyclicOfBEqZero_fromNegativeCyclic (hB : ∀ i j, M.B i j = 0) :
    M.toNegativeCyclicOfBEqZero hB ≫ M.fromNegativeCyclic = 𝟙 M.complex := by
  ext n : 1
  exact M.negativeCyclicιZero_fromNegativeCyclic_f n

end Preadditive

section Homology

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  [HasProductsOfShape ℕ C] (M : MixedComplex C)

/-- The transformation `HC⁻_n ⟶ HH_n` induced by `fromNegativeCyclicNatTrans` is, at a mixed
complex `M`, the map induced by the projection of `CC⁻(M)` onto the `u ^ 0`-coefficient. -/
lemma whiskerRight_fromNegativeCyclicNatTrans_homologyFunctor_app (n : ℤ) :
    (Functor.whiskerRight (fromNegativeCyclicNatTrans C)
      (HomologicalComplex.homologyFunctor C _ n)).app M =
        HomologicalComplex.homologyMap M.fromNegativeCyclic n :=
  congrArg (HomologicalComplex.homologyMap · n) (fromNegativeCyclicNatTrans_app M)

/-- The map `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)` induced by multiplication by `u`, through the
identification of `HC⁻_n(M)` with the homology of `CC⁻(M)[-2]` in degree `n - 2`. -/
noncomputable def negativeCyclicHomologyU (n : ℤ) :
    M.negativeCyclic.homology n ⟶ M.negativeCyclic.homology (n - 2) :=
  (M.negativeCyclic.restrictionAddHomologyIso 2 (n - 2) n (sub_add_cancel n 2)).inv ≫
    HomologicalComplex.homologyMap M.negativeCyclicU (n - 2)

/-- The map `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)` is the map induced by multiplication by `u` on homology,
through the identification of `HC⁻_n(M)` with the homology of `CC⁻(M)[-2]` in degree `n - 2`. -/
lemma negativeCyclicHomologyU_def (n : ℤ) :
    M.negativeCyclicHomologyU n =
      (M.negativeCyclic.restrictionAddHomologyIso 2 (n - 2) n (sub_add_cancel n 2)).inv ≫
        HomologicalComplex.homologyMap M.negativeCyclicU (n - 2) := by
  rw [negativeCyclicHomologyU]

@[reassoc (attr := simp)]
lemma negativeCyclicHomologyU_homologyMap_fromNegativeCyclic (n : ℤ) :
    M.negativeCyclicHomologyU n ≫ HomologicalComplex.homologyMap M.fromNegativeCyclic (n - 2) =
      0 := by
  simp [negativeCyclicHomologyU, ← HomologicalComplex.homologyMap_comp]

/-- The map `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)` sends the class of a cycle `z` of `CC⁻(M)_n` to the
class of `u z`. -/
@[reassoc]
theorem liftCycles_homologyπ_negativeCyclicHomologyU {n : ℤ} {A : C}
    (z : A ⟶ M.negativeCyclic.X n) (hz : z ≫ M.negativeCyclic.d n (n - 1) = 0) :
    M.negativeCyclic.liftCycles z (n - 1) (by simp) hz ≫ M.negativeCyclic.homologyπ n ≫
        M.negativeCyclicHomologyU n =
      M.negativeCyclic.liftCycles
          (z ≫ (M.negativeCyclic.XIsoOfEq (by omega : n = n - 2 + 2)).hom ≫
            M.negativeCyclicU.f (n - 2)) (n - 3) (by simp; omega)
          (M.comp_negativeCyclicU_f_d_eq_zero z hz) ≫
        M.negativeCyclic.homologyπ (n - 2) := by
  rw [negativeCyclicHomologyU, ChainComplex.liftCycles_homologyπ_restrictionAddHomologyIso_inv_assoc
      _ _ _ z (n - 3) (n - 1) (by simp; omega) (by simp) hz,
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  simp only [Category.assoc]

/-- The map `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)` on the class of the universal cycle of `CC⁻(M)_n`: it
is the class of its image under multiplication by `u`. -/
@[reassoc]
theorem homologyπ_negativeCyclicHomologyU (n : ℤ) :
    M.negativeCyclic.homologyπ n ≫ M.negativeCyclicHomologyU n =
      M.negativeCyclic.liftCycles
          (M.negativeCyclic.iCycles n ≫ (M.negativeCyclic.XIsoOfEq (by omega : n = n - 2 + 2)).hom ≫
            M.negativeCyclicU.f (n - 2)) (n - 3) (by simp; omega)
          (M.comp_negativeCyclicU_f_d_eq_zero _ (by simp)) ≫
        M.negativeCyclic.homologyπ (n - 2) := by
  have := M.liftCycles_homologyπ_negativeCyclicHomologyU (M.negativeCyclic.iCycles n) (by simp)
  rwa [HomologicalComplex.liftCycles_iCycles, Category.id_comp] at this

variable {M} {N : MixedComplex C}

/-- The map `u` on negative cyclic homology is natural in `M`. -/
@[reassoc]
theorem negativeCyclicHomologyU_naturality (f : M ⟶ N) (n : ℤ) :
    M.negativeCyclicHomologyU n ≫ HomologicalComplex.homologyMap (negativeCyclicMap f) (n - 2) =
      HomologicalComplex.homologyMap (negativeCyclicMap f) n ≫ N.negativeCyclicHomologyU n := by
  rw [negativeCyclicHomologyU, negativeCyclicHomologyU, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← negativeCyclicU_naturality,
    HomologicalComplex.homologyMap_comp,
    ChainComplex.homologyMap_restrictionAddHomologyIso_inv_assoc]

end Homology

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasProductsOfShape ℕ C]
  (M : MixedComplex C)

/-- The short complex `0 ⟶ CC⁻(M)[-2] ⟶ CC⁻(M) ⟶ (M, b) ⟶ 0` is short exact: multiplication by
`u` is a kernel of the projection onto the `u ^ 0`-coefficient, which is surjective. -/
lemma negativeCyclicShortComplex_shortExact : M.negativeCyclicShortComplex.ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (M.negativeCyclicShortComplexSplitting n).shortExact

/-- The connecting map `HH_{n - 1}(M) ⟶ HC⁻_n(M)` of the short exact sequence
`0 ⟶ CC⁻(M)[-2] ⟶ CC⁻(M) ⟶ (M, b) ⟶ 0`. By
`TauCeti.MixedComplex.liftCycles_homologyπ_negativeCyclicHomologyB` it sends the class of a
`b`-cycle `x` to the class of `B x` in the `u ^ 0`-coefficient. -/
noncomputable def negativeCyclicHomologyB (n : ℤ) :
    M.complex.homology (n - 1) ⟶ M.negativeCyclic.homology n :=
  M.negativeCyclicShortComplex_shortExact.δ (n - 1) (n - 2) (by simp; omega) ≫
    (M.negativeCyclic.restrictionAddHomologyIso 2 (n - 2) n (sub_add_cancel n 2)).hom

@[reassoc (attr := simp)]
lemma homologyMap_fromNegativeCyclic_negativeCyclicHomologyB (n : ℤ) :
    HomologicalComplex.homologyMap M.fromNegativeCyclic (n - 1) ≫
        M.negativeCyclicHomologyB n = 0 := by
  rw [negativeCyclicHomologyB, ← Category.assoc,
    M.negativeCyclicShortComplex_shortExact.comp_δ, zero_comp]

@[reassoc (attr := simp)]
lemma negativeCyclicHomologyB_negativeCyclicHomologyU (n : ℤ) :
    M.negativeCyclicHomologyB n ≫ M.negativeCyclicHomologyU n = 0 := by
  rw [negativeCyclicHomologyB, negativeCyclicHomologyU, Category.assoc, Iso.hom_inv_id_assoc]
  exact M.negativeCyclicShortComplex_shortExact.δ_comp _ _ _

/-- Exactness at `HC⁻_{n - 2}(M)`: `HC⁻_n(M) ⟶ HC⁻_{n - 2}(M) ⟶ HH_{n - 2}(M)`. -/
lemma exact_negativeCyclicHomologyU_homologyMap_fromNegativeCyclic (n : ℤ) :
    (ShortComplex.mk _ _ (M.negativeCyclicHomologyU_homologyMap_fromNegativeCyclic n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (M.negativeCyclicShortComplex_shortExact.homology_exact₂ (n - 2))
  exact ShortComplex.isoMk
    (M.negativeCyclic.restrictionAddHomologyIso 2 (n - 2) n (sub_add_cancel n 2)) (Iso.refl _)
    (Iso.refl _)
    (by simp [negativeCyclicHomologyU]) (by simp)

/-- Exactness at `HH_{n - 1}(M)`: `HC⁻_{n - 1}(M) ⟶ HH_{n - 1}(M) ⟶ HC⁻_n(M)`. -/
lemma exact_homologyMap_fromNegativeCyclic_negativeCyclicHomologyB (n : ℤ) :
    (ShortComplex.mk _ _ (M.homologyMap_fromNegativeCyclic_negativeCyclicHomologyB n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (M.negativeCyclicShortComplex_shortExact.homology_exact₃ (n - 1) (n - 2) (by simp; omega))
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (M.negativeCyclic.restrictionAddHomologyIso 2 (n - 2) n (sub_add_cancel n 2))
    (by simp) (by simp [negativeCyclicHomologyB])

/-- Exactness at `HC⁻_n(M)`: `HH_{n - 1}(M) ⟶ HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)`. -/
lemma exact_negativeCyclicHomologyB_negativeCyclicHomologyU (n : ℤ) :
    (ShortComplex.mk _ _ (M.negativeCyclicHomologyB_negativeCyclicHomologyU n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (M.negativeCyclicShortComplex_shortExact.homology_exact₁ (n - 1) (n - 2) (by simp; omega))
  exact ShortComplex.isoMk (Iso.refl _)
    (M.negativeCyclic.restrictionAddHomologyIso 2 (n - 2) n (sub_add_cancel n 2)) (Iso.refl _)
    (by simp [negativeCyclicHomologyB]) (by simp [negativeCyclicHomologyU])

/-- The connecting map `HH_{n - 1}(M) ⟶ HC⁻_n(M)` is induced by Connes' operator: it sends the
class of a `b`-cycle `x` of `M_{n - 1}` to the class of the family with `u ^ 0`-coefficient `B x`
and all other coefficients zero. -/
theorem liftCycles_homologyπ_negativeCyclicHomologyB {n : ℤ} {A : C}
    (x : A ⟶ M.complex.X (n - 1)) (hx : x ≫ M.complex.d (n - 1) (n - 2) = 0) :
    M.complex.liftCycles x (n - 2) (by simp; omega) hx ≫ M.complex.homologyπ (n - 1) ≫
        M.negativeCyclicHomologyB n =
      M.negativeCyclic.liftCycles (x ≫ M.B (n - 1) n ≫ M.negativeCyclicιZero n) (n - 1)
          (by simp) (M.comp_B_negativeCyclicιZero_d_eq_zero x hx) ≫
        M.negativeCyclic.homologyπ n := by
  -- `ι₀ x` lifts `x` along the projection onto the `u ^ 0`-coefficient, and its boundary is
  -- `u` times the family with `u ^ 0`-coefficient `B x`
  have hlift : (x ≫ M.negativeCyclicιZero (n - 1)) ≫ M.fromNegativeCyclic.f (n - 1) = x := by
    simp
  have hd : (x ≫ M.B (n - 1) (n - 2 + 2) ≫ M.negativeCyclicιZero (n - 2 + 2)) ≫
      M.negativeCyclicU.f (n - 2) =
        (x ≫ M.negativeCyclicιZero (n - 1)) ≫ M.negativeCyclic.d (n - 1) (n - 2) := by
    rw [Category.assoc, Category.assoc, Category.assoc, negativeCyclicιZero_d,
      Preadditive.comp_add, reassoc_of% hx, zero_comp, zero_add]
  rw [negativeCyclicHomologyB, reassoc_of% (M.negativeCyclicShortComplex_shortExact.δ_eq (n - 1)
    (n - 2) (by simp; omega) x hx _ hlift _ hd (n - 3) (by simp; omega)),
    ChainComplex.liftCycles_homologyπ_restrictionAddHomologyIso_hom _ _ _ _ _ (n - 1) _ (by simp)]
  congr 1
  simp [negativeCyclicιZero_XIsoOfEq_hom]

variable {M} {N : MixedComplex C}

/-- The connecting map `HH_{n - 1}(M) ⟶ HC⁻_n(M)` is natural in `M`. -/
@[reassoc]
theorem negativeCyclicHomologyB_naturality (f : M ⟶ N) (n : ℤ) :
    M.negativeCyclicHomologyB n ≫ HomologicalComplex.homologyMap (negativeCyclicMap f) n =
      HomologicalComplex.homologyMap f.hom (n - 1) ≫ N.negativeCyclicHomologyB n := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (ShortComplex.homMk (S₁ := M.negativeCyclicShortComplex) (S₂ := N.negativeCyclicShortComplex)
      (HomologicalComplex.restrictionMap (negativeCyclicMap f) _) (negativeCyclicMap f) f.hom
      (negativeCyclicU_naturality f)
      (fromNegativeCyclic_naturality f))
    M.negativeCyclicShortComplex_shortExact N.negativeCyclicShortComplex_shortExact (n - 1)
    (n - 2) (by simp; omega)
  rw [ShortComplex.homMk_τ₁, ShortComplex.homMk_τ₃] at h
  rw [negativeCyclicHomologyB, negativeCyclicHomologyB, Category.assoc,
    ← ChainComplex.homologyMap_restrictionMap_restrictionAddHomologyIso_hom,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) h

variable (M)

/-- If `HH_{n - 1}(M)` vanishes, then `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)` is a monomorphism. -/
lemma mono_negativeCyclicHomologyU {n : ℤ} (h : IsZero (M.complex.homology (n - 1))) :
    Mono (M.negativeCyclicHomologyU n) :=
  (M.exact_negativeCyclicHomologyB_negativeCyclicHomologyU n).mono_g (h.eq_of_src _ _)

/-- If `HH_{n - 2}(M)` vanishes, then `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)` is an epimorphism. -/
lemma epi_negativeCyclicHomologyU {n : ℤ} (h : IsZero (M.complex.homology (n - 2))) :
    Epi (M.negativeCyclicHomologyU n) :=
  (M.exact_negativeCyclicHomologyU_homologyMap_fromNegativeCyclic n).epi_f (h.eq_of_tgt _ _)

/-- If `HH_{n - 1}(M)` and `HH_{n - 2}(M)` vanish, then `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)` is an
isomorphism. -/
lemma isIso_negativeCyclicHomologyU {n : ℤ} (h₁ : IsZero (M.complex.homology (n - 1)))
    (h₂ : IsZero (M.complex.homology (n - 2))) : IsIso (M.negativeCyclicHomologyU n) :=
  have := M.mono_negativeCyclicHomologyU h₁
  have := M.epi_negativeCyclicHomologyU h₂
  isIso_of_mono_of_epi _

end Abelian

end MixedComplex

end TauCeti
