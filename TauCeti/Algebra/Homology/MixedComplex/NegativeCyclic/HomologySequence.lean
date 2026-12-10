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
* `TauCeti.MixedComplex.negativeCyclicShiftTwoMap`: the chain map `CC⁻(M)[-2] ⟶ CC⁻(N)[-2]`
  induced by a morphism of mixed complexes.
* `TauCeti.MixedComplex.negativeCyclicShiftTwoHomologyIso`:
  `H_{n - 2}(CC⁻(M)[-2]) ≅ HC⁻_n(M)`.
* `TauCeti.MixedComplex.negativeCyclicHomologyU`: the map `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)`.
* `TauCeti.MixedComplex.negativeCyclicHomologyB`: the connecting map
  `HH_{n - 1}(M) ⟶ HC⁻_n(M)`.

## Main results

* `TauCeti.MixedComplex.negativeCyclicShortComplex_shortExact`: the short complex is short exact.
* `TauCeti.MixedComplex.exact_negativeCyclicHomologyU_homologyMap_fromNegativeCyclic`,
  `TauCeti.MixedComplex.exact_homologyMap_fromNegativeCyclic_negativeCyclicHomologyB`,
  `TauCeti.MixedComplex.exact_negativeCyclicHomologyB_negativeCyclicHomologyU`: exactness of the
  sequence at `HC⁻_{n - 2}(M)`, at `HH_{n - 1}(M)` and at `HC⁻_n(M)`.
* `TauCeti.MixedComplex.liftCycles_homologyπ_negativeCyclicHomologyU`: `u` sends the class of a
  cycle `z` to the class of `u z`.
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

/-- The differential of `CC⁻(M)[-2]` from degree `n` to degree `m` is that of `CC⁻(M)` from
degree `n + 2` to degree `m + 2`. -/
lemma negativeCyclicShiftTwo_d (n m : ℤ) :
    M.negativeCyclicShiftTwo.d n m = M.negativeCyclic.d (n + 2) (m + 2) :=
  (rfl)

/-- Multiplication by `u`, the chain map `CC⁻(M)[-2] ⟶ CC⁻(M)` with zero `u ^ 0`-coefficient,
moving the coefficient of `u ^ i` to that of `u ^ (i + 1)`. -/
noncomputable def negativeCyclicU : M.negativeCyclicShiftTwo ⟶ M.negativeCyclic where
  f n := M.negativeCyclicLift n fun i ↦ match i with
    | 0 => 0
    | i + 1 => M.negativeCyclicπ (n + 2) i ≫ (M.complex.XIsoOfEq (by omega)).hom
  comm' n m _ := by
    refine M.negativeCyclic_hom_ext fun i ↦ ?_
    rcases i with _ | _ | i <;>
      simp only [negativeCyclicShiftTwo_d, Category.assoc, negativeCyclicLift_π,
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
  refine M.negativeCyclic_hom_ext fun i ↦ ?_
  rcases i with _ | i
  · -- the `u ^ 0`-coefficient of the boundary is `b B x = -B b x = 0`
    have h := M.d_B_add_B_d_of_eq (i := n - 1) (j := n - 2) (j' := n)
      (k := n - 1 + 2 * ((0 : ℕ) : ℤ)) (by omega) (by omega) (by omega)
    simp only [Category.assoc, negativeCyclic_d_π_zero, negativeCyclicιZero_π_zero_assoc,
      HomologicalComplex.XIsoOfEq_hom_comp_d, zero_comp]
    rw [eq_neg_of_add_eq_zero_right h, Preadditive.comp_neg, reassoc_of% hx, zero_comp, neg_zero]
  · -- the `u ^ 1`-coefficient is `B B x = 0`, and the higher ones vanish
    rcases i with _ | i <;> simp

/-- A morphism to `CC⁻(M)_{n - 2 + 2}` is a cycle of `CC⁻(M)[-2]` in degree `n - 2` exactly when
its transport to `CC⁻(M)_n` is a cycle of `CC⁻(M)` in degree `n`. -/
lemma comp_negativeCyclicShiftTwo_d_eq_zero_iff {n : ℤ} {A : C}
    (z : A ⟶ M.negativeCyclic.X (n - 2 + 2)) :
    z ≫ M.negativeCyclicShiftTwo.d (n - 2) (n - 3) = 0 ↔
      (z ≫ (M.negativeCyclic.XIsoOfEq (by omega : n - 2 + 2 = n)).hom) ≫
        M.negativeCyclic.d n (n - 1) = 0 := by
  rw [negativeCyclicShiftTwo_d, Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d,
    ← M.negativeCyclic.d_comp_XIsoOfEq_hom (show n - 3 + 2 = n - 1 by omega), ← Category.assoc]
  exact (Preadditive.IsIso.comp_right_eq_zero _ _).symm

/-- For a cycle `z` of `CC⁻(M)_n`, its image `u z` in `CC⁻(M)_{n - 2}` is a cycle. -/
lemma comp_negativeCyclicU_f_d_eq_zero {n : ℤ} {A : C} (z : A ⟶ M.negativeCyclic.X n)
    (hz : z ≫ M.negativeCyclic.d n (n - 1) = 0) :
    (z ≫ (M.negativeCyclic.XIsoOfEq (by omega : n = n - 2 + 2)).hom ≫
        M.negativeCyclicU.f (n - 2)) ≫ M.negativeCyclic.d (n - 2) (n - 3) = 0 := by
  have h : (z ≫ (M.negativeCyclic.XIsoOfEq (by omega : n = n - 2 + 2)).hom) ≫
      M.negativeCyclicShiftTwo.d (n - 2) (n - 3) = 0 :=
    (M.comp_negativeCyclicShiftTwo_d_eq_zero_iff _).2 (by simpa using hz)
  rw [Category.assoc, Category.assoc, M.negativeCyclicU.comm, ← Category.assoc,
    ← Category.assoc, h, zero_comp]

variable {M} {N P : MixedComplex C}

/-- The chain map `CC⁻(M)[-2] ⟶ CC⁻(N)[-2]` induced by a morphism of mixed complexes. -/
noncomputable def negativeCyclicShiftTwoMap (f : M ⟶ N) :
    M.negativeCyclicShiftTwo ⟶ N.negativeCyclicShiftTwo :=
  HomologicalComplex.restrictionMap (negativeCyclicMap f) _

@[simp]
lemma negativeCyclicShiftTwoMap_f (f : M ⟶ N) (n : ℤ) :
    (negativeCyclicShiftTwoMap f).f n = (negativeCyclicMap f).f (n + 2) :=
  (rfl)

/-- The identity of a mixed complex induces the identity of `CC⁻(M)[-2]`. -/
@[simp]
lemma negativeCyclicShiftTwoMap_id :
    negativeCyclicShiftTwoMap (𝟙 M) = 𝟙 M.negativeCyclicShiftTwo := by
  simp [negativeCyclicShiftTwoMap]

/-- `CC⁻(-)[-2]` takes composites of morphisms of mixed complexes to composites. -/
@[simp]
lemma negativeCyclicShiftTwoMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    negativeCyclicShiftTwoMap (f ≫ g) =
      negativeCyclicShiftTwoMap f ≫ negativeCyclicShiftTwoMap g := by
  simp [negativeCyclicShiftTwoMap]

/-- Multiplication by `u` is natural: `CC⁻(f)[-2] ≫ u_N = u_M ≫ CC⁻(f)`. -/
@[reassoc]
lemma negativeCyclicU_naturality (f : M ⟶ N) :
    negativeCyclicShiftTwoMap f ≫ N.negativeCyclicU = M.negativeCyclicU ≫ negativeCyclicMap f := by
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

end Preadditive

section Homology

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  [HasProductsOfShape ℕ C] (M : MixedComplex C)

/-- The homology of `CC⁻(M)[-2]` in degree `n - 2` is the negative cyclic homology
`HC⁻_n(M)`. -/
noncomputable def negativeCyclicShiftTwoHomologyIso (n : ℤ) :
    M.negativeCyclicShiftTwo.homology (n - 2) ≅ M.negativeCyclic.homology n :=
  M.negativeCyclic.restrictionHomologyIsoOfSurjective _ (fun n ↦ ⟨n - 2, by simp⟩) (n - 2) n
    (by simp)

/-- The map `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)` induced by multiplication by `u`. -/
noncomputable def negativeCyclicHomologyU (n : ℤ) :
    M.negativeCyclic.homology n ⟶ M.negativeCyclic.homology (n - 2) :=
  (M.negativeCyclicShiftTwoHomologyIso n).inv ≫
    HomologicalComplex.homologyMap M.negativeCyclicU (n - 2)

@[reassoc (attr := simp)]
lemma negativeCyclicHomologyU_homologyMap_fromNegativeCyclic (n : ℤ) :
    M.negativeCyclicHomologyU n ≫ HomologicalComplex.homologyMap M.fromNegativeCyclic (n - 2) =
      0 := by
  simp [negativeCyclicHomologyU, ← HomologicalComplex.homologyMap_comp]

/-- The identification `H_{n - 2}(CC⁻(M)[-2]) ≅ HC⁻_n(M)` sends the class of a cycle `z` of
`CC⁻(M)[-2]` in degree `n - 2` to the class of its transport to `CC⁻(M)_n`. -/
@[reassoc]
lemma liftCycles_homologyπ_negativeCyclicShiftTwoHomologyIso_hom {n : ℤ} {A : C}
    (z : A ⟶ M.negativeCyclic.X (n - 2 + 2))
    (hz : z ≫ M.negativeCyclicShiftTwo.d (n - 2) (n - 3) = 0) :
    M.negativeCyclicShiftTwo.liftCycles z (n - 3) (by simp; omega) hz ≫
        M.negativeCyclicShiftTwo.homologyπ (n - 2) ≫ (M.negativeCyclicShiftTwoHomologyIso n).hom =
      M.negativeCyclic.liftCycles (z ≫ (M.negativeCyclic.XIsoOfEq (by omega)).hom) (n - 1)
          (by simp) ((M.comp_negativeCyclicShiftTwo_d_eq_zero_iff z).1 hz) ≫
        M.negativeCyclic.homologyπ n := by
  refine (HomologicalComplex.liftCycles_homologyπ_restrictionHomologyIsoOfSurjective_hom
    (K := M.negativeCyclic) (ComplexShape.embeddingDown'Add 1 2) _ (n - 2) n _ z _ _ hz).trans ?_
  -- `restrictionXIso` is an `eqToIso`, which agrees with `XIsoOfEq` by definition
  congr 1

/-- The class in `HC⁻_n(M)` of a cycle `z` of `CC⁻(M)_n` corresponds to the class in
`H_{n - 2}(CC⁻(M)[-2])` of its transport to `CC⁻(M)_{n - 2 + 2}`. -/
@[reassoc]
lemma liftCycles_homologyπ_negativeCyclicShiftTwoHomologyIso_inv {n : ℤ} {A : C}
    (z : A ⟶ M.negativeCyclic.X n) (hz : z ≫ M.negativeCyclic.d n (n - 1) = 0) :
    M.negativeCyclic.liftCycles z (n - 1) (by simp) hz ≫ M.negativeCyclic.homologyπ n ≫
        (M.negativeCyclicShiftTwoHomologyIso n).inv =
      M.negativeCyclicShiftTwo.liftCycles
          (z ≫ (M.negativeCyclic.XIsoOfEq (by omega : n = n - 2 + 2)).hom) (n - 3)
          (by simp; omega) ((M.comp_negativeCyclicShiftTwo_d_eq_zero_iff _).2 (by simpa using hz)) ≫
        M.negativeCyclicShiftTwo.homologyπ (n - 2) := by
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc,
    liftCycles_homologyπ_negativeCyclicShiftTwoHomologyIso_hom]
  congr 1
  simp

/-- The map `u : HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)` sends the class of a cycle `z` of `CC⁻(M)_n` to the
class of `u z`. -/
theorem liftCycles_homologyπ_negativeCyclicHomologyU {n : ℤ} {A : C}
    (z : A ⟶ M.negativeCyclic.X n) (hz : z ≫ M.negativeCyclic.d n (n - 1) = 0) :
    M.negativeCyclic.liftCycles z (n - 1) (by simp) hz ≫ M.negativeCyclic.homologyπ n ≫
        M.negativeCyclicHomologyU n =
      M.negativeCyclic.liftCycles
          (z ≫ (M.negativeCyclic.XIsoOfEq (by omega : n = n - 2 + 2)).hom ≫
            M.negativeCyclicU.f (n - 2)) (n - 3) (by simp; omega)
          (M.comp_negativeCyclicU_f_d_eq_zero z hz) ≫
        M.negativeCyclic.homologyπ (n - 2) := by
  rw [negativeCyclicHomologyU, M.liftCycles_homologyπ_negativeCyclicShiftTwoHomologyIso_inv_assoc,
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  simp only [Category.assoc]

variable {M} {N : MixedComplex C}

/-- The identification `H_{n - 2}(CC⁻(M)[-2]) ≅ HC⁻_n(M)` is natural in `M`. -/
@[reassoc]
lemma homologyMap_negativeCyclicShiftTwoMap_negativeCyclicShiftTwoHomologyIso_hom (f : M ⟶ N)
    (n : ℤ) :
    HomologicalComplex.homologyMap (negativeCyclicShiftTwoMap f) (n - 2) ≫
        (N.negativeCyclicShiftTwoHomologyIso n).hom =
      (M.negativeCyclicShiftTwoHomologyIso n).hom ≫
        HomologicalComplex.homologyMap (negativeCyclicMap f) n :=
  HomologicalComplex.homologyMap_restrictionMap_restrictionHomologyIsoOfSurjective_hom _ _ _ _ _ _

/-- The map `u` on negative cyclic homology is natural in `M`. -/
@[reassoc]
theorem negativeCyclicHomologyU_naturality (f : M ⟶ N) (n : ℤ) :
    M.negativeCyclicHomologyU n ≫ HomologicalComplex.homologyMap (negativeCyclicMap f) (n - 2) =
      HomologicalComplex.homologyMap (negativeCyclicMap f) n ≫ N.negativeCyclicHomologyU n := by
  rw [negativeCyclicHomologyU, negativeCyclicHomologyU, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← negativeCyclicU_naturality,
    HomologicalComplex.homologyMap_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq,
    ← homologyMap_negativeCyclicShiftTwoMap_negativeCyclicShiftTwoHomologyIso_hom_assoc,
    Iso.hom_inv_id, Category.comp_id]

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
    (M.negativeCyclicShiftTwoHomologyIso n).hom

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
  exact ShortComplex.isoMk (M.negativeCyclicShiftTwoHomologyIso n) (Iso.refl _) (Iso.refl _)
    (by simp [negativeCyclicHomologyU]) (by simp)

/-- Exactness at `HH_{n - 1}(M)`: `HC⁻_{n - 1}(M) ⟶ HH_{n - 1}(M) ⟶ HC⁻_n(M)`. -/
lemma exact_homologyMap_fromNegativeCyclic_negativeCyclicHomologyB (n : ℤ) :
    (ShortComplex.mk _ _ (M.homologyMap_fromNegativeCyclic_negativeCyclicHomologyB n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (M.negativeCyclicShortComplex_shortExact.homology_exact₃ (n - 1) (n - 2) (by simp; omega))
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (M.negativeCyclicShiftTwoHomologyIso n)
    (by simp) (by simp [negativeCyclicHomologyB])

/-- Exactness at `HC⁻_n(M)`: `HH_{n - 1}(M) ⟶ HC⁻_n(M) ⟶ HC⁻_{n - 2}(M)`. -/
lemma exact_negativeCyclicHomologyB_negativeCyclicHomologyU (n : ℤ) :
    (ShortComplex.mk _ _ (M.negativeCyclicHomologyB_negativeCyclicHomologyU n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (M.negativeCyclicShortComplex_shortExact.homology_exact₁ (n - 1) (n - 2) (by simp; omega))
  exact ShortComplex.isoMk (Iso.refl _) (M.negativeCyclicShiftTwoHomologyIso n) (Iso.refl _)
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
    refine M.negativeCyclic_hom_ext fun i ↦ ?_
    rcases i with _ | _ | i
    · simp only [Category.assoc, negativeCyclicU_f_π_zero, comp_zero, negativeCyclic_d_π_zero,
        negativeCyclicιZero_π_zero_assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]
      rw [← M.complex.d_comp_XIsoOfEq_hom (show n - 2 = n - 2 + 2 * ((0 : ℕ) : ℤ) by simp),
        reassoc_of% hx, zero_comp]
    · simp [negativeCyclic_d_π_succ]
    · simp [negativeCyclic_d_π_succ]
  rw [negativeCyclicHomologyB, reassoc_of% (M.negativeCyclicShortComplex_shortExact.δ_eq (n - 1)
    (n - 2) (by simp; omega) x hx _ hlift _ hd (n - 3) (by simp; omega)),
    liftCycles_homologyπ_negativeCyclicShiftTwoHomologyIso_hom]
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
      (negativeCyclicShiftTwoMap f) (negativeCyclicMap f) f.hom (negativeCyclicU_naturality f)
      (fromNegativeCyclic_naturality f))
    M.negativeCyclicShortComplex_shortExact N.negativeCyclicShortComplex_shortExact (n - 1)
    (n - 2) (by simp; omega)
  rw [ShortComplex.homMk_τ₁, ShortComplex.homMk_τ₃] at h
  rw [negativeCyclicHomologyB, negativeCyclicHomologyB, Category.assoc,
    ← homologyMap_negativeCyclicShiftTwoMap_negativeCyclicShiftTwoHomologyIso_hom,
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
