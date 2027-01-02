/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.Embedding.Restriction.Surjective
public import TauCeti.Algebra.Homology.MixedComplex.Cyclic.Basic
public import TauCeti.Algebra.Homology.MixedComplex.HomologyB
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Connes' `SBI` exact sequence

For a mixed complex `(M, b, B)` the `u ^ 0`-column of the cyclic complex `CC(M)` is the
`b`-complex `(M, b)`, and removing it, which is multiplication by `u`, leaves the remaining columns
`⊕_{i ≥ 1} M_{n - 2 i} = CC(M)_{n - 2}`. This gives a short exact sequence of chain complexes
`0 ⟶ (M, b) ⟶ CC(M) ⟶ CC(M)[2] ⟶ 0`, split in each degree. Its long exact homology sequence is
Connes' `SBI` sequence
`⋯ ⟶ HH_n(M) ⟶ HC_n(M) ⟶ HC_{n - 2}(M) ⟶ HH_{n - 1}(M) ⟶ HC_{n - 1}(M) ⟶ ⋯`,
with `HH_n(M)` the `b`-homology. The first map `I` is induced by the inclusion of the
`u ^ 0`-column, the second `S` by multiplication by `u`, and the connecting map is induced by
Connes' operator: it sends the class of a cycle `z` of `CC(M)_{n - 2}` to the class of `B z_0`,
where `z_0` is the `u ^ 0`-component of `z`. All three maps are natural in `M`.

When `M` vanishes in negative degrees, so does `HC(M)`, and the sequence shows that `I` is an
isomorphism in degree `0` and an epimorphism in degree `1`.

## Main definitions

* `TauCeti.MixedComplex.cyclicShiftTwo`: the complex `CC(M)[2]`, with `CC(M)_{n - 2}` in
  degree `n`, the restriction of `CC(M)` along the renumbering `n ↦ n - 2`.
* `TauCeti.MixedComplex.cyclicS`: the chain map `CC(M) ⟶ CC(M)[2]`, multiplication by `u`.
* `TauCeti.MixedComplex.cyclicShortComplex`: the short complex `(M, b) ⟶ CC(M) ⟶ CC(M)[2]`.
* `TauCeti.MixedComplex.cyclicHomologyS`: the map `S : HC_n(M) ⟶ HC_{n - 2}(M)`.
* `TauCeti.MixedComplex.cyclicHomologyB`: the map `B : HC_{n - 2}(M) ⟶ HH_{n - 1}(M)`.

## Main results

* `TauCeti.MixedComplex.cyclicShortComplex_shortExact`: the short complex is short exact.
* `TauCeti.MixedComplex.exact_homologyMap_toCyclic_cyclicHomologyS`,
  `TauCeti.MixedComplex.exact_cyclicHomologyS_cyclicHomologyB`,
  `TauCeti.MixedComplex.exact_cyclicHomologyB_homologyMap_toCyclic`: exactness of the `SBI`
  sequence at `HC_n(M)`, at `HC_{n - 2}(M)` and at `HH_{n - 1}(M)`.
* `TauCeti.MixedComplex.liftCycles_homologyπ_cyclicHomologyS`,
  `TauCeti.MixedComplex.homologyπ_cyclicHomologyS`: `S` sends the class of a cycle `z` to the
  class of `u z`.
* `TauCeti.MixedComplex.liftCycles_homologyπ_cyclicHomologyB`: the connecting map sends the class
  of a cycle `z` to the class of `B z_0`, and
  `TauCeti.MixedComplex.liftCycles_homologyπ_homologyMap_toCyclic_cyclicHomologyB`: preceded by `I`,
  it sends the class of a `b`-cycle `z` to the class of `B z`.
* `TauCeti.MixedComplex.cyclicS_naturality`, `TauCeti.MixedComplex.cyclicHomologyS_naturality`,
  `TauCeti.MixedComplex.cyclicHomologyB_naturality`: naturality.
* `TauCeti.MixedComplex.isZero_cyclic_homology_of_neg`,
  `TauCeti.MixedComplex.isIso_homologyMap_toCyclic_zero`,
  `TauCeti.MixedComplex.epi_homologyMap_toCyclic_one`: when `M` vanishes in negative degrees, so
  does `HC(M)`, `I : HH_0(M) ⟶ HC_0(M)` is an isomorphism and `I : HH_1(M) ⟶ HC_1(M)` is an
  epimorphism.
* `TauCeti.MixedComplex.mono_cyclicHomologyS`, `TauCeti.MixedComplex.epi_cyclicHomologyS`,
  `TauCeti.MixedComplex.isIso_cyclicHomologyS`: `S` is a monomorphism, an epimorphism or an
  isomorphism when the adjacent Hochschild homology vanishes.
* `TauCeti.MixedComplex.homologyMap_toCyclic_cyclicHomologyB`: preceded by `I`, the connecting map
  is Connes' operator on homology.
* `TauCeti.MixedComplex.exact_homologyB_homologyMap_toCyclic`: where `I` is an epimorphism, Connes'
  operator on homology and `I` form an exact sequence.
* `TauCeti.MixedComplex.isIso_homologyMap_toCyclic_of_isZero`,
  `TauCeti.MixedComplex.isZero_cyclic_homology_of_isIso_homologyB`: if `M` vanishes in negative
  degrees and its homology vanishes in the degrees below `n`, then `I : HH_n(M) ⟶ HC_n(M)` is an
  isomorphism. If also the homology vanishes in the degrees above `n + 1` and
  `B : HH_n(M) ⟶ HH_{n + 1}(M)` is an isomorphism, then `HC(M)` is concentrated in degree `n`.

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

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproductsOfShape ℕ C]
  (M : MixedComplex C)

/-- The complex `CC(M)[2]`: its term in degree `n` is `CC(M)_{n - 2}`, with the differential of
`CC(M)`. It is the restriction of `CC(M)` along the renumbering `n ↦ n - 2` of chain complexes
indexed by `ℤ`, and the target of multiplication by `u`, which removes the `u ^ 0`-column. It is
an abbreviation, so that its terms and differentials unfold to those of `CC(M)`. -/
noncomputable abbrev cyclicShiftTwo : ChainComplex C ℤ :=
  M.cyclic.restriction (ComplexShape.embeddingDown'Add 1 (-2))

/-- Multiplication by `u` in degree `n`, the morphism `CC(M)_n ⟶ CC(M)_{n - 2}` killing the
`u ^ 0`-column and moving the column of `u ^ (-(i + 1))` to that of `u ^ (-i)`. -/
private noncomputable def cyclicSf (n : ℤ) : M.cyclic.X n ⟶ M.cyclic.X (n - 2) :=
  M.cyclicDesc n fun i ↦ match i with
    | 0 => 0
    | i + 1 => (M.complex.XIsoOfEq (by omega)).hom ≫ M.cyclicι (n - 2) i

@[reassoc]
private lemma cyclicι_cyclicSf_zero (n : ℤ) : M.cyclicι n 0 ≫ M.cyclicSf n = 0 :=
  M.cyclicι_cyclicDesc _ _ _

@[reassoc]
private lemma cyclicι_cyclicSf_succ (n : ℤ) (i : ℕ) :
    M.cyclicι n (i + 1) ≫ M.cyclicSf n =
      (M.complex.XIsoOfEq (by omega)).hom ≫ M.cyclicι (n - 2) i :=
  M.cyclicι_cyclicDesc _ _ _

private lemma cyclicSf_d (n m : ℤ) :
    M.cyclicSf n ≫ M.cyclic.d (n - 2) (m - 2) = M.cyclic.d n m ≫ M.cyclicSf m := by
  ext (_ | _ | i) <;>
    simp only [cyclicι_cyclicSf_zero, cyclicι_cyclicSf_succ, cyclicι_cyclicSf_zero_assoc,
      cyclicι_cyclicSf_succ_assoc, cyclicι_d_zero_assoc, cyclicι_d_succ_assoc,
      Preadditive.add_comp, Category.assoc] <;>
    simp

/-- Multiplication by `u`, the chain map `CC(M) ⟶ CC(M)[2]` killing the `u ^ 0`-column and
moving the column of `u ^ (-(i + 1))` to that of `u ^ (-i)`: the map `S` of Connes' `SBI`
sequence. -/
noncomputable def cyclicS : M.cyclic ⟶ M.cyclicShiftTwo where
  f n := M.cyclicSf n
  comm' n m _ := M.cyclicSf_d n m

/-- Multiplication by `u` vanishes on the `u ^ 0`-column. -/
@[reassoc (attr := simp)]
lemma cyclicι_cyclicS_f_zero (n : ℤ) : M.cyclicι n 0 ≫ M.cyclicS.f n = 0 :=
  M.cyclicι_cyclicSf_zero n

/-- Multiplication by `u` moves the column of `u ^ (-(i + 1))` to that of `u ^ (-i)`. -/
@[reassoc (attr := simp)]
lemma cyclicι_cyclicS_f_succ (n : ℤ) (i : ℕ) :
    M.cyclicι n (i + 1) ≫ M.cyclicS.f n =
      (M.complex.XIsoOfEq (by omega)).hom ≫ M.cyclicι (n - 2) i :=
  M.cyclicι_cyclicSf_succ n i

/-- Removing the `u ^ 0`-column after including it gives zero. -/
@[reassoc (attr := simp)]
lemma toCyclic_cyclicS : M.toCyclic ≫ M.cyclicS = 0 := by
  ext n : 1
  simp

/-- The short complex `(M, b) ⟶ CC(M) ⟶ CC(M)[2]` of chain complexes, given by the inclusion of
the `u ^ 0`-column and multiplication by `u`. -/
noncomputable abbrev cyclicShortComplex : ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk M.toCyclic M.cyclicS M.toCyclic_cyclicS

/-- The `u ^ 0`-component of the boundary of a chain `x` of `CC(M)` is `b x_0 + B x_1`, where `x_1`
is the `u ^ 0`-component of `u x`. -/
@[reassoc]
lemma cyclic_d_cyclicπZero (n m : ℤ) :
    M.cyclic.d n m ≫ M.cyclicπZero m =
      M.cyclicπZero n ≫ M.complex.d n m +
        M.cyclicS.f n ≫ M.cyclicπZero (n - 2) ≫ M.B (n - 2) m := by
  refine M.cyclic_hom_ext fun i ↦ ?_
  rcases i with _ | _ | i <;>
    simp [cyclicι_d_zero_assoc, cyclicι_d_succ_assoc]

/-- The inverse of multiplication by `u` in degree `n`, the inclusion `CC(M)_{n - 2} ⟶ CC(M)_n`
moving the column of `u ^ (-i)` to that of `u ^ (-(i + 1))`. -/
private noncomputable def cyclicShiftTwoι (n : ℤ) : M.cyclic.X (n - 2) ⟶ M.cyclic.X n :=
  M.cyclicDesc (n - 2) fun i ↦ (M.complex.XIsoOfEq (by omega)).hom ≫ M.cyclicι n (i + 1)

@[reassoc (attr := simp)]
private lemma cyclicι_cyclicShiftTwoι (n : ℤ) (i : ℕ) :
    M.cyclicι (n - 2) i ≫ M.cyclicShiftTwoι n =
      (M.complex.XIsoOfEq (by omega)).hom ≫ M.cyclicι n (i + 1) :=
  M.cyclicι_cyclicDesc _ _ _

@[reassoc]
private lemma cyclicShiftTwoι_cyclicSf (n : ℤ) : M.cyclicShiftTwoι n ≫ M.cyclicSf n = 𝟙 _ := by
  refine M.cyclic_hom_ext (n := n - 2) fun i ↦ ?_
  simp only [cyclicι_cyclicShiftTwoι_assoc, cyclicι_cyclicSf_succ]
  simp

@[reassoc (attr := simp)]
private lemma cyclicShiftTwoι_cyclicS_f (n : ℤ) : M.cyclicShiftTwoι n ≫ M.cyclicS.f n = 𝟙 _ :=
  M.cyclicShiftTwoι_cyclicSf n

/-- In each degree, the short complex `(M, b) ⟶ CC(M) ⟶ CC(M)[2]` is split by the projection onto
the `u ^ 0`-column and the inverse of multiplication by `u`. -/
private noncomputable def cyclicShortComplexSplitting (n : ℤ) :
    (ShortComplex.mk (M.toCyclic.f n) (M.cyclicSf n)
      (by rw [toCyclic_f, Category.assoc, cyclicι_cyclicSf_zero, comp_zero])).Splitting where
  r := M.cyclicπZero n
  s := M.cyclicShiftTwoι n
  f_r := M.toCyclic_f_cyclicπZero n
  s_g := M.cyclicShiftTwoι_cyclicSf n
  id := by
    refine M.cyclic_hom_ext (n := n) fun i ↦ ?_
    rcases i with _ | i <;>
      simp only [Preadditive.comp_add, cyclicι_cyclicπZero_zero_assoc,
        cyclicι_cyclicπZero_succ_assoc, cyclicι_cyclicSf_zero_assoc, cyclicι_cyclicSf_succ_assoc,
        cyclicι_cyclicShiftTwoι] <;>
      simp

/-- The inverse of multiplication by `u` commutes with the differentials up to `B` applied to the
`u ^ 0`-component: `d ∘ u⁻¹ = u⁻¹ ∘ d + I ∘ B ∘ π₀`. -/
@[reassoc]
private lemma cyclicShiftTwoι_d (n m : ℤ) :
    M.cyclicShiftTwoι n ≫ M.cyclic.d n m =
      M.cyclic.d (n - 2) (m - 2) ≫ M.cyclicShiftTwoι m +
        M.cyclicπZero (n - 2) ≫ M.B (n - 2) m ≫ M.toCyclic.f m := by
  ext (_ | i) <;>
    simp only [cyclicι_cyclicShiftTwoι_assoc, cyclicι_d_zero_assoc, cyclicι_d_succ_assoc,
      Preadditive.comp_add, Preadditive.add_comp, Category.assoc, cyclicι_cyclicShiftTwoι,
      cyclicι_cyclicπZero_zero_assoc, cyclicι_cyclicπZero_succ_assoc] <;>
    simp

/-- The inverse of multiplication by `u` lifts a cycle `z` of `CC(M)_{n - 2}` to a chain of
`CC(M)_n` whose boundary is `B z_0` in the `u ^ 0`-column. -/
private lemma comp_cyclicShiftTwoι_d {n : ℤ} {A : C} (z : A ⟶ M.cyclic.X (n - 2))
    (hz : z ≫ M.cyclic.d (n - 2) (n - 3) = 0) :
    z ≫ M.cyclicShiftTwoι n ≫ M.cyclic.d n (n - 1) =
      (z ≫ M.cyclicπZero (n - 2) ≫ M.B (n - 2) (n - 1)) ≫ M.toCyclic.f (n - 1) := by
  have hz' : z ≫ M.cyclic.d (n - 2) (n - 1 - 2) = 0 := by
    rwa [show n - 1 - 2 = n - 3 by omega]
  rw [M.cyclicShiftTwoι_d, Preadditive.comp_add, reassoc_of% hz', zero_comp, zero_add]
  simp only [Category.assoc]

/-- For a cycle `z` of `CC(M)_{n - 2}`, the image `B z_0` of its `u ^ 0`-component is a
`b`-cycle. -/
lemma comp_cyclicπZero_B_d_eq_zero {n : ℤ} {A : C} (z : A ⟶ M.cyclic.X (n - 2))
    (hz : z ≫ M.cyclic.d (n - 2) (n - 3) = 0) :
    (z ≫ M.cyclicπZero (n - 2) ≫ M.B (n - 2) (n - 1)) ≫ M.complex.d (n - 1) (n - 2) = 0 := by
  have h := congrArg (· ≫ M.cyclic.d (n - 1) (n - 2)) (M.comp_cyclicShiftTwoι_d z hz)
  simp only [Category.assoc, HomologicalComplex.d_comp_d, comp_zero] at h
  rw [← cancel_mono (M.toCyclic.f (n - 2)), Category.assoc, ← M.toCyclic.comm, zero_comp]
  simpa only [Category.assoc] using h.symm

/-- For a chain map `φ` into `CC(M)[2]`, the transport of `φ_n` along `n + -2 = n - 2` is `φ_n`. -/
private lemma f_comp_XIsoOfEq_hom {K : ChainComplex C ℤ} (φ : K ⟶ M.cyclicShiftTwo) (n : ℤ) :
    φ.f n ≫ (M.cyclic.XIsoOfEq (sub_eq_add_neg n 2).symm).hom = φ.f n :=
  -- the transport along `n + -2 = n - 2` is the identity by definition
  Category.comp_id _

/-- A chain map into `CC(M)[2]` sends a cycle in degree `n` to a cycle of `CC(M)_{n - 2}`. -/
lemma comp_f_cyclicShiftTwo_d_eq_zero {K : ChainComplex C ℤ} (φ : K ⟶ M.cyclicShiftTwo) {n : ℤ}
    {A : C} (z : A ⟶ K.X n) (hz : z ≫ K.d n (n - 1) = 0) :
    (z ≫ φ.f n) ≫ M.cyclic.d (n - 2) (n - 3) = 0 := by
  have h := ChainComplex.comp_f_XIsoOfEq_hom_d_eq_zero φ (sub_eq_add_neg n 2).symm
    (by omega : n - 1 + -2 = n - 3) z hz
  rwa [f_comp_XIsoOfEq_hom] at h

/-- For a cycle `z` of `CC(M)_n`, its image under multiplication by `u` is a cycle of
`CC(M)_{n - 2}`. -/
lemma comp_cyclicS_f_d_eq_zero {n : ℤ} {A : C} (z : A ⟶ M.cyclic.X n)
    (hz : z ≫ M.cyclic.d n (n - 1) = 0) :
    (z ≫ M.cyclicS.f n) ≫ M.cyclic.d (n - 2) (n - 3) = 0 :=
  M.comp_f_cyclicShiftTwo_d_eq_zero M.cyclicS z hz

variable {M} {N P : MixedComplex C}

/-- Multiplication by `u` is natural: `CC(f) ≫ S_N = S_M ≫ CC(f)[2]`, where `CC(f)[2]` is the
restriction of `CC(f)`. -/
@[reassoc]
lemma cyclicS_naturality (f : M ⟶ N) :
    cyclicMap f ≫ N.cyclicS = M.cyclicS ≫ HomologicalComplex.restrictionMap (cyclicMap f) _ := by
  ext n : 1
  refine M.cyclic_hom_ext fun i ↦ ?_
  rcases i with _ | i
  · simp [cyclicι_cyclicMap_f_assoc]
  · simp only [HomologicalComplex.comp_f, HomologicalComplex.restrictionMap_f,
      cyclicι_cyclicMap_f_assoc, cyclicι_cyclicS_f_succ, cyclicι_cyclicS_f_succ_assoc,
      HomologicalComplex.XIsoOfEq_hom_naturality_assoc, Iso.cancel_iso_hom_left]
    -- the restriction of `CC(f)` in degree `n` is `CC(f)` in degree `n + -2`, that is `n - 2`
    exact (cyclicι_cyclicMap_f f (n - 2) i).symm

end Preadditive

section Homology

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  [HasCoproductsOfShape ℕ C] (M : MixedComplex C)

/-- The map from the homology of `K` in degree `n` to `HC_{n - 2}(M)` induced by a chain map `φ`
from `K` to `CC(M)[2]` sends the class of a cycle to the class of its image under `φ`. -/
@[reassoc]
lemma liftCycles_homologyπ_homologyMap_cyclicShiftTwo {K : ChainComplex C ℤ}
    (φ : K ⟶ M.cyclicShiftTwo) {n : ℤ} {A : C} (z : A ⟶ K.X n) (hz : z ≫ K.d n (n - 1) = 0) :
    K.liftCycles z (n - 1) (by simp) hz ≫ K.homologyπ n ≫ HomologicalComplex.homologyMap φ n ≫
        (M.cyclic.restrictionAddHomologyIso (-2) n (n - 2) (sub_eq_add_neg n 2).symm).hom =
      M.cyclic.liftCycles (z ≫ φ.f n) (n - 3) (by simp; omega)
          (M.comp_f_cyclicShiftTwo_d_eq_zero φ z hz) ≫ M.cyclic.homologyπ (n - 2) := by
  rw [ChainComplex.liftCycles_homologyπ_homologyMap_restrictionAddHomologyIso_hom φ _ z (n - 1)
    (n - 3) (by simp) (by simp; omega) hz]
  simp only [f_comp_XIsoOfEq_hom]

/-- The map `S : HC_n(M) ⟶ HC_{n - 2}(M)` of Connes' `SBI` sequence, induced by multiplication
by `u`, through the identification of the homology of `CC(M)[2]` in degree `n` with
`HC_{n - 2}(M)`. -/
noncomputable def cyclicHomologyS (n : ℤ) : M.cyclic.homology n ⟶ M.cyclic.homology (n - 2) :=
  HomologicalComplex.homologyMap M.cyclicS n ≫
    (M.cyclic.restrictionAddHomologyIso (-2) n (n - 2) (sub_eq_add_neg n 2).symm).hom

@[reassoc (attr := simp)]
lemma homologyMap_toCyclic_cyclicHomologyS (n : ℤ) :
    HomologicalComplex.homologyMap M.toCyclic n ≫ M.cyclicHomologyS n = 0 := by
  simp [cyclicHomologyS, ← HomologicalComplex.homologyMap_comp_assoc]

/-- The map `S : HC_n(M) ⟶ HC_{n - 2}(M)` of Connes' `SBI` sequence sends the class of a cycle
`z` of `CC(M)_n` to the class of `u z`. -/
@[reassoc]
theorem liftCycles_homologyπ_cyclicHomologyS {n : ℤ} {A : C} (z : A ⟶ M.cyclic.X n)
    (hz : z ≫ M.cyclic.d n (n - 1) = 0) :
    M.cyclic.liftCycles z (n - 1) (by simp) hz ≫ M.cyclic.homologyπ n ≫ M.cyclicHomologyS n =
      M.cyclic.liftCycles (z ≫ M.cyclicS.f n) (n - 3) (by simp; omega)
          (M.comp_cyclicS_f_d_eq_zero z hz) ≫
        M.cyclic.homologyπ (n - 2) := by
  rw [cyclicHomologyS, liftCycles_homologyπ_homologyMap_cyclicShiftTwo]

/-- A form of `liftCycles_homologyπ_cyclicHomologyS` with a chosen representative `z'` of `u z`. -/
theorem liftCycles_homologyπ_cyclicHomologyS_of_eq {n : ℤ} {A : C} {z : A ⟶ M.cyclic.X n}
    {z' : A ⟶ M.cyclic.X (n - 2)} (hz : z ≫ M.cyclic.d n (n - 1) = 0)
    (hz' : z' ≫ M.cyclic.d (n - 2) (n - 2 - 1) = 0) (h : z ≫ M.cyclicS.f n = z') :
    M.cyclic.liftCycles z (n - 1) (by simp) hz ≫ M.cyclic.homologyπ n ≫ M.cyclicHomologyS n =
      M.cyclic.liftCycles z' (n - 2 - 1) (by simp) hz' ≫ M.cyclic.homologyπ (n - 2) := by
  subst h
  rw [liftCycles_homologyπ_cyclicHomologyS]
  refine congrArg (· ≫ _) ((cancel_mono (M.cyclic.iCycles (n - 2))).1 ?_)
  rw [HomologicalComplex.liftCycles_i]
  exact HomologicalComplex.liftCycles_i ..

/-- The map `S : HC_n(M) ⟶ HC_{n - 2}(M)` of Connes' `SBI` sequence, on the class of the universal
cycle of `CC(M)_n`: it is the class of its image under multiplication by `u`. -/
@[reassoc]
theorem homologyπ_cyclicHomologyS (n : ℤ) :
    M.cyclic.homologyπ n ≫ M.cyclicHomologyS n =
      M.cyclic.liftCycles (M.cyclic.iCycles n ≫ M.cyclicS.f n) (n - 3) (by simp; omega)
          (M.comp_cyclicS_f_d_eq_zero _ (by simp)) ≫
        M.cyclic.homologyπ (n - 2) := by
  have := M.liftCycles_homologyπ_cyclicHomologyS (M.cyclic.iCycles n) (by simp)
  rwa [HomologicalComplex.liftCycles_iCycles, Category.id_comp] at this

/-- If `M` vanishes in negative degrees, so does `HC(M)`. -/
lemma isZero_cyclic_homology_of_neg (hM : ∀ n < 0, IsZero (M.complex.X n)) {n : ℤ}
    (hn : n < 0) : IsZero (M.cyclic.homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ (M.cyclic.sc n) (M.isZero_cyclic_X_of_neg hM hn)

variable {M} {N : MixedComplex C}

/-- The map `S` of Connes' `SBI` sequence is natural in `M`. -/
@[reassoc]
theorem cyclicHomologyS_naturality (f : M ⟶ N) (n : ℤ) :
    M.cyclicHomologyS n ≫ HomologicalComplex.homologyMap (cyclicMap f) (n - 2) =
      HomologicalComplex.homologyMap (cyclicMap f) n ≫ N.cyclicHomologyS n := by
  rw [cyclicHomologyS, cyclicHomologyS, Category.assoc,
    ← ChainComplex.homologyMap_restrictionMap_restrictionAddHomologyIso_hom,
    ← HomologicalComplex.homologyMap_comp_assoc, ← HomologicalComplex.homologyMap_comp_assoc,
    cyclicS_naturality]

end Homology

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproductsOfShape ℕ C]
  (M : MixedComplex C)

/-- The short complex `0 ⟶ (M, b) ⟶ CC(M) ⟶ CC(M)[2] ⟶ 0` is short exact: the inclusion of the
`u ^ 0`-column is a kernel of multiplication by `u`, which is surjective. -/
lemma cyclicShortComplex_shortExact : M.cyclicShortComplex.ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (M.cyclicShortComplexSplitting n).shortExact

/-- The map `B : HC_{n - 2}(M) ⟶ HH_{n - 1}(M)` of Connes' `SBI` sequence: the connecting map
of the short exact sequence `0 ⟶ (M, b) ⟶ CC(M) ⟶ CC(M)[2] ⟶ 0`. By
`TauCeti.MixedComplex.liftCycles_homologyπ_cyclicHomologyB` it sends the class of a cycle `z` to
the class of `B z_0`. -/
noncomputable def cyclicHomologyB (n : ℤ) :
    M.cyclic.homology (n - 2) ⟶ M.complex.homology (n - 1) :=
  (M.cyclic.restrictionAddHomologyIso (-2) n (n - 2) (sub_eq_add_neg n 2).symm).inv ≫
    M.cyclicShortComplex_shortExact.δ n (n - 1) (by simp)

@[reassoc (attr := simp)]
lemma cyclicHomologyS_cyclicHomologyB (n : ℤ) :
    M.cyclicHomologyS n ≫ M.cyclicHomologyB n = 0 := by
  rw [cyclicHomologyS, cyclicHomologyB, Category.assoc, Iso.hom_inv_id_assoc]
  exact M.cyclicShortComplex_shortExact.comp_δ n (n - 1) (by simp)

@[reassoc (attr := simp)]
lemma cyclicHomologyB_homologyMap_toCyclic (n : ℤ) :
    M.cyclicHomologyB n ≫ HomologicalComplex.homologyMap M.toCyclic (n - 1) = 0 := by
  rw [cyclicHomologyB, Category.assoc, M.cyclicShortComplex_shortExact.δ_comp, comp_zero]

/-- Exactness of Connes' `SBI` sequence at `HC_n(M)`: `HH_n(M) ⟶ HC_n(M) ⟶ HC_{n - 2}(M)`. -/
lemma exact_homologyMap_toCyclic_cyclicHomologyS (n : ℤ) :
    (ShortComplex.mk _ _ (M.homologyMap_toCyclic_cyclicHomologyS n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (M.cyclicShortComplex_shortExact.homology_exact₂ n)
  exact (ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (M.cyclic.restrictionAddHomologyIso (-2) n (n - 2) (sub_eq_add_neg n 2).symm) (by simp)
      (by simp [cyclicHomologyS]))

/-- Exactness of Connes' `SBI` sequence at `HC_{n - 2}(M)`:
`HC_n(M) ⟶ HC_{n - 2}(M) ⟶ HH_{n - 1}(M)`. -/
lemma exact_cyclicHomologyS_cyclicHomologyB (n : ℤ) :
    (ShortComplex.mk _ _ (M.cyclicHomologyS_cyclicHomologyB n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (M.cyclicShortComplex_shortExact.homology_exact₃ n (n - 1) (by simp))
  exact (ShortComplex.isoMk (Iso.refl _)
      (M.cyclic.restrictionAddHomologyIso (-2) n (n - 2) (sub_eq_add_neg n 2).symm) (Iso.refl _)
      (by simp [cyclicHomologyS]) (by simp [cyclicHomologyB]))

/-- Exactness of Connes' `SBI` sequence at `HH_{n - 1}(M)`:
`HC_{n - 2}(M) ⟶ HH_{n - 1}(M) ⟶ HC_{n - 1}(M)`. -/
lemma exact_cyclicHomologyB_homologyMap_toCyclic (n : ℤ) :
    (ShortComplex.mk _ _ (M.cyclicHomologyB_homologyMap_toCyclic n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (M.cyclicShortComplex_shortExact.homology_exact₁ n (n - 1) (by simp))
  exact (ShortComplex.isoMk
      (M.cyclic.restrictionAddHomologyIso (-2) n (n - 2) (sub_eq_add_neg n 2).symm) (Iso.refl _)
      (Iso.refl _)
      (by simp [cyclicHomologyB]) (by simp))

/-- The connecting map `B : HC_{n - 2}(M) ⟶ HH_{n - 1}(M)` of Connes' `SBI` sequence is induced by
Connes' operator: it sends the class of a cycle `z` of `CC(M)_{n - 2}` to the class of `B z_0`,
where `z_0` is the `u ^ 0`-component of `z`. -/
theorem liftCycles_homologyπ_cyclicHomologyB {n : ℤ} {A : C} (z : A ⟶ M.cyclic.X (n - 2))
    (hz : z ≫ M.cyclic.d (n - 2) (n - 3) = 0) :
    M.cyclic.liftCycles z (n - 3) (by simp; omega) hz ≫ M.cyclic.homologyπ (n - 2) ≫
        M.cyclicHomologyB n =
      M.complex.liftCycles (z ≫ M.cyclicπZero (n - 2) ≫ M.B (n - 2) (n - 1)) (n - 2)
          (by simp; omega) (M.comp_cyclicπZero_B_d_eq_zero z hz) ≫
        M.complex.homologyπ (n - 1) := by
  -- `u⁻¹ z` lifts `z` along multiplication by `u`, and its boundary is `B z_0` in the
  -- `u ^ 0`-column
  have hlift : (z ≫ M.cyclicShiftTwoι n) ≫ M.cyclicS.f n = z := by
    simp
  have hd : (z ≫ M.cyclicπZero (n - 2) ≫ M.B (n - 2) (n - 1)) ≫ M.toCyclic.f (n - 1) =
      (z ≫ M.cyclicShiftTwoι n) ≫ M.cyclic.d n (n - 1) := by
    simpa only [Category.assoc] using (M.comp_cyclicShiftTwoι_d z hz).symm
  rw [cyclicHomologyB, ChainComplex.liftCycles_homologyπ_restrictionAddHomologyIso_inv_assoc
    _ _ _ z (n - 1) (n - 3) (by simp) (by simp; omega) hz]
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  exact M.cyclicShortComplex_shortExact.δ_eq n (n - 1) (by simp) z _ _ hlift _ hd (n - 2)
    (by simp; omega)

/-- The composite `HH_{n - 2}(M) ⟶ HC_{n - 2}(M) ⟶ HH_{n - 1}(M)` of `I` with the connecting map
of Connes' `SBI` sequence is the map induced by `B`: it sends the class of a `b`-cycle `z` to the
class of `B z`. -/
theorem liftCycles_homologyπ_homologyMap_toCyclic_cyclicHomologyB {n : ℤ} {A : C}
    (z : A ⟶ M.complex.X (n - 2)) (hz : z ≫ M.complex.d (n - 2) (n - 3) = 0) :
    M.complex.liftCycles z (n - 3) (by simp; omega) hz ≫ M.complex.homologyπ (n - 2) ≫
        HomologicalComplex.homologyMap M.toCyclic (n - 2) ≫ M.cyclicHomologyB n =
      M.complex.liftCycles (z ≫ M.B (n - 2) (n - 1)) (n - 2) (by simp; omega)
          (by
            have h := M.d_B_add_B_d_of_eq (i := n - 2) (j := n - 3) (j' := n - 1) (k := n - 2)
              (by omega) (by omega) rfl
            simpa [reassoc_of% hz] using z ≫= h) ≫
        M.complex.homologyπ (n - 1) := by
  have hz' : (z ≫ M.toCyclic.f (n - 2)) ≫ M.cyclic.d (n - 2) (n - 3) = 0 := by
    rw [Category.assoc, M.toCyclic.comm, reassoc_of% hz, zero_comp]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    M.liftCycles_homologyπ_cyclicHomologyB _ hz']
  congr 2
  simp

/-- The composite `HH_{n - 2}(M) ⟶ HC_{n - 2}(M) ⟶ HH_{n - 1}(M)` of `I` with the connecting map
of Connes' `SBI` sequence is Connes' operator on homology. -/
@[reassoc]
theorem homologyMap_toCyclic_cyclicHomologyB (n : ℤ) :
    HomologicalComplex.homologyMap M.toCyclic (n - 2) ≫ M.cyclicHomologyB n =
      M.homologyB (n - 2) (n - 1) := by
  rw [← cancel_epi (M.complex.homologyπ (n - 2)), homologyπ_homologyB]
  have h := M.liftCycles_homologyπ_homologyMap_toCyclic_cyclicHomologyB
    (M.complex.iCycles (n - 2)) (by simp)
  rw [HomologicalComplex.liftCycles_iCycles, Category.id_comp] at h
  rw [h]
  congr 1
  simp [← cancel_mono (M.complex.iCycles (n - 1))]

/-- The composite `HH_i(M) ⟶ HH_j(M) ⟶ HC_j(M)` of Connes' operator on homology with `I` is
zero. -/
@[reassoc (attr := simp)]
lemma homologyB_homologyMap_toCyclic (i j : ℤ) :
    M.homologyB i j ≫ HomologicalComplex.homologyMap M.toCyclic j = 0 := by
  by_cases h : i + 1 = j
  · obtain ⟨n, rfl, rfl⟩ : ∃ n, i = n - 2 ∧ j = n - 1 := ⟨i + 2, by omega, by omega⟩
    rw [← homologyMap_toCyclic_cyclicHomologyB, Category.assoc,
      cyclicHomologyB_homologyMap_toCyclic, comp_zero]
  · rw [M.shape_homologyB i j h, zero_comp]

/-- Connes' operator on homology factors through `I`, so it vanishes on the classes annihilated by
`I`. -/
lemma comp_homologyB_eq_zero {A : C} {i : ℤ} (x : A ⟶ M.complex.homology i)
    (hx : x ≫ HomologicalComplex.homologyMap M.toCyclic i = 0) (j : ℤ) :
    x ≫ M.homologyB i j = 0 := by
  by_cases h : i + 1 = j
  · obtain ⟨n, rfl, rfl⟩ : ∃ n, i = n - 2 ∧ j = n - 1 := ⟨i + 2, by omega, by omega⟩
    rw [← homologyMap_toCyclic_cyclicHomologyB, reassoc_of% hx, zero_comp]
  · rw [M.shape_homologyB i j h, comp_zero]

/-- If `I : HH_i(M) ⟶ HC_i(M)` is an epimorphism, then the sequence
`HH_i(M) ⟶ HH_{i + 1}(M) ⟶ HC_{i + 1}(M)` of Connes' operator on homology and `I` is exact. -/
lemma exact_homologyB_homologyMap_toCyclic {i j : ℤ} (h : i + 1 = j)
    [hI : Epi (HomologicalComplex.homologyMap M.toCyclic i)] :
    (ShortComplex.mk _ _ (M.homologyB_homologyMap_toCyclic i j)).Exact := by
  obtain ⟨n, rfl, rfl⟩ : ∃ n, i = n - 2 ∧ j = n - 1 := ⟨i + 2, by omega, by omega⟩
  let φ : ShortComplex.mk _ _ (M.homologyB_homologyMap_toCyclic (n - 2) (n - 1)) ⟶
      ShortComplex.mk _ _ (M.cyclicHomologyB_homologyMap_toCyclic n) :=
    { τ₁ := HomologicalComplex.homologyMap M.toCyclic (n - 2)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [homologyMap_toCyclic_cyclicHomologyB] }
  have : Epi φ.τ₁ := hI
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (M.exact_cyclicHomologyB_homologyMap_toCyclic n)

variable {M} {N : MixedComplex C}

/-- The map `B` of Connes' `SBI` sequence is natural in `M`. -/
@[reassoc]
theorem cyclicHomologyB_naturality (f : M ⟶ N) (n : ℤ) :
    M.cyclicHomologyB n ≫ HomologicalComplex.homologyMap f.hom (n - 1) =
      HomologicalComplex.homologyMap (cyclicMap f) (n - 2) ≫ N.cyclicHomologyB n := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (ShortComplex.homMk (S₁ := M.cyclicShortComplex) (S₂ := N.cyclicShortComplex) f.hom
      (cyclicMap f) (HomologicalComplex.restrictionMap (cyclicMap f) _) (toCyclic_naturality f)
      (cyclicS_naturality f))
    M.cyclicShortComplex_shortExact N.cyclicShortComplex_shortExact n (n - 1) (by simp)
  rw [ShortComplex.homMk_τ₁, ShortComplex.homMk_τ₃] at h
  rw [cyclicHomologyB, cyclicHomologyB, Category.assoc, h,
    ChainComplex.homologyMap_restrictionAddHomologyIso_inv_assoc]

variable (M)

/-- If `HC_{n - 2}(M)` vanishes, then `I : HH_n(M) ⟶ HC_n(M)` is an epimorphism. -/
lemma epi_homologyMap_toCyclic {n : ℤ} (h : IsZero (M.cyclic.homology (n - 2))) :
    Epi (HomologicalComplex.homologyMap M.toCyclic n) :=
  (M.exact_homologyMap_toCyclic_cyclicHomologyS n).epi_f (h.eq_of_tgt _ _)

/-- If `HC_{n - 1}(M)` and `HC_{n - 2}(M)` vanish, then `I : HH_n(M) ⟶ HC_n(M)` is an
isomorphism. -/
lemma isIso_homologyMap_toCyclic {n : ℤ} (h₁ : IsZero (M.cyclic.homology (n - 1)))
    (h₂ : IsZero (M.cyclic.homology (n - 2))) :
    IsIso (HomologicalComplex.homologyMap M.toCyclic n) := by
  have := M.epi_homologyMap_toCyclic h₂
  obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
  have : Mono (HomologicalComplex.homologyMap M.toCyclic (m - 1)) :=
    (M.exact_cyclicHomologyB_homologyMap_toCyclic m).mono_g
      ((show m - 1 - 1 = m - 2 by omega) ▸ h₁ |>.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- If `M` vanishes in negative degrees, then `I : HH_0(M) ⟶ HC_0(M)` is an isomorphism. -/
lemma isIso_homologyMap_toCyclic_zero (hM : ∀ n < 0, IsZero (M.complex.X n)) :
    IsIso (HomologicalComplex.homologyMap M.toCyclic 0) :=
  M.isIso_homologyMap_toCyclic (M.isZero_cyclic_homology_of_neg hM (by omega))
    (M.isZero_cyclic_homology_of_neg hM (by omega))

/-- If `M` vanishes in negative degrees, then `I : HH_1(M) ⟶ HC_1(M)` is an epimorphism. -/
lemma epi_homologyMap_toCyclic_one (hM : ∀ n < 0, IsZero (M.complex.X n)) :
    Epi (HomologicalComplex.homologyMap M.toCyclic 1) :=
  M.epi_homologyMap_toCyclic (M.isZero_cyclic_homology_of_neg hM (by omega))

/-- If `HH_n(M)` vanishes, then `S : HC_n(M) ⟶ HC_{n - 2}(M)` is a monomorphism. -/
lemma mono_cyclicHomologyS {n : ℤ} (h : IsZero (M.complex.homology n)) :
    Mono (M.cyclicHomologyS n) :=
  (M.exact_homologyMap_toCyclic_cyclicHomologyS n).mono_g (h.eq_of_src _ _)

/-- If `HH_{n - 1}(M)` vanishes, then `S : HC_n(M) ⟶ HC_{n - 2}(M)` is an epimorphism. -/
lemma epi_cyclicHomologyS {n : ℤ} (h : IsZero (M.complex.homology (n - 1))) :
    Epi (M.cyclicHomologyS n) :=
  (M.exact_cyclicHomologyS_cyclicHomologyB n).epi_f (h.eq_of_tgt _ _)

/-- If `HH_n(M)` and `HH_{n - 1}(M)` vanish, then `S : HC_n(M) ⟶ HC_{n - 2}(M)` is an
isomorphism. -/
lemma isIso_cyclicHomologyS {n : ℤ} (h₁ : IsZero (M.complex.homology n))
    (h₂ : IsZero (M.complex.homology (n - 1))) : IsIso (M.cyclicHomologyS n) :=
  have := M.mono_cyclicHomologyS h₁
  have := M.epi_cyclicHomologyS h₂
  isIso_of_mono_of_epi _

variable {M}

/-- If `M` vanishes in negative degrees and `HH_i(M)` vanishes for all `i ≤ n`, then `HC_i(M)`
vanishes for all `i ≤ n`. -/
lemma isZero_cyclic_homology_of_le (hM : ∀ i < 0, IsZero (M.complex.X i)) {n : ℤ}
    (h : ∀ i ≤ n, IsZero (M.complex.homology i)) {i : ℤ} (hi : i ≤ n) :
    IsZero (M.cyclic.homology i) := by
  obtain hi₀ | _ := lt_or_ge i 0
  · exact M.isZero_cyclic_homology_of_neg hM hi₀
  · have := M.mono_cyclicHomologyS (h i hi)
    exact (isZero_cyclic_homology_of_le hM h (i := i - 2) (by omega)).of_mono
      (M.cyclicHomologyS i)
termination_by (i + 2).toNat
decreasing_by omega

/-- If `M` vanishes in negative degrees and `HH_i(M)` vanishes for all `i < n`, then
`I : HH_n(M) ⟶ HC_n(M)` is an isomorphism. -/
lemma isIso_homologyMap_toCyclic_of_isZero (hM : ∀ i < 0, IsZero (M.complex.X i)) {n : ℤ}
    (h : ∀ i < n, IsZero (M.complex.homology i)) :
    IsIso (HomologicalComplex.homologyMap M.toCyclic n) :=
  have h' (i : ℤ) (hi : i ≤ n - 1) := h i (by omega)
  M.isIso_homologyMap_toCyclic (isZero_cyclic_homology_of_le hM h' le_rfl)
    (isZero_cyclic_homology_of_le hM h' (by omega))

section TwoDegrees

variable (hM : ∀ i < 0, IsZero (M.complex.X i)) {n : ℤ}
  (h : ∀ i, i ≠ n → i ≠ n + 1 → IsZero (M.complex.homology i))

include hM h

/-- Let `M` vanish in negative degrees, with homology concentrated in the degrees `n` and `n + 1`.
If Connes' operator `HH_n(M) ⟶ HH_{n + 1}(M)` is an isomorphism, then `HC_i(M)` vanishes for all
`i ≠ n`. -/
theorem isZero_cyclic_homology_of_isIso_homologyB (hB : IsIso (M.homologyB n (n + 1))) {i : ℤ}
    (hi : i ≠ n) : IsZero (M.cyclic.homology i) := by
  have hlt (i : ℤ) (hi : i < n) : IsZero (M.cyclic.homology i) :=
    isZero_cyclic_homology_of_le hM (n := n - 1) (fun i _ ↦ h i (by omega) (by omega)) (by omega)
  have hI := isIso_homologyMap_toCyclic_of_isZero hM (n := n) fun i _ ↦
    h i (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = n + 2 := ⟨_, rfl⟩
  obtain rfl : n = m - 2 := by omega
  have : IsIso (M.cyclicHomologyB m) := by
    rw [show m - 2 + 1 = m - 1 by omega, ← M.homologyMap_toCyclic_cyclicHomologyB] at hB
    exact IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap M.toCyclic (m - 2)) _
  have hgt (j : ℕ) : IsZero (M.cyclic.homology (m - 1 + j)) := by
    induction j using Nat.twoStepInduction with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      have := M.epi_homologyMap_toCyclic (hlt (m - 1 - 2) (by omega))
      refine IsZero.of_epi_eq_zero (HomologicalComplex.homologyMap M.toCyclic (m - 1)) ?_
      rw [← cancel_epi (M.cyclicHomologyB m), cyclicHomologyB_homologyMap_toCyclic, comp_zero]
    | one =>
      rw [Nat.cast_one, sub_add_cancel]
      have := M.mono_cyclicHomologyS (h m (by omega) (by omega))
      refine IsZero.of_mono_eq_zero (M.cyclicHomologyS m) ?_
      rw [← cancel_mono (M.cyclicHomologyB m), cyclicHomologyS_cyclicHomologyB, zero_comp]
    | more j ih _ =>
      have := M.mono_cyclicHomologyS (h (m - 1 + (j + 2 : ℕ)) (by omega) (by omega))
      refine IsZero.of_mono (M.cyclicHomologyS _) ?_
      rwa [show m - 1 + (j + 2 : ℕ) - 2 = m - 1 + j by omega]
  obtain hi | hi := hi.lt_or_gt
  · exact hlt i hi
  · rw [show i = m - 1 + (i - (m - 1)).toNat by omega]
    exact hgt _

end TwoDegrees

end Abelian

end MixedComplex

end TauCeti
