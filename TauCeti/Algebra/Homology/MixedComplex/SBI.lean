/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.MixedComplex.Cyclic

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
  degree `n`.
* `TauCeti.MixedComplex.cyclicS`: the chain map `CC(M) ⟶ CC(M)[2]`, multiplication by `u`.
* `TauCeti.MixedComplex.cyclicShortComplex`: the short complex `(M, b) ⟶ CC(M) ⟶ CC(M)[2]`.
* `TauCeti.MixedComplex.cyclicShiftTwoMap`: the chain map `CC(M)[2] ⟶ CC(N)[2]` induced by a
  morphism of mixed complexes.
* `TauCeti.MixedComplex.cyclicShiftTwoHomologyIso`: `H_n(CC(M)[2]) ≅ HC_{n - 2}(M)`.
* `TauCeti.MixedComplex.cyclicHomologyS`: the map `S : HC_n(M) ⟶ HC_{n - 2}(M)`.
* `TauCeti.MixedComplex.cyclicHomologyB`: the map `B : HC_{n - 2}(M) ⟶ HH_{n - 1}(M)`.

## Main results

* `TauCeti.MixedComplex.cyclicShortComplex_shortExact`: the short complex is short exact.
* `TauCeti.MixedComplex.exact_homologyMap_toCyclic_cyclicHomologyS`,
  `TauCeti.MixedComplex.exact_cyclicHomologyS_cyclicHomologyB`,
  `TauCeti.MixedComplex.exact_cyclicHomologyB_homologyMap_toCyclic`: exactness of the `SBI`
  sequence at `HC_n(M)`, at `HC_{n - 2}(M)` and at `HH_{n - 1}(M)`.
* `TauCeti.MixedComplex.liftCycles_homologyπ_cyclicHomologyS`: `S` sends the class of a cycle `z`
  to the class of `u z`.
* `TauCeti.MixedComplex.liftCycles_homologyπ_cyclicHomologyB`: the connecting map sends the class
  of a cycle `z` to the class of `B z_0`.
* `TauCeti.MixedComplex.cyclicS_naturality`, `TauCeti.MixedComplex.cyclicHomologyS_naturality`,
  `TauCeti.MixedComplex.cyclicHomologyB_naturality`: naturality.
* `TauCeti.MixedComplex.isZero_cyclic_homology_of_neg`,
  `TauCeti.MixedComplex.isIso_homologyMap_toCyclic_zero`,
  `TauCeti.MixedComplex.epi_homologyMap_toCyclic_one`: when `M` vanishes in negative degrees, so
  does `HC(M)`, `I : HH_0(M) ⟶ HC_0(M)` is an isomorphism and `I : HH_1(M) ⟶ HC_1(M)` is an
  epimorphism.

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
`CC(M)`. It is the target of multiplication by `u`, which removes the `u ^ 0`-column. It is an
abbreviation, so that its terms and differentials unfold to those of `CC(M)`. -/
noncomputable abbrev cyclicShiftTwo : ChainComplex C ℤ where
  X n := M.cyclic.X (n - 2)
  d n m := M.cyclic.d (n - 2) (m - 2)
  shape n m h := M.cyclic.shape _ _ (by simp only [ComplexShape.down_Rel] at h ⊢; omega)
  d_comp_d' _ _ _ _ _ := M.cyclic.d_comp_d _ _ _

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

/-- The differential of `CC(M)[2]` from degree `n` to degree `m` is that of `CC(M)` from degree
`n - 2` to degree `m - 2`. -/
@[simp]
lemma cyclicShiftTwo_d (n m : ℤ) : M.cyclicShiftTwo.d n m = M.cyclic.d (n - 2) (m - 2) :=
  (rfl)

/-- A morphism to `CC(M)_{n - 2}` is a cycle of `CC(M)[2]` in degree `n` if and only if it is a
cycle of `CC(M)` in degree `n - 2`. -/
lemma comp_cyclicShiftTwo_d_eq_zero_iff {n : ℤ} {A : C} (z : A ⟶ M.cyclic.X (n - 2)) :
    z ≫ M.cyclicShiftTwo.d n (n - 1) = 0 ↔ z ≫ M.cyclic.d (n - 2) (n - 3) = 0 := by
  rw [cyclicShiftTwo_d, ← M.cyclic.d_comp_XIsoOfEq_hom (show n - 3 = n - 1 - 2 by omega),
    ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero]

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

/-- For a cycle `z` of `CC(M)_n`, its image under multiplication by `u` is a cycle of
`CC(M)_{n - 2}`. -/
lemma comp_cyclicS_f_d_eq_zero {n : ℤ} {A : C} (z : A ⟶ M.cyclic.X n)
    (hz : z ≫ M.cyclic.d n (n - 1) = 0) :
    (z ≫ M.cyclicS.f n) ≫ M.cyclic.d (n - 2) (n - 3) = 0 :=
  (M.comp_cyclicShiftTwo_d_eq_zero_iff _).1 <| by
    rw [Category.assoc, M.cyclicS.comm, reassoc_of% hz, zero_comp]

variable {M} {N P : MixedComplex C}

/-- The chain map `CC(M)[2] ⟶ CC(N)[2]` induced by a morphism of mixed complexes. -/
noncomputable def cyclicShiftTwoMap (f : M ⟶ N) : M.cyclicShiftTwo ⟶ N.cyclicShiftTwo where
  f n := (cyclicMap f).f (n - 2)
  comm' n m _ := (cyclicMap f).comm (n - 2) (m - 2)

@[simp]
lemma cyclicShiftTwoMap_f (f : M ⟶ N) (n : ℤ) :
    (cyclicShiftTwoMap f).f n = (cyclicMap f).f (n - 2) :=
  (rfl)

/-- The identity of a mixed complex induces the identity of `CC(M)[2]`. -/
@[simp]
lemma cyclicShiftTwoMap_id : cyclicShiftTwoMap (𝟙 M) = 𝟙 M.cyclicShiftTwo := by
  ext n : 1
  simp

/-- `CC(-)[2]` takes composites of morphisms of mixed complexes to composites. -/
@[simp]
lemma cyclicShiftTwoMap_comp (f : M ⟶ N) (g : N ⟶ P) :
    cyclicShiftTwoMap (f ≫ g) = cyclicShiftTwoMap f ≫ cyclicShiftTwoMap g := by
  ext n : 1
  simp

/-- Multiplication by `u` is natural: `CC(f) ≫ S_N = S_M ≫ CC(f)[2]`. -/
@[reassoc]
lemma cyclicS_naturality (f : M ⟶ N) :
    cyclicMap f ≫ N.cyclicS = M.cyclicS ≫ cyclicShiftTwoMap f := by
  ext n : 1
  refine M.cyclic_hom_ext fun i ↦ ?_
  rcases i with _ | i <;>
    simp [cyclicι_cyclicMap_f_assoc, HomologicalComplex.XIsoOfEq_hom_naturality_assoc]

end Preadditive

section Homology

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  [HasCoproductsOfShape ℕ C] (M : MixedComplex C)

/-- The homology of `CC(M)[2]` in degree `n` is the cyclic homology `HC_{n - 2}(M)`. -/
noncomputable def cyclicShiftTwoHomologyIso (n : ℤ) :
    M.cyclicShiftTwo.homology n ≅ M.cyclic.homology (n - 2) :=
  ShortComplex.homologyMapIso (S₁ := M.cyclicShiftTwo.sc n) (S₂ := M.cyclic.sc (n - 2))
    (ShortComplex.isoMk (M.cyclic.XIsoOfEq (by simp; omega)) (Iso.refl _)
      (M.cyclic.XIsoOfEq (by simp; omega))
      ((M.cyclic.XIsoOfEq_hom_comp_d _ _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (M.cyclic.d_comp_XIsoOfEq_hom _ _).symm))

/-- The map `S : HC_n(M) ⟶ HC_{n - 2}(M)` of Connes' `SBI` sequence, induced by multiplication
by `u`. -/
noncomputable def cyclicHomologyS (n : ℤ) : M.cyclic.homology n ⟶ M.cyclic.homology (n - 2) :=
  HomologicalComplex.homologyMap M.cyclicS n ≫ (M.cyclicShiftTwoHomologyIso n).hom

@[reassoc (attr := simp)]
lemma homologyMap_toCyclic_cyclicHomologyS (n : ℤ) :
    HomologicalComplex.homologyMap M.toCyclic n ≫ M.cyclicHomologyS n = 0 := by
  simp [cyclicHomologyS, ← HomologicalComplex.homologyMap_comp_assoc]

/-- The identification `H_n(CC(M)[2]) ≅ HC_{n - 2}(M)` sends the class of a cycle `z` of
`CC(M)[2]` in degree `n` to its class in `HC_{n - 2}(M)`. -/
@[reassoc]
lemma liftCycles_homologyπ_cyclicShiftTwoHomologyIso_hom {n : ℤ} {A : C}
    (z : A ⟶ M.cyclic.X (n - 2)) (hz : z ≫ M.cyclicShiftTwo.d n (n - 1) = 0) :
    M.cyclicShiftTwo.liftCycles z (n - 1) (by simp) hz ≫ M.cyclicShiftTwo.homologyπ n ≫
        (M.cyclicShiftTwoHomologyIso n).hom =
      M.cyclic.liftCycles z (n - 3) (by simp; omega)
          ((M.comp_cyclicShiftTwo_d_eq_zero_iff z).1 hz) ≫ M.cyclic.homologyπ (n - 2) := by
  -- `cyclicShiftTwoHomologyIso` is the map on homology of a morphism of short complexes, so the
  -- classes are unfolded to the short complexes `sc n` and `sc (n - 2)` they are defined from
  simp only [cyclicShiftTwoHomologyIso, ShortComplex.homologyMapIso_hom,
    HomologicalComplex.liftCycles, HomologicalComplex.homologyπ, ShortComplex.homologyπ_naturality,
    ShortComplex.liftCycles_comp_cyclesMap_assoc, ShortComplex.isoMk_hom_τ₂, Iso.refl_hom,
    Category.comp_id]

/-- The class in `HC_{n - 2}(M)` of a cycle `z` of `CC(M)_{n - 2}` corresponds to its class in
`H_n(CC(M)[2])`. -/
@[reassoc]
lemma liftCycles_homologyπ_cyclicShiftTwoHomologyIso_inv {n : ℤ} {A : C}
    (z : A ⟶ M.cyclic.X (n - 2)) (hz : z ≫ M.cyclic.d (n - 2) (n - 3) = 0) :
    M.cyclic.liftCycles z (n - 3) (by simp; omega) hz ≫ M.cyclic.homologyπ (n - 2) ≫
        (M.cyclicShiftTwoHomologyIso n).inv =
      M.cyclicShiftTwo.liftCycles z (n - 1) (by simp)
          ((M.comp_cyclicShiftTwo_d_eq_zero_iff z).2 hz) ≫ M.cyclicShiftTwo.homologyπ n := by
  rw [← M.liftCycles_homologyπ_cyclicShiftTwoHomologyIso_hom_assoc z
    ((M.comp_cyclicShiftTwo_d_eq_zero_iff z).2 hz), Iso.hom_inv_id, Category.comp_id]

/-- The map `S : HC_n(M) ⟶ HC_{n - 2}(M)` of Connes' `SBI` sequence sends the class of a cycle
`z` of `CC(M)_n` to the class of `u z`. -/
theorem liftCycles_homologyπ_cyclicHomologyS {n : ℤ} {A : C} (z : A ⟶ M.cyclic.X n)
    (hz : z ≫ M.cyclic.d n (n - 1) = 0) :
    M.cyclic.liftCycles z (n - 1) (by simp) hz ≫ M.cyclic.homologyπ n ≫ M.cyclicHomologyS n =
      M.cyclic.liftCycles (z ≫ M.cyclicS.f n) (n - 3) (by simp; omega)
          (M.comp_cyclicS_f_d_eq_zero z hz) ≫
        M.cyclic.homologyπ (n - 2) := by
  rw [cyclicHomologyS, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    ← M.liftCycles_homologyπ_cyclicShiftTwoHomologyIso_inv_assoc _
      (M.comp_cyclicS_f_d_eq_zero z hz),
    Iso.inv_hom_id, Category.comp_id]

/-- If `M` vanishes in negative degrees, so does `HC(M)`. -/
lemma isZero_cyclic_homology_of_neg (hM : ∀ n < 0, IsZero (M.complex.X n)) {n : ℤ}
    (hn : n < 0) : IsZero (M.cyclic.homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ (M.cyclic.sc n) (M.isZero_cyclic_X_of_neg hM hn)

variable {M} {N : MixedComplex C}

/-- The identification `H_n(CC(M)[2]) ≅ HC_{n - 2}(M)` is natural in `M`. -/
@[reassoc]
lemma homologyMap_cyclicShiftTwoMap_cyclicShiftTwoHomologyIso_hom (f : M ⟶ N) (n : ℤ) :
    HomologicalComplex.homologyMap (cyclicShiftTwoMap f) n ≫ (N.cyclicShiftTwoHomologyIso n).hom =
      (M.cyclicShiftTwoHomologyIso n).hom ≫
        HomologicalComplex.homologyMap (cyclicMap f) (n - 2) := by
  -- the identity of the cycles of `CC(M)[2]` is the lift of their inclusion
  have h : 𝟙 _ = M.cyclicShiftTwo.liftCycles (M.cyclicShiftTwo.iCycles n) (n - 1) (by simp)
      (M.cyclicShiftTwo.iCycles_d _ _) := by
    simp [← cancel_mono (M.cyclicShiftTwo.iCycles n)]
  rw [← cancel_epi (M.cyclicShiftTwo.homologyπ n),
    ← Category.id_comp (M.cyclicShiftTwo.homologyπ n), h, Category.assoc, Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    liftCycles_homologyπ_cyclicShiftTwoHomologyIso_hom,
    liftCycles_homologyπ_cyclicShiftTwoHomologyIso_hom_assoc,
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  simp only [cyclicShiftTwoMap_f]

/-- The map `S` of Connes' `SBI` sequence is natural in `M`. -/
@[reassoc]
theorem cyclicHomologyS_naturality (f : M ⟶ N) (n : ℤ) :
    M.cyclicHomologyS n ≫ HomologicalComplex.homologyMap (cyclicMap f) (n - 2) =
      HomologicalComplex.homologyMap (cyclicMap f) n ≫ N.cyclicHomologyS n := by
  rw [cyclicHomologyS, cyclicHomologyS, Category.assoc,
    ← homologyMap_cyclicShiftTwoMap_cyclicShiftTwoHomologyIso_hom,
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
  (M.cyclicShiftTwoHomologyIso n).inv ≫ M.cyclicShortComplex_shortExact.δ n (n - 1) (by simp)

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
  exact (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (M.cyclicShiftTwoHomologyIso n) (by simp)
      (by simp [cyclicHomologyS]))

/-- Exactness of Connes' `SBI` sequence at `HC_{n - 2}(M)`:
`HC_n(M) ⟶ HC_{n - 2}(M) ⟶ HH_{n - 1}(M)`. -/
lemma exact_cyclicHomologyS_cyclicHomologyB (n : ℤ) :
    (ShortComplex.mk _ _ (M.cyclicHomologyS_cyclicHomologyB n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (M.cyclicShortComplex_shortExact.homology_exact₃ n (n - 1) (by simp))
  exact (ShortComplex.isoMk (Iso.refl _) (M.cyclicShiftTwoHomologyIso n) (Iso.refl _)
      (by simp [cyclicHomologyS]) (by simp [cyclicHomologyB]))

/-- Exactness of Connes' `SBI` sequence at `HH_{n - 1}(M)`:
`HC_{n - 2}(M) ⟶ HH_{n - 1}(M) ⟶ HC_{n - 1}(M)`. -/
lemma exact_cyclicHomologyB_homologyMap_toCyclic (n : ℤ) :
    (ShortComplex.mk _ _ (M.cyclicHomologyB_homologyMap_toCyclic n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    (M.cyclicShortComplex_shortExact.homology_exact₁ n (n - 1) (by simp))
  exact (ShortComplex.isoMk (M.cyclicShiftTwoHomologyIso n) (Iso.refl _) (Iso.refl _)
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
  rw [cyclicHomologyB, M.liftCycles_homologyπ_cyclicShiftTwoHomologyIso_inv_assoc z hz]
  exact M.cyclicShortComplex_shortExact.δ_eq n (n - 1) (by simp) z _ _ hlift _ hd (n - 2)
    (by simp; omega)

variable {M} {N : MixedComplex C}

/-- The map `B` of Connes' `SBI` sequence is natural in `M`. -/
@[reassoc]
theorem cyclicHomologyB_naturality (f : M ⟶ N) (n : ℤ) :
    M.cyclicHomologyB n ≫ HomologicalComplex.homologyMap f.hom (n - 1) =
      HomologicalComplex.homologyMap (cyclicMap f) (n - 2) ≫ N.cyclicHomologyB n := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (ShortComplex.homMk (S₁ := M.cyclicShortComplex) (S₂ := N.cyclicShortComplex) f.hom
      (cyclicMap f) (cyclicShiftTwoMap f) (toCyclic_naturality f) (cyclicS_naturality f))
    M.cyclicShortComplex_shortExact N.cyclicShortComplex_shortExact n (n - 1) (by simp)
  rw [cyclicHomologyB, cyclicHomologyB, Category.assoc]
  refine (congrArg (_ ≫ ·) h).trans ?_
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← homologyMap_cyclicShiftTwoMap_cyclicShiftTwoHomologyIso_hom_assoc,
    Iso.hom_inv_id, Category.comp_id, ShortComplex.homMk_τ₃]

variable (M)

/-- If `M` vanishes in negative degrees, then `I : HH_0(M) ⟶ HC_0(M)` is an isomorphism. -/
lemma isIso_homologyMap_toCyclic_zero (hM : ∀ n < 0, IsZero (M.complex.X n)) :
    IsIso (HomologicalComplex.homologyMap M.toCyclic 0) := by
  have hmono : Mono (HomologicalComplex.homologyMap M.toCyclic 0) :=
    (M.exact_cyclicHomologyB_homologyMap_toCyclic 1).mono_g
      ((M.isZero_cyclic_homology_of_neg hM (by omega)).eq_of_src _ _)
  have hepi : Epi (HomologicalComplex.homologyMap M.toCyclic 0) :=
    (M.exact_homologyMap_toCyclic_cyclicHomologyS 0).epi_f
      ((M.isZero_cyclic_homology_of_neg hM (by omega)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- If `M` vanishes in negative degrees, then `I : HH_1(M) ⟶ HC_1(M)` is an epimorphism. -/
lemma epi_homologyMap_toCyclic_one (hM : ∀ n < 0, IsZero (M.complex.X n)) :
    Epi (HomologicalComplex.homologyMap M.toCyclic 1) :=
  (M.exact_homologyMap_toCyclic_cyclicHomologyS 1).epi_f
    ((M.isZero_cyclic_homology_of_neg hM (by omega)).eq_of_tgt _ _)

end Abelian

end MixedComplex

end TauCeti
