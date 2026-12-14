/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.FiniteSupport.Defs
public import Mathlib.Data.Matrix.Composition
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.LinearAlgebra.Basis.SmulTower
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Dimensions of boundaries of complexes of vector spaces

In a homological complex of modules over a ring with the strong rank condition, such as a
division ring or `ℤ`, a homology group has rank at most that of the finitely generated term it is
computed from (`HomologicalComplex.finrank_homology_le_finrank_X`), with equality, even for
complexes of modules over any ring, when the differentials into and out of that degree vanish
(`HomologicalComplex.finrank_homology_eq_finrank_X_of_d_eq_zero`); over a division ring, equality
holds exactly when they vanish (`HomologicalComplex.finrank_homology_eq_finrank_X_iff`). Over a
ring with rank--nullity, the rank of a finitely generated term is the sum of the ranks of the
boundaries, of the homology and of the image of the outgoing differential
(`HomologicalComplex.finrank_X_eq_finrank_range_add_finrank_homology_add`).
For a based homological complex over a nontrivial ring whose chain bases have finitely supported
ranks, the homology bases also have finitely supported ranks
(`HomologicalComplex.finite_homology_of_finite`).
Bases of two terms of a complex joined by a bijective differential have the same size
(`HomologicalComplex.card_eq_card_of_bijective_d`).

A chain map `f : C ⟶ D` commutes with the differentials as linear maps
(`HomologicalComplex.hom_d_comp_hom_f`). If `f` is surjective in degree `i` and injective in degree
`j`, the images of the differentials from `i` to `j` of `C` and `D` have the same rank
(`HomologicalComplex.finrank_range_d_eq_of_surjective_of_injective`). Over a division ring, if `f`
is injective in degree `j` and `D.X j` is finite-dimensional, the image for `D` has at least the
dimension of that for `C`
(`HomologicalComplex.finrank_range_d_le_finrank_range_d_of_injective`); if `f` is injective in
degree `i` and `dim Dᵢ = dim Cᵢ + 1`, it has at most one more
(`HomologicalComplex.finrank_range_d_le_finrank_range_d_add_one`).

Let `C` be a homological complex of vector spaces over a field `F`. If `C.X j` is
finite-dimensional, `C` is exact in degree `j` exactly when the dimensions of the images of the
incoming and outgoing differentials add up to the dimension of `C.X j`
(`HomologicalComplex.exactAt_iff_finrank_add_finrank`). So two such complexes whose terms in
degree `j` have the same dimension, and whose images of the differentials at `j` have the same
total dimension, are exact in degree `j` together
(`HomologicalComplex.exactAt_iff_of_finrank_range_add_eq`). The boundaries of a based complex vanish
in a degree where its basis is empty (`HomologicalComplex.finrank_range_d_eq_zero`), so for a
bounded based complex the signs `(-1) ^ (dim Bⱼ · f j)` have finite multiplicative support
(`HomologicalComplex.hasFiniteMulSupport_neg_one_pow_finrank_mul`).

Let `φ : F →+* K` be a homomorphism of fields and let `D` be a complex of vector spaces over `K`
of the same shape. If `C` and `D` have bases in which the matrices of the differentials of `D` are
the images under `φ` of those of `C`, then the images of the differentials have the same
dimensions (`HomologicalComplex.finrank_range_d_eq_of_toMatrix_eq`), since rank is invariant
under `φ` (`Matrix.rank_map`). Consequently the homology of `D` has the same dimension as that of
`C` in every degree (`HomologicalComplex.finrank_homology_eq_of_toMatrix_eq`), and `D` is acyclic
exactly when `C` is (`HomologicalComplex.acyclic_iff_of_toMatrix_eq`).

Let `L` be a field extension of `F` with an ordered `F`-basis `β a`, `a : Fin m`, let `C` be a
complex of vector spaces over `L` with bases `c i`, and let `D` be a complex of vector spaces over
`F` with bases `e i` in which the matrix of each differential is the block matrix obtained from the
matrix of the corresponding differential of `C` by replacing each entry `x` with
`Algebra.leftMulMatrix β x`; that is, `(D, e)` is the restriction of scalars of `(C, c)` to `F`,
based by the vectors `β a • c i k`. It suffices to ask this for the differentials allowed by the
shape, since the others vanish (`HomologicalComplex.toMatrix_d_eq_leftMulMatrix`, which holds over
any commutative rings). Then the boundaries of `D` have `m` times the dimension of
those of `C` (`HomologicalComplex.finrank_range_d_eq_mul_of_toMatrix_eq_leftMulMatrix`), and `D`
is acyclic exactly when `C` is (`HomologicalComplex.acyclic_iff_of_toMatrix_eq_leftMulMatrix`).
-/

public section

open CategoryTheory Module

universe u v

namespace HomologicalComplex

/-- **The weak Morse inequality.**  In a homological complex of modules over a ring with the
strong rank condition, such as a division ring or `ℤ`, a homology group has rank at most that of
the finitely generated term it is computed from. -/
theorem finrank_homology_le_finrank_X {k : Type*} [Ring k] [StrongRankCondition k] {ι : Type*}
    {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat k) c) (i : ι)
    [Module.Finite k (K.X i)] :
    finrank k (K.homology i) ≤ finrank k (K.X i) :=
  -- The middle term of `K.sc i` is `K.X i` by construction.
  have : Module.Finite k (K.sc i).X₂ := ‹Module.Finite k (K.X i)›
  (K.sc i).finrank_homology_le_finrank_X₂

/-- In a homological complex of modules, if the differentials into and out of degree `i`
vanish, the homology in degree `i` has the rank of the term in degree `i`. -/
theorem finrank_homology_eq_finrank_X_of_d_eq_zero {R : Type*} [Ring R] {ι : Type*}
    {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat R) c) (i : ι)
    (h₁ : K.d (c.prev i) i = 0) (h₂ : K.d i (c.next i) = 0) :
    finrank R (K.homology i) = finrank R (K.X i) :=
  (K.XIsoHomologyOfDEqZero i h₁ h₂).toLinearEquiv.finrank_eq.symm

/-- In a degree `j` with `i = c.prev j` and `l = c.next j`, the rank of a finitely generated term
`Cⱼ` of a complex of modules is the sum of the ranks of the boundaries `Bⱼ` (the image of `Cᵢ` in
`Cⱼ`), of the homology `Hⱼ` and of the image of `Cⱼ` in `Cₗ`. The ring needs rank--nullity and the
strong rank condition, as division rings and `ℤ` have; the cycles need not be finitely generated,
only of finite rank. -/
theorem finrank_X_eq_finrank_range_add_finrank_homology_add {k : Type u} [Ring k]
    [StrongRankCondition k] [HasRankNullity.{v} k] {ι : Type*} {c : ComplexShape ι}
    (C : HomologicalComplex (ModuleCat.{v} k) c) {i j l : ι} (hi : c.prev j = i)
    (hl : c.next j = l) [Module.Finite k (C.X j)] :
    finrank k (C.X j) = finrank k (LinearMap.range (C.d i j).hom) + finrank k (C.homology j) +
      finrank k (LinearMap.range (C.d j l).hom) := by
  subst hi hl
  have h₁ := (C.d j (c.next j)).hom.finrank_range_add_finrank_ker
  -- The short complex `C.sc j` is `Cᵢ ⟶ Cⱼ ⟶ Cₗ`, with homology `Hⱼ`.
  have : Module.Finite k (C.sc j).X₂ := ‹Module.Finite k (C.X j)›
  have h₂ : finrank k (C.homology j) + finrank k (LinearMap.range (C.d (c.prev j) j).hom) =
      finrank k (LinearMap.ker (C.d j (c.next j)).hom) :=
    (C.sc j).finrank_homology_add_finrank_range_f
  omega

/-- In a homological complex of vector spaces, the homology in degree `i` has the dimension of the
finite-dimensional term `C.X i` exactly when the differentials into and out of degree `i`
vanish. -/
theorem finrank_homology_eq_finrank_X_iff {k : Type*} [DivisionRing k] {ι : Type*}
    {c : ComplexShape ι} (C : HomologicalComplex (ModuleCat k) c) (i : ι)
    [Module.Finite k (C.X i)] :
    finrank k (C.homology i) = finrank k (C.X i) ↔ C.dTo i = 0 ∧ C.dFrom i = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ C.finrank_homology_eq_finrank_X_of_d_eq_zero i h.1 h.2⟩
  have hX := C.finrank_X_eq_finrank_range_add_finrank_homology_add rfl rfl (j := i)
  have h₁ : LinearMap.range (C.d (c.prev i) i).hom = ⊥ := Submodule.finrank_eq_zero.1 (by lia)
  have h₂ : LinearMap.range (C.d i (c.next i)).hom = ⊥ := Submodule.finrank_eq_zero.1 (by lia)
  exact ⟨ModuleCat.hom_ext (LinearMap.range_eq_bot.1 h₁),
    ModuleCat.hom_ext (LinearMap.range_eq_bot.1 h₂)⟩

/-- For a bounded based homological complex of modules over a nontrivial ring, only finitely many
homology bases are nonempty: homology vanishes in every degree where the complex vanishes. -/
theorem finite_homology_of_finite {R : Type*} [Ring R] [Nontrivial R] {ι : Type*}
    {s : ComplexShape ι} {C : HomologicalComplex (ModuleCat R) s} {n m : ι → ℕ}
    (c : ∀ i, Basis (Fin (n i)) R (C.X i))
    (h : ∀ i, Basis (Fin (m i)) R (C.homology i)) (hn : {i | n i ≠ 0}.Finite) :
    {i | m i ≠ 0}.Finite :=
  hn.subset fun i hi ↦ by
    by_contra hn₀
    simp only [Set.mem_ofPred_eq, not_not] at hn₀
    have : IsEmpty (Fin (n i)) := by rw [hn₀]; infer_instance
    have := (c i).repr.toEquiv.subsingleton
    have hC : C.ExactAt i := .of_isZero (ModuleCat.isZero_of_subsingleton _)
    have := ModuleCat.subsingleton_of_isZero hC.isZero_homology
    exact hi (Nat.eq_zero_of_not_pos fun hm ↦ (h i).ne_zero ⟨0, hm⟩ (Subsingleton.elim _ _))

/-- The commutation of a chain map with the differentials, read on linear maps. -/
theorem hom_d_comp_hom_f {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
    {C D : HomologicalComplex (ModuleCat R) c} (f : C ⟶ D) (i j : ι) :
    (D.d i j).hom.comp (f.f i).hom = (f.f j).hom.comp (C.d i j).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, f.comm]

/-- If a chain map is surjective in degree `i` and injective in degree `j`, the differentials
from degree `i` to degree `j` of its source and target have images of the same rank. -/
theorem finrank_range_d_eq_of_surjective_of_injective {R : Type*} [Ring R] {ι : Type*}
    {c : ComplexShape ι} {C D : HomologicalComplex (ModuleCat R) c} (f : C ⟶ D) {i j : ι}
    (hi : Function.Surjective (f.f i).hom) (hj : Function.Injective (f.f j).hom) :
    finrank R (LinearMap.range (D.d i j).hom) = finrank R (LinearMap.range (C.d i j).hom) := by
  rw [← LinearMap.range_comp_of_range_eq_top (D.d i j).hom (LinearMap.range_eq_top.2 hi),
    hom_d_comp_hom_f, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective _ hj _).finrank_eq.symm

/-- If a chain map of complexes of vector spaces is injective in degree `j`, and its target is
finite-dimensional in degree `j`, the image of the differential from degree `i` to degree `j` of
its target has at least the dimension of that of its source. -/
theorem finrank_range_d_le_finrank_range_d_of_injective {k : Type*} [DivisionRing k] {ι : Type*}
    {c : ComplexShape ι} {C D : HomologicalComplex (ModuleCat k) c} (f : C ⟶ D) {i j : ι}
    [Module.Finite k (D.X j)] (hj : Function.Injective (f.f j).hom) :
    finrank k (LinearMap.range (C.d i j).hom) ≤ finrank k (LinearMap.range (D.d i j).hom) := by
  rw [(Submodule.equivMapOfInjective _ hj _).finrank_eq, ← LinearMap.range_comp,
    ← hom_d_comp_hom_f]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

/-- If a chain map of complexes of vector spaces is injective in degree `i`, where the dimension
of its target exceeds that of its source by one, the image of the differential from degree `i` to
degree `j` of its target has at most one more dimension than that of its source. -/
theorem finrank_range_d_le_finrank_range_d_add_one {k : Type*} [DivisionRing k] {ι : Type*}
    {c : ComplexShape ι} {C D : HomologicalComplex (ModuleCat k) c} (f : C ⟶ D) {i j : ι}
    (hi : Function.Injective (f.f i).hom) (hX : finrank k (D.X i) = finrank k (C.X i) + 1) :
    finrank k (LinearMap.range (D.d i j).hom) ≤
      finrank k (LinearMap.range (C.d i j).hom) + 1 := by
  have : Module.Finite k (D.X i) := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite k (C.X i) := Module.Finite.of_injective _ hi
  have hker : (LinearMap.ker (C.d i j).hom).map (f.f i).hom ≤ LinearMap.ker (D.d i j).hom := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hx ⊢
    rw [← LinearMap.comp_apply, hom_d_comp_hom_f, LinearMap.comp_apply, hx, map_zero]
  have h₁ := (Submodule.equivMapOfInjective _ hi (LinearMap.ker (C.d i j).hom)).finrank_eq
  have h₂ := Submodule.finrank_mono hker
  have h₃ := (C.d i j).hom.finrank_range_add_finrank_ker
  have h₄ := (D.d i j).hom.finrank_range_add_finrank_ker
  omega

variable {F : Type*} [Field F] {ι : Type*} {s : ComplexShape ι}

/-- A complex of vector spaces with finite-dimensional term in degree `j` is exact in degree `j`
exactly when the dimensions of the images of the incoming and outgoing differentials add up to the
dimension of the term. -/
theorem exactAt_iff_finrank_add_finrank (C : HomologicalComplex (ModuleCat F) s) {i j k : ι}
    (hi : s.prev j = i) (hk : s.next j = k) [Module.Finite F (C.X j)] :
    C.ExactAt j ↔ finrank F (LinearMap.range (C.d i j).hom) +
      finrank F (LinearMap.range (C.d j k).hom) = finrank F (C.X j) := by
  have hex : C.ExactAt j ↔ LinearMap.ker (C.d j k).hom ≤ LinearMap.range (C.d i j).hom :=
    (C.exactAt_iff' _ _ _ hi hk).trans (ShortComplex.moduleCat_exact_iff_ker_sub_range _)
  have hle : LinearMap.range (C.d i j).hom ≤ LinearMap.ker (C.d j k).hom := by
    rintro _ ⟨x, rfl⟩
    exact d_comp_d_apply C _ _ _ x
  have hrk := LinearMap.finrank_range_add_finrank_ker (C.d j k).hom
  rw [hex]
  refine ⟨fun h ↦ ?_, fun h ↦ (Submodule.eq_of_le_of_finrank_le hle (by omega)).ge⟩
  have := Submodule.finrank_mono h
  have := Submodule.finrank_mono hle
  omega

/-- Two complexes of vector spaces whose terms in degree `j` are finite-dimensional of the same
dimension, and whose images of the incoming and outgoing differentials at `j` have the same total
dimension, are exact in degree `j` together. -/
theorem exactAt_iff_of_finrank_range_add_eq {C D : HomologicalComplex (ModuleCat F) s} {i j k : ι}
    (hi : s.prev j = i) (hk : s.next j = k) [Module.Finite F (C.X j)] [Module.Finite F (D.X j)]
    (hX : finrank F (D.X j) = finrank F (C.X j))
    (hd : finrank F (LinearMap.range (D.d i j).hom) + finrank F (LinearMap.range (D.d j k).hom) =
      finrank F (LinearMap.range (C.d i j).hom) + finrank F (LinearMap.range (C.d j k).hom)) :
    D.ExactAt j ↔ C.ExactAt j := by
  rw [exactAt_iff_finrank_add_finrank D hi hk, exactAt_iff_finrank_add_finrank C hi hk, hd, hX]

/-- The boundaries vanish in a degree where the based complex vanishes. -/
theorem finrank_range_d_eq_zero (C : ChainComplex (ModuleCat F) ℤ) {n : ℤ → ℕ}
    (c : ∀ i, Basis (Fin (n i)) F (C.X i)) {j : ℤ} (hj : n j = 0) :
    finrank F (LinearMap.range (C.d (j + 1) j).hom) = 0 := by
  have : Module.Finite F (C.X j) := .of_basis (c j)
  have hle := Submodule.finrank_le (LinearMap.range (C.d (j + 1) j).hom)
  rwa [finrank_eq_card_basis (c j), Fintype.card_fin, hj, Nat.le_zero] at hle

/-- Bases `e` of `Cᵢ` and `e'` of `Cⱼ`, two terms of a complex joined by a bijective
differential, have the same size. -/
theorem card_eq_card_of_bijective_d {C : HomologicalComplex (ModuleCat F) s} {i j : ι} {p q : ℕ}
    (e : Basis (Fin p) F (C.X i)) (e' : Basis (Fin q) F (C.X j))
    (h : Function.Bijective (C.d i j).hom) : p = q := by
  simpa using (finrank_eq_card_basis (e.map (LinearEquiv.ofBijective _ h))).symm.trans
    (finrank_eq_card_basis e')

/-- The signs `(-1) ^ (dim Bⱼ · f j)`, where `Bⱼ` is the space of boundaries of a bounded based
complex `C` in degree `j`, have finite multiplicative support. -/
theorem hasFiniteMulSupport_neg_one_pow_finrank_mul (C : ChainComplex (ModuleCat F) ℤ)
    {n : ℤ → ℕ} (c : ∀ i, Basis (Fin (n i)) F (C.X i)) (hn : {i | n i ≠ 0}.Finite)
    (f : ℤ → ℕ) : Function.HasFiniteMulSupport fun j : ℤ ↦
      (-1 : F) ^ (finrank F (LinearMap.range (C.d (j + 1) j).hom) * f j) :=
  hn.subset <| Function.mulSupport_subset_iff'.2 fun j hj ↦ by
    simp [finrank_range_d_eq_zero C c (j := j) (by simpa using hj)]

section RingHom

variable {K : Type*} [Field K] (φ : F →+* K) {C : HomologicalComplex (ModuleCat F) s}
  {D : HomologicalComplex (ModuleCat K) s} {κ : ι → Type*} [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)] {c : ∀ i, Basis (κ i) F (C.X i)} {e : ∀ i, Basis (κ i) K (D.X i)}

/-- If the matrix of a differential of `D` is the image under a homomorphism of fields `φ` of the
matrix of the corresponding differential of `C`, then the images of the two differentials have the
same dimension. -/
theorem finrank_range_d_eq_of_toMatrix_eq {i j : ι}
    (hd : LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map φ) :
    finrank K (LinearMap.range (D.d i j).hom) = finrank F (LinearMap.range (C.d i j).hom) := by
  have hC := Matrix.rank_eq_finrank_range_toLin
    (LinearMap.toMatrix (c i) (c j) (C.d i j).hom) (c j) (c i)
  have hD := Matrix.rank_eq_finrank_range_toLin
    (LinearMap.toMatrix (e i) (e j) (D.d i j).hom) (e j) (e i)
  rw [Matrix.toLin_toMatrix] at hC hD
  rw [← hC, ← hD, hd, Matrix.rank_map]

/-- If, in bases indexed by the same types, the matrices of the differentials of `D` are the images
under a homomorphism of fields `φ` of the matrices of the differentials of `C`, then every
differential of `D` has an image of the same dimension as the corresponding differential of `C`,
including the zero differentials between degrees that are not related by the shape. -/
theorem finrank_range_d_eq_of_forall_toMatrix_eq
    (hd : ∀ i j, s.Rel i j → LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map φ) (i j : ι) :
    finrank K (LinearMap.range (D.d i j).hom) = finrank F (LinearMap.range (C.d i j).hom) := by
  by_cases hij : s.Rel i j
  · exact finrank_range_d_eq_of_toMatrix_eq φ (hd i j hij)
  · rw [D.shape i j hij, C.shape i j hij, ModuleCat.hom_zero, ModuleCat.hom_zero,
      LinearMap.range_zero, LinearMap.range_zero, finrank_bot, finrank_bot]

/-- If, in bases indexed by the same types, the matrices of the differentials of `D` are the images
under a homomorphism of fields `φ` of the matrices of the differentials of `C`, then `D` and `C`
have homology of the same dimension in every degree. -/
theorem finrank_homology_eq_of_toMatrix_eq
    (hd : ∀ i j, s.Rel i j → LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map φ) (j : ι) :
    finrank K (D.homology j) = finrank F (C.homology j) := by
  have : Module.Finite F (C.X j) := .of_basis (c j)
  have : Module.Finite K (D.X j) := .of_basis (e j)
  have hC := C.finrank_X_eq_finrank_range_add_finrank_homology_add rfl rfl (j := j)
  have hD := D.finrank_X_eq_finrank_range_add_finrank_homology_add rfl rfl (j := j)
  rw [finrank_eq_card_basis (c j)] at hC
  rw [finrank_eq_card_basis (e j), finrank_range_d_eq_of_forall_toMatrix_eq φ hd,
    finrank_range_d_eq_of_forall_toMatrix_eq φ hd] at hD
  omega

/-- If, in bases indexed by the same types, the matrices of the differentials of `D` are the images
under a homomorphism of fields `φ` of the matrices of the differentials of `C`, then `D` is acyclic
exactly when `C` is. -/
theorem acyclic_iff_of_toMatrix_eq
    (hd : ∀ i j, s.Rel i j → LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map φ) :
    D.Acyclic ↔ C.Acyclic := by
  refine forall_congr' fun j ↦ ?_
  have : Module.Finite F (C.X j) := .of_basis (c j)
  have : Module.Finite K (D.X j) := .of_basis (e j)
  rw [exactAt_iff_finrank_add_finrank D rfl rfl, exactAt_iff_finrank_add_finrank C rfl rfl,
    finrank_range_d_eq_of_forall_toMatrix_eq φ hd, finrank_range_d_eq_of_forall_toMatrix_eq φ hd,
    finrank_eq_card_basis (c j), finrank_eq_card_basis (e j)]

end RingHom

section BlockMatrix

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {m : ℕ} {β : Basis (Fin m) A B}
  {C : HomologicalComplex (ModuleCat B) s} {D : HomologicalComplex (ModuleCat A) s} {n : ι → ℕ}
  {c : ∀ i, Basis (Fin (n i)) B (C.X i)} {e : ∀ i, Basis (Fin (n i * m)) A (D.X i)}

/-- If the matrix of each differential of `D` allowed by the shape is obtained from the matrix of
the corresponding differential of `C` by replacing each entry `x` with the matrix
`Algebra.leftMulMatrix β x` of multiplication by `x`, then the same holds for all pairs of
degrees, both differentials vanishing otherwise. -/
theorem toMatrix_d_eq_leftMulMatrix
    (hd : ∀ i j, s.Rel i j → LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ A
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β))))
    (i j : ι) :
    LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ A
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β))) := by
  by_cases hij : s.Rel i j
  · exact hd i j hij
  · rw [D.shape i j hij, C.shape i j hij]
    ext x y
    simp [Matrix.comp_apply]

end BlockMatrix

section RestrictScalars

open scoped ModuleCat.Algebra

variable {L : Type*} [Field L] [Algebra F L] {m : ℕ} (β : Basis (Fin m) F L)
  {C : HomologicalComplex (ModuleCat L) s} {D : HomologicalComplex (ModuleCat F) s} {n : ι → ℕ}
  {c : ∀ i, Basis (Fin (n i)) L (C.X i)} {e : ∀ i, Basis (Fin (n i * m)) F (D.X i)}

/-- If the matrix of a differential of `D` is obtained from the matrix of the corresponding
differential of `C` by replacing each entry `x` with the matrix `Algebra.leftMulMatrix β x` of
multiplication by `x`, the indices `(k, a)` being ordered by `finProdFinEquiv`, then the image of
the differential of `D` has `m` times the dimension of the image of that of `C`. -/
theorem finrank_range_d_eq_mul_of_toMatrix_eq_leftMulMatrix {i j : ι}
    (hd : LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ F
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β)))) :
    finrank F (LinearMap.range (D.d i j).hom) = finrank L (LinearMap.range (C.d i j).hom) * m := by
  have : Module.Finite F L := .of_basis β
  have hm : finrank F L = m := by rw [finrank_eq_card_basis β, Fintype.card_fin]
  have hD := Matrix.rank_eq_finrank_range_toLin
    (LinearMap.toMatrix (e i) (e j) (D.d i j).hom) (e j) (e i)
  have hC := Matrix.rank_eq_finrank_range_toLin
    (LinearMap.toMatrix (β.smulTower' (c i)) (β.smulTower' (c j))
      ((C.d i j).hom.restrictScalars F)) (β.smulTower' (c j)) (β.smulTower' (c i))
  rw [Matrix.toLin_toMatrix] at hC hD
  rw [← hD, hd, Matrix.rank_reindex, ← LinearMap.toMatrix_restrictScalars, hC,
    LinearMap.range_restrictScalars, mul_comm, ← hm]
  exact (Module.finrank_mul_finrank F L (LinearMap.range (C.d i j).hom)).symm

/-- If, in the bases `c i` and `e i`, the matrix of each differential of `D` is obtained from the
matrix of the corresponding differential of `C` by replacing each entry `x` with the matrix
`Algebra.leftMulMatrix β x` of multiplication by `x`, the indices `(k, a)` being ordered by
`finProdFinEquiv`, then `D` is acyclic exactly when `C` is. -/
theorem acyclic_iff_of_toMatrix_eq_leftMulMatrix
    (hd : ∀ i j, s.Rel i j → LinearMap.toMatrix (e i) (e j) (D.d i j).hom =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.comp _ _ _ _ F
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map (Algebra.leftMulMatrix β)))) :
    D.Acyclic ↔ C.Acyclic := by
  have hm : m ≠ 0 := (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  have hrk (i j : ι) : finrank F (LinearMap.range (D.d i j).hom) =
      finrank L (LinearMap.range (C.d i j).hom) * m :=
    finrank_range_d_eq_mul_of_toMatrix_eq_leftMulMatrix β (toMatrix_d_eq_leftMulMatrix hd i j)
  refine forall_congr' fun j ↦ ?_
  have : Module.Finite F (D.X j) := .of_basis (e j)
  have : Module.Finite L (C.X j) := .of_basis (c j)
  rw [exactAt_iff_finrank_add_finrank D rfl rfl, exactAt_iff_finrank_add_finrank C rfl rfl, hrk,
    hrk, finrank_eq_card_basis (c j), finrank_eq_card_basis (e j), Fintype.card_fin,
    Fintype.card_fin, ← add_mul]
  exact Nat.mul_left_inj hm

end RestrictScalars

end HomologicalComplex
