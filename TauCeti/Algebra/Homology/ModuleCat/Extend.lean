/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.Embedding.DownNatDownInt
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Flat.Basic

/-!
# Extended complexes of modules: terms, homology classes and bases

Mathlib identifies the homology of a complex `K` in degree `j` with the homology of its extension
`K.extend e` along an embedding `e` of complex shapes in degree `e.f j`
(`HomologicalComplex.extendHomologyIso`). For complexes of modules, this file describes the
inverse of that identification on classes of cycles: it sends the class of a cycle `x` of `K` to
the class of `x`, regarded as an element of `K.extend e` through `HomologicalComplex.extendXIso`.
If the terms of `K` are finite, projective, flat or free modules, then so are those of
`K.extend e`.

A chain complex of modules indexed by `ℕ` with ordered bases `b n : Basis (Fin (k n)) R (K.X n)`
extends by zero to a chain complex indexed by `ℤ` along `ComplexShape.embeddingDownNatDownInt`.
Its terms have the bases `ChainComplex.extendBasis b`, of ranks `TauCeti.extendRank k` (the
ranks `k` in nonnegative degrees, `0` in negative ones), and in these bases its differentials have
the matrices of the differentials of `K` (`ChainComplex.toMatrix_extend_d`). This is how a based
complex indexed by `ℕ`, such as a cellular chain complex, becomes a based complex indexed by `ℤ`,
the form taken by based-complex constructions such as `HomologicalComplex.matrixBaseChange`.

## Main definitions

* `TauCeti.extendRank`: the ranks of a based complex indexed by `ℕ`, extended by zero to `ℤ`.
* `ChainComplex.extendBasis`: the bases of its extension to `ℤ`.

## Main results

* `HomologicalComplex.extendHomologyIso_inv_homologyπ_moduleCatCyclesMk`: the class of a cycle is
  sent to the class of the same element of the extended complex.
* `HomologicalComplex.finite_extend_X`, `HomologicalComplex.projective_extend_X`,
  `HomologicalComplex.flat_extend_X`, `HomologicalComplex.free_extend_X`: the terms of the
  extension of a complex of finite, projective, flat or free modules are finite, projective, flat or
  free.
* `ChainComplex.extendBasis_repr_extend_d`, `ChainComplex.toMatrix_extend_d`: the differentials of
  the extension have the coordinates and matrices of those of `K`.
-/

public section

open CategoryTheory Module

namespace HomologicalComplex

variable {R : Type*} [Ring R] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex (ModuleCat R) c) (e : c.Embedding c')

/-- Every term of the extension of a complex of modules is a term of the complex or zero. -/
private lemma nonempty_extend_X_linearEquiv_or_subsingleton (i' : ι') :
    (∃ i, Nonempty (K.X i ≃ₗ[R] (K.extend e).X i')) ∨ Subsingleton ((K.extend e).X i') := by
  by_cases! h : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := h
    exact .inl ⟨i, ⟨(K.extendXIso e hi).toLinearEquiv.symm⟩⟩
  · exact .inr (ModuleCat.subsingleton_of_isZero (K.isZero_extend_X e i' h))

/-- The terms of the extension of a complex of finite modules are finite. -/
instance finite_extend_X [∀ i, Module.Finite R (K.X i)] (i' : ι') :
    Module.Finite R ((K.extend e).X i') := by
  obtain ⟨_, ⟨f⟩⟩ | _ := K.nonempty_extend_X_linearEquiv_or_subsingleton e i'
  exacts [.equiv f, inferInstance]

/-- The terms of the extension of a complex of projective modules are projective. -/
instance projective_extend_X [∀ i, Module.Projective R (K.X i)] (i' : ι') :
    Module.Projective R ((K.extend e).X i') := by
  obtain ⟨_, ⟨f⟩⟩ | _ := K.nonempty_extend_X_linearEquiv_or_subsingleton e i'
  exacts [.of_equiv f, inferInstance]

/-- The terms of the extension of a complex of flat modules are flat. This is not an
instance: as an instance it makes the search for flatness of terms of other complexes time out. -/
theorem flat_extend_X {R : Type*} [CommRing R] (K : HomologicalComplex (ModuleCat R) c)
    [∀ i, Module.Flat R (K.X i)] (i' : ι') : Module.Flat R ((K.extend e).X i') := by
  obtain ⟨_, ⟨f⟩⟩ | _ := K.nonempty_extend_X_linearEquiv_or_subsingleton e i'
  exacts [.of_linearEquiv f.symm, inferInstance]

/-- The terms of the extension of a complex of free modules are free. -/
instance free_extend_X [∀ i, Module.Free R (K.X i)] (i' : ι') :
    Module.Free R ((K.extend e).X i') := by
  obtain ⟨_, ⟨f⟩⟩ | _ := K.nonempty_extend_X_linearEquiv_or_subsingleton e i'
  exacts [.of_equiv f, inferInstance]

/-- The identification of the homology of a complex of modules with that of its extension sends
the class of a cycle `x` to the class of `x`, regarded as an element of the extended complex. -/
lemma extendHomologyIso_inv_homologyπ_moduleCatCyclesMk {j : ι} {j' : ι'} (hj' : e.f j = j')
    (x : K.X j) (k : ι) (hk : c.next j = k) (hx : K.d j k x = 0) (k' : ι')
    (hk' : c'.next j' = k') (hx' : (K.extend e).d j' k' ((K.extendXIso e hj').inv x) = 0) :
    (K.extendHomologyIso e hj').inv ((K.homologyπ j) (K.moduleCatCyclesMk x k hk hx)) =
      ((K.extend e).homologyπ j') ((K.extend e).moduleCatCyclesMk _ k' hk' hx') := by
  rw [← ModuleCat.comp_apply, homologyπ_extendHomologyIso_inv, ModuleCat.comp_apply]
  congr 1
  apply moduleCat_iCycles_injective
  rw [← ModuleCat.comp_apply, extendCyclesIso_inv_iCycles, ModuleCat.comp_apply,
    iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]

/-- A kernel representative in a complex, regarded as a kernel representative in its extension
by zero. -/
noncomputable def extendKerCycle {j : ι} {j' : ι'} (hj : e.f j = j') {k : ι} {k' : ι'}
    (hk : c.next j = k) (z : LinearMap.ker (K.d j k).hom) :
    LinearMap.ker ((K.extend e).d j' k').hom :=
  (K.extend e).moduleCatCyclesToKer j' k'
    ((K.extendCyclesIso e hj).inv (K.moduleCatCyclesMk z.val k hk
      (LinearMap.mem_ker.mp z.property)))

/-- The transported cycle has the original value under the extension identification. -/
@[simp]
lemma extendKerCycle_val {j : ι} {j' : ι'} (hj : e.f j = j') {k : ι} {k' : ι'}
    (hk : c.next j = k) (z : LinearMap.ker (K.d j k).hom) :
    (K.extendKerCycle (k' := k') e hj hk z).val = (K.extendXIso e hj).inv z.val := by
  rw [extendKerCycle, coe_moduleCatCyclesToKer, ← ModuleCat.comp_apply,
    extendCyclesIso_inv_iCycles, ModuleCat.comp_apply,
    iCycles_moduleCatCyclesMk]

/-- The kernel representative transported along extension by zero represents the transported
homology class. -/
lemma extendHomologyIso_inv_moduleCatKerHomologyClass {j : ι} {j' : ι'} (hj : e.f j = j')
    {k : ι} {k' : ι'} (hk : c.next j = k) (hk' : c'.next j' = k')
    (z : LinearMap.ker (K.d j k).hom) :
    (K.extendHomologyIso e hj).inv (K.moduleCatKerHomologyClass hk z) =
      (K.extend e).moduleCatKerHomologyClass hk' (K.extendKerCycle e hj hk z) := by
  have hz := LinearMap.mem_ker.mp (K.extendKerCycle (k' := k') e hj hk z).property
  rw [extendKerCycle_val] at hz
  simpa only [moduleCatKerHomologyClass_apply, extendKerCycle_val] using
    K.extendHomologyIso_inv_homologyπ_moduleCatCyclesMk e hj z.val _ hk z.property _ hk' hz

end HomologicalComplex

namespace TauCeti

/-- The ranks `k` of a based chain complex indexed by `ℕ`, extended by zero to the negative
integers. These are the ranks of its extension to `ℤ` along
`ComplexShape.embeddingDownNatDownInt`, in the bases `ChainComplex.extendBasis`. Its body is
exposed so that in degree `n ≥ 0` it is `k n` definitionally, which types the basis
`ChainComplex.extendBasis` in that degree. -/
@[expose, reducible] def extendRank (k : ℕ → ℕ) : ℤ → ℕ
  | .ofNat n => k n
  | .negSucc _ => 0

lemma extendRank_natCast (k : ℕ → ℕ) (n : ℕ) : extendRank k n = k n :=
  (rfl)

lemma extendRank_of_neg (k : ℕ → ℕ) {i : ℤ} (hi : i < 0) : extendRank k i = 0 := by
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hi.le
  cases m with
  | zero => simp at hi
  | succ m => rfl

end TauCeti

namespace ChainComplex

open ComplexShape TauCeti

variable {R : Type*} [Ring R] (K : ChainComplex (ModuleCat R) ℕ) {k : ℕ → ℕ}
  (b : ∀ n, Basis (Fin (k n)) R (K.X n))

/-- Bases `b n` of the terms of a chain complex of modules indexed by `ℕ` give bases of its
extension by zero to `ℤ` along `ComplexShape.embeddingDownNatDownInt`: in degree `n ≥ 0` the basis
`b n`, transported along `HomologicalComplex.extendXIso`, and the empty basis of the zero module
in negative degrees. -/
noncomputable def extendBasis :
    ∀ i : ℤ, Basis (Fin (extendRank k i)) R ((K.extend embeddingDownNatDownInt).X i)
  | .ofNat n =>
    (b n).map
      (K.extendXIso embeddingDownNatDownInt (embeddingDownNatDownInt_f n)).toLinearEquiv.symm
  | .negSucc m =>
    haveI := ModuleCat.subsingleton_of_isZero
      (K.isZero_extend_embeddingDownNatDownInt_X (Int.negSucc_lt_zero m))
    Basis.empty (ι := Fin 0) _

/-- In degree `n ≥ 0`, the basis `ChainComplex.extendBasis` is the basis `b n`, transported along
`HomologicalComplex.extendXIso`. -/
lemma extendBasis_natCast_apply (n : ℕ) (j : Fin (extendRank k n)) :
    K.extendBasis b n j =
      (K.extendXIso embeddingDownNatDownInt (embeddingDownNatDownInt_f n)).inv.hom (b n j) :=
  (rfl)

/-- The coordinates of a vector of the extension in degree `n ≥ 0`, in the basis
`ChainComplex.extendBasis`, are the coordinates in the basis `b n` of the corresponding vector of
`K`. -/
lemma extendBasis_natCast_repr (n : ℕ) (x : (K.extend embeddingDownNatDownInt).X n) :
    (K.extendBasis b n).repr x =
      (b n).repr
        ((K.extendXIso embeddingDownNatDownInt (embeddingDownNatDownInt_f n)).hom.hom x) :=
  (rfl)

/-- The differential of the extension sends a basis vector of `ChainComplex.extendBasis` in degree
`i ≥ 0` to the vector whose coordinates in degree `j ≥ 0` are those of the image of the
corresponding basis vector under the differential of `K`. -/
theorem extendBasis_repr_extend_d (i j : ℕ) (q : Fin (extendRank k i)) :
    (K.extendBasis b j).repr ((K.extend embeddingDownNatDownInt).d i j (K.extendBasis b i q)) =
      (b j).repr (K.d i j (b i q)) := by
  rw [K.extend_d_eq embeddingDownNatDownInt (embeddingDownNatDownInt_f i)
    (embeddingDownNatDownInt_f j), extendBasis_natCast_apply, extendBasis_natCast_repr]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [ModuleCat.hom_inv_apply, ModuleCat.hom_inv_apply]

omit [Ring R] in
/-- **The extension to `ℤ` keeps the matrices of the differentials**: in the bases
`ChainComplex.extendBasis`, the differential of the extension from degree `i` to degree `j` has
the matrix of the differential of `K` in the bases `b i` and `b j`. -/
theorem toMatrix_extend_d {R : Type*} [CommRing R] (K : ChainComplex (ModuleCat R) ℕ)
    (b : ∀ n, Basis (Fin (k n)) R (K.X n)) (i j : ℕ) :
    LinearMap.toMatrix (K.extendBasis b i) (K.extendBasis b j)
        ((K.extend embeddingDownNatDownInt).d i j).hom =
      LinearMap.toMatrix (b i) (b j) (K.d i j).hom := by
  ext p q
  simp only [LinearMap.toMatrix_apply]
  exact congrArg (· p) (K.extendBasis_repr_extend_d b i j q)

end ChainComplex
