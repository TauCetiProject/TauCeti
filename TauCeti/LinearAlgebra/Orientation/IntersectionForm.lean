/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.LinearAlgebra.Determinant.Cons
public import TauCeti.LinearAlgebra.Orientation.Basis
public import TauCeti.LinearAlgebra.PerfectPairing.Determinant
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The intersection form of an oriented rank-two lattice

Let `M` be a free `ℤ`-module of rank two with an orientation `o : Orientation ℤ M (Fin 2)`. Any two
positively oriented bases `e`, `e'` of `M` have the same determinant form `e.det = e'.det`, since
the change of basis is a positive unit of `ℤ`, that is `1`. The resulting alternating form is the
*intersection form* `a · b = o.intersectionForm a b` of `o`, the determinant pairing
`(a, b) ↦ e.det ![a, b]` of any positive basis `e`: in its coordinates it is `a₀ b₁ - a₁ b₀`.
Alternation and perfectness are those of the determinant pairing of a basis of rank two
(`AlternatingMap.isAlt_toBilinMap`, `Module.Basis.isPerfPair_toBilinMap_det`).

The construction, the determinant form of a positively oriented basis, shown independent of the
choice of such basis, follows Mathlib's `Orientation.volumeForm` and its characterization
`Orientation.volumeForm_robust` on an oriented real inner product space, with positive bases in
place of positive orthonormal bases. In rank two it is the integral counterpart of Mathlib's
`Orientation.areaForm` on an oriented real inner product plane, with no metric needed.

The motivating example is the first homology `H₁(T; ℤ)` of an oriented two-torus `T`, where an
orientation is a fundamental class `[T]` generating `H₂(T; ℤ) ≅ ⋀² H₁(T; ℤ)` and `a · b` is the
algebraic intersection number of curves of classes `a` and `b`, defined by `a ∧ b = (a · b) [T]`.
The results below are the linear algebra of this
pairing used for slopes on boundary tori of `3`-manifolds: section classes `s` of a fibre class
`h`, with `s · h = 1`, and the change `s ↦ s + n h` of section.

## Main definitions

* `Orientation.intersectionForm`: the intersection form of an orientation of a rank-two
  `ℤ`-module, the determinant form of any positively oriented basis. It is `0` when `M` has no
  basis indexed by `Fin 2`.
* `Orientation.sectionBasis`: for `s · h = 1`, the positively oriented basis `(s, h)`.

## Main results

* `Orientation.intersectionForm_eq_toBilinMap_det`: for a positive basis `e`, the form is the
  determinant pairing `e.det.toMultilinearMap.toBilinMap`.
* `Orientation.intersectionForm_apply_of_orientation_eq`: in a positive basis `e`, the form is
  `a₀ b₁ - a₁ b₀`; `Orientation.intersectionForm_apply_eq_det` writes it as `e.det ![a, b]`.
* `Orientation.toMatrix₂_intersectionForm`: its Gram matrix in a positive basis is
  `!![0, 1; -1, 0]`.
* `Orientation.intersectionForm_self`, `Orientation.intersectionForm_swap`: it is alternating and
  antisymmetric.
* `Orientation.bijective_intersectionForm`: it is unimodular, `M ≃ Dual ℤ M`; in particular every
  primitive class `h` has a section class `s`, with `s · h = 1`
  (`Orientation.exists_intersectionForm_eq_one`).
* `Orientation.intersectionForm_neg_orientation`: reversing the orientation negates it.
* `Orientation.intersectionForm_map`: it is natural in linear equivalences.
* `LinearMap.IsAlt.compl₁₂_self_eq_det_smul`, applied to `Orientation.isAlt_intersectionForm`:
  an endomorphism `f` multiplies it by `det f`, the degree `±1` of `f` when `f` is an
  automorphism.
* `Orientation.intersectionForm_smul_eq_sub`: the rank-two Cramer identity
  `(a · b) v = (v · b) a - (v · a) b`, from `Module.Basis.det_vecCons_fin_two_smul_eq_sub`.
* `Orientation.eq_add_smul_of_intersectionForm_eq_one`: two classes `s`, `s'` with
  `s · h = s' · h = 1` differ by `n h` with `n = s · s'`.
* `Orientation.map_eq_iff_intersectionForm_eq_one`: a linear equivalence carries `o` to `o'`
  exactly when it carries a pair with `s · h = 1` to a pair with intersection number one for `o'`.

## References

* D. Rolfsen, *Knots and Links*, Chapter 9 (slopes, intersection numbers on the torus).
* W. D. Neumann, F. Raymond, *Seifert manifolds, plumbing, μ-invariant and orientation reversing
  maps*, Lecture Notes in Math. 664 (1978), for the section-class conventions.
-/

public section

open Module

namespace Orientation

variable {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]

open Classical in
/-- The **intersection form** `a · b` of an orientation `o` of a rank-two `ℤ`-module `M`: the
determinant form `(a, b) ↦ e.det ![a, b]` of any positively oriented basis `e` of `M`
(`Orientation.intersectionForm_eq_toBilinMap_det`), so `a · b = a₀ b₁ - a₁ b₀` in the coordinates
of `e` (`Orientation.intersectionForm_apply_of_orientation_eq`). It does not depend on the positive
basis, by `Module.Basis.det_eq_of_orientation_eq`. When `M` has no basis indexed by `Fin 2` the
form is `0`. For the first homology of an oriented torus it is the algebraic intersection pairing
of curves. -/
noncomputable def intersectionForm (o : Orientation ℤ M (Fin 2)) : LinearMap.BilinForm ℤ M :=
  if h : Nonempty (Basis (Fin 2) ℤ M) then
    (h.some.adjustToOrientation o).det.toMultilinearMap.toBilinMap
  else 0

variable (o : Orientation ℤ M (Fin 2))

/-- The intersection form vanishes on a module with no basis indexed by `Fin 2`. -/
theorem intersectionForm_of_isEmpty (h : IsEmpty (Basis (Fin 2) ℤ M)) : o.intersectionForm = 0 := by
  simp [intersectionForm, not_nonempty_iff.2 h]

/-- **The intersection form is the determinant pairing of a positive basis.** If `e` is a
positively oriented basis, then `o.intersectionForm` is the pairing `(a, b) ↦ e.det ![a, b]`. -/
theorem intersectionForm_eq_toBilinMap_det {e : Basis (Fin 2) ℤ M} (he : e.orientation = o) :
    o.intersectionForm = e.det.toMultilinearMap.toBilinMap := by
  have h : Nonempty (Basis (Fin 2) ℤ M) := ⟨e⟩
  simp only [intersectionForm, h, dite_true]
  rw [Basis.det_eq_of_orientation_eq (b := e) (by rw [he, Basis.orientation_adjustToOrientation])]

/-- The intersection form in a positive basis `e` is the determinant form `e.det`. -/
theorem intersectionForm_apply_eq_det {e : Basis (Fin 2) ℤ M} (he : e.orientation = o) (a b : M) :
    o.intersectionForm a b = e.det ![a, b] := by
  rw [o.intersectionForm_eq_toBilinMap_det he, MultilinearMap.toBilinMap_apply]
  rfl

/-- **The intersection form in a positive basis.** If `e` is a positively oriented basis, then
`a · b = a₀ b₁ - a₁ b₀` in the coordinates of `e`. -/
theorem intersectionForm_apply_of_orientation_eq {e : Basis (Fin 2) ℤ M} (he : e.orientation = o)
    (a b : M) : o.intersectionForm a b = e.repr a 0 * e.repr b 1 - e.repr a 1 * e.repr b 0 := by
  rw [o.intersectionForm_apply_eq_det he, e.det_vecCons_fin_two]

/-- A positively oriented basis `(e₀, e₁)` has intersection number `e₀ · e₁ = 1`. -/
theorem intersectionForm_basis {e : Basis (Fin 2) ℤ M} (he : e.orientation = o) :
    o.intersectionForm (e 0) (e 1) = 1 := by
  simp [o.intersectionForm_apply_of_orientation_eq he]

/-- The Gram matrix of the intersection form in a positively oriented basis is the standard
symplectic matrix `!![0, 1; -1, 0]`. -/
theorem toMatrix₂_intersectionForm {e : Basis (Fin 2) ℤ M} (he : e.orientation = o) :
    LinearMap.toMatrix₂ e e o.intersectionForm = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix₂_apply, o.intersectionForm_apply_of_orientation_eq he]

/-- The intersection form is alternating, as the determinant pairing of a positive basis is
(`AlternatingMap.isAlt_toBilinMap`). -/
theorem isAlt_intersectionForm : o.intersectionForm.IsAlt := by
  rcases isEmpty_or_nonempty (Basis (Fin 2) ℤ M) with h | h
  · simp [o.intersectionForm_of_isEmpty h]
  · obtain ⟨e, he⟩ := o.exists_basis_orientation_eq h
    rw [o.intersectionForm_eq_toBilinMap_det he]
    exact AlternatingMap.isAlt_toBilinMap _

/-- Every class has intersection number zero with itself. -/
@[simp]
theorem intersectionForm_self (a : M) : o.intersectionForm a a = 0 :=
  o.isAlt_intersectionForm a

/-- The intersection form is antisymmetric: `b · a = -(a · b)`. -/
theorem intersectionForm_swap (a b : M) : o.intersectionForm b a = -o.intersectionForm a b :=
  (LinearMap.IsAlt.neg o.isAlt_intersectionForm a b).symm

/-- **Unimodularity.** On a free `ℤ`-module of rank two, `a ↦ (a · -)` is a bijection from `M` to
its dual: every linear functional is `a · -` for exactly one `a`. This is the perfectness of the
determinant pairing of a positive basis (`Module.Basis.isPerfPair_toBilinMap_det`). -/
theorem bijective_intersectionForm [Module.Free ℤ M] (hM : finrank ℤ M = 2) :
    Function.Bijective o.intersectionForm := by
  have : Module.Finite ℤ M := Module.finite_of_finrank_eq_succ hM
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq ⟨Module.finBasisOfFinrankEq ℤ M hM⟩
  rw [o.intersectionForm_eq_toBilinMap_det he]
  exact LinearMap.IsPerfPair.bijective_left _

/-- **Section classes exist.** On a free `ℤ`-module of rank two, every primitive class `h` has a
section class: some `s` with `s · h = 1`. -/
theorem exists_intersectionForm_eq_one [Module.Free ℤ M] (hM : finrank ℤ M = 2) {h : M}
    (hh : TauCeti.IsPrimitive h) : ∃ s, o.intersectionForm s h = 1 := by
  -- Work with the canonical `ℤ`-module structure, through which primitivity is defined.
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.1 hh
  obtain ⟨s, hs⟩ := (o.bijective_intersectionForm hM).2 f
  exact ⟨s, by rw [hs, hf]⟩

/-- **Reversing the orientation negates the intersection form.** -/
@[simp]
theorem intersectionForm_neg_orientation : (-o).intersectionForm = -o.intersectionForm := by
  rcases isEmpty_or_nonempty (Basis (Fin 2) ℤ M) with h | h
  · simp [o.intersectionForm_of_isEmpty h, (-o).intersectionForm_of_isEmpty h]
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq h
  have he' := e.orientation_neg_single 0
  rw [he] at he'
  ext a b
  rw [(-o).intersectionForm_apply_eq_det he', LinearMap.neg_apply, LinearMap.neg_apply,
    o.intersectionForm_apply_eq_det he, Basis.det_unitsSMul]
  simp [Fin.prod_univ_two]

/-- A basis has orientation `o` exactly when its ordered vectors have intersection number one. -/
theorem orientation_eq_iff_intersectionForm_basis_eq_one (e : Basis (Fin 2) ℤ M) :
    e.orientation = o ↔ o.intersectionForm (e 0) (e 1) = 1 := by
  refine ⟨o.intersectionForm_basis, fun h ↦ ?_⟩
  rcases e.orientation_eq_or_eq_neg o with he | he
  · exact he.symm
  · rw [he, intersectionForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply,
      e.orientation.intersectionForm_basis rfl] at h
    omega

/-- **Naturality.** A linear equivalence `f : M ≃ N` carries the intersection form of `o` to that
of the transported orientation: `f a · f b = a · b`. -/
@[simp]
theorem intersectionForm_map (f : M ≃ₗ[ℤ] N) (a b : M) :
    (o.map (Fin 2) f).intersectionForm (f a) (f b) = o.intersectionForm a b := by
  rcases isEmpty_or_nonempty (Basis (Fin 2) ℤ M) with h | h
  · have hN : IsEmpty (Basis (Fin 2) ℤ N) := ⟨fun e ↦ h.false (e.map f.symm)⟩
    simp [o.intersectionForm_of_isEmpty h, (o.map (Fin 2) f).intersectionForm_of_isEmpty hN]
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq h
  have hf : (e.map f).orientation = o.map (Fin 2) f := by rw [e.orientation_map, he]
  rw [(o.map (Fin 2) f).intersectionForm_apply_of_orientation_eq hf,
    o.intersectionForm_apply_of_orientation_eq he]
  simp

/-- **The rank-two Cramer identity.** For all classes `a`, `b`, `v`,
`(a · b) v = (v · b) a - (v · a) b`. When `a · b = 1`, it expresses `v` in the basis `(a, b)`. This
is `Module.Basis.det_vecCons_fin_two_smul_eq_sub` for a positive basis. -/
theorem intersectionForm_smul_eq_sub (a b v : M) :
    o.intersectionForm a b • v =
      o.intersectionForm v b • a - o.intersectionForm v a • b := by
  rcases isEmpty_or_nonempty (Basis (Fin 2) ℤ M) with h | h
  · simp [o.intersectionForm_of_isEmpty h]
  -- Work with the canonical `ℤ`-module structure, whose scalar action is that of the statement.
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  obtain ⟨e, he⟩ := o.exists_basis_orientation_eq h
  simp only [o.intersectionForm_apply_eq_det he]
  exact e.det_vecCons_fin_two_smul_eq_sub a b v

/-- A class `s` with `s · h = 1` is primitive. -/
theorem isPrimitive_of_intersectionForm_eq_one_left {s h : M} (hsh : o.intersectionForm s h = 1) :
    TauCeti.IsPrimitive s :=
  TauCeti.isPrimitive_def.2 ⟨(o.intersectionForm.flip h : M →+ ℤ).toIntLinearMap, by simpa⟩

/-- A class `h` with `s · h = 1` for some `s` is primitive. -/
theorem isPrimitive_of_intersectionForm_eq_one_right {s h : M}
    (hsh : o.intersectionForm s h = 1) : TauCeti.IsPrimitive h :=
  TauCeti.isPrimitive_def.2 ⟨(o.intersectionForm s : M →+ ℤ).toIntLinearMap, by simpa⟩

/-- **Section classes form a torsor.** If `s · h = 1` and `s' · h = 1`, then `s' = s + n h` with
`n = s · s'`. Conversely `(s + n h) · h = s · h` for every `n`, by `intersectionForm_self`. -/
theorem eq_add_smul_of_intersectionForm_eq_one {s s' h : M} (hs : o.intersectionForm s h = 1)
    (hs' : o.intersectionForm s' h = 1) : s' = s + o.intersectionForm s s' • h := by
  have := o.intersectionForm_smul_eq_sub s h s'
  simpa [hs, hs', o.intersectionForm_swap s s', sub_eq_add_neg] using this

variable {o} in
/-- **The basis of a section class and the fibre.** If `s · h = 1`, then `(s, h)` is a basis of
`M`: by the rank-two Cramer identity `Orientation.intersectionForm_smul_eq_sub`, a class `m` is
`(m · h) s - (m · s) h`. Its orientation is `o` (`Orientation.orientation_sectionBasis`). -/
noncomputable def sectionBasis {s h : M} (hsh : o.intersectionForm s h = 1) : Basis (Fin 2) ℤ M :=
  .mk (v := ![s, h])
    (o.isAlt_intersectionForm.linearIndependent_pair_of_mem_nonZeroDivisors
      (by rw [hsh]; exact one_mem _))
    fun m _ ↦ by
      -- The Cramer identity is stated for the canonical `ℤ`-module structure.
      obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
      rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
      refine ⟨o.intersectionForm m h, -o.intersectionForm m s, ?_⟩
      simpa [hsh, neg_smul, ← sub_eq_add_neg] using (o.intersectionForm_smul_eq_sub s h m).symm

section sectionBasis

variable {o} {s h : M} (hsh : o.intersectionForm s h = 1)

/-- The first vector of the basis of a section class and the fibre is the section class. -/
@[simp]
theorem sectionBasis_zero : sectionBasis hsh 0 = s := by
  simp [sectionBasis]

/-- The second vector of the basis of a section class and the fibre is the fibre class. -/
@[simp]
theorem sectionBasis_one : sectionBasis hsh 1 = h := by
  simp [sectionBasis]

/-- The basis of a section class and the fibre is positively oriented. -/
@[simp]
theorem orientation_sectionBasis : (sectionBasis hsh).orientation = o :=
  (o.orientation_eq_iff_intersectionForm_basis_eq_one _).2 (by simpa using hsh)

end sectionBasis

/-- **An orientation is detected by a section class.** If `s · h = 1` for `o`, a linear
equivalence `f : M ≃ N` carries `o` to an orientation `o'` of `N` exactly when `f s · f h = 1` for
`o'`. -/
theorem map_eq_iff_intersectionForm_eq_one (f : M ≃ₗ[ℤ] N) {s h : M}
    (hsh : o.intersectionForm s h = 1) (o' : Orientation ℤ N (Fin 2)) :
    o.map (Fin 2) f = o' ↔ o'.intersectionForm (f s) (f h) = 1 := by
  rw [← orientation_sectionBasis hsh, ← Basis.orientation_map,
    o'.orientation_eq_iff_intersectionForm_basis_eq_one]
  simp

end Orientation
