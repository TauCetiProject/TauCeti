/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GraphAutomorphism
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# The type-A graph automorphism on the special linear group

The signed reverse-inverse-transpose automorphism of `GL_{r+1}` preserves determinant one. This
file restricts it to an involutive automorphism of `SL_{r+1}`. Its matrix formula is inherited
from `TauCeti.typeAGraphAutomorphism`, so the conjugating signs still make the action on the
standard type-A pinning sign-free.

## Main declarations

* `Matrix.SpecialLinearGroup.typeAGraphAutomorphism`: signed reverse inverse transpose on
  `SL_{r+1}`.
* `Matrix.SpecialLinearGroup.toGL_typeAGraphAutomorphism`: compatibility with the ambient
  automorphism of `GL_{r+1}`.
* `Matrix.SpecialLinearGroup.coe_typeAGraphAutomorphism`: the matrix `Q (adj g)ᵀ Qᵀ` of the
  graph automorphism.
* `Matrix.SpecialLinearGroup.typeAGraphAutomorphism_transvection_of_ne`: its action on every
  root subgroup.
* `Matrix.SpecialLinearGroup.typeAGraphAutomorphism_typeAGraphAutomorphism` and
  `Matrix.SpecialLinearGroup.typeAGraphAutomorphism_mul_self`: the involution equations.
* `Matrix.SpecialLinearGroup.typeAGraphAutomorphism_comp_map_comp_self`: twisting an entrywise
  ring endomorphism by the graph automorphism and squaring gives the entrywise square.
* `Matrix.SpecialLinearGroup.typeAGraphAutomorphism_eq_inv_of_mem_center`: the graph automorphism
  inverts the centre of `SL_{r+1}`.
* `Matrix.SpecialLinearGroup.typeAGraphAutomorphism_ne_conj`: over a nontrivial ring the graph
  automorphism of `SL₃` is outer; conjugation preserves traces, while it sends a matrix of
  trace `1` to one of trace `0`.
* `Matrix.SpecialLinearGroup.typeAGraphAction`: the action of `C₂ = Multiplicative (ZMod 2)` on
  `SL_{r+1}` whose generator acts by the graph automorphism, for semidirect products
  `SL_{r+1} ⋊ C₂`.

## References

* R. W. Carter, *Simple Groups of Lie Type*, Chapter 12.
* R. Steinberg, *Lectures on Chevalley Groups*, §3.
-/

public section

namespace Matrix.SpecialLinearGroup

universe u

variable (r : ℕ) (A : Type u) [CommRing A]

/-- Signed reverse inverse transpose preserves determinant one. -/
private theorem typeAGraphAutomorphism_det_eq_one
    (g : Matrix.SpecialLinearGroup (Fin (r + 1)) A) :
    Matrix.det
      (TauCeti.typeAGraphAutomorphism r A (Matrix.SpecialLinearGroup.toGL g) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) A) = 1 := by
  have hInv : Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.inverseTranspose
        (Matrix.SpecialLinearGroup.toGL g)) = 1 := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.GeneralLinearGroup.coe_inverseTranspose, Matrix.det_transpose]
    have hdet := congrArg Units.val
      (map_inv Matrix.GeneralLinearGroup.det
        (Matrix.SpecialLinearGroup.toGL g))
    simpa only [Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.SpecialLinearGroup.coeToGL_det, inv_one, Units.val_one] using hdet
  have h : Matrix.GeneralLinearGroup.det
      (TauCeti.typeAGraphAutomorphism r A
        (Matrix.SpecialLinearGroup.toGL g)) = 1 := by
    rw [TauCeti.typeAGraphAutomorphism_apply, map_mul, map_mul, hInv, map_inv]
    simp only [mul_one, mul_inv_cancel]
  simpa only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one] using
    congrArg Units.val h

/-- Restrict the signed general-linear graph involution to determinant-one matrices. -/
private noncomputable def typeAGraphAutomorphismToSL
    (g : Matrix.SpecialLinearGroup (Fin (r + 1)) A) :
    Matrix.SpecialLinearGroup (Fin (r + 1)) A :=
  ⟨TauCeti.typeAGraphAutomorphism r A (Matrix.SpecialLinearGroup.toGL g),
    typeAGraphAutomorphism_det_eq_one r A g⟩

private theorem toGL_typeAGraphAutomorphismToSL
    (g : Matrix.SpecialLinearGroup (Fin (r + 1)) A) :
    Matrix.SpecialLinearGroup.toGL (typeAGraphAutomorphismToSL r A g) =
      TauCeti.typeAGraphAutomorphism r A (Matrix.SpecialLinearGroup.toGL g) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

/-- **The signed reverse-inverse-transpose automorphism of `SL_{r+1}`.** This is the restriction
of `TauCeti.typeAGraphAutomorphism` from the general linear group to determinant-one matrices. -/
noncomputable def typeAGraphAutomorphism :
    Matrix.SpecialLinearGroup (Fin (r + 1)) A ≃*
      Matrix.SpecialLinearGroup (Fin (r + 1)) A where
  toFun := typeAGraphAutomorphismToSL r A
  invFun := typeAGraphAutomorphismToSL r A
  left_inv g := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_typeAGraphAutomorphismToSL, toGL_typeAGraphAutomorphismToSL]
    exact TauCeti.typeAGraphAutomorphism_typeAGraphAutomorphism r
      (Matrix.SpecialLinearGroup.toGL g)
  right_inv g := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_typeAGraphAutomorphismToSL, toGL_typeAGraphAutomorphismToSL]
    exact TauCeti.typeAGraphAutomorphism_typeAGraphAutomorphism r
      (Matrix.SpecialLinearGroup.toGL g)
  map_mul' g h := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    rw [toGL_typeAGraphAutomorphismToSL]
    rw [map_mul Matrix.SpecialLinearGroup.toGL
      (typeAGraphAutomorphismToSL r A g) (typeAGraphAutomorphismToSL r A h)]
    rw [toGL_typeAGraphAutomorphismToSL, toGL_typeAGraphAutomorphismToSL]
    rw [map_mul Matrix.SpecialLinearGroup.toGL g h]
    exact map_mul (TauCeti.typeAGraphAutomorphism r A) _ _

/-- The special-linear graph automorphism restricts the ambient general-linear graph
automorphism. -/
@[simp]
theorem toGL_typeAGraphAutomorphism
    (g : Matrix.SpecialLinearGroup (Fin (r + 1)) A) :
    Matrix.SpecialLinearGroup.toGL (typeAGraphAutomorphism r A g) =
      TauCeti.typeAGraphAutomorphism r A (Matrix.SpecialLinearGroup.toGL g) :=
  toGL_typeAGraphAutomorphismToSL r A g

variable {A} in
/-- The matrix of the special-linear graph automorphism is `Q (adj g)ᵀ Qᵀ`, where
`Q = TauCeti.typeAGraphConjugator r A` is the signed reversal matrix: in `SL` the inverse is the
adjugate, and `Q⁻¹ = Qᵀ`. -/
theorem coe_typeAGraphAutomorphism (g : Matrix.SpecialLinearGroup (Fin (r + 1)) A) :
    (typeAGraphAutomorphism r A g : Matrix (Fin (r + 1)) (Fin (r + 1)) A) =
      (TauCeti.typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A) *
        (g : Matrix _ _ A).adjugateᵀ *
        (TauCeti.typeAGraphConjugator r A : Matrix (Fin (r + 1)) (Fin (r + 1)) A)ᵀ := by
  rw [← coe_GL_coe_matrix, toGL_typeAGraphAutomorphism,
    ← TauCeti.typeAGraphConjugator_inv_eq_transpose]
  simp [TauCeti.typeAGraphAutomorphism_apply, Matrix.inv_def]

/-- The special-linear graph automorphism sends the transvection at `ε_i - ε_j` to the
transvection at `ε_{rev j} - ε_{rev i}`, with the sign from the signed conjugator. -/
@[simp]
theorem typeAGraphAutomorphism_transvection_of_ne {i j : Fin (r + 1)}
    (hij : i ≠ j) (c : A) :
    typeAGraphAutomorphism r A (transvection hij c) =
      transvection (Fin.rev_injective.ne hij.symm)
        ((-1 : A) ^ ((i : ℕ) + (j : ℕ) + 1) * c) := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [toGL_typeAGraphAutomorphism, TauCeti.toGL_transvection_eq_transvectionUnit,
    TauCeti.typeAGraphAutomorphism_transvectionUnit_of_ne,
    TauCeti.toGL_transvection_eq_transvectionUnit]

/-- The special-linear graph automorphism reverses the positive simple-root transvections without
changing their parameters. -/
theorem typeAGraphAutomorphism_transvection (i : Fin r) (c : A) :
    typeAGraphAutomorphism r A
        (transvection (Fin.castSucc_lt_succ (i := i)).ne c) =
      transvection (Fin.castSucc_lt_succ (i := i.rev)).ne c := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [toGL_typeAGraphAutomorphism, TauCeti.toGL_transvection_eq_transvectionUnit,
    TauCeti.toGL_transvection_eq_transvectionUnit]
  exact TauCeti.typeAGraphAutomorphism_transvectionUnit r i c

/-- The special-linear graph automorphism reverses the negative simple-root transvections without
changing their parameters. -/
theorem typeAGraphAutomorphism_transvection_lower (i : Fin r) (c : A) :
    typeAGraphAutomorphism r A
        (transvection (Fin.castSucc_lt_succ (i := i)).ne' c) =
      transvection (Fin.castSucc_lt_succ (i := i.rev)).ne' c := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  rw [toGL_typeAGraphAutomorphism, TauCeti.toGL_transvection_eq_transvectionUnit,
    TauCeti.toGL_transvection_eq_transvectionUnit]
  exact TauCeti.typeAGraphAutomorphism_transvectionUnit_lower r i c

/-- Applying the special-linear type-`A` graph automorphism twice is the identity. -/
@[simp]
theorem typeAGraphAutomorphism_typeAGraphAutomorphism
    (g : Matrix.SpecialLinearGroup (Fin (r + 1)) A) :
    typeAGraphAutomorphism r A (typeAGraphAutomorphism r A g) = g :=
  (typeAGraphAutomorphism r A).left_inv g

/-- The special-linear type-`A` graph automorphism has order dividing two. -/
@[simp]
theorem typeAGraphAutomorphism_mul_self :
    typeAGraphAutomorphism r A * typeAGraphAutomorphism r A = 1 := by
  apply DFunLike.ext _ _
  intro g
  exact typeAGraphAutomorphism_typeAGraphAutomorphism r A g

/-- **The action of `C₂` on `SL_{r+1}` through the graph automorphism**: the generator
`ofAdd 1` of `C₂ = Multiplicative (ZMod 2)` acts by
`Matrix.SpecialLinearGroup.typeAGraphAutomorphism`. It is the action defining the semidirect
product `SL_{r+1} ⋊ C₂`. -/
noncomputable def typeAGraphAction :
    Multiplicative (ZMod 2) →* MulAut (Matrix.SpecialLinearGroup (Fin (r + 1)) A) :=
  (TauCeti.zmodMonoidHomEquiv 2 _).symm
    ⟨typeAGraphAutomorphism r A, by rw [sq, typeAGraphAutomorphism_mul_self]⟩

/-- The generator of `C₂` acts on `SL_{r+1}` by the graph automorphism. -/
@[simp]
theorem typeAGraphAction_ofAdd_one :
    typeAGraphAction r A (.ofAdd 1) = typeAGraphAutomorphism r A :=
  TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one _

variable {A} in
/-- The signed type-A graph automorphism commutes with entrywise ring maps. -/
@[simp]
theorem map_typeAGraphAutomorphism {B : Type*} [CommRing B] (f : A →+* B)
    (g : Matrix.SpecialLinearGroup (Fin (r + 1)) A) :
    map f (typeAGraphAutomorphism r A g) = typeAGraphAutomorphism r B (map f g) := by
  apply toGL_injective
  rw [toGL_map, toGL_typeAGraphAutomorphism, toGL_typeAGraphAutomorphism, toGL_map]
  exact TauCeti.map_typeAGraphAutomorphism f r (toGL g)

variable {A} in
/-- **The square of a graph-twisted entrywise ring endomorphism is the entrywise square.** Since
the graph automorphism is an involution commuting with entrywise ring maps, applying
`g ↦ θ (g.map σ)` twice is `g ↦ g.map (σ ∘ σ)`. For `σ` the `q`-power Frobenius this is the
relation that the square of the Steinberg map of `²A_r(q)` is the `q²`-power Frobenius. -/
theorem typeAGraphAutomorphism_comp_map_comp_self (σ : A →+* A) :
    ((typeAGraphAutomorphism r A : SpecialLinearGroup (Fin (r + 1)) A →*
          SpecialLinearGroup (Fin (r + 1)) A).comp (map σ)).comp
        ((typeAGraphAutomorphism r A : SpecialLinearGroup (Fin (r + 1)) A →*
          SpecialLinearGroup (Fin (r + 1)) A).comp (map σ)) =
      map (σ.comp σ) := by
  refine MonoidHom.ext fun g ↦ ?_
  simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, map_typeAGraphAutomorphism,
    typeAGraphAutomorphism_typeAGraphAutomorphism]
  rw [← MonoidHom.comp_apply (map σ), map_comp_map]

end Matrix.SpecialLinearGroup

namespace Matrix.SpecialLinearGroup

open TauCeti

variable {R : Type*} [CommRing R]

/-- **The pinned graph automorphism inverts the centre of `SL_{r+1}`**: a central element is a
scalar matrix, so its inverse transpose is its inverse, and it commutes with `Q`. -/
theorem typeAGraphAutomorphism_eq_inv_of_mem_center (r : ℕ)
    {A : SpecialLinearGroup (Fin (r + 1)) R}
    (hA : A ∈ Subgroup.center (SpecialLinearGroup (Fin (r + 1)) R)) :
    SpecialLinearGroup.typeAGraphAutomorphism r R A = A⁻¹ := by
  obtain ⟨s, -, hs⟩ := SpecialLinearGroup.mem_center_iff.mp (inv_mem hA)
  have hQ : (typeAGraphConjugator r R : Matrix (Fin (r + 1)) (Fin (r + 1)) R) *
      (typeAGraphConjugator r R : Matrix (Fin (r + 1)) (Fin (r + 1)) R)ᵀ = 1 := by
    rw [← typeAGraphConjugator_inv_eq_transpose, mul_nonsing_inv _ (isUnits_det_units _)]
  have hst : (scalar (Fin (r + 1)) s)ᵀ = scalar (Fin (r + 1)) s := by
    simp [scalar_apply]
  ext : 1
  rw [SpecialLinearGroup.coe_typeAGraphAutomorphism, ← SpecialLinearGroup.coe_inv, ← hs, hst,
    ← (scalar_commute s (Commute.all s) _).eq, Matrix.mul_assoc, hQ, Matrix.mul_one]

/-- **The pinned graph automorphism of `SL₃` is not inner** over a nontrivial commutative ring:
it is not conjugation by any `A`. The matrix `B = !![0, 0, 1; 1, 0, 0; 0, 1, 1]` has trace `1`,
while `θ B`, which is conjugate to `(B⁻¹)ᵀ`, has the trace `0` of the adjugate of `B`. -/
theorem typeAGraphAutomorphism_ne_conj [Nontrivial R]
    (A : SpecialLinearGroup (Fin 3) R) :
    SpecialLinearGroup.typeAGraphAutomorphism 2 R ≠ MulAut.conj A := by
  intro h
  let B : SpecialLinearGroup (Fin 3) R := ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 1], by simp [det_fin_three]⟩
  have hQ : (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R)ᵀ *
      (typeAGraphConjugator 2 R : Matrix (Fin 3) (Fin 3) R) = 1 := by
    rw [← typeAGraphConjugator_inv_eq_transpose, nonsing_inv_mul _ (isUnits_det_units _)]
  -- `θ B = Q (adj B)ᵀ Qᵀ` has the trace of `adj B`, since `Qᵀ Q = 1`.
  have hθ : trace (typeAGraphAutomorphism 2 R B : Matrix (Fin 3) (Fin 3) R) =
      trace (B : Matrix (Fin 3) (Fin 3) R).adjugate := by
    rw [coe_typeAGraphAutomorphism, trace_mul_cycle, hQ, Matrix.one_mul, trace_transpose]
  -- Conjugation by `A` preserves the trace.
  have hconj : trace (MulAut.conj A B : Matrix (Fin 3) (Fin 3) R) =
      trace (B : Matrix (Fin 3) (Fin 3) R) := by
    rw [MulAut.conj_apply, coe_mul, coe_mul, trace_mul_cycle, ← coe_mul, inv_mul_cancel, coe_one,
      Matrix.one_mul]
  have hB : trace (B : Matrix (Fin 3) (Fin 3) R).adjugate =
      trace (B : Matrix (Fin 3) (Fin 3) R) := by
    rw [← hθ, ← hconj, h]
  simp [B, adjugate_fin_three, trace_fin_three] at hB

end Matrix.SpecialLinearGroup
