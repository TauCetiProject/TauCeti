/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minimum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Minimum

/-!
# Gram forms of positive definite integral lattices

The Gram matrix of an integral basis gives a positive definite real form. These Gram forms
are exactly the integral points of the positive cone. Changing the basis by a unimodular matrix
`U` acts on the form by `A ↦ UᵀAU`, so the orbit of the form depends only on the lattice.
Two lattices are isometric precisely when their Gram forms belong to the same orbit.

`IntegralLattice.gramFormClass` records this orbit without choosing a basis in its interface.
`PosDefForm.descend` evaluates an invariant of forms on a lattice of the corresponding rank.
The comparison uses `IntegralLattice.isPosDef_iff_posDef_map_gramMatrix` to recognize the real
positive cone and `IntegralLattice.Isometry.ofGramMatrixEq` to recover a lattice isometry.

The coordinate map `b.equivFun : L ≃ ℤⁿ` turns the norm of a lattice vector into the value of the
Gram form at its coordinates. Hence the minimum `IntegralLattice.minimum` of the lattice is the
minimum `PosDefForm.minimum` of each of its Gram forms, the coordinate map carries the nonzero
vectors of norm `min L` onto the minimal vectors of the Gram form, and the two kissing numbers
agree. Every theorem about the minimum, the minimal vectors or the kissing number of a real form
therefore applies to positive definite integral lattices.

## Main results

* `TauCeti.IntegralLattice.nonempty_isometry_iff_exists_gramForm_eq_actGL`: two lattices are
  isometric exactly when their Gram forms are integrally congruent.
* `TauCeti.IntegralLattice.minimum_gramForm`: `min (gramForm hL b) = min L`.
* `TauCeti.IntegralLattice.image_equivFun_vectorsOfNorm_minimum_sdiff`: the coordinates of the
  nonzero minimal vectors of `L` are the minimal vectors of the Gram form.
* `TauCeti.IntegralLattice.kissingNumber_gramForm`: the kissing numbers agree.
-/

public section

open Module Matrix

namespace TauCeti

variable {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {L : IntegralLattice V} {M : IntegralLattice W}

namespace IntegralLattice

/-- The positive definite real form of an integral lattice in the basis `b`. -/
noncomputable def gramForm (hL : L.IsPosDef) (b : Basis (Fin n) ℤ L) : PosDefForm n :=
  ⟨(L.gramMatrix b).map (Int.cast : ℤ → ℝ), (L.isPosDef_iff_posDef_map_gramMatrix b).mp hL⟩

/-- The matrix of the Gram form is the entrywise real cast of the integral Gram matrix. -/
@[simp] theorem coe_gramForm (hL : L.IsPosDef) (b : Basis (Fin n) ℤ L) :
    (gramForm hL b).val = (L.gramMatrix b).map (Int.cast : ℤ → ℝ) :=
  (rfl)

/-- A lattice Gram form has integer entries in every integral basis. -/
@[simp] theorem isIntegralForm_gramForm (hL : L.IsPosDef) (b : Basis (Fin n) ℤ L) :
    (gramForm hL b).IsIntegralForm :=
  PosDefForm.isIntegralForm_iff_exists_matrix.mpr ⟨_, (coe_gramForm hL b).symm⟩

/-- Pairing the coordinates of two lattice vectors gives their integral pairing cast to `ℝ`. -/
@[simp] theorem pairing_gramForm_repr (hL : L.IsPosDef) (b : Basis (Fin n) ℤ L) (x y : L) :
    (gramForm hL b).pairing (fun i ↦ (b.repr x i : ℝ)) (fun i ↦ (b.repr y i : ℝ)) =
      (L.integralForm x y : ℝ) := by
  rw [PosDefForm.pairing_apply, coe_gramForm, L.gramMatrix_eq_toMatrix,
    L.integralForm.apply_eq_dotProduct_toMatrix_mulVec b x y]
  simp [dotProduct, Matrix.mulVec]

/-- Evaluating the Gram form on the coordinates of a lattice vector gives its squared norm. -/
@[simp] theorem eval_gramForm_repr (hL : L.IsPosDef) (b : Basis (Fin n) ℤ L) (x : L) :
    (gramForm hL b).eval (fun i ↦ (b.repr x i : ℝ)) = (L.integralNorm x : ℝ) := by
  rw [← PosDefForm.pairing_self, pairing_gramForm_repr, integralNorm_apply]

/-- Evaluating the Gram form at the integral coordinates `b.equivFun x ∈ ℤⁿ` of a lattice vector,
cast to `ℝⁿ` by `PosDefForm.intCast`, gives its norm. This is `eval_gramForm_repr` in the form in
which the minimum and the minimal vectors of a form read integer vectors. -/
theorem eval_gramForm_intCast_equivFun (hL : L.IsPosDef) (b : Basis (Fin n) ℤ L) (x : L) :
    (gramForm hL b).eval (PosDefForm.intCast (b.equivFun x)) = (L.integralNorm x : ℝ) := by
  rw [← eval_gramForm_repr hL b x]
  congr 1
  ext i
  rw [PosDefForm.intCast_apply, Basis.equivFun_apply]

/-- Changing an integral basis by an automorphism acts on the Gram form by the
unimodular matrix of the automorphism in the original basis. -/
theorem gramForm_map (hL : L.IsPosDef) (b : Basis (Fin n) ℤ L) (e : L ≃ₗ[ℤ] L) :
    gramForm hL (b.map e) = PosDefForm.actGL (b.toGL e) (gramForm hL b) := by
  have hmat : (b.toGL e : Matrix (Fin n) (Fin n) ℤ) = b.toMatrix (b.map e) := by
    simp only [Basis.coe_toGL, LinearMap.toMatrix_eq_basisToMatrix, Basis.coe_map,
      LinearEquiv.coe_toLinearMap]
  apply Subtype.ext
  simp only [PosDefForm.coe_actGL, hmat, coe_gramForm, L.gramMatrix_eq_toMatrix,
    ← Int.coe_castRingHom, ← Matrix.transpose_map, ← Matrix.map_mul,
    LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]

/-- The Gram form in `b'` is obtained by congruence with the matrix whose columns are the
coordinates of `b'` in `b`. -/
theorem gramForm_eq_actGL (hL : L.IsPosDef) (b b' : Basis (Fin n) ℤ L) :
    gramForm hL b' =
      PosDefForm.actGL (b.toGL (b.equiv b' (Equiv.refl _))) (gramForm hL b) := by
  simpa only [Basis.map_equiv, Equiv.refl_symm, Basis.reindex_refl] using
    gramForm_map hL b (b.equiv b' (Equiv.refl _))

/-- Transporting a basis by a lattice isometry leaves its Gram form unchanged. -/
@[simp] theorem Isometry.gramForm_map (e : Isometry L M) (hL : L.IsPosDef)
    (b : Basis (Fin n) ℤ L) :
    gramForm (e.isPosDef_iff.mp hL) (b.map e.carrierEquiv) = gramForm hL b := by
  apply Subtype.ext
  simp only [coe_gramForm, ← e.carrierBasisEquiv_apply, e.gramMatrix_carrierBasisEquiv]

/-- Two positive definite integral lattices are isometric precisely when their Gram forms
in the given bases are integrally congruent. -/
theorem nonempty_isometry_iff_exists_gramForm_eq_actGL (hL : L.IsPosDef) (hM : M.IsPosDef)
    (b : Basis (Fin n) ℤ L) (c : Basis (Fin n) ℤ M) :
    Nonempty (Isometry L M) ↔
      ∃ U : GL (Fin n) ℤ, gramForm hM c = PosDefForm.actGL U (gramForm hL b) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨_, (gramForm_eq_actGL hM (b.map e.carrierEquiv) c).trans
      (congrArg _ (e.gramForm_map hL b))⟩
  · rintro ⟨U, hU⟩
    obtain ⟨f, rfl⟩ := b.toGL.surjective U
    rw [← gramForm_map] at hU
    refine ⟨Isometry.ofGramMatrixEq (b.map f) c (Matrix.map_injective
      (Int.cast_injective (α := ℝ)) ?_)⟩
    simpa only [coe_gramForm] using congrArg Subtype.val hU.symm

/-! ### The minimum, the minimal vectors and the kissing number -/

/-- **The minimum of a lattice is the minimum of its Gram forms.** The minimum of the real form
`gramForm hL b` is the minimum `min L` of the lattice, for every integral basis `b`. -/
@[simp] theorem minimum_gramForm (hL : L.IsPosDef) (b : Basis (Fin n) ℤ L) :
    (gramForm hL b).minimum = L.minimum := by
  rcases eq_zero_or_neZero n with rfl | _
  · have : Subsingleton L := b.equivFun.toEquiv.subsingleton
    rw [PosDefForm.minimum_fin_zero, minimum_eq_zero_of_subsingleton, Nat.cast_zero]
  have : Nontrivial L := b.equivFun.toEquiv.nontrivial
  refine le_antisymm ?_ ((PosDefForm.le_minimum_iff _).2 fun v hv ↦ ?_)
  · obtain ⟨x, hx, hmin⟩ := hL.isPosSemidef.exists_ne_zero_integralNorm_eq_minimum
    have hle := (gramForm hL b).minimum_le_eval (b.equivFun.map_ne_zero_iff.2 hx)
    rwa [eval_gramForm_intCast_equivFun, hmin, Int.cast_natCast] at hle
  · have hx : b.equivFun.symm v ≠ 0 := b.equivFun.symm.map_ne_zero_iff.2 hv
    have hle := hL.isPosSemidef.minimum_le_integralNorm hx
    rw [← b.equivFun.apply_symm_apply v, eval_gramForm_intCast_equivFun]
    exact_mod_cast hle

/-- The coordinates of a lattice vector form a minimal vector of the Gram form exactly when the
vector is a nonzero vector of norm `min L`. -/
theorem equivFun_mem_minimalVectors_gramForm_iff (hL : L.IsPosDef) (b : Basis (Fin n) ℤ L)
    {x : L} :
    b.equivFun x ∈ (gramForm hL b).minimalVectors ↔ x ∈ L.vectorsOfNorm L.minimum \ {0} := by
  rw [PosDefForm.mem_minimalVectors_iff, eval_gramForm_intCast_equivFun, minimum_gramForm,
    Set.mem_sdiff, Set.mem_singleton_iff, mem_vectorsOfNorm_natCast, b.equivFun.map_ne_zero_iff,
    and_comm]
  exact and_congr_left' (by norm_cast)

/-- **The minimal vectors of a Gram form are the coordinates of the minimal vectors of the
lattice.** The coordinate map `b.equivFun`, a bijection `L ≃ ℤⁿ`, carries the nonzero vectors of
norm `min L` onto the minimal vectors of `gramForm hL b`. -/
theorem image_equivFun_vectorsOfNorm_minimum_sdiff (hL : L.IsPosDef) (b : Basis (Fin n) ℤ L) :
    b.equivFun '' (L.vectorsOfNorm L.minimum \ {0}) = (gramForm hL b).minimalVectors := by
  ext v
  rw [← b.equivFun.apply_symm_apply v, equivFun_mem_minimalVectors_gramForm_iff,
    b.equivFun.injective.mem_set_image]

/-- **The kissing number of a lattice is the kissing number of its Gram forms.** -/
@[simp] theorem kissingNumber_gramForm (hL : L.IsPosDef) (b : Basis (Fin n) ℤ L) :
    (gramForm hL b).kissingNumber = L.kissingNumber := by
  rw [PosDefForm.kissingNumber_def, kissingNumber_def,
    ← image_equivFun_vectorsOfNorm_minimum_sdiff hL b,
    Set.ncard_image_of_injective _ b.equivFun.injective]

/-- The congruence class of the Gram form of a positive definite lattice of rank `n`. -/
noncomputable def gramFormClass (hL : L.IsPosDef) (hn : finrank ℤ L = n) :
    MulAction.orbitRel.Quotient (GL (Fin n) ℤ)ᵐᵒᵖ (PosDefForm n) :=
  ⟦gramForm hL (finBasisOfFinrankEq ℤ L hn)⟧

/-- Every integral basis gives a representative of the lattice's Gram-form class. -/
theorem gramFormClass_eq (hL : L.IsPosDef) (hn : finrank ℤ L = n) (b : Basis (Fin n) ℤ L) :
    gramFormClass hL hn = ⟦gramForm hL b⟧ := by
  apply Quotient.sound
  exact ⟨MulOpposite.op _, (gramForm_eq_actGL hL b _).symm⟩

/-- The Gram-form class is a complete isometry invariant for positive definite lattices. -/
theorem gramFormClass_eq_iff (hL : L.IsPosDef) (hM : M.IsPosDef)
    (hnL : finrank ℤ L = n) (hnM : finrank ℤ M = n) :
    gramFormClass hL hnL = gramFormClass hM hnM ↔ Nonempty (Isometry L M) := by
  let b := finBasisOfFinrankEq ℤ L hnL
  let c := finBasisOfFinrankEq ℤ M hnM
  rw [eq_comm, gramFormClass_eq hL hnL b, gramFormClass_eq hM hnM c, Quotient.eq,
    nonempty_isometry_iff_exists_gramForm_eq_actGL hL hM b c]
  exact ⟨fun ⟨U, hU⟩ ↦ ⟨U.unop, hU.symm⟩, fun ⟨U, hU⟩ ↦ ⟨MulOpposite.op U, hU.symm⟩⟩

end IntegralLattice

namespace PosDefForm

open IntegralLattice

/-- In a rational space with an `n`-element basis, the lattice Gram forms are exactly the
integral positive definite forms of rank `n`. -/
theorem isIntegralForm_iff_exists_gramForm (A : PosDefForm n) (bV : Basis (Fin n) ℚ V) :
    A.IsIntegralForm ↔ ∃ (L : IntegralLattice V) (hL : L.IsPosDef)
      (b : Basis (Fin n) ℤ L), gramForm hL b = A := by
  constructor
  · rw [isIntegralForm_iff_exists_matrix]
    rintro ⟨G, hG⟩
    have hs : G.IsSymm := (Matrix.isSymm_map_iff (Int.cast_injective (α := ℝ))).mp
      (hG ▸ A.property.isHermitian.isSymm)
    let c := ofGramMatrix.basis bV G hs
    have hp : (ofGramMatrix bV G hs).IsPosDef := by
      rw [isPosDef_iff_posDef_map_gramMatrix (K := ℝ) _ c]
      simpa only [c, gramMatrix_ofGramMatrix, hG] using A.property
    exact ⟨_, hp, c, Subtype.ext (by simpa only [coe_gramForm, c, gramMatrix_ofGramMatrix]
      using hG)⟩
  · rintro ⟨L, hL, b, rfl⟩
    exact isIntegralForm_gramForm hL b

variable {X : Sort*} (f : PosDefForm n → X)
variable (hf : ∀ (U : GL (Fin n) ℤ) (A : PosDefForm n), f (actGL U A) = f A)

/-- The value on a rank-`n` lattice of a function invariant under integral congruence. -/
noncomputable def descend (hL : L.IsPosDef) (hn : finrank ℤ L = n) : X :=
  (gramFormClass hL hn).liftOn f (by
    rintro A B ⟨U, hU⟩
    exact (congrArg f hU.symm).trans (hf U.unop B))

/-- The descended invariant can be evaluated in any integral basis. -/
theorem descend_eq (hL : L.IsPosDef) (hn : finrank ℤ L = n) (b : Basis (Fin n) ℤ L) :
    descend f hf hL hn = f (gramForm hL b) := by
  rw [descend, gramFormClass_eq hL hn b]
  rfl

/-- Isometric lattices have the same value of every descended invariant of Gram forms. -/
theorem _root_.TauCeti.IntegralLattice.Isometry.descend_eq (e : Isometry L M) (hL : L.IsPosDef)
    (hn : finrank ℤ L = n) :
    descend f hf hL hn =
      descend f hf (e.isPosDef_iff.mp hL) (e.carrierEquiv.finrank_eq.symm.trans hn) := by
  unfold descend
  rw [(gramFormClass_eq_iff hL (e.isPosDef_iff.mp hL) hn _).mpr ⟨e⟩]

end PosDefForm

end TauCeti
