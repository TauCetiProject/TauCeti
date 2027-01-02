/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.GeneralLinearGroup.upperRightHom` and `Matrix.GeneralLinearGroup.scalar` occur in the
-- statements below, and this module re-exports `GeneralLinearGroup.Defs`, which supplies the `GL`
-- notation, the coercion of an element of `GL n R` to a function on indices, and
-- `Matrix.GeneralLinearGroup.det`.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
-- The elliptic conjugacy obstruction is stated in terms of the characteristic polynomial.
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
-- `GroupExtension` occurs in the statements below.
public import Mathlib.GroupTheory.GroupExtension.Defs
-- `Subgroup.index` occurs in the statements below.
public import Mathlib.GroupTheory.Index
-- `Matrix.BlockTriangular` occurs in the statement of `TauCeti.blockTriangular_id_iff`.
public import Mathlib.LinearAlgebra.Matrix.Block
-- The general upper-triangular group specializes to `TauCeti.GL2Borel` below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
-- Non-public: the order of `GL₂` over a finite field, and the number of units of a finite field,
-- are used only inside the counting proofs, so downstream importers do not pay for them.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Charpoly
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Logic.Equiv.Prod
import TauCeti.Algebra.Group.Prod
import TauCeti.Data.Nat.GCD
import TauCeti.GroupTheory.Index.Map
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The Borel subgroup of `GL₂`

The **Borel subgroup** `B` of `GL₂` is the `Fin 2` specialization of
`TauCeti.upperTriangularGroup`, the subgroup of invertible upper-triangular matrices. It is the
standard minimal parabolic: over a finite field it is the subgroup from which the principal
series `Ind_B^{GL₂}(α ⊗ β)` is induced, and its index `q + 1` is the dimension of that induced
representation.

Everything except the counting, index and coprimality results over a finite field is proved over an
arbitrary commutative ring, where the subgroup already makes sense: upper-triangular matrices are
closed under multiplication, and the inverse of an invertible one is again upper triangular by
`Matrix.blockTriangular_inv_of_blockTriangular`. The constructor `TauCeti.GL2Borel.mk`, which does
not mention the subgroup, needs only a ring. Two facts organize the subgroup:

* the two diagonal entries of an element of `B` are units, and reading them off is a **group
  homomorphism** `TauCeti.GL2Borel.diag : B →* Rˣ × Rˣ`, the diagonal projection; it is split by
  the **split torus** `T`, the diagonal matrices `TauCeti.GL2Borel.torusHom : Rˣ × Rˣ →* B`, which
  is a section of it, and it is by composing with `TauCeti.GL2Borel.diag` that a pair of characters
  `α, β` of `Rˣ` inflates to a character of `B`;
* the kernel of the diagonal projection is the **unipotent radical** `U`, the image of
  `TauCeti.GL2Borel.unipotentHom`, and every element of `B` factors as a torus element times a
  unipotent one (`TauCeti.GL2Borel.eq_torusHom_mul_unipotentHom`) — the decomposition `B = T U`.
  Coordinatewise this is the bijection `B ≃ (Rˣ × Rˣ) × R` (`TauCeti.GL2Borel.equivProd`), the
  upper-right entry being the free coordinate.

Over a finite field with `q` elements these give `|B| = q (q - 1)²` and hence `[GL₂(𝔽_q) : B] =
q + 1`, the number of points of the projective line.

The kernel of the upper-left diagonal coordinate is the subgroup `TauCeti.GL2Gamma1` of matrices
`!![1, b; 0, d]`, of relative index `#Rˣ` in `B`. Over `ℤ / N`, the congruence subgroups `Γ₀(N)`
and `Γ₁(N)` are the preimages of `B` and `TauCeti.GL2Gamma1` under the reduction
`SL(2, ℤ) → GL₂(ℤ / N)`, and these are the levels of the modular curves `X₀(N)` and `X₁(N)`; both
map onto the units under the determinant.

## Main definitions

* `TauCeti.GL2Borel R`: the upper-triangular subgroup of `GL (Fin 2) R`.
* `TauCeti.GL2Borel.mk`: the element of `GL (Fin 2) R` with prescribed diagonal units and
  upper-right entry; it lies in `TauCeti.GL2Borel R`.
* `TauCeti.GL2Borel.diag`: the two diagonal entries of an element of the Borel subgroup, as a
  homomorphism to `Rˣ × Rˣ`, and `TauCeti.GL2Borel.torusHom`, the split torus, its homomorphic
  section.
* `TauCeti.GL2Borel.unipotentHom`: the unipotent radical, `Matrix.GeneralLinearGroup.upperRightHom`
  seen as an additive character valued in the Borel subgroup.
* `TauCeti.GL2Borel.toGroupExtension`: the Borel subgroup as an extension of `Rˣ × Rˣ` by the
  additive group of `R`, and `TauCeti.GL2Borel.splitting`, its splitting by the torus.
* `TauCeti.GL2Borel.equivProd`: the bijection `B ≃ (Rˣ × Rˣ) × R`.
* `TauCeti.GL2Borel.linearChar`: the character `b ↦ α b₁₁ · β b₂₂` of the Borel subgroup obtained
  by inflating a pair of characters through the split torus.
* `TauCeti.GL2Gamma1 R`: the subgroup of `GL (Fin 2) R` of matrices `!![1, b; 0, d]`.
* `TauCeti.GL2Borel.subgroupOfTorus`, `TauCeti.GL2Borel.torusToSubgroupOfTorus` and
  `TauCeti.GL2Borel.unipotentToSubgroupOfTorus`: the subgroup of the Borel cut out by a subgroup
  `T` of the diagonal torus, together with its diagonal and unipotent inclusions.
* `TauCeti.GL2.diagTorusSL2`: the determinant-one diagonal torus `{(a, a⁻¹)}`.

## Main results

* `TauCeti.GL2Borel.mem_iff_exists_mk`: an element of `GL₂` is upper triangular exactly when it is
  `!![a, b; 0, d]` for units `a`, `d`.
* `TauCeti.GL2Borel.mem_ker_diag_iff`: the kernel of `TauCeti.GL2Borel.diag` is the unipotent
  radical, the image of `TauCeti.GL2Borel.unipotentHom`.
* `TauCeti.GL2Borel.eq_torusHom_mul_unipotentHom`: the decomposition `B = T U`.
* `TauCeti.diagGL_mul_upperRightHom_eq_scalar_mul`: `diag(t₀, t₁) !![1, x; 0, 1]` is the scalar
  `t₀` times `diag(1, t₁ / t₀) !![1, x; 0, 1]`.
* `TauCeti.GL2Borel.det_diag`: the determinant of an element of `B` is the product of its two
  diagonal entries.
* `TauCeti.GL2Borel.exists_det_sub_algebraMap_eq_zero`: a matrix with an upper-triangular conjugate
  has an eigenvalue in the base ring.
* `TauCeti.GL2Borel.linearChar_unipotentHom`: the character is trivial on the unipotent radical, so
  it is genuinely inflated from the split torus (`TauCeti.GL2Borel.linearChar_torusHom`).
* `TauCeti.GL2Borel.linearChar_inj`: the pair `(α, β)` is recovered from the character it
  inflates to.
* `TauCeti.GL2Borel.linearChar_self`: for `α = β` the character is the determinant twisted by `α`.
* `TauCeti.GL2Borel.card_eq`: `|B| = q (q - 1)²` over a finite field with `q` elements.
* `TauCeti.GL2Borel.index_eq`: `[GL₂(𝔽_q) : B] = q + 1`.
* `TauCeti.GL2Gamma1.relIndex_GL2Borel`: `[B : Γ₁] = #Rˣ`.
* `TauCeti.GL2Borel.map_det`, `TauCeti.GL2Gamma1.map_det`: the determinant maps `B` and `Γ₁` onto
  `Rˣ`.
* `TauCeti.GL2Borel.natCard_subgroupOfTorus`: `|B_T| = |T| · |R|` for the subgroup of the
  Borel attached to `T`.
* `TauCeti.GL2Borel.subgroupOfTorus_diagTorusSL2_eq`: the subgroup attached to the
  determinant-one torus is `TauCeti.GL2Borel R ⊓ det.ker`.
* `TauCeti.GL2Borel.relIndex_subgroupOfTorus_diagTorusSL2_range_toGL`: that subgroup has
  relative index `#F + 1` in `SL₂(F)` over a finite field.

## Implementation notes

The name follows the `GL2` prefix shared by this family of objects (`TauCeti.GL2Borel`,
`TauCeti.GL2PrincipalSeries`, `TauCeti.GL2Steinberg`, `TauCeti.GL2NonSplitTorus`), rather than being
placed in the `Matrix.GeneralLinearGroup` namespace.

The subgroup is the `Fin 2` specialization of `TauCeti.upperTriangularGroup`. Its public membership
lemma is nevertheless stated as the concrete condition `g 1 0 = 0`, because that is what the
coordinate proofs below use; `TauCeti.blockTriangular_id_iff` identifies this condition with the
general upper-triangular predicate.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, GTM 129, §5.2.
-/

public section

namespace TauCeti

open Matrix

universe u

/-- In size `2`, block triangularity for `id : Fin 2 → Fin 2` is the single vanishing condition on
the lower-left entry. -/
@[simp]
theorem blockTriangular_id_iff {R : Type u} [Zero R] {M : Matrix (Fin 2) (Fin 2) R} :
    M.BlockTriangular id ↔ M 1 0 = 0 := by
  refine ⟨fun h => h (by decide), fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

namespace GL2Borel

section Ring

variable {R : Type u} [Ring R]

/-- The invertible upper-triangular matrix `!![a, b; 0, d]` with prescribed diagonal units `a`, `d`
and prescribed upper-right entry `b`. -/
def mk (a d : Rˣ) (b : R) : GL (Fin 2) R where
  val := !![(a : R), b; 0, (d : R)]
  -- The inverse is written out, so no invertibility side condition is discharged twice.
  inv := !![((a⁻¹ : Rˣ) : R), -((a⁻¹ : Rˣ) * b * (d⁻¹ : Rˣ)); 0, ((d⁻¹ : Rˣ) : R)]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    congr 1
    simp [mul_assoc]
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    congr 1
    simp [mul_assoc]

@[simp]
theorem coe_mk (a d : Rˣ) (b : R) :
    ((mk a d b : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![(a : R), b; 0, (d : R)] :=
  (rfl)

/-- Upper-triangular matrices multiply diagonal entry by diagonal entry, and the upper-right entry
of the product is `a b' + b d'`. -/
@[simp]
theorem mk_mul_mk (a d a' d' : Rˣ) (b b' : R) :
    (mk a d b * mk a' d' b' : GL (Fin 2) R) = mk (a * a') (d * d') (a * b' + b * d') := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The identity matrix is `!![1, 0; 0, 1]`. -/
@[simp]
theorem mk_one_one_zero : (mk 1 1 0 : GL (Fin 2) R) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp

/-- The inverse of `!![a, b; 0, d]` is `!![a⁻¹, -a⁻¹ b d⁻¹; 0, d⁻¹]`. -/
@[simp]
theorem inv_mk (a d : Rˣ) (b : R) :
    (mk a d b : GL (Fin 2) R)⁻¹ = mk a⁻¹ d⁻¹ (-((a⁻¹ : Rˣ) * b * (d⁻¹ : Rˣ))) :=
  inv_eq_of_mul_eq_one_right <| by simp [← mul_assoc]

end Ring

end GL2Borel

section CommRing

variable (R : Type u) [CommRing R]

/-- The **Borel subgroup** of `GL₂`, obtained by specializing the general upper-triangular
subgroup to `Fin 2`. -/
abbrev GL2Borel : Subgroup (GL (Fin 2) R) := upperTriangularGroup (Fin 2) R

namespace GL2Borel

variable {R}

theorem mem_iff {g : GL (Fin 2) R} :
    g ∈ GL2Borel R ↔ (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
  UpperTriangularGroup.mem_iff.trans blockTriangular_id_iff

/-- No conjugate of an invertible two-by-two matrix over a commutative ring with irreducible
characteristic polynomial lies in the upper-triangular subgroup. -/
theorem conj_notMem_of_irreducible_charpoly {g : GL (Fin 2) R} (hg : Irreducible g.val.charpoly)
    (y : GL (Fin 2) R) : y * g * y⁻¹ ∉ GL2Borel R := by
  rw [GL2Borel, ← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id]
  exact conj_notMem_blockTriangularGroup_of_irreducible_charpoly (i := 0) (j := 1)
    Fin.zero_lt_one hg y

/-- The lower-left entry of an element of the Borel subgroup vanishes. -/
@[simp]
theorem apply_one_zero (g : GL2Borel R) :
    ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
  mem_iff.mp g.property

variable (R)

/-- The unipotent radical sits inside the Borel subgroup: `Matrix.GeneralLinearGroup.upperRightHom`
sends `b` to `!![1, b; 0, 1]`. -/
theorem upperRightHom_mem (b : R) :
    Matrix.GeneralLinearGroup.upperRightHom b ∈ GL2Borel R := by
  apply mem_iff.mpr
  simp [Matrix.GeneralLinearGroup.upperRightHom]

/-- The scalar matrices sit inside the Borel subgroup. -/
theorem scalar_mem (u : Rˣ) : Matrix.GeneralLinearGroup.scalar (Fin 2) u ∈ GL2Borel R := by
  apply mem_iff.mpr
  simp [Matrix.scalar_apply]

variable {R}

theorem mk_mem (a d : Rˣ) (b : R) : mk a d b ∈ GL2Borel R := by
  apply mem_iff.mpr
  simp

/-- The **diagonal projection**: the general diagonal projection specialized to `Fin 2`, with its
two coordinates packaged as a pair of units. -/
def diag : GL2Borel R →* Rˣ × Rˣ :=
  (MonoidHom.mk' (fun t : Fin 2 → Rˣ ↦ (t 0, t 1)) fun _ _ ↦ rfl).comp
    (UpperTriangularGroup.diag (m := Fin 2) (R := R))

/-- The pair-valued diagonal projection is the two-coordinate packaging of the general diagonal
projection. -/
theorem diag_eq (g : GL2Borel R) :
    diag g = (UpperTriangularGroup.diag g 0, UpperTriangularGroup.diag g 1) :=
  (rfl)

@[simp]
theorem diag_fst_val (g : GL2Borel R) :
    (((diag g).1 : Rˣ) : R) = ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 :=
  by
    rw [diag, MonoidHom.comp_apply]
    exact UpperTriangularGroup.diag_apply_val g 0

@[simp]
theorem diag_snd_val (g : GL2Borel R) :
    (((diag g).2 : Rˣ) : R) = ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 :=
  by
    rw [diag, MonoidHom.comp_apply]
    exact UpperTriangularGroup.diag_apply_val g 1

@[simp]
theorem diag_mk (a d : Rˣ) (b : R) : diag ⟨mk a d b, mk_mem a d b⟩ = (a, d) := by
  ext <;> simp

/-- The determinant of an element of the Borel subgroup is the product of the two torus
coordinates. -/
@[simp]
theorem det_diag (g : GL2Borel R) :
    Matrix.GeneralLinearGroup.det (g : GL (Fin 2) R) = (diag g).1 * (diag g).2 := by
  ext
  rw [Units.val_mul, diag_fst_val, diag_snd_val, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.det_of_isUpperTriangular (blockTriangular_id_iff.mpr (apply_one_zero g)),
    Fin.prod_univ_two]

/-- The determinant of `!![a, b; 0, d]` is `a * d`. -/
@[simp]
theorem det_mk (a d : Rˣ) (b : R) : Matrix.GeneralLinearGroup.det (mk a d b) = a * d := by
  simpa using det_diag ⟨mk a d b, mk_mem a d b⟩

/-- The **split torus** `T`, as a homomorphic section of `TauCeti.GL2Borel.diag`: the diagonal
matrix `!![a, 0; 0, d]`. Its existence is what upgrades the bijection
`TauCeti.GL2Borel.equivProd` to a genuine splitting `B = T U`. -/
def torusHom : Rˣ × Rˣ →* GL2Borel R :=
  (UpperTriangularGroup.diagonalHom (m := Fin 2) (R := R)).comp <|
    MonoidHom.mk' (fun p : Rˣ × Rˣ ↦ ![p.1, p.2]) fun _ _ ↦ by
      funext i
      fin_cases i <;> rfl

@[simp]
theorem coe_torusHom (p : Rˣ × Rˣ) :
    ((torusHom p : GL2Borel R) : GL (Fin 2) R) = mk p.1 p.2 0 := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  simp only [torusHom, MonoidHom.comp_apply]
  rw [UpperTriangularGroup.coe_diagonalHom, coe_mk]
  fin_cases i <;> fin_cases j <;> simp

/-- The split torus consists of diagonal matrices. -/
theorem coe_torusHom_eq_diagonal (p : Rˣ × Rˣ) :
    ((torusHom p : GL2Borel R) : GL (Fin 2) R) =
      Matrix.GeneralLinearGroup.diagonal ![p.1, p.2] := by
  rw [torusHom, MonoidHom.comp_apply, MonoidHom.mk'_apply]
  exact UpperTriangularGroup.coe_diagonalHom _

@[simp]
theorem diag_torusHom (p : Rˣ × Rˣ) : diag (torusHom p) = p := by
  ext <;> simp

/-- The diagonal projection is surjective: the diagonal matrix `!![a, 0; 0, d]` realizes
`(a, d)`. -/
theorem diag_surjective : Function.Surjective (diag (R := R)) := fun p ↦
  ⟨torusHom p, diag_torusHom p⟩

/-- The **unipotent radical** `U`, as an additive character valued in the Borel subgroup: `b` is
sent to `!![1, b; 0, 1]`. It is `Matrix.GeneralLinearGroup.upperRightHom` with its codomain
restricted to `B`. -/
def unipotentHom : AddChar R (GL2Borel R) where
  toFun b := ⟨Matrix.GeneralLinearGroup.upperRightHom b, upperRightHom_mem R b⟩
  map_zero_eq_one' := Subtype.ext (Matrix.GeneralLinearGroup.upperRightHom.map_zero_eq_one)
  map_add_eq_mul' a b :=
    Subtype.ext (Matrix.GeneralLinearGroup.upperRightHom.map_add_eq_mul a b)

@[simp]
theorem coe_unipotentHom (b : R) :
    ((unipotentHom b : GL2Borel R) : GL (Fin 2) R) = Matrix.GeneralLinearGroup.upperRightHom b :=
  (rfl)

/-- The unipotent radical is diagonally trivial: both diagonal entries of `!![1, b; 0, 1]`
are `1`. -/
@[simp]
theorem diag_unipotentHom (b : R) : diag (unipotentHom b) = 1 := by
  ext <;> simp [Matrix.GeneralLinearGroup.upperRightHom]

/-- The kernel of the diagonal projection is the **unipotent radical**: the elements of the Borel
subgroup with both diagonal entries `1`, that is, the image of
`TauCeti.GL2Borel.unipotentHom`. -/
theorem mem_ker_diag_iff (g : GL2Borel R) :
    g ∈ (diag (R := R)).ker ↔ ∃ b : R, g = unipotentHom b := by
  constructor
  · intro hg
    refine ⟨((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1, ?_⟩
    have h₀ : ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by
      have := congrArg (fun p : Rˣ × Rˣ => ((p.1 : Rˣ) : R)) (MonoidHom.mem_ker.mp hg)
      simpa using this
    have h₁ : ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by
      have := congrArg (fun p : Rˣ × Rˣ => ((p.2 : Rˣ) : R)) (MonoidHom.mem_ker.mp hg)
      simpa using this
    refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.upperRightHom, h₀, h₁, apply_one_zero g]
  · rintro ⟨b, rfl⟩
    exact MonoidHom.mem_ker.mpr (diag_unipotentHom b)

/-- The unipotent radical is a copy of the additive group of `R`. -/
theorem unipotentHom_injective : Function.Injective (unipotentHom (R := R)) := fun a b h ↦
  Matrix.GeneralLinearGroup.injective_upperRightHom (by simpa using congrArg Subtype.val h)

variable (R) in
/-- The Borel subgroup of `GL₂` as an extension of `Rˣ × Rˣ` by the additive group of `R`. -/
def toGroupExtension : GroupExtension (Multiplicative R) (GL2Borel R) (Rˣ × Rˣ) where
  inl := unipotentHom.toMonoidHom
  rightHom := diag
  inl_injective := unipotentHom_injective.comp Multiplicative.toAdd.injective
  range_inl_eq_ker_rightHom := by
    ext g
    rw [mem_ker_diag_iff]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨b.toAdd, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨.ofAdd b, hb.symm⟩⟩
  rightHom_surjective := diag_surjective

/-- The inclusion of the kernel of the extension `toGroupExtension` is `unipotentHom`. -/
@[simp]
theorem toGroupExtension_inl : (toGroupExtension R).inl = unipotentHom.toMonoidHom :=
  (rfl)

/-- The projection of the extension `toGroupExtension` is `diag`. -/
@[simp]
theorem toGroupExtension_rightHom : (toGroupExtension R).rightHom = diag :=
  (rfl)

variable (R) in
/-- The split torus splits the extension `toGroupExtension`. -/
def splitting : (toGroupExtension R).Splitting where
  __ := torusHom
  rightInverse_rightHom := diag_torusHom

/-- The homomorphism underlying the splitting of `toGroupExtension` is `torusHom`. -/
@[simp]
theorem splitting_toMonoidHom : (splitting R).toMonoidHom = torusHom :=
  (rfl)

/-- The splitting of `toGroupExtension` sends `(a, d)` to the diagonal matrix
`!![a, 0; 0, d]`. -/
@[simp]
theorem splitting_apply (p : Rˣ × Rˣ) : splitting R p = torusHom p :=
  (rfl)

/-- Conjugation by `!![a, x; 0, d]` sends the unipotent matrix of `b` to that of `(a / d) b`: the
Borel subgroup acts on its unipotent radical through the ratio of the two diagonal entries. -/
theorem unipotentHom_eq_conj (g : GL2Borel R) (b : R) :
    unipotentHom ((((diag g).1 / (diag g).2 : Rˣ) : R) * b) = g * unipotentHom b * g⁻¹ := by
  have h : (((diag g).1 / (diag g).2 : Rˣ) : R) * b * (diag g).2 = (diag g).1 * b := by
    rw [mul_right_comm, ← Units.val_mul, div_mul_cancel]
  rw [diag_fst_val, diag_snd_val] at h
  rw [eq_mul_inv_iff_mul_eq]
  refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h, add_comm]

/-- **The Borel subgroup is `T U`**: every element of `B` is the diagonal matrix carrying its two
torus coordinates times the unipotent matrix carrying the remaining upper-right coordinate. -/
theorem eq_torusHom_mul_unipotentHom (g : GL2Borel R) :
    g = torusHom (diag g) *
      unipotentHom ((((diag g).1⁻¹ : Rˣ) : R) *
        ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) := by
  -- The upper-right entry is the only one that needs the torus coordinate cancelled off.
  have h : ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 0 *
      (((UpperTriangularGroup.diag g 0)⁻¹ : Rˣ) *
        ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)
      = ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1 := by
    rw [← UpperTriangularGroup.diag_apply_val g 0]
    exact Units.mul_inv_cancel_left _ _
  refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [diag_eq, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.upperRightHom, h]

/-- **Coordinates on the Borel subgroup**: an element of `B` is exactly a pair of diagonal units
together with a free upper-right entry. This is the set-level form of the decomposition
`TauCeti.GL2Borel.eq_torusHom_mul_unipotentHom` into the split torus and the unipotent radical; it
is what the cardinality count below runs on. -/
def equivProd : GL2Borel R ≃ (Rˣ × Rˣ) × R where
  toFun g := (diag g, ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)
  invFun p := ⟨mk p.1.1 p.1.2 p.2, mk_mem _ _ _⟩
  left_inv g := by
    refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
    rw [coe_mk, Matrix.eta_fin_two ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)]
    simp [apply_one_zero g]
  right_inv p := by
    apply Prod.ext
    · exact diag_mk _ _ _
    · rfl

@[simp]
theorem equivProd_apply (g : GL2Borel R) :
    equivProd g = (diag g, ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1) :=
  (rfl)

@[simp]
theorem equivProd_symm_apply (p : (Rˣ × Rˣ) × R) :
    (equivProd (R := R)).symm p = ⟨mk p.1.1 p.1.2 p.2, mk_mem _ _ _⟩ :=
  (rfl)

/-- **Normal form**: an element of `GL₂` is upper triangular exactly when it is `!![a, b; 0, d]`
for two units `a`, `d` and a scalar `b`. -/
theorem mem_iff_exists_mk {g : GL (Fin 2) R} :
    g ∈ GL2Borel R ↔ ∃ (a d : Rˣ) (b : R), g = mk a d b := by
  refine ⟨fun hg => ⟨(diag ⟨g, hg⟩).1, (diag ⟨g, hg⟩).2,
    (g : Matrix (Fin 2) (Fin 2) R) 0 1, ?_⟩, ?_⟩
  · exact congrArg Subtype.val ((equivProd (R := R)).symm_apply_apply ⟨g, hg⟩).symm
  · rintro ⟨a, d, b, rfl⟩
    exact mk_mem a d b

/-- If some conjugate of `u : GL (Fin 2) R` is upper triangular then `u` has an eigenvalue in the
base ring: writing `a` for the upper-left entry of that conjugate, `det (u - a) = 0`. This is the
eigenvalue that an element of the non-split torus has to be shown not to have. -/
theorem exists_det_sub_algebraMap_eq_zero {u g : GL (Fin 2) R}
    (h : g * u * g⁻¹ ∈ GL2Borel R) :
    ∃ a : R,
      ((u : Matrix (Fin 2) (Fin 2) R) - algebraMap R (Matrix (Fin 2) (Fin 2) R) a).det = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin 2) (Fin 2) R,
      ((g * u * g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = N := ⟨_, rfl⟩
  refine ⟨N 0 0, ?_⟩
  -- A scalar matrix is central, so conjugating `u - a` conjugates `u` and leaves `a` alone.
  have hgc : (g : Matrix (Fin 2) (Fin 2) R) * algebraMap R (Matrix (Fin 2) (Fin 2) R) (N 0 0) *
      ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      algebraMap R (Matrix (Fin 2) (Fin 2) R) (N 0 0) := by
    rw [← Algebra.commutes (N 0 0) (g : Matrix (Fin 2) (Fin 2) R), mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, mul_one]
  have key : (g : Matrix (Fin 2) (Fin 2) R) *
      ((u : Matrix (Fin 2) (Fin 2) R) - algebraMap R (Matrix (Fin 2) (Fin 2) R) (N 0 0)) *
      ((g⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      N - algebraMap R (Matrix (Fin 2) (Fin 2) R) (N 0 0) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hgc, ← hN, Units.val_mul, Units.val_mul]
  have h10 : N 1 0 = 0 := by rw [← hN]; exact mem_iff.mp h
  rw [← Matrix.det_units_conj g, key, Matrix.det_fin_two]
  simp [Matrix.sub_apply, Matrix.algebraMap_matrix_apply, h10]

variable (R)

/-- The Borel subgroup is proper: the swap `!![0, 1; 1, 0]` is invertible but not upper
triangular. -/
theorem ne_top [Nontrivial R] : GL2Borel R ≠ ⊤ := by
  have hdet : IsUnit (Matrix.det !![(0 : R), 1; 1, 0]) := by
    simp [Matrix.det_fin_two_of]
  intro h
  have : Matrix.GeneralLinearGroup.mk'' _ hdet ∈ GL2Borel R := h ▸ Subgroup.mem_top _
  rw [mem_iff] at this
  simp at this

variable {R}

/-- The Borel subgroup contains `-1`. -/
theorem neg_one_mem : (-1 : GL (Fin 2) R) ∈ GL2Borel R :=
  mem_iff.mpr (by simp)

section LinearChar

variable {k : Type*} [CommMonoid k]

/-! ### The linear characters of the Borel subgroup -/

/-- **The linear character of the Borel subgroup attached to a pair of characters.** The two
diagonal entries of an upper-triangular matrix are units, and `TauCeti.GL2Borel.diag` reads them
off; the character `α ⊗ β` sends `b` to `α b₁₁ · β b₂₂`. It is inflated from the split torus,
being trivial on the unipotent radical. -/
def linearChar (α β : Rˣ →* kˣ) : GL2Borel R →* kˣ :=
  (α.comp (MonoidHom.fst Rˣ Rˣ) * β.comp (MonoidHom.snd Rˣ Rˣ)).comp diag

@[simp]
theorem linearChar_apply (α β : Rˣ →* kˣ) (g : GL2Borel R) :
    linearChar α β g = α (diag g).1 * β (diag g).2 :=
  (rfl)

/-- On the split torus the character is literally `α ⊗ β`. -/
theorem linearChar_torusHom (α β : Rˣ →* kˣ) (p : Rˣ × Rˣ) :
    linearChar α β (torusHom p) = α p.1 * β p.2 := by
  simp

/-- **The character is trivial on the unipotent radical**, which is what makes it an inflation from
the split torus rather than a general character of the Borel subgroup. -/
theorem linearChar_unipotentHom (α β : Rˣ →* kˣ) (b : R) :
    linearChar α β (unipotentHom b) = 1 := by
  simp [diag_unipotentHom]

/-- **The pair of characters is recovered from the character it inflates to.** Restricting along
the two coordinate embeddings of the split torus returns `α` and `β`, so distinct pairs inflate to
distinct characters of `B`. -/
theorem linearChar_inj {α β α' β' : Rˣ →* kˣ} :
    linearChar (R := R) α β = linearChar α' β' ↔ α = α' ∧ β = β' := by
  refine ⟨fun h => ⟨MonoidHom.ext fun a => ?_, MonoidHom.ext fun d => ?_⟩, ?_⟩
  · have := congrArg (fun χ => χ (torusHom (a, 1))) h
    simpa [linearChar_torusHom] using this
  · have := congrArg (fun χ => χ (torusHom (1, d))) h
    simpa [linearChar_torusHom] using this
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The equal-character case is a determinant twist.** When the two characters agree, the Borel
character is the restriction to `B` of the character `α ∘ det` of `GL₂`. -/
theorem linearChar_self (α : Rˣ →* kˣ) (g : GL2Borel R) :
    linearChar α α g = α (Matrix.GeneralLinearGroup.det (g : GL (Fin 2) R)) := by
  rw [det_diag, map_mul, linearChar_apply]

end LinearChar

end GL2Borel

/-- **`Γ₁` in `GL₂`**: the invertible matrices `!![1, b; 0, d]`, the kernel of the upper-left
diagonal coordinate of the Borel subgroup. Under the adjugate right action
`(P, Q)ᵀ · !![a, b; c, d] = (d P - b Q, -c P + a Q)ᵀ` on column frames `(P, Q)ᵀ` of a free module of
rank two, it is the stabiliser of the second vector `Q`. Over `ℤ / N` its preimage in `SL(2, ℤ)` is
the congruence subgroup `Γ₁(N)`, and it is the level of the points of exact order `N`. -/
def GL2Gamma1 : Subgroup (GL (Fin 2) R) :=
  ((MonoidHom.fst Rˣ Rˣ).comp (GL2Borel.diag (R := R))).ker.map (GL2Borel R).subtype

namespace GL2Gamma1

variable {R}

@[simp]
theorem mem_iff {g : GL (Fin 2) R} :
    g ∈ GL2Gamma1 R ↔
      (g : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, GL2Borel.apply_one_zero x⟩
    simpa using congrArg Units.val (MonoidHom.mem_ker.mp hx)
  · rintro ⟨h₀, h₁⟩
    exact ⟨⟨g, GL2Borel.mem_iff.mpr h₁⟩, MonoidHom.mem_ker.mpr (Units.ext (by simpa using h₀)),
      rfl⟩

theorem le_GL2Borel : GL2Gamma1 R ≤ GL2Borel R :=
  fun _ hg ↦ GL2Borel.mem_iff.mpr (mem_iff.mp hg).2

/-- Inside the Borel subgroup, `Γ₁` is the kernel of the upper-left diagonal coordinate. -/
theorem subgroupOf_GL2Borel :
    (GL2Gamma1 R).subgroupOf (GL2Borel R) =
      ((MonoidHom.fst Rˣ Rˣ).comp (GL2Borel.diag (R := R))).ker :=
  Subgroup.comap_map_eq_self_of_injective (GL2Borel R).subtype_injective _

/-- **`[B : Γ₁] = #Rˣ`**: the upper-left diagonal coordinate maps the Borel subgroup onto the
units, with kernel `Γ₁`. -/
theorem relIndex_GL2Borel : (GL2Gamma1 R).relIndex (GL2Borel R) = Nat.card Rˣ := by
  rw [Subgroup.relIndex, subgroupOf_GL2Borel, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (Prod.fst_surjective.comp GL2Borel.diag_surjective),
    Subgroup.card_top]

/-- The determinant maps `Γ₁` onto the units: `!![1, 0; 0, u]` has determinant `u`. -/
theorem map_det : (GL2Gamma1 R).map Matrix.GeneralLinearGroup.det = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ ⟨GL2Borel.mk 1 u 0, mem_iff.mpr (by simp), by simp⟩

/-- `-1` lies in `Γ₁` exactly when `-1 = 1` in `R`. -/
theorem neg_one_mem_iff : (-1 : GL (Fin 2) R) ∈ GL2Gamma1 R ↔ (-1 : R) = 1 := by
  simp

end GL2Gamma1

variable {R} in
/-- The determinant maps the Borel subgroup onto the units. -/
theorem GL2Borel.map_det : (GL2Borel R).map Matrix.GeneralLinearGroup.det = ⊤ :=
  top_le_iff.mp (GL2Gamma1.map_det.symm.le.trans (Subgroup.map_mono GL2Gamma1.le_GL2Borel))

end CommRing

/-- The matrix `diag(t₀, t₁) !![1, x; 0, 1]` is the scalar `t₀` times
`diag(1, t₁ / t₀) !![1, x; 0, 1]`. -/
theorem diagGL_mul_upperRightHom_eq_scalar_mul {R : Type*} [CommRing R] (t : Fin 2 → Rˣ)
    (x : R) :
    GeneralLinearGroup.diagonal t * GeneralLinearGroup.upperRightHom x =
      GeneralLinearGroup.scalar (Fin 2) (t 0) *
        (GeneralLinearGroup.diagonal ![1, t 1 / t 0] * GeneralLinearGroup.upperRightHom x) := by
  have h : (t 0 : R) * ((t 1 / t 0 : Rˣ) : R) = t 1 := by rw [← Units.val_mul, mul_div_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h]

section FiniteField

variable (F : Type u) [Field F] [Fintype F]

namespace GL2Borel

/-- **The order of the Borel subgroup** of `GL₂(𝔽_q)` is `q (q - 1)²`: two diagonal units and one
free upper-right entry. -/
theorem card_eq :
    Nat.card (GL2Borel F) = Fintype.card F * (Fintype.card F - 1) ^ 2 := by
  rw [Nat.card_congr (equivProd (R := F)), Nat.card_prod, Nat.card_prod, Nat.card_units,
    Nat.card_eq_fintype_card]
  ring

/-- **The index of the Borel subgroup** of `GL₂(𝔽_q)` is `q + 1`, the number of points of the
projective line — hence the dimension of the principal series induced from `B`. -/
theorem index_eq : (GL2Borel F).index = Fintype.card F + 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpos : 0 < Fintype.card F * (Fintype.card F - 1) ^ 2 :=
    Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hcard := Subgroup.card_mul_index (GL2Borel F)
  rw [card_eq, natCard_GL_fin_two, Nat.card_eq_fintype_card] at hcard
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  rw [hcard]
  ring

end GL2Borel

end FiniteField

namespace GL2

section CommRing

variable {F : Type u} [CommRing F]

/-- The determinant-one diagonal torus `{(a, a⁻¹)}` of `GL₂(F)`. -/
def diagTorusSL2 (F : Type u) [CommRing F] : Subgroup (Fˣ × Fˣ) :=
  MonoidHom.ker ((MonoidHom.id Fˣ).coprod (MonoidHom.id Fˣ))

/-- Membership in the determinant-one diagonal torus: the two entries multiply to `1`. -/
@[simp]
theorem mem_diagTorusSL2_iff {t : Fˣ × Fˣ} : t ∈ diagTorusSL2 F ↔ t.1 * t.2 = 1 := by
  simp [diagTorusSL2]

end CommRing

section Field

variable {F : Type u} [Field F] [Finite F]

omit [Finite F] in
/-- The cardinality of the determinant-one diagonal torus is `#F - 1`. -/
theorem natCard_diagTorusSL2 :
    Nat.card (diagTorusSL2 F) = Nat.card F - 1 := by
  -- `MonoidHom.ker` and `MonoidHom.mker` have the same carrier by definition.
  have hcongr : Nat.card (diagTorusSL2 F) =
      Nat.card (MonoidHom.mker ((MonoidHom.id Fˣ).coprod (MonoidHom.id Fˣ))) := rfl
  rw [hcongr, Nat.card_congr (MonoidHom.mkerCoprodIdEquiv (MonoidHom.id Fˣ)).symm.toEquiv,
    Nat.card_units F]

end Field

end GL2

namespace GL2Borel

section CommRing

variable {F : Type u} [CommRing F]

/-- The subgroup of the Borel subgroup `GL2Borel F` whose diagonal entries lie in a subgroup `T`
of the diagonal torus `Fˣ × Fˣ`. -/
def subgroupOfTorus (T : Subgroup (Fˣ × Fˣ)) : Subgroup (GL (Fin 2) F) :=
  (T.comap (GL2Borel.diag (R := F))).map (GL2Borel F).subtype

/-- `subgroupOfTorus T` is the image of the preimage of `T` under the diagonal projection. -/
theorem subgroupOfTorus_eq_map (T : Subgroup (Fˣ × Fˣ)) :
    subgroupOfTorus T = (T.comap (GL2Borel.diag (R := F))).map (GL2Borel F).subtype :=
  (rfl)

/-- Membership in the subgroup of the Borel attached to `T`. -/
theorem mem_subgroupOfTorus_iff {T : Subgroup (Fˣ × Fˣ)} {g : GL (Fin 2) F} :
    g ∈ subgroupOfTorus T ↔ ∃ hg : g ∈ GL2Borel F, GL2Borel.diag ⟨g, hg⟩ ∈ T := by
  constructor
  · intro h
    rcases Subgroup.mem_map.1 h with ⟨b, hb, hbg⟩
    rw [Subgroup.mem_comap] at hb
    have hg : g ∈ GL2Borel F := hbg ▸ b.property
    have hb' : (⟨g, hg⟩ : GL2Borel F) = b := Subtype.ext hbg.symm
    exact ⟨hg, hb' ▸ hb⟩
  · rintro ⟨hg, hT⟩
    exact Subgroup.mem_map.2 ⟨⟨g, hg⟩, by simpa using hT, rfl⟩

/-- The subgroup attached to `T` lies in the Borel subgroup. -/
theorem subgroupOfTorus_le_GL2Borel (T : Subgroup (Fˣ × Fˣ)) :
    subgroupOfTorus T ≤ GL2Borel F := by
  intro g hg
  rcases Subgroup.mem_map.1 hg with ⟨b, -, rfl⟩
  exact b.property

/-- The subgroup attached to `T` is monotone in `T`. -/
theorem subgroupOfTorus_mono {T T' : Subgroup (Fˣ × Fˣ)} (h : T ≤ T') :
    subgroupOfTorus T ≤ subgroupOfTorus T' := by
  intro g hg
  rcases (mem_subgroupOfTorus_iff).1 hg with ⟨hgB, hT⟩
  exact (mem_subgroupOfTorus_iff).2 ⟨hgB, h hT⟩

/-- The inclusion of `T` into `subgroupOfTorus T`, sending `(a, d)` to the diagonal matrix
`diag(a, d)`. -/
def torusToSubgroupOfTorus (T : Subgroup (Fˣ × Fˣ)) : T →* subgroupOfTorus T :=
  ((GL2Borel F).subtype.comp (GL2Borel.torusHom.comp T.subtype)).codRestrict
    (subgroupOfTorus T) fun t => by
      exact Subgroup.mem_map.2 ⟨GL2Borel.torusHom t.val,
        by simp [Subgroup.mem_comap], rfl⟩

/-- The underlying matrix of `torusToSubgroupOfTorus` is `GL2Borel.torusHom`. -/
@[simp]
theorem coe_torusToSubgroupOfTorus (T : Subgroup (Fˣ × Fˣ)) (t : T) :
    ((torusToSubgroupOfTorus T t : subgroupOfTorus T) : GL (Fin 2) F) =
      GL2Borel.torusHom t.val :=
  (rfl)

/-- The inclusion of `T` into `subgroupOfTorus T` is injective. -/
theorem torusToSubgroupOfTorus_injective (T : Subgroup (Fˣ × Fˣ)) :
    Function.Injective (torusToSubgroupOfTorus T) := by
  intro a b h
  have h' : ((GL2Borel.torusHom a.val : GL2Borel F) : GL (Fin 2) F) =
      ((GL2Borel.torusHom b.val : GL2Borel F) : GL (Fin 2) F) := by
    simpa only [coe_torusToSubgroupOfTorus] using congrArg Subtype.val h
  have h2 : GL2Borel.torusHom a.val = GL2Borel.torusHom b.val := Subtype.ext h'
  have h3 := congrArg GL2Borel.diag h2
  apply Subtype.ext
  simpa only [GL2Borel.diag_torusHom] using h3

/-- The upper unipotent matrix `!![1, x; 0, 1]` lies in every subgroup attached to `T`,
as an additive character valued in that subgroup. -/
def unipotentToSubgroupOfTorus (T : Subgroup (Fˣ × Fˣ)) : AddChar F (subgroupOfTorus T) where
  toFun x := ⟨Matrix.GeneralLinearGroup.upperRightHom x, by
    refine (mem_subgroupOfTorus_iff).2
      ⟨GL2Borel.upperRightHom_mem (R := F) x, ?_⟩
    have h : (⟨Matrix.GeneralLinearGroup.upperRightHom x,
        GL2Borel.upperRightHom_mem (R := F) x⟩ : GL2Borel F) = GL2Borel.unipotentHom x :=
      Subtype.ext (GL2Borel.coe_unipotentHom x).symm
    rw [h, GL2Borel.diag_unipotentHom]
    exact T.one_mem⟩
  map_zero_eq_one' := Subtype.ext Matrix.GeneralLinearGroup.upperRightHom.map_zero_eq_one
  map_add_eq_mul' x y :=
    Subtype.ext (Matrix.GeneralLinearGroup.upperRightHom.map_add_eq_mul x y)

/-- The underlying matrix of `unipotentToSubgroupOfTorus` is the upper-right elementary
matrix. -/
@[simp]
theorem coe_unipotentToSubgroupOfTorus (T : Subgroup (Fˣ × Fˣ)) (x : F) :
    ((unipotentToSubgroupOfTorus T x : subgroupOfTorus T) : GL (Fin 2) F) =
      Matrix.GeneralLinearGroup.upperRightHom x :=
  (rfl)

/-- The unipotent inclusion into `subgroupOfTorus T` is injective. -/
theorem unipotentToSubgroupOfTorus_injective (T : Subgroup (Fˣ × Fˣ)) :
    Function.Injective (unipotentToSubgroupOfTorus T) := by
  intro x y h
  have h' : ((unipotentToSubgroupOfTorus T x : subgroupOfTorus T) : GL (Fin 2) F) =
      ((unipotentToSubgroupOfTorus T y : subgroupOfTorus T) : GL (Fin 2) F) :=
    congrArg Subtype.val h
  rw [coe_unipotentToSubgroupOfTorus, coe_unipotentToSubgroupOfTorus] at h'
  exact Matrix.GeneralLinearGroup.injective_upperRightHom h'

/-- Every element of the subgroup attached to `T` is a diagonal element from `T` times an
upper unipotent element. -/
theorem exists_eq_torusToSubgroupOfTorus_mul_unipotentToSubgroupOfTorus
    {T : Subgroup (Fˣ × Fˣ)} (g : subgroupOfTorus T) :
    ∃ (t : T) (x : F), g = torusToSubgroupOfTorus T t * unipotentToSubgroupOfTorus T x := by
  obtain ⟨hg, hT⟩ := (mem_subgroupOfTorus_iff).1 g.property
  let b : GL2Borel F := ⟨g.val, hg⟩
  let x : F := (((GL2Borel.diag b).1⁻¹ : Fˣ) : F) *
    ((g.val : Matrix (Fin 2) (Fin 2) F) 0 1)
  refine ⟨⟨GL2Borel.diag b, hT⟩, x, ?_⟩
  apply Subtype.ext
  have hbval := congrArg (fun y : GL2Borel F => (y : GL (Fin 2) F))
    (GL2Borel.eq_torusHom_mul_unipotentHom b)
  simp only [Subgroup.coe_mul, coe_torusToSubgroupOfTorus, coe_unipotentToSubgroupOfTorus,
    GL2Borel.coe_unipotentHom] at hbval ⊢
  exact hbval

/-- Conjugation by a diagonal element scales the parameter of an upper unipotent element by the
ratio of the diagonal entries. -/
theorem torusToSubgroupOfTorus_conj_unipotentToSubgroupOfTorus
    {T : Subgroup (Fˣ × Fˣ)} (t : T) (x : F) :
    torusToSubgroupOfTorus T t * unipotentToSubgroupOfTorus T x *
        (torusToSubgroupOfTorus T t)⁻¹ =
      unipotentToSubgroupOfTorus T ((((t.val.1 / t.val.2 : Fˣ) : F)) * x) := by
  apply Subtype.ext
  have h := congrArg (fun y : GL2Borel F => (y : GL (Fin 2) F))
    (GL2Borel.unipotentHom_eq_conj (GL2Borel.torusHom t.val) x)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_torusToSubgroupOfTorus,
    coe_unipotentToSubgroupOfTorus, GL2Borel.coe_unipotentHom, GL2Borel.diag_torusHom] at h ⊢
  exact h.symm

/-- The subgroup attached to `T` is the product of `T` with the additive unipotent coordinate. -/
private noncomputable def subgroupOfTorusEquivProd (T : Subgroup (Fˣ × Fˣ)) :
    subgroupOfTorus T ≃ T × F :=
  (MulEquiv.subgroupCongr (subgroupOfTorus_eq_map T)).toEquiv.trans
    ((Subgroup.equivMapOfInjective (T.comap (GL2Borel.diag (R := F)))
        (GL2Borel F).subtype (GL2Borel F).subtype_injective).symm.toEquiv.trans
      (((GL2Borel.equivProd (R := F)).subtypeEquiv
        (p := fun b : GL2Borel F => b ∈ T.comap (GL2Borel.diag (R := F)))
        (q := fun p : (Fˣ × Fˣ) × F => p.1 ∈ T)
        (fun b => by simp [Subgroup.mem_comap])).trans
        Equiv.prodSubtypeFstEquivSubtypeProd))

/-- The cardinality of the subgroup attached to `T` is `#T · #F`. -/
theorem natCard_subgroupOfTorus (T : Subgroup (Fˣ × Fˣ)) :
    Nat.card (subgroupOfTorus T) = Nat.card T * Nat.card F := by
  rw [Nat.card_congr (subgroupOfTorusEquivProd T), Nat.card_prod]

/-- The subgroup attached to the determinant-one torus is `GL₂Borel` intersected with the
determinant kernel. -/
theorem subgroupOfTorus_diagTorusSL2_eq :
    subgroupOfTorus (GL2.diagTorusSL2 F) =
      GL2Borel F ⊓ Matrix.GeneralLinearGroup.det.ker := by
  ext g
  rw [mem_subgroupOfTorus_iff, Subgroup.mem_inf, MonoidHom.mem_ker]
  constructor
  · rintro ⟨hg, hT⟩
    refine ⟨hg, ?_⟩
    let b : GL2Borel F := ⟨g, hg⟩
    rw [GL2Borel.det_diag b]
    simpa [GL2.mem_diagTorusSL2_iff] using hT
  · rintro ⟨hg, hdet⟩
    refine ⟨hg, ?_⟩
    let b : GL2Borel F := ⟨g, hg⟩
    rw [GL2Borel.det_diag b] at hdet
    simpa [GL2.mem_diagTorusSL2_iff] using hdet

/-- The subgroup attached to the determinant-one torus is contained in the image of `SL₂(F)`. -/
theorem subgroupOfTorus_diagTorusSL2_le_range_toGL :
    subgroupOfTorus (GL2.diagTorusSL2 F) ≤
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range := by
  rw [subgroupOfTorus_diagTorusSL2_eq, SpecialLinearGroup.range_toGL_eq_ker_det]
  exact inf_le_right

/-- The subgroup attached to the full diagonal torus is `GL2Borel F`. -/
@[simp]
theorem subgroupOfTorus_top :
    subgroupOfTorus (⊤ : Subgroup (Fˣ × Fˣ)) = GL2Borel F := by
  ext g
  rw [mem_subgroupOfTorus_iff]
  constructor
  · rintro ⟨hg, -⟩
    exact hg
  · intro hg
    exact ⟨hg, Subgroup.mem_top _⟩

end CommRing

section Field

variable {F : Type u} [Field F] [Finite F]

/-- The relative index of the subgroup attached to the determinant-one torus in `SL₂(F)` is
`#F + 1`. -/
theorem relIndex_subgroupOfTorus_diagTorusSL2_range_toGL :
    ((subgroupOfTorus (GL2.diagTorusSL2 F)).relIndex
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range) = Nat.card F + 1 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let det : GL (Fin 2) F →* Fˣ := Matrix.GeneralLinearGroup.det
  rw [subgroupOfTorus_diagTorusSL2_eq, SpecialLinearGroup.range_toGL_eq_ker_det,
    Subgroup.inf_relIndex_right]
  have h := (GL2Borel F).index_map_mul_relIndex_ker det
    Matrix.GeneralLinearGroup.det_surjective
  rw [map_det, Subgroup.index_top, one_mul, index_eq] at h
  rw [Nat.card_eq_fintype_card]
  exact h

/-- The relative index of the subgroup attached to the determinant-one torus in `SL₂(F)` is
prime to `p`. -/
theorem coprime_relIndex_subgroupOfTorus_diagTorusSL2_range_toGL {p r : ℕ}
    (hF : Nat.card F = p ^ r) :
    Nat.Coprime ((subgroupOfTorus (GL2.diagTorusSL2 F)).relIndex
      (SpecialLinearGroup.toGL (n := Fin 2) (R := F)).range) p := by
  rw [relIndex_subgroupOfTorus_diagTorusSL2_range_toGL, hF]
  exact Nat.coprime_pow_add_one (TauCeti.ne_zero_of_natCard_eq_pow hF)

/-- The relative index of the full Borel subgroup in `GL₂(F)` is prime to `p`. -/
theorem coprime_relIndex_subgroupOfTorus_top {p r : ℕ} (hF : Nat.card F = p ^ r) :
    Nat.Coprime ((subgroupOfTorus (⊤ : Subgroup (Fˣ × Fˣ))).relIndex
      (⊤ : Subgroup (GL (Fin 2) F))) p := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hr0 : r ≠ 0 := TauCeti.ne_zero_of_natCard_eq_pow hF
  rw [Subgroup.relIndex_top_right, subgroupOfTorus_top, index_eq,
    ← Nat.card_eq_fintype_card, hF]
  exact Nat.coprime_pow_add_one hr0

end Field

end GL2Borel

end TauCeti
