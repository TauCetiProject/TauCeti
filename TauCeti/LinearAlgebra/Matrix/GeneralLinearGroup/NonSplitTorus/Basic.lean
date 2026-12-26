/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.unitsLeftMulMatrix` is the body of `TauCeti.GL2NonSplitTorusHom`, so it must be
-- imported publicly.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LeftMulMatrix
-- `TauCeti.GL2Borel` occurs in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
-- `Module.finBasisOfFinrankEq` is the body of `TauCeti.nonSplitTorusBasis`.
public import Mathlib.LinearAlgebra.Dimension.Free
-- `TauCeti.Algebra.normUnits` states the determinant of a torus element below.
public import TauCeti.RingTheory.Norm.Units
-- Non-public: `Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap`,
-- `Algebra.norm_ne_zero_iff`, `Module.natCard_eq_pow_finrank` and `Nat.card_units` are used only
-- inside proofs, so downstream importers do not pay for them.
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.GroupTheory.Index.Basic
-- Non-public: conjugation invariance of the shifted determinant is used only inside a proof.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
-- Non-public: lifting a unit of `E` lying in `F` to a unit of `F` is used only inside a proof.
import TauCeti.Algebra.Group.Units.Basic
-- Non-public: the order of `GL (Fin 2) F` over a finite field is used only inside the proof of
-- `TauCeti.GL2NonSplitTorus.index_eq`.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
-- Non-public: `Algebra.leftMulMatrix_algebraMap` is used only inside a proof.
import TauCeti.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.GroupWithZero.Units.Fintype
-- Non-public: surjectivity of the norm of finite fields is used only inside the proof of
-- `TauCeti.GL2NonSplitTorus.map_det`.
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The non-split torus of `GL₂`

Let `E/F` be a field extension of degree `2`. Choosing an `F`-basis of `E` presents multiplication
by an element of `E` as a `2 × 2` matrix over `F`, and multiplication by a *nonzero* element as an
element of `GL (Fin 2) F`. The image of `Eˣ` is the **non-split torus**
`TauCeti.GL2NonSplitTorus F E`, an abelian subgroup of `GL₂(F)` of order `q² - 1` when `F` has
`q` elements. It is the torus the cuspidal (discrete series) representations of `GL₂(𝔽_q)` are
parametrized by: a character of `Eˣ` in general position determines one of them through the
Deligne–Lusztig construction, which is *not* ordinary induction (the induced representation
`Ind_{Eˣ}^{GL₂(𝔽_q)}` has dimension `q(q - 1)`, while a cuspidal representation has dimension
`q - 1`). This is the elliptic counterpart of the *split* torus of diagonal matrices, whose
characters give the principal series by ordinary induction from the Borel subgroup.

The word *torus* is the algebraic-group one only when `E/F` is separable, which over a finite
field — the setting of the representation theory of `GL₂(𝔽_q)` — it always is. Degree `2` alone
also admits a purely inseparable `E/F` (characteristic `2` only), where, for an algebraic closure
`K` of `F`, the *algebra* `E ⊗[F] K` is the nonreduced `K[X]/(X²)` rather than `K × K`. The image
of `Eˣ` is then not a torus: after base change to `K` it is the unit group of `K[X]/(X²)`, which is
`Gₘ × Gₐ` — still smooth and reduced as a group, but with a nontrivial unipotent part — and its
non-scalar elements are not semisimple. The non-splitness result still holds in this case. However,
every square in `E` then lies in `F`, so every element of the subgroup has scalar square. This is
why `TauCeti.GL2NonSplitTorus.exists_sq_notMem_center` assumes separability.

"Non-split" is the assertion that, away from the scalars, the torus is not conjugate into the Borel
subgroup: `TauCeti.GL2NonSplitTorus.conj_notMem_gl2Borel` says that if `x : Eˣ` does not lie in `F`
then no conjugate of its matrix is upper triangular. Equivalently the matrix has no eigenvalue in
`F` — over a finite field its eigenvalues are a conjugate pair in `E ∖ F` — which is what makes
these the **elliptic** conjugacy classes of `GL₂(𝔽_q)`. The proof is that the determinant of
`x - a` is the norm `N_{E/F}(x - a)`, which is nonzero because `x - a` is.

The construction depends on the chosen basis `TauCeti.nonSplitTorusBasis`; a different choice
conjugates the subgroup, so the statements that are not conjugation-invariant are stated for this
choice.

## Main definitions

* `TauCeti.nonSplitTorusBasis`: a chosen `F`-basis of `E`, indexed by `Fin 2`.
* `TauCeti.GL2NonSplitTorusHom`: the embedding `Eˣ ↪ GL (Fin 2) F` by left multiplication.
* `TauCeti.GL2NonSplitTorus`: its range, the non-split torus.
* `TauCeti.GL2NonSplitTorus.unitsEquiv`: the resulting multiplicative equivalence `Eˣ ≃*` the
  torus.

## Main results

* `TauCeti.GL2NonSplitTorus.natCard_eq`: the torus has `q² - 1` elements over a finite field with
  `q` elements, and `TauCeti.GL2NonSplitTorus.index_eq`: its index is then `q (q - 1)`.
* `TauCeti.GL2NonSplitTorus.map_det`: over a finite field the determinant maps the torus onto
  `Fˣ`, because the determinant is the norm and the norm of finite fields is surjective.
* `TauCeti.GL2NonSplitTorus.notMem_range_scalar_gl2NonSplitTorusHom`: an element of the torus not
  coming from `F` is not a scalar matrix, hence is regular.
* `TauCeti.GL2NonSplitTorus.exists_sq_notMem_center`: if `E/F` is separable, the torus contains
  an element whose square is not a scalar matrix.
* `TauCeti.GL2NonSplitTorus.conj_notMem_of_det_sub_algebraMap_eq_zero`: a non-scalar element with
  an eigenvalue in `F` has no conjugate in the torus. In particular,
  `TauCeti.GL2NonSplitTorus.conj_notMem_gl2Borel` says an element of the torus not coming from `F`
  has no conjugate in the Borel subgroup, and
  `TauCeti.GL2NonSplitTorus.exists_forall_conj_notMem_gl2Borel`: such an element exists, so the
  torus is not conjugate into the Borel subgroup. What these contradict is
  `TauCeti.GL2Borel.exists_det_sub_algebraMap_eq_zero`, that a matrix with an upper-triangular
  conjugate has an eigenvalue in the base ring.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 5.2.
* C. Bonnafé, *Representations of `SL₂(𝔽_q)`* (2011), Chapter 1.
-/

public section

open Matrix

namespace TauCeti

variable {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E]

variable (F E) in
/-- A chosen `F`-basis of a degree-`2` extension `E/F`, indexed by `Fin 2`. The non-split torus is
the image of `Eˣ` under the matrix representation in this basis; another choice of basis conjugates
it. -/
noncomputable def nonSplitTorusBasis [Algebra.IsQuadraticExtension F E] :
    Module.Basis (Fin 2) F E :=
  have h2 := Algebra.IsQuadraticExtension.finrank_eq_two F E
  Module.finBasisOfFinrankEq F E h2

variable (F E) in
/-- **The embedding of the non-split torus**: a nonzero element of a degree-`2` extension `E/F`
acts on `E` by multiplication, hence, in the basis `TauCeti.nonSplitTorusBasis`, as an element of
`GL (Fin 2) F`. -/
noncomputable def GL2NonSplitTorusHom [Algebra.IsQuadraticExtension F E] : Eˣ →* GL (Fin 2) F :=
  unitsLeftMulMatrix (nonSplitTorusBasis F E)

variable (F E) in
/-- **The non-split (elliptic) torus** of `GL₂(F)` attached to a degree-`2` extension `E/F`: the
image of `Eˣ` under multiplication on `E`, read in the basis `TauCeti.nonSplitTorusBasis`. It is a
torus in the algebraic-group sense when `E/F` is separable, in particular whenever `F` is finite;
for a purely inseparable `E/F` it is the same subgroup, still non-split in the sense proved below,
but not an algebraic torus (see the module docstring). -/
noncomputable def GL2NonSplitTorus [Algebra.IsQuadraticExtension F E] : Subgroup (GL (Fin 2) F) :=
  (GL2NonSplitTorusHom F E).range

namespace GL2NonSplitTorus

variable [Algebra.IsQuadraticExtension F E]

/-- Membership in the non-split torus: a matrix lies in it exactly when it is left multiplication
by a unit of `E`. -/
theorem mem_iff {g : GL (Fin 2) F} :
    g ∈ GL2NonSplitTorus F E ↔ ∃ x : Eˣ, GL2NonSplitTorusHom F E x = g :=
  MonoidHom.mem_range

/-- The matrix underlying `GL2NonSplitTorusHom F E x` is multiplication by `x` in the basis
`TauCeti.nonSplitTorusBasis`. -/
@[simp, grind =]
theorem coe_gl2NonSplitTorusHom (x : Eˣ) :
    (GL2NonSplitTorusHom F E x : Matrix (Fin 2) (Fin 2) F) =
      Algebra.leftMulMatrix (nonSplitTorusBasis F E) (x : E) :=
  coe_unitsLeftMulMatrix (nonSplitTorusBasis F E) x

/-- Distinct elements of `Eˣ` give distinct matrices. -/
theorem gl2NonSplitTorusHom_injective : Function.Injective (GL2NonSplitTorusHom F E) :=
  unitsLeftMulMatrix_injective _

/-- **The non-split torus is a copy of `Eˣ`**: the embedding `TauCeti.GL2NonSplitTorusHom` is
injective, so it corestricts to a multiplicative equivalence from `Eˣ` onto the torus. This is what
transports a character of `Eˣ` to a character of the torus. -/
noncomputable def unitsEquiv : Eˣ ≃* GL2NonSplitTorus F E :=
  MonoidHom.ofInjective gl2NonSplitTorusHom_injective

/-- `TauCeti.GL2NonSplitTorus.unitsEquiv` is `TauCeti.GL2NonSplitTorusHom` on the nose. -/
@[simp, grind =]
theorem coe_unitsEquiv_apply (x : Eˣ) :
    ((unitsEquiv x : GL2NonSplitTorus F E) : GL (Fin 2) F) = GL2NonSplitTorusHom F E x :=
  (rfl)

/-- The torus is abelian: it is the image of the commutative group `Eˣ`. -/
instance : IsMulCommutative (GL2NonSplitTorus F E) :=
  Subgroup.range_isMulCommutative (GL2NonSplitTorusHom F E)

/-- The determinant of a torus element is the norm of the field element it comes from. -/
theorem val_det_gl2NonSplitTorusHom (x : Eˣ) :
    (Matrix.GeneralLinearGroup.det (GL2NonSplitTorusHom F E x) : F) = Algebra.norm F (x : E) :=
  val_det_unitsLeftMulMatrix _ x

/-- The trace of a torus element is the trace of the field element it comes from. -/
theorem trace_gl2NonSplitTorusHom (x : Eˣ) :
    Matrix.trace (GL2NonSplitTorusHom F E x : Matrix (Fin 2) (Fin 2) F) =
      Algebra.trace F E (x : E) :=
  trace_unitsLeftMulMatrix _ x

/-- **The determinant of a non-split-torus element is its field norm, as an equality of units.** -/
@[simp]
theorem det_gl2NonSplitTorusHom (x : Eˣ) :
    Matrix.GeneralLinearGroup.det (GL2NonSplitTorusHom F E x) = Algebra.normUnits F x := by
  apply Units.ext
  rw [Algebra.coe_normUnits]
  exact val_det_gl2NonSplitTorusHom x

/-- A unit of `F` is sent to the corresponding scalar matrix. -/
@[simp, grind =]
theorem gl2NonSplitTorusHom_map_algebraMap (a : Fˣ) :
    GL2NonSplitTorusHom F E (Units.map (algebraMap F E : F →* E) a) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) a :=
  unitsLeftMulMatrix_map_algebraMap _ a

/-- The scalar matrices lie in the non-split torus: it contains the centre of `GL₂(F)`. -/
theorem scalar_mem (a : Fˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) a ∈ GL2NonSplitTorus F E :=
  ⟨_, gl2NonSplitTorusHom_map_algebraMap a⟩

/-- `-1` lies in the non-split torus. -/
theorem neg_one_mem : (-1 : GL (Fin 2) F) ∈ GL2NonSplitTorus F E := by
  simpa using scalar_mem (F := F) (E := E) (-1)

/-- A scalar matrix, read back through `TauCeti.GL2NonSplitTorus.unitsEquiv`, is the unit of `F`
it came from, pushed into `E`. -/
@[simp]
theorem unitsEquiv_symm_scalar (a : Fˣ) :
    (unitsEquiv).symm ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) a, scalar_mem a⟩ =
      Units.map (algebraMap F E : F →* E) a := by
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext (by rw [coe_unitsEquiv_apply, gl2NonSplitTorusHom_map_algebraMap])

/-- **The order of the non-split torus**: it has one element for each nonzero element of `E`, so
over a field with `q` elements it has `q² - 1` of them. (Over an infinite `F` both sides are `0`,
the `Nat.card` of an infinite type.) -/
theorem natCard_eq : Nat.card (GL2NonSplitTorus F E) = Nat.card F ^ 2 - 1 := by
  have h2 := Algebra.IsQuadraticExtension.finrank_eq_two F E
  rw [← Nat.card_congr unitsEquiv.toEquiv, Nat.card_units,
    Module.natCard_eq_pow_finrank (K := F) (V := E), h2]

/-- **The index of the non-split torus**: over a field with `q` elements the torus has `q² - 1`
elements inside a group of order `(q² - 1) q (q - 1)`, so its index is `q (q - 1)`. It is the
number of summands in a class function induced from the torus, and hence the dimension of a
representation induced from a character of `Eˣ`. -/
theorem index_eq [Finite F] : (GL2NonSplitTorus F E).index =
    Nat.card F * (Nat.card F - 1) := by
  let _ := Fintype.ofFinite F
  refine index_eq_of_natCard_eq_mul ?_ natCard_eq ?_
  · rw [Nat.card_eq_fintype_card]
    have := Fintype.one_lt_card (α := F)
    have := Nat.le_self_pow two_ne_zero (Fintype.card F)
    omega
  · simpa only [Nat.card_eq_fintype_card] using natCard_GL_fin_two_eq_sq_sub_one_mul F

/-- **The determinant is surjective on the non-split torus** over a finite field: the determinant
of a torus element is the norm of the unit of `E` it comes from, and the norm `Eˣ → Fˣ` of an
extension of finite fields is surjective. -/
theorem map_det [Finite F] : (GL2NonSplitTorus F E).map Matrix.GeneralLinearGroup.det = ⊤ := by
  have : Finite E := Module.finite_of_finite F
  refine eq_top_iff.2 fun u _ ↦ ?_
  obtain ⟨x, hx⟩ := FiniteField.unitsMap_norm_surjective F E u
  refine ⟨_, mem_iff.2 ⟨x, rfl⟩, Units.ext ?_⟩
  rw [val_det_gl2NonSplitTorusHom, ← hx, Units.coe_map]

/-- An element of the non-split torus not coming from `F` is not a scalar matrix: multiplication by
`x` on `E` is multiplication by an element of `F` exactly when `x` lies in `F`. It is therefore
regular, which is what makes its centralizer computable. -/
theorem notMem_range_scalar_gl2NonSplitTorusHom {x : Eˣ}
    (hx : (x : E) ∉ Set.range (algebraMap F E)) :
    (GL2NonSplitTorusHom F E x : Matrix (Fin 2) (Fin 2) F) ∉
      Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨c, hc⟩
  refine hx ⟨c, Algebra.leftMulMatrix_injective (nonSplitTorusBasis F E) ?_⟩
  rw [Algebra.leftMulMatrix_algebraMap, ← coe_gl2NonSplitTorusHom]
  exact hc

/-- A separable quadratic extension gives a non-split Cartan containing an element
with nonscalar square, even over the field of two elements. -/
theorem exists_sq_notMem_center [Algebra.IsSeparable F E] :
    ∃ x ∈ GL2NonSplitTorus F E, x ^ 2 ∉ Subgroup.center (GL (Fin 2) F) := by
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one F E
  -- An automorphism fixing all squares fixes both x² and (x + 1)², hence x.
  obtain ⟨x, hx⟩ : ∃ x : E, σ (x ^ 2) ≠ x ^ 2 := by
    by_contra! h
    apply hσ
    ext x
    have h₁ := h x
    have h₂ := h (x + 1)
    rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at h₁
    rw [map_pow, map_add, map_one, sq_eq_sq_iff_eq_or_eq_neg] at h₂
    rw [AlgEquiv.one_apply]
    grind
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  let u := Units.mk0 x hx0
  refine ⟨GL2NonSplitTorusHom F E u, GL2NonSplitTorus.mem_iff.mpr ⟨u, rfl⟩, ?_⟩
  rw [← map_pow, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  apply GL2NonSplitTorus.notMem_range_scalar_gl2NonSplitTorusHom
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  rintro ⟨a, ha⟩
  exact hx (ha ▸ σ.commutes a)

/-- The key computation behind non-splitness: for `x : E` outside `F`, the matrix of multiplication
by `x` has no eigenvalue `a : F`. -/
theorem det_sub_algebraMap_ne_zero {x : E} (hx : x ∉ Set.range (algebraMap F E)) (a : F) :
    (Algebra.leftMulMatrix (nonSplitTorusBasis F E) x -
      algebraMap F (Matrix (Fin 2) (Fin 2) F) a).det ≠ 0 := by
  have hxa : x - algebraMap F E a ≠ 0 := fun h => hx ⟨a, (sub_eq_zero.mp h).symm⟩
  rw [← (Algebra.leftMulMatrix (nonSplitTorusBasis F E)).commutes a, ← map_sub,
    ← Algebra.norm_eq_matrix_det]
  exact Algebra.norm_ne_zero_iff.mpr hxa

/-- **A non-scalar element with an eigenvalue in `F` has no conjugate in the non-split torus.**
An element of the torus is either scalar or has no eigenvalue in `F`
(`TauCeti.GL2NonSplitTorus.det_sub_algebraMap_ne_zero`), and both conditions are invariant under
conjugation. -/
theorem conj_notMem_of_det_sub_algebraMap_eq_zero {g : GL (Fin 2) F}
    (hg : (g : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2))) {a : F}
    (ha : ((g : Matrix (Fin 2) (Fin 2) F) -
      algebraMap F (Matrix (Fin 2) (Fin 2) F) a).det = 0) (x : GL (Fin 2) F) :
    x⁻¹ * g * x ∉ GL2NonSplitTorus F E := by
  intro hmem
  obtain ⟨v, hv⟩ := mem_iff.mp hmem
  -- the conjugated matrix is multiplication by `v`
  have hmat : ((x⁻¹ * g * x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Algebra.leftMulMatrix (nonSplitTorusBasis F E) (v : E) := by
    rw [← coe_gl2NonSplitTorusHom, hv]
  -- conjugation does not change the determinant of `g - a`
  have hdet : (((x⁻¹ * g * x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) -
      algebraMap F (Matrix (Fin 2) (Fin 2) F) a).det = 0 := by
    rw [Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.det_sub_algebraMap_conj, ha]
  -- so the norm of `v - a` vanishes, forcing `v` into `F`
  have hnorm : Algebra.norm F ((v : E) - algebraMap F E a) = 0 := by
    rw [Algebra.norm_eq_matrix_det (nonSplitTorusBasis F E), map_sub,
      (Algebra.leftMulMatrix (nonSplitTorusBasis F E)).commutes, ← hmat, hdet]
  have hvF : (v : E) = algebraMap F E a := sub_eq_zero.mp (Algebra.norm_eq_zero_iff.mp hnorm)
  -- the conjugate is then a central scalar matrix, so `g` is scalar
  obtain ⟨b, rfl⟩ := (mem_range_iff_exists_units_map_eq (algebraMap F E) v).mp ⟨a, hvF.symm⟩
  have hscal : x⁻¹ * g * x = Matrix.GeneralLinearGroup.scalar (Fin 2) b := by
    rw [← hv, gl2NonSplitTorusHom_map_algebraMap]
  have hgeq : g = Matrix.GeneralLinearGroup.scalar (Fin 2) b := by
    have hgx : g = x * (x⁻¹ * g * x) * x⁻¹ := by group
    rw [hgx, hscal, ← Matrix.GeneralLinearGroup.scalar_commute, mul_assoc, mul_inv_cancel,
      mul_one]
  exact hg ⟨(b : F), by rw [hgeq, Matrix.GeneralLinearGroup.coe_scalar]⟩

/-- **The torus is non-split**: if `x : Eˣ` does not come from `F`, then no conjugate of the
corresponding matrix is upper triangular. Equivalently, that matrix has no eigenvalue in `F`, which
over a finite field is what makes its conjugacy class elliptic. -/
theorem conj_notMem_gl2Borel {x : Eˣ} (hx : (x : E) ∉ Set.range (algebraMap F E))
    (g : GL (Fin 2) F) :
    g * GL2NonSplitTorusHom F E x * g⁻¹ ∉ GL2Borel F := fun hmem => by
  obtain ⟨a, ha⟩ := GL2Borel.exists_det_sub_algebraMap_eq_zero hmem
  rw [coe_gl2NonSplitTorusHom] at ha
  exact det_sub_algebraMap_ne_zero hx a ha

/-- **The non-split torus is not conjugate into the Borel subgroup**: it contains an element no
conjugate of which is upper triangular. This is exactly what distinguishes it from the split torus
of diagonal matrices, which lies in the Borel subgroup outright, and it is why the cuspidal
representations attached to it are absent from every principal series. -/
theorem exists_forall_conj_notMem_gl2Borel :
    ∃ u ∈ GL2NonSplitTorus F E, ∀ g : GL (Fin 2) F, g * u * g⁻¹ ∉ GL2Borel F := by
  obtain ⟨x, hx⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
  have hx0 : x ≠ 0 := fun h => hx ⟨0, by rw [map_zero, h]⟩
  exact ⟨GL2NonSplitTorusHom F E (Units.mk0 x hx0), ⟨_, rfl⟩, conj_notMem_gl2Borel hx⟩

end GL2NonSplitTorus

end TauCeti
