/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Solvable
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.GroupTheory.DoubleCoset.Generation
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Solvable
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Solvable

/-!
# The upper-triangular subgroup of `SL₂`

The standard Borel subgroup of `SL₂(R)` consists of the determinant-one upper-triangular
matrices. Over a field, its two Bruhat cells are represented by the identity and by
`ModularGroup.S = !![0, -1; 1, 0]`. Thus the Borel together with `ModularGroup.S` generates
`SL₂`, and no larger solvable subgroup can contain it whenever the field has a nonzero
element whose square is not one. In particular, this holds over every infinite field.

The maximal-solvability theorem is the abstract-group input for proving that the
upper-triangular closed subgroup scheme of `SL₂` is a Borel subgroup. The hypothesis that the
field has a nonzero element whose square is not one is used only to rule out solvability of
`SL₂`; the Bruhat decomposition itself holds over every field. Entrywise mapping makes the
construction functorial in the coefficient ring.

Both Bruhat cells transport along a group homomorphism out of `SL₂`: the range is covered by
the image of the Borel and the double coset of the image of `ModularGroup.S`, and the two cells
stay disjoint when the homomorphism is injective. This is how a rank-one subgroup of a larger
group inherits the rank-one Bruhat calculus.

## Main declarations

* `TauCeti.SL2Borel`: the upper-triangular subgroup of `SL₂`.
* `TauCeti.SL2Borel.map`: entrywise mapping along a ring homomorphism.
* `TauCeti.SL2Borel.coe_mk_eq_diag2nUnit_mul_transvection`: an upper-triangular matrix is the
  diagonal matrix of its unit times an upper transvection.
* `TauCeti.SL2Borel.mem_doubleCoset_modularGroup_S_iff`: over any commutative ring, the big cell
  of the rank-one Bruhat decomposition consists of the elements whose lower-left entry is a unit.
* `TauCeti.SL2Borel.disjoint_map_doubleCoset_modularGroup_S`: along an injective homomorphism out
  of `SL₂` over a nontrivial commutative ring, the image of the Borel and the big cell are disjoint.
* `TauCeti.SL2Borel.mem_range_iff_mem_map_or_mem_doubleCoset_modularGroup_S`: along any
  homomorphism out of `SL₂` over a field, the range is the union of the two cells.
* `TauCeti.SL2Borel.closure_insert_modularGroup_S_eq_top`: the Borel and the Weyl element generate
  `SL₂`.
* `TauCeti.SL2Borel.le_of_isSolvable`: a solvable subgroup containing the Borel is contained in it
  when the field contains a nonzero element whose square is not one.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, §28.3.
* R. Steinberg, *Lectures on Chevalley Groups*, §3.
-/

public section

open scoped MatrixGroups

namespace TauCeti

universe u v

/-- The standard upper-triangular subgroup of `SL₂(R)`, obtained by pulling the
upper-triangular subgroup of `GL₂(R)` back along the canonical inclusion. -/
def SL2Borel (R : Type u) [CommRing R] : Subgroup SL(2, R) :=
  (GL2Borel R).comap Matrix.SpecialLinearGroup.toGL

/-- The standard Borel subgroup of `SL₂(R)` is the preimage of the upper-triangular subgroup of
`GL₂(R)`. -/
theorem SL2Borel_def (R : Type u) [CommRing R] :
    SL2Borel R = (GL2Borel R).comap Matrix.SpecialLinearGroup.toGL := by
  rw [SL2Borel]

namespace SL2Borel

section CommRing

variable {R : Type u} [CommRing R]

/-- An element of `SL₂(R)` belongs to the standard Borel exactly when its lower-left entry
vanishes. -/
@[simp]
theorem mem_iff {g : SL(2, R)} :
    g ∈ SL2Borel R ↔ (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
  rw [SL2Borel, Subgroup.mem_comap, GL2Borel.mem_iff,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix]

/-- The lower-left entry of an element of the standard Borel subgroup vanishes. -/
@[simp]
theorem apply_one_zero (g : SL2Borel R) :
    (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
  mem_iff.mp g.property

/-- **Left cosets of the standard Borel subgroup are first columns up to units.** Two elements of
`SL₂(R)` lie in the same left coset of the standard Borel subgroup exactly when their first
columns differ by a unit of `R`. -/
theorem inv_mul_mem_iff_exists_col_zero_eq_smul {g h : SL(2, R)} :
    g⁻¹ * h ∈ SL2Borel R ↔ ∃ c : Rˣ,
      (h : Matrix (Fin 2) (Fin 2) R).col 0 = (c : R) • (g : Matrix (Fin 2) (Fin 2) R).col 0 := by
  rw [mem_iff]
  have hh : (h : Matrix (Fin 2) (Fin 2) R) =
      (g : Matrix (Fin 2) (Fin 2) R) * ((g⁻¹ * h : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  constructor
  · intro h10
    -- The diagonal entries of the upper-triangular matrix `g⁻¹ h` are inverse units.
    have hdet := (g⁻¹ * h).det_coe
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
    refine ⟨⟨_, _, hdet, (mul_comm _ _).trans hdet⟩, funext fun i ↦ ?_⟩
    rw [hh, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero,
      Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Units.val_mk, mul_comm]
  · rintro ⟨c, hc⟩
    -- The first column of `g⁻¹ h` is `c` times the first column of `g⁻¹ g = 1`.
    have hcol (j : Fin 2) : (h : Matrix (Fin 2) (Fin 2) R) j 0 =
        c * (g : Matrix (Fin 2) (Fin 2) R) j 0 := congrFun hc j
    have h1 : ((g⁻¹ * g : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by simp
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply] at h1 ⊢
    simp_rw [hcol, mul_left_comm _ (c : R), ← Finset.mul_sum, h1, mul_zero]

/-- The upper-triangular determinant-one matrix with diagonal entries `a`, `a⁻¹` and
upper-right entry `b`. -/
def mk (a : Rˣ) (b : R) : SL2Borel R :=
  ⟨.mk !![(a : R), b; 0, ((a⁻¹ : Rˣ) : R)] (by simp [Matrix.det_fin_two_of]),
    mem_iff.mpr (by simp)⟩

/-- The matrix underlying `mk a b`. -/
@[simp]
theorem coe_mk (a : Rˣ) (b : R) :
    (mk a b : Matrix (Fin 2) (Fin 2) R) = !![(a : R), b; 0, ((a⁻¹ : Rˣ) : R)] := by
  rw [mk, Matrix.SpecialLinearGroup.coe_mk]

/-- Apply a ring homomorphism entrywise to an upper-triangular determinant-one matrix. -/
def map {S : Type v} [CommRing S] (phi : R →+* S) : SL2Borel R →* SL2Borel S :=
  ((Matrix.SpecialLinearGroup.map phi).domRestrict (SL2Borel R)).codRestrict
    (SL2Borel S) fun g ↦ by
      rw [mem_iff]
      rw [MonoidHom.domRestrict_apply, Matrix.SpecialLinearGroup.map_apply_coe,
        Matrix.map_apply, apply_one_zero, map_zero]

/-- The special-linear matrix underlying an entrywise-mapped Borel element is the entrywise map
of its underlying matrix. -/
@[simp]
theorem coe_map {S : Type v} [CommRing S] (phi : R →+* S) (g : SL2Borel R) :
    (map phi g : SL(2, S)) = Matrix.SpecialLinearGroup.map phi g.val := by
  simp only [map, MonoidHom.codRestrict_apply, MonoidHom.domRestrict_apply]

/-- The `(i, j)` entry of the entrywise map of `g` is the image under `phi` of the `(i, j)`
entry of `g`. -/
theorem map_apply {S : Type v} [CommRing S] (phi : R →+* S) (g : SL2Borel R)
    (i j : Fin 2) :
    (map phi g : SL(2, S)) i j = phi ((g : SL(2, R)) i j) := by
  rw [coe_map, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]

/-- Entrywise mapping sends a matrix in standard coordinates to the matrix obtained by mapping
both parameters. -/
@[simp]
theorem map_mk {S : Type v} [CommRing S] (phi : R →+* S) (a : Rˣ) (b : R) :
    map phi (mk a b) = mk (Units.map phi a) (phi b) := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise mapping along the identity ring homomorphism is the identity. -/
@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (SL2Borel R) := by
  ext x i j
  simp only [map_apply, RingHom.id_apply, MonoidHom.id_apply]

/-- Successive entrywise maps agree with mapping along the composite ring homomorphism. -/
@[simp]
theorem map_comp {S T : Type*} [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    map (g.comp f) = (map g).comp (map f) := by
  ext x i j
  simp only [map_apply, RingHom.coe_comp, Function.comp_apply, MonoidHom.coe_comp]

/-- The canonical inclusion from the `SL₂` Borel to the `GL₂` Borel. -/
def toGL2Borel : SL2Borel R →* GL2Borel R :=
  Matrix.SpecialLinearGroup.toGL.subgroupComap (GL2Borel R)

/-- The inclusion of the `SL₂` Borel into the `GL₂` Borel does not change the underlying
general linear matrix. -/
@[simp]
theorem coe_toGL2Borel (g : SL2Borel R) :
    (toGL2Borel g : GL (Fin 2) R) = Matrix.SpecialLinearGroup.toGL g.val :=
  MonoidHom.subgroupComap_apply_coe _ _ g

/-- The inclusion from the `SL₂` Borel to the `GL₂` Borel is injective. -/
theorem toGL2Borel_injective : Function.Injective (toGL2Borel (R := R)) :=
  MonoidHom.subgroupComap_injective _ _ Matrix.SpecialLinearGroup.toGL_injective

/-- The upper-left diagonal entry of an `SL₂` Borel matrix, bundled as a unit. -/
def diag : SL2Borel R →* Rˣ :=
  (MonoidHom.fst Rˣ Rˣ).comp (GL2Borel.diag.comp toGL2Borel)

/-- The value of the diagonal parameter is the upper-left matrix entry. -/
@[simp]
theorem diag_val (g : SL2Borel R) :
    (diag g : R) = (g : Matrix (Fin 2) (Fin 2) R) 0 0 := by
  rw [diag, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.coe_fst, GL2Borel.diag_fst_val,
    coe_toGL2Borel, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]

/-- The free upper-right parameter of an `SL₂` Borel matrix. -/
def upperRight (g : SL2Borel R) : R :=
  (g : Matrix (Fin 2) (Fin 2) R) 0 1

/-- The upper-right parameter is the upper-right matrix entry. -/
theorem upperRight_apply (g : SL2Borel R) :
    upperRight g = (g : Matrix (Fin 2) (Fin 2) R) 0 1 := by
  rw [upperRight]

/-- The diagonal parameter of a matrix built by `mk` is its first argument. -/
@[simp]
theorem diag_mk (a : Rˣ) (b : R) : diag (mk a b) = a := by
  ext
  simp

/-- The upper-right parameter of a matrix built by `mk` is its second argument. -/
@[simp]
theorem upperRight_mk (a : Rˣ) (b : R) : upperRight (mk a b) = b := by
  simp [upperRight]

/-- Every `SL₂` Borel matrix is recovered from its diagonal and upper-right parameters. -/
@[simp]
theorem mk_diag_upperRight (g : SL2Borel R) : mk (diag g) (upperRight g) = g := by
  have hdet := g.val.property
  rw [Matrix.det_fin_two, apply_one_zero, mul_zero, sub_zero] at hdet
  have hinv : (((diag g)⁻¹ : Rˣ) : R) = (g : Matrix (Fin 2) (Fin 2) R) 1 1 := by
    apply Units.inv_eq_of_mul_eq_one_right
    simpa only [diag_val] using hdet
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperRight, hinv]

/-- An upper-triangular determinant-one matrix is the diagonal matrix `diag(a, a⁻¹)` times the
upper transvection with parameter `a⁻¹ b`. -/
theorem coe_mk_eq_diag2nUnit_mul_transvection (a : Rˣ) (b : R) :
    (mk a b : SL(2, R)) =
      Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1) a *
        Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1)
          (((a⁻¹ : Rˣ) : R) * b) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_mk, Matrix.SpecialLinearGroup.diag2nUnit_coe,
    Matrix.SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

/-- An `SL₂` Borel matrix is equivalently a diagonal unit and a free upper-right entry. -/
def equivProd : SL2Borel R ≃ Rˣ × R where
  toFun g := (diag g, upperRight g)
  invFun p := mk p.1 p.2
  left_inv := mk_diag_upperRight
  right_inv p := by
    ext <;> simp

/-- The product equivalence records the diagonal unit and upper-right entry. -/
@[simp]
theorem equivProd_apply (g : SL2Borel R) :
    equivProd g = (diag g, upperRight g) :=
  (rfl)

/-- The inverse product equivalence constructs the matrix with the given parameters. -/
@[simp]
theorem equivProd_symm_apply (p : Rˣ × R) :
    (equivProd (R := R)).symm p = mk p.1 p.2 :=
  (rfl)

/-- The upper-triangular subgroup of `SL₂(R)` is solvable. -/
instance instIsSolvable : Group.IsSolvable (SL2Borel R) :=
  Group.isSolvable_of_isSolvable_injective (toGL2Borel_injective (R := R))

/-- **The lower-left entry detects the big cell, one direction**: every element of `B S B` has an
invertible lower-left entry, the product of two diagonal units. The public interface is the
two-way `TauCeti.SL2Borel.mem_doubleCoset_modularGroup_S_iff`. -/
private theorem isUnit_apply_one_zero_of_mem_doubleCoset_modularGroup_S {g : SL(2, R)}
    (hg : g ∈ DoubleCoset.doubleCoset (((ModularGroup.S : SL(2, ℤ)) : SL(2, R)))
      (SL2Borel R : Set SL(2, R)) (SL2Borel R : Set SL(2, R))) :
    IsUnit (g 1 0) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  have hx10 : x 1 0 = 0 := mem_iff.mp hx
  have hy10 : y 1 0 = 0 := mem_iff.mp hy
  have hxdet : x 0 0 * x 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hx10, mul_zero, sub_zero] using x.property
  have hydet : y 0 0 * y 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hy10, mul_zero, sub_zero] using y.property
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    TauCeti.Matrix.SpecialLinearGroup.coe_modularGroup_S]
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.head_cons, neg_mul, one_mul, zero_mul, add_zero, hx10, hy10,
    mul_zero, mul_one, zero_add] using
    (IsUnit.of_mul_eq_one_right _ hxdet).mul (IsUnit.of_mul_eq_one _ hydet)

/-- **The normalized Bruhat factorization.** If the lower-left entry of `g` is the unit `c`,
then its left unipotent parameter is `g 0 0 / c`, and its right Borel factor has diagonal `c`
and upper-right entry `g 1 1`. -/
theorem mk_mul_modularGroup_S_mul_mk (g : SL(2, R)) (c : Rˣ) (hc : (c : R) = g 1 0) :
    (mk 1 (g 0 0 * ((c⁻¹ : Rˣ) : R)) : SL(2, R)) *
      ((ModularGroup.S : SL(2, ℤ)) : SL(2, R)) * mk c (g 1 1) = g := by
  symm
  have hdet := g.property
  rw [Matrix.det_fin_two] at hdet
  have hcg : ((c⁻¹ : Rˣ) : R) * g 1 0 = 1 := by
    rw [← hc]
    exact c.inv_mul
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    TauCeti.Matrix.SpecialLinearGroup.coe_modularGroup_S, coe_mk, coe_mk, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [mul_assoc]
  · simp
    linear_combination (-((c⁻¹ : Rˣ) : R)) * hdet - g 0 1 * hcg
  · simp [hc]
  · simp

/-- An invertible lower-left entry supplies the normalized Bruhat factorization. -/
private theorem mem_doubleCoset_modularGroup_S_of_isUnit_apply_one_zero {g : SL(2, R)}
    (hg : IsUnit (g 1 0)) :
    g ∈ DoubleCoset.doubleCoset (((ModularGroup.S : SL(2, ℤ)) : SL(2, R)))
      (SL2Borel R : Set SL(2, R)) (SL2Borel R : Set SL(2, R)) := by
  obtain ⟨c, hc⟩ := hg
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨mk 1 (g 0 0 * ((c⁻¹ : Rˣ) : R)), (mk _ _).property, mk c (g 1 1), (mk _ _).property,
      (mk_mul_modularGroup_S_mul_mk g c hc).symm⟩

/-- **The lower-left entry detects the big cell.** An element of `SL₂(R)` lies in the double
coset of `ModularGroup.S` by the standard Borel exactly when its lower-left entry is a unit.

Not a `simp` lemma: `TauCeti.mem_doubleCoset_iff_mk_mem_orbit` rewrites double-coset membership
to orbit membership, so the left-hand side is not simp-normal. -/
theorem mem_doubleCoset_modularGroup_S_iff {g : SL(2, R)} :
    g ∈ DoubleCoset.doubleCoset (((ModularGroup.S : SL(2, ℤ)) : SL(2, R)))
      (SL2Borel R : Set SL(2, R)) (SL2Borel R : Set SL(2, R)) ↔ IsUnit (g 1 0) :=
  ⟨isUnit_apply_one_zero_of_mem_doubleCoset_modularGroup_S,
    mem_doubleCoset_modularGroup_S_of_isUnit_apply_one_zero⟩

variable {G : Type v} [Group G]

/-- Along an injective homomorphism out of `SL₂` over a nontrivial commutative ring, the image
of the upper-triangular subgroup is disjoint from the big cell of the image of
`ModularGroup.S`. -/
theorem disjoint_map_doubleCoset_modularGroup_S [Nontrivial R] {f : SL(2, R) →* G}
    (hf : Function.Injective f) :
    Disjoint ((SL2Borel R).map f : Set G)
      (DoubleCoset.doubleCoset (f ((ModularGroup.S : SL(2, ℤ)) : SL(2, R)))
        ((SL2Borel R).map f : Set G) ((SL2Borel R).map f : Set G)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨g, hg, rfl⟩ hcell
  rw [Subgroup.coe_map, DoubleCoset.mem_doubleCoset_image_iff hf,
    mem_doubleCoset_modularGroup_S_iff] at hcell
  exact hcell.ne_zero (mem_iff.mp hg)

end CommRing

section Field

variable {F : Type u} [Field F]

/-- An element outside the upper-triangular subgroup of `SL₂(F)` lies in the big Bruhat cell
represented by `ModularGroup.S`. -/
theorem mem_doubleCoset_modularGroup_S_of_notMem {g : SL(2, F)} (hg : g ∉ SL2Borel F) :
    g ∈ DoubleCoset.doubleCoset (((ModularGroup.S : SL(2, ℤ)) : SL(2, F)))
      (SL2Borel F : Set SL(2, F)) (SL2Borel F : Set SL(2, F)) :=
  mem_doubleCoset_modularGroup_S_of_isUnit_apply_one_zero
    (isUnit_iff_ne_zero.mpr (mem_iff.not.mp hg))

variable {G : Type v} [Group G]

/-- **The rank-one Bruhat cover along a homomorphism.** The range of a homomorphism out of
`SL₂(F)` is the union of the image of the upper-triangular subgroup and the double coset of the
image of `ModularGroup.S` by that image. -/
theorem mem_range_iff_mem_map_or_mem_doubleCoset_modularGroup_S (f : SL(2, F) →* G) {g : G} :
    g ∈ f.range ↔ g ∈ (SL2Borel F).map f ∨
      g ∈ DoubleCoset.doubleCoset (f ((ModularGroup.S : SL(2, ℤ)) : SL(2, F)))
        ((SL2Borel F).map f : Set G) ((SL2Borel F).map f : Set G) := by
  constructor
  · rintro ⟨h, rfl⟩
    by_cases hh : h ∈ SL2Borel F
    · exact Or.inl (Subgroup.mem_map_of_mem f hh)
    · rw [Subgroup.coe_map, ← DoubleCoset.image_doubleCoset]
      exact Or.inr (Set.mem_image_of_mem f (mem_doubleCoset_modularGroup_S_of_notMem hh))
  · rintro (hg | hg)
    · exact Subgroup.map_le_range f (SL2Borel F) hg
    · rw [Subgroup.coe_map, ← DoubleCoset.image_doubleCoset] at hg
      exact MonoidHom.mem_range.mpr (Set.mem_range.mp (Set.image_subset_range f _ hg))

/-- The upper-triangular subgroup and the Weyl element `ModularGroup.S` generate `SL₂(F)`. -/
theorem closure_insert_modularGroup_S_eq_top :
    Subgroup.closure
        (insert (((ModularGroup.S : SL(2, ℤ)) : SL(2, F)))
          (SL2Borel F : Set SL(2, F))) = ⊤ :=
  Subgroup.closure_insert_eq_top_of_notMem_imp_mem_doubleCoset (SL2Borel F)
    ((ModularGroup.S : SL(2, ℤ)) : SL(2, F)) mem_doubleCoset_modularGroup_S_of_notMem

/-- Every solvable subgroup of `SL₂(F)` that contains the standard Borel is contained in it if
`F` has a nonzero element whose square is not one. -/
theorem le_of_isSolvable (hF : ∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1)
    (P : Subgroup SL(2, F)) [Group.IsSolvable P]
    (hBP : SL2Borel F ≤ P) : P ≤ SL2Borel F :=
  (Subgroup.eq_of_isSolvable_of_not_isSolvable_of_notMem_imp_mem_doubleCoset
    (SL2Borel F) P ((ModularGroup.S : SL(2, ℤ)) : SL(2, F))
    (Matrix.SpecialLinearGroup.not_isSolvable_fin_two F hF)
    mem_doubleCoset_modularGroup_S_of_notMem hBP).le

/-- Every solvable subgroup of `SL₂` over an infinite field that contains the standard Borel
is contained in it. -/
theorem le_of_isSolvable_of_infinite [Infinite F]
    (P : Subgroup SL(2, F)) [Group.IsSolvable P]
    (hBP : SL2Borel F ≤ P) : P ≤ SL2Borel F :=
  (Subgroup.eq_of_isSolvable_of_not_isSolvable_of_notMem_imp_mem_doubleCoset
    (SL2Borel F) P ((ModularGroup.S : SL(2, ℤ)) : SL(2, F))
    (Matrix.SpecialLinearGroup.not_isSolvable_fin_two_of_infinite F)
    mem_doubleCoset_modularGroup_S_of_notMem hBP).le

end Field

end SL2Borel

end TauCeti
