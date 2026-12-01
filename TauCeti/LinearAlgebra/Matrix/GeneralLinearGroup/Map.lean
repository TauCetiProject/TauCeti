/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- `Matrix.GeneralLinearGroup.upperRightHom` occurs in the statement of `map_upperRightHom`.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Change of scalars on general linear groups

`Matrix.GeneralLinearGroup.map f : GL n R →* GL n S` applies a ring hom `f : R →+* S` entrywise.
Mathlib gives its functoriality (`map_id`, `map_comp`, `map_comp_apply`) but says nothing about
injectivity or negation, nor about how the map interacts with the positive-determinant subgroup,
all of which a construction transporting a group of matrices along a change of scalars needs.

## Main results

* `Matrix.GeneralLinearGroup.piEquiv_apply_eq_map_eval`: a component of a matrix over a product
  is its image under evaluation.
* `Matrix.GeneralLinearGroup.map_injective`: entrywise application of an injective ring hom is
  injective on general linear groups.
* `Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective`: along an injective ring hom `f`, an
  invertible matrix comes from the source exactly when its entries and those of its inverse lie in
  the range of `f`; `Matrix.GeneralLinearGroup.mem_range_map_subtype_iff` is the case of the
  inclusion of a subring, and `Matrix.GeneralLinearGroup.map_mem_range_map_subtype_iff` compares
  the subrings on the two sides of a ring hom.
* `Matrix.GeneralLinearGroup.map_neg`: change of scalars commutes with negation.
* `Matrix.GeneralLinearGroup.mem_ker_unitsMap_mapMatrix_quotientMk_iff`,
  `Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff`: the kernel of reduction modulo an ideal
  `I` consists of the matrices congruent to the identity matrix entrywise modulo `I`.
* `TauCeti.diagGL_mem_ker_unitsMap_mapMatrix_quotientMk_iff`,
  `TauCeti.diagGL_mem_ker_map_quotientMk_iff`: a diagonal matrix lies in the principal congruence
  subgroup iff each diagonal entry is `1` modulo `I`.
* `Matrix.GeneralLinearGroup.ker_map_quotientMk_mono`: that kernel decreases with the ideal.
* `Matrix.GeneralLinearGroup.map_det_ker_map_quotientMk`: the determinants of that kernel are the
  units congruent to `1` modulo `I`.
* `Matrix.GeneralLinearGroup.mapKer`: functoriality of principal congruence subgroups under maps
  of ring–ideal pairs.
* `Matrix.GeneralLinearGroup.transposeKer`: transposition on the kernel of `map f`.
* `Matrix.GeneralLinearGroup.map_upperRightHom`: change of scalars sends the unipotent matrix
  `[[1, b], [0, 1]]` to the unipotent matrix with entry `f b`.
* `Matrix.GeneralLinearGroup.map_mem_glpos_iff`: a monotone ring hom preserves and reflects
  membership in the positive-determinant subgroups.
* `Matrix.SpecialLinearGroup.map_mapGL_int`: over `ℤ`, applying any ring hom `S →+* T` after
  `mapGL S` is `mapGL T`; for instance reducing `SL(n, ℤ)` modulo `m` and then modulo `n ∣ m` is
  reducing modulo `n`.
* `Subgroup.map_mapGL`: extending a subgroup of `SL(n, R)` to `GL n S` and then to `GL n T`
  agrees with extending it directly to `GL n T`.
-/

public section

namespace Matrix.GeneralLinearGroup

section Ring

variable {n A : Type*} [DecidableEq n] [Fintype n] [Ring A]

/-- The kernel of reduction `GL n A → GL n (A ⧸ I)` modulo a two-sided ideal `I` of a ring `A`
consists of the matrices congruent to the identity matrix entrywise modulo `I`. -/
theorem mem_ker_unitsMap_mapMatrix_quotientMk_iff (I : Ideal A) [I.IsTwoSided] {g : GL n A} :
    g ∈ (Units.map ((Ideal.Quotient.mk I).mapMatrix (m := n)).toMonoidHom).ker ↔
      ∀ i j, (g : Matrix n n A) i j - (1 : Matrix n n A) i j ∈ I := by
  rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    RingHom.mapMatrix_apply, Matrix.map_apply, Units.val_one, ← Ideal.Quotient.eq,
    Matrix.one_apply, apply_ite (Ideal.Quotient.mk I), map_one, map_zero]

/-- A diagonal matrix over a ring `A` lies in the principal congruence subgroup modulo a two-sided
ideal `I` iff every diagonal entry is `1` modulo `I`. -/
theorem _root_.TauCeti.diagGL_mem_ker_unitsMap_mapMatrix_quotientMk_iff (I : Ideal A)
    [I.IsTwoSided] (t : n → Aˣ) :
    TauCeti.diagGL t ∈ (Units.map ((Ideal.Quotient.mk I).mapMatrix (m := n)).toMonoidHom).ker ↔
      ∀ k, (t k : A) - 1 ∈ I := by
  rw [mem_ker_unitsMap_mapMatrix_quotientMk_iff]
  refine ⟨fun h k ↦ by simpa using h k k, fun h k l ↦ ?_⟩
  rcases eq_or_ne k l with rfl | hkl
  · simpa using h k
  · simp [hkl]

end Ring

variable {n R S T : Type*} [DecidableEq n] [Fintype n] [CommRing R] [CommRing S] [CommRing T]

/-- The component of an invertible matrix over a product of rings is its image under the
corresponding evaluation homomorphism. -/
theorem piEquiv_apply_eq_map_eval {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    (g : GL n (∀ i, A i)) (i : ι) : piEquiv A g i = map (Pi.evalRingHom A i) g := by
  ext j k
  simp

/-- **Entrywise application of an injective ring hom is injective on `GL n`.** A matrix over `R`
is determined by its image over `S`, and a unit by its underlying matrix. -/
theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := n) f) :=
  Units.map_injective (Matrix.map_injective hf)

/-- **Which invertible matrices come from `R`** along an injective ring hom `f : R →+* S`: those
whose entries, and whose inverse's entries, all lie in the range of `f`. Invertibility over `R` is
a condition on the inverse rather than a consequence of the determinant being a unit of `S`, so
the second clause cannot be dropped. -/
theorem mem_range_map_iff_of_injective {f : R →+* S} (hf : Function.Injective f) {g : GL n S} :
    g ∈ (Matrix.GeneralLinearGroup.map (n := n) f).range ↔
      (∀ i j, (g : Matrix n n S) i j ∈ f.range) ∧
        ∀ i j, (↑g⁻¹ : Matrix n n S) i j ∈ f.range := by
  refine ⟨?_, fun ⟨hg, hg'⟩ ↦ ?_⟩
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j ↦ ⟨(h : Matrix n n R) i j, ?_⟩, fun i j ↦ ⟨(↑h⁻¹ : Matrix n n R) i j, ?_⟩⟩
    · rw [Matrix.GeneralLinearGroup.map_apply]
    · rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]
  · choose M hM using hg
    choose N hN using hg'
    have hM' : (Matrix.of M).map f = g := Matrix.ext hM
    have hN' : (Matrix.of N).map f = ↑g⁻¹ := Matrix.ext hN
    -- The inverse equations over `R` hold after the injective map `f`.
    refine ⟨⟨Matrix.of M, Matrix.of N, Matrix.map_injective hf ?_, Matrix.map_injective hf ?_⟩,
      Units.ext hM'⟩
    · simp only [Matrix.map_mul, hM', hN', Matrix.map_one _ (map_zero f) (map_one f),
        Units.mul_inv]
    · simp only [Matrix.map_mul, hM', hN', Matrix.map_one _ (map_zero f) (map_one f),
        Units.inv_mul]

/-- **Which invertible matrices come from a subring** `s`: those whose entries, and whose
inverse's entries, all lie in `s`. -/
theorem mem_range_map_subtype_iff (s : Subring S) {g : GL n S} :
    g ∈ (Matrix.GeneralLinearGroup.map (n := n) s.subtype).range ↔
      (∀ i j, (g : Matrix n n S) i j ∈ s) ∧ ∀ i j, (↑g⁻¹ : Matrix n n S) i j ∈ s := by
  rw [mem_range_map_iff_of_injective s.subtype_injective, Subring.range_subtype]

/-- **Change of scalars matches invertible matrices from two subrings** `r ⊆ R` and `s ⊆ S` when
`f : R →+* S` carries exactly the elements of `r` into `s`, for instance when `r` is the preimage
of `s`: then `map f g` comes from `s` exactly when `g` comes from `r`. -/
theorem map_mem_range_map_subtype_iff {f : R →+* S} {r : Subring R} {s : Subring S}
    (h : ∀ x, f x ∈ s ↔ x ∈ r) {g : GL n R} :
    Matrix.GeneralLinearGroup.map f g ∈ (Matrix.GeneralLinearGroup.map (n := n) s.subtype).range ↔
      g ∈ (Matrix.GeneralLinearGroup.map (n := n) r.subtype).range := by
  simp only [mem_range_map_subtype_iff, ← map_inv, Matrix.GeneralLinearGroup.map_apply, h]

/-- Change of scalars commutes with negation. Together with Mathlib's `map_one`, `map_mul` and
`map_inv`, this lets subgroup constructions involving `-1`, such as `Subgroup.adjoinNegOne`, be
transported along `Matrix.GeneralLinearGroup.map f`. -/
@[simp]
protected theorem map_neg (f : R →+* S) (g : GL n R) :
    Matrix.GeneralLinearGroup.map f (-g) = -Matrix.GeneralLinearGroup.map f g := by
  ext i j
  simp [Matrix.GeneralLinearGroup.map_apply]

/-- The kernel of reduction `GL n R → GL n (R ⧸ I)`, the principal congruence level of `I`,
consists of the matrices congruent to the identity matrix entrywise modulo `I`. -/
theorem mem_ker_map_quotientMk_iff (I : Ideal R) {g : GL n R} :
    g ∈ (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker ↔
      ∀ i j, (g : Matrix n n R) i j - (1 : Matrix n n R) i j ∈ I := by
  rw [MonoidHom.mem_ker, Matrix.GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_one, ← Ideal.Quotient.eq,
    Matrix.one_apply, Matrix.one_apply, apply_ite (Ideal.Quotient.mk I), map_one, map_zero]

/-- **Principal congruence levels decrease with the ideal**: `I ≤ J` gives
`ker(GL n R → GL n (R ⧸ I)) ≤ ker(GL n R → GL n (R ⧸ J))`. -/
theorem ker_map_quotientMk_mono {I J : Ideal R} (h : I ≤ J) :
    (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker ≤
      (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J)).ker := fun _ hg ↦
  (mem_ker_map_quotientMk_iff J).2 fun i j ↦ h ((mem_ker_map_quotientMk_iff I).1 hg i j)

/-- **The determinants of the principal level are the units congruent to `1`**: for a nonempty
finite index type `n`, the image under `det` of `ker(GL_n(R) → GL_n(R ⧸ I))` is
`ker(Rˣ → (R ⧸ I)ˣ)`. -/
theorem map_det_ker_map_quotientMk [Nonempty n] (I : Ideal R) :
    (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker.map det =
      (Units.map (Ideal.Quotient.mk I : R →* R ⧸ I)).ker := by
  -- `≤`: the determinant commutes with reduction; `≥`: a diagonal matrix with a single entry `u`.
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rintro _ ⟨g, hg, rfl⟩
    rw [MonoidHom.mem_ker, ← GeneralLinearGroup.map_det, MonoidHom.mem_ker.mp hg, map_one]
  · let i : n := Classical.arbitrary n
    refine ⟨TauCeti.diagGL (Pi.mulSingle i u), ?_, by
      rw [TauCeti.det_diagGL, Fintype.prod_pi_mulSingle' i]⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, TauCeti.map_diagGL, ← map_one TauCeti.diagGL]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simpa using MonoidHom.mem_ker.mp hu
    · simp [hj]

/-- A diagonal matrix over a commutative ring lies in the principal congruence subgroup `GLₙ(R, I)`
iff every diagonal entry is `1` modulo `I`. -/
theorem _root_.TauCeti.diagGL_mem_ker_map_quotientMk_iff (I : Ideal R) (t : n → Rˣ) :
    TauCeti.diagGL t ∈ (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker ↔
      ∀ k, (t k : R) - 1 ∈ I :=
  TauCeti.diagGL_mem_ker_unitsMap_mapMatrix_quotientMk_iff I t

/-- A ring homomorphism `f : R →+* S` carrying `I` into `J` maps the principal congruence subgroup
`GLₙ(R, I)` into `GLₙ(S, J)`. -/
theorem map_ker_map_quotientMk_le (f : R →+* S) {I : Ideal R} {J : Ideal S}
    (hIJ : I ≤ J.comap f) :
    (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker.map
        (Matrix.GeneralLinearGroup.map f) ≤
      (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk J)).ker := by
  rintro _ ⟨g, hg, rfl⟩
  rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply (Matrix.GeneralLinearGroup.map _), ← map_comp,
    ← Ideal.quotientMap_comp_mk hIJ, map_comp, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hg,
    map_one]

/-- The homomorphism `GLₙ(R, I) →* GLₙ(S, J)` between principal congruence subgroups induced by a
ring homomorphism `f : R →+* S` carrying `I` into `J`. -/
def mapKer (f : R →+* S) {I : Ideal R} {J : Ideal S} (hIJ : I ≤ J.comap f) :
    (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker →*
      (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk J)).ker :=
  ((Matrix.GeneralLinearGroup.map f).comp (Subgroup.subtype _)).codRestrict _
    fun g ↦ map_ker_map_quotientMk_le f hIJ ⟨g, g.property, rfl⟩

/-- The underlying invertible matrix of `Matrix.GeneralLinearGroup.mapKer f hIJ g` is
`Matrix.GeneralLinearGroup.map f (g : GL n R)`. -/
@[simp]
theorem coe_mapKer (f : R →+* S) {I : Ideal R} {J : Ideal S} (hIJ : I ≤ J.comap f)
    (g : (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker) :
    (mapKer f hIJ g : GL n S) = Matrix.GeneralLinearGroup.map f (g : GL n R) :=
  (rfl)

/-- The identity ring map induces the identity on `GLₙ(R, I)`. -/
@[simp]
theorem mapKer_id (I : Ideal R) :
    mapKer (n := n) (RingHom.id R) (Ideal.comap_id I).ge = MonoidHom.id _ := by
  ext g : 1
  apply Subtype.ext
  simp

/-- Functoriality of `Matrix.GeneralLinearGroup.mapKer` under composition of ring maps. -/
theorem mapKer_comp (g : S →+* T) (f : R →+* S) {I : Ideal R} {J : Ideal S} {K : Ideal T}
    (hg : J ≤ K.comap g) (hf : I ≤ J.comap f) :
    mapKer (n := n) (g.comp f) (hf.trans (Ideal.comap_mono hg)) =
      (mapKer g hg).comp (mapKer f hf) := by
  ext x : 1
  apply Subtype.ext
  simp [map_comp_apply]

/-- Applying `Matrix.GeneralLinearGroup.mapKer` along two composable ring maps equals applying it
along their composition. -/
@[simp]
theorem mapKer_mapKer (g : S →+* T) (f : R →+* S) {I : Ideal R} {J : Ideal S} {K : Ideal T}
    (hg : J ≤ K.comap g) (hf : I ≤ J.comap f)
    (x : (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker) :
    mapKer g hg (mapKer f hf x) = mapKer (g.comp f) (hf.trans (Ideal.comap_mono hg)) x := by
  rw [mapKer_comp, MonoidHom.comp_apply]

/-- Scalar change on `GL n` commutes with matrix transposition. -/
theorem map_unop_transposeMulEquiv (f : R →+* S) (g : GL n R) :
    Matrix.GeneralLinearGroup.map f (transposeMulEquiv n g).unop =
      (transposeMulEquiv n (Matrix.GeneralLinearGroup.map f g)).unop := by
  ext i j
  simp [Matrix.GeneralLinearGroup.map_apply]

/-- Transposition preserves the kernel of scalar change on `GL n`. -/
theorem transposeMulEquiv_mem_ker_iff (f : R →+* S) {g : GL n R} :
    (transposeMulEquiv n g).unop ∈ (Matrix.GeneralLinearGroup.map f).ker ↔
      g ∈ (Matrix.GeneralLinearGroup.map f).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, map_unop_transposeMulEquiv]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  simpa using congrArg (fun x : GL n S ↦ (transposeMulEquiv n x).unop) h

/-- Matrix transposition inside the kernel of scalar change `GL n R →* GL n S`. -/
def transposeKer {f : R →+* S} (g : (Matrix.GeneralLinearGroup.map (n := n) f).ker) :
    (Matrix.GeneralLinearGroup.map (n := n) f).ker :=
  ⟨(transposeMulEquiv n (g : GL n R)).unop, (transposeMulEquiv_mem_ker_iff f).2 g.property⟩

/-- The underlying invertible matrix of `Matrix.GeneralLinearGroup.transposeKer g`. -/
@[simp]
theorem coe_transposeKer {f : R →+* S} (g : (Matrix.GeneralLinearGroup.map (n := n) f).ker) :
    (transposeKer g : GL n R) = (transposeMulEquiv n (g : GL n R)).unop :=
  (rfl)

/-- Transposing the identity in `ker(map f)` gives the identity. -/
@[simp]
theorem transposeKer_one (f : R →+* S) :
    transposeKer (1 : (Matrix.GeneralLinearGroup.map (n := n) f).ker) = 1 :=
  Subtype.ext (by simp)

/-- Transposition reverses multiplication in `ker(map f)`. -/
@[simp]
theorem transposeKer_mul {f : R →+* S}
    (g h : (Matrix.GeneralLinearGroup.map (n := n) f).ker) :
    transposeKer (g * h) = transposeKer h * transposeKer g :=
  Subtype.ext (by simp)

/-- Transposition commutes with inversion in `ker(map f)`. -/
@[simp]
theorem transposeKer_inv {f : R →+* S} (g : (Matrix.GeneralLinearGroup.map (n := n) f).ker) :
    transposeKer g⁻¹ = (transposeKer g)⁻¹ :=
  Subtype.ext (by simp)

/-- Transposition is an involution on `ker(map f)`. -/
@[simp]
theorem transposeKer_transposeKer {f : R →+* S}
    (g : (Matrix.GeneralLinearGroup.map (n := n) f).ker) :
    transposeKer (transposeKer g) = g := by
  apply Subtype.ext
  apply Units.ext
  simp

/-- Change of scalars sends the unipotent matrix `[[1, b], [0, 1]]` to the unipotent matrix
`[[1, f b], [0, 1]]`. -/
-- Not a simp lemma: Mathlib's simp lemma `upperRightHom_apply` unfolds `upperRightHom b` on the
-- left-hand side, so the `simpNF` linter rejects it.
theorem map_upperRightHom (f : R →+* S) (b : R) :
    Matrix.GeneralLinearGroup.map f (upperRightHom b) = upperRightHom (f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

section StrictOrdered

variable [LinearOrder R] [IsStrictOrderedRing R] [LinearOrder S] [IsStrictOrderedRing S]

/-- A monotone change of scalars preserves and reflects positive determinant.

This characterizes membership in the positive-determinant subgroup after applying
`Matrix.GeneralLinearGroup.map f`. Monotonicity suffices: a unit determinant cannot map to zero.
For `f = algebraMap ℚ ℝ`, use `Rat.cast_strictMono.monotone`. -/
-- Not a simp lemma: `Matrix.mem_glpos` already rewrites membership to determinant positivity.
theorem map_mem_glpos_iff {f : R →+* S} (hf : Monotone f) {g : GL n R} :
    g.map f ∈ GLPos n S ↔ g ∈ GLPos n R := by
  rw [mem_glpos, mem_glpos, GeneralLinearGroup.map_det, Units.coe_map]
  constructor
  · intro h
    exact hf.reflect_lt (by simpa only [MonoidHom.coe_ofClass, map_zero] using h)
  · intro h
    exact lt_of_le_of_ne (by simpa using hf h.le) (Ne.symm (g.det.isUnit.map f).ne_zero)

end StrictOrdered

end Matrix.GeneralLinearGroup

namespace Matrix.SpecialLinearGroup

variable {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R] (S : Type*) [CommRing S]
  [Algebra R S]

/-- The image of an element of `SL(n, R)` in `GL n S` has determinant `1` as a matrix. -/
theorem det_coe_mapGL (g : SpecialLinearGroup n R) :
    ((mapGL S g : GL n S) : Matrix n n S).det = 1 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]

/-- The image of an element of `SL(n, R)` in `GL n S` has positive determinant, when `S` is an
ordered ring. -/
theorem det_coe_mapGL_pos [PartialOrder S] [IsStrictOrderedRing S] (g : SpecialLinearGroup n R) :
    0 < ((mapGL S g : GL n S) : Matrix n n S).det := by
  rw [det_coe_mapGL]
  exact one_pos

section Int

variable {S} {T : Type*} [CommRing T]

/-- **Over `ℤ`, change of scalars commutes with `mapGL`** along any ring hom `f : S →+* T`, since
there is only one ring hom out of `ℤ`. Unlike Mathlib's `Matrix.SpecialLinearGroup.map_mapGL`, this
needs no algebra structure on `T` over `S`; for instance it applies to `ZMod.castHom`. -/
@[simp]
theorem map_mapGL_int (f : S →+* T) (g : SpecialLinearGroup n ℤ) :
    Matrix.GeneralLinearGroup.map f (mapGL S g) = mapGL T g := by
  ext i j
  simp [Matrix.GeneralLinearGroup.map_apply]

/-- The homomorphism form of `Matrix.SpecialLinearGroup.map_mapGL_int`. -/
theorem map_comp_mapGL_int (f : S →+* T) :
    (Matrix.GeneralLinearGroup.map f).comp (mapGL (R := ℤ) (n := n) S) = mapGL T :=
  MonoidHom.ext (map_mapGL_int f)

end Int

end Matrix.SpecialLinearGroup

namespace Subgroup

open Matrix.SpecialLinearGroup in
/-- Extending a subgroup of the special linear group first to `S` and then to `T` agrees with
extending it directly to `T`. This is the subgroup form of `Matrix.SpecialLinearGroup.map_mapGL`,
used for instance for integral levels extended to `ℚ` and then to `ℝ`. -/
@[simp] theorem map_mapGL {n R S T : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (G : Subgroup (Matrix.SpecialLinearGroup n R)) :
    (G.map (mapGL S)).map (Matrix.GeneralLinearGroup.map (algebraMap S T)) = G.map (mapGL T) := by
  rw [Subgroup.map_map]
  exact congrArg (Subgroup.map · G) (MonoidHom.ext fun g ↦ Matrix.SpecialLinearGroup.map_mapGL g)

end Subgroup
