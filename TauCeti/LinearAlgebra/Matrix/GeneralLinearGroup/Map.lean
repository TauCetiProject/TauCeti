/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- `Matrix.GeneralLinearGroup.upperRightHom` occurs in the statement of `map_upperRightHom`.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
-- Non-public: diagonal matrices give the reverse inclusion in `map_det_ker_map_quotientMk`.
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.GroupTheory.Coset.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.Intertwining

/-!
# Change of scalars on general linear groups

`Matrix.GeneralLinearGroup.map f : GL n R →* GL n S` applies a ring hom `f : R →+* S` entrywise.
Mathlib gives its functoriality (`map_id`, `map_comp`, `map_comp_apply`) but says nothing about
injectivity or negation, nor about how the map interacts with the positive-determinant subgroup,
all of which a construction transporting a group of matrices along a change of scalars needs.

## Main results

* `Matrix.GeneralLinearGroup.map_eq_unitsMap`: `map f` is `Units.map` of `f.mapMatrix`, the form
  of lemmas stated for semiring homomorphisms.
* `Matrix.GeneralLinearGroup.piEquiv_apply_eq_map_eval`: a component of a matrix over a product
  is its image under evaluation.
* `Matrix.GeneralLinearGroup.piEquiv_mapEquiv_apply_eq_map` and
  `Matrix.GeneralLinearGroup.det_piEquiv_mapEquiv`: after a coefficient ring isomorphism to a
  product, the component and its determinant are obtained by the composite evaluation map.
* `Matrix.GeneralLinearGroup.map_injective`: entrywise application of an injective ring hom is
  injective on general linear groups.
* `Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective`: along an injective ring hom `f`, an
  invertible matrix comes from the source exactly when its entries and those of its inverse lie in
  the range of `f`; `Matrix.GeneralLinearGroup.mem_range_map_iff` drops the inverse and injectivity
  hypotheses when the source is a field, `Matrix.GeneralLinearGroup.mem_range_map_subtype_iff` is
  the case of the inclusion of a subring, `Matrix.GeneralLinearGroup.exists_map_subtype_top_eq`
  says that every invertible matrix comes from the subring `⊤`, and
  `Matrix.GeneralLinearGroup.map_mem_range_map_subtype_iff` compares the subrings on the two sides
  of a ring hom.
* `Matrix.GeneralLinearGroup.scalar_mem_range_map_iff_of_injective`: along an injective ring hom, an
  invertible scalar matrix comes from the source exactly when its scalar does.
* `Matrix.GeneralLinearGroup.exists_map_eq_of_forall_map_eq`: descent of an invertible matrix fixed
  by ring endomorphisms whose common fixed points lie in the range of `f`.
* `Matrix.GeneralLinearGroup.map_star`: change of scalars along a homomorphism of star rings
  commutes with the conjugate transpose.
* `Matrix.GeneralLinearGroup.mul_inv_entry_mem`: an entry of `(x * y)⁻¹` lies in an additive
  submonoid whenever every summand of `y⁻¹ * x⁻¹` at that entry does.
* `Matrix.GeneralLinearGroup.map_neg`: change of scalars commutes with negation.
* `Matrix.GeneralLinearGroup.map_units_smul`: change of scalars commutes with multiplication by a
  unit.
* `Matrix.GeneralLinearGroup.map_iterate`: iterating `map σ` equals `map (σ ^ l)`.
* `Matrix.GeneralLinearGroup.map_mul_mul_eq_mul_mul` and
  `Matrix.GeneralLinearGroup.map_inv_mul_eq_mul_inv`:
  invertible horizontal matrices satisfying `σ(G) A = B G` compose and invert.
* `Matrix.GeneralLinearGroup.map_map_mul_map_eq_map_mul_map_of_semiconj`: a change of scalars
  intertwining two endomorphisms carries horizontal matrices to horizontal matrices.
* `Matrix.GeneralLinearGroup.val_map_inv_mul_eq_mul_val_inv_of_gauge_eq` gives the
  inverse horizontal equation in matrices from a gauge identity in the group.
* `Matrix.GeneralLinearGroup.coe_map_inv_mulVec_map_mulVec`: after change of scalars, `g⁻¹`
  undoes `g` on vectors.
* `Matrix.inv_mulVec_mulVec_comp`: for any invertible matrix `U : (Matrix ι ι K)ˣ` satisfying
  `M * U.val.map φ = U.val`, left multiplication by `U⁻¹` intertwines `y ↦ M *ᵥ (φ ∘ y)` with
  `y ↦ φ ∘ y`.
* `Matrix.GeneralLinearGroup.mulVec_inv_mulVec_comp_of_mul_mul_inv_eq_map`: if `y g x⁻¹` is the
  image of `a` under a ring hom `f`, then `g x⁻¹ (f ∘ v) = y⁻¹ (f ∘ (a v))`;
  `Matrix.GeneralLinearGroup.val_mul_mul_inv_eq_map_of_forall_mulVec_single` recovers the image from
  these equations at the standard basis vectors.
* `Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff`: the kernel of reduction modulo an ideal
  `I` consists of the matrices congruent to the identity matrix entrywise modulo `I`.
* `Matrix.GeneralLinearGroup.apply_mem_of_mem_ker_map_quotientMk`: the off-diagonal entries of a
  matrix of this kernel lie in `I`;
  `Matrix.GeneralLinearGroup.isUnit_apply_self_of_mem_ker_map_quotientMk`: its diagonal entries are
  units if `I` lies in the Jacobson radical.
* `Matrix.GeneralLinearGroup.diagGL_mem_ker_map_quotientMk_iff`: a diagonal matrix lies in this
  kernel exactly when its diagonal entries are congruent to `1`.
* `Matrix.GeneralLinearGroup.scalar_mem_ker_map_quotientMk_iff`: a scalar matrix lies in this kernel
  exactly when its scalar is congruent to `1`, for nonempty `n`.
* `Matrix.GeneralLinearGroup.relIndex_conjAct_diagGL_smul_sup_center`: if `I` lies in the Jacobson
  radical, the index of `K ∩ c K c⁻¹` in an image `K` of this kernel, for a diagonal matrix `c`, is
  the same modulo the centre.
* `Matrix.GeneralLinearGroup.ker_map_quotientMk_mono`: that kernel decreases with the ideal.
* `Matrix.GeneralLinearGroup.map_det_ker_map_quotientMk`: the determinants of that kernel are the
  units congruent to `1` modulo `I`.
* `Matrix.GeneralLinearGroup.map_upperRightHom`: change of scalars sends the unipotent matrix
  `[[1, b], [0, 1]]` to the unipotent matrix with entry `f b`.
* `Matrix.GeneralLinearGroup.map_mem_glpos_iff`: a monotone ring hom preserves and reflects
  membership in the positive-determinant subgroups.
* `TauCeti.glMapMulAut`: a group acting on a semiring `R` by ring automorphisms acts on `GL n R`
  entrywise, by group automorphisms.
* `Matrix.SpecialLinearGroup.map_mapGL_int`: over `ℤ`, applying any ring hom `S →+* T` after
  `mapGL S` is `mapGL T`; for instance reducing `SL(n, ℤ)` modulo `m` and then modulo `n ∣ m` is
  reducing modulo `n`.
* `Subgroup.map_mapGL`: extending a subgroup of `SL(n, R)` to `GL n S` and then to `GL n T`
  agrees with extending it directly to `GL n T`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R S : Type*} [DecidableEq n] [Fintype n] [CommRing R] [CommRing S]

/-- Equality to a unit from a monoid homomorphism after a change of scalars
is equivalent to equality of the underlying matrices. -/
theorem map_eq_toHomUnits_iff {M : Type*} [Group M] {f : R →+* S} {F : M →* Matrix n n S}
    {x : GeneralLinearGroup n R} {z : M} :
    map f x = F.toHomUnits z ↔ f.mapMatrix x.val = F z := by
  rw [Units.ext_iff, val_map_apply, MonoidHom.coe_toHomUnits, RingHom.mapMatrix_apply]

/-- Change of scalars `map f` is `Units.map` of the entrywise ring hom `f.mapMatrix`; this lets a
lemma stated with `Units.map`, such as `RingHom.map_inverseTranspose`, be applied to `map f`. -/
theorem map_eq_unitsMap (f : R →+* S) :
    map (n := n) f = Units.map (MonoidHom.ofClass (f.mapMatrix (m := n))) := rfl

/-- Entrywise transport of an invertible matrix cancels with the inverse transport. -/
@[simp]
theorem unitsMap_mapMatrix_symm_apply_apply {A B : Type*} [Semiring A] [Semiring B]
    (σ : A ≃+* B) (G : GL n A) :
    Units.map (RingHom.mapMatrix (m := n) (σ.symm : B →+* A) : Matrix n n B →* Matrix n n A)
      (Units.map (RingHom.mapMatrix (m := n) (σ : A →+* B) : Matrix n n A →* Matrix n n B) G) =
        G :=
  (Units.mapEquiv (σ.mapMatrix (m := n)).toMulEquiv).symm_apply_apply G

/-- Forward transport cancels inverse transport on invertible matrices. -/
@[simp]
theorem unitsMap_mapMatrix_apply_symm_apply {A B : Type*} [Semiring A] [Semiring B]
    (σ : A ≃+* B) (G : GL n B) :
    Units.map (RingHom.mapMatrix (m := n) (σ : A →+* B) : Matrix n n A →* Matrix n n B)
      (Units.map (RingHom.mapMatrix (m := n) (σ.symm : B →+* A) : Matrix n n B →* Matrix n n A) G) =
        G :=
  unitsMap_mapMatrix_symm_apply_apply σ.symm G


/-- After change of scalars along `f`, the matrix of `g` factors as `F (F⁻¹ g)` for any `F`. -/
theorem map_val_eq_mul_inv_mul (F : GL n S) (f : R →+* S) (g : GL n R) :
    (g : Matrix n n R).map f = (F : Matrix n n S) * ((F⁻¹ * map f g : GL n S) : Matrix n n S) := by
  rw [← Units.val_mul, mul_inv_cancel_left, val_map_apply]

/-- The entry `(i, j)` of `F g`, `g` read along `f`, is the coordinate `i` of `F` applied to the
column `j` of `g` read along `f`. -/
theorem mul_map_apply (F : GL n S) (f : R →+* S) (g : GL n R) (i j : n) :
    ((F * map f g : GL n S) : Matrix n n S) i j =
      ((F : Matrix n n S) *ᵥ (f ∘ (g : Matrix n n R).col j)) i := by
  rw [← col_map, ← val_map_apply, ← col_mul_eq_mulVec_col, col_apply, Units.val_mul]

/-- The component of an invertible matrix over a product of rings is its image under the
corresponding evaluation homomorphism. -/
theorem piEquiv_apply_eq_map_eval {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    (g : GL n (∀ i, A i)) (i : ι) : piEquiv A g i = map (Pi.evalRingHom A i) g := by
  ext j k
  simp

/-- Evaluation after transporting along a ring isomorphism to a product is the matrix
map for the composite coefficient homomorphism. -/
theorem piEquiv_mapEquiv_apply_eq_map {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    (e : R ≃+* (∀ i, A i)) (g : GL n R) (i : ι) :
    piEquiv A (mapEquiv n e g) i = map ((Pi.evalRingHom A i).comp e.toRingHom) g := by
  rw [piEquiv_apply_eq_map_eval]
  ext j k
  simp

/-- The determinant in a product factor is the image of the determinant under the corresponding
coefficient homomorphism. -/
theorem det_piEquiv_mapEquiv {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    (e : R ≃+* (∀ i, A i)) (g : GL n R) (i : ι) :
    det (piEquiv A (mapEquiv n e g) i) =
      Units.map ((Pi.evalRingHom A i).comp e.toRingHom).toMonoidHom (det g) := by
  rw [piEquiv_mapEquiv_apply_eq_map]
  exact Matrix.GeneralLinearGroup.map_det _ _

/-- **Entrywise application of an injective ring hom is injective on `GL n`.** A matrix over `R`
is determined by its image over `S`, and a unit by its underlying matrix. -/
theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := n) f) :=
  Units.map_injective (Matrix.map_injective hf)

/-- An invertible matrix and its inverse descend through an injective homomorphism of
possibly noncommutative rings if their entries lie in its image. -/
theorem mem_range_unitsMap_mapMatrix_of_injective {A B : Type*} [Ring A] [Ring B]
    {f : A →+* B} (hf : Function.Injective f) {g : GL n B}
    (hg : ∀ i j, (g : Matrix n n B) i j ∈ f.range)
    (hg' : ∀ i j, (↑g⁻¹ : Matrix n n B) i j ∈ f.range) :
    g ∈ (Units.map f.mapMatrix.toMonoidHom).range := by
  choose M hM using hg
  choose N hN using hg'
  exact TauCeti.exists_units_map_eq_of_mem_range (f := f.mapMatrix) (Matrix.map_injective hf)
    ⟨Matrix.of M, Matrix.ext hM⟩ ⟨Matrix.of N, Matrix.ext hN⟩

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
  · rw [map_eq_unitsMap, ← RingHom.toMonoidHom_eq_coe]
    exact mem_range_unitsMap_mapMatrix_of_injective hf hg hg'

/-- Along an injective ring hom `f : R →+* S`, an invertible scalar matrix of nonzero size over `S`
comes from an invertible matrix over `R` exactly when its scalar comes from a unit of `R`. -/
theorem scalar_mem_range_map_iff_of_injective [Nonempty n] {f : R →+* S}
    (hf : Function.Injective f) {u : Sˣ} :
    scalar n u ∈ (Matrix.GeneralLinearGroup.map (n := n) f).range ↔
      u ∈ (Units.map (f : R →* S)).range := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨scalar n w, by rw [map_scalar, hw]⟩⟩
  let i := Classical.arbitrary n
  rw [mem_range_map_iff_of_injective hf] at h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h.imp (· i i) (· i i)
  rw [← map_inv] at hb
  simp only [coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at ha hb
  exact ⟨⟨a, b, hf (by simp [ha, hb]), hf (by simp [ha, hb])⟩, Units.ext ha⟩

/-- **Descent of invertible matrices.** Let `f : R →+* S` be injective, and let `ρ t` be ring
endomorphisms of `S` whose common fixed points lie in the range of `f`. An invertible matrix over
`S` fixed by every `ρ t` comes from an invertible matrix over `R`. -/
theorem exists_map_eq_of_forall_map_eq {T : Type*} {f : R →+* S} (hf : Function.Injective f)
    {ρ : T → S →+* S} (hρ : ∀ x, (∀ t, ρ t x = x) → x ∈ f.range) {g : GL n S}
    (hg : ∀ t, map (ρ t) g = g) : ∃ k : GL n R, map f k = g := by
  have hrange {h : GL n S} (hh : ∀ t, map (ρ t) h = h) (i j : n) : h i j ∈ f.range :=
    hρ _ fun t ↦ by simpa using congrArg (fun k : GL n S ↦ k i j) (hh t)
  exact (mem_range_map_iff_of_injective hf).2
    ⟨hrange hg, hrange fun t ↦ by rw [_root_.map_inv, hg t]⟩

/-- If `f` commutes with the involutions, then so does the map of invertible matrices along `f`. -/
protected theorem map_star [StarRing R] [StarRing S] {f : R →+* S}
    (hf : ∀ x, f (star x) = star (f x)) (g : GL n R) : map f (star g) = star (map f g) :=
  GeneralLinearGroup.ext fun i j ↦ by simp [hf]

/-- **Which invertible matrices come from a field `K`** along a ring hom `f : K →+* S`: those whose
entries all lie in the range of `f`. Unlike `mem_range_map_iff_of_injective`, no condition on the
inverse or injectivity of `f` is needed because a nonzero determinant in a field is a unit. -/
theorem mem_range_map_iff {K : Type*} [Field K] {f : K →+* S} {g : GL n S} :
    g ∈ (Matrix.GeneralLinearGroup.map (n := n) f).range ↔
      ∀ i j, (g : Matrix n n S) i j ∈ f.range := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨h, rfl⟩ i j
    exact ⟨(h : Matrix n n K) i j, by rw [Matrix.GeneralLinearGroup.map_apply]⟩
  · rcases subsingleton_or_nontrivial S with _ | _
    · exact ⟨1, Subsingleton.elim _ _⟩
    choose M hM using hg
    have hM_map : (Matrix.of M).map f = (g : Matrix n n S) := Matrix.ext hM
    exact ⟨GeneralLinearGroup.mk'' (Matrix.of M) (isUnit_iff_ne_zero.mpr fun h0 ↦
      ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
        (by rw [← hM_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero])),
      Units.ext hM_map⟩

/-- **Which invertible matrices come from a subring** `s`: those whose entries, and whose
inverse's entries, all lie in `s`. -/
theorem mem_range_map_subtype_iff (s : Subring S) {g : GL n S} :
    g ∈ (Matrix.GeneralLinearGroup.map (n := n) s.subtype).range ↔
      (∀ i j, (g : Matrix n n S) i j ∈ s) ∧ ∀ i j, (↑g⁻¹ : Matrix n n S) i j ∈ s := by
  rw [mem_range_map_iff_of_injective s.subtype_injective, Subring.range_subtype]

/-- Every invertible matrix comes from the subring `⊤`. -/
theorem exists_map_subtype_top_eq (g : GL n S) :
    ∃ g' : GL n (⊤ : Subring S), map (⊤ : Subring S).subtype g' = g :=
  (mem_range_map_subtype_iff ⊤).2 ⟨fun _ _ ↦ Subring.mem_top _, fun _ _ ↦ Subring.mem_top _⟩

/-- **Change of scalars matches invertible matrices from two subrings** `r ⊆ R` and `s ⊆ S` when
`f : R →+* S` carries exactly the elements of `r` into `s`, for instance when `r` is the preimage
of `s`: then `map f g` comes from `s` exactly when `g` comes from `r`. -/
theorem map_mem_range_map_subtype_iff {f : R →+* S} {r : Subring R} {s : Subring S}
    (h : ∀ x, f x ∈ s ↔ x ∈ r) {g : GL n R} :
    Matrix.GeneralLinearGroup.map f g ∈ (Matrix.GeneralLinearGroup.map (n := n) s.subtype).range ↔
      g ∈ (Matrix.GeneralLinearGroup.map (n := n) r.subtype).range := by
  simp only [mem_range_map_subtype_iff, ← map_inv, Matrix.GeneralLinearGroup.map_apply, h]

/-- An entry of `(x * y)⁻¹` lies in an additive submonoid `s` whenever every summand of the
matrix product `y⁻¹ * x⁻¹` at that entry does. -/
theorem mul_inv_entry_mem {M : Type*} [SetLike M S] [AddSubmonoidClass M S] {s : M}
    {x y : GL n S} {a b : n}
    (h : ∀ c : n, (↑y⁻¹ : Matrix n n S) a c * (↑x⁻¹ : Matrix n n S) c b ∈ s) :
    (↑(x * y)⁻¹ : Matrix n n S) a b ∈ s := by
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
  exact sum_mem fun c _ ↦ h c

/-- Change of scalars commutes with negation. Together with Mathlib's `map_one`, `map_mul` and
`map_inv`, this lets subgroup constructions involving `-1`, such as `Subgroup.adjoinNegOne`, be
transported along `Matrix.GeneralLinearGroup.map f`. -/
@[simp]
protected theorem map_neg (f : R →+* S) (g : GL n R) :
    Matrix.GeneralLinearGroup.map f (-g) = -Matrix.GeneralLinearGroup.map f g := by
  ext i j
  simp [Matrix.GeneralLinearGroup.map_apply]

/-- Change of scalars commutes with multiplication by a unit: `map f (u • g)` is
`f u • map f g`. -/
@[simp]
theorem map_units_smul (f : R →+* S) (u : Rˣ) (g : GL n R) :
    Matrix.GeneralLinearGroup.map f (u • g) =
      Units.map (f : R →* S) u • Matrix.GeneralLinearGroup.map f g := by
  ext i j
  simp [Matrix.GeneralLinearGroup.map_apply, Units.val_smul, Units.smul_def]

/-- A general linear matrix maps to the identity exactly when every entry of its difference
from the identity belongs to the kernel of the scalar map. -/
theorem mem_ker_map_iff (f : R →+* S) {g : GL n R} :
    g ∈ (map f).ker ↔ ∀ i j, ((g : Matrix n n R) - 1) i j ∈ RingHom.ker f := by
  rw [MonoidHom.mem_ker, GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  simp only [Matrix.sub_apply, RingHom.sub_mem_ker_iff, GeneralLinearGroup.map_apply,
    GeneralLinearGroup.coe_one, Matrix.one_apply, apply_ite f, map_one, map_zero]

/-- After change of scalars along `f`, multiplying a vector by `g` and then by `g⁻¹` returns it;
this is Mathlib's `coe_map_inv_mul_map` for vectors. Not a simp lemma: `simp` already proves it
with `Matrix.mulVec_mulVec` and `coe_map_inv_mul_map`. -/
theorem coe_map_inv_mulVec_map_mulVec (f : R →+* S) (g : GL n R) (v : n → S) :
    g.val⁻¹.map f *ᵥ (g.val.map f *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, coe_map_inv_mul_map, Matrix.one_mulVec]

/-- Applying a ring homomorphism `f` to the coordinates of `g • v` gives the action of `map f g` on
`f ∘ v`. -/
theorem comp_smul_eq_map_smul (f : R →+* S) (g : GL n R) (v : n → R) :
    f ∘ (g • v) = map f g • (f ∘ v) := by
  ext i
  simp only [Function.comp_apply, Units.smul_def, Matrix.smul_eq_mulVec]
  exact RingHom.map_mulVec f _ v i

/-- If `U : (Matrix ι ι K)ˣ` satisfies `M * U.val.map φ = U.val`, then left multiplication by `U⁻¹`
intertwines `y ↦ M *ᵥ (φ ∘ y)` with `y ↦ φ ∘ y`. -/
theorem _root_.Matrix.inv_mulVec_mulVec_comp {ι K : Type*} [Fintype ι] [DecidableEq ι] [Semiring K]
    (U : (Matrix ι ι K)ˣ) {M : Matrix ι ι K} {φ : K →+* K}
    (hinv : M * U.val.map φ = U.val) (y : ι → K) :
    (↑U⁻¹ : Matrix ι ι K) *ᵥ (M *ᵥ (φ ∘ y)) = φ ∘ ((↑U⁻¹ : Matrix ι ι K) *ᵥ y) := by
  have hy : y = U.val *ᵥ ((↑U⁻¹ : Matrix ι ι K) *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  conv_lhs => rw [hy]
  have hmap : φ ∘ (U.val *ᵥ ((↑U⁻¹ : Matrix ι ι K) *ᵥ y)) =
      U.val.map φ *ᵥ (φ ∘ ((↑U⁻¹ : Matrix ι ι K) *ᵥ y)) :=
    funext (φ.map_mulVec U.val _)
  rw [hmap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv, Units.inv_mul,
    Matrix.one_mulVec]

/-- If `y g x⁻¹` is the image of `a` under the ring homomorphism `f`, then
`g (x⁻¹ (f ∘ v)) = y⁻¹ (f ∘ (a v))` for every vector `v`. -/
theorem mulVec_inv_mulVec_comp_of_mul_mul_inv_eq_map (f : R →+* S) {x y g : GL n S} {a : GL n R}
    (h : y * g * x⁻¹ = map f a) (v : n → R) :
    (g : Matrix n n S) *ᵥ ((↑x⁻¹ : Matrix n n S) *ᵥ (f ∘ v)) =
      (↑y⁻¹ : Matrix n n S) *ᵥ (f ∘ ((a : Matrix n n R) *ᵥ v)) := by
  have hv : f ∘ ((a : Matrix n n R) *ᵥ v) = (↑(y * g * x⁻¹) : Matrix n n S) *ᵥ (f ∘ v) := by
    rw [h, val_map_apply]
    exact funext (f.map_mulVec _ _)
  simp only [hv, mulVec_mulVec, ← Units.val_mul, mul_assoc, inv_mul_cancel_left]

/-- If `g x⁻¹` sends the `j`-th standard basis vector to `y⁻¹` times the image under `f` of the
`j`-th column of `M`, for every `j`, then `y g x⁻¹` is the image of `M` under `f`. -/
theorem val_mul_mul_inv_eq_map_of_forall_mulVec_single (f : R →+* S) {x y g : GL n S}
    {M : Matrix n n R}
    (h : ∀ j, (g : Matrix n n S) *ᵥ ((↑x⁻¹ : Matrix n n S) *ᵥ (f ∘ Pi.single j 1)) =
      (↑y⁻¹ : Matrix n n S) *ᵥ (f ∘ M.col j)) :
    (↑(y * g * x⁻¹) : Matrix n n S) = M.map f := by
  refine ext_col fun j ↦ ?_
  have hsingle : f ∘ Pi.single j (1 : R) = Pi.single j (1 : S) := by
    ext k
    simp [Pi.single_apply, apply_ite f]
  have hj := congrArg ((y : Matrix n n S) *ᵥ ·) (h j)
  simp only [hsingle, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec,
    mulVec_single_one] at hj
  exact hj

/-- The kernel of reduction `GL n R → GL n (R ⧸ I)`, the principal congruence level of `I`,
consists of the matrices congruent to the identity matrix entrywise modulo `I`. -/
theorem mem_ker_map_quotientMk_iff (I : Ideal R) {g : GL n R} :
    g ∈ (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker ↔
      ∀ i j, (g : Matrix n n R) i j - (1 : Matrix n n R) i j ∈ I := by
  simp only [mem_ker_map_iff, Ideal.mk_ker, Matrix.sub_apply]

/-- The off-diagonal entries of a matrix congruent to the identity modulo `I` lie in `I`. -/
theorem apply_mem_of_mem_ker_map_quotientMk {I : Ideal R} {g : GL n R}
    (hg : g ∈ (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker) {i j : n}
    (hij : i ≠ j) : (g : Matrix n n R) i j ∈ I := by
  simpa [Matrix.one_apply_ne hij] using (mem_ker_map_quotientMk_iff I).1 hg i j

/-- If `I` lies in the Jacobson radical, the diagonal entries of a matrix congruent to the identity
modulo `I` are units. They are congruent to `1` by
`Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff`. -/
theorem isUnit_apply_self_of_mem_ker_map_quotientMk {I : Ideal R} (hI : I ≤ Ring.jacobson R)
    {g : GL n R} (hg : g ∈ (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker)
    (i : n) : IsUnit ((g : Matrix n n R) i i) :=
  Ideal.isUnit_of_sub_one_mem_jacobson _ <| hI <| by
    simpa using (mem_ker_map_quotientMk_iff I).1 hg i i

/-- A diagonal matrix reduces to the identity modulo an ideal exactly when each of its diagonal
entries reduces to `1`. -/
theorem diagGL_mem_ker_map_quotientMk_iff (I : Ideal R) {t : n → Rˣ} :
    Matrix.GeneralLinearGroup.diagonal t ∈
        (Matrix.GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk I)).ker ↔
      ∀ i, t i ∈ (Units.map (Ideal.Quotient.mk I : R →* R ⧸ I)).ker := by
  simp only [MonoidHom.mem_ker, TauCeti.map_diagGL, ← map_one Matrix.GeneralLinearGroup.diagonal,
    Matrix.GeneralLinearGroup.diagonal_injective.eq_iff, funext_iff, Pi.one_apply]

variable (n) in
/-- For a nonempty index type, a scalar matrix reduces to the identity modulo an ideal exactly
when its scalar is congruent to `1` modulo that ideal. -/
theorem scalar_mem_ker_map_quotientMk_iff [Nonempty n] (I : Ideal R) (a : Rˣ) :
    scalar n a ∈ (map (Ideal.Quotient.mk I)).ker ↔ (a : R) - 1 ∈ I := by
  rw [MonoidHom.mem_ker, map_scalar, Units.ext_iff, coe_scalar, Units.val_one,
    ← (Matrix.scalar n).map_one, Matrix.scalar_inj]
  rw [Units.coe_map]
  -- The underlying monoid hom of the quotient ring hom has the same function.
  change Ideal.Quotient.mk I (a : R) = 1 ↔ _
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]

open scoped Pointwise in
/-- **Conjugates of a principal congruence subgroup modulo the centre.** Let `I` lie in the Jacobson
radical of `R` and let `f : R →+* S`. For a diagonal matrix `c` over `S` and the image `K` in
`GL n S` of the principal congruence subgroup of level `I`, the index of `K ∩ c K c⁻¹` in `K` does
not change when `c K c⁻¹` is enlarged by the centre of `GL n S`. -/
theorem relIndex_conjAct_diagGL_smul_sup_center {I : Ideal R} (hI : I ≤ Ring.jacobson R)
    (f : R →+* S) (c : n → Sˣ) :
    (ConjAct.toConjAct (Matrix.GeneralLinearGroup.diagonal c) •
        (map (n := n) (Ideal.Quotient.mk I)).ker.map (map f) ⊔ Subgroup.center (GL n S)).relIndex
          ((map (n := n) (Ideal.Quotient.mk I)).ker.map (map f)) =
      (ConjAct.toConjAct (Matrix.GeneralLinearGroup.diagonal c) •
        (map (n := n) (Ideal.Quotient.mk I)).ker.map (map f)).relIndex
          ((map (n := n) (Ideal.Quotient.mk I)).ker.map (map f)) := by
  refine Subgroup.relIndex_conjAct_smul_sup_center ?_
  rintro _ ⟨k, hk, rfl⟩ z hz ⟨x, hx, hxz⟩
  cases isEmpty_or_nonempty n with
  | inl _ => exact Subsingleton.elim 1 z ▸ one_mem _
  | inr _ =>
    have i := Classical.arbitrary n
    rw [center_eq_range_scalar] at hz
    obtain ⟨t, rfl⟩ := hz
    have hku := isUnit_apply_self_of_mem_ker_map_quotientMk hI hk i
    have hxu := isUnit_apply_self_of_mem_ker_map_quotientMk hI hx i
    -- The entries at `(i, i)` show that `t` is the image of the unit `(k i i)⁻¹ * x i i`.
    have h := congrArg (fun g : GL n S ↦ (g : Matrix n n S) i i) hxz
    simp only [Units.val_mul _ (scalar n t : GL n S), coe_scalar, scalar_apply, Matrix.mul_diagonal,
      TauCeti.diagGL_mul_mul_inv_apply_self] at h
    refine ⟨scalar n (hku.unit⁻¹ * hxu.unit), (scalar_mem_ker_map_quotientMk_iff n I _).2 ?_, ?_⟩
    · have h1 : ((hku.unit⁻¹ * hxu.unit : Rˣ) : R) - 1 =
          (hku.unit⁻¹ : Rˣ) * ((x i i - 1) - (k i i - 1)) := by
        rw [sub_sub_sub_cancel_right, mul_sub, IsUnit.val_inv_mul, Units.val_mul, hxu.unit_spec]
      rw [h1]
      exact I.mul_mem_left _ (I.sub_mem
        (by simpa using (mem_ker_map_quotientMk_iff I).1 hx i i)
        (by simpa using (mem_ker_map_quotientMk_iff I).1 hk i i))
    · rw [map_scalar, map_mul, map_inv]
      refine congrArg _ (inv_mul_eq_of_eq_mul (Units.ext ?_))
      simpa using h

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
    refine ⟨Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i u), ?_, by
      rw [TauCeti.det_diagGL, Fintype.prod_pi_mulSingle' i]⟩
    refine (diagGL_mem_ker_map_quotientMk_iff I).2 fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa using hu
    · simp [hj]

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

/-- Iterating `Matrix.GeneralLinearGroup.map σ` `l` times equals `map (σ ^ l)`. -/
theorem map_iterate (σ : R →+* R) (l : ℕ) (g : GL n R) :
    (map σ)^[l] g = map (σ ^ l) g := by
  induction l with
  | zero => simp [RingHom.one_def]
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, ← MonoidHom.comp_apply, ← map_comp, ← RingHom.mul_def,
      ← pow_succ']

/-- Horizontal invertible matrices compose: if `σ(G) A = B G` and `σ(H) B = D H`, then
`σ(H G) A = D (H G)`. -/
theorem map_mul_mul_eq_mul_mul {σ : R →+* R} {A B D G H : GL n R}
    (hG : map σ G * A = B * G) (hH : map σ H * B = D * H) :
    map σ (H * G) * A = D * (H * G) := by
  rw [map_mul, mul_assoc, hG, ← mul_assoc, hH, mul_assoc]

/-- The inverse of a horizontal invertible matrix is horizontal in the reverse direction: if
`σ(G) A = B G`, then `σ(G⁻¹) B = A G⁻¹`. -/
theorem map_inv_mul_eq_mul_inv {σ : R →+* R} {A B G : GL n R}
    (hG : map σ G * A = B * G) :
    map σ G⁻¹ * B = A * G⁻¹ := by
  rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, hG]

/-- A gauge equality in the general linear group gives the inverse horizontal equation
for the underlying matrices. -/
theorem val_map_inv_mul_eq_mul_val_inv_of_gauge_eq {σ : R →+* R} {B C G : GL n R}
    (h : map σ G * B * G⁻¹ = C) :
    G⁻¹.val.map σ * C.val = B.val * G⁻¹.val := by
  simpa only [Units.val_mul, val_map_apply] using
    congrArg Units.val (map_inv_mul_eq_mul_inv (mul_inv_eq_iff_eq_mul.mp h))

/-- Coercion to `S` of the determinant of `Matrix.GeneralLinearGroup.map f x` is `f (x.det : R)`. -/
theorem val_det_map {S : Type*} [CommRing S] (f : R →+* S) (x : GL n R) :
    ((map f x).det : S) = f (x.det : R) := by
  simpa [Units.coe_map] using congrArg Units.val (Matrix.GeneralLinearGroup.map_det f x)

/-- An algebra homomorphism sends an invertible matrix from the base ring to its scalar
extension in the target algebra. -/
@[simp]
theorem map_algHom_map_algebraMap {R S T n : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Fintype n] [DecidableEq n] (f : S →ₐ[R] T) (C : GL n R) :
    GeneralLinearGroup.map (f : S →+* T) (GeneralLinearGroup.map (algebraMap R S) C) =
      GeneralLinearGroup.map (algebraMap R T) C :=
  by rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp, AlgHom.comp_algebraMap]

/-- Conjugating the constant coefficient by `G` changes the horizontal matrix by right
multiplication by the image of `G⁻¹`. -/
theorem map_mul_map_algebraMap_conj_eq_mul {K S n : Type*} [CommRing K] [CommRing S]
    [Algebra K S] [Fintype n] [DecidableEq n] (σ : S →ₐ[K] S) (G : GL n K)
    {F A : GL n S} {C : GL n K}
    (hF : GeneralLinearGroup.map (σ : S →+* S) F *
      GeneralLinearGroup.map (algebraMap K S) C = A * F) :
    GeneralLinearGroup.map (σ : S →+* S) (F * GeneralLinearGroup.map (algebraMap K S) G⁻¹) *
      GeneralLinearGroup.map (algebraMap K S) (G * C * G⁻¹) =
        A * (F * GeneralLinearGroup.map (algebraMap K S) G⁻¹) := by
  rw [map_mul, map_algHom_map_algebraMap, mul_assoc, ← map_mul,
    show G⁻¹ * (G * C * G⁻¹) = C * G⁻¹ by simp [mul_assoc],
    map_mul, ← mul_assoc, hF, mul_assoc]

/-- An inverse eigenvector scalar cancels the eigenvalue in a gauge equation. -/
theorem scalar_map_inv_mul_scalar_mul_eq_mul_scalar_inv {K R n : Type*} [CommRing K] [CommRing R]
    [Algebra K R] [Fintype n] [DecidableEq n]
    {σ : R →+* R} {q : Kˣ} {c : Rˣ} (hq : σ c = algebraMap K R (q : K) * (c : R))
    (C : GL n R) :
    GeneralLinearGroup.scalar n (Units.map (σ : R →* R) c⁻¹) *
        (GeneralLinearGroup.scalar n (Units.map (algebraMap K R : K →* R) q) * C) =
      C * GeneralLinearGroup.scalar n c⁻¹ := by
  have hc : Units.map (σ : R →* R) c = Units.map (algebraMap K R : K →* R) q * c := by
    apply Units.ext
    simpa only [Units.val_mul, Units.coe_map, ← RingHom.toMonoidHom_eq_coe,
      RingHom.coe_toMonoidHom] using hq
  have hs : Units.map (σ : R →* R) c⁻¹ * Units.map (algebraMap K R : K →* R) q = c⁻¹ := by
    rw [map_inv, inv_mul_eq_iff_eq_mul, hc, mul_assoc, mul_inv_cancel, mul_one]
  rw [← mul_assoc, ← map_mul, hs]
  exact GeneralLinearGroup.scalar_commute _ _

/-- If `σ c = q c` for a unit scalar `c`, right multiplication of the gauge by `c⁻¹` changes the
constant matrix from `C` to `q C`. -/
theorem map_mul_scalar_inv_mul_map_algebraMap_scalar_mul_eq_mul
    {K R n : Type*} [CommRing K] [CommRing R] [Algebra K R]
    [Fintype n] [DecidableEq n] (σ : R →+* R) {q : Kˣ} {c : Rˣ}
    (hq : σ c = algebraMap K R (q : K) * (c : R)) {F A : GL n R} {C : GL n K}
    (hF : map σ F * map (algebraMap K R) C = A * F) :
    map σ (F * scalar n c⁻¹) * map (algebraMap K R) (scalar n q * C) =
      A * (F * scalar n c⁻¹) := by
  rw [map_mul, map_mul, map_scalar, map_scalar, mul_assoc,
    scalar_map_inv_mul_scalar_mul_eq_mul_scalar_inv hq, ← mul_assoc, hF, mul_assoc]

/-- A horizontal matrix stays horizontal under a change of scalars intertwining the two
endomorphisms: if `σR(B) A = A' B` and `ρ ∘ σR = σS ∘ ρ`, then `σS(ρ B) ρ(A) = ρ(A') ρ(B)`. -/
theorem map_map_mul_map_eq_map_mul_map_of_semiconj (ρ : R →+* S) {σR : R →+* R}
    {σS : S →+* S} (hσ : Function.Semiconj ρ σR σS) {A A' B : GL n R}
    (hB : map σR B * A = A' * B) :
    map σS (map ρ B) * map ρ A = map ρ A' * map ρ B := by
  have hσ' : σS.comp ρ = ρ.comp σR := RingHom.ext fun x ↦ (hσ x).symm
  rw [← map_comp_apply, ← map_comp, hσ', map_comp, map_comp_apply, ← map_mul, hB, map_mul]

/-- Transport a matrix equation along an algebra homomorphism intertwining two endomorphisms. -/
theorem map_map_mul_map_algebraMap_eq_of_semiconj {K R S T n : Type*}
    [CommRing K] [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] [Fintype n] [DecidableEq n]
    (ρ : S →ₐ[K] T) (σS : S →ₐ[K] S) (σT : T →ₐ[K] T) (ιR : R →ₐ[K] S) (ιT : R →ₐ[K] T)
    (hσ : Function.Semiconj ρ σS σT) (hι : ∀ x, ρ (ιR x) = ιT x)
    {A : GL n R} {C : GL n K} {F : GL n S}
    (hF : GeneralLinearGroup.map (σS : S →+* S) F *
      GeneralLinearGroup.map (algebraMap K S) C = GeneralLinearGroup.map (ιR : R →+* S) A * F) :
    GeneralLinearGroup.map (σT : T →+* T) (GeneralLinearGroup.map (ρ : S →+* T) F) *
      GeneralLinearGroup.map (algebraMap K T) C =
      GeneralLinearGroup.map (ιT : R →+* T) A * GeneralLinearGroup.map (ρ : S →+* T) F := by
  have hι' : (ρ : S →+* T).comp (ιR : R →+* S) = (ιT : R →+* T) := RingHom.ext hι
  rw [← hι', map_comp, MonoidHom.comp_apply, ← map_algHom_map_algebraMap ρ C]
  exact map_map_mul_map_eq_map_mul_map_of_semiconj (ρ : S →+* T) hσ hF

end Matrix.GeneralLinearGroup

namespace TauCeti

open Matrix

section MulSemiringAction

variable (n R : Type*) [DecidableEq n] [Fintype n] (G : Type*) [Group G]

section Semiring

variable [Semiring R] [MulSemiringAction G R]

/-- A group `G` acting on a semiring `R` by ring automorphisms acts on `GL n R` entrywise, by
group automorphisms: `g` acts by the units map of `(MulSemiringAction.toRingEquiv G R g).mapMatrix`.
-/
def glMapMulAut : G →* MulAut (GL n R) where
  toFun g := Units.mapEquiv (MulSemiringAction.toRingEquiv G R g).mapMatrix.toMulEquiv
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

variable {n R G}

/-- The automorphism by which `g` acts is the units map of the entrywise action of `g`. -/
theorem glMapMulAut_apply (g : G) (x : GL n R) :
    glMapMulAut n R G g x =
      Units.map
        ((MulSemiringAction.toRingHom G R g).mapMatrix (m := n) : Matrix n n R →* Matrix n n R) x :=
  (rfl)

/-- `g` acts on an invertible matrix by acting on each entry. -/
@[simp]
theorem coe_glMapMulAut_apply (g : G) (x : GL n R) (i j : n) :
    (glMapMulAut n R G g x : Matrix n n R) i j = g • (x : Matrix n n R) i j :=
  (rfl)

end Semiring

variable {n R G} [CommRing R] [MulSemiringAction G R]

/-- Over a commutative ring, the automorphism by which `g` acts is change of scalars along the
action of `g` on `R`. -/
@[simp]
theorem toMonoidHom_glMapMulAut (g : G) :
    (glMapMulAut n R G g : GL n R →* GL n R) =
      GeneralLinearGroup.map (MulSemiringAction.toRingHom G R g) :=
  (rfl)

/-- Coercion to `R` of the determinant of `glMapMulAut n R G g x` is `g • (x.det : R)`. -/
theorem val_det_glMapMulAut (g : G) (x : GL n R) :
    ((glMapMulAut n R G g x).det : R) = g • (x.det : R) := by
  have h : glMapMulAut n R G g x =
      GeneralLinearGroup.map (MulSemiringAction.toRingHom G R g) x :=
    DFunLike.congr_fun (toMonoidHom_glMapMulAut (n := n) (R := R) (G := G) g) x
  rw [h, Matrix.GeneralLinearGroup.val_det_map, MulSemiringAction.toRingHom_apply]

end MulSemiringAction

end TauCeti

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

/-- The image of an element of `SL(n, R)` in `GL n S` has positive determinant as a unit, when `S`
is an ordered ring. This is the form `0 < g.det.val` taken as a hypothesis by Mathlib's
`UpperHalfPlane.coe_smul_of_det_pos`. -/
theorem val_det_mapGL_pos [PartialOrder S] [IsStrictOrderedRing S] (g : SpecialLinearGroup n R) :
    0 < ((mapGL S g : GL n S).det : S) := by
  rw [det_mapGL, Units.val_one]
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

namespace Matrix

variable {R : Type*} [Semiring R]

/-- The inverse of an invertible horizontal matrix is horizontal in the opposite direction. -/
theorem map_inv_mul_eq_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : R →+* R)
    {A B : Matrix ι ι R} {G : GL ι R} (h : G.val.map σ * A = B * G.val) :
    (G⁻¹).val.map σ * B = A * (G⁻¹).val :=
  map_mul_eq_mul_of_mul_eq_one σ (Units.inv_mul G) (Units.mul_inv G) h

end Matrix
