/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.Algebra.BigOperators.AlternatingSum
public import TauCeti.Algebra.Homology.WordComplex
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Affine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
public import TauCeti.LinearAlgebra.Matrix.RowCol
public import TauCeti.RepresentationTheory.Rep.OfMulAction
public import TauCeti.RepresentationTheory.Rep.TensorShortExact
import TauCeti.Algebra.Homology.ChainComplex.Exact
import TauCeti.Data.List.OfFn
import TauCeti.LinearAlgebra.Finsupp.Supported
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Reduction

/-!
# The complexes of unimodular frames

A unimodular `p`-frame of `Rᵐ` is an `m × p` matrix with a left inverse: its columns form a basis
of a free direct summand of the module `Rᵐ` of columns. Deleting a column of a frame leaves a
frame, so a family of frames closed under deleting columns is a semi-simplicial set, whose
`(p - 1)`-simplices are its frames with `p` columns and whose `i`-th face deletes column `i`. Its
augmented chain complex is the free module on the frames, with the alternating sum of the faces as
differential. When a group acts on the family through `GL m R`, this is a complex of permutation
representations. These complexes are those through which van der Kallen proves homology stability
for the general linear groups: the group acts on a highly acyclic complex of frames, and the
spectral sequence of the action is built from the homology of the stabilisers of frames.

This file works with a `TauCeti.ColumnSystem φ`: a family of `m × p` matrices, one set for each
`p`, closed under deleting a column and under left multiplication by the image of
`φ : G →* GL m R`. Its augmented chain complex `TauCeti.ColumnSystem.chainComplex` is a complex of
representations of `G`, the free module on the members with `p` columns in degree `p`. The
complex is indexed by the number of columns: its degree `p` is the degree `p - 1` of the usual
augmented complex of the semi-simplicial set, and the chains on the single `m × 0` matrix, in
degree `0`, are the augmentation term. Thus exactness in degree `p` here is the vanishing of the
reduced homology of the frame complex in degree `p - 1`; exactness in degree `0` says that the
complex is nonempty, and exactness in degree `1` that it is connected.

The two families of frames are those of van der Kallen's complexes `F_n^0` and `F_n^1`:

* `TauCeti.frameSystem R m`: all unimodular frames of `Rᵐ`, with `GL m R` acting by left
  multiplication;
* `TauCeti.affineFrameSystem R m`: the unimodular frames of `Rᵐ ⊕ R` whose vectors lie in the
  affine hyperplane `Rᵐ + e_*`, their last coordinate being `1`, with `g : GL m R` acting through
  `diag(g, 1)`.

The low-degree exactness of these complexes which needs no condition on the ring is proved here:
both are nonempty, and the affine one is connected once `m` has two elements, every vertex being
joined to a standard one by an explicit path of two edges. The exactness of both complexes in a
range of degrees, for rings satisfying Bass's stable range condition, is in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.StableRange`.

## Main definitions

* `TauCeti.ColumnSystem`: a family of `m × p` matrices closed under deleting columns and under the
  action of `G` through `φ : G →* GL m R`.
* `TauCeti.ColumnSystem.face`: the `i`-th face, deleting column `i`.
* `TauCeti.ColumnSystem.d`: the alternating sum of the faces, a morphism of permutation
  representations.
* `TauCeti.ColumnSystem.chainComplex`: the augmented chain complex, in `Rep k G`.
* `TauCeti.ColumnSystem.chainComplexXZeroIso`: if the empty matrix is a member, its term in degree
  `0` is the trivial representation.
* `TauCeti.ColumnSystem.chainComplexInclusion`: the chain map induced by an inclusion of column
  systems.
* `TauCeti.ColumnSystem.MapsTo`: a ring homomorphism sends the members of a column system to those
  of another one, and `TauCeti.ColumnSystem.MapsTo.chainComplexMap`: the induced chain map.
* `TauCeti.ColumnSystem.Adjacent`: two members with one column are the faces of a member with two.
* `TauCeti.frameSystem`, `TauCeti.affineFrameSystem`: the complexes `F_n^0` and `F_n^1`.
* `TauCeti.standardUnimodularFrame`: the standard frame `(e₁, …, e_p)` of `Rⁿ`, and
  `TauCeti.stabilizerStandardUnimodularFrameEquivAffineGroup`: its stabiliser is the affine group
  `A_{n-p,p}(R)`.

## Main results

* `TauCeti.ColumnSystem.face_face`: the semi-simplicial identities, and
  `TauCeti.ColumnSystem.d_comp_d`: `d ∘ d = 0`.
* `TauCeti.ColumnSystem.chainComplex_exactAt_zero`: exactness in degree `0` when some member has one
  column.
* `TauCeti.ColumnSystem.chainComplex_exactAt_one`: exactness in degree `1` when adjacency
  connects all members with one column.
* `TauCeti.ColumnSystem.exact_map_sc'_chainComplex_iff`: exactness of the image of the complex
  under a functor, in terms of the images of the differentials `d`.
* `TauCeti.ColumnSystem.chainComplex_exactAt_of_isWordExactAt`: exactness from that of the complex
  of the words formed by the columns of the members.
* `TauCeti.ColumnSystem.chainComplex_exactAt_of_exists_vecCons_mem`: exactness in degree `p` when
  every finite set of members with `p` columns has a vector prepending to each of them as a member,
  the cone on that vector contracting the cycles supported there.
* `RingHom.mapsTo_frameSystem`: homomorphisms of commutative rings preserve unimodular frames.
* `TauCeti.isZero_frameSystem_chainComplex_X_of_card_lt`: over a ring satisfying the
  rank condition, for instance a nontrivial commutative ring, the complex of frames of `Rᵐ` vanishes
  in the degrees above `card m`.
* `TauCeti.face_standardUnimodularFrame`: the faces of a standard frame are translates of a
  standard frame by permutation matrices.
* `TauCeti.affineFrameSystem_chainComplex_exactAt_one`: the frames in `Rᵐ + e_*` form a connected
  complex once `1 < card m`.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  §2 (unimodular sequences, the complexes `O(X)`, Convention 2.2 and Theorem 2.6) and the proof of
  Proposition 3.7 (the augmented chain complexes of frames).
-/

public section

noncomputable section

open CategoryTheory Limits Matrix

namespace TauCeti

universe u u' v w

variable {R : Type u} [Ring R] {m : Type u'} [Fintype m] [DecidableEq m] {G : Type v} [Monoid G]

/-- A family of matrices with rows indexed by `m`, one set of `m × p` matrices for each number `p`
of columns, closed under deleting a column and under left multiplication by the image of
`φ : G →* GL m R`. Its members with `p` columns are the `(p - 1)`-simplices of a semi-simplicial
`G`-set, the faces deleting one column. -/
@[ext]
structure ColumnSystem (φ : G →* GL m R) where
  /-- The members with `p` columns. -/
  carrier (p : ℕ) : Set (Matrix m (Fin p) R)
  /-- Deleting a column of a member gives a member. -/
  submatrix_succAbove_mem {p : ℕ} {A : Matrix m (Fin (p + 1)) R} (i : Fin (p + 1)) :
    A ∈ carrier (p + 1) → A.submatrix id i.succAbove ∈ carrier p
  /-- Members are stable under left multiplication by the image of `φ`. -/
  mul_mem {p : ℕ} (g : G) {A : Matrix m (Fin p) R} :
    A ∈ carrier p → (φ g : Matrix m m R) * A ∈ carrier p

namespace ColumnSystem

variable {φ : G →* GL m R} (F : ColumnSystem φ)

/-- `G` acts on the members with `p` columns by left multiplication through `φ`. -/
instance (p : ℕ) : MulAction G (F.carrier p) where
  smul g A := ⟨(φ g : Matrix m m R) * (A : Matrix m (Fin p) R), F.mul_mem g A.property⟩
  -- the action is being defined here, so the goals are stated through its formula
  one_smul A := Subtype.ext <| by
    change (φ 1 : Matrix m m R) * (A : Matrix m (Fin p) R) = A
    simp
  mul_smul g h A := Subtype.ext <| by
    change (φ (g * h) : Matrix m m R) * (A : Matrix m (Fin p) R) =
      (φ g : Matrix m m R) * ((φ h : Matrix m m R) * (A : Matrix m (Fin p) R))
    simp [Matrix.mul_assoc]

@[simp]
theorem coe_smul {p : ℕ} (g : G) (A : F.carrier p) :
    ((g • A : F.carrier p) : Matrix m (Fin p) R) =
      (φ g : Matrix m m R) * (A : Matrix m (Fin p) R) :=
  (rfl)

/-- The `i`-th face of a member with `p + 1` columns: delete its column `i`. -/
def face {p : ℕ} (i : Fin (p + 1)) (A : F.carrier (p + 1)) : F.carrier p :=
  ⟨(A : Matrix m (Fin (p + 1)) R).submatrix id i.succAbove,
    F.submatrix_succAbove_mem i A.property⟩

@[simp]
theorem coe_face {p : ℕ} (i : Fin (p + 1)) (A : F.carrier (p + 1)) :
    (F.face i A : Matrix m (Fin p) R) = (A : Matrix m (Fin (p + 1)) R).submatrix id i.succAbove :=
  (rfl)

/-- The faces are equivariant. -/
theorem face_smul {p : ℕ} (i : Fin (p + 1)) (g : G) (A : F.carrier (p + 1)) :
    F.face i (g • A) = g • F.face i A := by
  ext a b
  simp [Matrix.mul_apply]

/-- The semi-simplicial identity `dᵢ ∘ dⱼ₊₁ = dⱼ ∘ dᵢ` for `i ≤ j`. -/
theorem face_face {p : ℕ} {i j : Fin (p + 1)} (hij : i ≤ j) (A : F.carrier (p + 2)) :
    F.face i (F.face j.succ A) = F.face j (F.face i.castSucc A) := by
  have hlt : i.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hij
  ext a b
  simp only [coe_face, submatrix_apply, id]
  have h := Fin.succAbove_succAbove_succAbove_predAbove j.succ i b
  rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.predAbove_of_castSucc_lt _ _ hlt,
    Fin.pred_succ] at h
  exact congrArg ((A : Matrix m (Fin (p + 2)) R) a) h.symm

variable (k : Type w) [Ring k]

/-- The `i`-th face as a morphism of permutation representations. -/
def faceHom {p : ℕ} (i : Fin (p + 1)) :
    Rep.ofMulAction k G (F.carrier (p + 1)) ⟶ Rep.ofMulAction k G (F.carrier p) :=
  (⟨F.face i, F.face_smul i⟩ : F.carrier (p + 1) →ₑ[MonoidHom.id G] F.carrier p).toRepRes

-- `faceHom` is stated between permutation representations rather than through `Rep.res`, so
-- `MulActionHom.toRepRes_hom_single` is restated at this type for `simp`.
@[simp]
theorem faceHom_hom_single {p : ℕ} (i : Fin (p + 1)) (A : F.carrier (p + 1)) (r : k) :
    (dsimp% only ((F.faceHom k i).hom (MonoidAlgebra.single A r))) =
      MonoidAlgebra.single (F.face i A) r :=
  MulActionHom.toRepRes_hom_single _ A r

/-- The semi-simplicial identities for the face morphisms. -/
theorem faceHom_comp_faceHom {p : ℕ} {i j : Fin (p + 1)} (hij : i ≤ j) :
    F.faceHom k j.succ ≫ F.faceHom k i = F.faceHom k i.castSucc ≫ F.faceHom k j := by
  ext A
  simp [F.face_face hij]

/-- The differential, the alternating sum `∑ᵢ (-1)ⁱ dᵢ` of the faces. -/
def d (p : ℕ) : Rep.ofMulAction k G (F.carrier (p + 1)) ⟶ Rep.ofMulAction k G (F.carrier p) :=
  ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • F.faceHom k i

/-- Unfolding `TauCeti.ColumnSystem.d` as the alternating sum of the maps induced by the faces. -/
theorem d_eq_sum (p : ℕ) : F.d k p = ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • F.faceHom k i :=
  (rfl)

/-- The alternating sum of the faces squares to zero. -/
theorem d_comp_d (p : ℕ) : F.d k (p + 1) ≫ F.d k p = 0 := by
  rw [d, d, Preadditive.sum_comp]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero (fun i j => F.faceHom k i ≫ F.faceHom k j)
      fun i j hij => F.faceHom_comp_faceHom k hij)
  rw [Preadditive.zsmul_comp, Preadditive.comp_sum]
  simp only [Preadditive.comp_zsmul]

/-- The differential of a member is the alternating sum of its faces. -/
@[simp]
theorem d_hom_single {p : ℕ} (A : F.carrier (p + 1)) (r : k) :
    (dsimp% only ((F.d k p).hom (MonoidAlgebra.single A r))) =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • MonoidAlgebra.single (F.face i A) r := by
  simp [d, Rep.sum_hom, Rep.zsmul_hom, Representation.IntertwiningMap.sum_apply]

/-- The augmented chain complex of a column system: the permutation representation on the
members with `p` columns in degree `p`, with the alternating sum of the faces as differential. Its
degree `0` holds the chains on the empty `m × 0` matrix, when it is a member, and the differential
out of degree `1` is the augmentation. -/
def chainComplex : ChainComplex (Rep.{max w u u'} k G) ℕ :=
  ChainComplex.of (fun p => Rep.ofMulAction k G (F.carrier p)) (F.d k) (F.d_comp_d k)

theorem chainComplex_X (p : ℕ) :
    (F.chainComplex k).X p = Rep.ofMulAction k G (F.carrier p) :=
  (rfl)

/-- The object of the augmented chain complex in degree `p` is the permutation representation on
the members with `p` columns. -/
def chainComplexXIso (p : ℕ) : (F.chainComplex k).X p ≅ Rep.ofMulAction k G (F.carrier p) :=
  Iso.refl _

/-- The identification `chainComplexXIso` is the isomorphism of the equality `chainComplex_X`. -/
theorem chainComplexXIso_eq (p : ℕ) :
    F.chainComplexXIso k p = eqToIso (F.chainComplex_X k p) :=
  (rfl)

/-- The action on the chains of the augmented chain complex: `g` sends a member `A` to `g • A`. -/
@[simp]
theorem chainComplex_X_ρ_chainComplexXIso_inv_hom_single {p : ℕ} (g : G) (A : F.carrier p) (r : k) :
    ((F.chainComplex k).X p).ρ g ((F.chainComplexXIso k p).inv.hom (MonoidAlgebra.single A r)) =
      (F.chainComplexXIso k p).inv.hom (MonoidAlgebra.single (g • A) r) := by
  rw [← Rep.hom_comm_apply, Representation.ofMulAction_single]

/-- If the empty matrix is a member, the term of the augmented chain complex in degree `0`, the
permutation representation on this single member, is the trivial representation `k`. -/
def chainComplexXZeroIso (k : Type (max u u')) [Ring k] (h : 0 ∈ F.carrier 0) :
    (F.chainComplex k).X 0 ≅ Rep.trivial k G k :=
  -- Mathlib's isomorphism asks for a monoid structure on the one-point `G`-set, which only serves
  -- to name its point
  letI : Unique (F.carrier 0) := ⟨⟨⟨0, h⟩⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  letI := (Equiv.ofUnique (F.carrier 0) PUnit.{1}).mulOneClass
  F.chainComplexXIso k 0 ≪≫ Rep.ofMulActionSubsingletonIsoTrivial k G (F.carrier 0)

/-- The identification of `k` with the term in degree `0` sends a scalar to that multiple of the
empty matrix. -/
@[simp]
theorem chainComplexXZeroIso_inv_hom_apply (k : Type (max u u')) [Ring k]
    (h : 0 ∈ F.carrier 0) (r : k) :
    (F.chainComplexXZeroIso k h).inv.hom r =
      (F.chainComplexXIso k 0).inv.hom (MonoidAlgebra.single ⟨0, h⟩ r) := by
  rw [chainComplexXZeroIso, Iso.trans_inv, Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  -- Mathlib's isomorphism sends `r` to `r` times the point `1` of the monoid structure, and there
  -- is only one point
  exact congrArg (fun A : F.carrier 0 ↦ (F.chainComplexXIso k 0).inv.hom (MonoidAlgebra.single A r))
    (Subtype.ext (Subsingleton.elim _ _))

/-- The identification of the term in degree `0` with `k` reads off the coefficient of the empty
matrix. -/
@[simp]
theorem chainComplexXZeroIso_hom_hom_single (k : Type (max u u')) [Ring k]
    (h : 0 ∈ F.carrier 0) (A : F.carrier 0) (r : k) :
    (F.chainComplexXZeroIso k h).hom.hom
      ((F.chainComplexXIso k 0).inv.hom (MonoidAlgebra.single A r)) = r := by
  rw [show A = ⟨0, h⟩ from Subtype.ext (Subsingleton.elim _ _),
    ← chainComplexXZeroIso_inv_hom_apply, Rep.hom_inv_apply]

/-- The differential of the augmented chain complex is the alternating sum of the faces, through
the identifications `chainComplexXIso` of its objects. -/
@[simp]
theorem chainComplex_d (p : ℕ) :
    (F.chainComplex k).d (p + 1) p =
      (F.chainComplexXIso k (p + 1)).hom ≫ F.d k p ≫ (F.chainComplexXIso k p).inv := by
  -- The identifications are identities, which the category laws then remove.
  change _ = 𝟙 _ ≫ F.d k p ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact ChainComplex.of_d (fun p => Rep.ofMulAction k G (F.carrier p)) (F.d k) p

/-- The differential of the augmented chain complex, on chains. -/
theorem chainComplex_d_hom_apply {p : ℕ} (z : Rep.ofMulAction k G (F.carrier (p + 1))) :
    ((F.chainComplex k).d (p + 1) p).hom ((F.chainComplexXIso k (p + 1)).inv.hom z) =
      (F.chainComplexXIso k p).inv.hom ((F.d k p).hom z) := by
  have h : (F.chainComplexXIso k (p + 1)).inv ≫ (F.chainComplex k).d (p + 1) p =
      F.d k p ≫ (F.chainComplexXIso k p).inv := by simp
  exact congr(($h).hom z)

/-- The differential out of degree `1` is the augmentation: it sends every member with one column to
the empty matrix. -/
theorem chainComplex_d_one_zero_hom_apply_single (h : 0 ∈ F.carrier 0) (A : F.carrier 1) (r : k) :
    ((F.chainComplex k).d 1 0).hom ((F.chainComplexXIso k 1).inv.hom (MonoidAlgebra.single A r)) =
      (F.chainComplexXIso k 0).inv.hom (MonoidAlgebra.single ⟨0, h⟩ r) := by
  rw [chainComplex_d_hom_apply, d_hom_single]
  simp [Subsingleton.elim (F.face 0 A) ⟨0, h⟩]

section Inclusion

variable {F} {F' : ColumnSystem φ}

/-- The morphism of permutation representations induced by an inclusion of column systems. -/
def inclusionHom (h : ∀ p, F.carrier p ⊆ F'.carrier p) (p : ℕ) :
    Rep.ofMulAction k G (F.carrier p) ⟶ Rep.ofMulAction k G (F'.carrier p) :=
  (⟨Set.inclusion (h p), fun _ _ ↦ Subtype.ext (by simp)⟩ :
    F.carrier p →ₑ[MonoidHom.id G] F'.carrier p).toRepRes

/-- The inclusion of column systems sends a member to itself. -/
@[simp]
theorem inclusionHom_hom_single (h : ∀ p, F.carrier p ⊆ F'.carrier p) (p : ℕ) (A : F.carrier p)
    (r : k) :
    (dsimp% only ((inclusionHom k h p).hom (MonoidAlgebra.single A r))) =
      MonoidAlgebra.single (Set.inclusion (h p) A) r :=
  MulActionHom.toRepRes_hom_single _ A r

/-- The inclusions of column systems commute with the differentials. -/
@[reassoc (attr := simp)]
theorem inclusionHom_comp_d (h : ∀ p, F.carrier p ⊆ F'.carrier p) (p : ℕ) :
    inclusionHom k h (p + 1) ≫ F'.d k p = F.d k p ≫ inclusionHom k h p := by
  have hf (i : Fin (p + 1)) (A : F.carrier (p + 1)) :
      F'.face i (Set.inclusion (h _) A) = Set.inclusion (h _) (F.face i A) :=
    Subtype.ext (by simp)
  ext A
  simp [hf]

/-- The chain map between augmented chain complexes induced by an inclusion of column systems. -/
def chainComplexInclusion (h : ∀ p, F.carrier p ⊆ F'.carrier p) :
    F.chainComplex k ⟶ F'.chainComplex k where
  f p := (F.chainComplexXIso k p).hom ≫ inclusionHom k h p ≫ (F'.chainComplexXIso k p).inv
  comm' := by
    rintro _ p rfl
    simp

/-- The chain map of an inclusion of column systems, through the identifications
`chainComplexXIso`. -/
@[simp]
theorem chainComplexInclusion_f (h : ∀ p, F.carrier p ⊆ F'.carrier p) (p : ℕ) :
    (chainComplexInclusion k h).f p =
      (F.chainComplexXIso k p).hom ≫ inclusionHom k h p ≫ (F'.chainComplexXIso k p).inv :=
  (rfl)

/-- The chain map of an inclusion of column systems is a monomorphism in each degree. -/
instance mono_chainComplexInclusion_f (h : ∀ p, F.carrier p ⊆ F'.carrier p) (p : ℕ) :
    Mono ((chainComplexInclusion k h).f p) := by
  have hinj : Function.Injective (inclusionHom k h p).hom.toLinearMap := by
    have hcoe : ⇑(MonoidAlgebra.mapDomainLinearMap k k (Set.inclusion (h p))) =
        MonoidAlgebra.mapDomain (Set.inclusion (h p)) := funext fun x ↦ by ext; simp
    rw [inclusionHom, MulActionHom.toRepRes_hom_toLinearMap, hcoe]
    exact MonoidAlgebra.mapDomain_injective (Set.inclusion_injective (h p))
  have : Mono (inclusionHom k h p) := (Rep.mono_iff_injective _).2 hinj
  rw [chainComplexInclusion_f]
  infer_instance

/-- Where the two column systems have the same members, the chain map of the inclusion is an
isomorphism. -/
theorem isIso_chainComplexInclusion_f (h : ∀ p, F.carrier p ⊆ F'.carrier p) {p : ℕ}
    (hp : F.carrier p = F'.carrier p) : IsIso ((chainComplexInclusion k h).f p) := by
  let e : F.carrier p ≃ F'.carrier p := Equiv.subtypeEquivRight fun A ↦ by rw [hp]
  have he (A : F.carrier p) : e A = Set.inclusion (h p) A := Subtype.ext (by simp [e])
  have : inclusionHom k h p =
      (ofMulActionIsoCongr k (G := G) e fun g A ↦ Subtype.ext (by simp [e])).hom := by
    ext A
    rw [inclusionHom_hom_single, ofMulActionIsoCongr_hom_hom_single, he]
  rw [chainComplexInclusion_f, this]
  infer_instance

end Inclusion

section Map

variable {S : Type*} [Ring S] {H : Type*} [Monoid H] {ψ : H →* GL m S}

/-- A ring homomorphism `f : R →+* S` and a homomorphism `g : G →* H` of the acting groups are
compatible with two column systems `F` over `R` and `F'` over `S` if applying `f` to the entries
sends the members of `F` to members of `F'` and the action of `x : G` to that of `g x`. -/
structure MapsTo (F : ColumnSystem φ) (F' : ColumnSystem ψ) (f : R →+* S) (g : G →* H) : Prop where
  /-- Applying `f` to the entries sends members to members. -/
  map_mem ⦃p : ℕ⦄ ⦃A : Matrix m (Fin p) R⦄ : A ∈ F.carrier p → A.map f ∈ F'.carrier p
  /-- Applying `f` to the entries sends the matrix by which `x` acts to that by which `g x` acts. -/
  coe_apply_eq_map (x : G) : (ψ (g x) : Matrix m m S) = (φ x : Matrix m m R).map f

/-- The identity sends the members of a column system to themselves. -/
protected theorem MapsTo.id (F : ColumnSystem φ) :
    MapsTo F F (RingHom.id R) (MonoidHom.id G) where
  map_mem _ _ hA := by simpa using hA
  coe_apply_eq_map _ := by simp

variable {F} {F' : ColumnSystem ψ} {f : R →+* S} {g : G →* H} (h : MapsTo F F' f g)

/-- Compatible homomorphisms compose. -/
protected theorem MapsTo.comp {T : Type*} [Ring T] {K : Type*} [Monoid K] {χ : K →* GL m T}
    {F'' : ColumnSystem χ} {f' : S →+* T} {g' : H →* K} (h' : MapsTo F' F'' f' g')
    (h : MapsTo F F' f g) : MapsTo F F'' (f'.comp f) (g'.comp g) where
  map_mem _ _ hA := by simpa [Matrix.map_map] using h'.map_mem (h.map_mem hA)
  coe_apply_eq_map x := by
    simp [h'.coe_apply_eq_map, h.coe_apply_eq_map, Matrix.map_map]

/-- The equivariant map on the members with `p` columns which applies `f` to the entries. -/
def MapsTo.map (p : ℕ) : F.carrier p →ₑ[g] F'.carrier p where
  toFun A := ⟨(A : Matrix m (Fin p) R).map f, h.map_mem A.property⟩
  map_smul' x A := Subtype.ext <| by simp [h.coe_apply_eq_map, Matrix.map_mul]

@[simp]
theorem MapsTo.coe_map_apply {p : ℕ} (A : F.carrier p) :
    (h.map p A : Matrix m (Fin p) S) = (A : Matrix m (Fin p) R).map f :=
  (rfl)

/-- Applying the identity to the entries changes nothing. -/
@[simp]
theorem MapsTo.map_id {g : G →* G} (h : MapsTo F F (RingHom.id R) g) (p : ℕ) :
    ⇑(h.map p) = id :=
  funext fun A ↦ Subtype.ext <| by rw [h.coe_map_apply, RingHom.coe_id, Matrix.map_id, id]

/-- Applying a composite to the entries is applying the two ring homomorphisms in turn. -/
theorem MapsTo.map_comp {T : Type*} [Ring T] {K : Type*} [Monoid K] {χ : K →* GL m T}
    {F'' : ColumnSystem χ} {f' : S →+* T} {g' : H →* K} {g'' : G →* K} (h' : MapsTo F' F'' f' g')
    (h'' : MapsTo F F'' (f'.comp f) g'') (p : ℕ) : ⇑(h''.map p) = h'.map p ∘ h.map p :=
  funext fun A ↦ Subtype.ext <| by
    rw [Function.comp_apply, h''.coe_map_apply, h'.coe_map_apply, h.coe_map_apply,
      RingHom.coe_comp, Matrix.map_map]

/-- Applying `f` to the entries commutes with deleting a column. -/
@[simp]
theorem MapsTo.face_map {p : ℕ} (i : Fin (p + 1)) (A : F.carrier (p + 1)) :
    F'.face i (h.map (p + 1) A) = h.map p (F.face i A) :=
  Subtype.ext (by ext; simp)

section ChainMap

variable {S : Type u} [Ring S] {ψ : H →* GL m S} {F' : ColumnSystem ψ} {f : R →+* S}
  (h : MapsTo F F' f g)

/-- Applying `f` to the entries commutes with the differentials. -/
@[reassoc]
theorem MapsTo.toRepRes_map_comp_d (p : ℕ) :
    (h.map (p + 1)).toRepRes ≫ (Rep.resFunctor g).map (F'.d k p) =
      F.d k p ≫ (h.map p).toRepRes := by
  refine Rep.ofMulAction_hom_ext fun A ↦ ?_
  have h1 : ((Rep.resFunctor g).map (F'.d k p)).hom
      ((h.map (p + 1)).toRepRes.hom (MonoidAlgebra.single A 1)) =
        (F'.d k p).hom (MonoidAlgebra.single (h.map (p + 1) A) 1) :=
    (Rep.resMap_hom_apply ..).trans <| congrArg _ <| by
      rw [MulActionHom.coe_toRepRes_hom, MonoidAlgebra.mapDomain_single]
  rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply]
  -- `h1` is not used by `rw`, since its two sides lie in the restricted representation and in the
  -- original one, whose carriers agree by definition
  refine h1.trans ?_
  rw [d_hom_single, d_hom_single, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, MulActionHom.coe_toRepRes_hom, MonoidAlgebra.mapDomain_single, h.face_map]

/-- The chain map between augmented chain complexes which applies `f` to the entries. -/
def MapsTo.chainComplexMap : F.chainComplex k ⟶
    ((Rep.resFunctor g).mapHomologicalComplex _).obj (F'.chainComplex k) where
  f p := (F.chainComplexXIso k p).hom ≫ (h.map p).toRepRes ≫
    (Rep.resFunctor g).map (F'.chainComplexXIso k p).inv
  comm' := by
    rintro _ p rfl
    have h1 := (Rep.resFunctor g).congr_map (F'.chainComplex_d k p)
    rw [Functor.map_comp, Functor.map_comp] at h1
    rw [Functor.mapHomologicalComplex_obj_d, h1, chainComplex_d]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [Iso.inv_hom_id_map_assoc (F'.chainComplexXIso k (p + 1)) (Rep.resFunctor g),
      h.toRepRes_map_comp_d_assoc k p]

/-- The chain map which applies `f` to the entries, through the identifications
`chainComplexXIso`. -/
@[simp]
theorem MapsTo.chainComplexMap_f (p : ℕ) :
    (h.chainComplexMap k).f p = (F.chainComplexXIso k p).hom ≫ (h.map p).toRepRes ≫
      (Rep.resFunctor g).map (F'.chainComplexXIso k p).inv :=
  (rfl)

/-- The chain map which applies `f` to the entries, on the members of `F`. -/
theorem MapsTo.chainComplexMap_f_hom_single {p : ℕ} (A : F.carrier p) (r : k) :
    Eq (α := (F'.chainComplex k).X p) (((h.chainComplexMap k).f p).hom
      ((F.chainComplexXIso k p).inv.hom (MonoidAlgebra.single A r)))
        ((F'.chainComplexXIso k p).inv.hom (MonoidAlgebra.single (h.map p A) r)) := by
  have h1 : (F.chainComplexXIso k p).inv ≫ (h.chainComplexMap k).f p =
      (h.map p).toRepRes ≫ (Rep.resFunctor g).map (F'.chainComplexXIso k p).inv := by
    rw [chainComplexMap_f, Iso.inv_hom_id_assoc]
  -- the value of the chain map lies in the restriction of `(F'.chainComplex k).X p`, whose carrier
  -- is the original one by definition; the statement and the last step use this
  refine (congr(($h1).hom (MonoidAlgebra.single A r))).trans ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, MulActionHom.coe_toRepRes_hom,
    MonoidAlgebra.mapDomain_single]
  exact Rep.resMap_hom_apply ..

end ChainMap

end Map

/-- For a functor `Φ`, exactness of the image of the augmented chain complex in degree `p + 1` is
exactness of `Φ (F.d k (p + 1))` followed by `Φ (F.d k p)`. -/
theorem exact_map_sc'_chainComplex_iff {C : Type*} [Category* C] [HasZeroMorphisms C]
    (Φ : Rep.{max w u u'} k G ⥤ C) [Φ.PreservesZeroMorphisms] (p : ℕ) :
    (((F.chainComplex k).sc' (p + 2) (p + 1) p).map Φ).Exact ↔
      (ShortComplex.mk (Φ.map (F.d k (p + 1))) (Φ.map (F.d k p))
        (by rw [← Φ.map_comp, F.d_comp_d, Φ.map_zero])).Exact := by
  refine ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
    (Φ.mapIso (F.chainComplexXIso k _)) (Φ.mapIso (F.chainComplexXIso k _))
    (Φ.mapIso (F.chainComplexXIso k _)) ?_ ?_)
  -- both squares are the images under `Φ` of the squares defining `F.chainComplex k`; the `change`s
  -- unfold the components of `sc'`, `ShortComplex.map` and `Functor.mapIso`
  · change Φ.map _ ≫ Φ.map _ = Φ.map ((F.chainComplex k).d _ _) ≫ Φ.map _
    rw [← Φ.map_comp, ← Φ.map_comp, F.chainComplex_d]
    simp
  · change Φ.map _ ≫ Φ.map _ = Φ.map ((F.chainComplex k).d _ _) ≫ Φ.map _
    rw [← Φ.map_comp, ← Φ.map_comp, F.chainComplex_d]
    simp

/-- Two members with one column are **adjacent** when they are the two faces of a member with two
columns: `x` is its first column and `y` its second, `x = face 1 e` and `y = face 0 e`. -/
def Adjacent (x y : F.carrier 1) : Prop :=
  ∃ e : F.carrier 2, F.face 1 e = x ∧ F.face 0 e = y

/-- Unfolding adjacency: `x` and `y` are the faces `face 1 e` and `face 0 e` of a member `e` with
two columns. -/
theorem adjacent_iff {x y : F.carrier 1} :
    F.Adjacent x y ↔ ∃ e : F.carrier 2, F.face 1 e = x ∧ F.face 0 e = y :=
  Iff.rfl

/-- The augmented chain complex is exact in degree `0` when its augmentation is onto. -/
private theorem chainComplex_exactAt_zero_of_surjective
    (hsurj : Function.Surjective (F.d k 0).hom) : (F.chainComplex k).ExactAt 0 := by
  rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp), Rep.exact_iff_function_exact]
  have hg : (F.chainComplex k).d 0 0 = 0 := (F.chainComplex k).shape _ _ (by simp)
  intro x
  simp only [HomologicalComplex.shortComplexFunctor'_obj_g,
    HomologicalComplex.shortComplexFunctor'_obj_f, hg, chainComplex_d,
    chainComplexXIso_eq, eqToIso.hom, eqToIso.inv]
  -- The identifications `chainComplexXIso` are `eqToHom`s of definitional equalities, hence
  -- identities by definition, and composing with them leaves the underlying map unchanged.
  exact ⟨fun _ => hsurj x, fun _ => rfl⟩

/-- The augmented chain complex is exact in degree `0`, its augmentation onto the chains on the
empty member is onto, as soon as some member has one column. -/
theorem chainComplex_exactAt_zero (h : (F.carrier 1).Nonempty) :
    (F.chainComplex k).ExactAt 0 := by
  obtain ⟨A, hA⟩ := h
  refine F.chainComplex_exactAt_zero_of_surjective k fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | single B r =>
    refine ⟨MonoidAlgebra.single ⟨A, hA⟩ r, ?_⟩
    simp [d_hom_single, Subsingleton.elim (F.face 0 ⟨A, hA⟩) B]

/-- A boundary is a cycle. -/
@[simp]
theorem d_hom_d_hom_apply {p : ℕ} (y : Rep.ofMulAction k G (F.carrier (p + 2))) :
    (F.d k p).hom ((F.d k (p + 1)).hom y) = 0 := by
  have h := congrArg (fun f => f.hom y) (F.d_comp_d k p)
  simpa [Representation.IntertwiningMap.comp_apply] using h

/-- The augmented chain complex is exact in a positive degree when every cycle is a boundary. -/
private theorem chainComplex_exactAt_succ {p : ℕ}
    (h : ∀ z : MonoidAlgebra k (F.carrier (p + 1)), (F.d k p).hom z = 0 →
      ∃ y, (F.d k (p + 1)).hom y = z) : (F.chainComplex k).ExactAt (p + 1) := by
  rw [chainComplex]
  refine ChainComplex.of_exactAt_succ _ _ (F.d_comp_d k) p
    ((Rep.exact_iff_function_exact _).2 fun z ↦ ⟨h z, ?_⟩)
  rintro ⟨y, rfl⟩
  exact F.d_hom_d_hom_apply k y

/-- The `1`-cycles are the `1`-boundaries when the `1`-skeleton is connected: every member with
one column is related to a fixed one `x₀` by the equivalence relation generated by adjacency. -/
private theorem exact_d_one_d_zero (x₀ : F.carrier 1) (h : ∀ x, Relation.EqvGen F.Adjacent x₀ x) :
    Function.Exact (F.d k 1).hom (F.d k 0).hom := by
  set S := LinearMap.range (F.d k 1).hom.toLinearMap
  -- differences of basis vectors along the equivalence relation generated by adjacency are
  -- boundaries
  have hrel : ∀ x y, Relation.EqvGen F.Adjacent x y →
      MonoidAlgebra.single y (1 : k) - MonoidAlgebra.single x 1 ∈ S := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨e, rfl, rfl⟩ := F.adjacent_iff.mp hxy
      refine ⟨MonoidAlgebra.single e 1, ?_⟩
      simp [d_hom_single, Fin.sum_univ_two, sub_eq_add_neg]
    | refl x => simp
    | symm x y _ ih => simpa using S.neg_mem ih
    | trans x y z _ _ ihxy ihyz => simpa using S.add_mem ihyz ihxy
  -- every chain differs from a multiple of the basis vector at `x₀` by a boundary
  have key : ∀ z,
      z - ((F.d k 0).hom z).coeff (F.face 0 x₀) • MonoidAlgebra.single x₀ (1 : k) ∈ S := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simpa [map_add, add_smul, sub_add_sub_comm] using S.add_mem hx hy
    | single x r =>
      simpa [d_hom_single, Subsingleton.elim (F.face 0 x) (F.face 0 x₀), smul_sub] using
        S.smul_mem r (hrel _ _ (h x))
  intro z
  constructor
  · intro hz
    have hz' := key z
    rw [hz] at hz'
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (by simpa using hz')
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    exact F.d_hom_d_hom_apply k y

/-- The augmented chain complex is exact in degree `1` when its `1`-skeleton is connected: every
member with one column is related to a fixed one `x₀` by the equivalence relation generated by
adjacency. -/
theorem chainComplex_exactAt_one (x₀ : F.carrier 1)
    (h : ∀ x, Relation.EqvGen F.Adjacent x₀ x) : (F.chainComplex k).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp), Rep.exact_iff_function_exact]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_g,
    HomologicalComplex.shortComplexFunctor'_obj_f, chainComplex_d,
    chainComplexXIso_eq, eqToIso.hom, eqToIso.inv]
  -- The identifications `chainComplexXIso` are `eqToHom`s of definitional equalities, hence
  -- identities by definition, and composing with them leaves the underlying map unchanged.
  exact F.exact_d_one_d_zero k x₀ h

/-! ### Exactness from words

A matrix is determined by the list of its columns, so the augmented chain complex of a column system
is the complex of a set of words in the alphabet `m → R`. -/

/-- The word of the columns of a member. -/
private abbrev columnWord {p : ℕ} (A : F.carrier p) : List (m → R) :=
  List.ofFn (A : Matrix m (Fin p) R).col

private theorem columnWord_injective (p : ℕ) :
    Function.Injective (F.columnWord : F.carrier p → List (m → R)) := fun _ _ h ↦
  Subtype.ext (Matrix.col_injective (List.ofFn_injective h))

/-- Under the passage to words of columns, the differential is the boundary of words. -/
private theorem mapDomain_columnWord_d {p : ℕ} (z : MonoidAlgebra k (F.carrier (p + 1))) :
    ((F.d k p).hom z).coeff.mapDomain F.columnWord =
      wordBoundary k (m → R) (z.coeff.mapDomain F.columnWord) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, hx, hy]
  | single A r =>
    rw [d_hom_single, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, wordBoundary_single,
      List.length_ofFn, Finset.sum_range, MonoidAlgebra.coeff_sum, Finsupp.mapDomain_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hface : (F.face i A : Matrix m (Fin p) R).col =
        fun j ↦ (A : Matrix m (Fin (p + 1)) R).col (i.succAbove j) := by
      ext j r
      simp
    rw [MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul, MonoidAlgebra.coeff_single,
      Finsupp.mapDomain_single, columnWord, List.eraseIdx_ofFn, hface]

/-- **Exactness of a column system from its words of columns.** If `S` is the set of the lists of
columns of the members of a column system, then the augmented chain complex of the column system is
exact in the degrees where the complex of the words `S` is. -/
theorem chainComplex_exactAt_of_isWordExactAt {S : Set (List (m → R))}
    (hS : ∀ {q : ℕ} (A : Matrix m (Fin q) R), List.ofFn A.col ∈ S ↔ A ∈ F.carrier q) {p : ℕ}
    (h : IsWordExactAt k S p) : (F.chainComplex k).ExactAt p := by
  have hmem {q : ℕ} (z : MonoidAlgebra k (F.carrier q)) :
      z.coeff.mapDomain F.columnWord ∈ Finsupp.supported k k {l ∈ S | l.length = q} :=
    Finsupp.mapDomain_mem_supported k (s := Set.univ) (by simp)
      fun A _ ↦ ⟨(hS _).2 A.property, List.length_ofFn⟩
  -- a cycle bounds a chain on the words of `S`, which comes from a chain on the members
  have key (z : MonoidAlgebra k (F.carrier p))
      (hz : wordBoundary k (m → R) (z.coeff.mapDomain F.columnWord) = 0) :
      ∃ y, (F.d k p).hom y = z := by
    obtain ⟨y, hy, hyz⟩ := isWordExactAt_iff.1 h _ (hmem z) hz
    have hrange : (y.support : Set (List (m → R))) ⊆ Set.range (F.columnWord (p := p + 1)) := by
      intro l hl
      obtain ⟨hlS, hlp⟩ := (Finsupp.mem_supported k y).1 hy hl
      have hl' : List.ofFn (Matrix.of fun i (j : Fin (p + 1)) ↦ l.get (j.cast hlp.symm) i).col =
          l :=
        List.ext_getElem (by rw [List.length_ofFn, hlp]) fun j _ _ ↦ by
          rw [List.getElem_ofFn]
          ext i
          simp
      exact ⟨⟨_, (hS _).1 (hl'.symm ▸ hlS)⟩, hl'⟩
    refine ⟨.ofCoeff (y.comapDomain F.columnWord (F.columnWord_injective _).injOn), ?_⟩
    refine MonoidAlgebra.coeff_injective
      (Finsupp.mapDomain_injective (F.columnWord_injective p) ?_)
    rw [mapDomain_columnWord_d, MonoidAlgebra.coeff_ofCoeff,
      Finsupp.mapDomain_comapDomain _ (F.columnWord_injective _) y hrange, hyz]
  cases p with
  | zero =>
    refine F.chainComplex_exactAt_zero_of_surjective k fun z ↦ key z ?_
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, map_add, hx, hy,
        add_zero]
    | single A r => simp [columnWord]
  | succ p =>
    refine F.chainComplex_exactAt_succ k fun z hz ↦ key z ?_
    rw [← mapDomain_columnWord_d, hz, MonoidAlgebra.coeff_zero, Finsupp.mapDomain_zero]

/-- **Coning off cycles.** If every finite set of members with `p` columns has a column `v` which
prepends to each of them as a member, then the augmented chain complex is exact in degree `p`:
a cycle `z` is the boundary of its cone `(v, z)`, by `d (v, A) + (v, d A) = A`. This is how
acyclicity is proved when vectors in general position exist, for instance over an infinite field
or a semilocal ring with infinite residue fields. -/
theorem chainComplex_exactAt_of_exists_vecCons_mem {p : ℕ}
    (h : ∀ s : Finset (F.carrier p), ∃ v : m → R,
      ∀ A ∈ s, (of fun r ↦ vecCons (v r) ((A : Matrix m (Fin p) R) r)) ∈ F.carrier (p + 1)) :
    (F.chainComplex k).ExactAt p := by
  -- the set of the words of columns of the members
  let S : Set (List (m → R)) := {l | ∃ q, ∃ A : F.carrier q, F.columnWord A = l}
  have hS {q : ℕ} (A : Matrix m (Fin q) R) : List.ofFn A.col ∈ S ↔ A ∈ F.carrier q := by
    refine ⟨fun ⟨q', A', hA'⟩ ↦ ?_, fun hA ↦ ⟨q, ⟨A, hA⟩, rfl⟩⟩
    obtain rfl : q' = q := by simpa using congrArg List.length hA'
    exact Matrix.col_injective (List.ofFn_injective hA') ▸ A'.property
  refine F.chainComplex_exactAt_of_isWordExactAt k hS (.of_exists_cons_mem fun s hs ↦ ?_)
  obtain ⟨v, hv⟩ := h (s.preimage F.columnWord (F.columnWord_injective p).injOn)
  refine ⟨v, fun l hl ↦ ?_⟩
  obtain ⟨⟨q, A, rfl⟩, hq⟩ := hs l hl
  obtain rfl : q = p := by simpa using hq
  have hcons : (of fun r ↦ vecCons (v r) ((A : Matrix m (Fin q) R) r)).col =
      Fin.cons v (A : Matrix m (Fin q) R).col := by
    ext j r
    cases j using Fin.cases <;> simp
  have := (hS _).2 (hv A (Finset.mem_preimage.2 hl))
  rwa [hcons, List.ofFn_cons] at this

end ColumnSystem

/-! ### Unimodular frames -/

section Frames

variable (R m) in
/-- The unimodular frames of `Rᵐ`, with `GL m R` acting by left multiplication. -/
def frameSystem : ColumnSystem (MonoidHom.id (GL m R)) where
  carrier p := unimodularFrames R m (Fin p)
  submatrix_succAbove_mem _ hA := submatrix_mem_unimodularFrames hA Fin.succAbove_right_injective
  mul_mem g _ hA := mul_mem_unimodularFrames g hA

@[simp]
theorem frameSystem_carrier (p : ℕ) :
    (frameSystem R m).carrier p = unimodularFrames R m (Fin p) :=
  (rfl)

variable (R m) in
/-- The empty matrix is a frame. -/
theorem zero_mem_frameSystem_carrier_zero : 0 ∈ (frameSystem R m).carrier 0 := by
  rw [frameSystem_carrier]
  exact mem_unimodularFrames_iff.2 ⟨0, Subsingleton.elim _ _⟩

/-- A homomorphism of commutative rings sends unimodular frames to unimodular frames. -/
theorem _root_.RingHom.mapsTo_frameSystem {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (frameSystem R m).MapsTo (frameSystem S m) f (GeneralLinearGroup.map f) where
  map_mem _ _ hA := by
    rw [frameSystem_carrier] at hA ⊢
    exact f.map_mem_unimodularFrames hA
  coe_apply_eq_map _ := by ext; simp

/-- Over a ring satisfying the rank condition, for instance a nontrivial commutative ring, the
augmented complex of frames of `Rᵐ` vanishes in the degrees above the rank `card m`, there being no
frames with more than `card m` columns. -/
theorem isZero_frameSystem_chainComplex_X_of_card_lt (k : Type w) [Ring k] [RankCondition R] {p : ℕ}
    (h : Fintype.card m < p) : IsZero (((frameSystem R m).chainComplex k).X p) := by
  have : IsEmpty ((frameSystem R m).carrier p) := by
    rw [frameSystem_carrier]
    exact isEmpty_unimodularFrames_of_card_lt (by simpa using h)
  exact Rep.isZero_ofMulAction_of_isEmpty.of_iso ((frameSystem R m).chainComplexXIso k p)

/-- The stabiliser of a frame in `GL m S` is that of its underlying matrix, on which `GL m S`
acts by left multiplication. -/
theorem stabilizer_frameSystem {S : Type*} [CommRing S] {p : ℕ}
    (A : (frameSystem S m).carrier p) :
    MulAction.stabilizer (GL m S) A = MulAction.stabilizer (GL m S) (A : Matrix m (Fin p) S) := by
  ext g
  simp [MulAction.mem_stabilizer_iff, Subtype.ext_iff]

/-- The **standard frame** `(e₁, …, e_p)` of `Sⁿ`, `p ≤ n`: the first `p` columns of the identity
matrix, as a frame of the complex of unimodular frames. -/
def standardUnimodularFrame (S : Type*) [CommRing S] {p n : ℕ} (h : p ≤ n) :
    (frameSystem S (Fin n)).carrier p :=
  ⟨(1 : Matrix (Fin n) (Fin n) S).submatrix id (Fin.castLE h), by
    simpa using submatrix_one_mem_unimodularFrames (R := S) (Fin.castLE_injective h)⟩

@[simp]
theorem coe_standardUnimodularFrame (S : Type*) [CommRing S] {p n : ℕ} (h : p ≤ n) :
    (standardUnimodularFrame S h : Matrix (Fin n) (Fin p) S) =
      (1 : Matrix (Fin n) (Fin n) S).submatrix id (Fin.castLE h) :=
  (rfl)

/-- The stabiliser in `GL_n(S)` of the standard frame `(e₁, …, e_p)` is isomorphic to the affine
group `A_{n-p,p}(S)` of the block matrices `(g 0; u 1)`, by reindexing along
`Fin n ≃ Fin (n - p) ⊕ Fin p`. -/
def stabilizerStandardUnimodularFrameEquivAffineGroup (S : Type*) [CommRing S] {p n : ℕ}
    (h : p ≤ n) :
    MulAction.stabilizer (GL (Fin n) S) (standardUnimodularFrame S h) ≃*
      affineGroup S (Fin (n - p)) (Fin p) :=
  (MulEquiv.subgroupCongr (stabilizer_frameSystem _)).trans
    (stabilizerCastLEEquivAffineGroup S h)

@[simp]
theorem coe_stabilizerStandardUnimodularFrameEquivAffineGroup_apply (S : Type*) [CommRing S]
    {p n : ℕ} (h : p ≤ n)
    (g : MulAction.stabilizer (GL (Fin n) S) (standardUnimodularFrame S h)) :
    (stabilizerStandardUnimodularFrameEquivAffineGroup S h g : GL (Fin (n - p) ⊕ Fin p) S) =
      (finSubSumEquiv h).reindexGL S g :=
  coe_stabilizerCastLEEquivAffineGroup_apply h _

@[simp]
theorem coe_stabilizerStandardUnimodularFrameEquivAffineGroup_symm_apply (S : Type*)
    [CommRing S] {p n : ℕ} (h : p ≤ n) (M : affineGroup S (Fin (n - p)) (Fin p)) :
    ((stabilizerStandardUnimodularFrameEquivAffineGroup S h).symm M : GL (Fin n) S) =
      (finSubSumEquiv h).symm.reindexGL S M :=
  coe_stabilizerCastLEEquivAffineGroup_symm_apply h M

/-- Under the identification of the stabiliser of the standard frame `(e₁, …, e_p)` with the affine
group, the block matrix `(g 0; 0 1)` corresponds to `diag(1, g)`: the extension of `g` by the
identity along the embedding `i ↦ p + i` of `Fin (n - p)` in `Fin n`. -/
theorem coe_stabilizerStandardUnimodularFrameEquivAffineGroup_symm_affineInclusion
    {S : Type*} [CommRing S] {p n : ℕ} (h : p ≤ n) (g : GL (Fin (n - p)) S) :
    ((stabilizerStandardUnimodularFrameEquivAffineGroup S h).symm (affineInclusion S _ _ g) :
        GL (Fin n) S) =
      (Function.Embedding.inl.trans (finSubSumEquiv h).symm.toEmbedding).extendGL S g := by
  rw [coe_stabilizerStandardUnimodularFrameEquivAffineGroup_symm_apply,
    affineInclusion_eq_fromBlocksGL, Function.Embedding.extendGL_trans,
    Function.Embedding.extendGL_toEmbedding, MonoidHom.comp_apply,
    Function.Embedding.extendGL_inl_apply, MulEquiv.coe_toMonoidHom]

/-- **The faces of the standard frame are translates of a standard frame.** The `i`-th face of
`(e₁, …, e_(p+1))` is the translate of `(e₁, …, e_p)` by the matrix of the cyclic permutation
`i ↦ i + 1 ↦ ⋯ ↦ p ↦ i` of the indices, which fixes every index after the first `p + 1`. -/
theorem face_standardUnimodularFrame (S : Type*) [CommRing S] {p n : ℕ} (h : p + 1 ≤ n)
    (i : Fin (p + 1)) :
    (frameSystem S (Fin n)).face i (standardUnimodularFrame S h) =
      permutationGL (k := S) (Fin.cycleIcc (i.castLE h) ⟨p, h⟩) •
        standardUnimodularFrame S (Nat.le_of_succ_le h) := by
  ext a j
  have hσ : Fin.cycleIcc (i.castLE h) ⟨p, h⟩ (j.castLE (Nat.le_of_succ_le h)) =
      (i.succAbove j).castLE h := by
    rcases lt_or_ge j.castSucc i with hij | hij
    · rw [Fin.succAbove_of_castSucc_lt _ _ hij,
        Fin.cycleIcc_of_lt (by simpa [Fin.lt_def] using hij)]
      rfl
    · have : NeZero n := ⟨by omega⟩
      rw [Fin.succAbove_of_le_castSucc _ _ hij, Fin.cycleIcc_of_ge_of_lt
        (by simpa [Fin.le_def] using hij) (by simp [Fin.lt_def])]
      ext
      simpa using Fin.val_add_one_of_lt' (i := j.castLE (Nat.le_of_succ_le h)) (by simp; omega)
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.one_apply, ← hσ,
    Equiv.symm_apply_eq, Equiv.Perm.inv_def]

variable (R m) in
/-- The unimodular frames of `Rᵐ ⊕ R` whose vectors lie in the affine hyperplane `Rᵐ + e_*`, the
last coordinate of each being `1`, with `g : GL m R` acting through `diag(g, 1)`. -/
def affineFrameSystem : ColumnSystem (fromBlocksGL.comp (MonoidHom.inl (GL m R) (GL Unit R))) where
  carrier p := {A | A ∈ unimodularFrames R (m ⊕ Unit) (Fin p) ∧ ∀ j, A (.inr ()) j = 1}
  submatrix_succAbove_mem _ hA :=
    ⟨submatrix_mem_unimodularFrames hA.1 Fin.succAbove_right_injective, fun _ => hA.2 _⟩
  mul_mem g A hA := ⟨mul_mem_unimodularFrames _ hA.1, fun j => by
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hA.2 j⟩

@[simp]
theorem mem_affineFrameSystem_carrier_iff {p : ℕ} {A : Matrix (m ⊕ Unit) (Fin p) R} :
    A ∈ (affineFrameSystem R m).carrier p ↔
      A ∈ unimodularFrames R (m ⊕ Unit) (Fin p) ∧ ∀ j, A (.inr ()) j = 1 :=
  Iff.rfl

/-- Subtracting the first vertex from the remaining vertices of an affine frame
gives a linear frame on the free coordinates. -/
theorem sub_first_mem_unimodularFrames {p : ℕ} {A : Matrix (m ⊕ Unit) (Fin (p + 1)) R}
    (hA : A ∈ (affineFrameSystem R m).carrier (p + 1)) :
    (of fun i j ↦ A (.inl i) (Fin.succ j) - A (.inl i) 0) ∈
      unimodularFrames R m (Fin p) := by
  obtain ⟨⟨B, hB⟩, hlast⟩ := mem_affineFrameSystem_carrier_iff.mp hA
  refine ⟨B.submatrix Fin.succ Sum.inl, Matrix.ext fun i j ↦ ?_⟩
  have h (c : Fin (p + 1)) := congrFun₂ hB i.succ c
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique, hlast, mul_one] at h
  simpa [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply] using
    congrArg₂ (· - ·) (h j.succ) (h 0)

/-! ### Exactness in low degrees -/

omit [DecidableEq m] in
/-- A vector `v` with `b ⬝ᵥ v = 1` for some functional `b` is a unimodular `1`-frame. -/
theorem transpose_of_cons_mem_unimodularFrames {v : m → R} (b : m → R)
    (hb : b ⬝ᵥ v = 1) : (of ![v])ᵀ ∈ unimodularFrames R m (Fin 1) :=
  ⟨of ![b], by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa only [Matrix.mul_apply, one_apply_eq, transpose_apply, of_apply, cons_val_zero,
      dotProduct] using hb⟩

omit [DecidableEq m] in
/-- A vector `v` is a unimodular `1`-frame exactly when `b ⬝ᵥ v = 1` for some functional `b`. -/
theorem transpose_of_cons_mem_unimodularFrames_iff {v : m → R} :
    (of ![v])ᵀ ∈ unimodularFrames R m (Fin 1) ↔ ∃ b : m → R, b ⬝ᵥ v = 1 := by
  refine ⟨fun ⟨B, hB⟩ => ⟨fun r => B 0 r, ?_⟩,
    fun ⟨b, hb⟩ => transpose_of_cons_mem_unimodularFrames b hb⟩
  have h := congrFun (congrFun hB 0) 0
  simpa only [Matrix.mul_apply, one_apply_eq, transpose_apply, of_apply, cons_val_zero,
    dotProduct] using h

omit [DecidableEq m] in
/-- Two vectors `v, w` with a dual pair of functionals `r₁, r₂` form a unimodular `2`-frame. -/
theorem transpose_of_cons_cons_mem_unimodularFrames {v w : m → R} (r₁ r₂ : m → R)
    (h₁₁ : r₁ ⬝ᵥ v = 1) (h₁₂ : r₁ ⬝ᵥ w = 0) (h₂₁ : r₂ ⬝ᵥ v = 0) (h₂₂ : r₂ ⬝ᵥ w = 1) :
    (of ![v, w])ᵀ ∈ unimodularFrames R m (Fin 2) :=
  ⟨of ![r₁, r₂], by
    rw [one_fin_two]
    ext i j
    simp only [dotProduct] at h₁₁ h₁₂ h₂₁ h₂₂
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, transpose_apply, of_apply, Fin.zero_eta, Fin.mk_one,
        cons_val_zero, cons_val_one, cons_val', empty_val', cons_val_fin_one]
    exacts [h₁₁, h₁₂, h₂₁, h₂₂]⟩

/-- Two columns `v` and `w` are adjacent in a column system containing the matrix with columns
`v, w`. -/
theorem ColumnSystem.adjacent_of_mem {φ : G →* GL m R} (F : ColumnSystem φ)
    {v w : m → R} (hv : (of ![v])ᵀ ∈ F.carrier 1) (hw : (of ![w])ᵀ ∈ F.carrier 1)
    (h : (of ![v, w])ᵀ ∈ F.carrier 2) : F.Adjacent ⟨_, hv⟩ ⟨_, hw⟩ :=
  F.adjacent_iff.mpr ⟨⟨_, h⟩, Subtype.ext <| by ext r c; fin_cases c; simp,
    Subtype.ext <| by ext r c; fin_cases c; simp⟩

variable (k : Type w) [Ring k]

/-- The complex of unimodular frames of `Rᵐ` is exact in degree `0`, the frame complex being
nonempty, as soon as `m` is nonempty. -/
theorem frameSystem_chainComplex_exactAt_zero [Nonempty m] :
    ((frameSystem R m).chainComplex k).ExactAt 0 :=
  (frameSystem R m).chainComplex_exactAt_zero k
    ⟨_, submatrix_one_mem_unimodularFrames (f := fun _ : Fin 1 => Classical.arbitrary m)
      (Function.injective_of_subsingleton _)⟩

/-- The complex of unimodular frames in the affine hyperplane `Rᵐ + e_*` is exact in degree `0`:
`e_*` is such a frame. -/
theorem affineFrameSystem_chainComplex_exactAt_zero :
    ((affineFrameSystem R m).chainComplex k).ExactAt 0 :=
  (affineFrameSystem R m).chainComplex_exactAt_zero k
    ⟨_, submatrix_one_mem_unimodularFrames (f := fun _ : Fin 1 => (.inr () : m ⊕ Unit))
      (Function.injective_of_subsingleton _), fun _ => by rw [submatrix_apply, id, one_apply_eq]⟩

/-- The complex of unimodular frames in the affine hyperplane `Rᵐ + e_*` is exact in degree `1`,
its `1`-skeleton being connected, as soon as `m` has at least two elements. No stable range
condition is needed. -/
theorem affineFrameSystem_chainComplex_exactAt_one (hm : 1 < Fintype.card m) :
    ((affineFrameSystem R m).chainComplex k).ExactAt 1 := by
  obtain ⟨i₀, i₁, hi⟩ := Fintype.exists_pair_of_one_lt_card hm
  let F := affineFrameSystem R m
  -- the vectors `(u, 1)` with `u ∈ Rᵐ` are the vertices
  have hvert : ∀ u : m → R, (of ![Sum.elim u 1])ᵀ ∈ F.carrier 1 := fun u =>
    ⟨transpose_of_cons_mem_unimodularFrames (Pi.single (.inr ()) 1) (by simp),
      fun j => by fin_cases j; simp⟩
  have hedge : ∀ u u' : m → R,
      (of ![Sum.elim u 1, Sum.elim u' 1])ᵀ ∈ unimodularFrames R _ (Fin 2) →
        F.Adjacent ⟨_, hvert u⟩ ⟨_, hvert u'⟩ := fun u u' h =>
    F.adjacent_of_mem _ _ ⟨h, fun j => by fin_cases j <;> simp⟩
  refine F.chainComplex_exactAt_one k ⟨_, hvert 0⟩ fun ⟨A, hA⟩ => ?_
  set u : m → R := fun r => A (.inl r) 0
  have hA' : A = (of ![Sum.elim u 1])ᵀ := by
    rw [Matrix.eq_transpose_of_fin_one A]
    congr 3
    ext (r | r)
    · rfl
    · simpa using hA.2 0
  rw [show (⟨A, hA⟩ : F.carrier 1) = ⟨_, hvert u⟩ from Subtype.ext hA']
  -- the intermediate vertex `(a, 1)`, with `a i₀ = 1` and `a i₁ = u i₁ - 1`
  set a : m → R := u + Pi.single i₀ (1 - u i₀) - Pi.single i₁ 1
  have ha₀ : a i₀ = 1 := by simp [a, hi]
  have ha₁ : a i₁ = u i₁ - 1 := by simp [a, Ne.symm hi]
  refine .trans _ ⟨_, hvert a⟩ _ (.rel _ _ (hedge 0 a ?_)) (.rel _ _ (hedge a u ?_))
  · exact transpose_of_cons_cons_mem_unimodularFrames
      (Pi.single (.inr ()) 1 - Pi.single (.inl i₀) 1) (Pi.single (.inl i₀) 1)
      (by simp) (by simp [ha₀]) (by simp) (by simp [ha₀])
  · exact transpose_of_cons_cons_mem_unimodularFrames
      (u i₁ • Pi.single (.inr ()) 1 - Pi.single (.inl i₁) 1)
      (Pi.single (.inl i₁) 1 - (u i₁ - 1) • Pi.single (.inr ()) 1)
      (by simp [ha₁]) (by simp) (by simp [ha₁]) (by simp)

end Frames

end TauCeti
