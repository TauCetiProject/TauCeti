/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FixedSubgroup
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Invertible matrices over subalgebras

An invertible matrix over a commutative algebra comes from a subalgebra exactly when its entries
and those of its inverse lie in that subalgebra, or equivalently when its entries and the inverse
of its determinant do. This distinguishes invertibility over the
subalgebra from invertibility over the ambient algebra. Such a matrix carries the vectors with
entries in the subalgebra onto themselves, and membership in the image of a subgroup cut out by a
condition on the entries is again a condition on the entries.

For the equalizer of an algebra endomorphism with the identity, the inverse-entry condition follows
from the entry condition: an entrywise map is a group homomorphism, so it fixes the inverse of every
matrix it fixes. Thus the general linear group over that equalizer maps onto the fixed subgroup of
the endomorphism. These characteristic-free statements apply in particular to Frobenius
endomorphisms of algebras over finite fields, including the zero ring.

## Main results

* `Matrix.GeneralLinearGroup.mem_range_map_val_iff`: descent to a subalgebra is equivalent to
  membership of the entries of the matrix and its inverse.
* `Matrix.GeneralLinearGroup.mem_range_map_val_iff_inv_det_mem`: descent to a subalgebra is
  also equivalent to membership of the entries of the matrix and of the inverse of its
  determinant.
* `Matrix.GeneralLinearGroup.exists_fg_le_range_map_val`: a finitely generated group of
  invertible matrices comes from a finitely generated subalgebra.
* `Matrix.GeneralLinearGroup.units_toSubmonoid_bot_matrix`: for `R → A` injective, the units of
  `M_n(R)` inside `GL_n(A)` are the image of `GL_n(R)`.
* `Matrix.GeneralLinearGroup.coe_map_val_mem_matrix`: the image of a matrix over the subalgebra
  has its entries in the subalgebra.
* `IsIdempotentElem.cutGL_mem_range_map_val`: cutting along an idempotent of the subalgebra
  preserves the matrices coming from it.
* `Matrix.GeneralLinearGroup.forall_mulVec_mem_iff`: a matrix coming from the subalgebra carries a
  vector to a vector with entries in the subalgebra exactly when the vector has entries in it.
* `Matrix.GeneralLinearGroup.forall_inv_mulVec_mem_iff_of_eq_mul`: if `g = B k` with `k` coming
  from the subalgebra, a vector has coordinates in the subalgebra in `g` exactly when its
  coordinates in `B` lie in the subalgebra.
* `Matrix.GeneralLinearGroup.forall_mul_mem_iff`: multiplying a rectangular matrix on the right by
  a matrix coming from the subalgebra keeps its entries in the subalgebra, and only then.
* `Matrix.GeneralLinearGroup.forall_map_subtype_mulVec_mem_iff`: the same for a subring.
* `Matrix.GeneralLinearGroup.mem_map_map_val_iff`: entrywise membership in the image of a subgroup
  of the general linear group over the subalgebra.
* `Matrix.GeneralLinearGroup.map_eq_self_iff_mem_equalizer`: a matrix is fixed by an entrywise
  algebra endomorphism exactly when its entries lie in its equalizer with the identity. The base
  may be a commutative semiring.
* `Matrix.GeneralLinearGroup.range_map_val_equalizer`: the image of the general linear group over
  the equalizer subalgebra is the fixed subgroup of the entrywise endomorphism. A commutative ring
  base ensures that subalgebras carry the ring structure used by the entrywise map.
* `RingHom.fixedSubgroup_map_eq_range_map`: the fixed subgroup of an entrywise
  ring endomorphism is the image of `GL n R` when `R` maps injectively onto its fixed elements.
* `TauCeti.fixedSubgroup_glMapMulAut_eq_range_map`: when the elements of `S` fixed by `σ : G` are
  exactly those of a subring `R`, the fixed subgroup of `glMapMulAut n S G σ` is the image of
  `GL n R`.
* `TauCeti.fixedSubgroupGlMapMulAutEquiv`: when the elements of `S` fixed by `σ : G` are exactly
  those of a subring `R`, the identification of `GL n R` with the fixed subgroup of
  `glMapMulAut n S G σ`.
-/

public section

open TauCeti

namespace Matrix.GeneralLinearGroup

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

section Subalgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Which invertible matrices come from a subalgebra**: those whose entries, and whose inverse's
entries, all lie in it. Over a subalgebra invertibility is a condition on the inverse rather than
a consequence of the determinant being a unit of the ambient algebra, so the second clause cannot
be dropped. -/
@[simp]
theorem mem_range_map_val_iff (S : Subalgebra R A) (g : Matrix.GeneralLinearGroup ι A) :
    (∃ h, Matrix.GeneralLinearGroup.map (n := ι) (S.val : ↥S →+* A) h = g) ↔
      (∀ i j, (g : Matrix ι ι A) i j ∈ S) ∧
        ∀ i j, ((g⁻¹ : Matrix.GeneralLinearGroup ι A) : Matrix ι ι A) i j ∈ S := by
  have hS (a : A) : a ∈ (S.val : ↥S →+* A).range ↔ a ∈ S :=
    ⟨fun ⟨b, hb⟩ ↦ hb ▸ b.property, fun h ↦ ⟨⟨a, h⟩, rfl⟩⟩
  simpa only [MonoidHom.mem_range, hS] using
    mem_range_map_iff_of_injective (n := ι) (f := (S.val : ↥S →+* A)) Subtype.val_injective (g := g)

/-- **Finitely generated groups of invertible matrices come from finitely generated subalgebras**:
the entries of the generators and of their inverses generate such a subalgebra. -/
theorem exists_fg_le_range_map_val {Λ : Subgroup (Matrix.GeneralLinearGroup ι A)} (hΛ : Λ.FG) :
    ∃ S : Subalgebra R A, S.FG ∧
      Λ ≤ (Matrix.GeneralLinearGroup.map (n := ι) (S.val : ↥S →+* A)).range := by
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff Λ).mp hΛ
  let t : Set A := ⋃ g ∈ s, Set.range (fun p : ι × ι ↦ (g : Matrix ι ι A) p.1 p.2) ∪
    Set.range fun p : ι × ι ↦ ((g⁻¹ : Matrix.GeneralLinearGroup ι A) : Matrix ι ι A) p.1 p.2
  have ht : t.Finite := hs.biUnion fun g _ ↦
    (Set.finite_range _).union (Set.finite_range _)
  refine ⟨Algebra.adjoin R t, ⟨ht.toFinset, by simp⟩, ?_⟩
  rw [Subgroup.closure_le]
  intro g hg
  refine (mem_range_map_val_iff _ g).mpr ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact Algebra.subset_adjoin (Set.mem_biUnion hg (.inl ⟨(i, j), rfl⟩))
  · exact Algebra.subset_adjoin (Set.mem_biUnion hg (.inr ⟨(i, j), rfl⟩))

/-- **Descent to a subalgebra through the determinant**: an invertible matrix comes from a
subalgebra exactly when its entries and the inverse of its determinant lie in it. The entries of
the inverse are those of the adjugate divided by the determinant, so this condition on one element
replaces the condition on the inverse's entries in
`Matrix.GeneralLinearGroup.mem_range_map_val_iff`. -/
theorem mem_range_map_val_iff_inv_det_mem (S : Subalgebra R A)
    (g : Matrix.GeneralLinearGroup ι A) :
    (∃ h, Matrix.GeneralLinearGroup.map (n := ι) (S.val : ↥S →+* A) h = g) ↔
      (∀ i j, (g : Matrix ι ι A) i j ∈ S) ∧
        (↑(Matrix.GeneralLinearGroup.det g)⁻¹ : A) ∈ S := by
  refine ⟨?_, fun ⟨hg, hdet⟩ ↦ ?_⟩
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j ↦ ?_, ?_⟩
    · rw [Matrix.GeneralLinearGroup.map_apply]
      exact ((h : Matrix ι ι S) i j).property
    · rw [Matrix.GeneralLinearGroup.map_det, ← map_inv]
      exact ((↑(Matrix.GeneralLinearGroup.det h)⁻¹ : S)).property
  · -- The matrix of entries read in `S` has determinant inverted by the given element of `S`.
    let G : Matrix ι ι S := Matrix.of fun i j ↦ ⟨_, hg i j⟩
    have hG : G.map S.val = (g : Matrix ι ι A) := rfl
    have hdetG : (G.det : A) = (g : Matrix ι ι A).det := by
      rw [← hG, ← Subalgebra.coe_val, AlgHom.map_det, AlgHom.mapMatrix_apply]
    have hunit : IsUnit G.det := IsUnit.of_mul_eq_one ⟨_, hdet⟩ (Subtype.ext (by
      rw [Subalgebra.coe_mul, hdetG, Subalgebra.coe_one,
        ← Matrix.GeneralLinearGroup.val_det_apply, Units.mul_inv]))
    refine ⟨Matrix.GeneralLinearGroup.mk'' G hunit, Units.ext ?_⟩
    rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.GeneralLinearGroup.val_mk'',
      RingHom.coe_coe, hG]

/-- **The units of `M_n(R)` in `GL_n(A)`**: when `R → A` is injective, the invertible matrices
over `A` lying with their inverses in the image of `M_n(R)` are the image of `GL_n(R)`. -/
theorem units_toSubmonoid_bot_matrix [FaithfulSMul R A] :
    ((⊥ : Subalgebra R A).matrix (n := ι)).toSubmonoid.units =
      (Matrix.GeneralLinearGroup.map (n := ι) (algebraMap R A)).range := by
  ext h
  rw [Submonoid.mem_units_iff,
    mem_range_map_iff_of_injective (FaithfulSMul.algebraMap_injective R A)]
  -- An entry lies in `⊥ : Subalgebra R A` exactly when it lies in the range of `algebraMap R A`.
  have key (x : Matrix ι ι A) :
      x ∈ (⊥ : Subalgebra R A).matrix ↔ ∀ i j, x i j ∈ (algebraMap R A).range :=
    ⟨fun hx i j ↦ RingHom.mem_range.2 (Algebra.mem_bot.1 (hx i j)),
      fun hx i j ↦ Algebra.mem_bot.2 (RingHom.mem_range.1 (hx i j))⟩
  exact and_congr (key _) (key _)

/-- The image in `GL_n(A)` of an invertible matrix over a subalgebra `S` has its entries in `S`. -/
theorem coe_map_val_mem_matrix {S : Subalgebra R A} (k : Matrix.GeneralLinearGroup ι S) :
    (Matrix.GeneralLinearGroup.map S.val.toRingHom k : Matrix ι ι A) ∈ S.matrix :=
  Subalgebra.mem_matrix.2 fun i j ↦ by
    rw [Matrix.GeneralLinearGroup.map_apply]
    exact ((k : Matrix ι ι S) i j).property

/-- **Cutting preserves matrices over a subalgebra.** For an idempotent `e ∈ S`, the cut along
`e` of an invertible matrix coming from the subalgebra `S` again comes from `S`: it is the image
of the cut along `e` viewed in `S`. -/
theorem _root_.IsIdempotentElem.cutGL_mem_range_map_val {S : Subalgebra R A} {e : A}
    (he : IsIdempotentElem e) (heS : e ∈ S) {g : Matrix.GeneralLinearGroup ι A}
    (hg : g ∈ (Matrix.GeneralLinearGroup.map (n := ι) (S.val : ↥S →+* A)).range) :
    he.cutGL g ∈ (Matrix.GeneralLinearGroup.map (n := ι) (S.val : ↥S →+* A)).range := by
  obtain ⟨k, rfl⟩ := hg
  have he' : IsIdempotentElem (⟨e, heS⟩ : S) := Subtype.ext he
  exact ⟨he'.cutGL k, map_cutGL _ he' k⟩

/-- **Matrices over a subalgebra preserve the vectors over it.** For `g` coming from the
subalgebra `S`, the vector `g v` has its entries in `S` exactly when `v` does, as the entries of
`g` and of `g⁻¹` lie in `S`. -/
theorem forall_mulVec_mem_iff {S : Subalgebra R A} {g : Matrix.GeneralLinearGroup ι A}
    (hg : g ∈ (Matrix.GeneralLinearGroup.map (n := ι) (S.val : ↥S →+* A)).range) {v : ι → A} :
    (∀ i, ((g : Matrix ι ι A) *ᵥ v) i ∈ S) ↔ ∀ i, v i ∈ S := by
  obtain ⟨hg, hg'⟩ := (MonoidHom.mem_range.trans (mem_range_map_val_iff S g)).1 hg
  refine ⟨fun h i ↦ ?_, fun h ↦ Matrix.mulVec_apply_mem hg h⟩
  have h' := Matrix.mulVec_apply_mem hg' h i
  rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec] at h'

/-- If `g = B k` with `k` coming from the subalgebra `S`, a vector has coordinates in `S` in `g`
exactly when its coordinates in `B` lie in `S`. -/
theorem forall_inv_mulVec_mem_iff_of_eq_mul {S : Subalgebra R A}
    {g k : Matrix.GeneralLinearGroup ι A} {B : Matrix ι ι A}
    (hk : k ∈ (Matrix.GeneralLinearGroup.map (n := ι) (S.val : ↥S →+* A)).range)
    (h : (g : Matrix ι ι A) = B * k) {v : ι → A} :
    (∀ i, ((↑g⁻¹ : Matrix ι ι A) *ᵥ v) i ∈ S) ↔ ∀ i, (B⁻¹ *ᵥ v) i ∈ S := by
  obtain rfl : B = ((g * k⁻¹ : Matrix.GeneralLinearGroup ι A) : Matrix ι ι A) := by
    rw [Units.val_mul, h, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_one]
  rw [← Matrix.coe_units_inv, _root_.mul_inv_rev, inv_inv, Units.val_mul, ← Matrix.mulVec_mulVec]
  exact (forall_mulVec_mem_iff hk).symm

/-- **Matrices over a subalgebra preserve the matrices over it, on the right.** For `g` coming from
the subalgebra `S` and a rectangular matrix `M`, the product `M g` has its entries in `S` exactly
when `M` does, as the entries of `g` and of `g⁻¹` lie in `S`. -/
theorem forall_mul_mem_iff {S : Subalgebra R A} {g : Matrix.GeneralLinearGroup ι A}
    (hg : g ∈ (Matrix.GeneralLinearGroup.map (n := ι) (S.val : ↥S →+* A)).range) {m : Type*}
    {M : Matrix m ι A} : (∀ i j, (M * (g : Matrix ι ι A)) i j ∈ S) ↔ ∀ i j, M i j ∈ S := by
  obtain ⟨hg, hg'⟩ := (MonoidHom.mem_range.trans (mem_range_map_val_iff S g)).1 hg
  refine ⟨fun h i j ↦ ?_, fun h ↦ Matrix.mul_apply_mem h hg⟩
  have h' := Matrix.mul_apply_mem h hg' i j
  rwa [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at h'

/-- **Entrywise membership in the image of a subgroup** `H` of the general linear group over a
subalgebra `S`, when membership in `H` is a condition `P` on the matrix entries: entries and
inverse entries in `S`, and `P` for the matrix of entries viewed in `S`. -/
theorem mem_map_map_val_iff {S : Subalgebra R A} {H : Subgroup (Matrix.GeneralLinearGroup ι S)}
    {P : Matrix ι ι S → Prop} (hH : ∀ h, h ∈ H ↔ P h) {g : Matrix.GeneralLinearGroup ι A} :
    g ∈ H.map (Matrix.GeneralLinearGroup.map (n := ι) (S.val : ↥S →+* A)) ↔
      ∃ (hg : ∀ i j, (g : Matrix ι ι A) i j ∈ S),
        (∀ i j, ((g⁻¹ : Matrix.GeneralLinearGroup ι A) : Matrix ι ι A) i j ∈ S) ∧
          P (Matrix.of fun i j ↦ ⟨_, hg i j⟩) := by
  -- Reading the entries of the image of `h ∈ GL_n(S)` back in `S` recovers `h`.
  have hof (h : Matrix.GeneralLinearGroup ι S)
      (hh : ∀ i j, (Matrix.GeneralLinearGroup.map (S.val : ↥S →+* A) h : Matrix ι ι A) i j ∈ S) :
      (Matrix.of fun i j ↦ (⟨_, hh i j⟩ : S)) = h :=
    Matrix.ext fun i j ↦ Subtype.ext (Matrix.GeneralLinearGroup.map_apply _ i j h)
  rw [Subgroup.mem_map]
  refine ⟨?_, fun ⟨hg, hg', h⟩ ↦ ?_⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
    · rw [Matrix.GeneralLinearGroup.map_apply]
      exact ((g : Matrix ι ι S) i j).property
    · rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]
      exact (((g⁻¹ : Matrix.GeneralLinearGroup ι S) : Matrix ι ι S) i j).property
    · rw [hof]
      exact (hH g).mp hg
  · obtain ⟨g, rfl⟩ := (mem_range_map_val_iff S g).2 ⟨hg, hg'⟩
    rw [hof] at h
    exact ⟨g, (hH g).mpr h, rfl⟩

end Subalgebra

section Subring

variable {A : Type*} [CommRing A]

/-- **Matrices over a subring preserve the vectors over it.** For `V ∈ GL_n(S)`, read in `A`, the
vector `V v` has its entries in `S` exactly when `v` does. -/
theorem forall_map_subtype_mulVec_mem_iff {S : Subring A} (V : Matrix.GeneralLinearGroup ι S)
    {v : ι → A} :
    (∀ i, ((Matrix.GeneralLinearGroup.map S.subtype V : Matrix ι ι A) *ᵥ v) i ∈ S) ↔
      ∀ i, v i ∈ S :=
  -- `subalgebraOfSubring S` is `S` with its `ℤ`-algebra structure: it has the same carrier, and
  -- its inclusion into `A` is `S.subtype`
  forall_mulVec_mem_iff (S := subalgebraOfSubring S) ⟨V, rfl⟩

end Subring

section FixedSubgroup

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **The invertible matrices fixed by an entrywise ring endomorphism.** If the elements of `S`
fixed by `φ` are exactly those in the image of an injective ring homomorphism `f : R →+* S`, then
the fixed subgroup of the entrywise action of `φ` on `GL_n(S)` is the image of `GL_n(R)`. -/
theorem _root_.RingHom.fixedSubgroup_map_eq_range_map (f : R →+* S)
    (hf : Function.Injective f) (φ : S →+* S)
    (h : Set.range f = Function.fixedPoints φ) :
    fixedSubgroup (Matrix.GeneralLinearGroup.map (n := ι) φ) =
      (Matrix.GeneralLinearGroup.map (n := ι) f).range := by
  have hentry (g : Matrix.GeneralLinearGroup ι S) (hg : Matrix.GeneralLinearGroup.map φ g = g)
      (i j : ι) : (g : Matrix ι ι S) i j ∈ f.range :=
    h.ge (by simpa [Function.IsFixedPt] using congr($hg i j))
  ext g
  rw [mem_fixedSubgroup, mem_range_map_iff_of_injective hf]
  refine ⟨fun hg ↦ ⟨hentry g hg, hentry g⁻¹ (by rw [map_inv, hg])⟩, fun hg ↦ ?_⟩
  ext i j
  simpa [Function.IsFixedPt] using h.le (hg.1 i j)

end FixedSubgroup

section Equalizer

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- An invertible matrix is fixed by an entrywise algebra endomorphism exactly when every one of
its entries lies in the equalizer of that endomorphism with the identity. -/
@[simp]
theorem map_eq_self_iff_mem_equalizer (φ : A →ₐ[R] A) (g : Matrix.GeneralLinearGroup ι A) :
    Matrix.GeneralLinearGroup.map (n := ι) (φ : A →+* A) g = g ↔
      ∀ i j, (g : Matrix ι ι A) i j ∈ AlgHom.equalizer φ (AlgHom.id R A) := by
  simp only [ext_iff, Matrix.GeneralLinearGroup.map_apply, AlgHom.mem_equalizer,
    AlgHom.coe_toRingHom, AlgHom.id_apply]

end Equalizer

section Subalgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **The invertible matrices fixed by an entrywise algebra endomorphism are exactly the ones
coming from its equalizer subalgebra.** The entries of a fixed matrix are fixed, and so are those
of its inverse because the entrywise map is a group homomorphism, so a fixed matrix descends.

No characteristic hypothesis is used, so this also covers the `q`-power endomorphism of an
arbitrary algebra over a finite field, where `iterateFrobenius` is unavailable because the zero
ring has no exponential characteristic `p`. -/
theorem range_map_val_equalizer (φ : A →ₐ[R] A) :
    (Matrix.GeneralLinearGroup.map (n := ι)
        ((AlgHom.equalizer φ (AlgHom.id R A)).val :
          ↥(AlgHom.equalizer φ (AlgHom.id R A)) →+* A)).range =
      fixedSubgroup (Matrix.GeneralLinearGroup.map (n := ι) (φ : A →+* A)) :=
  (RingHom.fixedSubgroup_map_eq_range_map _ Subtype.val_injective _ (Set.ext fun x ↦ by
    simp [Function.IsFixedPt])).symm

end Subalgebra

end Matrix.GeneralLinearGroup

namespace TauCeti

open Matrix

variable {n G : Type*} [Fintype n] [DecidableEq n] [Group G]

/-- When the elements of `S` fixed by `σ : G` are exactly those coming from a subring `R`, the fixed
subgroup of `glMapMulAut n S G σ` is the range of scalar extension `GL n R → GL n S`. -/
theorem fixedSubgroup_glMapMulAut_eq_range_map {R S : Type*} [CommRing R] [CommRing S]
    [MulSemiringAction G S] [Algebra R S] [FaithfulSMul R S] {σ : G}
    (hσ : Set.range (algebraMap R S) = Function.fixedPoints (σ • ·)) :
    fixedSubgroup (glMapMulAut n S G σ).toMonoidHom =
      (GeneralLinearGroup.map (n := n) (algebraMap R S)).range := by
  rw [MulEquiv.toMonoidHom_eq_coe, toMonoidHom_glMapMulAut]
  exact RingHom.fixedSubgroup_map_eq_range_map _
    (FaithfulSMul.algebraMap_injective R S) _ hσ

/-- When the elements of `S` fixed by `σ : G` are exactly those coming from a subring `R`, the map
`GL n R → GL n S` identifies `GL n R` with the fixed subgroup of `glMapMulAut n S G σ`. -/
noncomputable def fixedSubgroupGlMapMulAutEquiv {R S : Type*} [CommRing R] [CommRing S]
    [MulSemiringAction G S] [Algebra R S] [FaithfulSMul R S] {σ : G}
    (hσ : Set.range (algebraMap R S) = Function.fixedPoints (σ • ·)) :
    GL n R ≃* fixedSubgroup (glMapMulAut n S G σ : GL n S →* GL n S) :=
  (MonoidHom.ofInjective
      (GeneralLinearGroup.map_injective (FaithfulSMul.algebraMap_injective R S))).trans
    (MulEquiv.subgroupCongr (fixedSubgroup_glMapMulAut_eq_range_map hσ).symm)

/-- Evaluation of `fixedSubgroupGlMapMulAutEquiv` on `g : GL n R`. -/
@[simp]
theorem coe_fixedSubgroupGlMapMulAutEquiv_apply {R S : Type*} [CommRing R] [CommRing S]
    [MulSemiringAction G S] [Algebra R S] [FaithfulSMul R S] {σ : G}
    (hσ : Set.range (algebraMap R S) = Function.fixedPoints (σ • ·)) (g : GL n R) :
    ((fixedSubgroupGlMapMulAutEquiv (n := n) hσ g : GL n S)) = g.map (algebraMap R S) := by
  rw [fixedSubgroupGlMapMulAutEquiv, MulEquiv.trans_apply]
  exact (MulEquiv.subgroupCongr_apply _ _).trans (MonoidHom.ofInjective_apply _)

end TauCeti
