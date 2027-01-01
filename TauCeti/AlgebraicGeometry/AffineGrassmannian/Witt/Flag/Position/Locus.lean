/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Flag.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Flag.Position.Set
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Admissible
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.PerfectClosure

/-!
# Admissible loci in the Witt vector affine flag variety

Let `k` be a commutative ring, `p` a prime, and `F` a functor on perfect `k`-algebras of
characteristic `p` with two natural maps `α` and `β` to tuples of Witt vector lattices. For a set
`A` of elements of the Iwahori–Weyl group of `GL_n`, this file defines the subfunctor of `F` of the
points `x` such that `α x` and `β x` are flags with relative position in `A` at every perfect field
point. If `F` is the affine flag variety, `α` is the constant map to the standard chain, and `β` is
the inclusion, then the points of this locus over a perfect field are those of the union of the
Schubert strata labelled by `A`. Over a ring, the label in `A` may depend on the field point, so the
locus can be larger than the pointwise union of the strata as subfunctors. Its points are those at
which the strata labelled by `A` cover the spectrum of the ring.

If `A` contains every element below one of its members in the Bruhat order, and `α` takes values in
the affine flag variety, then the locus is closed in `F`. This applies to the `μ`-admissible set of
Kottwitz and Rapoport, which consists of the elements below the translation by some Weyl conjugate
of the cocharacter `μ`. The resulting closed locus is the admissible locus. Such
loci occur as the special fibres of local models.

The condition on `A` is needed. The stratum of a simple reflection alone is a projective line
without a point, which is not closed.

## Main definitions

* `TauCeti.AffineGrassmannian.wittChainPositionInLocus`: the locus where `α` and `β` are flags with
  relative position in `A`.
* `TauCeti.AffineGrassmannian.wittAdmissibleLocus`: the admissible locus of a cocharacter `μ`.

## Main results

* `TauCeti.AffineGrassmannian.mem_wittChainPositionInLocus_iff_of_isField`: over a perfect field,
  the locus is the union of the loci `wittChainPositionLocus w α β` for `w ∈ A`.
* `TauCeti.AffineGrassmannian.mem_wittChainPositionInLocus_iff_wittChainPositionSet_eq_univ`: over
  a ring `S` of characteristic `p`, the points of the locus are those where the set of primes
  `wittChainPositionSet` is all of `Spec S`.
* `TauCeti.AffineGrassmannian.mem_wittChainPositionInLocus_empty`: the locus for the empty set of
  labels is empty.
* `TauCeti.AffineGrassmannian.isFieldwiseEmbedding_wittChainPositionInLocus_ι`: whether a point over
  a perfect field lies in the locus can be tested over an extension field.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittChainPositionInLocus_iff` and
  `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittAdmissibleLocus_iff`: for a lower set `A`,
  and in particular for the admissible set, the locus is closed.
* `TauCeti.AffineGrassmannian.mem_wittAdmissibleLocus` and
  `TauCeti.AffineGrassmannian.mem_wittAdmissibleLocus_iff_of_isField`: the points of the admissible
  locus over a ring and over a perfect field.
* `TauCeti.AffineGrassmannian.wittAdmissibleLocus_comp_perm`: the admissible locus depends only on
  the conjugacy class of `μ`.
* `TauCeti.AffineGrassmannian.wittAdmissibleLocus_eq_wittChainPositionLocus` and
  `TauCeti.AffineGrassmannian.mem_wittAdmissibleLocus_zero`: the admissible locus of a central
  cocharacter is a single stratum, and for `μ = 0` it is the locus where `α` and `β` agree and are
  flags.

## References

* J. Anschütz, I. Gleason, J. Lourenço and T. Richarz, *On the p-adic theory of local models*,
  Definitions 3.6 and 3.11.
* R. Kottwitz and M. Rapoport, *Minuscule alcoves for `GLₙ` and `GSp₂ₙ`*, Manuscripta Math. 102
  (2000).
* P. van Hoften, *Mod p points on Shimura varieties of parahoric level*, §2.2.
-/

public section

open CategoryTheory Equiv TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.AffineGrassmannian

open GeneralLinear ProjectiveLattice
open scoped Pointwise

universe w u v

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n : ℕ}
  {F G : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory ⥤ Type w}
  {S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

local notation "𝕎" => WittVector p

section Locus

variable {A B : Set (PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n))}
  {α β : F ⟶ FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k}

/-- The relative position at a field point of `T` of the image of a point `x` over `S`. -/
private theorem hasWittChainPositionIn_map_iff
    {S T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory} (f : S ⟶ T) (x : F.obj S)
    {K : Type w} [Field K] [PerfectRing K p] (φ : T.obj →+* K) :
    HasWittChainPositionIn (S := T.obj) A (α.app T (F.map f x)) (β.app T (F.map f x)) φ ↔
      HasWittChainPositionIn (S := S.obj) A (α.app S x) (β.app S x)
        (φ.comp (f.hom.hom : S.obj →+* T.obj)) := by
  have h (γ : F ⟶ FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k) :
      γ.app T (F.map f x) = fun i ↦ (γ.app S x i).awayNatCastBaseChange
        (WittVector.map (f.hom.hom : S.obj →+* T.obj)) := funext fun i ↦ by
    rw [NatTrans.naturality_apply, FunctorToTypes.pi_map_apply,
      perfectAlgebraWittLatticeFunctor_map_apply]
  rw [h, h]
  exact hasWittChainPositionIn_awayNatCastBaseChange_iff (S := S.obj) (T := T.obj) _ _

variable (A α β) in
/-- Let `α` and `β` be natural maps from a functor `F` to tuples of lattices. This is the subfunctor
of `F` of the points `x` such that, at every perfect field point, `α x` and `β x` are flags whose
relative position lies in the subset `A` of the Iwahori–Weyl group. -/
noncomputable def wittChainPositionInLocus : Subfunctor F where
  obj S := {x | ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
    HasWittChainPositionIn (S := S.obj) A (α.app S x) (β.app S x) φ}
  map f _ hx _ _ _ _ _ := (hasWittChainPositionIn_map_iff f _ _).2 (hx _)

/-- Unfolds `TauCeti.AffineGrassmannian.wittChainPositionInLocus`. -/
@[simp↓]
theorem mem_wittChainPositionInLocus {x : F.obj S} :
    x ∈ (wittChainPositionInLocus A α β).obj S ↔
      ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
        HasWittChainPositionIn (S := S.obj) A (α.app S x) (β.app S x) φ :=
  Iff.rfl

/-- Over a perfect field, a point `x` lies in the locus exactly when `α x` and `β x` are in relative
position `w` for some `w ∈ A`. -/
theorem mem_wittChainPositionInLocus_iff_of_isField (hS : IsField S.obj) {x : F.obj S} :
    x ∈ (wittChainPositionInLocus A α β).obj S ↔
      ∃ w ∈ A, x ∈ (wittChainPositionLocus w α β).obj S := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, h⟩ ↦ mem_wittChainPositionInLocus.2 fun _ _ _ _ φ ↦
    hasWittChainPositionIn_iff.2 ⟨w, hw, mem_wittChainPositionLocus.1 h φ⟩⟩
  simp only [mem_wittChainPositionLocus_iff_of_isField hS]
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hS
  obtain ⟨w, hw, h⟩ := hasWittChainPositionIn_iff.1
    (mem_wittChainPositionInLocus.1 h (RingHom.id K))
  refine ⟨w, hw, ?_⟩
  simpa only [WittVector.map_id, awayNatCastBaseChange_id] using h

/-- **The locus in terms of primes.** Over a ring `S` of characteristic `p`, a point `x` lies in the
locus exactly when every prime of `S` lies in the set of the primes at which `α x` and `β x` are
flags with relative position in `A`. -/
theorem mem_wittChainPositionInLocus_iff_wittChainPositionSet_eq_univ [CharP S.obj p]
    {x : F.obj S} : x ∈ (wittChainPositionInLocus A α β).obj S ↔
      wittChainPositionSet (S := S.obj) A (α.app S x) (β.app S x) = Set.univ := by
  rw [mem_wittChainPositionInLocus, Set.eq_univ_iff_forall]
  refine ⟨fun h y ↦ ?_, fun h K _ _ _ φ ↦
    (mem_wittChainPositionSet_iff φ rfl).1 (h ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩)⟩
  have : CharP y.asIdeal.ResidueField p := charP_of_ringHom_of_prime (algebraMap S.obj _) p
  exact (mem_wittChainPositionSet_iff (algebraMap S.obj y.asIdeal.ResidueField) (by simp)).2 (h _)

/-- Over a ring `S` of characteristic `p`, a point lies in the locus for `A ∪ B` exactly when the
sets of primes for `A` and for `B` cover the spectrum of `S`. It need not lie in the locus for `A`
or in the locus for `B`, because the relative positions at two primes can be different. -/
theorem mem_wittChainPositionInLocus_union_iff [CharP S.obj p] {x : F.obj S} :
    x ∈ (wittChainPositionInLocus (A ∪ B) α β).obj S ↔
      wittChainPositionSet (S := S.obj) A (α.app S x) (β.app S x) ∪
        wittChainPositionSet (S := S.obj) B (α.app S x) (β.app S x) = Set.univ :=
  mem_wittChainPositionInLocus_iff_wittChainPositionSet_eq_univ.trans
    (Eq.congr_left (wittChainPositionSet_union (S := S.obj)))

/-- Larger sets of labels give larger loci. -/
theorem wittChainPositionInLocus_mono (h : A ⊆ B) :
    wittChainPositionInLocus A α β ≤ wittChainPositionInLocus B α β :=
  fun _ _ hx ↦ mem_wittChainPositionInLocus.2 fun _ _ _ _ φ ↦
    (mem_wittChainPositionInLocus.1 hx φ).mono h

/-- For a single label `w` this is the locus where the relative position is `w`. -/
@[simp]
theorem wittChainPositionInLocus_singleton
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    wittChainPositionInLocus {w} α β = wittChainPositionLocus w α β := by
  ext S x
  rw [mem_wittChainPositionInLocus, mem_wittChainPositionLocus]
  exact forall₅_congr fun _ _ _ _ _ ↦ hasWittChainPositionIn_singleton (S := S.obj)

/-- The points of the locus for a single label `w`. This rule comes before the general one for
membership, so that `simp` reaches the normal form of `wittChainPositionLocus w α β`. -/
@[simp↓ high]
theorem mem_wittChainPositionInLocus_singleton
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)} {x : F.obj S} :
    x ∈ (wittChainPositionInLocus {w} α β).obj S ↔ x ∈ (wittChainPositionLocus w α β).obj S := by
  rw [wittChainPositionInLocus_singleton]

/-- The locus for the empty set of labels is empty: it has a point over `S` only if `S` is the zero
ring. -/
@[simp↓ high]
theorem mem_wittChainPositionInLocus_empty {x : F.obj S} :
    x ∈ (wittChainPositionInLocus ∅ α β).obj S ↔ Subsingleton S.obj := by
  rw [mem_wittChainPositionInLocus]
  refine ⟨fun h ↦ not_nontrivial_iff_subsingleton.1 fun _ ↦ ?_, fun _ _ _ _ _ φ ↦
    (not_nontrivial S.obj φ.domain_nontrivial).elim⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S.obj
  obtain ⟨K, _, _, _, φ, -⟩ := m.exists_ringHom_perfectField_ker_eq S.property.natCast_eq_zero
  exact not_hasWittChainPositionIn_empty (h φ)

/-- The locus where the relative position is `w` is contained in the locus for `A`, if `w ∈ A`. -/
theorem wittChainPositionLocus_le_wittChainPositionInLocus
    {w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)} (hw : w ∈ A) :
    wittChainPositionLocus w α β ≤ wittChainPositionInLocus A α β := by
  rw [← wittChainPositionInLocus_singleton]
  exact wittChainPositionInLocus_mono (Set.singleton_subset_iff.2 hw)

/-- Exchanging `α` and `β` inverts the relative positions. -/
theorem wittChainPositionInLocus_inv :
    wittChainPositionInLocus A⁻¹ β α = wittChainPositionInLocus A α β := by
  ext S x
  rw [mem_wittChainPositionInLocus, mem_wittChainPositionInLocus]
  exact forall₅_congr fun _ _ _ _ _ ↦ hasWittChainPositionIn_inv_iff (S := S.obj)

/-- At a point of the locus, `α` takes values in the affine flag variety. -/
theorem wittChainPositionInLocus_le_preimage_left :
    wittChainPositionInLocus A α β ≤ (wittFlags p k n).preimage α := fun _ _ hx ↦
  mem_wittFlags.2 fun _ _ _ _ φ ↦ by
    obtain ⟨_, _, h⟩ := hasWittChainPositionIn_iff.1 (mem_wittChainPositionInLocus.1 hx φ)
    exact h.isStandardChain_left

/-- At a point of the locus, `β` takes values in the affine flag variety. -/
theorem wittChainPositionInLocus_le_preimage_right :
    wittChainPositionInLocus A α β ≤ (wittFlags p k n).preimage β := by
  rw [← wittChainPositionInLocus_inv]
  exact wittChainPositionInLocus_le_preimage_left

/-- The preimage of the locus under a natural map `f` is the locus for `f ≫ α` and `f ≫ β`. -/
@[simp]
theorem preimage_wittChainPositionInLocus (f : G ⟶ F) :
    (wittChainPositionInLocus A α β).preimage f =
      wittChainPositionInLocus A (f ≫ α) (f ≫ β) := by
  ext S x
  rw [Subfunctor.preimage_obj, Set.mem_preimage, mem_wittChainPositionInLocus,
    mem_wittChainPositionInLocus]
  simp only [NatTrans.comp_app_apply]

variable (A α β) in
/-- A point over a perfect field lies in the locus if this holds over some perfect extension
field. -/
theorem isFieldwiseEmbedding_wittChainPositionInLocus_ι :
    IsFieldwiseEmbedding (wittChainPositionInLocus A α β).ι :=
  isFieldwiseEmbedding_ι_iff.2 fun hK hL φ x hx ↦ by
    rw [mem_wittChainPositionInLocus_iff_of_isField hL] at hx
    obtain ⟨w, hw, hx⟩ := hx
    exact (mem_wittChainPositionInLocus_iff_of_isField hK).2 ⟨w, hw,
      isFieldwiseEmbedding_ι_iff.1 (isFieldwiseEmbedding_wittChainPositionLocus_ι w α β) hK hL φ x
        hx⟩

end Locus

section Closed

variable [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {α β : F ⟶ FunctorToTypes.pi fun _ : Fin (n + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p (n + 1) k}

/-- **Unions of Schubert strata labelled by a lower set are closed.** Let `A` be a set of elements
of the Iwahori–Weyl group which contains all elements below its members in the Bruhat order, and let
`x` be a point of `F` over `S` such that `α x` is a point of the affine flag variety. Then there is
an ideal `J` of `S` such that the image of `x` along `f : S → T` lies in the locus for `A` if and
only if `f` kills `J`. -/
theorem exists_ideal_map_mem_wittChainPositionInLocus_iff
    {A : Set (PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1)))}
    (hA : ∀ w ∈ A, ∀ y, (diagonalRootBase.{v} n).IwahoriWeylBruhatLE
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w) → y ∈ A)
    {x : F.obj S} (hx : α.app S x ∈ (wittFlags p k (n + 1)).obj S) :
    ∃ J : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), F.map f x ∈ (wittChainPositionInLocus A α β).obj T ↔
        J ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  obtain ⟨J, hJ⟩ := exists_ideal_hasWittChainPositionIn_iff (S := S.obj)
    S.property.natCast_eq_zero hA (mem_wittFlags.1 hx) (β.app S x)
  refine ⟨J, fun {T} f ↦ ?_⟩
  have := isReduced_of_perfectRing_of_natCast_eq_zero T.property.natCast_eq_zero
  rw [← hJ, mem_wittChainPositionInLocus]
  exact forall₅_congr fun _ _ _ _ φ ↦ hasWittChainPositionIn_map_iff f x φ

/-! ### The admissible locus -/

variable (α β) in
/-- The **admissible locus** of a cocharacter `μ` of `GL_(n+1)`. Let `α` and `β` be natural maps
from a functor `F` to tuples of lattices. This is the subfunctor of `F` of the points `x` such that,
at every perfect field point, `α x` and `β x` are flags whose relative position lies in the
`μ`-admissible set of Kottwitz and Rapoport. -/
noncomputable def wittAdmissibleLocus (μ : Fin (n + 1) → ℤ) : Subfunctor F :=
  wittChainPositionInLocus (diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1) ⁻¹'
    (diagonalRootBase.{v} n).admissibleSet fun i ↦ μ i.down) α β

/-- Unfolds `TauCeti.AffineGrassmannian.wittAdmissibleLocus`. -/
theorem wittAdmissibleLocus_def (μ : Fin (n + 1) → ℤ) : wittAdmissibleLocus.{w, u, v} α β μ =
    wittChainPositionInLocus (diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1) ⁻¹'
      (diagonalRootBase.{v} n).admissibleSet fun i ↦ μ i.down) α β :=
  (rfl)

/-- A point `x` lies in the admissible locus of `μ` exactly when, at every perfect field point,
`α x` and `β x` are flags in relative position `w` for some `w` in the `μ`-admissible set. -/
@[simp↓]
theorem mem_wittAdmissibleLocus {μ : Fin (n + 1) → ℤ} {x : F.obj S} :
    x ∈ (wittAdmissibleLocus.{w, u, v} α β μ).obj S ↔
      ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
        ∃ w, diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1) w ∈
            (diagonalRootBase.{v} n).admissibleSet (fun i ↦ μ i.down) ∧
          HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) w
            (fun i ↦ (α.app S x i).awayNatCastBaseChange (WittVector.map φ))
            fun i ↦ (β.app S x i).awayNatCastBaseChange (WittVector.map φ) := by
  rw [wittAdmissibleLocus_def, mem_wittChainPositionInLocus]
  exact forall₅_congr fun _ _ _ _ _ ↦ hasWittChainPositionIn_iff (S := S.obj)

/-- Over a perfect field, a point `x` lies in the admissible locus of `μ` exactly when `α x` and
`β x` are in relative position `w` for some `w` in the `μ`-admissible set. -/
theorem mem_wittAdmissibleLocus_iff_of_isField (hS : IsField S.obj) {μ : Fin (n + 1) → ℤ}
    {x : F.obj S} : x ∈ (wittAdmissibleLocus.{w, u, v} α β μ).obj S ↔
      ∃ w, diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1) w ∈
          (diagonalRootBase.{v} n).admissibleSet (fun i ↦ μ i.down) ∧
        x ∈ (wittChainPositionLocus w α β).obj S := by
  simp only [wittAdmissibleLocus_def, mem_wittChainPositionInLocus_iff_of_isField hS,
    Set.mem_preimage]

/-- At a point of the admissible locus, `α` takes values in the affine flag variety. -/
theorem wittAdmissibleLocus_le_preimage_left (μ : Fin (n + 1) → ℤ) :
    wittAdmissibleLocus.{w, u, v} α β μ ≤ (wittFlags p k (n + 1)).preimage α := by
  rw [wittAdmissibleLocus_def]
  exact wittChainPositionInLocus_le_preimage_left

/-- At a point of the admissible locus, `β` takes values in the affine flag variety. -/
theorem wittAdmissibleLocus_le_preimage_right (μ : Fin (n + 1) → ℤ) :
    wittAdmissibleLocus.{w, u, v} α β μ ≤ (wittFlags p k (n + 1)).preimage β := by
  rw [wittAdmissibleLocus_def]
  exact wittChainPositionInLocus_le_preimage_right

/-- The preimage of the admissible locus under a natural map `f` is the admissible locus for `f ≫ α`
and `f ≫ β`. -/
@[simp]
theorem preimage_wittAdmissibleLocus (μ : Fin (n + 1) → ℤ) (f : G ⟶ F) :
    (wittAdmissibleLocus.{w, u, v} α β μ).preimage f =
      wittAdmissibleLocus.{w, u, v} (f ≫ α) (f ≫ β) μ := by
  simp only [wittAdmissibleLocus_def, preimage_wittChainPositionInLocus]

variable (α β) in
/-- A point over a perfect field lies in the admissible locus if this holds over some perfect
extension field. -/
theorem isFieldwiseEmbedding_wittAdmissibleLocus_ι (μ : Fin (n + 1) → ℤ) :
    IsFieldwiseEmbedding (wittAdmissibleLocus.{w, u, v} α β μ).ι := by
  rw [wittAdmissibleLocus_def]
  exact isFieldwiseEmbedding_wittChainPositionInLocus_ι _ α β

/-- **The admissible locus depends only on the conjugacy class of the cocharacter**: permuting the
coordinates of `μ` does not change it. -/
@[simp]
theorem wittAdmissibleLocus_comp_perm (μ : Fin (n + 1) → ℤ) (σ : Perm (Fin (n + 1))) :
    wittAdmissibleLocus.{w, u, v} α β (μ ∘ σ) = wittAdmissibleLocus.{w, u, v} α β μ := by
  rw [wittAdmissibleLocus_def, wittAdmissibleLocus_def,
    (diagonalRootBase.{v} n).admissibleSet_eq_of_mem_orbit (μ := fun i ↦ μ i.down)]
  -- The linear part of the element `σ⁻¹` of the Iwahori–Weyl group carries `μ` to `μ ∘ σ`.
  refine ⟨⟨_, (RootPairing.mem_extendedAffineWeylGroup_iff _).1
    (diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1) (.inr σ⁻¹)).property |>.1⟩,
    funext fun i ↦ ?_⟩
  exact (diagonalExtendedAffineWeylGroupMulEquiv_linear_apply _ _ i).trans (by simp)

/-- **The admissible locus is closed.** If `x` is a point of `F` over `S` such that `α x` is a point
of the affine flag variety, then there is an ideal `J` of `S` such that the image of `x` along
`f : S → T` lies in the admissible locus if and only if `f` kills `J`. -/
theorem exists_ideal_map_mem_wittAdmissibleLocus_iff (μ : Fin (n + 1) → ℤ) {x : F.obj S}
    (hx : α.app S x ∈ (wittFlags p k (n + 1)).obj S) :
    ∃ J : Ideal S.obj, ∀ {T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}
      (f : S ⟶ T), F.map f x ∈ (wittAdmissibleLocus.{w, u, v} α β μ).obj T ↔
        J ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) := by
  rw [wittAdmissibleLocus_def]
  exact exists_ideal_map_mem_wittChainPositionInLocus_iff
    (fun _ hw _ h ↦ h.mem_admissibleSet hw) hx

/-- If all roots vanish on `μ`, that is, if its coordinates are equal, then the admissible locus is
the locus where the relative position is the translation by `μ`. This applies to every cocharacter
of the torus `GL_1`. -/
theorem wittAdmissibleLocus_eq_wittChainPositionLocus {μ : Fin (n + 1) → ℤ}
    (hμ : ∀ i j, μ i = μ j) :
    wittAdmissibleLocus.{w, u, v} α β μ =
      wittChainPositionLocus (SemidirectProduct.inl fun i ↦ .ofAdd (μ i)) α β := by
  have h : (diagonalRootBase.{v} n).admissibleSet (fun i ↦ μ i.down) =
      {diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (.inl fun i ↦ .ofAdd (μ i))} := by
    rw [diagonalExtendedAffineWeylGroupMulEquiv_inl]
    exact RootPairing.Base.admissibleSet_eq_singleton _ fun j ↦ by
      rw [diagonalRootDatum_root'_apply, hμ, sub_self]
  rw [wittAdmissibleLocus_def, h, ← wittChainPositionInLocus_singleton]
  congr 1
  ext y
  rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq]

/-- The admissible locus of the trivial cocharacter consists of the points where `α` and `β` are
equal flags. In particular, if `α` is the constant map to the standard chain and `β` the inclusion
of the affine flag variety, then this locus is the base point. -/
@[simp↓ high]
theorem mem_wittAdmissibleLocus_zero {x : F.obj S} :
    x ∈ (wittAdmissibleLocus.{w, u, v} α β 0).obj S ↔
      α.app S x ∈ (wittFlags p k (n + 1)).obj S ∧ α.app S x = β.app S x := by
  rw [wittAdmissibleLocus_eq_wittChainPositionLocus fun _ _ ↦ rfl]
  have h1 : (SemidirectProduct.inl fun _ ↦ .ofAdd 0 :
      PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))) = 1 := by
    rw [ofAdd_zero, ← Pi.one_def, map_one]
  simp only [Pi.zero_apply, h1, mem_wittChainPositionLocus_one]

end Closed

end TauCeti.AffineGrassmannian
