/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Translate
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Points
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Incidence
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Quotient.Basic

/-!
# The Witt vector affine flag variety of `GL_n`

Let `k` be a commutative ring and `p` a prime. For a perfect field `K` of characteristic `p`, the
points of the affine flag variety of `GL_n` over `W(K)[1/p]` are the cosets of the Iwahori subgroup
`I ⊆ GL_n(W(K))` of the matrices which are upper triangular modulo `p`. They correspond to the
chains `(g L_i)_i` of lattices in `W(K)[1/p]ⁿ`, for `g ∈ GL_n(W(K)[1/p])`, where `L_i` consists of
the vectors in `W(K)ⁿ` whose coordinates after the `i`-th are divisible by `p`
(`TauCeti.ProjectiveLattice.standardChain`).

This file defines the functor of points of the affine flag variety on perfect `k`-algebras of
characteristic `p`: the points over `S` are the tuples `(Λ_i)_{i : Fin n}` of `W(S)`-lattices in
`W(S)[1/p]ⁿ` whose base change to every perfect field is of the form `(g L_i)_i`. It is a subfunctor
of the `n`-fold product of the Witt vector affine Grassmannian.

## Main definitions

* `TauCeti.AffineGrassmannian.wittFlags`: the affine flag variety, as a subfunctor of the product of
  `n` copies of the Witt vector affine Grassmannian.
* `TauCeti.AffineGrassmannian.wittChainPositionLocus`: for two natural maps to tuples of lattices,
  the locus where their values are flags in a given relative position.

## Main results

* `TauCeti.AffineGrassmannian.mem_wittFlags_field_iff`: over a perfect field, the points are the
  translates of the standard chain.
* `TauCeti.AffineGrassmannian.isFieldwiseEmbedding_wittFlags_ι`: a tuple of lattices over a perfect
  field is a point if this holds over some perfect extension field.
* `TauCeti.AffineGrassmannian.mem_wittFlags_of_isStandardChain`: over every `S`, the translates of
  the standard chain are points.
* `TauCeti.AffineGrassmannian.preimage_wittFlags_piMap_wittTranslateHom`: invariance under the
  translations by `GL_n(W(k)[1/p])`;
  `TauCeti.AffineGrassmannian.smul_mem_wittFlags_perfectRestrictScalars_iff` is the version for an
  element over a `k`-algebra.
* `TauCeti.AffineGrassmannian.pi_map_smul_standardChain` and
  `TauCeti.AffineGrassmannian.pi_map_perfectStructureMap_smul_standardChain`: the base change of the
  translate `g L` of the standard chain to a perfect algebra.
* `TauCeti.AffineGrassmannian.mem_wittChainPositionLocus_iff_of_isField` and
  `TauCeti.AffineGrassmannian.isFieldwiseEmbedding_wittChainPositionLocus_ι`: the points over
  perfect fields of the locus of a relative position; the condition can be tested after an extension
  of perfect fields.
* `TauCeti.AffineGrassmannian.mem_wittChainPositionLocus_one`: the locus of the relative position
  `1` is the locus where the two flags are equal.
* `TauCeti.AffineGrassmannian.eq_of_mem_wittChainPositionLocus`: over a nonzero ring, the loci of
  different relative positions are disjoint.
* `TauCeti.AffineGrassmannian.wittMapGL_iwahoriWeylLift`: base change preserves the monomial lifts
  of the elements of the Iwahori–Weyl group for the uniformizer `p`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.
-/

public section

open CategoryTheory CommAlgCat TauCeti.CommAlgCat TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.AffineGrassmannian

open GeneralLinear ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n : ℕ}
  {S : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory}

local notation "𝕎" => WittVector p

/-- Base change along `k → S` carries the monomial lift of `w` for the unit `p` to the one over
`S`. This is not a `simp` lemma: its left side is not in `simp` normal form, because `simp` rewrites
the image of `p : W(k)` in `W(k)[1/p]`, which occurs in the unit, to the numeral `p`. -/
theorem wittMapGL_iwahoriWeylLift (k S : Type*) [CommRing k] [CommRing S] [Algebra k S] {n : ℕ}
    (w : PermutationWreathProduct (Multiplicative ℤ) (Equiv.Perm (Fin n)) (Fin n)) :
    wittMapGL S (iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 k)) (p : 𝕎 k)).unit w) =
      iwahoriWeylLift (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 S)) (p : 𝕎 S)).unit w := by
  rw [wittMapGL_def, map_iwahoriWeylLift, Localization.unitsMap_awayNatCastMap_unit]

variable (p k n) in
/-- **The Witt vector affine flag variety of `GL_n`** on perfect `k`-algebras of characteristic `p`,
as a subfunctor of the product of `n` copies of the affine Grassmannian: the tuples of lattices
whose base change to every perfect field is a translate of the standard chain. -/
noncomputable def wittFlags :
    Subfunctor (FunctorToTypes.pi fun _ : Fin n ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p n k) where
  obj S := {Λ | ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
    IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
      fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ)}
  map {S T} f Λ hΛ K _ _ _ φ := by
    simpa only [FunctorToTypes.pi_map_apply, perfectAlgebraWittLatticeFunctor_map_apply,
      ← awayNatCastBaseChange_comp, ← WittVector.map_comp] using
        hΛ (φ.comp (f.hom.hom : S.obj →+* T.obj))

/-- Unfolds `TauCeti.AffineGrassmannian.wittFlags`. -/
@[simp↓]
theorem mem_wittFlags
    {Λ : (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor p n k).obj S} :
    Λ ∈ (wittFlags p k n).obj S ↔
      ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
        IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))
          fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map φ) :=
  Iff.rfl

/-- Over every perfect `k`-algebra `S`, the translates of the standard chain by elements of
`GL_n(W(S)[1/p])` are points of the affine flag variety. -/
theorem mem_wittFlags_of_isStandardChain
    {Λ : Fin n → ProjectiveLattice (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj))
      (Fin n → Localization.Away (p : 𝕎 S.obj))}
    (hΛ : IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S.obj)) Λ) :
    Λ ∈ (wittFlags p k n).obj S :=
  mem_wittFlags.mpr fun _ _ _ _ _ ↦ hΛ.awayNatCastBaseChange _ _

/-- The affine flag variety is invariant under the translations by `GL_n(W(k)[1/p])`. -/
@[simp]
theorem preimage_wittFlags_piMap_wittTranslateHom
    (h : GL (Fin n) (Localization.Away (p : 𝕎 k))) :
    (wittFlags.{w} p k n).preimage (FunctorToTypes.piMap fun _ ↦ wittTranslateHom h) =
      wittFlags p k n := by
  ext S Λ
  rw [Subfunctor.preimage_obj, Set.mem_preimage, mem_wittFlags, mem_wittFlags]
  simp only [FunctorToTypes.piMap_app_apply, wittTranslateHom_app_apply,
    awayNatCastBaseChange_GL_smul, isStandardChain_smul_iff]

/-- Let `A` be a `k`-algebra and `T` a perfect algebra over `A`. A tuple `Φ` of lattices over `T` is
a point of the affine flag variety over `A` if and only if its translate `g Φ` by an element `g` of
`GL_n(W(A)[1/p])` is a point over the restriction of `T` to `k`. -/
theorem smul_mem_wittFlags_perfectRestrictScalars_iff {A : Type*} [CommRing A] [Algebra k A]
    (g : GL (Fin n) (Localization.Away (p : 𝕎 A)))
    (T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := A) p).FullSubcategory)
    {Φ : Fin n → ProjectiveLattice (𝕎 T.obj) (Localization.Away (p : 𝕎 T.obj))
      (Fin n → Localization.Away (p : 𝕎 T.obj))} :
    (fun i ↦ wittMapGL T.obj g • Φ i) ∈
        (wittFlags p k n).obj ((perfectRestrictScalars (p := p) (algebraMap k A)).obj T) ↔
      Φ ∈ (wittFlags p A n).obj T := by
  refine (mem_wittFlags (k := k)).trans (.trans ?_ (mem_wittFlags (k := A)).symm)
  simp only [awayNatCastBaseChange_GL_smul, isStandardChain_smul_iff]
  -- By definition, the restriction of scalars of `T` to `k` has the same underlying ring as `T`.
  rfl

/-- Over a perfect field `K`, the points of the affine flag variety are the translates of the
standard chain by `GL_n(W(K)[1/p])`. By `TauCeti.ProjectiveLattice.forall_smul_standardChain_eq_iff`
they correspond to the cosets of the Iwahori subgroup of `GL_n(W(K))`. -/
theorem mem_wittFlags_field_iff {K : Type w} [Field K] [Algebra k K]
    {hK : CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of k K)}
    {Λ : Fin n → ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))} :
    Λ ∈ (wittFlags p k n).obj ⟨CommAlgCat.of k K, hK⟩ ↔
      IsStandardChain (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) Λ :=
  ⟨fun h ↦ by
    have := hK.perfectRing
    have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hK.natCast_eq_zero
    simpa only [WittVector.map_id, awayNatCastBaseChange_id] using
      mem_wittFlags.mp h (RingHom.id K),
    fun h ↦ mem_wittFlags.mpr fun _ _ _ _ _ ↦ h.awayNatCastBaseChange _ _⟩

variable (p k n) in
/-- A tuple of lattices over a perfect field is a point of the affine flag variety if this holds
over some perfect extension field. -/
theorem isFieldwiseEmbedding_wittFlags_ι : IsFieldwiseEmbedding (wittFlags.{w} p k n).ι :=
  isFieldwiseEmbedding_ι_iff.2 fun {K L} hK hL φ Λ hΛ ↦ by
    obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
    obtain ⟨L, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hL
    -- `FunctorToTypes.pi` is exposed: its maps are entrywise, here the base changes along `φ`.
    refine mem_wittFlags_field_iff.2 <| (isStandardChain_awayNatCastBaseChange_iff
      (WittVector.map φ.hom.hom.toRingHom) (fun a ↦ ?_) _).1 (mem_wittFlags_field_iff.1 hΛ)
    exact (WittVector.natCast_dvd_map_iff (CharP.cast_eq_zero K p)
      φ.hom.hom.toRingHom.injective).1

/-! ### Loci of flags in a given relative position -/

/-- Let `ψ : K → L` be a map of perfect fields of characteristic `p`. Two tuples of lattices in
`W(K)[1/p]^ι`, for a finite linear order `ι`, are flags in relative position `w` if and only if
their base changes along `ψ` are. -/
theorem hasChainPosition_awayNatCastBaseChange_map_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    {K L : Type*} [Field K] [CharP K p] [PerfectRing K p] [Field L] [PerfectRing L p] (ψ : K →+* L)
    {w : PermutationWreathProduct (Multiplicative ℤ) (Equiv.Perm ι) ι}
    {Λ Λ' : ι → ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (ι → Localization.Away (p : 𝕎 K))} :
    HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 L)) w
        (fun i ↦ (Λ i).awayNatCastBaseChange (WittVector.map ψ))
        (fun i ↦ (Λ' i).awayNatCastBaseChange (WittVector.map ψ)) ↔
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) w Λ Λ' := by
  have : CharP L p := charP_of_ringHom_of_prime ψ p
  exact hasChainPosition_awayNatCastBaseChange_iff _ (WittVector.irreducible p)
    (WittVector.irreducible p) _

/-- A map `φ : S ⟶ T` of perfect `k`-algebras sends the flag `g L`, for the standard chain `L`, to
the flag `φ(g) L` over `T`. -/
theorem pi_map_smul_standardChain
    {S T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory} (φ : S ⟶ T)
    (g : GL (Fin n) (Localization.Away (p : 𝕎 S.obj))) :
    (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k).map φ
        (fun i ↦ g • standardChain (IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)) i) =
      fun i ↦ Matrix.GeneralLinearGroup.map
          (Localization.awayNatCastMap p (WittVector.map (φ.hom.hom : S.obj →+* T.obj))) g •
        standardChain (IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 T.obj)) (p : 𝕎 T.obj)) i := by
  refine funext fun i ↦ (FunctorToTypes.pi_map_apply ..).trans ?_
  rw [perfectAlgebraWittLatticeFunctor_map_apply]
  refine (awayNatCastBaseChange_GL_smul _ _ _).trans ?_
  rw [awayNatCastBaseChange_standardChain _ _
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 T.obj))]

/-- The structure map `S → T` of a perfect algebra `T` over a perfect `k`-algebra `S` sends the flag
`g L`, for the standard chain `L`, to the flag `g L` over `T`. -/
theorem pi_map_perfectStructureMap_smul_standardChain
    (T : (CommAlgCat.isPerfectFpAlgebra.{w} (R := S.obj) p).FullSubcategory)
    (g : GL (Fin n) (Localization.Away (p : 𝕎 S.obj))) :
    (FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k).map
        (perfectStructureMap T)
        (fun i ↦ g • standardChain (IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)) i) =
      fun i ↦ wittMapGL T.obj g • standardChain (IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (p : 𝕎 T.obj)) (p : 𝕎 T.obj)) i := by
  have h : RingHomClass.toRingHom (perfectStructureMap T).hom.hom = algebraMap S.obj T.obj :=
    RingHom.ext (perfectStructureMap_hom_hom_apply T)
  rw [wittMapGL_def, ← h]
  exact pi_map_smul_standardChain (perfectStructureMap T) g

section ChainPosition

variable {F G : (CommAlgCat.isPerfectFpAlgebra.{w} (R := k) p).FullSubcategory ⥤ Type w}
  {w w' : PermutationWreathProduct (Multiplicative ℤ) (Equiv.Perm (Fin n)) (Fin n)}
  {α β : F ⟶ FunctorToTypes.pi fun _ : Fin n ↦ perfectAlgebraWittLatticeFunctor.{u, w} p n k}

variable (w α β) in
/-- Let `α` and `β` be natural maps from a functor `F` to tuples of lattices. This is the subfunctor
of `F` of the points `x` such that `α x` and `β x` are flags in relative position `w` at every
perfect field point, for `w` in the Iwahori–Weyl group. -/
noncomputable def wittChainPositionLocus : Subfunctor F where
  obj S := {x | ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
    HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) w
      (fun i ↦ (α.app S x i).awayNatCastBaseChange (WittVector.map φ))
      fun i ↦ (β.app S x i).awayNatCastBaseChange (WittVector.map φ)}
  map {S T} f x hx K _ _ _ φ := by
    simpa only [Set.mem_ofPred_eq, NatTrans.naturality_apply, FunctorToTypes.pi_map_apply,
      perfectAlgebraWittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp,
      ← WittVector.map_comp] using hx (φ.comp (f.hom.hom : S.obj →+* T.obj))

/-- Unfolds `TauCeti.AffineGrassmannian.wittChainPositionLocus`. -/
@[simp↓]
theorem mem_wittChainPositionLocus {x : F.obj S} : x ∈ (wittChainPositionLocus w α β).obj S ↔
    ∀ ⦃K : Type w⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : S.obj →+* K),
      HasChainPosition (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K)) w
        (fun i ↦ (α.app S x i).awayNatCastBaseChange (WittVector.map φ))
        fun i ↦ (β.app S x i).awayNatCastBaseChange (WittVector.map φ) :=
  Iff.rfl

/-- Over a perfect field, a point `x` lies in the locus exactly when `α x` and `β x` are in relative
position `w`. -/
theorem mem_wittChainPositionLocus_iff_of_isField (hS : IsField S.obj) {x : F.obj S} :
    x ∈ (wittChainPositionLocus w α β).obj S ↔
      HasChainPosition (B := 𝕎 S.obj) (K := Localization.Away (p : 𝕎 S.obj))
        (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 S.obj)) w (α.app S x) (β.app S x) := by
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hS
  refine ⟨fun h ↦ ?_, fun h ↦ mem_wittChainPositionLocus.mpr fun _ _ _ _ _ ↦
    h.awayNatCastBaseChange _ _⟩
  simpa only [WittVector.map_id, awayNatCastBaseChange_id] using
    mem_wittChainPositionLocus.mp h (RingHom.id K)

/-- The preimage of the locus under a natural map `f` is the locus for `f ≫ α` and `f ≫ β`. -/
@[simp]
theorem preimage_wittChainPositionLocus (f : G ⟶ F) :
    (wittChainPositionLocus w α β).preimage f = wittChainPositionLocus w (f ≫ α) (f ≫ β) := by
  ext S x
  rw [Subfunctor.preimage_obj, Set.mem_preimage, mem_wittChainPositionLocus,
    mem_wittChainPositionLocus]
  simp only [NatTrans.comp_app_apply]

/-- Exchanging `α` and `β` inverts the relative position. -/
theorem wittChainPositionLocus_inv :
    wittChainPositionLocus w⁻¹ β α = wittChainPositionLocus w α β := by
  ext S x
  simp only [mem_wittChainPositionLocus, hasChainPosition_inv_iff]

/-- The locus of the relative position `1` consists of the points where `α` and `β` are equal flags.
-/
@[simp↓ high]
theorem mem_wittChainPositionLocus_one {x : F.obj S} :
    x ∈ (wittChainPositionLocus 1 α β).obj S ↔
      α.app S x ∈ (wittFlags p k n).obj S ∧ α.app S x = β.app S x := by
  rw [mem_wittChainPositionLocus, mem_wittFlags]
  refine ⟨fun h ↦ ⟨fun _ _ _ _ φ ↦ (h φ).isStandardChain_left, funext fun i ↦ ?_⟩,
    fun ⟨h, h'⟩ _ _ _ _ φ ↦ hasChainPosition_one_iff.2 ⟨h φ, by rw [h']⟩⟩
  exact (eq_iff_forall_perfectField S.property.natCast_eq_zero).2 fun _ _ _ _ φ ↦
    congrFun (hasChainPosition_one_iff.1 (h φ)).2 i

/-- At a point of the locus, `α` takes values in the affine flag variety. -/
theorem wittChainPositionLocus_le_preimage_left :
    wittChainPositionLocus w α β ≤ (wittFlags p k n).preimage α :=
  fun _ _ hx ↦ mem_wittFlags.2 fun _ _ _ _ φ ↦
    (mem_wittChainPositionLocus.1 hx φ).isStandardChain_left

/-- At a point of the locus, `β` takes values in the affine flag variety. -/
theorem wittChainPositionLocus_le_preimage_right :
    wittChainPositionLocus w α β ≤ (wittFlags p k n).preimage β :=
  fun _ _ hx ↦ mem_wittFlags.2 fun _ _ _ _ φ ↦
    (mem_wittChainPositionLocus.1 hx φ).isStandardChain_right

/-- Over a nonzero ring, a point lies in the locus for at most one relative position. -/
theorem eq_of_mem_wittChainPositionLocus [Nontrivial S.obj] {x : F.obj S}
    (h : x ∈ (wittChainPositionLocus w α β).obj S)
    (h' : x ∈ (wittChainPositionLocus w' α β).obj S) : w = w' := by
  obtain ⟨K, _, _, _, ⟨φ⟩⟩ := exists_ringHom_perfectField S.property.natCast_eq_zero
  exact (mem_wittChainPositionLocus.1 h φ).unique (mem_wittChainPositionLocus.1 h' φ)
    (WittVector.irreducible p)

variable (w α β) in
/-- A point over a perfect field lies in the locus if this holds over some perfect extension
field. -/
theorem isFieldwiseEmbedding_wittChainPositionLocus_ι :
    IsFieldwiseEmbedding (wittChainPositionLocus w α β).ι :=
  isFieldwiseEmbedding_ι_iff.2 fun {K L} hK hL φ x hx ↦ by
    obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
    obtain ⟨L, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hL
    have h := (mem_wittChainPositionLocus_iff_of_isField hL).1 hx
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at h
    -- `FunctorToTypes.pi` is exposed: its maps are entrywise, here the base changes along `φ`.
    exact (mem_wittChainPositionLocus_iff_of_isField hK).2
      ((hasChainPosition_awayNatCastBaseChange_map_iff φ.hom.hom.toRingHom).1 h)

end ChainPosition

end TauCeti.AffineGrassmannian
