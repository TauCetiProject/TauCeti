/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Translate
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Points
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain
import TauCeti.RingTheory.WittVector.FractionRing
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Quotient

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

## Main results

* `TauCeti.AffineGrassmannian.mem_wittFlags_field_iff`: over a perfect field, the points are the
  translates of the standard chain.
* `TauCeti.AffineGrassmannian.isFieldwiseEmbedding_wittFlags_ι`: a tuple of lattices over a perfect
  field is a point if this holds over some perfect extension field.
* `TauCeti.AffineGrassmannian.mem_wittFlags_of_isStandardChain`: over every `S`, the translates of
  the standard chain are points.
* `TauCeti.AffineGrassmannian.preimage_wittFlags_piMap_wittTranslateHom`: invariance under the
  translations by `GL_n(W(k)[1/p])`.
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

end TauCeti.AffineGrassmannian
