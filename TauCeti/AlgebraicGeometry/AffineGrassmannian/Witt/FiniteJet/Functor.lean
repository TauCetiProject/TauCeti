/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FiniteJet.Model
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.Sites.Perfect
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Orbit
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Subfunctor.Pullback
import TauCeti.RingTheory.WittVector.Defs

/-!
# Rigidified Witt vector lattices over the Witt vector affine Grassmannian

For a perfect ring `A` with `p = 0`, a *rigidified lattice* is a finite projective `W(A)`-lattice in
`W(A)[1/p]ⁿ` with a trivialization of its reduction over the truncated Witt vectors `W_h(A)`. This
file studies the functor of rigidified lattices and the map which forgets the trivialization.

Two rigidifications of the same lattice differ by a unique element of `GL_n(W_h(A))`
(`TauCeti.RigidifiedLattice.existsUnique_op_smul_eq_iff`), compatibly with base change
(`TauCeti.AffineGrassmannian.RigidifiedWittLattice.map_op_smul`). Every lattice has a rigidification
locally on `Spec A`, because it is locally free over the Witt vectors. So the map which forgets the
trivialization is locally surjective, with simply transitive actions of the groups `GL_n(W_h(A))` on
its nonempty fibres, and the same holds over the bounded piece of the lattices of determinant
`p ^ N`. The resulting torsor is the subject of
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FiniteJet.Torsor`.

For `N < h`, the space of rigidified lattices of determinant `p ^ N` is the perfection of an affine
scheme of finite type over `𝔽_p`. Following Zhu, a lattice of determinant `p ^ N` with its
rigidification is a pair `(A, γ)` of matrices over `W_h` with `A * γ = A`, and these pairs are
described by equations in their Witt coordinates
(`TauCeti.AffineGrassmannian.stabilizerPerfectionEquiv`). The zero ring is a perfect ring with
`p = 0` which is not of characteristic `p`. It is treated separately.

## Main definitions

* `TauCeti.AffineGrassmannian.rigidifiedWittLatticeFunctor p h n`: the functor of rigidified
  lattices on perfect rings with `p = 0`.
* `TauCeti.AffineGrassmannian.rigidifiedWittLatticeForget p h n`: the map to the functor of
  lattices.
* `TauCeti.AffineGrassmannian.rigidifiedWittLatticeCorepresentableBy`: for `N < h`, the functor of
  rigidified lattices of determinant `p ^ N` is represented by the perfection of a finitely
  presented `𝔽_p`-algebra.

## Main results

* `TauCeti.AffineGrassmannian.RigidifiedWittLattice.exists_finset_span_eq_top_lattice_eq`: a lattice
  has a rigidification locally on `Spec R`.
* `TauCeti.AffineGrassmannian.isLocallySurjective_rigidifiedWittLatticeForget`,
  `TauCeti.AffineGrassmannian.isLocallySurjective_fromPreimage_rigidifiedWittLatticeForget`: the
  forgetful map is locally surjective for the fpqc topology on perfect affine schemes, also over
  every subfunctor of the functor of lattices, for instance the lattices of determinant `p ^ N`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
-/

public section

open CategoryTheory Opposite
open scoped TruncatedWittVector WittVector

namespace TauCeti.AffineGrassmannian

universe u

variable {p : ℕ} [Fact p.Prime]

/-- **Rigidifications exist locally on `Spec R`.** Let `R` be a reduced ring with `p = 0`. For every
lattice `Λ` in `W(R)[1/p]^ι` there are finitely many `f_i ∈ R` generating the unit ideal such that
the reduction of the base change of `Λ` to each `W(R_{f_i})` has a trivialization over
`W_h(R_{f_i})`. -/
theorem RigidifiedWittLattice.exists_finset_span_eq_top_lattice_eq {R : Type*} [CommRing R]
    [IsReduced R] {ι : Type*} [Finite ι] (h : ℕ) (hR : (p : R) = 0)
    (Λ : ProjectiveLattice (WittVector p R) (Localization.Away (p : WittVector p R))
      (ι → Localization.Away (p : WittVector p R))) :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧ ∀ f ∈ s,
      ∃ x : RigidifiedWittLattice p h (Localization.Away f) ι,
        x.lattice = Λ.awayNatCastBaseChange
          (WittVector.map (algebraMap R (Localization.Away f))) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨s, hs, hg⟩ := exists_finset_span_eq_top_GL_smul_standard_eq hR Λ
  refine ⟨s, hs, fun f hf ↦ ?_⟩
  obtain ⟨g, hg⟩ := hg f hf
  exact ⟨.ofGL _ _ g, (RigidifiedLattice.lattice_ofGL g).trans hg⟩

variable (p) (h n : ℕ)

/-- The functor of rigidified lattices on perfect rings with `p = 0`: it sends `A` to the type of
finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ` with a trivialization of their reduction over
`W_h(A)`, and a ring map to base change. An abbreviation so that the lattice structure is available
on its values. -/
noncomputable abbrev rigidifiedWittLatticeFunctor :
    (isPerfectFpAlgebra.{u} p).FullSubcategory ⥤ Type u where
  obj A := RigidifiedWittLattice p h A.obj (Fin n)
  map f := ↾(RigidifiedWittLattice.map f.hom.hom)
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro x
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    simp [RigidifiedWittLattice.map_comp]

/-- The map from rigidified lattices to lattices which forgets the trivialization. -/
noncomputable def rigidifiedWittLatticeForget :
    rigidifiedWittLatticeFunctor.{u} p h n ⟶ perfectWittLatticeFunctor p n where
  app A := ↾RigidifiedLattice.lattice
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro x
    simp [RigidifiedWittLattice.lattice_map]

/-- The forgetful map sends a rigidified lattice to its lattice. -/
@[simp]
theorem rigidifiedWittLatticeForget_app {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    (x : RigidifiedWittLattice p h A.obj (Fin n)) :
    dsimp% (rigidifiedWittLatticeForget p h n).app A x = x.lattice :=
  (rfl)

variable {p h n} in
/-- A rigidified lattice lies over `U` exactly when its lattice lies in `U`. -/
theorem mem_preimage_rigidifiedWittLatticeForget
    {U : Subfunctor (perfectWittLatticeFunctor.{u} p n)}
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory} {x : RigidifiedWittLattice p h A.obj (Fin n)} :
    x ∈ (U.preimage (rigidifiedWittLatticeForget p h n)).obj A ↔ x.lattice ∈ U.obj A := by
  rw [Subfunctor.preimage_obj, Set.mem_preimage, rigidifiedWittLatticeForget_app]

variable {p n} in
/-- The map from the rigidified lattices over `U` to `U` forgets the trivialization. -/
@[simp]
theorem coe_fromPreimage_rigidifiedWittLatticeForget_app
    (U : Subfunctor (perfectWittLatticeFunctor.{u} p n))
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    (x : (U.preimage (rigidifiedWittLatticeForget p h n)).toFunctor.obj A) :
    dsimp% ((U.fromPreimage (rigidifiedWittLatticeForget p h n)).app A x).val =
      RigidifiedLattice.lattice x.val :=
  -- `Subfunctor.fromPreimage` is by definition the restriction of the map to the preimage.
  rigidifiedWittLatticeForget_app p h n x.val

/-- Every Witt vector lattice has a rigidification locally for the fpqc topology. -/
instance isLocallySurjective_rigidifiedWittLatticeForget :
    Presheaf.IsLocallySurjective (perfectFpqcTopology.{u} p)
      (Functor.whiskerLeft (unopUnop _) (rigidifiedWittLatticeForget p h n)) where
  imageSieve_mem {U} Λ := by
    obtain ⟨A⟩ := U
    obtain ⟨s, hs, hx⟩ := RigidifiedWittLattice.exists_finset_span_eq_top_lattice_eq h
      (isPerfectFpAlgebra_iff.mp A.property).2 Λ
    refine mem_perfectFpqcTopology_of_span_eq_top s hs fun f hf ↦ ?_
    obtain ⟨x, hx⟩ := hx f hf
    rw [Presheaf.imageSieve_apply]
    refine ⟨x, ?_⟩
    rw [Functor.whiskerLeft_app, rigidifiedWittLatticeForget_app, hx]
    simp

/-- Every lattice in a subfunctor `U` of the functor of lattices, for instance in the bounded piece
of the lattices of determinant `p ^ N`, has a rigidification locally for the fpqc topology. -/
instance isLocallySurjective_fromPreimage_rigidifiedWittLatticeForget
    (U : Subfunctor (perfectWittLatticeFunctor.{u} p n)) :
    Presheaf.IsLocallySurjective (perfectFpqcTopology.{u} p)
      (Functor.whiskerLeft (unopUnop _) (U.fromPreimage (rigidifiedWittLatticeForget p h n))) := by
  have sq := (U.isPullback_fromPreimage (rigidifiedWittLatticeForget p h n)).map
    ((Functor.whiskeringLeft _ _ (Type u)).obj (unopUnop (isPerfectFpAlgebra p).FullSubcategory))
  simp only [Functor.whiskeringLeft_obj_map] at sq
  exact Presheaf.isLocallySurjective_of_isPullback _ sq

section Representable

variable {p h n N}

/-- Over the zero ring there is exactly one rigidified lattice of determinant `p ^ N`. -/
private theorem subsingleton_and_nonempty_hasDeterminant
    (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) (hA : Subsingleton A.obj) :
    Subsingleton (((determinantWittLatticeSubfunctor p n N).preimage
        (rigidifiedWittLatticeForget p h n)).toFunctor.obj A) ∧
      Nonempty (((determinantWittLatticeSubfunctor p n N).preimage
        (rigidifiedWittLatticeForget p h n)).toFunctor.obj A) := by
  have := (isPerfectFpAlgebra_iff.mp A.property).1
  have hW : Subsingleton (WittVector p A.obj) := inferInstance
  refine ⟨⟨fun x y ↦ Subtype.ext <| RigidifiedLattice.ext_of_triv_single
    (Subsingleton.elim _ _) fun j ↦ ?_⟩,
    ⟨.ofGL _ _ 1, mem_preimage_rigidifiedWittLatticeForget.mpr <|
      mem_determinantWittLatticeSubfunctor.mpr <| ProjectiveLattice.hasDeterminant_iff.mpr
        ⟨(Subsingleton.elim _ _).le, Subsingleton.elim _ _⟩⟩⟩
  exact (Module.subsingleton (TruncatedWittVector p h A.obj) _).elim _ _

variable (p n) in
/-- The perfect ring representing the rigidified lattices of determinant `p ^ N`: the perfection of
the finitely presented `ZMod p`-algebra `StabilizerModel p (ZMod p) (Fin n) hNh`. -/
noncomputable abbrev rigidifiedWittLatticeRing (hNh : N < h) :
    (isPerfectFpAlgebra.{u} p).FullSubcategory :=
  uliftPerfectFpAlgebra.{0, u} (StabilizerPerfection p (Fin n) hNh)
    (isPerfectFpAlgebra_iff.mpr ⟨inferInstance, ColimitPerfection.natCast_eq_zero⟩)

variable (p n) in
/-- **The rigidified lattices of determinant `p ^ N` form the perfection of an affine scheme of
finite type.** For `N < h`, the functor of finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ` of
determinant `p ^ N` with a trivialization of their reduction over `W_h(A)`, on perfect rings `A`
with `p = 0`, is represented by the perfection of a finitely presented `ZMod p`-algebra. -/
noncomputable def rigidifiedWittLatticeCorepresentableBy (hNh : N < h) :
    ((determinantWittLatticeSubfunctor.{u} p n N).preimage
      (rigidifiedWittLatticeForget p h n)).toFunctor.CorepresentableBy
        (rigidifiedWittLatticeRing p n hNh) :=
  corepresentableByUliftPerfectFpAlgebra _ subsingleton_and_nonempty_hasDeterminant
    (fun A _ _ ↦ (stabilizerPerfectionEquiv p (Fin n) hNh A.obj).trans <|
      (RigidifiedWittLattice.stabilizerEquiv p A.obj (Fin n) hNh).trans <|
        .subtypeEquivRight fun _ ↦ (mem_preimage_rigidifiedWittLatticeForget.trans
          mem_determinantWittLatticeSubfunctor).symm)
    fun {A B} _ _ _ _ f g ↦ Subtype.ext <| by
      simp [RigidifiedWittLattice.map_stabilizerEquiv, ← coe_stabilizerPerfectionEquiv_comp]

/-- Over a perfect ring `A` of characteristic `p`, the rigidified lattice of a point of
`rigidifiedWittLatticeRing p n hNh` is the lattice of the corresponding pair `(A, γ)` of matrices
over `W_h(A)`. -/
theorem coe_rigidifiedWittLatticeCorepresentableBy_homEquiv (hNh : N < h)
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory} [CharP A.obj p] [PerfectRing A.obj p]
    (f : rigidifiedWittLatticeRing p n hNh ⟶ A) :
    ((rigidifiedWittLatticeCorepresentableBy p n hNh).homEquiv f).val =
      (RigidifiedWittLattice.stabilizerEquiv p A.obj (Fin n) hNh
        (stabilizerPerfectionEquiv p (Fin n) hNh A.obj
          (uliftPerfectFpAlgebraHomEquiv _ _ A f))).val := by
  rw [rigidifiedWittLatticeCorepresentableBy, corepresentableByUliftPerfectFpAlgebra_homEquiv]
  simp

end Representable

end TauCeti.AffineGrassmannian
