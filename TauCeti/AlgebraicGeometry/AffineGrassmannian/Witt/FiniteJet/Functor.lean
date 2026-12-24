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
public import TauCeti.RingTheory.Perfect.Basic
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Orbit
import TauCeti.RingTheory.WittVector.Defs

/-!
# Rigidified Witt vector lattices over the Witt vector affine Grassmannian

For a perfect ring `A` with `p = 0`, a *rigidified lattice* is a finite projective `W(A)`-lattice in
`W(A)[1/p]ⁿ` with a trivialization of its reduction over the truncated Witt vectors `W_h(A)`. This
file studies the functor of rigidified lattices and the map which forgets the trivialization.

Two rigidifications of the same lattice differ by a unique element of `GL_n(W_h(A))`
(`TauCeti.RigidifiedLattice.existsUnique_op_smul_eq_iff`), compatibly with base change
(`TauCeti.AffineGrassmannian.RigidifiedWittLattice.map_op_smul`). Every lattice has a rigidification
locally on `Spec A`, because it is locally free over the Witt vectors. So the rigidified lattices
form a torsor over the Witt vector affine Grassmannian under `A ↦ GL_n(W_h(A))`, and the same holds
over the bounded piece of the lattices of determinant `p ^ N`.

For `N < h`, the total space of the torsor over this bounded piece is the perfection of an affine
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
* `TauCeti.AffineGrassmannian.determinantWittLatticeSubfunctor p n N`: the lattices of determinant
  `p ^ N`.
* `TauCeti.AffineGrassmannian.rigidifiedWittLatticeCorepresentableBy`: for `N < h`, the functor of
  rigidified lattices of determinant `p ^ N` is represented by the perfection of a finitely
  presented `𝔽_p`-algebra.

## Main results

* `TauCeti.AffineGrassmannian.RigidifiedWittLattice.exists_finset_span_eq_top_lattice_eq`: a lattice
  has a rigidification locally on `Spec R`.
* `TauCeti.AffineGrassmannian.isLocallySurjective_rigidifiedWittLatticeForget`,
  `TauCeti.AffineGrassmannian.isLocallySurjective_fromPreimage_rigidifiedWittLatticeForget`: the
  forgetful map is locally surjective for the fpqc topology on perfect affine schemes, also over the
  lattices of determinant `p ^ N`.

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

variable (p) (h n N : ℕ)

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
    exact RigidifiedWittLattice.lattice_map f.hom.hom x

/-- The forgetful map sends a rigidified lattice to its lattice. -/
@[simp]
theorem rigidifiedWittLatticeForget_app {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    (x : RigidifiedWittLattice p h A.obj (Fin n)) :
    dsimp% (rigidifiedWittLatticeForget p h n).app A x = x.lattice :=
  (rfl)

/-- The subfunctor of the Witt vector lattices of determinant `p ^ N`: the functor of points of the
bounded piece of type `(N, 0, …, 0)` of the Witt vector affine Grassmannian of `GL_n`. -/
noncomputable def determinantWittLatticeSubfunctor :
    Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ : ProjectiveLattice (WittVector p A.obj)
      (Localization.Away (p : WittVector p A.obj))
      (Fin n → Localization.Away (p : WittVector p A.obj)) |
    Λ.HasDeterminant ((p : WittVector p A.obj) ^ N)}
  map f Λ hΛ := by
    simpa using ProjectiveLattice.HasDeterminant.awayNatCastBaseChange (WittVector.map f.hom.hom) hΛ

variable {p h n N}

/-- A lattice lies in the subfunctor of determinant `p ^ N` exactly when it has determinant
`p ^ N`. -/
@[simp]
theorem mem_determinantWittLatticeSubfunctor {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    {Λ : ProjectiveLattice (WittVector p A.obj) (Localization.Away (p : WittVector p A.obj))
      (Fin n → Localization.Away (p : WittVector p A.obj))} :
    Λ ∈ (determinantWittLatticeSubfunctor p n N).obj A ↔
      Λ.HasDeterminant ((p : WittVector p A.obj) ^ N) :=
  Iff.rfl

variable (p h n)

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
    rw [Functor.whiskerLeft_app, rigidifiedWittLatticeForget_app, hx, Functor.comp_map,
      perfectWittLatticeFunctor_map_apply]
    simp

/-- Every lattice of determinant `p ^ N` has a rigidification locally for the fpqc topology. -/
instance isLocallySurjective_fromPreimage_rigidifiedWittLatticeForget :
    Presheaf.IsLocallySurjective (perfectFpqcTopology.{u} p)
      (Functor.whiskerLeft (unopUnop _)
        ((determinantWittLatticeSubfunctor p n N).fromPreimage
          (rigidifiedWittLatticeForget p h n))) where
  imageSieve_mem {U} Λ := by
    refine GrothendieckTopology.superset_covering _ ?_ <| Presheaf.imageSieve_mem
      (perfectFpqcTopology.{u} p)
      (Functor.whiskerLeft (unopUnop _) (rigidifiedWittLatticeForget p h n)) (U := op U) Λ.val
    intro V g hg
    rw [Presheaf.imageSieve_apply] at hg ⊢
    obtain ⟨x, hx⟩ := hg
    rw [Functor.whiskerLeft_app, Functor.comp_map] at hx
    have hxN : x ∈ ((determinantWittLatticeSubfunctor p n N).preimage
        (rigidifiedWittLatticeForget p h n)).obj V.unop := by
      rw [Subfunctor.preimage_obj, Set.mem_preimage]
      exact hx ▸ (determinantWittLatticeSubfunctor p n N).map _ Λ.property
    have hι := ConcreteCategory.congr_hom (NatTrans.congr_app (Subfunctor.fromPreimage_ι
      (determinantWittLatticeSubfunctor p n N) (rigidifiedWittLatticeForget p h n)) V.unop) ⟨x, hxN⟩
    refine ⟨⟨x, hxN⟩, Subtype.ext ?_⟩
    simpa using hι.trans hx

section Representable

/-- Over the zero ring there is exactly one rigidified lattice of determinant `p ^ N`. -/
private theorem subsingleton_and_nonempty_hasDeterminant (p h n N : ℕ) [Fact p.Prime]
    (A : Type*) [CommRing A] [IsReduced A] [Subsingleton A] :
    Subsingleton {x : RigidifiedWittLattice p h A (Fin n) //
        x.lattice.HasDeterminant ((p : WittVector p A) ^ N)} ∧
      Nonempty {x : RigidifiedWittLattice p h A (Fin n) //
        x.lattice.HasDeterminant ((p : WittVector p A) ^ N)} := by
  have hW : Subsingleton (WittVector p A) := inferInstance
  have hT : Subsingleton (TruncatedWittVector p h A) :=
    (WittVector.truncate_surjective p h A).subsingleton
  refine ⟨⟨fun x y ↦ Subtype.ext <| RigidifiedLattice.ext_of_triv_single
    (Subsingleton.elim _ _) fun j ↦ ?_⟩,
    ⟨.ofGL _ _ 1, ProjectiveLattice.hasDeterminant_iff.mpr
      ⟨(Subsingleton.elim _ _).le, Subsingleton.elim _ _⟩⟩⟩
  exact (Module.subsingleton (TruncatedWittVector p h A) _).elim _ _

variable {p h n}

open scoped Classical in
/-- The ring homomorphisms from `StabilizerPerfection p (Fin n) hNh` to a perfect ring `A` with
`p = 0`, possibly the zero ring, are the rigidified lattices of determinant `p ^ N`. -/
private noncomputable def pointsEquiv (hNh : N < h)
    (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) :
    (StabilizerPerfection p (Fin n) hNh →+* A.obj) ≃
      {x : RigidifiedWittLattice p h A.obj (Fin n) //
        x.lattice.HasDeterminant ((p : WittVector p A.obj) ^ N)} :=
  if hA : Subsingleton A.obj then
    have := (subsingleton_and_nonempty_hasDeterminant p h n N A.obj).1
    have := (subsingleton_and_nonempty_hasDeterminant p h n N A.obj).2
    .ofBijective (fun _ ↦ Classical.arbitrary _)
      ⟨fun _ _ _ ↦ RingHom.ext fun _ ↦ Subsingleton.elim _ _,
        fun _ ↦ ⟨RingHom.mk' 1 fun _ _ ↦ Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  else
    have : Nontrivial A.obj := not_subsingleton_iff_nontrivial.mp hA
    have : CharP A.obj p :=
      (CharP.charP_iff_prime_eq_zero Fact.out).mpr (isPerfectFpAlgebra_iff.mp A.property).2
    have : PerfectRing A.obj p := (isPerfectFpAlgebra_iff.mp A.property).1
    (stabilizerPerfectionEquiv p (Fin n) hNh A.obj).trans
      (RigidifiedWittLattice.stabilizerEquiv p A.obj (Fin n) hNh)

private theorem pointsEquiv_apply (hNh : N < h)
    (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) [CharP A.obj p] [PerfectRing A.obj p]
    (g : StabilizerPerfection p (Fin n) hNh →+* A.obj) :
    pointsEquiv hNh A g = RigidifiedWittLattice.stabilizerEquiv p A.obj (Fin n) hNh
      (stabilizerPerfectionEquiv p (Fin n) hNh A.obj g) := by
  have := CharP.nontrivial_of_char_ne_one (R := A.obj) (Fact.out : p.Prime).ne_one
  rw [pointsEquiv, dite_eq_right (not_subsingleton _), Equiv.trans_apply]

private theorem pointsEquiv_comp (hNh : N < h)
    {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ B)
    (g : StabilizerPerfection p (Fin n) hNh →+* A.obj) :
    (pointsEquiv hNh B (f.hom.hom.comp g)).val = (pointsEquiv hNh A g).val.map f.hom.hom := by
  rcases subsingleton_or_nontrivial B.obj with hB | hB
  · have := (subsingleton_and_nonempty_hasDeterminant p h n N B.obj).1
    exact congrArg Subtype.val (Subsingleton.elim (pointsEquiv hNh B (f.hom.hom.comp g))
      ⟨_, RigidifiedWittLattice.hasDeterminant_lattice_map _ (pointsEquiv hNh A g).property⟩)
  have := f.hom.hom.domain_nontrivial
  obtain ⟨hAp, hA0⟩ := isPerfectFpAlgebra_iff.mp A.property
  obtain ⟨hBp, hB0⟩ := isPerfectFpAlgebra_iff.mp B.property
  have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hA0
  have : CharP B.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hB0
  rw [pointsEquiv_apply, pointsEquiv_apply, RigidifiedWittLattice.map_stabilizerEquiv]
  congr 2
  exact Subtype.ext (coe_stabilizerPerfectionEquiv_comp p (Fin n) hNh f.hom.hom g)

variable (p n) in
/-- The perfect ring representing the rigidified lattices of determinant `p ^ N`: the perfection of
the finitely presented `ZMod p`-algebra `StabilizerModel p (ZMod p) (Fin n) hNh`. -/
noncomputable abbrev rigidifiedWittLatticeRing (hNh : N < h) :
    (isPerfectFpAlgebra.{u} p).FullSubcategory :=
  ⟨.of (ULift.{u} (StabilizerPerfection p (Fin n) hNh)), isPerfectFpAlgebra_iff.mpr
    ⟨ULift.ringEquiv.symm.toMulEquiv.perfectRing p, by
      rw [← map_natCast (ULift.ringEquiv (R := StabilizerPerfection p (Fin n) hNh)).symm,
        ColimitPerfection.natCast_eq_zero, map_zero]⟩⟩

/-- The points of `rigidifiedWittLatticeRing p n hNh` over a perfect ring `A` with `p = 0` are the
ring homomorphisms `StabilizerPerfection p (Fin n) hNh →+* A`. -/
noncomputable def rigidifiedWittLatticeRingHomEquiv (hNh : N < h)
    (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) :
    (rigidifiedWittLatticeRing p n hNh ⟶ A) ≃
      (StabilizerPerfection p (Fin n) hNh →+* A.obj) where
  toFun f := f.hom.hom.comp ULift.ringEquiv.symm.toRingHom
  invFun g := ObjectProperty.homMk (CommRingCat.ofHom (g.comp ULift.ringEquiv.toRingHom))

/-- `rigidifiedWittLatticeRingHomEquiv` forgets the universe lift. -/
@[simp]
theorem rigidifiedWittLatticeRingHomEquiv_apply (hNh : N < h)
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : rigidifiedWittLatticeRing p n hNh ⟶ A)
    (x : StabilizerPerfection p (Fin n) hNh) :
    rigidifiedWittLatticeRingHomEquiv hNh A f x = f.hom.hom (ULift.up x) :=
  (rfl)

/-- `rigidifiedWittLatticeRingHomEquiv` is natural in the perfect ring. -/
theorem rigidifiedWittLatticeRingHomEquiv_comp (hNh : N < h)
    {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : rigidifiedWittLatticeRing p n hNh ⟶ A)
    (g : A ⟶ B) : rigidifiedWittLatticeRingHomEquiv hNh B (f ≫ g) =
      g.hom.hom.comp (rigidifiedWittLatticeRingHomEquiv hNh A f) := by
  ext x
  simp

variable (p n) in
/-- **The rigidified lattices of determinant `p ^ N` form the perfection of an affine scheme of
finite type.** For `N < h`, the functor of finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ` of
determinant `p ^ N` with a trivialization of their reduction over `W_h(A)`, on perfect rings `A`
with `p = 0`, is represented by the perfection of a finitely presented `ZMod p`-algebra. -/
noncomputable def rigidifiedWittLatticeCorepresentableBy (hNh : N < h) :
    ((determinantWittLatticeSubfunctor.{u} p n N).preimage
      (rigidifiedWittLatticeForget p h n)).toFunctor.CorepresentableBy
        (rigidifiedWittLatticeRing p n hNh) where
  homEquiv {A} := (rigidifiedWittLatticeRingHomEquiv hNh A).trans (pointsEquiv hNh A)
  homEquiv_comp f g := Subtype.ext <|
    (congrArg (fun x ↦ (pointsEquiv hNh _ x).val)
      (rigidifiedWittLatticeRingHomEquiv_comp hNh g f)).trans (pointsEquiv_comp hNh f _)

/-- Over a perfect ring `A` of characteristic `p`, the rigidified lattice of a point of
`rigidifiedWittLatticeRing p n hNh` is the lattice of the corresponding pair `(A, γ)` of matrices
over `W_h(A)`. -/
theorem coe_rigidifiedWittLatticeCorepresentableBy_homEquiv (hNh : N < h)
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory} [CharP A.obj p] [PerfectRing A.obj p]
    (f : rigidifiedWittLatticeRing p n hNh ⟶ A) :
    ((rigidifiedWittLatticeCorepresentableBy p n hNh).homEquiv f).val =
      (RigidifiedWittLattice.stabilizerEquiv p A.obj (Fin n) hNh
        (stabilizerPerfectionEquiv p (Fin n) hNh A.obj
          (rigidifiedWittLatticeRingHomEquiv hNh A f))).val :=
  congrArg Subtype.val (pointsEquiv_apply hNh A _)

end Representable

end TauCeti.AffineGrassmannian
