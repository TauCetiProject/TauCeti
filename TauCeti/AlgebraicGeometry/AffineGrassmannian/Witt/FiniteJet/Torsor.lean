/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FiniteJet.Functor
import TauCeti.CategoryTheory.Sites.KernelPair

/-!
# The Witt vector affine Grassmannian as a quotient by `GL_n(W_h)`

A rigidified lattice over a perfect ring `A` with `p = 0` is a finite projective `W(A)`-lattice in
`W(A)[1/p]ⁿ` with a trivialization of its reduction over the truncated Witt vectors `W_h(A)`. The
group `GL_n(W_h(A))` acts on the right by changing the trivialization. This file shows that
rigidified lattices form a torsor over the functor of lattices under the functor of groups
`A ↦ GL_n(W_h(A))`, and deduces that the functor of lattices is their quotient.

In detail, two rigidifications of a lattice differ by a unique element of `GL_n(W_h(A))`, which says
that `(x, γ) ↦ (x, x γ)` identifies `X × GL_n(W_h)` with `X ×_Gr X`, where `X` is the functor of
rigidified lattices and `Gr` that of lattices. The map `X → Gr` which forgets the trivialization is
locally surjective for the fpqc topology
(`TauCeti.AffineGrassmannian.isLocallySurjective_rigidifiedWittLatticeForget`). So a map from `X` to
an fpqc sheaf which is invariant under `GL_n(W_h)` factors uniquely through `Gr`.

The same holds over every subfunctor `U` of `Gr`. The main example is the bounded piece `Gr_N` of
the lattices of determinant `p ^ N`. It is an fpqc sheaf
(`TauCeti.AffineGrassmannian.isSheaf_determinantWittLatticeSubfunctor`). For `N < h` the rigidified
lattices over `Gr_N` are represented by the perfection of a finitely presented `𝔽_p`-algebra
(`TauCeti.AffineGrassmannian.rigidifiedWittLatticeCorepresentableBy`), and so is the group
`GL_n(W_h)` for `0 < h`. This presents `Gr_N` as the quotient of a perfect affine scheme by the
free action of a perfect affine group scheme, both perfections of schemes of finite type
over `𝔽_p`.

## Main definitions

* `TauCeti.AffineGrassmannian.truncatedWittGL p h n`: the functor of groups `A ↦ GL_n(W_h(A))` on
  perfect rings with `p = 0`.
* `TauCeti.AffineGrassmannian.truncatedWittGLCorepresentableBy`: it is represented by the perfection
  of a finitely presented `𝔽_p`-algebra.
* `TauCeti.AffineGrassmannian.rigidifiedWittLatticeSMul`,
  `TauCeti.AffineGrassmannian.rigidifiedWittLatticeSMulPreimage`: the action of `GL_n(W_h)` on
  rigidified lattices, and on those over a subfunctor of the functor of lattices.

## Main results

* `TauCeti.AffineGrassmannian.isPullback_rigidifiedWittLatticeSMul`,
  `TauCeti.AffineGrassmannian.isPullback_rigidifiedWittLatticeSMulPreimage`:
  `X × GL_n(W_h) ≅ X ×_Gr X`, and the same over a subfunctor.
* `TauCeti.AffineGrassmannian.existsUnique_rigidifiedWittLatticeForget_comp_eq`,
  `TauCeti.AffineGrassmannian.existsUnique_fromPreimage_rigidifiedWittLatticeForget_comp_eq`: maps
  to an fpqc sheaf which are invariant under `GL_n(W_h)` factor uniquely through the lattices.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §1.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §8.
-/

public section

open CategoryTheory Limits Matrix MulOpposite
open scoped TruncatedWittVector WittVector

namespace TauCeti.AffineGrassmannian

universe u

variable (p : ℕ) [Fact p.Prime] (h n : ℕ)

/-! ### The group `GL_n(W_h)` -/

/-- The functor of groups `A ↦ GL_n(W_h(A))` on perfect rings with `p = 0`: the group of `h`-jets of
the positive loop group of `GL_n`. -/
@[expose] noncomputable def truncatedWittGL :
    (isPerfectFpAlgebra.{u} p).FullSubcategory ⥤ GrpCat.{u} where
  obj A := .of (GL (Fin n) (TruncatedWittVector p h A.obj))
  map f := GrpCat.ofHom (GeneralLinearGroup.map (TruncatedWittVector.map h f.hom.hom))
  map_id A := by
    ext1
    simp [TruncatedWittVector.map_id]
  map_comp f g := by
    ext1
    simp [TruncatedWittVector.map_comp]

variable {p h n}

/-- A ring map acts on `GL_n(W_h)` by acting on the Witt coordinates of the entries. -/
@[simp]
theorem truncatedWittGL_map_apply {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ B)
    (γ : GL (Fin n) (TruncatedWittVector p h A.obj)) :
    dsimp% (truncatedWittGL p h n).map f γ =
      GeneralLinearGroup.map (TruncatedWittVector.map h f.hom.hom) γ :=
  (rfl)

section Representable

open scoped Classical in
/-- The ring homomorphisms from the coordinate ring of the determinant locus for `N = 0` to a
perfect ring `A` with `p = 0`, possibly the zero ring, are the elements of `GL_n(W_h(A))`. -/
private noncomputable def glPointsEquiv (hh : 0 < h)
    (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) :
    (DetLocusPerfection p (Fin n) hh →+* A.obj) ≃ GL (Fin n) (TruncatedWittVector p h A.obj) :=
  if hA : Subsingleton A.obj then
    have : Subsingleton (TruncatedWittVector p h A.obj) :=
      (WittVector.truncate_surjective p h A.obj).subsingleton
    have : Unique (DetLocusPerfection p (Fin n) hh →+* A.obj) :=
      { default := RingHom.mk' 1 fun _ _ ↦ Subsingleton.elim _ _
        uniq := fun _ ↦ RingHom.ext fun _ ↦ Subsingleton.elim _ _ }
    .ofUnique _ _
  else
    have : Nontrivial A.obj := not_subsingleton_iff_nontrivial.mp hA
    have : CharP A.obj p :=
      (CharP.charP_iff_prime_eq_zero Fact.out).mpr (isPerfectFpAlgebra_iff.mp A.property).2
    have : PerfectRing A.obj p := (isPerfectFpAlgebra_iff.mp A.property).1
    (detLocusPerfectionEquiv p (Fin n) hh A.obj).trans (detLocusZeroEquiv (Fin n) _)

private theorem glPointsEquiv_apply (hh : 0 < h)
    (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) [CharP A.obj p] [PerfectRing A.obj p]
    (g : DetLocusPerfection p (Fin n) hh →+* A.obj) :
    glPointsEquiv hh A g =
      detLocusZeroEquiv (Fin n) _ (detLocusPerfectionEquiv p (Fin n) hh A.obj g) := by
  have := CharP.nontrivial_of_char_ne_one (R := A.obj) (Fact.out : p.Prime).ne_one
  rw [glPointsEquiv, dite_eq_right (not_subsingleton _), Equiv.trans_apply]

private theorem glPointsEquiv_comp (hh : 0 < h)
    {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ B)
    (g : DetLocusPerfection p (Fin n) hh →+* A.obj) :
    glPointsEquiv hh B (f.hom.hom.comp g) =
      GeneralLinearGroup.map (TruncatedWittVector.map h f.hom.hom) (glPointsEquiv hh A g) := by
  rcases subsingleton_or_nontrivial B.obj with hB | hB
  · have : Subsingleton (TruncatedWittVector p h B.obj) :=
      (WittVector.truncate_surjective p h B.obj).subsingleton
    exact Subsingleton.elim _ _
  have := f.hom.hom.domain_nontrivial
  obtain ⟨hAp, hA0⟩ := isPerfectFpAlgebra_iff.mp A.property
  obtain ⟨hBp, hB0⟩ := isPerfectFpAlgebra_iff.mp B.property
  have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hA0
  have : CharP B.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hB0
  rw [glPointsEquiv_apply, glPointsEquiv_apply]
  ext i j : 2
  simp [coe_detLocusPerfectionEquiv_comp]

variable (p n) in
/-- The perfect ring representing `GL_n(W_h)`: the perfection of the finitely presented
`ZMod p`-algebra `DetLocusModel p (ZMod p) (Fin n) hh`, whose points are the matrices over `W_h`
with invertible determinant. -/
noncomputable abbrev truncatedWittGLRing (hh : 0 < h) :
    (isPerfectFpAlgebra.{u} p).FullSubcategory :=
  uliftPerfectFpAlgebra.{0, u} (DetLocusPerfection p (Fin n) hh)
    (isPerfectFpAlgebra_iff.mpr ⟨inferInstance, ColimitPerfection.natCast_eq_zero⟩)

variable (p n) in
/-- **The group `GL_n(W_h)` is the perfection of an affine scheme of finite type.** For `0 < h`, the
functor `A ↦ GL_n(W_h(A))` on perfect rings `A` with `p = 0` is represented by the perfection of a
finitely presented `ZMod p`-algebra. -/
noncomputable def truncatedWittGLCorepresentableBy (hh : 0 < h) :
    (truncatedWittGL.{u} p h n ⋙ forget GrpCat).CorepresentableBy (truncatedWittGLRing p n hh) where
  homEquiv {A} := (uliftPerfectFpAlgebraHomEquiv _ _ A).trans (glPointsEquiv hh A)
  homEquiv_comp f g :=
    (congrArg (glPointsEquiv hh _) (uliftPerfectFpAlgebraHomEquiv_comp g f)).trans
      (glPointsEquiv_comp hh f _)

/-- Over a perfect ring `A` of characteristic `p`, the matrix over `W_h(A)` of a point of
`truncatedWittGLRing p n hh` is the corresponding matrix in the determinant locus for `N = 0`. -/
theorem coe_truncatedWittGLCorepresentableBy_homEquiv (hh : 0 < h)
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory} [CharP A.obj p] [PerfectRing A.obj p]
    (f : truncatedWittGLRing p n hh ⟶ A) :
    ((truncatedWittGLCorepresentableBy p n hh).homEquiv f : GL (Fin n) _).val =
      (detLocusPerfectionEquiv p (Fin n) hh A.obj (uliftPerfectFpAlgebraHomEquiv _ _ A f)).val :=
  (congrArg Units.val (glPointsEquiv_apply hh A _)).trans (coe_detLocusZeroEquiv_apply _)

end Representable

/-! ### The action on rigidified lattices -/

variable (p h n) in
/-- The right action of `GL_n(W_h)` on rigidified lattices by change of the trivialization, as a map
of functors. -/
noncomputable def rigidifiedWittLatticeSMul :
    FunctorToTypes.prod (rigidifiedWittLatticeFunctor.{u} p h n)
      (truncatedWittGL p h n ⋙ forget GrpCat) ⟶ rigidifiedWittLatticeFunctor p h n where
  app A := ↾fun x ↦ (op x.2 : (GL (Fin n) (TruncatedWittVector p h A.obj))ᵐᵒᵖ) • x.1
  naturality A B f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (RigidifiedWittLattice.map_op_smul f.hom.hom x.2 x.1).symm

/-- `rigidifiedWittLatticeSMul` sends `(x, γ)` to `x` with its trivialization changed by `γ`. -/
@[simp]
theorem rigidifiedWittLatticeSMul_app {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    (x : RigidifiedWittLattice p h A.obj (Fin n)) (γ : GL (Fin n) (TruncatedWittVector p h A.obj)) :
    dsimp% (rigidifiedWittLatticeSMul p h n).app A (x, γ) = op γ • x :=
  (rfl)

variable (p h n) in
/-- Changing the trivialization does not change the lattice. -/
@[reassoc (attr := simp)]
theorem rigidifiedWittLatticeSMul_comp_forget :
    rigidifiedWittLatticeSMul.{u} p h n ≫ rigidifiedWittLatticeForget p h n =
      FunctorToTypes.prod.fst ≫ rigidifiedWittLatticeForget p h n := by
  ext A : 2
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [rigidifiedWittLatticeForget_app, rigidifiedWittLatticeForget_app]
  exact RigidifiedLattice.lattice_op_smul x.2 x.1

variable (p h n) in
/-- **Rigidified lattices form a torsor under `GL_n(W_h)`.** The square of `(x, γ) ↦ x`,
`(x, γ) ↦ x γ` and the two forgetful maps to the functor of lattices is a pullback: two
rigidifications of a lattice over `W(A)` differ by a unique element of `GL_n(W_h(A))`. -/
theorem isPullback_rigidifiedWittLatticeSMul :
    IsPullback FunctorToTypes.prod.fst (rigidifiedWittLatticeSMul.{u} p h n)
      (rigidifiedWittLatticeForget p h n) (rigidifiedWittLatticeForget p h n) := by
  refine IsPullback.of_forall_isPullback_app fun A ↦ (Types.isPullback_iff _ _ _ _).mpr
    ⟨?_, ?_, ?_⟩
  · exact NatTrans.congr_app (rigidifiedWittLatticeSMul_comp_forget p h n).symm A
  · rintro ⟨x, γ⟩ ⟨x', γ'⟩ ⟨h₁, h₂⟩
    obtain rfl : x = x' := h₁
    exact congrArg (Prod.mk x) (RigidifiedLattice.op_smul_eq_op_smul_iff.mp h₂)
  · intro x y hxy
    rw [rigidifiedWittLatticeForget_app, rigidifiedWittLatticeForget_app] at hxy
    obtain ⟨γ, hγ, -⟩ := RigidifiedLattice.existsUnique_op_smul_eq_iff.mpr hxy
    exact ⟨(x, γ), rfl, hγ⟩

/-- **The Witt vector affine Grassmannian is the quotient of the rigidified lattices by
`GL_n(W_h)`.** A map from the functor of rigidified lattices to an fpqc sheaf `H` which is invariant
under `GL_n(W_h)` factors uniquely through the functor of lattices. -/
theorem existsUnique_rigidifiedWittLatticeForget_comp_eq
    {H : (isPerfectFpAlgebra.{u} p).FullSubcategoryᵒᵖᵒᵖ ⥤ Type u}
    (hH : Presieve.IsSheaf (perfectFpqcTopology p) H)
    (φ : unopUnop _ ⋙ rigidifiedWittLatticeFunctor p h n ⟶ H)
    (hφ : Functor.whiskerLeft (unopUnop _) FunctorToTypes.prod.fst ≫ φ =
      Functor.whiskerLeft (unopUnop _) (rigidifiedWittLatticeSMul p h n) ≫ φ) :
    ∃! ψ : unopUnop _ ⋙ perfectWittLatticeFunctor p n ⟶ H,
      Functor.whiskerLeft (unopUnop _) (rigidifiedWittLatticeForget p h n) ≫ ψ = φ := by
  have sq := (isPullback_rigidifiedWittLatticeSMul p h n).map
    ((Functor.whiskeringLeft _ _ (Type u)).obj (unopUnop (isPerfectFpAlgebra p).FullSubcategory))
  simp only [Functor.whiskeringLeft_obj_map] at sq
  exact hH.existsUnique_comp_eq_of_isKernelPair sq φ hφ

section Subfunctor

variable (h) (U : Subfunctor (perfectWittLatticeFunctor.{u} p n))

/-- A rigidified lattice lies over `U` exactly when its lattice lies in `U`. -/
theorem mem_preimage_rigidifiedWittLatticeForget {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    {x : RigidifiedWittLattice p h A.obj (Fin n)} :
    x ∈ (U.preimage (rigidifiedWittLatticeForget p h n)).obj A ↔ x.lattice ∈ U.obj A := by
  rw [Subfunctor.preimage_obj, Set.mem_preimage, rigidifiedWittLatticeForget_app]

/-- Changing the trivialization preserves the rigidified lattices which lie over `U`. -/
theorem op_smul_mem_preimage_rigidifiedWittLatticeForget
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory} {x : RigidifiedWittLattice p h A.obj (Fin n)}
    {γ : GL (Fin n) (TruncatedWittVector p h A.obj)} :
    op γ • x ∈ (U.preimage (rigidifiedWittLatticeForget p h n)).obj A ↔
      x ∈ (U.preimage (rigidifiedWittLatticeForget p h n)).obj A := by
  rw [mem_preimage_rigidifiedWittLatticeForget, mem_preimage_rigidifiedWittLatticeForget,
    RigidifiedLattice.lattice_op_smul]

/-- The map from the rigidified lattices over `U` to `U` forgets the trivialization. -/
theorem coe_fromPreimage_rigidifiedWittLatticeForget_app
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    (x : (U.preimage (rigidifiedWittLatticeForget p h n)).toFunctor.obj A) :
    ((U.fromPreimage (rigidifiedWittLatticeForget p h n)).app A x).val =
      RigidifiedLattice.lattice x.val :=
  rigidifiedWittLatticeForget_app p h n x.val

/-- The right action of `GL_n(W_h)` on the rigidified lattices whose lattice lies in a subfunctor
`U`, for instance in the bounded piece of the lattices of determinant `p ^ N`. -/
noncomputable def rigidifiedWittLatticeSMulPreimage :
    FunctorToTypes.prod (U.preimage (rigidifiedWittLatticeForget p h n)).toFunctor
      (truncatedWittGL p h n ⋙ forget GrpCat) ⟶
        (U.preimage (rigidifiedWittLatticeForget p h n)).toFunctor where
  app A := ↾fun x ↦ ⟨(op x.2 : (GL (Fin n) (TruncatedWittVector p h A.obj))ᵐᵒᵖ) • x.1.val,
    (op_smul_mem_preimage_rigidifiedWittLatticeForget h U).mpr x.1.property⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
    (RigidifiedWittLattice.map_op_smul f.hom.hom x.2 x.1.val).symm

/-- `rigidifiedWittLatticeSMulPreimage` sends `(x, γ)` to `x` with its trivialization changed by
`γ`. -/
theorem coe_rigidifiedWittLatticeSMulPreimage_app
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    (x : (U.preimage (rigidifiedWittLatticeForget p h n)).toFunctor.obj A)
    (γ : GL (Fin n) (TruncatedWittVector p h A.obj)) :
    ((rigidifiedWittLatticeSMulPreimage h U).app A (x, γ)).val = op γ • x.val :=
  (rfl)

/-- **The torsor of rigidified lattices over a piece of the affine Grassmannian.** For a subfunctor
`U` of the functor of lattices, for instance the bounded piece of the lattices of determinant
`p ^ N`, the square of `(x, γ) ↦ x`, `(x, γ) ↦ x γ` and the two forgetful maps to `U` is a
pullback. -/
theorem isPullback_rigidifiedWittLatticeSMulPreimage :
    IsPullback FunctorToTypes.prod.fst (rigidifiedWittLatticeSMulPreimage h U)
      (U.fromPreimage (rigidifiedWittLatticeForget p h n))
      (U.fromPreimage (rigidifiedWittLatticeForget p h n)) := by
  refine IsPullback.of_forall_isPullback_app fun A ↦ (Types.isPullback_iff _ _ _ _).mpr
    ⟨?_, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact (coe_fromPreimage_rigidifiedWittLatticeForget_app h U x.1).trans <|
      (RigidifiedLattice.lattice_op_smul x.2 x.1.val).symm.trans
        (coe_fromPreimage_rigidifiedWittLatticeForget_app h U
          ((rigidifiedWittLatticeSMulPreimage h U).app A x)).symm
  · rintro ⟨x, γ⟩ ⟨x', γ'⟩ ⟨h₁, h₂⟩
    obtain rfl : x = x' := h₁
    exact congrArg (Prod.mk x) (RigidifiedLattice.op_smul_eq_op_smul_iff.mp congr($(h₂).val))
  · intro x y hxy
    have h' := congrArg Subtype.val hxy
    rw [coe_fromPreimage_rigidifiedWittLatticeForget_app,
      coe_fromPreimage_rigidifiedWittLatticeForget_app] at h'
    obtain ⟨γ, hγ, -⟩ := RigidifiedLattice.existsUnique_op_smul_eq_iff.mpr h'
    exact ⟨(x, γ), rfl, Subtype.ext hγ⟩

/-- **A piece of the Witt vector affine Grassmannian is the quotient of its rigidified lattices by
`GL_n(W_h)`.** Let `U` be a subfunctor of the functor of lattices, for instance the bounded piece of
the lattices of determinant `p ^ N`, which is itself an fpqc sheaf. A map from the rigidified
lattices over `U` to an fpqc sheaf `H` which is invariant under `GL_n(W_h)` factors uniquely through
`U`. -/
theorem existsUnique_fromPreimage_rigidifiedWittLatticeForget_comp_eq
    {H : (isPerfectFpAlgebra.{u} p).FullSubcategoryᵒᵖᵒᵖ ⥤ Type u}
    (hH : Presieve.IsSheaf (perfectFpqcTopology p) H)
    (φ : unopUnop _ ⋙ (U.preimage (rigidifiedWittLatticeForget p h n)).toFunctor ⟶ H)
    (hφ : Functor.whiskerLeft (unopUnop _) FunctorToTypes.prod.fst ≫ φ =
      Functor.whiskerLeft (unopUnop _) (rigidifiedWittLatticeSMulPreimage h U) ≫ φ) :
    ∃! ψ : unopUnop _ ⋙ U.toFunctor ⟶ H,
      Functor.whiskerLeft (unopUnop _) (U.fromPreimage (rigidifiedWittLatticeForget p h n)) ≫ ψ =
        φ := by
  have sq := (isPullback_rigidifiedWittLatticeSMulPreimage h U).map
    ((Functor.whiskeringLeft _ _ (Type u)).obj (unopUnop (isPerfectFpAlgebra p).FullSubcategory))
  simp only [Functor.whiskeringLeft_obj_map] at sq
  exact hH.existsUnique_comp_eq_of_isKernelPair sq φ hφ

end Subfunctor

end TauCeti.AffineGrassmannian
