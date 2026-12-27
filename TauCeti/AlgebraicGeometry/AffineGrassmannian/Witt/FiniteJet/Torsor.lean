/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.FiniteJet.Functor
import TauCeti.Algebra.Category.Ring.WittVector
import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes
import TauCeti.CategoryTheory.Sites.KernelPair
import TauCeti.CategoryTheory.Subfunctor.Image
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Functor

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
* `TauCeti.AffineGrassmannian.truncatedWittGLEquiv`: its value at `A` is the matrix group
  `GL_n(W_h(A))`.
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

open CategoryTheory Matrix MulOpposite
open scoped TruncatedWittVector WittVector

namespace TauCeti.AffineGrassmannian

universe u

variable (p : ℕ) [Fact p.Prime] (h n : ℕ)

/-! ### The group `GL_n(W_h)` -/

/-- The functor of groups `A ↦ GL_n(W_h(A))` on perfect rings with `p = 0`: the group of `h`-jets of
the positive loop group of `GL_n`. Its values are identified with the matrix groups by
`truncatedWittGLEquiv`. -/
noncomputable def truncatedWittGL :
    (isPerfectFpAlgebra.{u} p).FullSubcategory ⥤ GrpCat.{u} :=
  (isPerfectFpAlgebra p).ι ⋙ CommRingCat.truncatedWittVector p h ⋙
    forget₂ CommRingCat RingCat ⋙ forget₂ RingCat SemiRingCat ⋙ generalLinearGroupFunctor (Fin n)

variable {p h n}

/-- The value of `truncatedWittGL p h n` at `A` is the group `GL_n(W_h(A))`. -/
noncomputable def truncatedWittGLEquiv (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) :
    (truncatedWittGL p h n).obj A ≃* GL (Fin n) (TruncatedWittVector p h A.obj) :=
  (generalLinearGroupFunctorObjIso (Fin n) (.of (TruncatedWittVector p h A.obj))).groupIsoToMulEquiv

/-- A ring map acts on `GL_n(W_h)` by acting on the Witt coordinates of the entries. -/
@[simp]
theorem truncatedWittGLEquiv_map_apply {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    (f : A ⟶ B) (γ : (truncatedWittGL p h n).obj A) :
    truncatedWittGLEquiv B ((truncatedWittGL p h n).map f γ) =
      GeneralLinearGroup.map (TruncatedWittVector.map h f.hom.hom) (truncatedWittGLEquiv A γ) :=
  -- By definition `truncatedWittGL` is a composite with `generalLinearGroupFunctor`.
  generalLinearGroupFunctor_map_objIso_hom (Fin n)
    (SemiRingCat.ofHom (TruncatedWittVector.map h f.hom.hom)) γ

/-- `truncatedWittGLEquiv_map_apply` for the inverse identification. -/
@[simp]
theorem truncatedWittGL_map_truncatedWittGLEquiv_symm_apply
    {A B : (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ B)
    (γ : GL (Fin n) (TruncatedWittVector p h A.obj)) :
    (truncatedWittGL p h n).map f ((truncatedWittGLEquiv A).symm γ) =
      (truncatedWittGLEquiv B).symm
        (GeneralLinearGroup.map (TruncatedWittVector.map h f.hom.hom) γ) :=
  (truncatedWittGLEquiv B).injective (by simp)

section Representable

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
    (truncatedWittGL.{u} p h n ⋙ forget GrpCat).CorepresentableBy (truncatedWittGLRing p n hh) :=
  corepresentableByUliftPerfectFpAlgebra _
    (fun A _ ↦ ⟨(truncatedWittGLEquiv A).subsingleton, ⟨(1 : (truncatedWittGL p h n).obj A)⟩⟩)
    (fun A _ _ ↦ (detLocusPerfectionEquiv p (Fin n) hh A.obj).trans <|
      (detLocusZeroEquiv (Fin n) _).trans (truncatedWittGLEquiv A).symm.toEquiv)
    fun {A B} _ _ _ _ f g ↦ (truncatedWittGLEquiv B).injective <| by
      ext i j : 2
      simp [coe_detLocusPerfectionEquiv_comp]

/-- Over a perfect ring `A` of characteristic `p`, the matrix over `W_h(A)` of a point of
`truncatedWittGLRing p n hh` is the corresponding matrix in the determinant locus for `N = 0`. -/
theorem coe_truncatedWittGLCorepresentableBy_homEquiv (hh : 0 < h)
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory} [CharP A.obj p] [PerfectRing A.obj p]
    (f : truncatedWittGLRing p n hh ⟶ A) :
    (truncatedWittGLEquiv A ((truncatedWittGLCorepresentableBy p n hh).homEquiv f)).val =
      (detLocusPerfectionEquiv p (Fin n) hh A.obj (uliftPerfectFpAlgebraHomEquiv _ _ A f)).val := by
  rw [truncatedWittGLCorepresentableBy, corepresentableByUliftPerfectFpAlgebra_homEquiv]
  simp

end Representable

/-! ### The action on rigidified lattices -/

variable (p h n) in
/-- The right action of `GL_n(W_h)` on rigidified lattices by change of the trivialization, as a map
of functors. -/
noncomputable def rigidifiedWittLatticeSMul :
    FunctorToTypes.prod (rigidifiedWittLatticeFunctor.{u} p h n)
      (truncatedWittGL p h n ⋙ forget GrpCat) ⟶ rigidifiedWittLatticeFunctor p h n where
  app A := ↾fun x ↦ op (truncatedWittGLEquiv A x.2) • x.1
  naturality A B f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    -- After rewriting with `FunctorToTypes.prod_map`, `simp` cannot evaluate the composite at `x`,
    -- because the values of `FunctorToTypes.prod` are types of pairs only after unfolding it.
    change op (truncatedWittGLEquiv B ((truncatedWittGL p h n).map f x.2)) • x.1.map f.hom.hom =
      (op (truncatedWittGLEquiv A x.2) • x.1).map f.hom.hom
    rw [truncatedWittGLEquiv_map_apply, RigidifiedWittLattice.map_op_smul]

/-- `rigidifiedWittLatticeSMul` sends `(x, γ)` to `x` with its trivialization changed by `γ`. -/
-- This describes the component, as Mathlib's `FunctorToTypes.prod.fst_app` does. `simp` could not
-- apply a version for the value at `(x, γ)`, because the type of the argument is a type of pairs
-- only after unfolding `FunctorToTypes.prod`.
@[simp]
theorem rigidifiedWittLatticeSMul_app (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) :
    (rigidifiedWittLatticeSMul p h n).app A =
      ↾fun x ↦ op (truncatedWittGLEquiv A x.2) • x.1 :=
  (rfl)

variable (p h n) in
/-- Changing the trivialization does not change the lattice. -/
@[reassoc (attr := simp)]
theorem rigidifiedWittLatticeSMul_comp_rigidifiedWittLatticeForget :
    rigidifiedWittLatticeSMul.{u} p h n ≫ rigidifiedWittLatticeForget p h n =
      FunctorToTypes.prod.fst ≫ rigidifiedWittLatticeForget p h n := by
  ext A : 2
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  simp

variable (p h n) in
/-- **Rigidified lattices form a torsor under `GL_n(W_h)`.** The square of `(x, γ) ↦ x`,
`(x, γ) ↦ x γ` and the two forgetful maps to the functor of lattices is a pullback: two
rigidifications of a lattice over `W(A)` differ by a unique element of `GL_n(W_h(A))`. -/
theorem isPullback_rigidifiedWittLatticeSMul :
    IsPullback FunctorToTypes.prod.fst (rigidifiedWittLatticeSMul.{u} p h n)
      (rigidifiedWittLatticeForget p h n) (rigidifiedWittLatticeForget p h n) := by
  refine FunctorToTypes.isPullback_prod_fst_of_existsUnique
    (rigidifiedWittLatticeSMul_comp_rigidifiedWittLatticeForget p h n).symm fun A x y hxy ↦ ?_
  rw [rigidifiedWittLatticeForget_app, rigidifiedWittLatticeForget_app] at hxy
  simpa using (truncatedWittGLEquiv A).bijective.existsUnique_iff.mp
    (RigidifiedLattice.existsUnique_op_smul_eq_iff.mpr hxy)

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

/-- A rigidified lattice lies over `U` exactly when it does after changing its trivialization. -/
theorem op_smul_mem_preimage_rigidifiedWittLatticeForget_iff
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory} {x : RigidifiedWittLattice p h A.obj (Fin n)}
    {γ : GL (Fin n) (TruncatedWittVector p h A.obj)} :
    op γ • x ∈ (U.preimage (rigidifiedWittLatticeForget p h n)).obj A ↔
      x ∈ (U.preimage (rigidifiedWittLatticeForget p h n)).obj A := by
  rw [mem_preimage_rigidifiedWittLatticeForget, mem_preimage_rigidifiedWittLatticeForget,
    RigidifiedLattice.lattice_op_smul]

/-- The right action of `GL_n(W_h)` on the rigidified lattices whose lattice lies in a subfunctor
`U`, for instance in the bounded piece of the lattices of determinant `p ^ N`. -/
noncomputable def rigidifiedWittLatticeSMulPreimage :
    FunctorToTypes.prod (U.preimage (rigidifiedWittLatticeForget p h n)).toFunctor
      (truncatedWittGL p h n ⋙ forget GrpCat) ⟶
        (U.preimage (rigidifiedWittLatticeForget p h n)).toFunctor where
  app A := ↾fun x ↦ ⟨op (truncatedWittGLEquiv A x.2) • x.1.val,
    (op_smul_mem_preimage_rigidifiedWittLatticeForget_iff h U).mpr x.1.property⟩
  -- On the underlying rigidified lattices this is the naturality of `rigidifiedWittLatticeSMul`.
  naturality A B f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact ConcreteCategory.congr_hom ((rigidifiedWittLatticeSMul p h n).naturality f)
      ((x.1.val, x.2) : RigidifiedWittLattice p h A.obj (Fin n) × (truncatedWittGL p h n).obj A)

/-- `rigidifiedWittLatticeSMulPreimage` sends `(x, γ)` to `x` with its trivialization changed by
`γ`. -/
-- This describes the component for the same reason as `rigidifiedWittLatticeSMul_app`.
@[simp]
theorem rigidifiedWittLatticeSMulPreimage_app
    (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) :
    (rigidifiedWittLatticeSMulPreimage h U).app A =
      ↾fun x ↦ ⟨op (truncatedWittGLEquiv A x.2) • x.1.val,
        (op_smul_mem_preimage_rigidifiedWittLatticeForget_iff h U).mpr x.1.property⟩ :=
  (rfl)

/-- Changing the trivialization of a rigidified lattice over `U` does not change the lattice. -/
@[reassoc (attr := simp)]
theorem rigidifiedWittLatticeSMulPreimage_comp_fromPreimage :
    rigidifiedWittLatticeSMulPreimage h U ≫ U.fromPreimage (rigidifiedWittLatticeForget p h n) =
      FunctorToTypes.prod.fst ≫ U.fromPreimage (rigidifiedWittLatticeForget p h n) := by
  ext A : 2
  refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, Subfunctor.coe_fromPreimage_app_apply,
    Subfunctor.coe_fromPreimage_app_apply]
  simp

/-- **The torsor of rigidified lattices over a piece of the affine Grassmannian.** For a subfunctor
`U` of the functor of lattices, for instance the bounded piece of the lattices of determinant
`p ^ N`, the square of `(x, γ) ↦ x`, `(x, γ) ↦ x γ` and the two forgetful maps to `U` is a
pullback. -/
theorem isPullback_rigidifiedWittLatticeSMulPreimage :
    IsPullback FunctorToTypes.prod.fst (rigidifiedWittLatticeSMulPreimage h U)
      (U.fromPreimage (rigidifiedWittLatticeForget p h n))
      (U.fromPreimage (rigidifiedWittLatticeForget p h n)) := by
  refine FunctorToTypes.isPullback_prod_fst_of_existsUnique
    (rigidifiedWittLatticeSMulPreimage_comp_fromPreimage h U).symm fun A x y hxy ↦ ?_
  rw [Subtype.ext_iff, Subfunctor.coe_fromPreimage_app_apply, Subfunctor.coe_fromPreimage_app_apply,
    rigidifiedWittLatticeForget_app, rigidifiedWittLatticeForget_app] at hxy
  simpa [Subtype.ext_iff] using (truncatedWittGLEquiv A).bijective.existsUnique_iff.mp
    (RigidifiedLattice.existsUnique_op_smul_eq_iff.mpr hxy)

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
