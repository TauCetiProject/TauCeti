/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.AlgebraicTopology.DoldKan.Cosimplicial.Projector

/-!
# The normalized cochain complex of a cosimplicial module

A cochain of degree `n` of a cosimplicial module `X` is *normalized* when every codegeneracy
`X.σ i : Xⁿ → Xⁿ⁻¹` kills it. For the cosimplicial module of functions `Gⁿ → M` on a group, whose
codegeneracies insert the identity element, these are the functions that vanish as soon as one
argument is the identity: the normalized cochains of group cohomology.

The alternating sum of the cofaces preserves the normalized cochains, which therefore form a
subcomplex `X.normalizedCochainComplex` of the alternating coface map complex of `X`. The
inclusion is a homotopy equivalence, hence a quasi-isomorphism: the normalized cochains compute
the same cohomology. The homotopy inverse is the Dold–Kan projector
`AlgebraicTopology.AlternatingCofaceMapComplex.PInfty X`, whose image in each degree is the
submodule of normalized cochains.

Elementwise, every cocycle is cohomologous to a normalized one, and a normalized cocycle that is
a coboundary is the coboundary of a normalized cochain. This is the form in which normalization
is used: in the classification of group extensions by `H²`, sections are chosen to preserve the
identity, and their factor sets are normalized cocycles.

## Main declarations

* `CategoryTheory.CosimplicialObject.normalizedCochains`: the submodule of normalized cochains.
* `CategoryTheory.CosimplicialObject.PInfty_f_apply_eq_self_iff`: the normalized cochains are the
  fixed points of the Dold–Kan projector.
* `CategoryTheory.CosimplicialObject.normalizedCochainComplex`: the normalized cochain complex.
* `CategoryTheory.CosimplicialObject.homotopyEquivNormalizedCochainComplex`: its inclusion in the
  alternating coface map complex is a homotopy equivalence.
* `CategoryTheory.CosimplicialObject.exists_objD_add_mem_normalizedCochains`,
  `CategoryTheory.CosimplicialObject.exists_mem_normalizedCochains_objD_eq`: the elementwise
  comparison of cocycles and coboundaries.

## References

* Mathlib's `Mathlib.AlgebraicTopology.DoldKan.Normalized` and
  `Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence` (Joël Riou), for the simplicial
  constructions dualized here: `AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex` and
  `AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Section 8.3, for the normalized complex
  of a simplicial object, of which this is the dual.
* S. Mac Lane, *Homology*, Chapter VIII, Section 6, for the normalization theorem.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicTopology AlgebraicTopology.AlternatingCofaceMapComplex

open scoped Simplicial

namespace CategoryTheory.CosimplicialObject

variable {R : Type*} [Ring R] (X : CosimplicialObject (ModuleCat.{u} R))

/-- The normalized cochains of degree `n` of a cosimplicial module: the cochains killed by every
codegeneracy. In degree zero there are no codegeneracies and every cochain is normalized. -/
def normalizedCochains : (n : ℕ) → Submodule R (X.obj ⦋n⦌)
  | 0 => ⊤
  | n + 1 => ⨅ i : Fin (n + 1), LinearMap.ker (X.σ i).hom

/-- Every cochain of degree zero is normalized. -/
@[simp]
theorem normalizedCochains_zero : X.normalizedCochains 0 = ⊤ :=
  (rfl)

/-- A cochain of positive degree is normalized exactly when every codegeneracy kills it. -/
@[simp]
theorem mem_normalizedCochains_succ {n : ℕ} {x : X.obj ⦋n + 1⦌} :
    x ∈ X.normalizedCochains (n + 1) ↔ ∀ i : Fin (n + 1), X.σ i x = 0 :=
  (Submodule.mem_iInf _).trans (forall_congr' fun _ ↦ LinearMap.mem_ker)

variable {X} in
/-- A morphism of cosimplicial modules sends normalized cochains to normalized cochains. -/
theorem app_apply_mem_normalizedCochains {Y : CosimplicialObject (ModuleCat.{u} R)} (f : X ⟶ Y)
    {n : ℕ} {x : X.obj ⦋n⦌} (hx : x ∈ X.normalizedCochains n) :
    f.app ⦋n⦌ x ∈ Y.normalizedCochains n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    refine Y.mem_normalizedCochains_succ.2 fun i ↦ ?_
    have h := congr($(f.naturality (SimplexCategory.σ i)) x)
    exact h.symm.trans ((congrArg (f.app ⦋n⦌) (X.mem_normalizedCochains_succ.1 hx i)).trans
      (map_zero _))

/-! ### The Dold–Kan projector on cochains -/

/-- The values of the Dold–Kan projector are normalized cochains. -/
theorem PInfty_f_apply_mem_normalizedCochains (n : ℕ) (x : X.obj ⦋n⦌) :
    ((PInfty X).f n : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌) x ∈ X.normalizedCochains n := by
  cases n with
  | zero => exact (Submodule.mem_top : _ ∈ (⊤ : Submodule R (X.obj ⦋0⦌)))
  | succ n => exact X.mem_normalizedCochains_succ.2 fun i ↦ congr($(PInfty_f_comp_σ X i) x)

/-- The Dold–Kan projector fixes the normalized cochains. -/
theorem PInfty_f_apply_of_mem_normalizedCochains {n : ℕ} {x : X.obj ⦋n⦌}
    (hx : x ∈ X.normalizedCochains n) :
    ((PInfty X).f n : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌) x = x := by
  cases n with
  | zero =>
    have h := PInfty_f_zero X
    exact ConcreteCategory.congr_hom h x
  | succ n =>
    have h : ModuleCat.ofHom (X.normalizedCochains (n + 1)).subtype ≫ (PInfty X).f (n + 1) =
        ModuleCat.ofHom (X.normalizedCochains (n + 1)).subtype :=
      comp_PInfty_f_eq_self X fun i ↦ ModuleCat.hom_ext <| LinearMap.ext fun y ↦
        X.mem_normalizedCochains_succ.1 y.property i
    exact congr($h ⟨x, hx⟩)

/-- The normalized cochains are the fixed points of the Dold–Kan projector. -/
theorem PInfty_f_apply_eq_self_iff {n : ℕ} {x : X.obj ⦋n⦌} :
    ((PInfty X).f n : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌) x = x ↔ x ∈ X.normalizedCochains n :=
  ⟨fun h ↦ h ▸ X.PInfty_f_apply_mem_normalizedCochains n x,
    X.PInfty_f_apply_of_mem_normalizedCochains⟩

/-- The Dold–Kan projector commutes with the alternating sum of the cofaces. -/
theorem PInfty_f_objD_apply (n : ℕ) (x : X.obj ⦋n⦌) :
    ((PInfty X).f (n + 1) : X.obj ⦋n + 1⦌ ⟶ X.obj ⦋n + 1⦌) (objD X n x) =
      objD X n (((PInfty X).f n : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌) x) := by
  have h := (PInfty X).comm n (n + 1)
  rw [alternatingCofaceMapComplex_obj_d] at h
  exact congr($h x).symm

/-- The alternating sum of the cofaces of a normalized cochain is a normalized cochain. -/
theorem objD_apply_mem_normalizedCochains {n : ℕ} {x : X.obj ⦋n⦌}
    (hx : x ∈ X.normalizedCochains n) : objD X n x ∈ X.normalizedCochains (n + 1) := by
  rw [← X.PInfty_f_apply_of_mem_normalizedCochains hx, ← X.PInfty_f_objD_apply]
  exact X.PInfty_f_apply_mem_normalizedCochains (n + 1) _

/-! ### The normalized cochain complex -/

/-- The normalized cochain complex of a cosimplicial module: the subcomplex of the alternating
coface map complex formed by the cochains that every codegeneracy kills. -/
-- Exposed so that its terms unfold to the modules of normalized cochains in the statements
-- below.
@[expose] def normalizedCochainComplex : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (X.normalizedCochains n))
    (fun n ↦ ModuleCat.ofHom ((objD X n).hom.restrict fun _ ↦ X.objD_apply_mem_normalizedCochains))
    fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext congr($(d_squared X n) x.val)

/-- The term of degree `n` of the normalized cochain complex is the module of normalized
cochains of degree `n`. -/
@[simp]
theorem normalizedCochainComplex_X (n : ℕ) :
    X.normalizedCochainComplex.X n = ModuleCat.of R (X.normalizedCochains n) :=
  (rfl)

/-- The differential of the normalized cochain complex is the restriction of the alternating
sum of the cofaces. -/
@[simp]
theorem normalizedCochainComplex_d (n : ℕ) :
    X.normalizedCochainComplex.d n (n + 1) =
      ModuleCat.ofHom
        ((objD X n).hom.restrict fun _ ↦ X.objD_apply_mem_normalizedCochains) :=
  CochainComplex.of_d (fun n ↦ ModuleCat.of R (X.normalizedCochains n))
    (fun n ↦ ModuleCat.ofHom
      ((objD X n).hom.restrict fun _ ↦ X.objD_apply_mem_normalizedCochains)) n

/-- The inclusion of the normalized cochain complex in the alternating coface map complex. -/
def inclusionOfNormalizedCochainComplex :
    X.normalizedCochainComplex ⟶ (alternatingCofaceMapComplex (ModuleCat.{u} R)).obj X :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (X.normalizedCochains n).subtype) fun n ↦
    (congrArg (· ≫ ModuleCat.ofHom (X.normalizedCochains (n + 1)).subtype)
      (X.normalizedCochainComplex_d n)).trans
      (congrArg (ModuleCat.ofHom (X.normalizedCochains n).subtype ≫ ·)
        (alternatingCofaceMapComplex_obj_d X n)).symm

/-- The inclusion of the normalized cochain complex is the inclusion of the normalized cochains
in each degree. -/
@[simp]
theorem inclusionOfNormalizedCochainComplex_f (n : ℕ) :
    X.inclusionOfNormalizedCochainComplex.f n =
      ModuleCat.ofHom (X.normalizedCochains n).subtype :=
  (rfl)

/-- The Dold–Kan projector, as a cochain map from the alternating coface map complex onto the
normalized cochain complex. -/
def PInftyToNormalizedCochainComplex :
    (alternatingCofaceMapComplex (ModuleCat.{u} R)).obj X ⟶ X.normalizedCochainComplex :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom (((PInfty X).f n : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌).hom.codRestrict
      (X.normalizedCochains n) (X.PInfty_f_apply_mem_normalizedCochains n))) fun n ↦
    (congrArg (· ≫ _) (alternatingCofaceMapComplex_obj_d X n)).trans <|
      (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext
        (X.PInfty_f_objD_apply n x)).trans
      (congrArg (_ ≫ ·) (X.normalizedCochainComplex_d n)).symm

/-- The projection onto the normalized cochain complex is the Dold–Kan projector in each
degree, with values in the normalized cochains. -/
@[simp]
theorem PInftyToNormalizedCochainComplex_f (n : ℕ) :
    X.PInftyToNormalizedCochainComplex.f n =
      ModuleCat.ofHom (((PInfty X).f n : X.obj ⦋n⦌ ⟶ X.obj ⦋n⦌).hom.codRestrict
        (X.normalizedCochains n) (X.PInfty_f_apply_mem_normalizedCochains n)) :=
  (rfl)

/-- Projecting onto the normalized cochain complex and including it back is the Dold–Kan
projector. -/
@[reassoc (attr := simp)]
theorem PInftyToNormalizedCochainComplex_comp_inclusionOfNormalizedCochainComplex :
    X.PInftyToNormalizedCochainComplex ≫ X.inclusionOfNormalizedCochainComplex = PInfty X :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- The projection onto the normalized cochain complex is a retraction of its inclusion. -/
@[reassoc (attr := simp)]
theorem inclusionOfNormalizedCochainComplex_comp_PInftyToNormalizedCochainComplex :
    X.inclusionOfNormalizedCochainComplex ≫ X.PInftyToNormalizedCochainComplex = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    Subtype.ext (X.PInfty_f_apply_of_mem_normalizedCochains x.property)

/-- The inclusion of the normalized cochain complex of a cosimplicial module in its alternating
coface map complex is a homotopy equivalence, with the Dold–Kan projector as homotopy inverse. -/
def homotopyEquivNormalizedCochainComplex :
    HomotopyEquiv X.normalizedCochainComplex
      ((alternatingCofaceMapComplex (ModuleCat.{u} R)).obj X) where
  hom := X.inclusionOfNormalizedCochainComplex
  inv := X.PInftyToNormalizedCochainComplex
  homotopyHomInvId :=
    Homotopy.ofEq X.inclusionOfNormalizedCochainComplex_comp_PInftyToNormalizedCochainComplex
  homotopyInvHomId :=
    (Homotopy.ofEq
      X.PInftyToNormalizedCochainComplex_comp_inclusionOfNormalizedCochainComplex).trans
      (homotopyPInftyToId X)

/-- The homotopy equivalence between the normalized cochain complex and the alternating coface
map complex is the inclusion. -/
@[simp]
theorem homotopyEquivNormalizedCochainComplex_hom :
    X.homotopyEquivNormalizedCochainComplex.hom = X.inclusionOfNormalizedCochainComplex :=
  (rfl)

/-- The homotopy inverse of the inclusion of the normalized cochain complex is the Dold–Kan
projector. -/
@[simp]
theorem homotopyEquivNormalizedCochainComplex_inv :
    X.homotopyEquivNormalizedCochainComplex.inv = X.PInftyToNormalizedCochainComplex :=
  (rfl)

/-- The inclusion of the normalized cochain complex of a cosimplicial module in its alternating
coface map complex is a quasi-isomorphism. -/
instance quasiIso_inclusionOfNormalizedCochainComplex :
    QuasiIso X.inclusionOfNormalizedCochainComplex :=
  X.homotopyEquivNormalizedCochainComplex.quasiIso_hom

/-! ### Cocycles and coboundaries -/

/-- Every cocycle of a cosimplicial module is cohomologous to a normalized cochain. -/
theorem exists_objD_add_mem_normalizedCochains {n : ℕ} {z : X.obj ⦋n + 1⦌}
    (hz : objD X (n + 1) z = 0) :
    ∃ y : X.obj ⦋n⦌, objD X n y + z ∈ X.normalizedCochains (n + 1) := by
  -- The homotopy between the projector and the identity, evaluated at a cochain of the
  -- alternating coface map complex, whose terms are the terms of `X`.
  have h (z : ((alternatingCofaceMapComplex (ModuleCat.{u} R)).obj X).X (n + 1)) :
      (PInfty X).f (n + 1) z =
        (homotopyPInftyToId X).hom (n + 2) (n + 1)
            (((alternatingCofaceMapComplex (ModuleCat.{u} R)).obj X).d (n + 1) (n + 2) z) +
          ((alternatingCofaceMapComplex (ModuleCat.{u} R)).obj X).d n (n + 1)
            ((homotopyPInftyToId X).hom (n + 1) n z) + z := by
    have h := congr(($((homotopyPInftyToId X).comm (n + 1))).hom z)
    rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex] at h
    exact h
  refine ⟨((homotopyPInftyToId X).hom (n + 1) n : X.obj ⦋n + 1⦌ ⟶ X.obj ⦋n⦌) z, ?_⟩
  have hd := alternatingCofaceMapComplex_obj_d X (n + 1)
  have hz' : ((alternatingCofaceMapComplex (ModuleCat.{u} R)).obj X).d (n + 1) (n + 2) z = 0 :=
    (ConcreteCategory.congr_hom hd z).trans hz
  have hP := X.PInfty_f_apply_mem_normalizedCochains (n + 1) z
  rw [h z, hz', map_zero, zero_add, alternatingCofaceMapComplex_obj_d] at hP
  exact hP

/-- A normalized cochain that is a coboundary is the coboundary of a normalized cochain. -/
theorem exists_mem_normalizedCochains_objD_eq {n : ℕ} {z : X.obj ⦋n + 1⦌}
    (hz : z ∈ X.normalizedCochains (n + 1)) {y : X.obj ⦋n⦌} (hy : objD X n y = z) :
    ∃ y' ∈ X.normalizedCochains n, objD X n y' = z :=
  ⟨_, X.PInfty_f_apply_mem_normalizedCochains n y, by
    rw [← X.PInfty_f_objD_apply, hy, X.PInfty_f_apply_of_mem_normalizedCochains hz]⟩

end CategoryTheory.CosimplicialObject
