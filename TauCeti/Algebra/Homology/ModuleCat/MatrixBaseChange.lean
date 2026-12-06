/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.Algebra.Homology.ModuleCat.Finrank

/-!
# The coordinate base change of a based complex

Let `C` be a homological complex of modules over a commutative ring `A`, of any shape, with an
ordered basis `c i : Basis (Fin (n i)) A (C.X i)` in each degree. For a ring homomorphism
`φ : A →+* K` into a commutative ring `K`, the *coordinate base change*
`HomologicalComplex.matrixBaseChange c φ` is the complex of free `K`-modules `Kⁿ⁽ⁱ⁾`, of the same
shape, whose differentials are the matrices of the differentials of `C` in the bases `c`, with `φ`
applied to every entry (`HomologicalComplex.toMatrix_matrixBaseChange_d`). The matrices of its
differentials are the images of those of `C` by definition, for complexes in every universe. The
shapes in use are `ℤ`-graded chain complexes and two-periodic complexes, graded by `ZMod 2`.

A chain map `f : D ⟶ C` between based complexes has the coordinate base change
`HomologicalComplex.matrixBaseChangeMap c φ e f`, whose components are the matrices of the
components of `f`, with `φ` applied to every entry
(`HomologicalComplex.toMatrix_matrixBaseChangeMap_f`); it preserves identities and composites, so
an isomorphism of based complexes has an isomorphism of coordinate base changes
(`HomologicalComplex.matrixBaseChangeMapIso`). For the identity of `C` with two families of bases,
this isomorphism compares the coordinate base changes for the two bases. The
coordinate maps `Module.Basis.semilinearMap φ (c i) _ : C.X i → Kⁿ⁽ⁱ⁾`, which apply `φ` to the
coordinates in the basis `c i`, intertwine the differentials of `C` and of its base change
(`HomologicalComplex.matrixBaseChange_d_apply_semilinearMap`), and the components of `f` and of
its base change (`HomologicalComplex.matrixBaseChangeMap_f_apply_semilinearMap`). So a relation
among vectors of `C` built from its differentials, from `f` and from its basis vectors holds in the
base change as well.

A homotopy `h` between chain maps `f g : D ⟶ C` has the coordinate base change
`HomologicalComplex.matrixBaseChangeHomotopy c φ e h`, a homotopy between the coordinate base
changes of `f` and `g` whose components are the matrices of those of `h`, with `φ` applied to every
entry (`HomologicalComplex.toMatrix_matrixBaseChangeHomotopy_hom`). So a homotopy equivalence
between based complexes has a coordinate base change
(`HomologicalComplex.matrixBaseChangeHomotopyEquiv`), whatever the bases on either side. Hence the
coordinate base changes of homotopy equivalent based complexes are acyclic together, since the
base change of the homotopy equivalence is a quasi-isomorphism
(`HomologicalComplex.acyclic_matrixBaseChange_iff_of_homotopyEquiv`).

When `K` is a field, the base changes along `φ` and along `ψ ∘ φ`, for a homomorphism of fields
`ψ : K →+* L`, are acyclic together (`HomologicalComplex.acyclic_matrixBaseChange_comp_iff`). Over
a field `F`, the base change along the identity of `F` is acyclic exactly when `C` is
(`HomologicalComplex.acyclic_matrixBaseChange_id_iff`).

## Main definitions

* `HomologicalComplex.matrixBaseChange c φ`: the base change of a based complex along a ring
  homomorphism into a commutative ring, in coordinates.
* `HomologicalComplex.matrixBaseChangeBasis c φ`: its standard bases.
* `HomologicalComplex.matrixBaseChangeMap c φ e f`: the coordinate base change of a chain map.
* `HomologicalComplex.matrixBaseChangeHomotopy c φ e h`: the coordinate base change of a homotopy.
* `HomologicalComplex.matrixBaseChangeHomotopyEquiv c φ e h`: the coordinate base change of a
  homotopy equivalence.
* `HomologicalComplex.matrixBaseChangeMapIso c φ e f`: the coordinate base change of an isomorphism
  of complexes.

## Main results

* `HomologicalComplex.toMatrix_map_isoApp_d`: the matrices of the differentials of a complex in
  bases transported along an isomorphism.
* `HomologicalComplex.toMatrix_matrixBaseChange_d`: the matrices of the differentials of the
  coordinate base change.
* `HomologicalComplex.toMatrix_matrixBaseChangeMap_f`: the matrices of the components of the
  coordinate base change of a chain map.
* `HomologicalComplex.matrixBaseChangeMap_id`, `HomologicalComplex.matrixBaseChangeMap_comp`: the
  coordinate base change of chain maps preserves identities and composites.
* `HomologicalComplex.toMatrix_matrixBaseChangeMap_id`,
  `HomologicalComplex.det_toMatrix_matrixBaseChangeMap_id`: the matrix and determinant of the
  coordinate base change of the identity from one family of bases to another.
* `HomologicalComplex.matrixBaseChange_d_apply_semilinearMap`,
  `HomologicalComplex.matrixBaseChangeMap_f_apply_semilinearMap`: the coordinate maps intertwine the
  differentials and the chain maps with their base changes.
* `HomologicalComplex.acyclic_matrixBaseChange_comp_iff`: acyclicity of the coordinate base change
  to a field is invariant under homomorphisms of fields.
* `HomologicalComplex.acyclic_matrixBaseChange_iff_of_homotopyEquiv`: homotopy equivalent based
  complexes have coordinate base changes that are acyclic together.
-/

public section

open CategoryTheory Module

namespace HomologicalComplex

variable {A : Type*} [CommRing A] {ι : Type*} {s : ComplexShape ι}
  (C : HomologicalComplex (ModuleCat A) s) {n : ι → ℕ} (c : ∀ i, Basis (Fin (n i)) A (C.X i))

/-- The matrices of two consecutive differentials of a based complex multiply to zero. -/
theorem toMatrix_d_mul_toMatrix_d (i j k : ι) :
    LinearMap.toMatrix (c j) (c k) (C.d j k).hom * LinearMap.toMatrix (c i) (c j) (C.d i j).hom =
      0 := by
  simp [← LinearMap.toMatrix_comp, ← ModuleCat.hom_comp]

/-- Transporting the bases `c i` of a complex `C` along an isomorphism `e : C ≅ D` gives bases of
`D` in which the differentials of `D` have the matrices of the differentials of `C`. -/
theorem toMatrix_map_isoApp_d {D : HomologicalComplex (ModuleCat A) s} (e : C ≅ D) (i j : ι) :
    LinearMap.toMatrix ((c i).map (Hom.isoApp e i).toLinearEquiv)
        ((c j).map (Hom.isoApp e j).toLinearEquiv) (D.d i j).hom =
      LinearMap.toMatrix (c i) (c j) (C.d i j).hom := by
  have h : e.hom.f i ≫ D.d i j ≫ e.inv.f j = C.d i j := by
    rw [Hom.comm_assoc, ← comp_f, e.hom_inv_id, id_f, Category.comp_id]
  ext k l
  -- The coordinates in the transported bases are the coordinates in `c` after `e⁻¹`.
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← h]
  simp only [Basis.map_repr, Basis.map_apply, LinearEquiv.trans_apply, Iso.toLinearEquiv_symm,
    Iso.toLinearEquiv_apply, Iso.symm_hom, Hom.isoApp_hom, Hom.isoApp_inv, ModuleCat.hom_comp,
    LinearMap.comp_apply]

section CommRing

variable {K : Type*} [CommRing K] (φ : A →+* K)

/-- The coordinate base change of a morphism `x : M ⟶ N` between modules with ordered bases `b`
and `b'`: the linear map `Kᵖ → K^q` whose matrix is the matrix of `x` in the bases `b` and `b'`,
with `φ` applied to every entry. The differentials of the coordinate base change of a based
complex, and the components of the coordinate base changes of chain maps and of homotopies, are of
this form. -/
private noncomputable def baseChangeMor {M N : ModuleCat A} {p q : ℕ} (b : Basis (Fin p) A M)
    (b' : Basis (Fin q) A N) (x : M ⟶ N) :
    ModuleCat.of K (Fin p → K) ⟶ ModuleCat.of K (Fin q → K) :=
  ModuleCat.ofHom (Matrix.toLin' ((LinearMap.toMatrix b b' x.hom).map φ))

/-- The matrix of the coordinate base change of a morphism, in the standard bases, is the image
under `φ` of the matrix of the morphism. -/
private theorem toMatrix_baseChangeMor {M N : ModuleCat A} {p q : ℕ} (b : Basis (Fin p) A M)
    (b' : Basis (Fin q) A N) (x : M ⟶ N) :
    LinearMap.toMatrix (Pi.basisFun K (Fin p)) (Pi.basisFun K (Fin q))
        (baseChangeMor φ b b' x).hom =
      (LinearMap.toMatrix b b' x.hom).map φ :=
  -- This is `LinearMap.toMatrix_toLin` in the standard bases, up to a definitional equality:
  -- `Matrix.toLin'` is `Matrix.toLin` in the standard bases (`Matrix.toLin_eq_toLin'`). The module
  -- structure on `ModuleCat.of K (Fin p → K)` is that of `Fin p → K` only after unfolding
  -- `ModuleCat.of`, so the lemma is applied as a term rather than rewritten with.
  LinearMap.toMatrix_toLin _ _ _

private theorem baseChangeMor_zero {M N : ModuleCat A} {p q : ℕ} (b : Basis (Fin p) A M)
    (b' : Basis (Fin q) A N) : baseChangeMor φ b b' (0 : M ⟶ N) = 0 := by
  simp [baseChangeMor]

private theorem baseChangeMor_add {M N : ModuleCat A} {p q : ℕ} (b : Basis (Fin p) A M)
    (b' : Basis (Fin q) A N) (x y : M ⟶ N) :
    baseChangeMor φ b b' (x + y) = baseChangeMor φ b b' x + baseChangeMor φ b b' y := by
  simp [baseChangeMor, Matrix.map_add _ (map_add φ)]

/-- The coordinate base change of a composite is the composite of the coordinate base changes. -/
private theorem baseChangeMor_comp {M N P : ModuleCat A} {p q r : ℕ} (b : Basis (Fin p) A M)
    (b' : Basis (Fin q) A N) (b'' : Basis (Fin r) A P) (x : M ⟶ N) (y : N ⟶ P) :
    baseChangeMor φ b b'' (x ≫ y) = baseChangeMor φ b b' x ≫ baseChangeMor φ b' b'' y := by
  simp [baseChangeMor, LinearMap.toMatrix_comp _ b', Matrix.map_mul, Matrix.mulVecLin_mul]

/-- The base change of a based complex `C` along a ring homomorphism `φ : A →+* K`, in
coordinates: the complex of free `K`-modules `Kⁿ⁽ⁱ⁾`, of the same shape as `C`, whose
differentials are the matrices of the differentials of `C` in the bases `c i`, with `φ` applied to
every entry. -/
noncomputable def matrixBaseChange : HomologicalComplex (ModuleCat K) s where
  X i := ModuleCat.of K (Fin (n i) → K)
  d i j := baseChangeMor φ (c i) (c j) (C.d i j)
  shape i j hij := by rw [C.shape i j hij, baseChangeMor_zero]
  d_comp_d' i j k _ _ := by rw [← baseChangeMor_comp, C.d_comp_d, baseChangeMor_zero]

/-- The module of the coordinate base change in degree `i` is `Kⁿ⁽ⁱ⁾`. -/
theorem matrixBaseChange_X (i : ι) :
    (C.matrixBaseChange c φ).X i = ModuleCat.of K (Fin (n i) → K) := by
  simp [matrixBaseChange]

/-- The standard basis of the coordinate base change `HomologicalComplex.matrixBaseChange c φ` in
degree `i`. -/
noncomputable def matrixBaseChangeBasis (i : ι) :
    Basis (Fin (n i)) K ((C.matrixBaseChange c φ).X i) :=
  Pi.basisFun K (Fin (n i))

/-- The terms of the coordinate base change are finite free modules. -/
instance (i : ι) : Module.Finite K ((C.matrixBaseChange c φ).X i) :=
  .of_basis (C.matrixBaseChangeBasis c φ i)

/-- The matrices of the differentials of the coordinate base change, in the standard bases, are
the images under `φ` of the matrices of the differentials of `C`. -/
@[simp]
theorem toMatrix_matrixBaseChange_d (i j : ι) :
    LinearMap.toMatrix (C.matrixBaseChangeBasis c φ i) (C.matrixBaseChangeBasis c φ j)
        ((C.matrixBaseChange c φ).d i j).hom =
      (LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map φ :=
  -- Up to unfolding: `matrixBaseChangeBasis` is `Pi.basisFun` by definition, and the differentials
  -- of the coordinate base change are `baseChangeMor` by definition.
  toMatrix_baseChangeMor φ (c i) (c j) (C.d i j)

/-- The differential of the coordinate base change from degree `i` to degree `j` is the linear map
whose matrix in the standard bases is the image under `φ` of the matrix of the differential of
`C`. -/
theorem hom_matrixBaseChange_d (i j : ι) :
    ((C.matrixBaseChange c φ).d i j).hom =
      Matrix.toLin (C.matrixBaseChangeBasis c φ i) (C.matrixBaseChangeBasis c φ j)
        ((LinearMap.toMatrix (c i) (c j) (C.d i j).hom).map φ) := by
  rw [← toMatrix_matrixBaseChange_d, Matrix.toLin_toMatrix]

/-- The coordinate maps `C.X i → Kⁿ⁽ⁱ⁾`, which apply `φ` to the coordinates in the basis `c i`,
intertwine the differentials of `C` and of its coordinate base change. -/
theorem matrixBaseChange_d_apply_semilinearMap (i j : ι) (x : C.X i) :
    ((C.matrixBaseChange c φ).d i j).hom
        ((c i).semilinearMap φ (C.matrixBaseChangeBasis c φ i) x) =
      (c j).semilinearMap φ (C.matrixBaseChangeBasis c φ j) ((C.d i j).hom x) :=
  LinearMap.toMatrix_eq_map_toMatrix_iff.1 (toMatrix_matrixBaseChange_d C c φ i j) x

section Map

/-! ### The coordinate base change of a chain map -/

variable {C} {D : HomologicalComplex (ModuleCat A) s} {m : ι → ℕ}
  (e : ∀ i, Basis (Fin (m i)) A (D.X i))

/-- The coordinate base change of a chain map `f : D ⟶ C` between based complexes along a ring
homomorphism `φ : A →+* K`: the chain map `Kᵐ⁽ⁱ⁾ → Kⁿ⁽ⁱ⁾` whose components are the matrices of
the components of `f` in the bases `e i` and `c i`, with `φ` applied to every entry. -/
noncomputable def matrixBaseChangeMap (f : D ⟶ C) :
    D.matrixBaseChange e φ ⟶ C.matrixBaseChange c φ where
  f i := baseChangeMor φ (e i) (c i) (f.f i)
  comm' i j _ := by simp only [matrixBaseChange, ← baseChangeMor_comp, f.comm]

/-- The matrices of the components of the coordinate base change of a chain map, in the standard
bases, are the images under `φ` of the matrices of the components of the chain map. -/
@[simp]
theorem toMatrix_matrixBaseChangeMap_f (f : D ⟶ C) (i : ι) :
    LinearMap.toMatrix (D.matrixBaseChangeBasis e φ i) (C.matrixBaseChangeBasis c φ i)
        ((matrixBaseChangeMap c φ e f).f i).hom =
      (LinearMap.toMatrix (e i) (c i) (f.f i).hom).map φ :=
  -- Up to unfolding: `matrixBaseChangeBasis` is `Pi.basisFun` by definition, and the components
  -- of the coordinate base change are `baseChangeMor` by definition.
  toMatrix_baseChangeMor φ (e i) (c i) (f.f i)

/-- The coordinate base change of the identity is the identity. -/
@[simp]
theorem matrixBaseChangeMap_id :
    matrixBaseChangeMap c φ c (𝟙 C) = 𝟙 (C.matrixBaseChange c φ) := by
  ext i : 2
  apply (LinearMap.toMatrix (C.matrixBaseChangeBasis c φ i)
    (C.matrixBaseChangeBasis c φ i)).injective
  simp

/-- The matrix of the coordinate base change of the identity of `C`, from the bases `c'` to the
bases `c`, is the image under `φ` of the matrix of `c' i` in `c i`. -/
theorem toMatrix_matrixBaseChangeMap_id (c' : ∀ i, Basis (Fin (n i)) A (C.X i)) (i : ι) :
    LinearMap.toMatrix (C.matrixBaseChangeBasis c' φ i) (C.matrixBaseChangeBasis c φ i)
        ((matrixBaseChangeMap c φ c' (𝟙 C)).f i).hom =
      ((c i).toMatrix (c' i)).map φ := by
  rw [toMatrix_matrixBaseChangeMap_f, id_f, ModuleCat.hom_id,
    LinearMap.toMatrix_id_eq_basis_toMatrix]

/-- The determinant of the coordinate base change of the identity of `C`, from the bases `c'` to
the bases `c`, is the image under `φ` of the determinant of `c' i` with respect to `c i`. -/
theorem det_toMatrix_matrixBaseChangeMap_id (c' : ∀ i, Basis (Fin (n i)) A (C.X i)) (i : ι) :
    (LinearMap.toMatrix (C.matrixBaseChangeBasis c' φ i) (C.matrixBaseChangeBasis c φ i)
        ((matrixBaseChangeMap c φ c' (𝟙 C)).f i).hom).det =
      φ ((c i).det (c' i)) := by
  rw [toMatrix_matrixBaseChangeMap_id, Basis.det_apply, RingHom.map_det, RingHom.mapMatrix_apply]

/-- The coordinate base change of a composite of chain maps is the composite of their coordinate
base changes. -/
@[reassoc]
theorem matrixBaseChangeMap_comp {E : HomologicalComplex (ModuleCat A) s} {p : ι → ℕ}
    (b : ∀ i, Basis (Fin (p i)) A (E.X i)) (h : E ⟶ D) (f : D ⟶ C) :
    matrixBaseChangeMap c φ b (h ≫ f) =
      matrixBaseChangeMap e φ b h ≫ matrixBaseChangeMap c φ e f := by
  ext i : 2
  apply (LinearMap.toMatrix (E.matrixBaseChangeBasis b φ i)
    (C.matrixBaseChangeBasis c φ i)).injective
  simp [LinearMap.toMatrix_comp _ (D.matrixBaseChangeBasis e φ i), Matrix.map_mul,
    LinearMap.toMatrix_comp _ (e i)]

/-- The coordinate base change of an isomorphism `f : D ≅ C` of based complexes: the isomorphism
of coordinate base changes whose components are the matrices of the components of `f`, with `φ`
applied to every entry. For the identity of `C` with two families of bases `e` and `c`, it
compares the coordinate base changes of `(C, e)` and `(C, c)`. -/
noncomputable def matrixBaseChangeMapIso (f : D ≅ C) :
    D.matrixBaseChange e φ ≅ C.matrixBaseChange c φ where
  hom := matrixBaseChangeMap c φ e f.hom
  inv := matrixBaseChangeMap e φ c f.inv
  hom_inv_id := by rw [← matrixBaseChangeMap_comp, f.hom_inv_id, matrixBaseChangeMap_id]
  inv_hom_id := by rw [← matrixBaseChangeMap_comp, f.inv_hom_id, matrixBaseChangeMap_id]

@[simp]
theorem matrixBaseChangeMapIso_hom (f : D ≅ C) :
    (matrixBaseChangeMapIso c φ e f).hom = matrixBaseChangeMap c φ e f.hom :=
  (rfl)

@[simp]
theorem matrixBaseChangeMapIso_inv (f : D ≅ C) :
    (matrixBaseChangeMapIso c φ e f).inv = matrixBaseChangeMap e φ c f.inv :=
  (rfl)

/-- The coordinate maps intertwine a chain map `f : D ⟶ C` and its coordinate base change. -/
theorem matrixBaseChangeMap_f_apply_semilinearMap (f : D ⟶ C) (i : ι) (y : D.X i) :
    ((matrixBaseChangeMap c φ e f).f i).hom
        ((e i).semilinearMap φ (D.matrixBaseChangeBasis e φ i) y) =
      (c i).semilinearMap φ (C.matrixBaseChangeBasis c φ i) ((f.f i).hom y) :=
  LinearMap.toMatrix_eq_map_toMatrix_iff.1 (toMatrix_matrixBaseChangeMap_f c φ e f i) y

/-! ### The coordinate base change of a homotopy -/

/-- The coordinate base change of a homotopy `h` between chain maps `f g : D ⟶ C` of based
complexes: a homotopy between the coordinate base changes of `f` and `g`, whose components are the
matrices of the components of `h`, with `φ` applied to every entry
(`HomologicalComplex.toMatrix_matrixBaseChangeHomotopy_hom`). -/
noncomputable def matrixBaseChangeHomotopy {f g : D ⟶ C} (h : Homotopy f g) :
    Homotopy (matrixBaseChangeMap c φ e f) (matrixBaseChangeMap c φ e g) where
  hom i j := baseChangeMor φ (e i) (c j) (h.hom i j)
  zero i j hij := by
    rw [h.zero i j hij]
    exact baseChangeMor_zero φ (e i) (c j)
  comm i := by
    dsimp only [matrixBaseChangeMap]
    rw [h.comm i, baseChangeMor_add, baseChangeMor_add]
    -- The summands from `dNext` and `prevD` are composites with differentials, up to unfolding.
    congr 2
    · exact baseChangeMor_comp φ (e i) (e (s.next i)) (c i) _ _
    · exact baseChangeMor_comp φ (e i) (c (s.prev i)) (c i) _ _

/-- The components of the coordinate base change of a homotopy, in the standard bases, are the
images under `φ` of the matrices of the components of the homotopy. -/
@[simp]
theorem toMatrix_matrixBaseChangeHomotopy_hom {f g : D ⟶ C} (h : Homotopy f g) (i j : ι) :
    LinearMap.toMatrix (D.matrixBaseChangeBasis e φ i) (C.matrixBaseChangeBasis c φ j)
        ((matrixBaseChangeHomotopy c φ e h).hom i j).hom =
      (LinearMap.toMatrix (e i) (c j) (h.hom i j).hom).map φ :=
  -- Up to unfolding: `matrixBaseChangeBasis` is `Pi.basisFun` by definition, and the components
  -- of the coordinate base change are `baseChangeMor` by definition.
  toMatrix_baseChangeMor φ (e i) (c j) (h.hom i j)

/-- The coordinate base change of a homotopy equivalence between based complexes: a homotopy
equivalence between their coordinate base changes, whose maps are the coordinate base changes of
the maps of the homotopy equivalence. -/
noncomputable def matrixBaseChangeHomotopyEquiv (h : HomotopyEquiv D C) :
    HomotopyEquiv (D.matrixBaseChange e φ) (C.matrixBaseChange c φ) where
  hom := matrixBaseChangeMap c φ e h.hom
  inv := matrixBaseChangeMap e φ c h.inv
  homotopyHomInvId :=
    (Homotopy.ofEq (matrixBaseChangeMap_comp e φ c e h.hom h.inv).symm).trans <|
      (matrixBaseChangeHomotopy e φ e h.homotopyHomInvId).trans
        (Homotopy.ofEq (matrixBaseChangeMap_id e φ))
  homotopyInvHomId :=
    (Homotopy.ofEq (matrixBaseChangeMap_comp c φ e c h.inv h.hom).symm).trans <|
      (matrixBaseChangeHomotopy c φ c h.homotopyInvHomId).trans
        (Homotopy.ofEq (matrixBaseChangeMap_id c φ))

/-- The forward map of the coordinate base change of a homotopy equivalence is the coordinate
base change of its forward map. -/
@[simp]
theorem matrixBaseChangeHomotopyEquiv_hom (h : HomotopyEquiv D C) :
    (matrixBaseChangeHomotopyEquiv c φ e h).hom = matrixBaseChangeMap c φ e h.hom :=
  (rfl)

/-- The backward map of the coordinate base change of a homotopy equivalence is the coordinate
base change of its backward map. -/
@[simp]
theorem matrixBaseChangeHomotopyEquiv_inv (h : HomotopyEquiv D C) :
    (matrixBaseChangeHomotopyEquiv c φ e h).inv = matrixBaseChangeMap e φ c h.inv :=
  (rfl)

variable {c e} in
/-- **Acyclicity of base changes is a homotopy invariant.** If the based complexes `D` and `C` are
homotopy equivalent, their coordinate base changes are acyclic together, whatever the bases. -/
theorem acyclic_matrixBaseChange_iff_of_homotopyEquiv (h : HomotopyEquiv D C) :
    (D.matrixBaseChange e φ).Acyclic ↔ (C.matrixBaseChange c φ).Acyclic :=
  forall_congr' fun i ↦ exactAt_iff_of_quasiIsoAt (matrixBaseChangeHomotopyEquiv c φ e h).hom i

end Map

end CommRing

section Field

/-! ### The coordinate base change to a field -/

variable {C c} {K L : Type*} [Field K] [Field L] (φ : A →+* K) (ψ : K →+* L)

/-- The coordinate base changes of `C` along `φ` and along `ψ ∘ φ`, for a homomorphism of fields
`ψ : K →+* L`, are acyclic together. -/
@[simp]
theorem acyclic_matrixBaseChange_comp_iff :
    (C.matrixBaseChange c (ψ.comp φ)).Acyclic ↔ (C.matrixBaseChange c φ).Acyclic :=
  acyclic_iff_of_toMatrix_eq (e := C.matrixBaseChangeBasis c _)
    (c := C.matrixBaseChangeBasis c φ) ψ fun i j _ ↦ by
      rw [toMatrix_matrixBaseChange_d, toMatrix_matrixBaseChange_d, Matrix.map_map,
        RingHom.coe_comp]

/-- The coordinate base change of a based complex `C` over a field `F` along the identity of `F`
is acyclic exactly when `C` is. -/
@[simp]
theorem acyclic_matrixBaseChange_id_iff {F : Type*} [Field F]
    {C : HomologicalComplex (ModuleCat F) s} {c : ∀ i, Basis (Fin (n i)) F (C.X i)} :
    (C.matrixBaseChange c (RingHom.id F)).Acyclic ↔ C.Acyclic :=
  acyclic_iff_of_toMatrix_eq (e := C.matrixBaseChangeBasis c _) (c := c) (RingHom.id F)
    fun i j _ ↦ toMatrix_matrixBaseChange_d C c _ i j

end Field

end HomologicalComplex
