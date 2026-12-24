/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Sections
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Full level structures on abelian schemes

For an abelian scheme `A / S` and an integer `N ≥ 1`, a full level-`N` structure is an isomorphism
of group schemes `α : (ℤ/Nℤ)^{2g}_S ≅ A[N]` from the constant group scheme to the `N`-torsion: an
ordered basis `α(e_1), …, α(e_{2g})` of `A[N]`, with no symplectic condition. Here `g` is meant to
be the relative dimension of `A`, but the definition does not impose this: when `N` is invertible
on a nonempty base, `A[N]` is finite étale of rank `N^{2g}` exactly for that `g`, so for `N ≥ 2`
no structure exists for another `g`.

A matrix `M ∈ GL_{2g}(ℤ/Nℤ)` changes the basis by precomposition, `α ↦ α ∘ M`, so that the
`i`-th basis point becomes `∑_j M_{j i} α(e_j)`. This is a right action, recorded as an action
of the opposite group. Level structures are transported along isomorphisms of abelian schemes and
pull back along any base change `T ⟶ S`, compatibly with the change of basis, with transport and
with composition of base changes, and trivially along the identity.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianScheme.LevelGroup`: the finite group `(ℤ/Nℤ)^r`, written
  multiplicatively, and `levelGroupAut`, the action of `GL_r(ℤ/Nℤ)` on it.
* `TauCeti.AlgebraicGeometry.AbelianScheme.FullLevel`: full level-`N` structures on `A`.
* `FullLevel.changeBasis`: precomposition by a matrix, a right action of `GL_{2g}(ℤ/Nℤ)`.
* `FullLevel.pointHom` and `FullLevel.torsionBasis`: the `S`-points of `A` given by `α`, and the
  basis points `α(e_i)`, which determine `α` (`ext_torsionBasis`), are killed by `N`
  (`torsionBasis_pow`) and transform under a change of basis by the columns of the matrix
  (`torsionBasis_changeBasis`).
* `FullLevel.transport`: the level structure `e ∘ α` on `B` given by an isomorphism `e : A ≅ B` of
  abelian schemes, whose basis points are the images under `e` of those of `α`
  (`torsionBasis_transport`).
* `FullLevel.baseChange`: the pullback of a level structure along `T ⟶ S`, which commutes with
  `changeBasis` (`baseChange_changeBasis`) and with `transport` (`baseChange_transport`), is
  compatible with composition of base changes (`baseChange_baseChange`) and trivial along the
  identity (`baseChange_id`), and whose basis points are the pullbacks of those of `α`
  (`pointHom_baseChange`, `torsionBasis_baseChange`).

## Implementation notes

The group `(ℤ/Nℤ)^r` is `ULift (Multiplicative (Fin r → ZMod N))`, so that it lives in the
universe of `S` as the constant group scheme `TauCeti.GroupScheme.constant` requires, and the
`N`-torsion is `TauCeti.GroupScheme.torsion`, both as group objects over `S`.

## References

* M. Olsson, *Compactifications of moduli of abelian varieties: an introduction*, proof of
  Theorem 2.1.11, p. 302.
* J. L. Kass, *Notes on abelian schemes*, Theorem 8, p. 7.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

universe u

open GroupScheme

/-- The finite group `(ℤ/Nℤ)^r`, written multiplicatively and lifted to universe `u`: the source of
a full level structure, with standard basis the elements `Pi.single i 1`. -/
abbrev LevelGroup (N r : ℕ) : Type u := ULift.{u} (Multiplicative (Fin r → ZMod N))

/-- The action of `GL_r(ℤ/Nℤ)` on `(ℤ/Nℤ)^r` by matrix-vector multiplication, as a homomorphism
to the automorphism group of `LevelGroup N r`. -/
noncomputable def levelGroupAut (N r : ℕ) : GL (Fin r) (ZMod N) →* MulAut (LevelGroup.{u} N r) where
  toFun M :=
    { toFun x := ⟨Multiplicative.ofAdd ((M : Matrix (Fin r) (Fin r) (ZMod N)).mulVec x.down.toAdd)⟩
      invFun x := ⟨Multiplicative.ofAdd
        ((↑M⁻¹ : Matrix (Fin r) (Fin r) (ZMod N)).mulVec x.down.toAdd)⟩
      left_inv x := by
        ext1
        simp [Matrix.mulVec_mulVec]
      right_inv x := by
        ext1
        simp [Matrix.mulVec_mulVec]
      map_mul' x y := by
        ext1
        simp [Matrix.mulVec_add] }
  map_one' := by
    ext x
    simp
  map_mul' M M' := by
    ext x
    simp [Matrix.mulVec_mulVec]

/-- `levelGroupAut` multiplies a vector by the matrix. -/
@[simp]
theorem levelGroupAut_apply_down {N r : ℕ} (M : GL (Fin r) (ZMod N)) (x : LevelGroup.{u} N r) :
    (levelGroupAut N r M x).down =
      Multiplicative.ofAdd ((M : Matrix (Fin r) (Fin r) (ZMod N)).mulVec x.down.toAdd) :=
  (rfl)

/-- Every element of `(ℤ/Nℤ)^r` is the product of the standard basis elements raised to its
coordinates. -/
theorem levelGroup_eq_prod {N r : ℕ} [NeZero N] (w : Fin r → ZMod N) :
    (⟨Multiplicative.ofAdd w⟩ : LevelGroup.{u} N r) =
      ∏ i, (⟨Multiplicative.ofAdd (Pi.single i 1)⟩ : LevelGroup.{u} N r) ^ (w i).val := by
  have hdown (x : LevelGroup.{u} N r) : MulEquiv.ulift x = x.down := (rfl)
  apply MulEquiv.ulift.injective
  rw [map_prod]
  apply Multiplicative.toAdd.injective
  simp only [hdown, toAdd_prod, toAdd_pow, toAdd_ofAdd, ULift.pow_down]
  conv_lhs => rw [← Finset.univ_sum_single w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Pi.single_smul, nsmul_one, ZMod.natCast_zmod_val]

/-- Every element of `(ℤ/Nℤ)^r` is killed by `N`. -/
theorem levelGroup_pow_eq_one {N r : ℕ} (v : LevelGroup.{u} N r) : v ^ N = 1 :=
  ULift.ext (Multiplicative.toAdd.injective (ZModModule.char_nsmul_eq_zero N v.down.toAdd))

variable {S T : Scheme.{u}} (A : AbelianScheme S) [IsCommMonObj A.toOver] (N g : ℕ) [NeZero N]

/-- A full level-`N` structure on the commutative abelian scheme `A / S`: an isomorphism of group
schemes `(ℤ/Nℤ)^{2g}_S ≅ A[N]` from the constant group scheme to the `N`-torsion of `A`, that is,
an ordered basis of `A[N]`. No compatibility with a polarization is imposed. -/
@[ext]
structure FullLevel where
  /-- The isomorphism `(ℤ/Nℤ)^{2g}_S ≅ A[N]`. -/
  iso : constant S (LevelGroup.{u} N (2 * g)) ≅ torsion (CommGrp.mk A.toOver) N

namespace FullLevel

variable {A N g}

/-- Change of basis by `M ∈ GL_{2g}(ℤ/Nℤ)`: the level structure `α ∘ M`, whose `j`-th basis
point is `∑_i M_{i j} α(e_i)` (`torsionBasis_changeBasis`). -/
noncomputable def changeBasis (α : FullLevel A N g) (M : GL (Fin (2 * g)) (ZMod N)) :
    FullLevel A N g :=
  ⟨constantIso S (levelGroupAut N (2 * g) M) ≪≫ α.iso⟩

/-- The isomorphism of `α.changeBasis M` is that of `α` precomposed with `M`. -/
@[simp]
theorem changeBasis_iso (α : FullLevel A N g) (M : GL (Fin (2 * g)) (ZMod N)) :
    (α.changeBasis M).iso = constantIso S (levelGroupAut N (2 * g) M) ≪≫ α.iso :=
  (rfl)

/-- Changing basis by the identity matrix does nothing. -/
@[simp]
theorem changeBasis_one (α : FullLevel A N g) : α.changeBasis 1 = α := by
  ext1
  rw [changeBasis_iso, map_one, MulAut.one_def, constantIso_refl, Iso.refl_trans]

/-- Changing basis by `M` and then by `M'` is changing basis by `M * M'`. -/
@[simp]
theorem changeBasis_changeBasis (α : FullLevel A N g) (M M' : GL (Fin (2 * g)) (ZMod N)) :
    (α.changeBasis M).changeBasis M' = α.changeBasis (M * M') := by
  ext1
  rw [changeBasis_iso, changeBasis_iso, changeBasis_iso, map_mul, MulAut.mul_def,
    constantIso_trans, Iso.trans_assoc]

/-- Change of basis is a right action of `GL_{2g}(ℤ/Nℤ)`, that is, an action of its opposite
group. -/
noncomputable instance : MulAction (GL (Fin (2 * g)) (ZMod N))ᵐᵒᵖ (FullLevel A N g) where
  smul M α := α.changeBasis M.unop
  one_smul := changeBasis_one
  mul_smul M M' α := (changeBasis_changeBasis α M'.unop M.unop).symm

/-- The action of `M` is `changeBasis M.unop`. -/
@[simp]
theorem smul_eq_changeBasis (M : (GL (Fin (2 * g)) (ZMod N))ᵐᵒᵖ) (α : FullLevel A N g) :
    M • α = α.changeBasis M.unop :=
  (rfl)

/-! ### The points of a level structure -/

/-- The `S`-points of `A` given by `α`: the image of `v ∈ (ℤ/Nℤ)^{2g}` is the section `v_S` of the
constant group scheme followed by `α` and the inclusion `A[N] ⟶ A`. -/
noncomputable def pointHom (α : FullLevel A N g) :
    LevelGroup.{u} N (2 * g) →* (𝟙_ (Over S) ⟶ A.toOver) :=
  (IsMonHom.monoidHom (α.iso.hom.hom.hom ≫ torsionι (CommGrp.mk A.toOver) N) _).comp
    (constantSection S _)

/-- `α.pointHom v` is the section `v_S` followed by `α` and `A[N] ⟶ A`. -/
theorem pointHom_apply (α : FullLevel A N g) (v : LevelGroup.{u} N (2 * g)) :
    α.pointHom v =
      constantSection S _ v ≫ α.iso.hom.hom.hom ≫ torsionι (CommGrp.mk A.toOver) N :=
  (rfl)

/-- The points of `α.changeBasis M` are those of `α` at the transformed vectors. -/
@[simp]
theorem pointHom_changeBasis (α : FullLevel A N g) (M : GL (Fin (2 * g)) (ZMod N))
    (v : LevelGroup.{u} N (2 * g)) :
    (α.changeBasis M).pointHom v = α.pointHom (levelGroupAut N (2 * g) M v) := by
  simp only [pointHom_apply, changeBasis_iso, Iso.trans_hom, Grp.comp', Mon.comp_hom',
    Category.assoc, constantIso_hom, constantSection_comp_constantMap_assoc,
    MulEquiv.coe_toMonoidHom]

/-- The `i`-th basis point `α(e_i)` of `A[N]`, as an `S`-point of `A`. -/
noncomputable def torsionBasis (α : FullLevel A N g) (i : Fin (2 * g)) : 𝟙_ (Over S) ⟶ A.toOver :=
  α.pointHom ⟨Multiplicative.ofAdd (Pi.single i 1)⟩

/-- The `i`-th basis point is the point given by the `i`-th standard basis vector. -/
theorem torsionBasis_def (α : FullLevel A N g) (i : Fin (2 * g)) :
    α.torsionBasis i = α.pointHom ⟨Multiplicative.ofAdd (Pi.single i 1)⟩ :=
  (rfl)

/-- The basis points of a level-`N` structure are killed by `N`. -/
@[simp]
theorem torsionBasis_pow (α : FullLevel A N g) (i : Fin (2 * g)) : α.torsionBasis i ^ N = 1 := by
  rw [torsionBasis, ← map_pow, levelGroup_pow_eq_one, map_one]

/-- The basis points of a level-`N` structure are `N`-torsion. -/
theorem torsionBasis_zpow (α : FullLevel A N g) (i : Fin (2 * g)) :
    α.torsionBasis i ^ (N : ℤ) = 1 := by
  rw [zpow_natCast, torsionBasis_pow]

/-- The point given by a vector `w` is the combination `∏ i, α(e_i) ^ w_i` of the basis points. -/
theorem pointHom_ofAdd (α : FullLevel A N g) (w : Fin (2 * g) → ZMod N) :
    α.pointHom ⟨Multiplicative.ofAdd w⟩ = ∏ i, α.torsionBasis i ^ (w i).val := by
  rw [levelGroup_eq_prod, map_prod]
  simp only [map_pow, torsionBasis]

/-- Two level structures agree when their composites with the inclusion `A[N] ⟶ A` agree. -/
private theorem ext_of_hom_comp_torsionι {α β : FullLevel A N g}
    (h : α.iso.hom.hom.hom ≫ torsionι (CommGrp.mk A.toOver) N =
      β.iso.hom.hom.hom ≫ torsionι (CommGrp.mk A.toOver) N) : α = β := by
  ext1
  ext1
  ext1
  exact (cancel_mono _).1 h

/-- A level structure is determined by its points. -/
theorem ext_pointHom {α β : FullLevel A N g} (h : α.pointHom = β.pointHom) : α = β :=
  ext_of_hom_comp_torsionι (constant_hom_ext fun v ↦ DFunLike.congr_fun h v)

/-- A level structure is determined by its basis points: two level structures with the same basis
points `α(e_i)` are equal. -/
theorem ext_torsionBasis {α β : FullLevel A N g} (h : ∀ i, α.torsionBasis i = β.torsionBasis i) :
    α = β :=
  ext_pointHom <| MonoidHom.ext fun ⟨w⟩ ↦ by
    rw [← ofAdd_toAdd w, pointHom_ofAdd, pointHom_ofAdd]
    simp only [h]

/-- The `j`-th basis point of `α.changeBasis M` is the combination of the basis points of `α`
given by the `j`-th column of `M`. -/
theorem torsionBasis_changeBasis (α : FullLevel A N g) (M : GL (Fin (2 * g)) (ZMod N))
    (j : Fin (2 * g)) :
    (α.changeBasis M).torsionBasis j =
      ∏ i, α.torsionBasis i ^ ((M : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod N)) i j).val := by
  rw [torsionBasis, pointHom_changeBasis, ← pointHom_ofAdd]
  congr 1
  ext1
  simp only [levelGroupAut_apply_down, toAdd_ofAdd, Matrix.mulVec_single_one, Matrix.col_apply']

/-! ### Transport along isomorphisms of abelian schemes -/

section Transport

variable {B C : AbelianScheme S} [IsCommMonObj B.toOver] [IsCommMonObj C.toOver]

/-- The transport of a level structure along an isomorphism `e : A ≅ B` of abelian schemes: the
level structure `e ∘ α` on `B`, whose basis points are the images under `e` of those of `α`
(`torsionBasis_transport`). -/
noncomputable def transport (α : FullLevel A N g) (e : A ≅ B) : FullLevel B N g :=
  ⟨α.iso ≪≫ torsionMapIso (CommGrp.mkIso (G := CommGrp.mk A.toOver) (H := CommGrp.mk B.toOver)
    (toOverFunctor.mapIso e) (one_hom e.hom) (mul_hom e.hom)) N⟩

/-- The isomorphism of `α.transport e` is that of `α` followed by the isomorphism induced by `e`
on the `N`-torsion. -/
theorem transport_iso (α : FullLevel A N g) (e : A ≅ B) :
    (α.transport e).iso = α.iso ≪≫ torsionMapIso (CommGrp.mkIso (G := CommGrp.mk A.toOver)
      (H := CommGrp.mk B.toOver) (toOverFunctor.mapIso e) (one_hom e.hom) (mul_hom e.hom)) N :=
  (rfl)

/-- The isomorphism of `α.transport e`, followed by the inclusion of the `N`-torsion, is that of
`α` followed by the inclusion and by `e`. -/
@[reassoc]
theorem transport_iso_hom_hom_hom_torsionι (α : FullLevel A N g) (e : A ≅ B) :
    (α.transport e).iso.hom.hom.hom ≫ torsionι (CommGrp.mk B.toOver) N =
      α.iso.hom.hom.hom ≫ torsionι (CommGrp.mk A.toOver) N ≫ toOverHom e.hom := by
  rw [transport, Iso.trans_hom, Grp.comp', Mon.comp_hom', Category.assoc,
    torsionMapIso_hom_hom_hom, torsionMap_ι]
  -- The carrier of `CommGrp.mk A.toOver` is `toOverFunctor.obj A` only up to unfolding, so `rw`
  -- cannot rewrite with `CommGrp.mkIso_hom_hom_hom_hom`; apply it by unification instead.
  exact _ ≫= _ ≫= CommGrp.mkIso_hom_hom_hom_hom _ _ _

/-- The points of `α.transport e` are the images under `e` of those of `α`. -/
@[simp]
theorem pointHom_transport (α : FullLevel A N g) (e : A ≅ B) (v : LevelGroup.{u} N (2 * g)) :
    (α.transport e).pointHom v = α.pointHom v ≫ toOverHom e.hom := by
  rw [pointHom_apply, pointHom_apply, transport_iso_hom_hom_hom_torsionι, Category.assoc,
    Category.assoc]

/-- The basis points of `α.transport e` are the images under `e` of those of `α`. -/
@[simp]
theorem torsionBasis_transport (α : FullLevel A N g) (e : A ≅ B) (i : Fin (2 * g)) :
    (α.transport e).torsionBasis i = α.torsionBasis i ≫ toOverHom e.hom :=
  pointHom_transport α e _

/-- Transport along the identity does nothing. -/
@[simp]
theorem transport_refl (α : FullLevel A N g) : α.transport (Iso.refl A) = α :=
  ext_of_hom_comp_torsionι <| by
    rw [transport_iso_hom_hom_hom_torsionι, Iso.refl_hom, toOverHom_id, Category.comp_id]

/-- Transport along a composite isomorphism is the composite of the transports. -/
theorem transport_trans (α : FullLevel A N g) (e : A ≅ B) (e' : B ≅ C) :
    α.transport (e ≪≫ e') = (α.transport e).transport e' :=
  ext_of_hom_comp_torsionι <| by
    rw [transport_iso_hom_hom_hom_torsionι, transport_iso_hom_hom_hom_torsionι,
      transport_iso_hom_hom_hom_torsionι_assoc, Iso.trans_hom, toOverHom_comp]

/-- Transport commutes with change of basis. -/
theorem transport_changeBasis (α : FullLevel A N g) (e : A ≅ B) (M : GL (Fin (2 * g)) (ZMod N)) :
    (α.changeBasis M).transport e = (α.transport e).changeBasis M :=
  ext_of_hom_comp_torsionι (by simp [transport_iso_hom_hom_hom_torsionι])

end Transport

/-! ### Base change -/

/-- The base change of a level structure along `f : T ⟶ S`: the pullback of `α`, between the base
changes of the constant group scheme and of the `N`-torsion, which are again the constant group
scheme and the `N`-torsion of `A.baseChange f`. -/
noncomputable def baseChange (α : FullLevel A N g) (f : T ⟶ S) :
    FullLevel (A.baseChange f) N g :=
  ⟨(constantBaseChangeIso _ f).symm ≪≫ (Over.pullback f).mapGrp.mapIso α.iso ≪≫
    torsionBaseChangeIso (CommGrp.mk A.toOver) f N⟩

/-- The isomorphism of `α.baseChange f` is the pullback of that of `α`. -/
theorem baseChange_iso (α : FullLevel A N g) (f : T ⟶ S) :
    (α.baseChange f).iso = (constantBaseChangeIso _ f).symm ≪≫
      (Over.pullback f).mapGrp.mapIso α.iso ≪≫ torsionBaseChangeIso (CommGrp.mk A.toOver) f N :=
  (rfl)

/-- Base change commutes with change of basis. -/
theorem baseChange_changeBasis (α : FullLevel A N g) (f : T ⟶ S)
    (M : GL (Fin (2 * g)) (ZMod N)) :
    (α.changeBasis M).baseChange f = (α.baseChange f).changeBasis M := by
  ext1
  rw [baseChange_iso, changeBasis_iso, changeBasis_iso, baseChange_iso, Functor.mapIso_trans,
    Iso.trans_assoc, ← Iso.trans_assoc (constantBaseChangeIso _ f).symm,
    constantBaseChangeIso_symm_trans_mapIso_constantIso, Iso.trans_assoc]
  -- The two sides differ only in how the commutative group object `A.toOver` is bundled.
  rfl

/-- The isomorphism of `α.baseChange f`, followed by the inclusion of the `N`-torsion, is the
pullback of that of `α`, through the identification `constantBaseChangeIso` of constant group
schemes. -/
@[reassoc]
theorem baseChange_iso_hom_hom_hom_torsionι (α : FullLevel A N g) (f : T ⟶ S) :
    (α.baseChange f).iso.hom.hom.hom ≫ torsionι (CommGrp.mk (A.baseChange f).toOver) N =
      (constantBaseChangeIso _ f).inv.hom.hom ≫
        (Over.pullback f).map (α.iso.hom.hom.hom ≫ torsionι (CommGrp.mk A.toOver) N) := by
  simp only [baseChange_iso, Iso.trans_hom, Iso.symm_hom, Grp.comp', Mon.comp_hom',
    Functor.mapIso_hom, Functor.map_comp]
  exact _ ≫= (_ ≫= torsionBaseChangeIso_hom_hom_hom_torsionι (CommGrp.mk A.toOver) f N)

section Coherence

variable {B : AbelianScheme S} [IsCommMonObj B.toOver]

/-- Base change commutes with transport: the pullback of `e ∘ α` is the transport of the pullback
of `α` along the base change of `e`. -/
theorem baseChange_transport (α : FullLevel A N g) (e : A ≅ B) (f : T ⟶ S) :
    (α.transport e).baseChange f =
      (α.baseChange f).transport (B := B.baseChange f) ((baseChangeFunctor f).mapIso e) :=
  ext_of_hom_comp_torsionι <| by
    refine ((baseChange_iso_hom_hom_hom_torsionι _ f).trans ?_).trans
      (transport_iso_hom_hom_hom_torsionι (α.baseChange f) _).symm
    rw [transport_iso_hom_hom_hom_torsionι, baseChange_iso_hom_hom_hom_torsionι_assoc,
      Functor.mapIso_hom, ← Category.assoc]
    -- The base change of `e` is its pullback by definition (`toOverHom_baseChangeFunctor_map`),
    -- and its bundled source is `A.baseChange f` only up to unfolding, so conclude by unification.
    exact (_ ≫= (Over.pullback f).map_comp _ _).trans (Category.assoc _ _ _).symm

/-- Base change is compatible with composition: for `f' : W ⟶ T` and `f' ≫ f = h`, pulling `α`
back along `f` and then along `f'` is pulling it back along `h`, transported along the
identification `baseChangeCompIsoOfEq` of the iterated base change of `A`. -/
theorem baseChange_baseChange {W : Scheme.{u}} (α : FullLevel A N g) (f : T ⟶ S) (f' : W ⟶ T)
    {h : W ⟶ S} (w : f' ≫ f = h) :
    (α.baseChange f).baseChange f' =
      (α.baseChange h).transport (A.baseChangeCompIsoOfEq f' w).symm :=
  ext_of_hom_comp_torsionι <| by
    rw [baseChange_iso_hom_hom_hom_torsionι, baseChange_iso_hom_hom_hom_torsionι,
      transport_iso_hom_hom_hom_torsionι, Iso.symm_hom, toOverHom_baseChangeCompIsoOfEq_inv]
    refine Eq.trans ?_ (baseChange_iso_hom_hom_hom_torsionι_assoc α h _).symm
    -- Move the comparison of iterated pullbacks past the pullback of `α`, then identify the
    -- comparisons of constant group schemes.
    refine Eq.trans ?_ (_ ≫= (Over.pullbackCompIsoOfEq w).inv.naturality _).symm
    exact (((_ ≫= (Over.pullback f').map_comp _ _).trans (Category.assoc _ _ _).symm).trans
      ((ofSpecZBaseChangeIso_inv_app_hom_hom_comp_pullbackCompIsoOfEq_inv_app f f' w _).symm =≫
        _)).trans (Category.assoc _ _ _)

/-- Base change along the identity does nothing: the pullback of `α` along `𝟙 S`, transported
along the identification `baseChangeIdIso` of `A.baseChange (𝟙 S)` with `A`, is `α`. -/
@[simp]
theorem baseChange_id (α : FullLevel A N g) :
    (α.baseChange (𝟙 S)).transport A.baseChangeIdIso = α :=
  ext_of_hom_comp_torsionι <| by
    rw [transport_iso_hom_hom_hom_torsionι, baseChange_iso_hom_hom_hom_torsionι_assoc,
      toOverHom_baseChangeIdIso_hom]
    -- The comparison of constant group schemes along `𝟙 S` is inverse to `Over.pullbackId`; it is
    -- a component of `ofSpecZBaseChangeIso`, so the general lemma applies by unification once the
    -- group scheme over `Spec ℤ` is given.
    have h : (constantBaseChangeIso (LevelGroup.{u} N (2 * g)) (𝟙 S)).inv.hom.hom ≫
        Over.pullbackId.hom.app (constant S (LevelGroup.{u} N (2 * g))).X = 𝟙 _ :=
      ofSpecZBaseChangeIso_inv_app_hom_hom_comp_pullbackId_hom_app
        (ConstantGroup.groupScheme (ULift.{u} ℤ) (LevelGroup.{u} N (2 * g)))
    -- Move `Over.pullbackId` past the pullback of `α`, then cancel it against the comparison.
    exact ((Category.assoc _ _ _).trans (_ ≫= Over.pullbackId.hom.naturality _)).trans
      ((Category.assoc _ _ _).symm.trans ((h =≫ _).trans (Category.id_comp _)))

end Coherence

/-- The points of `α.baseChange f` are the pullbacks of those of `α`: under the identification
`baseChangeSectionMulEquiv` of sections of `A.baseChange f` with points of `A` over `f`, the point
of `α.baseChange f` given by `v` is that of `α` restricted along `f`. -/
@[simp]
theorem pointHom_baseChange (α : FullLevel A N g) (f : T ⟶ S) (v : LevelGroup.{u} N (2 * g)) :
    baseChangeSectionMulEquiv f (Grp.mk A.toOver) ((α.baseChange f).pointHom v) =
      toUnit (Over.mk f) ≫ α.pointHom v := by
  rw [pointHom_apply, baseChange_iso_hom_hom_hom_torsionι]
  refine (congrArg (baseChangeSectionMulEquiv f _) (Category.assoc _ _ _).symm).trans ?_
  exact (baseChangeSectionMulEquiv_comp_map f _ _).trans
    ((constantSection_baseChange f v =≫ _).trans (Category.assoc _ _ _))

/-- The basis points of `α.baseChange f` are the pullbacks along `f` of the basis points of `α`,
through the identification `baseChangeSectionMulEquiv`. -/
@[simp]
theorem torsionBasis_baseChange (α : FullLevel A N g) (f : T ⟶ S) (i : Fin (2 * g)) :
    baseChangeSectionMulEquiv f (Grp.mk A.toOver) ((α.baseChange f).torsionBasis i) =
      toUnit (Over.mk f) ≫ α.torsionBasis i :=
  pointHom_baseChange α f _

end FullLevel

end TauCeti.AlgebraicGeometry.AbelianScheme
