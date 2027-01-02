/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.SymmetricStructure
public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.Algebra.Homology.ModuleCat.HomotopyCofiber

/-!
# The algebraic boundary of a symmetric structure

For an `ε`-symmetric structure `S` of dimension `n` on a cochain complex `C`, the cone
of its adjoint carries an `ε`-symmetric structure of dimension `n - 1`. This is the
algebraic model for the pairing on boundary cochains. In degree `p` we write the
dual coordinate first, so a pair `(α, x)` consists of a functional on `C^(n-p)`
and an element of `C^(p+1)`. The two summands pair by signed evaluation.

The main results are `isStrict_boundary_iff` (strictness is equivalent to termwise
reflexivity), `comap_boundaryIso_hom` (pairing-preserving chain isomorphisms induce
pairing-preserving boundary isomorphisms) and `boundarySplitting` (the adjoint sequence
splits degreewise for reflexive terms). For finite projective terms this makes the
shifted dual Lagrangian. No Poincaré hypothesis on `S` is needed. The underlying sequence
`C∨[-n] ⟶ cone(S.adjoint) ⟶ C[1]` is `mappingCone.triangleRotateShortComplex`.
For reflexive terms, the pairing identifies this quotient with the shifted dual
of the first term.

The signs follow A. Abdurrahman and A. Venkatesh, *Symplectic L-functions and
symplectic Reidemeister torsion (mod squares)*, arXiv:2303.13436v1, Appendix A.5,
diagram (A.9).
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace CochainComplex.SymmetricStructure

variable {R : Type u} [CommRing R] {C D : CochainComplex (ModuleCat.{u} R) ℤ}
  {n : ℤ} {ε : ℤˣ} (S : SymmetricStructure C n ε)

/-- Coordinates on the algebraic boundary in degree `p`, with `q = n - 1 - p`.
The dual coordinate comes from the target of the adjoint. -/
def boundaryXEquiv {p q : ℤ} (h : p + q = n - 1) :
    (mappingCone S.adjoint).X p ≃ₗ[R] Module.Dual R (C.X (q + 1)) × C.X (p + 1) :=
  (HomologicalComplex.homotopyCofiber.XEquiv S.adjoint (i := p) (j := p + 1) rfl).trans
    ((linearDualXEquiv C (p := q + 1) (n := p + -n) (by omega)).prodCongr
      (LinearEquiv.refl R _))

/-- The coordinates are the two cone projections, with the functional interpreted
by `CochainComplex.linearDualXEquiv`. -/
theorem boundaryXEquiv_apply {p q : ℤ} (h : p + q = n - 1)
    (x : (mappingCone S.adjoint).X p) :
    S.boundaryXEquiv h x =
      (linearDualXEquiv C (p := q + 1) (n := p + -n) (by omega)
        (((mappingCone.snd S.adjoint).v p p (add_zero p)).hom x),
       ((mappingCone.fst S.adjoint).val.v p (p + 1) rfl).hom x) := by
  -- The cone projections are the homotopy cofiber projections in cochain notation.
  exact congrArg ((linearDualXEquiv C (p := q + 1) (n := p + -n) (by omega)).prodCongr
    (LinearEquiv.refl R (C.X (p + 1))))
    (HomologicalComplex.homotopyCofiber.XEquiv_apply S.adjoint (i := p) (j := p + 1) rfl x)

/-- The shifted source coordinate of the cone differential is `-d x`. -/
@[simp]
theorem boundaryXEquiv_d_snd {p q : ℤ} (h : p + 1 + q = n - 1)
    (x : (mappingCone S.adjoint).X p) :
    (S.boundaryXEquiv h (((mappingCone S.adjoint).d p (p + 1)).hom x)).2 =
      -(C.d (p + 1) (p + 1 + 1)).hom
        (S.boundaryXEquiv (q := q + 1) (by omega) x).2 := by
  simp only [boundaryXEquiv_apply, mappingCone.d_fst_v_apply S.adjoint p _ _ rfl rfl]

/-- The dual coordinate of the cone differential, evaluated on a complementary term,
is the sum of the original pairing and the signed transpose differential. -/
@[simp]
theorem boundaryXEquiv_d_fst_apply {p q : ℤ} (h : p + 1 + q = n - 1)
    (x : (mappingCone S.adjoint).X p) (y : C.X (q + 1)) :
    (S.boundaryXEquiv h (((mappingCone S.adjoint).d p (p + 1)).hom x)).1 y =
      S.pairing (p + 1) (q + 1) (by omega)
          (S.boundaryXEquiv (q := q + 1) (by omega) x).2 y +
        (p + 1).negOnePow • (S.boundaryXEquiv (q := q + 1) (by omega) x).1
          ((C.d (q + 1) (q + 1 + 1)).hom y) := by
  simp only [boundaryXEquiv_apply, mappingCone.d_snd_v_apply S.adjoint p _ rfl,
    map_add, LinearMap.add_apply, shiftFunctor_obj_d',
    ModuleCat.hom_smul, LinearMap.smul_apply, map_zsmul_unit,
    linearDualXEquiv_d_apply (p := q + 1 + 1) (n := p + -n) (by omega)]
  rw [S.linearDualXEquiv_adjoint_f_apply, smul_smul, ← Int.negOnePow_add,
    (Int.negOnePow_eq_iff (-n + (p + 1 + -n)) (p + 1)).2 ⟨-n, by ring⟩]

@[simps! apply_apply]
private def boundaryPairing (p q : ℤ) (h : p + q = n - 1) :
    (mappingCone S.adjoint).X p →ₗ[R] (mappingCone S.adjoint).X q →ₗ[R] R :=
  let e := (S.boundaryXEquiv h).toLinearMap
  let f := (S.boundaryXEquiv ((add_comm q p).trans h)).toLinearMap
  p.negOnePow • ((LinearMap.fst R _ _ ∘ₗ e).compl₂ (LinearMap.snd R _ _ ∘ₗ f)) +
    (ε * ((p + 1) * q).negOnePow) •
      ((LinearMap.fst R _ _ ∘ₗ f).compl₂ (LinearMap.snd R _ _ ∘ₗ e)).flip

private theorem boundaryPairing_closed (p q : ℤ) (h : p + 1 + q = n - 1)
    (x : (mappingCone S.adjoint).X p) (y : (mappingCone S.adjoint).X q) :
    S.boundaryPairing (p + 1) q h (((mappingCone S.adjoint).d p (p + 1)).hom x) y +
      p.negOnePow • S.boundaryPairing p (q + 1) (by omega) x
        (((mappingCone S.adjoint).d q (q + 1)).hom y) = 0 := by
  -- Symmetry cancels the two terms coming from the adjoint in the cone differential.
  simp only [boundaryPairing_apply_apply, boundaryXEquiv_d_fst_apply, boundaryXEquiv_d_snd,
    map_neg, smul_add, smul_neg, smul_smul, Int.units_mul_self, one_smul]
  rw [S.pairing_symm (p + 1) (q + 1), smul_smul, Int.negOnePow_succ, neg_mul, Units.neg_smul]
  have hs : ε * ((p + 1 + 1) * q).negOnePow =
      p.negOnePow * (ε * ((p + 1) * (q + 1)).negOnePow) * (q + 1).negOnePow := by
    rw [mul_left_comm p.negOnePow, mul_assoc, ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨-p - 1, by ring⟩
  rw [hs, mul_assoc p.negOnePow]
  abel

/-- The algebraic boundary of an `ε`-symmetric structure of dimension `n`. Its pairing
on the cone of the adjoint has dimension `n - 1` and the same symmetry sign. -/
def boundary : SymmetricStructure (mappingCone S.adjoint) (n - 1) ε where
  pairing := S.boundaryPairing
  pairing_d_add_pairing_d_eq_zero p p' q q' hp hq h x y := by
    subst p' q'
    exact S.boundaryPairing_closed p q h x y
  pairing_symm p q h x y := by
    simp only [boundaryPairing_apply_apply, smul_add, smul_smul]
    rw [add_comm]
    congr 2
    · rw [add_mul, one_mul, Int.negOnePow_add, mul_assoc]
    · rw [add_mul, one_mul, mul_comm q p, Int.negOnePow_add, ← mul_assoc ε _ p.negOnePow,
        ← mul_assoc, Int.units_mul_self, one_mul]

/-- In degrees `p + q = n - 1` the boundary pairing is
`(-1)^p α(y) + ε (-1)^(pq+q) β(x)` on `(α, x)` and `(β, y)`. -/
theorem boundary_pairing (p q : ℤ) (h : p + q = n - 1)
    (x : (mappingCone S.adjoint).X p) (y : (mappingCone S.adjoint).X q) :
    S.boundary.pairing p q h x y =
      p.negOnePow • (S.boundaryXEquiv h x).1 (S.boundaryXEquiv ((add_comm q p).trans h) y).2 +
        (ε * ((p + 1) * q).negOnePow) •
          (S.boundaryXEquiv ((add_comm q p).trans h) y).1 (S.boundaryXEquiv h x).2 :=
  S.boundaryPairing_apply_apply p q h x y

/-- The boundary adjoint in degree `p` is invertible exactly when the term of `C`
in degree `p + 1` is reflexive. The dual coordinate already pairs perfectly on the left. -/
theorem isIso_boundary_adjoint_f_iff (p : ℤ) :
    IsIso (S.boundary.adjoint.f p) ↔ Module.IsReflexive R (C.X (p + 1)) := by
  let q := n - 1 - p
  have h : p + q = n - 1 := by dsimp [q]; omega
  let e := S.boundaryXEquiv h
  let f := (S.boundaryXEquiv ((add_comm q p).trans h)).trans (LinearEquiv.prodComm R _ _)
  let g := (Module.dualProdDualEquivDual R (C.X (q + 1))
    (Module.Dual R (C.X (p + 1)))).trans f.dualMap
  let σ := ε * ((p + 1) * q).negOnePow
  have he : ⇑(S.boundary.pairing p q h) = ⇑g ∘
      Prod.map (fun a ↦ p.negOnePow • a)
        ((fun b ↦ σ • b) ∘ ⇑(Module.Dual.eval R (C.X (p + 1)))) ∘ ⇑e := by
    funext x
    ext y
    simp [boundary_pairing, e, g, f, σ]
  rw [isIso_adjoint_f_iff_bijective _ h, he, g.bijective.of_comp_iff',
    e.bijective.of_comp_iff, Prod.map_bijective, (MulAction.bijective σ).of_comp_iff',
    and_iff_right (MulAction.bijective p.negOnePow)]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.bijective_dual_eval'⟩

/-- The boundary is strict exactly when all terms of the original complex are reflexive. -/
theorem isStrict_boundary_iff : S.boundary.IsStrict ↔ ∀ p, Module.IsReflexive R (C.X p) := by
  simp only [isStrict_iff_isIso_adjoint_f, isIso_boundary_adjoint_f_iff]
  exact ((Equiv.addRight (1 : ℤ)).surjective.forall
    (p := fun i ↦ Module.IsReflexive R (C.X i))).symm

/-- Every symmetric structure on a complex of reflexive modules (in particular, finite
projective modules) has strict boundary, even when the structure itself is degenerate. -/
@[simp]
theorem isStrict_boundary [∀ p, Module.IsReflexive R (C.X p)] : S.boundary.IsStrict :=
  S.isStrict_boundary_iff.mpr inferInstance

section Isometry

variable {T : SymmetricStructure D n ε} (e : C ≅ D) (he : T.comap e.hom = S)

/-- The isomorphism of algebraic boundaries induced by a pairing-preserving chain isomorphism. -/
def boundaryIso : mappingCone S.adjoint ≅ mappingCone T.adjoint :=
  mappingCone.mapIso e (asIso ((TauCeti.linearHomComplexPrecomp R e.inv _)⟦-n⟧'))
    (S.adjoint_comp_of_comap_eq e he)

/-- The identity isometry induces the identity on the algebraic boundary. -/
@[simp]
theorem boundaryIso_refl :
    S.boundaryIso (T := S) (Iso.refl C) (by simp) = Iso.refl _ := by
  apply Iso.ext
  simp only [boundaryIso, mappingCone.mapIso_hom, asIso_hom, Iso.refl_hom, Iso.refl_inv,
    TauCeti.linearHomComplexPrecomp_id, CategoryTheory.Functor.map_id, mappingCone.map_id]

/-- Passing to the algebraic boundary preserves composition of isometries. -/
theorem boundaryIso_trans {E : CochainComplex (ModuleCat.{u} R) ℤ}
    {U : SymmetricStructure E n ε} (e' : D ≅ E) (he' : U.comap e'.hom = T) :
    S.boundaryIso e he ≪≫ T.boundaryIso e' he' =
      S.boundaryIso (T := U) (e ≪≫ e') (by rw [Iso.trans_hom, comap_comp, he', he]) := by
  apply Iso.ext
  simp only [boundaryIso, Iso.trans_hom, Iso.trans_inv, mappingCone.mapIso_hom, asIso_hom,
    ← mappingCone.map_comp, ← Functor.map_comp, ← TauCeti.linearHomComplexPrecomp_comp]

/-- The inverse boundary map is induced by the inverse chain isomorphism. -/
@[simp]
theorem boundaryIso_inv :
    (S.boundaryIso e he).inv = (T.boundaryIso e.symm
      (by rw [Iso.symm_hom, ← he, ← comap_comp, e.inv_hom_id, comap_id])).hom := by
  apply Iso.inv_ext
  simp only [boundaryIso, mappingCone.mapIso_hom, asIso_hom, Iso.symm_hom, Iso.symm_inv,
    ← mappingCone.map_comp, ← Functor.map_comp, ← TauCeti.linearHomComplexPrecomp_comp,
    e.hom_inv_id, TauCeti.linearHomComplexPrecomp_id, CategoryTheory.Functor.map_id,
    mappingCone.map_id]

/-- Passing to the algebraic boundary commutes with reversing an isometry. -/
theorem boundaryIso_symm :
    (S.boundaryIso e he).symm = T.boundaryIso e.symm
      (by rw [Iso.symm_hom, ← he, ← comap_comp, e.inv_hom_id, comap_id]) :=
  Iso.ext (S.boundaryIso_inv e he)

/-- The boundary isomorphism acts on the included shifted dual by the inverse transpose. -/
@[reassoc (attr := simp)]
theorem inr_boundaryIso_hom :
    mappingCone.inr S.adjoint ≫ (S.boundaryIso e he).hom =
      (TauCeti.linearHomComplexPrecomp R e.inv _)⟦-n⟧' ≫ mappingCone.inr T.adjoint :=
  (mappingCone.triangleMap _ _ _ _ (S.adjoint_comp_of_comap_eq e he)).comm₂

/-- On the cone quotient the boundary isomorphism induces the shifted chain isomorphism. -/
@[reassoc (attr := simp)]
theorem boundaryIso_hom_triangle_mor₃ :
    (S.boundaryIso e he).hom ≫ (mappingCone.triangle T.adjoint).mor₃ =
      (mappingCone.triangle S.adjoint).mor₃ ≫ e.hom⟦(1 : ℤ)⟧' :=
  (mappingCone.triangleMap _ _ _ _ (S.adjoint_comp_of_comap_eq e he)).comm₃.symm

/-- In boundary coordinates a pairing-preserving chain isomorphism acts by its
inverse transpose on the functional and by itself on the vector. -/
@[simp]
theorem boundaryXEquiv_boundaryIso_hom_f {p q : ℤ} (h : p + q = n - 1)
    (x : (mappingCone S.adjoint).X p) :
    T.boundaryXEquiv h (((S.boundaryIso e he).hom.f p).hom x) =
      ((e.inv.f (q + 1)).hom.dualMap (S.boundaryXEquiv h x).1,
       (e.hom.f (p + 1)).hom (S.boundaryXEquiv h x).2) := by
  simp only [boundaryXEquiv_apply, boundaryIso, mappingCone.mapIso_hom,
    ← ModuleCat.comp_apply, mappingCone.map_f_snd_v, mappingCone.map_f_fst_v]
  simp only [ModuleCat.comp_apply, asIso_hom, shiftFunctor_map_f', Prod.mk.injEq, and_true]
  ext y
  rw [linearDualXEquiv_linearHomComplexPrecomp_f_apply, LinearMap.dualMap_apply]

/-- The induced isomorphism preserves the boundary pairing. -/
@[simp]
theorem comap_boundaryIso_hom :
    T.boundary.comap (S.boundaryIso e he).hom = S.boundary := by
  ext p q h x y
  simp only [comap_pairing, boundary_pairing, boundaryXEquiv_boundaryIso_hom_f,
    LinearMap.dualMap_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    e.hom_inv_id, HomologicalComplex.id_f, ModuleCat.id_apply]

end Isometry

section Quotient

/-- The cone inclusion places a functional in the dual coordinate. -/
@[simp]
theorem boundaryXEquiv_inr_f {p q : ℤ} (h : p + q = n - 1)
    (α : ((linearDual R C)⟦-n⟧).X p) :
    (dsimp% only [shiftFunctor_obj_X', linearHomComplex_X]
      S.boundaryXEquiv h (((mappingCone.inr S.adjoint).f p).hom α)) =
      (linearDualXEquiv C (p := q + 1) (n := p + -n) (by omega) α, 0) := by
  rw [boundaryXEquiv_apply]
  simp only [mappingCone.inr_f_snd_v_apply, mappingCone.inr_f_fst_v_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply]

/-- The graded inclusion of the shifted source places a vector in the second coordinate. -/
@[simp]
theorem boundaryXEquiv_inl_v {p q : ℤ} (h : p + q = n - 1) (x : C.X (p + 1)) :
    S.boundaryXEquiv h (((mappingCone.inl S.adjoint).v (p + 1) p (by omega)).hom x) =
      (0, x) := by
  rw [boundaryXEquiv_apply]
  simp only [← ModuleCat.comp_apply, mappingCone.inl_v_snd_v, mappingCone.inl_v_fst_v,
    ModuleCat.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]

/-- Reconstruct a boundary element by adding the inclusions of its two coordinates. -/
@[simp]
theorem boundaryXEquiv_symm_apply {p q : ℤ} (h : p + q = n - 1)
    (y : Module.Dual R (C.X (q + 1)) × C.X (p + 1)) :
    (S.boundaryXEquiv h).symm y =
      ((mappingCone.inr S.adjoint).f p).hom
        ((linearDualXEquiv C (p := q + 1) (n := p + -n) (by omega)).symm y.1) +
      ((mappingCone.inl S.adjoint).v (p + 1) p (by omega)).hom y.2 := by
  rw [LinearEquiv.symm_apply_eq]
  simp

/-- Pairing against the included shifted dual reads off the shifted source coordinate. -/
@[simp]
theorem boundary_pairing_inr_f {p q : ℤ} (h : p + q = n - 1)
    (x : (mappingCone S.adjoint).X p) (β : ((linearDual R C)⟦-n⟧).X q) :
    (dsimp% only [shiftFunctor_obj_X', linearHomComplex_X]
      S.boundary.pairing p q h x (((mappingCone.inr S.adjoint).f q).hom β)) =
      (ε * ((p + 1) * q).negOnePow) •
        linearDualXEquiv C (p := p + 1) (n := q + -n) (by omega) β (S.boundaryXEquiv h x).2 := by
  rw [boundary_pairing, boundaryXEquiv_inr_f, map_zero, smul_zero, zero_add]

/-- The shifted dual is isotropic in the algebraic boundary. -/
@[reassoc (attr := simp)]
theorem inr_boundary_adjoint_precomp_inr :
    mappingCone.inr S.adjoint ≫ S.boundary.adjoint ≫
      (TauCeti.linearHomComplexPrecomp R (mappingCone.inr S.adjoint) _)⟦-(n - 1)⟧' = 0 := by
  ext p : 1
  refine linearDual_X_hom_ext (p := n - 1 - p) (n := p + -(n - 1)) (by omega) fun α β ↦ ?_
  simp only [HomologicalComplex.comp_f, shiftFunctor_map_f', ModuleCat.hom_comp,
    LinearMap.comp_apply, HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [linearDualXEquiv_linearHomComplexPrecomp_f_apply, linearDualXEquiv_adjoint_f_apply,
    boundary_pairing_inr_f, boundaryXEquiv_inr_f]
  simp

/-- The adjoint on the quotient by the shifted dual. The quotient is `C[1]` via the
third map of the cone triangle, which is minus the projection to the source coordinate. -/
def boundaryQuotientAdjoint :
    C⟦(1 : ℤ)⟧ ⟶ (linearDual R ((linearDual R C)⟦-n⟧))⟦-(n - 1)⟧ :=
  let h := mappingCone.shortExact_triangleRotateShortComplex S.adjoint
  letI := h.epi_g
  h.exact.desc _ S.inr_boundary_adjoint_precomp_inr

/-- The adjoint restricted in the second variable to the shifted dual factors
through the canonical quotient of the cone. -/
@[reassoc (attr := simp)]
theorem triangle_mor₃_boundaryQuotientAdjoint :
    (mappingCone.triangle S.adjoint).mor₃ ≫ S.boundaryQuotientAdjoint =
      S.boundary.adjoint ≫
        (TauCeti.linearHomComplexPrecomp R (mappingCone.inr S.adjoint) _)⟦-(n - 1)⟧' := by
  have h := mappingCone.shortExact_triangleRotateShortComplex S.adjoint
  have := h.epi_g
  exact h.exact.g_desc _ S.inr_boundary_adjoint_precomp_inr

/-- The quotient adjoint is signed bidual evaluation. The leading minus sign comes
from the third arrow of Mathlib's cone triangle. -/
@[simp]
theorem linearDualXEquiv_boundaryQuotientAdjoint_f_apply {p q : ℤ}
    (h : q + (p + -(n - 1)) = 0) (x : C.X (p + 1)) (β : ((linearDual R C)⟦-n⟧).X q) :
    (dsimp% only [shiftFunctor_obj_X', linearHomComplex_X]
      linearDualXEquiv ((linearDual R C)⟦-n⟧) h ((S.boundaryQuotientAdjoint.f p).hom x) β) =
      -(ε * ((p + 1) * q).negOnePow) •
        linearDualXEquiv C (p := p + 1) (n := q + -n) (by omega) β x := by
  have hf := HomologicalComplex.congr_hom S.triangle_mor₃_boundaryQuotientAdjoint p
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hf
  have hi := congrArg (((mappingCone.inl S.adjoint).v (p + 1) p (by omega)) ≫ ·) hf
  rw [← Category.assoc, mappingCone.inl_v_triangle_mor₃_f, Preadditive.neg_comp] at hi
  simp only [shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv,
    Category.id_comp, shiftFunctor_map_f'] at hi
  rw [neg_eq_iff_eq_neg] at hi
  rw [hi]
  simp only [ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    map_neg, Units.neg_smul]
  rw [linearDualXEquiv_linearHomComplexPrecomp_f_apply, linearDualXEquiv_adjoint_f_apply,
    boundary_pairing_inr_f, boundaryXEquiv_inl_v]

/-- For reflexive terms, the pairing identifies the cone quotient `C[1]` with the
shifted dual of the isotropic subcomplex `C∨[-n]`. -/
instance isIso_boundaryQuotientAdjoint [∀ i, Module.IsReflexive R (C.X i)] :
    IsIso S.boundaryQuotientAdjoint := by
  suffices ∀ p, IsIso (S.boundaryQuotientAdjoint.f p) from
    HomologicalComplex.Hom.isIso_of_components _
  intro p
  rw [ConcreteCategory.isIso_iff_bijective]
  let q := n - 1 - p
  let e := linearDualXEquiv C (p := p + 1) (n := q + -n) (by dsimp [q]; omega)
  let f := linearDualXEquiv ((linearDual R C)⟦-n⟧) (p := q) (n := p + -(n - 1))
    (by dsimp [q]; omega)
  let σ := -(ε * ((p + 1) * q).negOnePow)
  have he : ⇑f ∘ ⇑(S.boundaryQuotientAdjoint.f p).hom =
      (fun b ↦ σ • b) ∘ ⇑e.dualMap ∘ ⇑(Module.Dual.eval R (C.X (p + 1))) := by
    funext x
    ext β
    simp [f, e, σ]
  rw [← f.bijective.of_comp_iff', he]
  exact (MulAction.bijective σ).comp
    (e.dualMap.bijective.comp (Module.bijective_dual_eval R (C.X (p + 1))))

/-- For reflexive terms, the inclusion of the shifted dual and its adjoint quotient
form a degreewise split exact sequence. The splitting transports Mathlib's
`mappingCone.triangleRotateShortComplexSplitting` along `boundaryQuotientAdjoint`. -/
def boundarySplitting [∀ i, Module.IsReflexive R (C.X i)] (p : ℤ) :
    ((ShortComplex.mk _ _ S.inr_boundary_adjoint_precomp_inr).map
      (HomologicalComplex.eval _ _ p)).Splitting :=
  (mappingCone.triangleRotateShortComplexSplitting S.adjoint p).ofIso
    ((HomologicalComplex.eval _ _ p).mapShortComplex.mapIso
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso S.boundaryQuotientAdjoint)
        (by simp)
        (by
          rw [Iso.refl_hom, Category.id_comp]
          exact S.triangle_mor₃_boundaryQuotientAdjoint.symm)))

variable [∀ i, Module.IsReflexive R (C.X i)]

/-- The retraction in the adjoint sequence projects to the functional. -/
@[simp]
theorem boundarySplitting_r (p : ℤ) :
    (S.boundarySplitting p).r = (mappingCone.snd S.adjoint).v p p (add_zero p) := by
  simp [boundarySplitting]

/-- The section in the adjoint sequence uses the inverse quotient adjoint
and the negative of the graded inclusion of the source. -/
@[simp]
theorem boundarySplitting_s (p : ℤ) :
    (S.boundarySplitting p).s = -((inv S.boundaryQuotientAdjoint).f p ≫
      (mappingCone.inl S.adjoint).v (p + 1) p (by omega)) := by
  simp [boundarySplitting]

end Quotient

end CochainComplex.SymmetricStructure
