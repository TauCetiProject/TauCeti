/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Algebra.Homology.LinearHomComplex.Shift

/-!
# Symmetric structures on cochain complexes

Let `C` be a cochain complex of modules over a commutative ring `R`, `n` an integer and `ε` a sign.
An **`ε`-symmetric structure of dimension `n`** on `C` is a degree-zero chain map
`T : C ⊗ C → R[-n]` with `T(x, y) = ε (-1)^(p q) T(y, x)` for `x` of degree `p` and `y` of degree
`q`. We record it, as `CochainComplex.SymmetricStructure`, through its components: a bilinear
pairing of `Cᵖ` with `C^q` for every `p + q = n`, which is

* *closed*: `T(d x, y) + (-1)ᵖ T(x, d y) = 0` for `x` of degree `p`, which says that `T` is a
  chain map for the Koszul differential `d (x ⊗ y) = d x ⊗ y + (-1)ᵖ x ⊗ d y`, and
* *`ε`-symmetric*: `T(x, y) = ε (-1)^(p q) T(y, x)`.

Its **adjoint** `C ⟶ C∨⟦-n⟧` (`CochainComplex.SymmetricStructure.adjoint`) sends `x` of degree `p`
to the linear form `y ↦ T(x, y)` on `C^(n - p)`, where `C∨` is the dual complex
`CochainComplex.linearDual` with differential `d f = (-1)^(q + 1) f ∘ d` in degree `q`. The
signs of the dual and of the shift by `-n` combine so that no further sign is needed. The
structure is **Poincaré** when the adjoint is a quasi-isomorphism and **strict** when it is an
isomorphism of complexes; these are distinct predicates on the same data. Strictness is a
termwise condition: it holds exactly when every pairing of `Cᵖ` with `C^(n - p)` is perfect.

Shifting `C` by `a` turns an `ε`-symmetric structure of dimension `n` into a
`(-1)^a ε`-symmetric structure of dimension `n - 2a` on `C⟦a⟧`, with pairing
`(-1)^(a p) T(x, y)` for `x` of degree `p` of `C⟦a⟧`. In particular one shift turns a
skew-symmetric structure of dimension `3` into a symmetric one of dimension `1`. Shifting
preserves both predicates.

## Main definitions

* `CochainComplex.SymmetricStructure C n ε`: `ε`-symmetric structures of dimension `n` on `C`.
* `CochainComplex.SymmetricStructure.adjoint`: the adjoint chain map `C ⟶ C∨⟦-n⟧`.
* `CochainComplex.SymmetricStructure.IsPoincare` and `CochainComplex.SymmetricStructure.IsStrict`:
  the adjoint is a quasi-isomorphism, respectively an isomorphism.
* `CochainComplex.SymmetricStructure.comap`: the pullback of a structure along a chain map.
* `CochainComplex.SymmetricStructure.shift`: the shifted structure on `C⟦a⟧`.
* `CochainComplex.SymmetricStructure.single`: the structure on a module placed in a single degree
  `p`, of dimension `2p`, given by a bilinear form.

## Main results

* `CochainComplex.SymmetricStructure.linearDualXEquiv_adjoint_f_apply`: the adjoint sends `x` to
  the form `y ↦ T(x, y)`.
* `CochainComplex.SymmetricStructure.isStrict_iff_isPerfPair`: a structure is strict exactly when
  all its pairings are perfect, and `CochainComplex.SymmetricStructure.IsStrict.isPoincare`: a
  strict structure is Poincaré.
* `CochainComplex.SymmetricStructure.IsStrict.isReflexive`: every term of a strict structure is
  reflexive, hence finite-dimensional over a field.
* `CochainComplex.SymmetricStructure.adjoint_comap`,
  `CochainComplex.SymmetricStructure.isStrict_comap_iff` and
  `CochainComplex.SymmetricStructure.isPoincare_comap_iff`: the adjoint of a pullback, and the
  invariance of both predicates under isomorphisms.
* `CochainComplex.SymmetricStructure.adjoint_shift`: the adjoint of the shift is the shift of the
  adjoint, followed by the comparison `CochainComplex.shiftLinearDualShiftIso`; hence
  `CochainComplex.SymmetricStructure.isStrict_shift_iff` and
  `CochainComplex.SymmetricStructure.isPoincare_shift_iff`.
* `CochainComplex.SymmetricStructure.isStrict_single_iff`: the structure given by a form in a
  single degree is strict exactly when the form is a perfect pairing.

## Implementation notes

The pairing is indexed by pairs of degrees `p`, `q` with a proof of `p + q = n`, rather than by
`p` alone, so that the closedness and symmetry laws can be stated without transporting terms
between propositionally equal degrees. The proof argument is a proposition, so a structure is
determined by its pairings (`CochainComplex.SymmetricStructure.ext`).

This is the strict bilinear form of a symmetric structure. Ranicki's symmetric structures up to
coherent homotopy, the cycles of homotopy fixed points, are in
`TauCeti/Algebra/Homology/Involution/HomotopyFixedPoints.lean`.

## References

* A. Abdurrahman, A. Venkatesh, *Symplectic L-functions and symplectic Reidemeister torsion
  (mod squares)*, arXiv:2303.13436v1, Appendix A.1–A.3, (A.6)–(A.7) and Remark A.1.
* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1.
-/

public section

noncomputable section

open CategoryTheory CochainComplex.HomComplex

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- An **`ε`-symmetric structure of dimension `n`** on a cochain complex `C` of modules: a
degree-zero chain map `C ⊗ C → R[-n]` that is `ε`-symmetric up to the Koszul sign, recorded by its
bilinear components `Cᵖ × C^q → R` for `p + q = n`. -/
structure SymmetricStructure (C : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) (ε : ℤˣ) where
  /-- The pairing `T` of `Cᵖ` with `C^q`, for `p + q = n`. -/
  pairing (p q : ℤ) (h : p + q = n) : C.X p →ₗ[R] C.X q →ₗ[R] R
  /-- Closedness: `T(d x, y) + (-1)ᵖ T(x, d y) = 0` for `x` of degree `p`. -/
  pairing_d_add_pairing_d_eq_zero (p p' q q' : ℤ) (hp : p + 1 = p') (hq : q + 1 = q')
    (h : p' + q = n) (x : C.X p) (y : C.X q) :
    pairing p' q h ((C.d p p').hom x) y +
      p.negOnePow • pairing p q' (by omega) x ((C.d q q').hom y) = 0
  /-- `ε`-symmetry: `T(x, y) = ε (-1)^(p q) T(y, x)` for `x` of degree `p` and `y` of degree `q`. -/
  pairing_symm (p q : ℤ) (h : p + q = n) (x : C.X p) (y : C.X q) :
    pairing p q h x y = (ε * (p * q).negOnePow) • pairing q p ((add_comm q p).trans h) y x

namespace SymmetricStructure

variable {C : CochainComplex (ModuleCat.{u} R) ℤ} {n : ℤ} {ε : ℤˣ}

/-- A symmetric structure is determined by its pairings. -/
@[ext]
theorem ext {S S' : SymmetricStructure C n ε}
    (h : ∀ p q (hpq : p + q = n) x y, S.pairing p q hpq x y = S'.pairing p q hpq x y) :
    S = S' := by
  cases S; cases S'
  congr
  ext p q hpq x y
  exact h p q hpq x y

variable (S : SymmetricStructure C n ε)

/-- Closedness, solved for the term with the differential on the left:
`T(d x, y) = -(-1)ᵖ T(x, d y)` for `x` of degree `p`. -/
theorem pairing_d_eq_neg_pairing_d (p p' q q' : ℤ) (hp : p + 1 = p') (hq : q + 1 = q')
    (h : p' + q = n) (x : C.X p) (y : C.X q) :
    S.pairing p' q h ((C.d p p').hom x) y =
      -(p.negOnePow • S.pairing p q' (by omega) x ((C.d q q').hom y)) :=
  eq_neg_of_add_eq_zero_left (S.pairing_d_add_pairing_d_eq_zero p p' q q' hp hq h x y)

/-- The **adjoint** `C ⟶ C∨⟦-n⟧` of a symmetric structure. It sends `x` of degree `p` to the linear
form `y ↦ T(x, y)` on `C^(n - p)`, which lies in degree `p - n` of the dual complex `C∨`
(`CochainComplex.SymmetricStructure.linearDualXEquiv_adjoint_f_apply`). It commutes with the
differentials by closedness. -/
def adjoint : C ⟶ (linearDual R C)⟦-n⟧ where
  f p := ModuleCat.ofHom <|
    (linearDualXEquiv C (p := n - p) (n := p + -n) (by omega)).symm.toLinearMap ∘ₗ
      S.pairing p (n - p) (by omega)
  comm' p p' hpp' := by
    obtain rfl : p + 1 = p' := hpp'
    refine linearDual_X_hom_ext (p := n - (p + 1)) (n := p + 1 + -n) (by omega) fun x y ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, shiftFunctor_obj_d', ModuleCat.hom_smul,
      LinearMap.smul_apply, map_zsmul_unit,
      linearDualXEquiv_d_apply (p := n - p) (n := p + -n) (by omega), ModuleCat.hom_ofHom,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      S.pairing_d_eq_neg_pairing_d p (p + 1) (n - (p + 1)) (n - p) rfl (by omega)]
    rw [smul_smul, ← Int.negOnePow_add, ← Units.neg_smul, ← Int.negOnePow_succ]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨-n, by ring⟩

/-- The adjoint sends `x` of degree `p` to the form `y ↦ T(x, y)`. -/
@[simp]
theorem linearDualXEquiv_adjoint_f_apply {p q : ℤ} (h : q + (p + -n) = 0) (x : C.X p)
    (y : C.X q) :
    (dsimp% only [shiftFunctor_obj_X', linearHomComplex_X]
      linearDualXEquiv C h ((S.adjoint.f p).hom x) y) = S.pairing p q (by omega) x y := by
  obtain rfl : q = n - p := by omega
  simp [adjoint]

/-- The component of the adjoint in degree `p` is the pairing of `Cᵖ` with `C^q`, followed by the
identification of the dual of `C^q` with the term of degree `p` of `C∨⟦-n⟧`. -/
theorem coe_adjoint_f {p q : ℤ} (h : p + q = n) :
    ⇑(S.adjoint.f p).hom =
      (linearDualXEquiv C (p := q) (n := p + -n) (by omega)).symm ∘ S.pairing p q h := by
  funext x
  refine (linearDualXEquiv C (p := q) (n := p + -n) (by omega)).injective (LinearMap.ext fun y ↦ ?_)
  simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
  exact S.linearDualXEquiv_adjoint_f_apply _ x y

/-- Exchanging the two arguments of the pairing multiplies it by `ε (-1)^(pq)`. -/
theorem flip_pairing (p q : ℤ) (h : p + q = n) :
    (S.pairing p q h).flip = (ε * (p * q).negOnePow) • S.pairing q p ((add_comm q p).trans h) := by
  ext y x
  rw [LinearMap.flip_apply, S.pairing_symm p q h, LinearMap.smul_apply, LinearMap.smul_apply]

/-- A symmetric structure is **Poincaré** when its adjoint is a quasi-isomorphism. -/
def IsPoincare : Prop := QuasiIso S.adjoint

/-- A symmetric structure is **strict** when its adjoint is an isomorphism of complexes. -/
def IsStrict : Prop := IsIso S.adjoint

theorem isPoincare_iff : S.IsPoincare ↔ QuasiIso S.adjoint := Iff.rfl

theorem isStrict_iff : S.IsStrict ↔ IsIso S.adjoint := Iff.rfl

variable {S} in
/-- A strict structure is Poincaré. -/
theorem IsStrict.isPoincare (hS : S.IsStrict) : S.IsPoincare := by
  rw [isStrict_iff] at hS
  rw [isPoincare_iff]
  infer_instance

/-- A structure is strict exactly when every component of its adjoint is an isomorphism. -/
theorem isStrict_iff_isIso_adjoint_f : S.IsStrict ↔ ∀ p, IsIso (S.adjoint.f p) :=
  ⟨fun h p ↦ by rw [isStrict_iff] at h; infer_instance,
    fun h ↦ HomologicalComplex.Hom.isIso_of_components _⟩

/-- The component of the adjoint in degree `p` is an isomorphism exactly when the pairing of `Cᵖ`
with `C^q` identifies `Cᵖ` with the dual of `C^q`. -/
theorem isIso_adjoint_f_iff_bijective {p q : ℤ} (h : p + q = n) :
    IsIso (S.adjoint.f p) ↔ Function.Bijective (S.pairing p q h) := by
  rw [ConcreteCategory.isIso_iff_bijective, S.coe_adjoint_f h]
  exact (LinearEquiv.bijective _).of_comp_iff' _

/-- A structure is strict exactly when each pairing identifies `Cᵖ` with the dual of `C^q`. -/
theorem isStrict_iff_bijective_pairing :
    S.IsStrict ↔ ∀ p q (h : p + q = n), Function.Bijective (S.pairing p q h) := by
  rw [isStrict_iff_isIso_adjoint_f]
  exact ⟨fun hS p q h ↦ (S.isIso_adjoint_f_iff_bijective h).1 (hS p),
    fun hS p ↦ (S.isIso_adjoint_f_iff_bijective (q := n - p) (by omega)).2 (hS _ _ _)⟩

/-- A structure is strict exactly when all its pairings are perfect. -/
theorem isStrict_iff_isPerfPair :
    S.IsStrict ↔ ∀ p q (h : p + q = n), (S.pairing p q h).IsPerfPair := by
  rw [isStrict_iff_bijective_pairing]
  refine ⟨fun hS p q h ↦ ⟨hS p q h, ?_⟩, fun hS p q h ↦ (hS p q h).bijective_left⟩
  rw [flip_pairing]
  exact (MulAction.bijective (ε * (p * q).negOnePow)).comp (hS q p _)

variable {S} in
/-- Every term of a strict structure is a reflexive module, since it is in perfect pairing with
another term. Over a field this makes every term finite-dimensional. -/
theorem IsStrict.isReflexive (hS : S.IsStrict) (p : ℤ) : Module.IsReflexive R (C.X p) :=
  have := S.isStrict_iff_isPerfPair.1 hS p (n - p) (by omega)
  .of_isPerfPair (S.pairing p (n - p) _)

section Comap

variable {D : CochainComplex (ModuleCat.{u} R) ℤ} (φ : D ⟶ C)

/-- The **pullback** of a symmetric structure on `C` along a chain map `φ : D ⟶ C`, with pairing
`(x, y) ↦ T(φ x, φ y)`. A chain map `φ` is an isometry from `S'` to `S` when `S.comap φ = S'`. -/
def comap : SymmetricStructure D n ε where
  pairing p q h := (S.pairing p q h).compl₁₂ (φ.f p).hom (φ.f q).hom
  pairing_d_add_pairing_d_eq_zero p p' q q' hp hq h x y := by
    simpa only [LinearMap.compl₁₂_apply, ← ModuleCat.comp_apply, φ.comm] using
      S.pairing_d_add_pairing_d_eq_zero p p' q q' hp hq h ((φ.f p).hom x) ((φ.f q).hom y)
  pairing_symm p q h x y := S.pairing_symm p q h _ _

/-- The pairing of the pullback along `φ` is `(x, y) ↦ T(φ x, φ y)`. -/
@[simp]
theorem comap_pairing (p q : ℤ) (h : p + q = n) (x : D.X p) (y : D.X q) :
    (S.comap φ).pairing p q h x y = S.pairing p q h ((φ.f p).hom x) ((φ.f q).hom y) :=
  (rfl)

/-- Pulling back along the identity does nothing. -/
@[simp]
theorem comap_id : S.comap (𝟙 C) = S := by
  ext
  simp

/-- Pulling back along a composite is pulling back twice. -/
theorem comap_comp {E : CochainComplex (ModuleCat.{u} R) ℤ} (ψ : E ⟶ D) :
    S.comap (ψ ≫ φ) = (S.comap φ).comap ψ := by
  ext
  simp

/-- The adjoint of the pullback along `φ` is `φ`, followed by the adjoint and by the shifted
transpose `C∨⟦-n⟧ ⟶ D∨⟦-n⟧` of `φ`. -/
theorem adjoint_comap :
    (S.comap φ).adjoint =
      φ ≫ S.adjoint ≫ (TauCeti.linearHomComplexPrecomp R φ _)⟦-n⟧' := by
  ext p : 1
  refine linearDual_X_hom_ext (K := D) (p := n - p) (n := p + -n) (by omega) fun x y ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    shiftFunctor_map_f']
  rw [linearDualXEquiv_linearHomComplexPrecomp_f_apply, linearDualXEquiv_adjoint_f_apply,
    linearDualXEquiv_adjoint_f_apply, comap_pairing]

/-- A pairing-preserving chain isomorphism intertwines the adjoints via the
transpose of its inverse. -/
theorem adjoint_comp_of_comap_eq {T : SymmetricStructure D n ε} (e : C ≅ D)
    (he : T.comap e.hom = S) :
    S.adjoint ≫ (TauCeti.linearHomComplexPrecomp R e.inv _)⟦-n⟧' = e.hom ≫ T.adjoint := by
  rw [← he, adjoint_comap]
  simp only [Category.assoc, ← Functor.map_comp,
    ← TauCeti.linearHomComplexPrecomp_comp, e.inv_hom_id, TauCeti.linearHomComplexPrecomp_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

variable {φ} in
/-- Pulling back along an isomorphism preserves and reflects strictness. -/
theorem isStrict_comap_iff [IsIso φ] : (S.comap φ).IsStrict ↔ S.IsStrict := by
  rw [isStrict_iff, isStrict_iff, adjoint_comap, isIso_comp_left_iff, isIso_comp_right_iff]

variable {φ} in
/-- Pulling back along an isomorphism preserves and reflects the Poincaré property. -/
theorem isPoincare_comap_iff [IsIso φ] : (S.comap φ).IsPoincare ↔ S.IsPoincare := by
  rw [isPoincare_iff, isPoincare_iff, adjoint_comap, quasiIso_iff_comp_left,
    quasiIso_iff_comp_right]

end Comap

section Shift

variable (a n' : ℤ) (ε' : ℤˣ) (hn : n = n' + 2 * a) (hε : ε' = a.negOnePow * ε)

/-- The **shift** by `a` of an `ε`-symmetric structure of dimension `n`: the
`(-1)^a ε`-symmetric structure of dimension `n' = n - 2a` on `C⟦a⟧` whose pairing is
`(-1)^(a p) T(x, y)` for `x` of degree `p` of `C⟦a⟧`, that is, of degree `p + a` of `C`. The
new dimension and sign are passed as `n'` and `ε'` with proofs `hn` and `hε`, so that for
instance `S.shift 1 1 1 _ _` is the symmetric structure of dimension `1` obtained from a
skew-symmetric structure `S` of dimension `3`. -/
def shift : SymmetricStructure (C⟦a⟧) n' ε' where
  pairing p q h := (a * p).negOnePow • S.pairing (p + a) (q + a) (by omega)
  pairing_d_add_pairing_d_eq_zero p p' q q' hp hq h x y := by
    simp only [shiftFunctor_obj_d', ModuleCat.hom_smul, LinearMap.smul_apply, map_zsmul_unit,
      S.pairing_d_eq_neg_pairing_d (p + a) (p' + a) (q + a) (q' + a) (by omega) (by omega),
      smul_neg, smul_smul, ← Int.negOnePow_add]
    rw [neg_add_eq_zero]
    congr 1
    exact (Int.negOnePow_eq_iff _ _).2 ⟨a, by subst hp; ring⟩
  pairing_symm p q h x y := by
    subst hε
    simp only [LinearMap.smul_apply, S.pairing_symm (p + a) (q + a), smul_smul]
    congr 1
    -- `a p + (p + a) (q + a) = a + p q + a q + (2 a p + a (a - 1))`, and `a (a - 1)` is even.
    have key : (a * p + (p + a) * (q + a)).negOnePow = (a + p * q + a * q).negOnePow := by
      rw [Int.negOnePow_eq_iff,
        show a * p + (p + a) * (q + a) - (a + p * q + a * q) = 2 * (a * p) + a * (a - 1) by ring]
      exact (even_two_mul _).add (Int.even_mul_pred_self a)
    simp only [Int.negOnePow_add] at key
    calc (a * p).negOnePow * (ε * ((p + a) * (q + a)).negOnePow)
        = ε * ((a * p).negOnePow * ((p + a) * (q + a)).negOnePow) := mul_left_comm _ _ _
      _ = ε * (a.negOnePow * (p * q).negOnePow * (a * q).negOnePow) := by rw [key]
      _ = a.negOnePow * ε * (p * q).negOnePow * (a * q).negOnePow := by ac_rfl

/-- The pairing of the shift by `a` is `(-1)^(a p) T(x, y)` in degree `p`. -/
@[simp]
theorem shift_pairing (p q : ℤ) (h : p + q = n') :
    (S.shift a n' ε' hn hε).pairing p q h =
      (a * p).negOnePow • S.pairing (p + a) (q + a) (by omega) :=
  (rfl)

/-- The adjoint of the shift is the shift of the adjoint, followed by the comparison
`(C∨⟦-n⟧)⟦a⟧ ≅ (C⟦a⟧)∨⟦-n'⟧` of `CochainComplex.shiftLinearDualShiftIso`. -/
theorem adjoint_shift :
    (S.shift a n' ε' hn hε).adjoint =
      S.adjoint⟦a⟧' ≫ (shiftLinearDualShiftIso C a n' hn).hom := by
  ext p : 1
  refine linearDual_X_hom_ext (K := C⟦a⟧) (p := n' - p) (n := p + -n') (by omega) fun x y ↦ ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    linearDualXEquiv_shiftLinearDualShiftIso_hom_f_apply hn, shiftFunctor_map_f']
  rw [linearDualXEquiv_adjoint_f_apply, linearDualXEquiv_adjoint_f_apply, shift_pairing,
    LinearMap.smul_apply, LinearMap.smul_apply]

/-- Shifting preserves and reflects strictness. -/
theorem isStrict_shift_iff : (S.shift a n' ε' hn hε).IsStrict ↔ S.IsStrict := by
  rw [isStrict_iff, isStrict_iff, adjoint_shift, isIso_comp_right_iff]
  exact isIso_iff_of_reflects_iso _ _

/-- Shifting preserves and reflects the Poincaré property. -/
theorem isPoincare_shift_iff : (S.shift a n' ε' hn hε).IsPoincare ↔ S.IsPoincare := by
  rw [isPoincare_iff, isPoincare_iff, adjoint_shift, quasiIso_iff_comp_right, quasiIso_shift_iff]

end Shift

section Single

variable (p : ℤ) (hn : p + p = n) (V : ModuleCat.{u} R) (B : V →ₗ[R] V →ₗ[R] R)
  (hB : ∀ x y, B x y = (ε * p.negOnePow) • B y x)

/-- The `ε`-symmetric structure of dimension `n = 2p` on the complex with the module `V` in degree
`p` and zero elsewhere, given by a bilinear form `B` on `V` with `B(x, y) = ε (-1)ᵖ B(y, x)`. For
`p = 0` this is a module with an `ε`-symmetric form, viewed as a complex. -/
def single :
    SymmetricStructure ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) p).obj V) n ε where
  pairing i j h :=
    if hi : i = p then
      B.compl₁₂ (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) p V i hi).toLinearEquiv.toLinearMap
        (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) p V j (by omega)).toLinearEquiv.toLinearMap
    else 0
  pairing_d_add_pairing_d_eq_zero _ _ _ _ _ _ _ _ _ := by simp
  pairing_symm i j h x y := by
    by_cases hi : i = p
    · obtain rfl := hi
      obtain rfl : j = i := by omega
      simp only [↓reduceDIte, LinearMap.compl₁₂_apply]
      rw [hB, Int.negOnePow_mul_self]
    · have hj : j ≠ p := by omega
      simp [hi, hj]

/-- On the term of degree `p`, the pairing of `single` is the form `B`. -/
theorem single_pairing_self (x y : ((HomologicalComplex.single (ModuleCat.{u} R) (.up ℤ) p).obj
    V).X p) :
    (single p hn V B hB).pairing p p hn x y =
      B ((HomologicalComplex.singleObjXSelf (.up ℤ) p V).hom.hom x)
        ((HomologicalComplex.singleObjXSelf (.up ℤ) p V).hom.hom y) := by
  simp [single, HomologicalComplex.singleObjXSelf]

/-- Away from the degree `p`, the pairing of `single` vanishes. -/
@[simp]
theorem single_pairing_of_ne {i j : ℤ} (h : i + j = n) (hi : i ≠ p) :
    (single p hn V B hB).pairing i j h = 0 := by
  simp [single, hi]

/-- The structure `single` is strict exactly when the form `B` is a perfect pairing. -/
theorem isStrict_single_iff : (single p hn V B hB).IsStrict ↔ B.IsPerfPair := by
  let e := (HomologicalComplex.singleObjXSelf (.up ℤ) p V).toLinearEquiv
  have he : (single p hn V B hB).pairing p p hn = B.compl₁₂ e.toLinearMap e := by
    ext x y
    simp [e, single_pairing_self]
  rw [isStrict_iff_isPerfPair]
  refine ⟨fun hS ↦ ?_, fun hB' i j h ↦ ?_⟩
  · have := hS p p hn
    exact LinearMap.IsPerfPair.congr ((single p hn V B hB).pairing p p hn) e.symm e.symm B
      (by rw [he, LinearEquiv.symm_symm])
  · by_cases hi : i = p
    · obtain rfl := hi
      obtain rfl : j = i := by omega
      rw [he]
      infer_instance
    · have hj : j ≠ p := by omega
      have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) p V i hi)
      have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) p V j hj)
      exact ⟨Function.bijective_of_subsingleton' _, Function.bijective_of_subsingleton' _⟩

end Single

end SymmetricStructure

end CochainComplex
