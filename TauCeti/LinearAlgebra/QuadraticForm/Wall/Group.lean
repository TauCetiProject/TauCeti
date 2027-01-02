/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.Wall.Lagrangian
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.GroupTheory.Congruence.Submonoid
import TauCeti.GroupTheory.Congruence.Quotient
public import TauCeti.LinearAlgebra.Pi

/-!
# The Wall group of forms over the integers

Two Wall `ε`-quadratic forms over `ℤ` are *stably isometric* when they become isometric after
adding hyperbolic forms. Stable isometry classes of forms on finite free modules form an abelian
group under orthogonal sum, the group `wallFormGroup ε` of forms.

## Main definitions

* `TauCeti.WallQuadraticForm.StablyEquivalent`.
* `TauCeti.CoordinateWallForm.IsometryClass`: the monoid of isometry classes before stabilization.
* `TauCeti.wallFormGroup ε`, with `TauCeti.wallClass`, the class of a form.
* `TauCeti.wallFormGroup.lift`: the homomorphism induced by an invariant which is additive and
  vanishes on hyperbolic forms, both up to isometry.

## Main results

* `TauCeti.wallClass_eq_iff`: two forms have the same class exactly when they are stably
  isometric.
* `TauCeti.wallClass_eq_zero_iff`: a class vanishes exactly when a stabilization of the form has a
  Lagrangian.

## References

* Alex Gu, *The Novikov conjecture for all groups*, `Novikov/WallSurgery/LGroup`,
  prior formalization of the even L-group in `Even.lean` for Wall’s hermitian forms.
  https://github.com/FireflySentinel/novikov-conjecture
  Commit `bd1337ba494a1344717df3de0954fbc0af984641`.

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition, §5.
* A. Ranicki, *Foundations of algebraic surgery*, §2.
-/

public section

namespace TauCeti
namespace WallQuadraticForm

open IsometryEquiv (prodComm prodAssoc hyperbolicCongr hyperbolicProd)

section Integral
variable {ε : ℤˣ} {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- The hyperbolic form over `ℤ` on a Lagrangian of rank `n`. -/
abbrev hyperbolicFin (ε : ℤˣ) (n : ℕ) :
    WallQuadraticForm ℤ (ε : ℤ) ((Fin n → ℤ) × Module.Dual ℤ (Fin n → ℤ)) :=
  hyperbolic ℤ (Fin n → ℤ) (Int.isUnit_sq ε.isUnit)

/-- The hyperbolic form on a Lagrangian of rank `a + b` is the sum of those on Lagrangians of
ranks `a` and `b`. -/
theorem equivalent_hyperbolicFin_add (ε : ℤˣ) (a b : ℕ) :
    (hyperbolicFin ε (a + b)).Equivalent ((hyperbolicFin ε a).prod (hyperbolicFin ε b)) :=
  ⟨(hyperbolicCongr (Int.isUnit_sq ε.isUnit) (LinearEquiv.piFinAppend ℤ ℤ a b)).trans
    (hyperbolicProd (Int.isUnit_sq ε.isUnit)).symm⟩

/-- Two Wall forms over `ℤ` are stably isometric when they become isometric after adding
hyperbolic forms. -/
@[expose] def StablyEquivalent (Q : WallQuadraticForm ℤ (ε : ℤ) M)
    (S : WallQuadraticForm ℤ (ε : ℤ) N) : Prop :=
  ∃ a b : ℕ, (Q.prod (hyperbolicFin ε a)).Equivalent (S.prod (hyperbolicFin ε b))

/-- Stabilizing a sum is, up to isometry, stabilizing the summands. -/
private theorem equivalent_prod_prod_hyperbolicFin (Q : WallQuadraticForm ℤ (ε : ℤ) M)
    (S : WallQuadraticForm ℤ (ε : ℤ) N) (m n : ℕ) :
    ((Q.prod S).prod (hyperbolicFin ε (m + n))).Equivalent
      ((Q.prod (hyperbolicFin ε m)).prod (S.prod (hyperbolicFin ε n))) := by
  obtain ⟨g⟩ := equivalent_hyperbolicFin_add ε m n
  exact ⟨(IsometryEquiv.prod (.refl _) g).trans <| (prodAssoc _ _ _).trans <|
    (IsometryEquiv.prod (.refl Q) ((prodAssoc _ _ _).symm.trans <|
      ((prodComm _ _).prod (.refl _)).trans (prodAssoc _ _ _))).trans (prodAssoc _ _ _).symm⟩

namespace StablyEquivalent
variable {Q : WallQuadraticForm ℤ (ε : ℤ) M} {S : WallQuadraticForm ℤ (ε : ℤ) N}
  {T : WallQuadraticForm ℤ (ε : ℤ) P}

/-- Isometric forms are stably isometric. -/
theorem of_equivalent (h : Q.Equivalent S) : StablyEquivalent Q S :=
  h.elim fun e ↦ ⟨0, 0, ⟨e.prod (.refl _)⟩⟩

/-- Stable isometry is symmetric. -/
protected theorem symm (h : StablyEquivalent Q S) : StablyEquivalent S Q :=
  let ⟨a, b, h⟩ := h
  ⟨b, a, h.symm⟩

/-- Stable isometry is transitive. -/
protected theorem trans (h : StablyEquivalent Q S) (h' : StablyEquivalent S T) :
    StablyEquivalent Q T := by
  obtain ⟨a, b, ⟨e⟩⟩ := h
  obtain ⟨c, d, ⟨f⟩⟩ := h'
  obtain ⟨g⟩ := equivalent_hyperbolicFin_add ε a c
  obtain ⟨k⟩ := equivalent_hyperbolicFin_add ε d b
  have swap : ((S.prod (hyperbolicFin ε b)).prod (hyperbolicFin ε c)).Equivalent
      ((S.prod (hyperbolicFin ε c)).prod (hyperbolicFin ε b)) :=
    ⟨(prodAssoc _ _ _).trans <| (IsometryEquiv.prod (.refl S) (prodComm _ _)).trans
      (prodAssoc _ _ _).symm⟩
  obtain ⟨s⟩ := swap
  exact ⟨a + c, d + b, ⟨(IsometryEquiv.prod (.refl Q) g).trans <| (prodAssoc _ _ _).symm.trans <|
    (e.prod (.refl _)).trans <| s.trans <| (f.prod (.refl _)).trans <| (prodAssoc _ _ _).trans
    (IsometryEquiv.prod (.refl T) k).symm⟩⟩

/-- Stable isometry is compatible with orthogonal sum. -/
theorem prod {M' N' : Type*} [AddCommGroup M'] [AddCommGroup N']
    {Q' : WallQuadraticForm ℤ (ε : ℤ) M'} {S' : WallQuadraticForm ℤ (ε : ℤ) N'}
    (h : StablyEquivalent Q S) (h' : StablyEquivalent Q' S') :
    StablyEquivalent (Q.prod Q') (S.prod S') := by
  obtain ⟨a, b, ⟨e⟩⟩ := h
  obtain ⟨c, d, ⟨f⟩⟩ := h'
  exact ⟨a + c, b + d, (equivalent_prod_prod_hyperbolicFin Q Q' a c).trans
    (Equivalent.trans ⟨e.prod f⟩ (equivalent_prod_prod_hyperbolicFin S S' b d).symm)⟩

end StablyEquivalent

/-- Adding a hyperbolic form does not change the stable isometry class. -/
theorem stablyEquivalent_prod_hyperbolicFin (Q : WallQuadraticForm ℤ (ε : ℤ) M) (n : ℕ) :
    StablyEquivalent (Q.prod (hyperbolicFin ε n)) Q := by
  obtain ⟨g⟩ := equivalent_hyperbolicFin_add ε n 0
  exact ⟨0, n + 0, ⟨(prodAssoc _ _ _).trans (IsometryEquiv.prod (.refl Q) g.symm)⟩⟩

/-- A form on a finite module with a Lagrangian is hyperbolic. -/
theorem IsLagrangian.equivalent_hyperbolicFin [Module.Finite ℤ M]
    {Q : WallQuadraticForm ℤ (ε : ℤ) M} {L : Submodule ℤ M} (hL : Q.IsLagrangian L) :
    Q.Equivalent (hyperbolicFin ε (Module.finrank ℤ L)) := by
  have := Module.Free.of_equiv (LinearEquiv.ofBijective Q.pairing Q.bijective_pairing).symm
  obtain ⟨_, e, -⟩ := isometry_hyperbolic_of_lagrangian (Int.isUnit_sq ε.isUnit) hL
  exact ⟨e.trans (hyperbolicCongr (Int.isUnit_sq ε.isUnit) (Module.finBasis ℤ L).equivFun)⟩

/-- The sum of a form on a finite module and its negative is stably isometric to zero. -/
theorem stablyEquivalent_prod_neg [Module.Finite ℤ M] (Q : WallQuadraticForm ℤ (ε : ℤ) M) :
    StablyEquivalent (Q.prod Q.neg) (hyperbolicFin ε 0) := by
  obtain ⟨e⟩ := (isLagrangian_diagonal Q).equivalent_hyperbolicFin
  exact ⟨0, _, ⟨(e.prod (.refl _)).trans (prodComm _ _)⟩⟩

end Integral
end WallQuadraticForm

open WallQuadraticForm
open WallQuadraticForm.IsometryEquiv (prodComm prodAssoc hyperbolicCongr)

variable {ε : ℤˣ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- A Wall form on a coordinate module. -/
abbrev CoordinateWallForm (ε : ℤˣ) := Σ n : ℕ, WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ)

namespace CoordinateWallForm

/-- The presentation of a finite free form in coordinates. -/
noncomputable def ofForm [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ (ε : ℤ) M) : CoordinateWallForm ε :=
  ⟨Module.finrank ℤ M, Q.map (Module.finBasis ℤ M).equivFun⟩

/-- Passing to coordinates preserves the form up to isometry. -/
theorem equivalent_ofForm [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ (ε : ℤ) M) : Q.Equivalent (ofForm Q).2 :=
  ⟨Q.isometryEquivMap _⟩

/-- The orthogonal sum written in concatenated coordinates. -/
noncomputable def add (Q S : CoordinateWallForm ε) : CoordinateWallForm ε :=
  ⟨Q.1 + S.1, (Q.2.prod S.2).map (LinearEquiv.piFinAppend ℤ ℤ Q.1 S.1).symm⟩

/-- Concatenating coordinates realizes the orthogonal sum. -/
theorem equivalent_add (Q S : CoordinateWallForm ε) : (Q.2.prod S.2).Equivalent (add Q S).2 :=
  ⟨(Q.2.prod S.2).isometryEquivMap _⟩

/-- Isometry of forms on coordinate modules. -/
def isometrySetoid (ε : ℤˣ) : Setoid (CoordinateWallForm ε) where
  r Q S := Q.2.Equivalent S.2
  iseqv := ⟨fun _ ↦ .refl _, .symm, .trans⟩

/-- Two coordinate forms are related by `isometrySetoid` exactly when they are isometric. -/
theorem isometrySetoid_apply {Q S : CoordinateWallForm ε} :
    isometrySetoid ε Q S ↔ Q.2.Equivalent S.2 :=
  Iff.rfl

/-- Isometry classes of finite free Wall forms. -/
abbrev IsometryClass (ε : ℤˣ) := Quotient (isometrySetoid ε)

private theorem add_comm_equiv (Q S : CoordinateWallForm ε) : (add Q S).2.Equivalent (add S Q).2 :=
  (equivalent_add Q S).symm.trans <| Equivalent.trans ⟨prodComm _ _⟩ (equivalent_add S Q)

private theorem add_assoc_equiv (Q S T : CoordinateWallForm ε) :
    (add (add Q S) T).2.Equivalent (add Q (add S T)).2 := by
  obtain ⟨e⟩ := equivalent_add Q S
  obtain ⟨g⟩ := equivalent_add S T
  exact (equivalent_add _ T).symm.trans <| Equivalent.trans
    ⟨(e.symm.prod (.refl T.2)).trans <| (prodAssoc _ _ _).trans ((IsometryEquiv.refl _).prod g)⟩
    (equivalent_add Q _)

private theorem zero_add_equiv (Q : CoordinateWallForm ε) :
    (add (ofForm (hyperbolicFin ε 0)) Q).2.Equivalent Q.2 := by
  obtain ⟨e⟩ := equivalent_ofForm (hyperbolicFin ε 0)
  exact (equivalent_add _ Q).symm.trans
    ⟨((e.symm.prod (.refl Q.2)).trans (prodComm _ _)).trans (IsometryEquiv.prodUnique _ _)⟩

/-- Isometry classes form a commutative monoid under orthogonal sum. -/
@[no_expose] noncomputable instance : AddCommMonoid (IsometryClass ε) :=
  Quotient.addCommMonoidOfRel (ofForm (hyperbolicFin ε 0)) add
    (fun {Q Q' S S'} ⟨e⟩ ⟨g⟩ ↦ (equivalent_add Q S).symm.trans <| Equivalent.trans ⟨e.prod g⟩
      (equivalent_add Q' S'))
    add_comm_equiv add_assoc_equiv zero_add_equiv

/-- The isometry class of the zero-dimensional form is zero. -/
theorem mk_zero : Quotient.mk (isometrySetoid ε) (ofForm (hyperbolicFin ε 0)) = 0 := (rfl)

/-- The isometry class of a sum is the sum of the classes. -/
theorem mk_add (Q S : CoordinateWallForm ε) :
    Quotient.mk (isometrySetoid ε) (add Q S) =
      Quotient.mk (isometrySetoid ε) Q + Quotient.mk (isometrySetoid ε) S :=
  (rfl)

/-- The isometry class of a form in any finite free module. -/
noncomputable def isometryClass [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ (ε : ℤ) M) : IsometryClass ε :=
  Quotient.mk (isometrySetoid ε) (ofForm Q)

/-- Equality of isometry classes is isometry on the original modules. -/
theorem isometryClass_eq_iff [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
    [Module.Finite ℤ N] {Q : WallQuadraticForm ℤ (ε : ℤ) M}
    {S : WallQuadraticForm ℤ (ε : ℤ) N} :
    isometryClass Q = isometryClass S ↔ Q.Equivalent S := by
  have hQ := equivalent_ofForm Q
  have hS := equivalent_ofForm S
  exact Quotient.eq.trans <| isometrySetoid_apply.trans
    ⟨fun h ↦ hQ.trans (.trans h hS.symm), fun h ↦ hQ.symm.trans (h.trans hS)⟩

/-- On coordinate modules the class is the quotient map. -/
theorem isometryClass_eq_mk (Q : CoordinateWallForm ε) :
    isometryClass Q.2 = Quotient.mk (isometrySetoid ε) Q :=
  Quotient.sound (equivalent_ofForm Q.2).symm

/-- Taking isometry classes sends orthogonal sums to addition. -/
@[simp] theorem isometryClass_prod [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
    [Module.Finite ℤ N] (Q : WallQuadraticForm ℤ (ε : ℤ) M)
    (S : WallQuadraticForm ℤ (ε : ℤ) N) :
    isometryClass (Q.prod S) = isometryClass Q + isometryClass S := by
  rw [isometryClass, isometryClass, isometryClass, ← mk_add]
  obtain ⟨e⟩ := equivalent_ofForm Q
  obtain ⟨g⟩ := equivalent_ofForm S
  exact Quotient.sound <| (equivalent_ofForm (Q.prod S)).symm.trans <|
    Equivalent.trans ⟨e.prod g⟩ (equivalent_add (ofForm Q) (ofForm S))

/-- The isometry class of a form on a zero module is zero. -/
@[simp] theorem isometryClass_of_subsingleton [Subsingleton M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (Q : WallQuadraticForm ℤ (ε : ℤ) M) : isometryClass Q = 0 := by
  have h := isometryClass_eq_iff.2 ⟨IsometryEquiv.prodUnique (hyperbolicFin ε 0) Q⟩
  rwa [isometryClass_prod, show isometryClass (hyperbolicFin ε 0) = 0 from mk_zero, zero_add] at h

/-- The submonoid of isometry classes of hyperbolic forms. -/
noncomputable def hyperbolicClasses (ε : ℤˣ) : AddSubmonoid (IsometryClass ε) where
  carrier := {x | ∃ a, isometryClass (hyperbolicFin ε a) = x}
  zero_mem' := ⟨0, isometryClass_of_subsingleton _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (isometryClass_eq_iff.2 (equivalent_hyperbolicFin_add ε a b)).trans
      (isometryClass_prod _ _)⟩

/-- Membership in the submonoid of hyperbolic classes. -/
theorem mem_hyperbolicClasses_iff {x : IsometryClass ε} :
    x ∈ hyperbolicClasses ε ↔ ∃ a, isometryClass (hyperbolicFin ε a) = x :=
  Iff.rfl

end CoordinateWallForm

open CoordinateWallForm

/-- **The Wall group of forms over the integers** is the quotient of the monoid of isometry
classes by its submonoid of hyperbolic classes. -/
def wallFormGroup (ε : ℤˣ) : Type := (hyperbolicClasses ε).quotientAddCon.Quotient

/-- Orthogonal sum makes the Wall group abelian, with inverse the class of the negative form. -/
@[no_expose] noncomputable instance : AddCommGroup (wallFormGroup ε) :=
  AddSubmonoid.quotientAddConAddCommGroup <| Quotient.ind fun Q ↦ by
    refine ⟨isometryClass Q.2.neg, mem_hyperbolicClasses_iff.2 ?_⟩
    rw [← isometryClass_eq_mk Q, ← isometryClass_prod]
    exact ⟨_, isometryClass_eq_iff.2
      (isLagrangian_diagonal Q.2).equivalent_hyperbolicFin.symm⟩

/-- The homomorphism taking isometry classes to Wall classes. -/
noncomputable def wallClassHom : IsometryClass ε →+ wallFormGroup ε :=
  (hyperbolicClasses ε).quotientAddCon.mk'

-- `wallClassHom x` is by definition the class of `x` in the quotient by the hyperbolic classes.
private theorem wallClassHom_eq_iff {x y : IsometryClass ε} :
    wallClassHom x = wallClassHom y ↔ (hyperbolicClasses ε).quotientAddCon x y :=
  AddCon.eq _

private theorem wallClassHom_surjective : Function.Surjective (wallClassHom (ε := ε)) :=
  AddCon.mk'_surjective

/-- The class of a Wall form on a finite free module. -/
noncomputable def wallClass [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ (ε : ℤ) M) : wallFormGroup ε :=
  wallClassHom (isometryClass Q)

/-- The Wall class of a form is the image of its isometry class. -/
@[simp] theorem wallClassHom_isometryClass [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ (ε : ℤ) M) : wallClassHom (isometryClass Q) = wallClass Q :=
  (rfl)

/-- Two forms have the same class exactly when they are stably isometric. -/
theorem wallClass_eq_iff [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
    [Module.Finite ℤ N] {Q : WallQuadraticForm ℤ (ε : ℤ) M}
    {S : WallQuadraticForm ℤ (ε : ℤ) N} : wallClass Q = wallClass S ↔ StablyEquivalent Q S := by
  rw [wallClass, wallClass, wallClassHom_eq_iff, AddSubmonoid.quotientAddCon_rel_iff]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨a, rfl⟩ := mem_hyperbolicClasses_iff.1 hx
    obtain ⟨b, rfl⟩ := mem_hyperbolicClasses_iff.1 hy
    rw [← isometryClass_prod, ← isometryClass_prod, isometryClass_eq_iff] at h
    exact ⟨a, b, h⟩
  · rintro ⟨a, b, h⟩
    refine ⟨_, mem_hyperbolicClasses_iff.2 ⟨a, rfl⟩, _,
      mem_hyperbolicClasses_iff.2 ⟨b, rfl⟩, ?_⟩
    rw [← isometryClass_prod, ← isometryClass_prod]
    exact isometryClass_eq_iff.2 h

/-- The class of a form on a coordinate module is the image of its equivalence class. -/
theorem wallClass_eq_wallClassHom_mk {n : ℕ} (Q : WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ)) :
    wallClass Q = wallClassHom (Quotient.mk (isometrySetoid ε) ⟨n, Q⟩) :=
  congrArg _ (isometryClass_eq_mk ⟨n, Q⟩)

/-- Every element of the Wall group is the class of a form on a coordinate module. -/
theorem exists_wallClass_eq (x : wallFormGroup ε) :
    ∃ (n : ℕ) (Q : WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ)), wallClass Q = x := by
  obtain ⟨y, rfl⟩ := wallClassHom_surjective x
  obtain ⟨Q, rfl⟩ := Quotient.exists_rep y
  exact ⟨Q.1, Q.2, wallClass_eq_wallClassHom_mk Q.2⟩

/-- The class of an orthogonal sum is the sum of the classes. -/
@[simp] theorem wallClass_prod [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
    [Module.Finite ℤ N] (Q : WallQuadraticForm ℤ (ε : ℤ) M)
    (S : WallQuadraticForm ℤ (ε : ℤ) N) : wallClass (Q.prod S) = wallClass Q + wallClass S := by
  rw [wallClass, isometryClass_prod, map_add, wallClass, wallClass]

/-- Isometric forms represent the same Wall class. -/
theorem WallQuadraticForm.Equivalent.wallClass_eq [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] {Q : WallQuadraticForm ℤ (ε : ℤ) M}
    {S : WallQuadraticForm ℤ (ε : ℤ) N} (h : Q.Equivalent S) : wallClass Q = wallClass S :=
  wallClass_eq_iff.2 (.of_equivalent h)

/-- The Wall class of a hyperbolic form is zero. -/
@[simp] theorem wallClass_hyperbolic [Module.Free ℤ M] [Module.Finite ℤ M]
    (hε : (ε : ℤ) ^ 2 = 1) : wallClass (hyperbolic ℤ M hε) = 0 := by
  rw [Equivalent.wallClass_eq ⟨hyperbolicCongr hε (Module.finBasis ℤ M).equivFun⟩, wallClass,
    ← map_zero wallClassHom, wallClassHom_eq_iff]
  exact AddSubmonoid.quotientAddCon_zero_of_mem (mem_hyperbolicClasses_iff.2 ⟨_, rfl⟩)

/-- The Wall class of a form with a Lagrangian is zero. -/
theorem WallQuadraticForm.IsLagrangian.wallClass_eq_zero [Module.Free ℤ M] [Module.Finite ℤ M]
    {Q : WallQuadraticForm ℤ (ε : ℤ) M} {L : Submodule ℤ M} (h : Q.IsLagrangian L) :
    wallClass Q = 0 :=
  h.equivalent_hyperbolicFin.wallClass_eq.trans (wallClass_hyperbolic _)

/-- The class of the negative of a form is the negative of its class. -/
@[simp] theorem wallClass_neg [Module.Free ℤ M] [Module.Finite ℤ M]
    (Q : WallQuadraticForm ℤ (ε : ℤ) M) : wallClass Q.neg = -wallClass Q := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← wallClass_prod, ← wallClass_hyperbolic (ε := ε) (M := Fin 0 → ℤ) (Int.isUnit_sq ε.isUnit)]
  exact wallClass_eq_iff.2 (.trans (.of_equivalent ⟨prodComm _ _⟩)
    (stablyEquivalent_prod_neg Q))

/-- A class vanishes exactly when some stabilization of the form has a Lagrangian. -/
theorem wallClass_eq_zero_iff [Module.Free ℤ M] [Module.Finite ℤ M]
    {Q : WallQuadraticForm ℤ (ε : ℤ) M} :
    wallClass Q = 0 ↔ ∃ (a : ℕ) (L : Submodule ℤ (M × ((Fin a → ℤ) ×
      Module.Dual ℤ (Fin a → ℤ)))), (Q.prod (hyperbolicFin ε a)).IsLagrangian L := by
  rw [← wallClass_hyperbolic (ε := ε) (M := Fin 0 → ℤ) (Int.isUnit_sq ε.isUnit), wallClass_eq_iff]
  constructor
  · rintro ⟨a, b, ⟨e⟩⟩
    obtain ⟨g⟩ := equivalent_hyperbolicFin_add ε 0 b
    exact ⟨a, _, (isLagrangian_fst_hyperbolic (Int.isUnit_sq ε.isUnit)).map (e.trans g.symm).symm⟩
  · rintro ⟨a, L, hL⟩
    obtain ⟨e⟩ := hL.equivalent_hyperbolicFin
    obtain ⟨g⟩ := equivalent_hyperbolicFin_add ε 0 (Module.finrank ℤ L)
    exact ⟨a, Module.finrank ℤ L, ⟨e.trans ((hyperbolicCongr (Int.isUnit_sq ε.isUnit)
      (LinearEquiv.funCongrLeft ℤ ℤ (finCongr (zero_add _)))).trans g)⟩⟩

namespace wallFormGroup
variable {A : Type*} [AddCommMonoid A]

/-- Homomorphisms out of the Wall group which agree on the classes of forms are equal. -/
@[ext 1100] theorem hom_ext {f g : wallFormGroup ε →+ A}
    (h : ∀ (n : ℕ) (Q : WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ)),
      f (wallClass Q) = g (wallClass Q)) : f = g := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨n, Q, rfl⟩ := exists_wallClass_eq x
  exact h n Q

/-- The homomorphism out of the Wall group induced by an invariant of forms on coordinate modules
which is additive on orthogonal sums and vanishes on hyperbolic forms, both up to isometry. Such an
invariant is an isometry invariant: the values of isometric forms both cancel that of the negative
of one of them. -/
noncomputable def lift (f : ∀ n : ℕ, WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ) → A)
    (hadd : ∀ (m n : ℕ) (Q : WallQuadraticForm ℤ (ε : ℤ) (Fin m → ℤ))
      (S : WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ))
      (T : WallQuadraticForm ℤ (ε : ℤ) (Fin (m + n) → ℤ)),
      (Q.prod S).Equivalent T → f (m + n) T = f m Q + f n S)
    (hhyp : ∀ (n a : ℕ) (H : WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ)),
      H.Equivalent (hyperbolicFin ε a) → f n H = 0) : wallFormGroup ε →+ A :=
  (hyperbolicClasses ε).quotientAddCon.lift
    (Quotient.liftAddMonoidHom mk_zero mk_add (fun Q ↦ f Q.1 Q.2) (fun Q S ⟨e⟩ ↦ by
      -- Both values are cancelled by the value of the negative of `S`.
      obtain ⟨g⟩ := (isLagrangian_diagonal S.2).equivalent_hyperbolicFin
      have hQ := (hadd _ _ _ _ _ (equivalent_add Q ⟨_, S.2.neg⟩)).symm.trans <| hhyp _ _ _ <|
        (equivalent_add Q ⟨_, S.2.neg⟩).symm.trans ⟨(e.prod (.refl _)).trans g⟩
      have hS := (hadd _ _ _ _ _ (equivalent_add S ⟨_, S.2.neg⟩)).symm.trans <| hhyp _ _ _ <|
        (equivalent_add S ⟨_, S.2.neg⟩).symm.trans ⟨g⟩
      calc f Q.1 Q.2 = f Q.1 Q.2 + (f S.1 S.2 + f S.1 S.2.neg) := by rw [hS, add_zero]
        _ = f S.1 S.2 := by rw [add_left_comm, hQ, add_zero])
      (hhyp _ 0 _ (equivalent_ofForm _).symm) (fun Q S ↦ hadd _ _ _ _ _ (equivalent_add Q S))) <|
    AddSubmonoid.quotientAddCon_le_ker_iff.2 fun x hx ↦ by
      obtain ⟨a, rfl⟩ := mem_hyperbolicClasses_iff.1 hx
      rw [AddMonoidHom.mem_mker, isometryClass]
      refine (Quotient.liftAddMonoidHom_mk mk_zero mk_add (fun Q ↦ f Q.1 Q.2)
        _ _ _ (ofForm (hyperbolicFin ε a))).trans ?_
      exact hhyp _ a _ (equivalent_ofForm _).symm

/-- `TauCeti.wallFormGroup.lift` extends the invariant of forms on coordinate modules. -/
@[simp] theorem lift_wallClass (f : ∀ n : ℕ, WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ) → A)
    (hadd hhyp) {n : ℕ} (Q : WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ)) :
    lift f hadd hhyp (wallClass Q) = f n Q := by
  rw [wallClass_eq_wallClassHom_mk, wallClassHom]
  exact (AddCon.lift_mk' _ _).trans
    (Quotient.liftAddMonoidHom_mk mk_zero mk_add (fun S ↦ f S.1 S.2) _ _ _ ⟨n, Q⟩)

/-- The value of `TauCeti.wallFormGroup.lift` on the class of a form isometric to a form on a
coordinate module. -/
theorem lift_wallClass_of_equivalent (f : ∀ n : ℕ, WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ) → A)
    (hadd hhyp) [Module.Free ℤ M] [Module.Finite ℤ M] {Q : WallQuadraticForm ℤ (ε : ℤ) M} {n : ℕ}
    {S : WallQuadraticForm ℤ (ε : ℤ) (Fin n → ℤ)} (h : Q.Equivalent S) :
    lift f hadd hhyp (wallClass Q) = f n S := by rw [h.wallClass_eq, lift_wallClass]

end wallFormGroup
end TauCeti
