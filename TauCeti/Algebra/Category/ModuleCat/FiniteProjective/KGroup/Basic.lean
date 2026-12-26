/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtendScalars
public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.DirectSum

/-!
# The K-groups of a ring

Quillen's K-theory of a possibly noncommutative ring `R` is the K-theory of the exact category
`P(R)` of finitely generated projective left `R`-modules. This category is only essentially small,
so its K-groups `K_n(R)` are computed on a small exact model, and lie in the universe of `R`.

A ring homomorphism `f : R →+* S` induces `K_n(R) →* K_n(S)`, through extension of scalars
`P ↦ S ⊗_R P`. This functor is conflation-exact on finitely generated projective modules for every
`f`, flat or not, because all conflations there split. Extension of scalars respects identities and
composites only up to the natural isomorphisms `R ⊗_R P ≅ P` and `T ⊗_S (S ⊗_R P) ≅ T ⊗_R P`, and
isomorphic functors induce equal maps of K-groups, so `K_n` is a functor on rings.

The types `TauCeti.AlgebraicKGroup R n` and `TauCeti.AlgebraicKTheorySpace R` are abbreviations for
the K-groups and the K-theory space of the essentially small exact category `P(R)`, so the results
on those apply to them directly. In particular `TauCeti.ExactStructure.SmallKGroup.exactK0MulEquiv`
identifies `K₀(R)` with the Grothendieck group of finitely generated projective modules, written
multiplicatively; `TauCeti.AlgebraicKGroup.map_exactK0MulEquiv` says that this is natural in `R`.

## Main definitions

* `TauCeti.AlgebraicKTheorySpace R`: Quillen's K-theory space `Ω BQ(P(R))`.
* `TauCeti.AlgebraicKGroup R n`: the group `K_n(R)`, for `n ≥ 0`.
* `TauCeti.AlgebraicKGroup.map f n`: the map `K_n(R) →* K_n(S)` of a ring homomorphism.
* `TauCeti.AlgebraicKGroup.mapEquiv e n`: the isomorphism of K-groups of a ring isomorphism.
* `TauCeti.AlgebraicKGroup.functor n`: the functor `K_n` from rings to commutative groups.

## Main results

* `TauCeti.AlgebraicKGroup.map_id`, `TauCeti.AlgebraicKGroup.map_comp`: functoriality.
* `TauCeti.AlgebraicKGroup.map_exactK0MulEquiv`, `TauCeti.AlgebraicKGroup.map_loopClass`: on `K₀`,
  the map of `f` is `[P] ↦ [S ⊗_R P]`.
* `TauCeti.AlgebraicKGroup.subsingleton_of_subsingleton`: the K-groups of the zero ring vanish.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §2.
* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter IV, Definition 6.3.2 and
  Elementary properties 6.4, pp. IV.55–IV.56.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

open ExactStructure

variable (R : Type u) [Ring R] {S T : Type u} [Ring S] [Ring T]

/-- **Quillen's K-theory space of a ring**: the K-theory space `Ω BQ(P(R))` of the exact category
`P(R)` of finitely generated projective left `R`-modules. -/
abbrev AlgebraicKTheorySpace : Type u :=
  (finiteProjectiveModulesExactStructure R).SmallKTheorySpace.{u}

/-- **The K-groups of a ring** `K_n(R)`, for `n ≥ 0`: Quillen's K-groups `π_(n+1) BQ(P(R))` of the
exact category `P(R)` of finitely generated projective left `R`-modules. -/
abbrev AlgebraicKGroup (n : ℕ) : Type u :=
  (finiteProjectiveModulesExactStructure R).SmallKGroup.{u} n

namespace AlgebraicKGroup

variable {R}

/-! ### Functoriality -/

/-- **The map of K-groups of a ring homomorphism** `f : R →+* S`, induced by extension of scalars
`P ↦ S ⊗_R P` on finitely generated projective modules. -/
def map (f : R →+* S) (n : ℕ) : AlgebraicKGroup R n →* AlgebraicKGroup S n :=
  SmallKGroup.map.{u} f.isConflationExact_finiteProjectiveModulesExtendScalars n

/-- The map of K-groups of a ring homomorphism is that of the extension of scalars functor. -/
theorem map_def (f : R →+* S) (n : ℕ) :
    map f n = SmallKGroup.map.{u} f.isConflationExact_finiteProjectiveModulesExtendScalars n :=
  (rfl)

variable (R) in
/-- The identity of a ring induces the identity of its K-groups. -/
@[simp]
theorem map_id (n : ℕ) : map (RingHom.id R) n = MonoidHom.id (AlgebraicKGroup R n) := by
  rw [map_def, SmallKGroup.map_eq_of_iso.{u} _ .id
    ((RingHom.id R).finiteProjectiveModulesExtendScalarsIdIso rfl), SmallKGroup.map_id.{u}]

/-- **Functoriality.** A composite of ring homomorphisms induces the composite of the maps of
K-groups. -/
theorem map_comp (g : S →+* T) (f : R →+* S) (n : ℕ) :
    map (g.comp f) n = (map g n).comp (map f n) := by
  rw [map_def, map_def, map_def, ← SmallKGroup.map_comp.{u}]
  -- `T ⊗_R P ≅ T ⊗_T (T ⊗_R P) ≅ T ⊗_S (S ⊗_R P)`.
  exact SmallKGroup.map_eq_of_iso.{u} _ _
    ((Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _
        ((RingHom.id T).finiteProjectiveModulesExtendScalarsIdIso rfl).symm ≪≫
      RingHom.finiteProjectiveModulesExtendScalarsCompIso (g.comp f) (RingHom.id T) f g
        (RingHom.id_comp _)) n

/-- Applying the maps of two composable ring homomorphisms is applying that of their composite. -/
@[simp]
theorem map_map (g : S →+* T) (f : R →+* S) (n : ℕ) (x : AlgebraicKGroup R n) :
    map g n (map f n x) = map (g.comp f) n x := by
  rw [map_comp, MonoidHom.comp_apply]

/-- **The isomorphism of K-groups of a ring isomorphism.** -/
def mapEquiv (e : R ≃+* S) (n : ℕ) : AlgebraicKGroup R n ≃* AlgebraicKGroup S n :=
  (map (e : R →+* S) n).toMulEquiv (map (e.symm : S →+* R) n)
    (by rw [← map_comp, RingEquiv.symm_comp, map_id])
    (by rw [← map_comp, RingEquiv.comp_symm, map_id])

/-- The isomorphism of K-groups of a ring isomorphism is the map of the underlying homomorphism. -/
@[simp]
theorem mapEquiv_apply (e : R ≃+* S) (n : ℕ) (x : AlgebraicKGroup R n) :
    mapEquiv e n x = map (e : R →+* S) n x :=
  (rfl)

/-- The inverse of the isomorphism of K-groups of a ring isomorphism is that of its inverse. -/
@[simp]
theorem mapEquiv_symm (e : R ≃+* S) (n : ℕ) : (mapEquiv e n).symm = mapEquiv e.symm n :=
  MulEquiv.ext fun x ↦ by
    rw [MulEquiv.symm_apply_eq, mapEquiv_apply, mapEquiv_apply, map_map, RingEquiv.comp_symm,
      map_id, MonoidHom.id_apply]

/-- The identity ring isomorphism induces the identity of the K-groups. -/
@[simp]
theorem mapEquiv_refl (n : ℕ) :
    mapEquiv (RingEquiv.refl R) n = MulEquiv.refl (AlgebraicKGroup R n) :=
  MulEquiv.ext fun x ↦ by
    rw [mapEquiv_apply, RingEquiv.toRingHom_refl, map_id, MonoidHom.id_apply, MulEquiv.refl_apply]

/-- A composite of ring isomorphisms induces the composite isomorphism of K-groups. -/
theorem mapEquiv_trans (e : R ≃+* S) (e' : S ≃+* T) (n : ℕ) :
    mapEquiv (e.trans e') n = (mapEquiv e n).trans (mapEquiv e' n) :=
  MulEquiv.ext fun x ↦ by
    rw [MulEquiv.trans_apply, mapEquiv_apply, mapEquiv_apply, mapEquiv_apply, map_map,
      RingEquiv.toRingHom_trans]

-- Exposed because the lemmas generated by `simps` hold by unfolding this definition.
open scoped IsMulCommutative in
/-- **The functor `K_n` from rings to commutative groups**, sending `f : R →+* S` to
`TauCeti.AlgebraicKGroup.map f n`. -/
@[expose, simps]
def functor (n : ℕ) : RingCat.{u} ⥤ CommGrpCat.{u} where
  obj R := CommGrpCat.of (AlgebraicKGroup R n)
  map f := CommGrpCat.ofHom (map f.hom n)
  map_id R := by ext x; simp
  map_comp f g := by ext x; simp

/-! ### Degree zero -/

/-- **Naturality in degree zero.** Under the identification of `K₀` with the Grothendieck group of
finitely generated projective modules, the map of `K₀` of `f : R →+* S` is `[P] ↦ [S ⊗_R P]`. -/
@[simp]
theorem map_exactK0MulEquiv (f : R →+* S)
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :
    map f 0 (SmallKGroup.exactK0MulEquiv.{u} _ (Multiplicative.ofAdd x)) =
      SmallKGroup.exactK0MulEquiv.{u} _
        (Multiplicative.ofAdd (f.finiteProjectiveModulesK0Extend x)) := by
  rw [f.finiteProjectiveModulesK0Extend_def, map_def, SmallKGroup.map_exactK0MulEquiv]

/-- The map of `K₀` of `f : R →+* S` sends the loop class of `P` to the loop class of `S ⊗_R P`. -/
@[simp]
theorem map_loopClass (f : R →+* S) (P : (finiteProjectiveModules R).FullSubcategory) :
    map f 0 ((SmallExactModel.ofEssentiallySmall.{u}
        (finiteProjectiveModulesExactStructure R)).exactStructure.loopClass
        ((SmallExactModel.ofEssentiallySmall.{u}
          (finiteProjectiveModulesExactStructure R)).exactEquiv.equiv.functor.obj P)) =
      (SmallExactModel.ofEssentiallySmall.{u}
        (finiteProjectiveModulesExactStructure S)).exactStructure.loopClass
        ((SmallExactModel.ofEssentiallySmall.{u}
          (finiteProjectiveModulesExactStructure S)).exactEquiv.equiv.functor.obj
            (f.finiteProjectiveModulesExtendScalars.obj P)) := by
  rw [map_def, SmallKGroup.map_loopClass]

/-! ### The zero ring -/

/-- **The K-groups of the zero ring vanish.** -/
instance subsingleton_of_subsingleton [Subsingleton R] (n : ℕ) :
    Subsingleton (AlgebraicKGroup R n) :=
  subsingleton_smallKGroup.{u} _ (fun P ↦
    have : Subsingleton ((finiteProjectiveModules R).ι.obj P) := Module.subsingleton R P.obj
    .of_full_of_faithful_of_isZero (finiteProjectiveModules R).ι P
      (ModuleCat.isZero_of_subsingleton _)) n

end AlgebraicKGroup

end TauCeti
