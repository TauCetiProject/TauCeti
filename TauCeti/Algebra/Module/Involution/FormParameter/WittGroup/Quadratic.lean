/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.Algebra.Module.Involution.FormParameter.HermitianForm.Quadratic
public import TauCeti.Algebra.Module.Involution.FormParameter.WittGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Lagrangian.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# The Witt group of quadratic maps

Let `N` be a module over a commutative ring `S`, with the identity involution. The nonsingular
hermitian forms for its quadratic form parameter are the quadratic maps `q : P → N` on finitely
generated projective modules `P` whose polar form `P → Hom_S(P, N)` is bijective. So their Witt
group is the **Witt group of quadratic forms**, if `N = S`. In it a form is zero if it is
metabolic: if it vanishes on a direct summand of `P` which is its own orthogonal for the polar
form. No assumption is made on `2`. If multiplication by `2` on `N` is injective, then a quadratic
map is metabolic if and only if its polar form is
(`NonsingularHermitianForm.isMetabolic_toNonsingularSymmetricForm_iff`).
Otherwise the polar form can be metabolic although the quadratic map is not, as for `x² + xy + y²`
over `𝔽₂`.

## Main definitions

In the namespace `TauCeti.ModuleWithInvolution.FormParameter.NonsingularHermitianForm`:

* `toQuadraticMap`: the quadratic map of a nonsingular hermitian form.
* `ofQuadraticMap`: the nonsingular hermitian form of a quadratic map with bijective polar form.
* `ofQuadraticForm`: the nonsingular hermitian form of a quadratic form with nondegenerate polar
  form on a finite-dimensional vector space.

## Main results

* `isIsometric_iff_equivalent`: isometries of hermitian forms are isometries of quadratic maps.
* `isMetabolic_iff_exists_isTotallyIsotropic`: metabolic forms, in terms of the quadratic map.
* `isMetabolic_iff_exists_isLagrangian`: for `N = S`, metabolic forms are those whose quadratic form
  has a Lagrangian.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Remark 1.2.4 and Corollary 1.2.16.
-/

public section

noncomputable section

universe u v

namespace TauCeti.ModuleWithInvolution.FormParameter.NonsingularHermitianForm

variable {S : Type u} [CommRing S] {N : Type v} [AddCommGroup N] [Module S N]
  (X Y : (quadratic (trivial S N)).NonsingularHermitianForm)

/-- The quadratic map of a nonsingular hermitian form for the quadratic form parameter. -/
def toQuadraticMap : QuadraticMap S X.carrier N :=
  HermitianForm.quadraticMapEquiv X.form

/-- The definition of `toQuadraticMap`. -/
theorem toQuadraticMap_def : X.toQuadraticMap = HermitianForm.quadraticMapEquiv X.form :=
  (rfl)

/-- The values of the quadratic map of a nonsingular hermitian form. -/
@[simp]
theorem toQuadraticMap_apply (v : X.carrier) :
    X.toQuadraticMap v = Coinvariants.trivialEquiv S N (X.form v) :=
  HermitianForm.quadraticMapEquiv_apply X.form v

/-- The polar form of the quadratic map of a nonsingular form is bijective. -/
theorem bijective_polarBilin_toQuadraticMap : Function.Bijective X.toQuadraticMap.polarBilin :=
  HermitianForm.bijective_polarBilin_quadraticMapEquiv_iff.2 X.bijective_pairing

/-- The polar form of the quadratic map is the underlying pairing. -/
@[simp]
theorem polar_toQuadraticMap (v w : X.carrier) :
    QuadraticMap.polar X.toQuadraticMap v w = X.form.pairing v w :=
  HermitianForm.polar_quadraticMapEquiv X.form v w

/-- The polar form of the quadratic map of a nonsingular form is nondegenerate. -/
theorem nondegenerate_polarBilin_toQuadraticMap : X.toQuadraticMap.polarBilin.Nondegenerate :=
  X.toQuadraticMap.isRefl_polarBilin.nondegenerate_iff_separatingLeft.2 <|
    LinearMap.separatingLeft_iff_ker_eq_bot.2 <|
      LinearMap.ker_eq_bot.2 X.bijective_polarBilin_toQuadraticMap.injective

/-- The quadratic map of an orthogonal sum is the orthogonal sum of the quadratic maps. -/
@[simp]
theorem toQuadraticMap_orthogonalSum :
    (X.orthogonalSum Y).toQuadraticMap = X.toQuadraticMap.prod Y.toQuadraticMap :=
  HermitianForm.quadraticMapEquiv_prod X.form Y.form

/-- The quadratic map of the zero form is zero. -/
@[simp]
theorem toQuadraticMap_zero :
    (0 : (quadratic (trivial S N)).NonsingularHermitianForm).toQuadraticMap = 0 := by
  rw [toQuadraticMap_def, zero_form, map_zero]

/-- The quadratic map of the negative of a form is the negative of its quadratic map. -/
@[simp]
theorem toQuadraticMap_neg : (-X).toQuadraticMap = -X.toQuadraticMap :=
  map_neg HermitianForm.quadraticMapEquiv X.form

variable {X Y}

/-- **Isometries of hermitian forms** for the quadratic form parameter are isometries of quadratic
maps. -/
theorem isIsometric_iff_equivalent :
    X.IsIsometric Y ↔ X.toQuadraticMap.Equivalent Y.toQuadraticMap := by
  have h (g : X.carrier ≃ₗ[S] Y.carrier) :
      HermitianForm.comap g.toLinearMap Y.form = X.form ↔
        ∀ v, Y.toQuadraticMap (g v) = X.toQuadraticMap v := by
    rw [← HermitianForm.quadraticMapEquiv.injective.eq_iff, QuadraticMap.ext_iff]
    simp
  rw [isIsometric_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g, (h g).1 hg⟩⟩, fun ⟨e⟩ ↦ ⟨e.toLinearEquiv, (h _).2 e.map_app⟩⟩

/-- **Metabolic forms** for the quadratic form parameter: the quadratic map vanishes on a direct
summand which is its own orthogonal for the polar form. -/
theorem isMetabolic_iff_exists_isTotallyIsotropic :
    X.IsMetabolic ↔ ∃ L : Submodule S X.carrier, IsComplemented L ∧
      X.toQuadraticMap.IsTotallyIsotropic L ∧
      ∀ v, v ∈ L ↔ ∀ w ∈ L, QuadraticMap.polar X.toQuadraticMap v w = 0 := by
  refine isMetabolic_iff.trans (exists_congr fun L ↦ ?_)
  have hL : X.toQuadraticMap.IsTotallyIsotropic L ↔ ∀ v ∈ L, X.form v = 0 := by
    simp [QuadraticMap.isTotallyIsotropic_iff]
  simp only [hL, polar_toQuadraticMap]
  exact ⟨fun h ↦ ⟨h.pairing.isComplemented, h.apply_eq_zero, h.pairing.mem_iff⟩,
    fun ⟨h, h₀, h'⟩ ↦ ⟨⟨h, h'⟩, h₀⟩⟩

/-- For the quadratic form parameter of `S` itself, a form is **metabolic** if and only if its
quadratic form has a Lagrangian. -/
theorem isMetabolic_iff_exists_isLagrangian
    {X : (quadratic (trivial S S)).NonsingularHermitianForm} :
    X.IsMetabolic ↔ ∃ L : Submodule S X.carrier, X.toQuadraticMap.IsLagrangian L := by
  refine isMetabolic_iff_exists_isTotallyIsotropic.trans <| exists_congr fun L ↦ ?_
  rw [QuadraticMap.isLagrangian_iff, QuadraticMap.isMaxIsotropic_iff, SetLike.ext_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ iff_comm.trans ?_
  simp [LinearMap.BilinForm.mem_orthogonal_iff, QuadraticMap.polar_comm _ v]

section OfQuadraticMap

variable {P : Type v} [AddCommGroup P] [Module S P] [Module.Finite S P] [Module.Projective S P]

/-- The nonsingular hermitian form of a quadratic map on a finitely generated projective module
whose polar form is bijective. -/
-- The body is exposed because the type of `form` depends on `carrier`.
@[expose, implicit_reducible] def ofQuadraticMap (q : QuadraticMap S P N)
    (hq : Function.Bijective q.polarBilin) :
    (quadratic (trivial S N)).NonsingularHermitianForm where
  carrier := .of S P
  finite := inferInstanceAs (Module.Finite S P)
  projective := inferInstanceAs (Module.Projective S P)
  form := HermitianForm.quadraticMapEquiv.symm q
  bijective_pairing := HermitianForm.bijective_polarBilin_quadraticMapEquiv_iff.1 <| by
    rwa [AddEquiv.apply_symm_apply]

/-- The underlying module of the form of a quadratic map. -/
@[simp]
theorem ofQuadraticMap_carrier (q : QuadraticMap S P N)
    (hq : Function.Bijective q.polarBilin) : (ofQuadraticMap q hq).carrier = .of S P :=
  rfl

/-- The hermitian form of a quadratic map. -/
@[simp]
theorem ofQuadraticMap_form (q : QuadraticMap S P N) (hq : Function.Bijective q.polarBilin) :
    (ofQuadraticMap q hq).form = HermitianForm.quadraticMapEquiv.symm q :=
  rfl

/-- The quadratic map of the form of a quadratic map `q` is `q`. -/
@[simp]
theorem toQuadraticMap_ofQuadraticMap (q : QuadraticMap S P N)
    (hq : Function.Bijective q.polarBilin) : (ofQuadraticMap q hq).toQuadraticMap = q :=
  HermitianForm.quadraticMapEquiv.apply_symm_apply q

/-- The quadratic map of the form of a quadratic map `q` is isometric to `q`. This avoids
identifying the underlying module of the form with `P` in statements about `q`. -/
theorem equivalent_toQuadraticMap_ofQuadraticMap (q : QuadraticMap S P N)
    (hq : Function.Bijective q.polarBilin) : (ofQuadraticMap q hq).toQuadraticMap.Equivalent q :=
  ⟨⟨.refl S P, fun v ↦ DFunLike.congr_fun (toQuadraticMap_ofQuadraticMap q hq).symm v⟩⟩

variable {P' : Type v} [AddCommGroup P'] [Module S P'] [Module.Finite S P']
  [Module.Projective S P']

/-- The form of an orthogonal sum of quadratic maps is the orthogonal sum of their forms. -/
@[simp]
theorem ofQuadraticMap_prod (q : QuadraticMap S P N) (q' : QuadraticMap S P' N)
    (hq : Function.Bijective q.polarBilin) (hq' : Function.Bijective q'.polarBilin) :
    ofQuadraticMap (q.prod q') (by
      simpa using ((ofQuadraticMap q hq).orthogonalSum
        (ofQuadraticMap q' hq')).bijective_polarBilin_toQuadraticMap) =
      (ofQuadraticMap q hq).orthogonalSum (ofQuadraticMap q' hq') :=
  NonsingularHermitianForm.ext rfl <| heq_of_eq <|
    HermitianForm.quadraticMapEquiv.injective <| by simp

/-- The form of the negative of a quadratic map is the negative of its form. -/
@[simp]
theorem ofQuadraticMap_neg (q : QuadraticMap S P N) (hq : Function.Bijective q.polarBilin) :
    ofQuadraticMap (-q) (by
      simpa using (-ofQuadraticMap q hq).bijective_polarBilin_toQuadraticMap) =
      -ofQuadraticMap q hq :=
  NonsingularHermitianForm.ext rfl <| heq_of_eq <| map_neg HermitianForm.quadraticMapEquiv.symm q

/-- The forms of two quadratic maps are isometric if and only if the quadratic maps are. -/
@[simp]
theorem isIsometric_ofQuadraticMap_iff {q : QuadraticMap S P N} {q' : QuadraticMap S P' N}
    (hq : Function.Bijective q.polarBilin) (hq' : Function.Bijective q'.polarBilin) :
    (ofQuadraticMap q hq).IsIsometric (ofQuadraticMap q' hq') ↔ q.Equivalent q' :=
  have e := equivalent_toQuadraticMap_ofQuadraticMap q hq
  have e' := equivalent_toQuadraticMap_ofQuadraticMap q' hq'
  isIsometric_iff_equivalent.trans
    ⟨fun h ↦ (e.symm.trans h).trans e', fun h ↦ (e.trans h).trans e'.symm⟩

/-- The form of a quadratic map is metabolic if and only if the quadratic map vanishes on a direct
summand which is its own orthogonal for the polar form. -/
theorem isMetabolic_ofQuadraticMap_iff {q : QuadraticMap S P N}
    (hq : Function.Bijective q.polarBilin) :
    (ofQuadraticMap q hq).IsMetabolic ↔ ∃ L : Submodule S P, IsComplemented L ∧
      q.IsTotallyIsotropic L ∧ ∀ v, v ∈ L ↔ ∀ w ∈ L, QuadraticMap.polar q v w = 0 := by
  simp [isMetabolic_iff_exists_isTotallyIsotropic]

end OfQuadraticMap

section OfQuadraticForm

variable {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The nonsingular hermitian form of a quadratic form with nondegenerate polar form on a
finite-dimensional vector space. -/
-- The body is exposed because the type of `form` depends on `carrier`.
@[expose, implicit_reducible] def ofQuadraticForm (q : QuadraticForm k V)
    (hq : q.polarBilin.Nondegenerate) :
    (quadratic (trivial k k)).NonsingularHermitianForm :=
  ofQuadraticMap q <| by
    have h : q.polarBilin = (LinearMap.BilinForm.toDual _ hq).toLinearMap := by
      ext; simp [LinearMap.BilinForm.toDual_def]
    rw [h]
    exact LinearEquiv.bijective _

/-- The underlying module of the form of a quadratic form. -/
@[simp]
theorem ofQuadraticForm_carrier (q : QuadraticForm k V) (hq : q.polarBilin.Nondegenerate) :
    (ofQuadraticForm q hq).carrier = .of k V :=
  rfl

/-- The hermitian form of a quadratic form. -/
@[simp]
theorem ofQuadraticForm_form (q : QuadraticForm k V) (hq : q.polarBilin.Nondegenerate) :
    (ofQuadraticForm q hq).form = HermitianForm.quadraticMapEquiv.symm q :=
  rfl

/-- The quadratic map of the form of a quadratic form `q` is `q`. -/
@[simp]
theorem toQuadraticMap_ofQuadraticForm (q : QuadraticForm k V)
    (hq : q.polarBilin.Nondegenerate) : (ofQuadraticForm q hq).toQuadraticMap = q :=
  toQuadraticMap_ofQuadraticMap q _

/-- The quadratic map of the form of a quadratic form `q` is isometric to `q`. -/
theorem equivalent_toQuadraticMap_ofQuadraticForm (q : QuadraticForm k V)
    (hq : q.polarBilin.Nondegenerate) :
    (ofQuadraticForm q hq).toQuadraticMap.Equivalent q :=
  equivalent_toQuadraticMap_ofQuadraticMap q _

variable {V' : Type u} [AddCommGroup V'] [Module k V'] [FiniteDimensional k V']

/-- The form of an orthogonal sum of quadratic forms is the orthogonal sum of their forms. -/
@[simp]
theorem ofQuadraticForm_prod (q : QuadraticForm k V) (q' : QuadraticForm k V')
    (hq : q.polarBilin.Nondegenerate) (hq' : q'.polarBilin.Nondegenerate) :
    ofQuadraticForm (q.prod q') (by
      simpa using ((ofQuadraticForm q hq).orthogonalSum
        (ofQuadraticForm q' hq')).nondegenerate_polarBilin_toQuadraticMap) =
      (ofQuadraticForm q hq).orthogonalSum (ofQuadraticForm q' hq') :=
  ofQuadraticMap_prod q q' _ _

/-- The form of the negative of a quadratic form is the negative of its form. -/
@[simp]
theorem ofQuadraticForm_neg (q : QuadraticForm k V) (hq : q.polarBilin.Nondegenerate) :
    ofQuadraticForm (-q) (by
      simpa using (-ofQuadraticForm q hq).nondegenerate_polarBilin_toQuadraticMap) =
      -ofQuadraticForm q hq :=
  ofQuadraticMap_neg q _

/-- The forms of two quadratic forms are isometric if and only if the quadratic forms are. -/
@[simp]
theorem isIsometric_ofQuadraticForm_iff {q : QuadraticForm k V} {q' : QuadraticForm k V'}
    (hq : q.polarBilin.Nondegenerate) (hq' : q'.polarBilin.Nondegenerate) :
    (ofQuadraticForm q hq).IsIsometric (ofQuadraticForm q' hq') ↔ q.Equivalent q' :=
  isIsometric_ofQuadraticMap_iff _ _

/-- The form of a quadratic form is metabolic if and only if the quadratic form has a maximal
isotropic subspace: one on which it vanishes, and which is its own orthogonal for the polar form. -/
theorem isMetabolic_ofQuadraticForm_iff {q : QuadraticForm k V}
    (hq : q.polarBilin.Nondegenerate) :
    (ofQuadraticForm q hq).IsMetabolic ↔ ∃ L : Submodule k V, q.IsMaxIsotropic L := by
  rw [isMetabolic_iff_exists_isLagrangian, toQuadraticMap_ofQuadraticForm]
  exact exists_congr fun L ↦ QuadraticMap.isLagrangian_iff.trans <| and_iff_right (exists_isCompl L)

end OfQuadraticForm

/-- Every form is the form of its quadratic map. -/
@[simp]
theorem ofQuadraticMap_toQuadraticMap (X : (quadratic (trivial S N)).NonsingularHermitianForm) :
    ofQuadraticMap X.toQuadraticMap X.bijective_polarBilin_toQuadraticMap = X :=
  NonsingularHermitianForm.ext rfl <| heq_of_eq <| by ext <;> simp

/-- Over a field, every form is the form of its quadratic form. -/
@[simp]
theorem ofQuadraticForm_toQuadraticMap {k : Type u} [Field k]
    (X : (quadratic (trivial k k)).NonsingularHermitianForm) :
    ofQuadraticForm X.toQuadraticMap X.nondegenerate_polarBilin_toQuadraticMap = X :=
  ofQuadraticMap_toQuadraticMap X

end TauCeti.ModuleWithInvolution.FormParameter.NonsingularHermitianForm
