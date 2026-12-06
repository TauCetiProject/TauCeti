/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.EngelSubalgebra
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Lie.Semisimple.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.Algebra.Lie.Subalgebra.Automorphism

/-!
# Basic infrastructure for Lie modules

This file supplies general constructions for Lie modules that are missing from Mathlib.

## Main definitions

* `TauCeti.LieModuleEquiv.ofBijective`: a bijective morphism of Lie modules is an equivalence.
* `LieModuleEquiv.restrictLie`: an equivalence of Lie modules over a Lie algebra, read as
  one over a Lie subalgebra.
* `LieModuleEquiv.congrRight` and `LieModuleEquiv.congrLeft`: postcomposition and
  precomposition with an equivalence of Lie modules, as linear equivalences of morphism spaces.
* `TauCeti.lieAnnihilator`: the Lie subalgebra of elements annihilating a vector in a Lie
  module.
* `LieHom.lieIdealComap`: a Lie homomorphism restricted to the preimage of a Lie ideal, as a
  Lie homomorphism into that ideal.
* `LieIdeal.orderIsoMapComap`: an equivalence of Lie algebras as an order isomorphism of the
  lattices of Lie ideals.

## Main results

* `LieIdeal.center_eq_bot_of_isCompl_center`: an ideal complementary to the centre is
  centreless; this needs only a commutative base ring, with no finite-dimensionality assumption.
* `LieHom.center_eq_bot_of_range_eq_of_isCompl`: a Lie algebra embedded onto an ideal
  complementary to the centre is centreless. This reads the Lie algebra of a subgroup integrating
  `⁅𝔤, 𝔤⁆`.
* `LieHom.map_center_le_center` and `LieEquiv.map_center`: a surjective Lie algebra homomorphism
  maps the centre into the centre, and a Lie algebra isomorphism maps it onto the centre.
* `LieEquiv.isSimple_iff`: a Lie equivalence preserves and reflects simplicity.
* `LieEquiv.isCompl_map`: a Lie algebra isomorphism maps complementary ideals to complementary
  ideals.
* `LieEquiv.isCompl_center_derivedSeries_iff`: whether the centre and the derived ideal are
  complementary is invariant under isomorphism of Lie algebras.
* `LieModule.isIrreducible_compLieHom_of_eq_bot_or_eq_top`: an underlying-submodule dichotomy for
  a representation implies irreducibility of the induced Lie module.
* `Module.Basis.repr_lie_eq_sum`: a Lie bracket coordinate is a weighted sum of bracket columns.

* `TauCeti.LieModuleHom.instModuleFinite`: the morphism space is finitely generated when its
  source is finitely generated and its target is Noetherian over the base ring.
* `TauCeti.instIsTrivialLieSubalgebra`: a trivial Lie module is trivial over every Lie
  subalgebra.
* `TauCeti.lieSpan_le_lieAnnihilator`: a vector annihilated by a generating set is annihilated by
  the Lie subalgebra it generates.
* `TauCeti.mem_lieAnnihilator`: membership in `lieAnnihilator R L v` is equivalent to vanishing
  of the Lie action on `v`.
* `TauCeti.lieAnnihilator_eq_top_iff` and `TauCeti.lieAnnihilator_eq_top`: the annihilator of
  `v` is all of `L` exactly when every element annihilates `v`, in particular in a trivial module.
* `TauCeti.lieAnnihilator_zero`: the annihilator of the zero vector is all of `L`.
* `TauCeti.apply_lie_eq_zero_of_lieAnnihilator_eq_top`: a coadjoint-fixed functional vanishes on
  brackets.
* `TauCeti.instIsTrivialDual`: the dual of a trivial Lie module is trivial, so for an abelian
  Lie algebra the annihilator of every element of the dual is the whole algebra.
* `LieAlgebra.ad_eq_toEnd`: the adjoint action is the action `toEnd R L L` of `L` on itself.
* `LieSubalgebra.apply_mem_of_mem`: every element of a Lie subalgebra `L` of `𝔤𝔩(V)` preserves
  each `L`-submodule of `V`.
* `LieModule.toEnd_eq_zero_of_isTrivial` and `LieAlgebra.ad_eq_zero_of_isLieAbelian`: on a
  trivial Lie module, in particular in an abelian Lie algebra, every element acts by zero.
* `LieModule.commute_toEnd_of_isLieAbelian`: the actions of two elements of an abelian Lie
  algebra commute on every Lie module.
* `LieSubalgebra.lie_eq_zero_of_mem` and `LieIdeal.lie_eq_zero_of_mem`: two elements of an
  abelian Lie subalgebra, or of an abelian Lie ideal, have zero bracket in the ambient Lie algebra.
* `LieIdeal.lie_eq_zero_of_disjoint`: the bracket vanishes between Lie ideals with trivial
  intersection.
* `LieHom.map_ad_pow`: a Lie homomorphism carries `(ad x) ^ n y` to `(ad (f x)) ^ n (f y)`.
* `LieEquiv.map_engel`: a Lie algebra isomorphism carries the Engel subalgebra of `x` onto that
  of its image.
* `LieEquiv.ker_ad_apply`: a Lie algebra isomorphism carries the centralizer of `x` onto that of
  its image.
* `TauCeti.iInf_ker_ad_eq_of_forall_lt`: a maximal abelian subspace is its own centralizer.
* `LieHom.isNilpotent_ad_of_surjective`: adjoint nilpotence descends along a surjective
  Lie homomorphism.
* `LieHom.lieIdealComap_injective`: the restriction of an injective Lie homomorphism to the
  preimage of a Lie ideal is injective.
* `LieSubmodule.lie_iSup`: bracketing with a Lie ideal distributes over suprema of Lie submodules.
* `TauCeti.ad_pow_succ_apply`: an additional adjoint action can be applied to the argument.
* `TauCeti.ad_neg_pow_apply_eq_zero`: negating the acting element preserves adjoint vanishing.
* `LieSubalgebra.engel_neg`: negating the acting element preserves the Engel subalgebra.
* `TauCeti.ad_pow_apply_eq_ad_pow_apply`: iterating the adjoint action gives the same element
  whichever base ring the Lie algebra is read over.
* `TauCeti.left_ne_zero_of_lie_eq_smul`: an element acting on a nonzero vector by a nonzero
  scalar is nonzero.
* `TauCeti.left_ne_zero_of_lie_eq_nsmul`: the same for a nonzero natural multiple, in a module
  without natural-number torsion.
* `TauCeti.isTrivial_of_forall_lie_eq_zero_of_lieSpan_eq_top`: a Lie module generated by
  a vector annihilated by the Lie algebra is trivial.
* `LinearMap.ext_on_of_lieSpan_eq_top`: a linear map carrying the action of each `x` to that of
  `φ x` is determined on a set generating its source as a Lie module.
* `LieModuleHom.ext_of_lieSpan_eq_top`: a morphism of Lie modules is determined on a set
  generating its source.
* `LieSubmodule.map_lieSpan`: a morphism of Lie modules carries the submodule generated by a set
  onto the submodule generated by its image.
* `LieEquiv.apply_mem_center_iff`, `LieEquiv.centerCongr`, `LieEquiv.coe_centerCongr`,
  `LieEquiv.centerCongr_symm`, `LieEquiv.involutive_centerCongr`: a Lie equivalence transports
  membership in the centre and induces an equivalence between centres.
-/

public section

namespace LieModule

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M] [Nontrivial M]

/-- A dichotomy for the underlying submodules invariant under a representation makes the module
obtained by pulling back the endomorphism action along that representation irreducible. -/
theorem isIrreducible_compLieHom_of_eq_bot_or_eq_top (f : L →ₗ⁅R⁆ Module.End R M)
    (h : ∀ N : Submodule R M, (∀ x, N.map (f x) ≤ N) → N = ⊥ ∨ N = ⊤) :
    letI : LieRingModule L M := LieRingModule.compLieHom _ f
    letI : LieModule R L M := LieModule.compLieHom _ f
    IsIrreducible R L M := by
  let _ : LieRingModule L M := LieRingModule.compLieHom _ f
  let _ : LieModule R L M := LieModule.compLieHom _ f
  refine IsIrreducible.mk fun N hN => ?_
  rw [← LieSubmodule.toSubmodule_eq_top]
  refine (h N.toSubmodule ?_).resolve_left ?_
  · intro x
    rintro _ ⟨m, hm, rfl⟩
    have hm' := N.lie_mem (x := x) hm
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply] at hm'
    exact (LieSubmodule.mem_carrier (N := N)).mp hm'
  · exact fun hbot => hN ((LieSubmodule.toSubmodule_eq_bot N).mp hbot)

end LieModule

/-- The adjoint action `ad R L` is by definition the action `LieModule.toEnd R L L` of `L` on
itself. Rewriting with this lemma moves results about Lie modules to the adjoint action. -/
theorem LieAlgebra.ad_eq_toEnd (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieAlgebra.ad R L = LieModule.toEnd R L L :=
  rfl

/-- On a trivial Lie module every element of the Lie algebra acts by zero. -/
@[simp]
theorem LieModule.toEnd_eq_zero_of_isTrivial {R L M : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [LieModule.IsTrivial L M] (x : L) : LieModule.toEnd R L M x = 0 :=
  LinearMap.ext fun m ↦ by rw [LieModule.toEnd_apply_apply, trivial_lie_zero, LinearMap.zero_apply]

/-- The actions of two elements of an abelian Lie algebra commute on every Lie module. -/
theorem LieModule.commute_toEnd_of_isLieAbelian {R L M : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsLieAbelian L] [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] (x y : L) : Commute (LieModule.toEnd R L M x) (LieModule.toEnd R L M y) :=
  LieModule.commute_toEnd_of_mem_center_left M
    (by rw [(LieAlgebra.isLieAbelian_iff_center_eq_top R L).1 inferInstance]; trivial) y

/-- In an abelian Lie algebra the adjoint action of every element vanishes. -/
@[simp]
theorem LieAlgebra.ad_eq_zero_of_isLieAbelian {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [IsLieAbelian L] (x : L) : LieAlgebra.ad R L x = 0 :=
  LieModule.toEnd_eq_zero_of_isTrivial x

/-- Two elements of an abelian Lie subalgebra have zero bracket in the ambient Lie algebra. -/
theorem LieSubalgebra.lie_eq_zero_of_mem {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {H : LieSubalgebra R L} [IsLieAbelian H] {x y : L} (hx : x ∈ H) (hy : y ∈ H) :
    ⁅x, y⁆ = 0 := by
  simpa using congr_arg ((↑) : H → L) (trivial_lie_zero H H ⟨x, hx⟩ ⟨y, hy⟩)

/-- Two elements of an abelian Lie ideal have zero bracket in the ambient Lie algebra. -/
theorem LieIdeal.lie_eq_zero_of_mem {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {I : LieIdeal R L} [IsLieAbelian I] {x y : L} (hx : x ∈ I) (hy : y ∈ I) : ⁅x, y⁆ = 0 :=
  have : IsLieAbelian (I : LieSubalgebra R L) := ‹IsLieAbelian I›
  LieSubalgebra.lie_eq_zero_of_mem (H := (I : LieSubalgebra R L)) hx hy

/-- The bracket of elements of two Lie ideals with trivial intersection vanishes. -/
theorem LieIdeal.lie_eq_zero_of_disjoint {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {I J : LieIdeal R L} (h : Disjoint I J) {x y : L} (hx : x ∈ I) (hy : y ∈ J) : ⁅x, y⁆ = 0 :=
  (LieSubmodule.mem_bot _).mp <| h.le_bot <|
    (LieSubmodule.mem_inf _ _ _).mpr ⟨lie_mem_left R L I x y hx, lie_mem_right R L J x y hy⟩

/-- An equivalence of Lie algebras induces an order isomorphism of the lattices of Lie ideals,
acting by `LieIdeal.map` with inverse `LieIdeal.comap`. -/
noncomputable def LieIdeal.orderIsoMapComap {R L L' : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') :
    LieIdeal R L ≃o LieIdeal R L' where
  toFun I := I.map e.toLieHom
  invFun J := J.comap e.toLieHom
  left_inv I := by ext; simp
  right_inv J := by ext; simp
  map_rel_iff' {I J} := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ LieIdeal.map_mono h⟩
    simpa using h (LieIdeal.mem_map (f := e.toLieHom) hx)

@[simp]
theorem LieIdeal.orderIsoMapComap_apply {R L L' : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') (I : LieIdeal R L) :
    LieIdeal.orderIsoMapComap e I = I.map e.toLieHom :=
  (rfl)

@[simp]
theorem LieIdeal.orderIsoMapComap_symm_apply {R L L' : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') (J : LieIdeal R L') :
    (LieIdeal.orderIsoMapComap e).symm J = J.comap e.toLieHom :=
  (rfl)

/-- Simplicity of Lie algebras is invariant under Lie algebra equivalences. -/
theorem LieEquiv.isSimple_iff {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') :
    LieAlgebra.IsSimple R L ↔ LieAlgebra.IsSimple R L' := by
  have ha := lie_abelian_iff_equiv_lie_abelian e
  by_cases h : IsLieAbelian L
  · exact ⟨fun hs ↦ False.elim (hs.non_abelian h), fun hs ↦ False.elim (hs.non_abelian (ha.mp h))⟩
  · rw [← LieAlgebra.isSimple_iff_of_not_isLieAbelian R _ h,
      ← LieAlgebra.isSimple_iff_of_not_isLieAbelian R _ (fun h' ↦ h (ha.mpr h'))]
    exact (LieIdeal.orderIsoMapComap e).isSimpleOrder_iff

section EndSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every element of a Lie subalgebra `L` of `𝔤𝔩(V)` preserves each `L`-submodule of `V`. -/
theorem LieSubalgebra.apply_mem_of_mem {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (L : LieSubalgebra K (Module.End K V)) {z : Module.End K V} (hz : z ∈ L)
    (W : LieSubmodule K L V) : ∀ w ∈ W, z w ∈ W :=
  fun w hw ↦ by simpa using W.lie_mem (x := ⟨z, hz⟩) hw

end EndSubalgebra

section LieEquivOfBijective

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂]
  [LieAlgebra R L₂]

/-- The equivalence `LieEquiv.ofBijective f h` applies `f`. Mathlib provides only
`LieEquiv.toLinearEquiv_ofBijective`. -/
@[simp]
theorem LieEquiv.ofBijective_apply (f : L₁ →ₗ⁅R⁆ L₂) (h : Function.Bijective f) (x : L₁) :
    LieEquiv.ofBijective f h x = f x :=
  rfl

end LieEquivOfBijective

namespace TauCeti

universe u v w w₁ w₂

section LieModule

variable {R : Type u} {L : Type v} {M : Type w}
variable [CommRing R] [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M]

namespace LieModuleEquiv

variable {N : Type w₁} [AddCommGroup N] [Module R N] [LieRingModule L N]

/-- A bijective morphism of Lie modules is an equivalence of Lie modules. This is the Lie module
analogue of `LieEquiv.ofBijective`. -/
noncomputable def ofBijective (f : M →ₗ⁅R,L⁆ N) (hf : Function.Bijective f) : M ≃ₗ⁅R,L⁆ N :=
  { LinearEquiv.ofBijective (f : M →ₗ[R] N) hf with
    toFun := f
    map_lie' := f.map_lie _ _ }

@[simp]
theorem ofBijective_apply (f : M →ₗ⁅R,L⁆ N) (hf : Function.Bijective f) (m : M) :
    ofBijective f hf m = f m := by rfl

/-- **An equivalence of `L`-modules is an equivalence of `L'`-modules** for a Lie subalgebra
`L' ≤ L`, with the same underlying map. This is Mathlib's `LieModuleHom.restrictLie` for
equivalences. -/
noncomputable def _root_.LieModuleEquiv.restrictLie [LieAlgebra R L] (e : M ≃ₗ⁅R,L⁆ N)
    (L' : LieSubalgebra R L) : M ≃ₗ⁅R,L'⁆ N :=
  ofBijective ((e : M →ₗ⁅R,L⁆ N).restrictLie L') ⟨e.injective, e.surjective⟩

@[simp]
theorem _root_.LieModuleEquiv.coe_restrictLie [LieAlgebra R L] (e : M ≃ₗ⁅R,L⁆ N)
    (L' : LieSubalgebra R L) :
    ⇑(e.restrictLie L') = e := by
  funext m
  refine (ofBijective_apply ((e : M →ₗ⁅R,L⁆ N).restrictLie L') _ m).trans ?_
  rw [LieModuleHom.coe_restrictLie]
  rfl

section CongrRight

variable {P : Type w₂} [AddCommGroup P] [Module R P] [LieRingModule L P]
variable [LieAlgebra R L] [LieModule R L N] [LieModule R L P]

/-- **Postcomposition with an equivalence of Lie modules**, as an `R`-linear equivalence
`(M →ₗ⁅R,L⁆ N) ≃ₗ[R] (M →ₗ⁅R,L⁆ P)` of morphism spaces. This is the Lie-module analogue of
`LinearEquiv.congrRight`, which is unavailable here because a `LieModuleHom` is not a
`LinearMap`. -/
def _root_.LieModuleEquiv.congrRight (e : N ≃ₗ⁅R,L⁆ P) : (M →ₗ⁅R,L⁆ N) ≃ₗ[R] (M →ₗ⁅R,L⁆ P) where
  toFun f := (e : N →ₗ⁅R,L⁆ P).comp f
  invFun g := (e.symm : P →ₗ⁅R,L⁆ N).comp g
  map_add' _ _ := by ext m; simp
  map_smul' _ _ := by ext m; simp
  left_inv f := by ext m; simp
  right_inv g := by ext m; simp

@[simp]
theorem _root_.LieModuleEquiv.congrRight_apply (e : N ≃ₗ⁅R,L⁆ P) (f : M →ₗ⁅R,L⁆ N) (m : M) :
    LieModuleEquiv.congrRight (M := M) e f m = e (f m) := by
  rfl

@[simp]
theorem _root_.LieModuleEquiv.congrRight_symm_apply (e : N ≃ₗ⁅R,L⁆ P) (g : M →ₗ⁅R,L⁆ P) (m : M) :
    (LieModuleEquiv.congrRight (M := M) e).symm g m = e.symm (g m) := by
  rfl

end CongrRight

section CongrLeft

variable {P : Type w₂} [AddCommGroup P] [Module R P] [LieRingModule L P]
variable [LieAlgebra R L] [LieModule R L P]

/-- **Precomposition with an equivalence of Lie modules**, as an `R`-linear equivalence
`(M →ₗ⁅R,L⁆ P) ≃ₗ[R] (N →ₗ⁅R,L⁆ P)` of morphism spaces. This is the source-variable companion of
`LieModuleEquiv.congrRight`. -/
def _root_.LieModuleEquiv.congrLeft (e : M ≃ₗ⁅R,L⁆ N) : (M →ₗ⁅R,L⁆ P) ≃ₗ[R] (N →ₗ⁅R,L⁆ P) where
  toFun f := f.comp (e.symm : N →ₗ⁅R,L⁆ M)
  invFun g := g.comp (e : M →ₗ⁅R,L⁆ N)
  map_add' _ _ := by ext n; simp
  map_smul' _ _ := by ext n; simp
  left_inv f := by ext m; simp
  right_inv g := by ext n; simp

@[simp]
theorem _root_.LieModuleEquiv.congrLeft_apply (e : M ≃ₗ⁅R,L⁆ N) (f : M →ₗ⁅R,L⁆ P) (n : N) :
    LieModuleEquiv.congrLeft (P := P) e f n = f (e.symm n) := by
  rfl

@[simp]
theorem _root_.LieModuleEquiv.congrLeft_symm_apply (e : M ≃ₗ⁅R,L⁆ N) (g : N →ₗ⁅R,L⁆ P) (m : M) :
    (LieModuleEquiv.congrLeft (P := P) e).symm g m = g (e m) := by
  rfl

end CongrLeft

end LieModuleEquiv

/-- An element of `L` acting on a nonzero vector by a nonzero scalar is itself nonzero. -/
theorem left_ne_zero_of_lie_eq_smul [NoZeroSMulDivisors R M] {x : L} {m : M} {t : R}
    (hx : ⁅x, m⁆ = t • m) (ht : t ≠ 0) (hm : m ≠ 0) : x ≠ 0 := by
  rintro rfl
  rw [zero_lie] at hx
  exact hm ((eq_zero_or_eq_zero_of_smul_eq_zero hx.symm).resolve_left ht)

/-- In a Lie module without natural-number torsion (for instance, one over a field of
characteristic zero), an element of `L` acting on a nonzero vector by a nonzero natural multiple is
itself nonzero. -/
theorem left_ne_zero_of_lie_eq_nsmul [NoZeroSMulDivisors ℕ M] {x : L} {m : M}
    {n : ℕ} (hx : ⁅x, m⁆ = n • m) (hn : n ≠ 0) (hm : m ≠ 0) : x ≠ 0 := by
  rintro rfl
  rw [zero_lie] at hx
  exact hm ((smul_eq_zero.mp hx.symm).resolve_left hn)

variable [LieAlgebra R L]

/-- Bracketing with a Lie ideal distributes over suprema of Lie submodules. -/
theorem _root_.LieSubmodule.lie_iSup {ι : Type*} (I : LieIdeal R L)
    (N : ι → LieSubmodule R L M) : ⁅I, ⨆ i, N i⁆ = ⨆ i, ⁅I, N i⁆ := by
  refine le_antisymm ?_ (iSup_le fun i ↦ LieSubmodule.mono_lie_right _ (le_iSup N i))
  rw [LieSubmodule.lie_le_iff]
  intro x hx m hm
  refine LieSubmodule.iSup_induction N (motive := fun y ↦ ⁅x, y⁆ ∈ ⨆ i, ⁅I, N i⁆) hm
    (fun i y hy ↦ ?_) (by simp) (fun y z hy hz ↦ ?_)
  · exact LieSubmodule.mem_iSup_of_mem i (LieSubmodule.lie_mem_lie hx hy)
  · rw [lie_add]
    exact add_mem hy hz

/-- A trivial Lie module is trivial over every Lie subalgebra, which acts through `L`. -/
instance instIsTrivialLieSubalgebra [LieModule.IsTrivial L M] (H : LieSubalgebra R L) :
    LieModule.IsTrivial H M where
  trivial x m := by rw [LieSubalgebra.coe_bracket_of_module, trivial_lie_zero]

variable [LieModule R L M]

/-- The dual of a trivial Lie module is trivial: `⁅x, f⁆ m = - f ⁅x, m⁆ = 0`. For an abelian Lie
algebra this makes the coadjoint module `Module.Dual R L` trivial. -/
instance instIsTrivialDual [LieModule.IsTrivial L M] :
    LieModule.IsTrivial L (Module.Dual R M) where
  trivial x f := by
    ext m
    simp [trivial_lie_zero]

section Annihilator

variable (R L)

/-- The elements of `L` annihilating a fixed vector `v` form a Lie subalgebra: the bracket is
linear in its left argument, and the Leibniz rule `lie_lie` closes the set under brackets. -/
def lieAnnihilator (v : M) : LieSubalgebra R L where
  carrier := {x : L | ⁅x, v⁆ = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [add_lie, hx, hy, add_zero]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [zero_lie]
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [smul_lie, hx, smul_zero]
  lie_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [lie_lie, hx, hy, lie_zero, lie_zero, sub_zero]

/-- Membership in the annihilator of a vector is exactly vanishing of the Lie action. -/
@[simp]
theorem mem_lieAnnihilator {v : M} {x : L} :
    x ∈ lieAnnihilator R L v ↔ ⁅x, v⁆ = 0 :=
  Iff.rfl

/-- The annihilator of a vector is the whole Lie algebra exactly when every element of `L`
annihilates the vector. -/
theorem lieAnnihilator_eq_top_iff {v : M} :
    lieAnnihilator R L v = ⊤ ↔ ∀ x : L, ⁅x, v⁆ = 0 :=
  ⟨fun h x ↦ (mem_lieAnnihilator R L).1 (h ▸ LieSubalgebra.mem_top x),
    fun h ↦ eq_top_iff.2 fun x _ ↦ (mem_lieAnnihilator R L).2 (h x)⟩

/-- In a trivial Lie module, the annihilator of every vector is the whole Lie algebra. -/
@[simp]
theorem lieAnnihilator_eq_top [LieModule.IsTrivial L M] (v : M) : lieAnnihilator R L v = ⊤ :=
  (lieAnnihilator_eq_top_iff R L).2 fun x ↦ trivial_lie_zero L M x v

/-- The annihilator of the zero vector is the whole Lie algebra. -/
@[simp]
theorem lieAnnihilator_zero : lieAnnihilator R L (0 : M) = ⊤ :=
  (lieAnnihilator_eq_top_iff R L).2 lie_zero

variable {R L} in
/-- **A coadjoint-fixed functional vanishes on brackets.** If every element of `L` annihilates
`ν` in the coadjoint module `Module.Dual R L`, then `ν ⁅x, y⁆ = 0`. -/
theorem apply_lie_eq_zero_of_lieAnnihilator_eq_top {ν : Module.Dual R L}
    (hν : lieAnnihilator R L ν = ⊤) (x y : L) : ν ⁅x, y⁆ = 0 := by
  have := LinearMap.congr_fun ((lieAnnihilator_eq_top_iff R L).1 hν x) y
  rwa [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero] at this

/-- **A vector annihilated by a set of Lie elements is annihilated by the Lie subalgebra that set
generates.** The annihilator is a Lie subalgebra, so the universal property of `lieSpan` promotes
vanishing on a generating set to vanishing on the whole span. -/
theorem lieSpan_le_lieAnnihilator {s : Set L} {v : M} (hs : ∀ x ∈ s, ⁅x, v⁆ = 0) :
    LieSubalgebra.lieSpan R L s ≤ lieAnnihilator R L v :=
  LieSubalgebra.lieSpan_le.mpr fun x hx => (mem_lieAnnihilator R L).mpr (hs x hx)

end Annihilator

/-- A Lie module generated by a vector annihilated by every element of the Lie algebra is
trivial. -/
theorem isTrivial_of_forall_lie_eq_zero_of_lieSpan_eq_top {v : M}
    (h : ∀ x : L, ⁅x, v⁆ = 0) (hgen : LieSubmodule.lieSpan R L {v} = ⊤) :
    _root_.LieModule.IsTrivial L M := by
  refine (_root_.LieModule.isTrivial_iff_max_triv_eq_top
    (R := R) (L := L) (M := M)).mpr ?_
  apply eq_top_iff.mpr
  rw [← hgen, LieSubmodule.lieSpan_le]
  exact Set.singleton_subset_iff.mpr
    ((_root_.LieModule.mem_maxTrivSubmodule R L M v).mpr h)

end LieModule

namespace LieModuleHom

/-! ### Morphism spaces of Lie modules -/

/-- When the source is finitely generated and the target is Noetherian as modules over the base
ring, their space of Lie module morphisms is finitely generated over that ring. In particular,
the morphism space of two finite-dimensional Lie modules over a field is finite-dimensional. -/
instance instModuleFinite {R : Type u} {L : Type v} {M : Type w} {N : Type w₁}
    [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    [IsNoetherian R N] :
    Module.Finite R (M →ₗ⁅R,L⁆ N) :=
  Module.Finite.equiv (LieModule.maxTrivLinearMapEquivLieModuleHom (R := R) (L := L)
    (M := M) (N := N))

end LieModuleHom

/-- **The adjoint action does not depend on the base ring.** A Lie algebra over two commutative
rings has one bracket, so iterating `ad` over either ring gives the same element. This reads a
higher Serre relation proved over `ℤ` as the relation asked of a Lie algebra over `ℚ`. -/
theorem ad_pow_apply_eq_ad_pow_apply {L : Type*} [LieRing L] (R S : Type*) [CommRing R]
    [CommRing S] [LieAlgebra R L] [LieAlgebra S L] (x y : L) (k : ℕ) :
    (LieAlgebra.ad R L x ^ k) y = (LieAlgebra.ad S L x ^ k) y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
      simp only [pow_succ, _root_.mul_apply_eq_comp, LieAlgebra.ad_apply]
      exact ih ⁅x, y⁆

section Adjoint

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- An additional adjoint action can be applied to the argument before the preceding powers. -/
theorem ad_pow_succ_apply (x y : L) (n : ℕ) :
    (LieAlgebra.ad R L x ^ (n + 1)) y = (LieAlgebra.ad R L x ^ n) ⁅x, y⁆ := by
  rw [pow_succ, _root_.mul_apply_eq_comp, LieAlgebra.ad_apply]

/-- If the `n`-fold adjoint action of `x` annihilates `y`, then so does that of `-x`. -/
theorem ad_neg_pow_apply_eq_zero {x y : L} {n : ℕ} (h : (LieAlgebra.ad R L x ^ n) y = 0) :
    (LieAlgebra.ad R L (-x) ^ n) y = 0 := by
  have hneg : LieAlgebra.ad R L (-x) = (-1 : R) • LieAlgebra.ad R L x := by
    rw [map_neg, neg_smul, one_smul]
  rw [hneg, smul_pow, LinearMap.smul_apply, h, smul_zero]

/-- The Engel subalgebra of `-x` is that of `x`: the powers of `ad (-x)` are those of `ad x` up to
sign. -/
@[simp]
theorem _root_.LieSubalgebra.engel_neg (x : L) :
    LieSubalgebra.engel R (-x) = LieSubalgebra.engel R x := by
  ext y
  simp only [LieSubalgebra.mem_engel_iff]
  refine ⟨fun ⟨n, hn⟩ => ⟨n, ?_⟩, fun ⟨n, hn⟩ => ⟨n, ad_neg_pow_apply_eq_zero hn⟩⟩
  simpa using ad_neg_pow_apply_eq_zero hn

/-- **A Lie homomorphism carries the iterated adjoint action.** `f ((ad x) ^ n y)` is
`(ad (f x)) ^ n (f y)`; relations of the form `(ad x) ^ n y = 0`, such as
Serre's, are transported along a homomorphism by this. -/
@[simp]
theorem _root_.LieHom.map_ad_pow (f : L →ₗ⁅R⁆ L') (x : L) (n : ℕ) (y : L) :
    f ((LieAlgebra.ad R L x ^ n) y) = (LieAlgebra.ad R L' (f x) ^ n) (f y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, _root_.mul_apply_eq_comp, LieAlgebra.ad_apply] at ih ⊢
    rw [ih, f.map_lie]

/-- **A Lie algebra isomorphism carries Engel subalgebras to Engel subalgebras.** The image
under `e` of the Engel subalgebra of `x` is the Engel subalgebra of `e x`. -/
@[simp]
theorem _root_.LieEquiv.map_engel (e : L ≃ₗ⁅R⁆ L') (x : L) :
    (LieSubalgebra.engel R x).map e.toLieHom = LieSubalgebra.engel R (e x) := by
  ext y
  simp only [LieSubalgebra.mem_map, LieSubalgebra.mem_engel_iff]
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨e.symm y, ⟨n, e.injective ?_⟩, by simp⟩⟩
  · rintro ⟨z, ⟨n, hn⟩, rfl⟩
    exact ⟨n, by simpa [hn] using (e.toLieHom.map_ad_pow x n z).symm⟩
  · simp [hn]

section Centralizer

open LieAlgebra LinearMap Module

variable {R : Type*} {L : Type u} {L' : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Lie algebra isomorphism carries the centralizer of `x` onto the centralizer of its image. -/
theorem _root_.LieEquiv.ker_ad_apply (e : L ≃ₗ⁅R⁆ L') (x : L) :
    ker (ad R L' (e x)) = (ker (ad R L x)).map (e.toLinearEquiv : L →ₗ[R] L') := by
  rw [← conj_ad_apply, LinearEquiv.ker_conj]

/-- A Lie algebra isomorphism carries the centralizer of `x` onto the centralizer of its image,
so the two have the same dimension. -/
@[simp]
theorem _root_.LieEquiv.finrank_ker_ad_apply (e : L ≃ₗ⁅R⁆ L') (x : L) :
    finrank R (ker (ad R L' (e x))) = finrank R (ker (ad R L x)) := by
  rw [e.ker_ad_apply, LinearEquiv.finrank_map_eq]

/-- A Lie algebra isomorphism carries the centralizer of `x` onto the centralizer of its image,
so the two have the same cardinal dimension, up to universe lifting. -/
theorem _root_.LieEquiv.lift_rank_ker_ad_apply (e : L ≃ₗ⁅R⁆ L') (x : L) :
    Cardinal.lift.{u} (Module.rank R (ker (ad R L' (e x)))) =
      Cardinal.lift.{v} (Module.rank R (ker (ad R L x))) := by
  rw [e.ker_ad_apply, LinearEquiv.lift_rank_map_eq]

/-- **A maximal abelian subspace is its own centralizer.** If `t` is an abelian subspace of `L`
contained in no larger abelian subspace, every element commuting with all of `t` lies in `t`.
This holds over every commutative ring. -/
theorem iInf_ker_ad_eq_of_forall_lt {t : Submodule R L} (ht : ∀ H ∈ t, ∀ H' ∈ t, ⁅H, H'⁆ = 0)
    (hmax : ∀ s : Submodule R L, t < s → ¬ ∀ H ∈ s, ∀ H' ∈ s, ⁅H, H'⁆ = 0) :
    ⨅ H : t, LinearMap.ker (LieAlgebra.ad R L H) = t := by
  refine le_antisymm (fun Y hY ↦ ?_) fun H' hH' ↦
    Submodule.mem_iInf _ |>.2 fun H ↦ by simpa using ht H H.property H' hH'
  have hY' (H : L) (hH : H ∈ t) : ⁅H, Y⁆ = 0 := by
    simpa using (Submodule.mem_iInf _).1 hY ⟨H, hH⟩
  by_contra hYt
  -- Otherwise `t + R Y` is a strictly larger abelian subspace.
  refine hmax (t ⊔ R ∙ Y) (lt_of_le_of_ne le_sup_left fun h ↦ hYt ?_) fun a ha b hb ↦ ?_
  · rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self Y)
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨x', hx', y', hy', rfl⟩ := Submodule.mem_sup.1 hb
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hy'
  have hYx' : ⁅Y, x'⁆ = 0 := by rw [← lie_skew, hY' x' hx', neg_zero]
  simp [ht x hx x' hx', hY' x hx, hYx']

end Centralizer

/-- Adjoint nilpotence descends along a surjective Lie homomorphism. In particular it descends
to a quotient by any Lie ideal, without a finiteness or characteristic hypothesis. -/
theorem _root_.LieHom.isNilpotent_ad_of_surjective
    (f : L →ₗ⁅R⁆ L') (hf : Function.Surjective f) {x : L}
    (hx : IsNilpotent (LieAlgebra.ad R L x)) :
    IsNilpotent (LieAlgebra.ad R L' (f x)) := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hf y
  rw [← f.map_ad_pow, hn]
  simp

/-- A Lie algebra isomorphism preserves and reflects ad-nilpotence, without finiteness or
characteristic assumptions. -/
@[simp]
theorem _root_.LieEquiv.isNilpotent_ad_apply_iff (e : L ≃ₗ⁅R⁆ L') (x : L) :
    IsNilpotent (LieAlgebra.ad R L' (e x)) ↔ IsNilpotent (LieAlgebra.ad R L x) := by
  refine ⟨fun h ↦ ?_, e.toLieHom.isNilpotent_ad_of_surjective e.surjective⟩
  simpa only [LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply] using
    e.symm.toLieHom.isNilpotent_ad_of_surjective e.symm.surjective h

variable (f : L →ₗ⁅R⁆ L') (I : LieIdeal R L')

/-- The restriction of a Lie homomorphism `f` to the preimage of a Lie ideal `I`, as a Lie
homomorphism into `I`. This is the Lie analogue of `LinearMap.submoduleComap`. -/
def _root_.LieHom.lieIdealComap : I.comap f →ₗ⁅R⁆ I where
  toFun x := ⟨f x, LieIdeal.mem_comap.mp x.property⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (map_smul f _ _)
  map_lie' := Subtype.ext (f.map_lie _ _)

@[simp]
theorem _root_.LieHom.coe_lieIdealComap_apply (x : I.comap f) :
    (f.lieIdealComap I x : L') = f x := by
  rfl

/-- The restriction of an injective Lie homomorphism to the preimage of a Lie ideal is
injective. -/
theorem _root_.LieHom.lieIdealComap_injective (hf : Function.Injective f) :
    Function.Injective (f.lieIdealComap I) := fun x y h ↦
  Subtype.ext (hf (by simpa using congrArg Subtype.val h))

end Adjoint

end TauCeti

namespace Module.Basis

/-- A bracket coordinate is the sum of the bracket columns weighted by the first argument's
basis coordinates. -/
theorem repr_lie_eq_sum {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [Fintype ι] (b : Basis ι R L) (X Y : L) (k : ι) :
    b.repr ⁅X, Y⁆ k = ∑ i : ι, b.repr X i * b.repr ⁅b i, Y⁆ k := by
  classical
  conv_lhs => rw [← b.sum_repr X]
  rw [sum_lie]
  simp [smul_lie, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul]

end Module.Basis

namespace LinearMap

/-! ### Linear maps intertwining two Lie actions -/

/-- **A linear map intertwining two Lie actions is determined on a generating set.** Let `φ` be any
map `L → L'`. Two linear maps `f g : M →ₗ[R] N` that both carry the action of every `x : L` on `M`
to the action of `φ x` on `N`, and that agree on a set generating `M` as a Lie module, are equal.

For `φ = id` this is extensionality of Lie module morphisms on a generating set; for an
automorphism `φ` of `L` it applies to the linear maps from `M` to the twist of `N` by `φ`. -/
theorem ext_on_of_lieSpan_eq_top {R L L' M N : Type*} [CommRing R] [LieRing L]
    [LieRing L'] [AddCommGroup M] [Module R M] [LieRingModule L M] [AddCommGroup N] [Module R N]
    [LieRingModule L' N] {s : Set M} (hs : LieSubmodule.lieSpan R L s = ⊤) (φ : L → L')
    {f g : M →ₗ[R] N} (hf : ∀ x m, f ⁅x, m⁆ = ⁅φ x, f m⁆) (hg : ∀ x m, g ⁅x, m⁆ = ⁅φ x, g m⁆)
    (h : Set.EqOn f g s) : f = g := by
  -- The locus where `f` and `g` agree is a Lie submodule, and it contains the generating set.
  let P : LieSubmodule R L M :=
    { LinearMap.eqLocus f g with
      lie_mem := fun {x m} hm => by
        simp only [Submodule.mem_carrier, SetLike.mem_coe, LinearMap.mem_eqLocus] at hm ⊢
        rw [hf, hg, hm] }
  have hle : (⊤ : LieSubmodule R L M) ≤ P := hs ▸ LieSubmodule.lieSpan_le.mpr h
  exact LinearMap.ext fun m => LinearMap.mem_eqLocus.mp (hle (LieSubmodule.mem_top m))

/-- A linear map between Lie algebras that respects the bracket on a pair `(v, w)` respects it on
the swapped pair. -/
theorem map_lie_swap {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M]
    [LieAlgebra R M] {f : L →ₗ[R] M} {v w : L} (h : f ⁅v, w⁆ = ⁅f v, f w⁆) :
    f ⁅w, v⁆ = ⁅f w, f v⁆ := by
  calc f ⁅w, v⁆ = f (-⁅v, w⁆) := by rw [lie_skew w v]
    _ = -f ⁅v, w⁆ := map_neg _ _
    _ = -⁅f v, f w⁆ := by rw [h]
    _ = ⁅f w, f v⁆ := lie_skew (f w) (f v)

end LinearMap

namespace LieModuleHom

/-- **A morphism of Lie modules is determined on a generating set**: two morphisms that agree on a
set generating their source as a Lie module are equal. -/
theorem ext_of_lieSpan_eq_top {R L M N : Type*} [CommRing R] [LieRing L] [AddCommGroup M]
    [Module R M] [LieRingModule L M] [AddCommGroup N] [Module R N] [LieRingModule L N]
    {s : Set M} (hs : LieSubmodule.lieSpan R L s = ⊤) {f g : M →ₗ⁅R,L⁆ N}
    (h : Set.EqOn f g s) : f = g := by
  have key : (f : M →ₗ[R] N) = g :=
    LinearMap.ext_on_of_lieSpan_eq_top hs _root_.id f.map_lie g.map_lie h
  exact LieModuleHom.ext fun m ↦ LinearMap.congr_fun key m

end LieModuleHom

namespace LieSubmodule

/-- **The image of a generated submodule is generated by the image**: a morphism of Lie modules
carries the Lie submodule generated by `s` onto the one generated by `f '' s`. This is the module
counterpart of Mathlib's `LieSubalgebra.map_lieSpan`. -/
theorem map_lieSpan {R L M N : Type*} [CommRing R] [LieRing L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [AddCommGroup N] [Module R N] [LieRingModule L N]
    (f : M →ₗ⁅R,L⁆ N) (s : Set M) : (lieSpan R L s).map f = lieSpan R L (f '' s) :=
  le_antisymm
    (map_le_iff_le_comap.2 <| lieSpan_le.2 fun m hm ↦ mem_comap.2 <| subset_lieSpan ⟨m, hm, rfl⟩)
    (lieSpan_le.2 <| Set.image_subset_iff.2 fun _ hm ↦ mem_map_of_mem <| subset_lieSpan hm)

end LieSubmodule

namespace LieIdeal

open LieAlgebra

/-- An ideal complementary to the centre of a Lie algebra has zero centre. -/
theorem center_eq_bot_of_isCompl_center {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (J : LieIdeal R L) (hcompl : IsCompl (LieAlgebra.center R L) J) :
    LieAlgebra.center R J = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  have hcx : (x : L) ∈ center R L := by
    apply (LieModule.mem_maxTrivSubmodule R L L (x : L)).mpr
    intro y
    have hy : y ∈ center R L ⊔ J := by
      rw [hcompl.sup_eq_top]
      exact LieSubmodule.mem_top y
    obtain ⟨c, hc, d, hd, rfl⟩ := (LieSubmodule.mem_sup (center R L) J y).mp hy
    have hcbr : ⁅c, (x : L)⁆ = 0 := by
      rw [← lie_skew c (x : L),
        (LieModule.mem_maxTrivSubmodule R L L c).mp hc (x : L), neg_zero]
    rw [add_lie, hcbr, zero_add]
    have hdbr := (LieModule.mem_maxTrivSubmodule R J J x).mp hx (⟨d, hd⟩ : J)
    simpa only [LieHom.map_lie, map_zero, LieIdeal.incl_apply] using congrArg J.incl hdbr
  have hzero : (x : L) ∈ (⊥ : LieIdeal R L) := hcompl.disjoint.le_bot
    ((LieSubmodule.mem_inf _ _ _).mpr ⟨hcx, x.property⟩)
  exact Subtype.ext ((LieSubmodule.mem_bot _).mp hzero)

end LieIdeal

namespace LieHom

open LieAlgebra

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L']
  [LieAlgebra R L']

/-- A Lie algebra embedded onto an ideal complementary to the centre has zero centre. -/
theorem center_eq_bot_of_range_eq_of_isCompl (f : L' →ₗ⁅R⁆ L) (hf : Function.Injective f)
    (J : LieIdeal R L) (hr : LinearMap.range f.toLinearMap = J.toSubmodule)
    (hc : IsCompl (center R L) J) : center R L' = ⊥ := by
  have hJ (y : L) (hy : y ∈ J) : ∃ a, f a = y := by
    rw [← LieSubmodule.mem_toSubmodule, ← hr] at hy
    exact hy
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  have hfx : f x ∈ J := by
    rw [← LieSubmodule.mem_toSubmodule, ← hr]
    exact LinearMap.mem_range_self _ x
  -- `f x`, read in `J`, is central there: every element of `J` is `f a`, and `⁅a, x⁆ = 0`.
  have hcen : (⟨f x, hfx⟩ : J) ∈ center R J := by
    refine (LieModule.mem_maxTrivSubmodule R J J _).mpr fun y ↦ Subtype.ext ?_
    obtain ⟨a, ha⟩ := hJ y y.property
    simpa [← ha] using congrArg f ((LieModule.mem_maxTrivSubmodule R L' L' x).mp hx a)
  rw [LieIdeal.center_eq_bot_of_isCompl_center J hc, LieSubmodule.mem_bot] at hcen
  exact hf (by simpa using congrArg Subtype.val hcen)

/-- A surjective Lie algebra homomorphism maps the centre into the centre. -/
theorem map_center_le_center (f : L' →ₗ⁅R⁆ L) (hf : Function.Surjective f) :
    (center R L').map f ≤ center R L := by
  intro y hy
  rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective hf] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [LieSubmodule.coe_toSubmodule, SetLike.mem_coe, LieModule.mem_maxTrivSubmodule] at hx
  rw [LieHom.coe_toLinearMap, LieModule.mem_maxTrivSubmodule]
  intro z
  obtain ⟨w, rfl⟩ := hf z
  simpa using congrArg f (hx w)

end LieHom

namespace LieEquiv

open LieAlgebra

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L']
  [LieAlgebra R L']

/-- A Lie algebra isomorphism maps the centre onto the centre. -/
theorem map_center (e : L' ≃ₗ⁅R⁆ L) : (center R L').map (e : L' →ₗ⁅R⁆ L) = center R L := by
  refine le_antisymm (LieHom.map_center_le_center _ e.surjective) fun x hx ↦ ?_
  have hx' := LieHom.map_center_le_center (e.symm : L →ₗ⁅R⁆ L') e.symm.surjective
    (LieIdeal.mem_map hx)
  simpa using LieIdeal.mem_map (f := (e : L' →ₗ⁅R⁆ L)) hx'

/-- A Lie algebra isomorphism maps complementary ideals to complementary ideals. -/
theorem isCompl_map (e : L' ≃ₗ⁅R⁆ L) {I J : LieIdeal R L'} (h : IsCompl I J) :
    IsCompl (I.map (e : L' →ₗ⁅R⁆ L)) (J.map (e : L' →ₗ⁅R⁆ L)) := by
  rw [← LieSubmodule.isCompl_toSubmodule, LieIdeal.coe_map_of_surjective e.surjective,
    LieIdeal.coe_map_of_surjective e.surjective]
  exact Submodule.isCompl_map e.toLinearEquiv (LieSubmodule.isCompl_toSubmodule.mpr h)

/-- **Isomorphic Lie algebras have complementary centre and derived algebra together.** -/
theorem isCompl_center_derivedSeries_iff (e : L' ≃ₗ⁅R⁆ L) :
    IsCompl (center R L') (derivedSeries R L' 1) ↔ IsCompl (center R L) (derivedSeries R L 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [e.map_center, LieIdeal.derivedSeries_map_eq 1 e.surjective] using e.isCompl_map h
  · simpa only [e.symm.map_center, LieIdeal.derivedSeries_map_eq 1 e.symm.surjective] using
      e.symm.isCompl_map h

end LieEquiv

namespace TauCeti

variable {R L M : Type*} {ι κ : Sort*} [Semiring R] [LieRing L] [Module R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]

/-- Brackets of two submodule sums lie in a submodule if all brackets of summands do. -/
theorem lie_mem_of_mem_iSup (A : ι → Submodule R L) (B : κ → Submodule R M)
    (K : Submodule R M)
    (h : ∀ i j, ∀ x ∈ A i, ∀ y ∈ B j, ⁅x, y⁆ ∈ K)
    {x : L} {y : M} (hx : x ∈ ⨆ i, A i) (hy : y ∈ ⨆ j, B j) : ⁅x, y⁆ ∈ K := by
  refine Submodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ K) hx
    (fun i x hx => ?_) (by simp) (fun x z hx hz => by simpa [add_lie] using K.add_mem hx hz)
  exact Submodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ K) hy
    (fun j y hy => h i j x hx y hy) (by simp)
    (fun y z hy hz => by simpa [lie_add] using K.add_mem hy hz)

/-- Brackets between two submodule sums vanish if all brackets of summands vanish. -/
theorem lie_eq_zero_of_mem_iSup (A : ι → Submodule R L) (B : κ → Submodule R M)
    (h : ∀ i j, ∀ x ∈ A i, ∀ y ∈ B j, ⁅x, y⁆ = 0)
    {x : L} {y : M} (hx : x ∈ ⨆ i, A i) (hy : y ∈ ⨆ j, B j) : ⁅x, y⁆ = 0 :=
  (Submodule.mem_bot R).mp (lie_mem_of_mem_iSup A B ⊥
    (fun i j x hx y hy => (Submodule.mem_bot R).mpr (h i j x hx y hy)) hx hy)

end TauCeti

/-- The underlying submodule of a Lie subalgebra image is its linear image. -/
@[simp]
theorem LieSubalgebra.map_toSubmodule {R L L' : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
    (K : LieSubalgebra R L) (f : L →ₗ⁅R⁆ L') :
    (K.map f).toSubmodule = K.toSubmodule.map f.toLinearMap := by
  ext x
  simp only [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_map, Submodule.mem_map,
    LieHom.coe_toLinearMap]

namespace LieEquiv

open LieAlgebra

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- A Lie equivalence preserves membership in the centre. -/
theorem apply_mem_center_iff (e : L ≃ₗ⁅R⁆ L') {x : L} :
    e x ∈ center R L' ↔ x ∈ center R L := by
  rw [← e.map_center, ← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective e.surjective]
  exact (Submodule.mem_map_equiv (e := e.toLinearEquiv) _).trans
    (by rw [LieSubmodule.mem_toSubmodule, ← e.coe_toLinearEquiv, LinearEquiv.symm_apply_apply])

/-- The Lie equivalence between centres induced by a Lie equivalence. -/
def centerCongr (e : L ≃ₗ⁅R⁆ L') : center R L ≃ₗ⁅R⁆ center R L' :=
  e.ofSubalgebras (center R L).toLieSubalgebra (center R L').toLieSubalgebra <|
    LieSubalgebra.map_eq_of_mem e
      (fun _ hx ↦ e.apply_mem_center_iff.mpr hx)
      (fun y hy ↦ e.apply_mem_center_iff.mp (by simpa using hy))

/-- `centerCongr` agrees with `e` on underlying elements. -/
@[simp]
theorem coe_centerCongr (e : L ≃ₗ⁅R⁆ L') (x : center R L) :
    (e.centerCongr x : L') = e x :=
  e.ofSubalgebras_apply (center R L).toLieSubalgebra (center R L').toLieSubalgebra _ x

/-- `centerCongr` commutes with `.symm`. -/
@[simp]
theorem centerCongr_symm (e : L ≃ₗ⁅R⁆ L') :
    e.centerCongr.symm = e.symm.centerCongr :=
  e.ofSubalgebras_symm _

/-- `centerCongr` preserves involutivity. -/
theorem involutive_centerCongr {θ : L ≃ₗ⁅R⁆ L} (hθ : Function.Involutive θ) :
    Function.Involutive θ.centerCongr :=
  fun x ↦ Subtype.ext (hθ x)

end LieEquiv
