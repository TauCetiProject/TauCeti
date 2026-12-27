/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.GroupTheory.TwistedConjClasses
import TauCeti.GroupTheory.Divisible.Extension

/-!
# Twisted conjugacy classes of homomorphisms into a divisible group

Let `f` be an endomorphism of a commutative group `X` and let `U` be a commutative group.
Precomposition with `f` is an endomorphism `MonoidHom.compHom' f` of the group `X →* U`, and two
homomorphisms are twisted conjugate for it when their quotient has the form `y / (y ∘ f)`. Such a
quotient is trivial on the subgroup `X ^ f` of points fixed by `f`, so restriction to `X ^ f` is
constant on the classes. If `U` is divisible, this file proves that restriction is an isomorphism
from the group of classes to `X ^ f →* U`.

If `X` is the cocharacter lattice of an unramified torus over a local field, `f` is a Frobenius and
`U = ℂˣ`, then `X →* U` is the group of complex points of the dual torus and `X ^ f →* U` is that of
the relative dual torus.

## Main definitions

* `MonoidHom.compHom'ClassesMulEquiv`: the isomorphism from the twisted conjugacy classes of
  `X →* U` to `X ^ f →* U`.

## Main results

* `MonoidHom.range_commutatorMap_compHom'`: a homomorphism `X →* U` is of the form `y / (y ∘ f)`
  exactly when it is trivial on the fixed points of `f`.
* `MonoidHom.mk_compHom'_eq_mk_iff`: two homomorphisms are twisted conjugate exactly when they agree
  on the fixed points of `f`.

## References

* A. Borel, *Automorphic L-functions*, §6.
-/

public section

open TauCeti

namespace MonoidHom

variable {X U : Type*} [CommGroup X] [CommGroup U] [IsRootableBy U ℕ]

/-- **The Lang map of precomposition.** For an endomorphism `f` of a commutative group `X` and a
divisible group `U`, a homomorphism `X →* U` has the form `y / (y ∘ f)` exactly when it is trivial
on the fixed points of `f`. -/
theorem range_commutatorMap_compHom' (f : X →* X) :
    Set.range (commutatorMap (compHom' f : (X →* U) →* (X →* U))) =
      {χ | ∀ x ∈ fixedSubgroup f, χ x = 1} := by
  ext χ
  have hker : (MonoidHom.id X / f).ker = fixedSubgroup f := by
    ext x
    rw [mem_ker, div_apply, id_apply, div_eq_one, mem_fixedSubgroup, eq_comm]
  have hiff := exists_comp_eq_iff_ker_le_ker_of_isRootableBy (MonoidHom.id X / f) χ
  rw [hker] at hiff
  refine Iff.trans (exists_congr fun y ↦ ?_) hiff
  simp [MonoidHom.ext_iff]

/-- **Twisted conjugacy is detected on the fixed points.** For a divisible group `U`, two
homomorphisms `X →* U` are twisted conjugate for precomposition with `f` exactly when they agree on
the fixed points of `f`. -/
theorem mk_compHom'_eq_mk_iff {f : X →* X} {a b : X →* U} :
    TwistedConjClasses.mk (compHom' f) a = .mk (compHom' f) b ↔
      ∀ x ∈ fixedSubgroup f, a x = b x := by
  simp [TwistedConjClasses.mk_eq_mk_iff_div_mem_range, range_commutatorMap_compHom', div_eq_one]

/-- **Twisted conjugacy classes of homomorphisms into a divisible group.** Restriction to the fixed
points of `f` is an isomorphism from the group of classes of `X →* U` under
`χ ↦ y * χ * (y ∘ f)⁻¹` to the group of homomorphisms from the fixed points of `f` to `U`. -/
noncomputable def compHom'ClassesMulEquiv (f : X →* X) :
    (compHom' f : (X →* U) →* (X →* U)).TwistedConjClasses ≃* (fixedSubgroup f →* U) :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (TwistedConjClasses.lift (domRestrictHom (fixedSubgroup f) U) fun y χ ↦ by
        ext x
        simp [mem_fixedSubgroup.mp x.property]) fun c d ↦ by
      obtain ⟨a, rfl⟩ := TwistedConjClasses.mk_surjective _ c
      obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ d
      simp only [← TwistedConjClasses.mk_mul, TwistedConjClasses.lift_mk, map_mul]) <| by
    refine ⟨fun c d h ↦ ?_, fun χ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := TwistedConjClasses.mk_surjective _ c
      obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ d
      exact mk_compHom'_eq_mk_iff.mpr fun x hx ↦ by simpa using DFunLike.congr_fun h ⟨x, hx⟩
    · obtain ⟨ψ, rfl⟩ := domRestrict_surjective_of_isRootableBy (fixedSubgroup f) χ
      exact ⟨.mk _ ψ, by simp⟩

/-- The isomorphism sends the class of `χ` to the restriction of `χ` to the fixed points. -/
@[simp]
theorem compHom'ClassesMulEquiv_mk (f : X →* X) (χ : X →* U) :
    compHom'ClassesMulEquiv f (.mk _ χ) = χ.domRestrict (fixedSubgroup f) :=
  TwistedConjClasses.lift_mk (domRestrictHom (fixedSubgroup f) U) _ χ

/-- The inverse isomorphism sends the restriction of `χ` to the class of `χ`. -/
@[simp]
theorem compHom'ClassesMulEquiv_symm_domRestrict (f : X →* X) (χ : X →* U) :
    (compHom'ClassesMulEquiv f).symm (χ.domRestrict (fixedSubgroup f)) = .mk _ χ := by
  rw [MulEquiv.symm_apply_eq, compHom'ClassesMulEquiv_mk]

end MonoidHom
