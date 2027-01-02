/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Basic

/-!
# Stable subspaces of real Dolbeault complexes

Let `X` be a real Dolbeault complex on a bigraded complex vector space `A`. A complex subspace `U`
of `A` stable under the conjugation and under `∂` is stable under `∂bar`, the conjugate of `∂`, and
is a real Dolbeault complex: a vector of `U` has type `(p, q)` if it has this type in `A`. No
condition on the decomposition of the vectors of `U` into types is needed.

Stable subalgebras of real Dolbeault algebras are treated in
`TauCeti.Geometry.Hodge.DolbeaultComplex.Subalgebra`.

## Main definitions

* `TauCeti.Hodge.DolbeaultComplex.restrict`: the real Dolbeault complex on a stable subspace.
* `TauCeti.Hodge.DolbeaultComplex.restrictSubtype`: the inclusion of a stable subspace, as a
  morphism of real Dolbeault complexes.
* `TauCeti.Hodge.DolbeaultComplex.restrictHom`: the morphism between stable subspaces induced by a
  morphism of the ambient complexes.

## Main results

* `TauCeti.Hodge.DolbeaultComplex.delBar_mem_of_stable` and
  `TauCeti.Hodge.DolbeaultComplex.d_mem_of_stable`: stability under the conjugation and `∂` implies
  stability under `∂bar` and `d`.
-/

public section

namespace TauCeti.Hodge.DolbeaultComplex

variable {A : Type*} [AddCommGroup A] [Module ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  (X : DolbeaultComplex 𝒜)

section Stable

variable {σ : Type*} [SetLike σ A] {S : σ}

/-- A subset stable under the conjugation and under `∂` is stable under `∂bar`. -/
theorem delBar_mem_of_stable (hconj : ∀ x ∈ S, X.conj.toEquiv x ∈ S) (hdel : ∀ x ∈ S, X.del x ∈ S)
    {x : A} (hx : x ∈ S) : X.delBar x ∈ S := by
  simpa [X.conj_del] using hconj _ (hdel _ (hconj x hx))

/-- A subset stable under addition, the conjugation and `∂` is stable under `d = ∂ + ∂bar`. -/
theorem d_mem_of_stable [AddMemClass σ A] (hconj : ∀ x ∈ S, X.conj.toEquiv x ∈ S)
    (hdel : ∀ x ∈ S, X.del x ∈ S) {x : A} (hx : x ∈ S) : X.d x ∈ S := by
  rw [d_apply]
  exact add_mem (hdel x hx) (X.delBar_mem_of_stable hconj hdel hx)

end Stable

variable {U : Submodule ℂ A}

/-- The real Dolbeault complex on a complex subspace `U` stable under the conjugation and under `∂`.
Its vectors of type `(p, q)` are those of the ambient complex which lie in `U`. -/
def restrict (U : Submodule ℂ A) (hconj : ∀ x ∈ U, X.conj.toEquiv x ∈ U)
    (hdel : ∀ x ∈ U, X.del x ∈ U) : DolbeaultComplex fun i ↦ (𝒜 i).comap U.subtype where
  conj := X.conj.restrict hconj
  conj_mem hx := by
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
    exact X.conj.restrict_toEquiv_apply hconj _ ▸ X.conj_mem hx
  del := X.del.restrict hdel
  delBar := X.delBar.restrict fun _ ↦ X.delBar_mem_of_stable hconj hdel
  del_mem hx := by
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
    exact X.del_mem hx
  delBar_mem hx := by
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
    exact X.delBar_mem hx
  del_del x := Subtype.ext <| by simp [X.del_del]
  delBar_delBar x := Subtype.ext <| by simp [X.delBar_delBar]
  del_delBar_add_delBar_del x := Subtype.ext <| by simp [X.del_delBar_add_delBar_del]
  conj_del x := Subtype.ext <| by simp [X.conj_del]

variable (hconj : ∀ x ∈ U, X.conj.toEquiv x ∈ U) (hdel : ∀ x ∈ U, X.del x ∈ U)

/-- The conjugation of a stable subspace is the ambient one. -/
@[simp]
theorem coe_restrict_conj (x : U) :
    ((X.restrict U hconj hdel).conj.toEquiv x : A) = X.conj.toEquiv x :=
  X.conj.restrict_toEquiv_apply hconj x

/-- The operator `∂` of a stable subspace is the ambient one. -/
@[simp]
theorem coe_restrict_del (x : U) : ((X.restrict U hconj hdel).del x : A) = X.del x :=
  LinearMap.coe_restrict_apply hdel x

/-- The operator `∂bar` of a stable subspace is the ambient one. -/
@[simp]
theorem coe_restrict_delBar (x : U) : ((X.restrict U hconj hdel).delBar x : A) = X.delBar x :=
  LinearMap.coe_restrict_apply (fun _ ↦ X.delBar_mem_of_stable hconj hdel) x

/-- The total differential of a stable subspace is the ambient one. -/
@[simp]
theorem coe_restrict_d (x : U) : ((X.restrict U hconj hdel).d x : A) = X.d x := by
  simp [d_apply]

/-- The inclusion of a stable subspace, as a morphism of real Dolbeault complexes. -/
def restrictSubtype : Hom (X.restrict U hconj hdel) X where
  toLinearMap := U.subtype
  map_mem' hx := Submodule.mem_comap.1 hx
  map_conj' := X.coe_restrict_conj hconj hdel
  map_del' := X.coe_restrict_del hconj hdel
  map_delBar' := X.coe_restrict_delBar hconj hdel

/-- The inclusion of a stable subspace is the coercion. -/
@[simp]
theorem restrictSubtype_apply (x : U) : X.restrictSubtype hconj hdel x = x :=
  (rfl)

variable {X} {B : Type*} [AddCommGroup B] [Module ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  {Y : DolbeaultComplex ℬ} {V : Submodule ℂ B}
  (hconj' : ∀ y ∈ V, Y.conj.toEquiv y ∈ V) (hdel' : ∀ y ∈ V, Y.del y ∈ V)

/-- The morphism between stable subspaces induced by a morphism of real Dolbeault complexes which
carries one into the other. -/
def restrictHom (f : Hom X Y) (hf : ∀ x ∈ U, f x ∈ V) :
    Hom (X.restrict U hconj hdel) (Y.restrict V hconj' hdel') where
  toLinearMap := f.toLinearMap.restrict hf
  map_mem' hx := Submodule.mem_comap.2 (f.map_mem (Submodule.mem_comap.1 hx))
  map_conj' x := Subtype.ext <| by simp
  map_del' x := Subtype.ext <| by simp
  map_delBar' x := Subtype.ext <| by simp

/-- The morphism induced between stable subspaces acts as the ambient one. -/
@[simp]
theorem coe_restrictHom_apply (f : Hom X Y) (hf : ∀ x ∈ U, f x ∈ V) (x : U) :
    (restrictHom hconj hdel hconj' hdel' f hf x : B) = f x :=
  LinearMap.coe_restrict_apply hf x

end TauCeti.Hodge.DolbeaultComplex
