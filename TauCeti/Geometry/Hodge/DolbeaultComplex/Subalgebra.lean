/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Algebra
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra
import TauCeti.Algebra.Algebra.Subalgebra.LinearMap

/-!
# Subalgebras of real Dolbeault algebras

Let `X` be a unital real Dolbeault algebra on a bigraded complex algebra `A`. A subalgebra `S` of
`A` stable under the conjugation and under `∂` is stable under `∂bar`, the conjugate of `∂`, and is
a real Dolbeault algebra for the induced pieces `S.grading 𝒜`. Forms with prescribed singularities
along a divisor are of this kind: they are defined inside the algebra of all smooth forms on the
complement. The pieces decompose `S` if it is homogeneous (`Subalgebra.gradedAlgebra`).

For a subalgebra given by generators, both stability conditions need only be checked on the
generators, if these and the unit have pure types: this is the graded Leibniz rule.

## Main definitions

* `TauCeti.Hodge.DolbeaultAlgebra.restrict`: the real Dolbeault algebra on a stable subalgebra.
* `TauCeti.Hodge.DolbeaultAlgebra.restrictSubtype`: the inclusion of a stable subalgebra, as a
  morphism of real Dolbeault complexes.
* `TauCeti.Hodge.DolbeaultAlgebra.restrictHom`: the morphism between stable subalgebras induced by
  a morphism of the ambient complexes.

## Main results

* `TauCeti.Hodge.DolbeaultAlgebra.conj_mem_adjoin` and
  `TauCeti.Hodge.DolbeaultAlgebra.del_mem_adjoin`: stability of a generated subalgebra.
-/

public section

namespace TauCeti.Hodge.DolbeaultAlgebra

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A} (X : DolbeaultAlgebra 𝒜)

/-! ### The Dolbeault algebra on a stable subalgebra -/

section Restrict

variable {S : Subalgebra ℂ A}

/-- A subalgebra stable under the conjugation and under `∂` is stable under `∂bar`. -/
theorem delBar_mem_of_stable (hconj : ∀ x ∈ S, X.conj.toEquiv x ∈ S) (hdel : ∀ x ∈ S, X.del x ∈ S)
    {x : A} (hx : x ∈ S) : X.delBar x ∈ S := by
  simpa [X.conj_del] using hconj _ (hdel _ (hconj x hx))

/-- The conjugation of a real Dolbeault algebra, on a stable subalgebra. -/
private def restrictConj (hconj : ∀ x ∈ S, X.conj.toEquiv x ∈ S) : Conjugation S :=
  -- The carrier of `Subalgebra.toSubmodule S` is by definition that of `S`.
  X.conj.restrict (U := Subalgebra.toSubmodule S) hconj

private theorem coe_restrictConj (hconj : ∀ x ∈ S, X.conj.toEquiv x ∈ S) (x : S) :
    ((X.restrictConj hconj).toEquiv x : A) = X.conj.toEquiv x :=
  X.conj.restrict_toEquiv_apply (U := Subalgebra.toSubmodule S) hconj x

/-- The restriction of a linear map to a stable subalgebra. -/
private def restrictMap (f : A →ₗ[ℂ] A) (hf : ∀ x ∈ S, f x ∈ S) : S →ₗ[ℂ] S :=
  f.restrict (p := Subalgebra.toSubmodule S) (q := Subalgebra.toSubmodule S) hf

private theorem coe_restrictMap (f : A →ₗ[ℂ] A) (hf : ∀ x ∈ S, f x ∈ S) (x : S) :
    (restrictMap f hf x : A) = f x :=
  S.coe_linearMapRestrict_apply f hf x

/-- The real Dolbeault algebra on a subalgebra `S` stable under the conjugation and under `∂`. Its
vectors of type `(p, q)` are those of the ambient algebra which lie in `S`. -/
def restrict (S : Subalgebra ℂ A) (hconj : ∀ x ∈ S, X.conj.toEquiv x ∈ S)
    (hdel : ∀ x ∈ S, X.del x ∈ S) : DolbeaultAlgebra (S.grading 𝒜) where
  conj := X.restrictConj hconj
  conj_mem hx := by
    rw [Subalgebra.mem_grading_iff] at hx ⊢
    exact X.coe_restrictConj hconj _ ▸ X.conj_mem hx
  del := restrictMap X.del hdel
  delBar := restrictMap X.delBar fun _ ↦ X.delBar_mem_of_stable hconj hdel
  del_mem hx := by
    rw [Subalgebra.mem_grading_iff] at hx ⊢
    exact coe_restrictMap X.del hdel _ ▸ X.del_mem hx
  delBar_mem hx := by
    rw [Subalgebra.mem_grading_iff] at hx ⊢
    exact coe_restrictMap X.delBar _ _ ▸ X.delBar_mem hx
  del_del x := Subtype.ext <| by simp [coe_restrictMap, X.del_del]
  delBar_delBar x := Subtype.ext <| by simp [coe_restrictMap, X.delBar_delBar]
  del_delBar_add_delBar_del x := Subtype.ext <| by
    simp [coe_restrictMap, X.del_delBar_add_delBar_del]
  conj_del x := Subtype.ext <| by
    simp [coe_restrictConj, coe_restrictMap, X.conj_del]
  conj_mul x y := Subtype.ext <| by simp [coe_restrictConj, X.conj_mul]
  del_mul hx y := Subtype.ext <| by
    rw [Subalgebra.mem_grading_iff] at hx
    simp [coe_restrictMap, X.del_mul hx, Units.smul_def]
  mul_comm_of_mem hx hy := Subtype.ext <| by
    rw [Subalgebra.mem_grading_iff] at hx hy
    simp [X.mul_comm_of_mem hx hy, Units.smul_def]

variable (hconj : ∀ x ∈ S, X.conj.toEquiv x ∈ S) (hdel : ∀ x ∈ S, X.del x ∈ S)

/-- The conjugation of a stable subalgebra is the ambient one. -/
@[simp]
theorem coe_restrict_conj (x : S) :
    ((X.restrict S hconj hdel).conj.toEquiv x : A) = X.conj.toEquiv x :=
  X.coe_restrictConj hconj x

/-- The operator `∂` of a stable subalgebra is the ambient one. -/
@[simp]
theorem coe_restrict_del (x : S) : ((X.restrict S hconj hdel).del x : A) = X.del x :=
  coe_restrictMap X.del hdel x

/-- The operator `∂bar` of a stable subalgebra is the ambient one. -/
@[simp]
theorem coe_restrict_delBar (x : S) : ((X.restrict S hconj hdel).delBar x : A) = X.delBar x :=
  coe_restrictMap X.delBar (fun _ ↦ X.delBar_mem_of_stable hconj hdel) x

/-- The total differential of a stable subalgebra is the ambient one. -/
@[simp]
theorem coe_restrict_d (x : S) : ((X.restrict S hconj hdel).d x : A) = X.d x := by
  simp [DolbeaultComplex.d_apply]

/-- The inclusion of a stable subalgebra, as a morphism of real Dolbeault complexes. -/
def restrictSubtype :
    DolbeaultComplex.Hom (X.restrict S hconj hdel).toDolbeaultComplex X.toDolbeaultComplex where
  toLinearMap := S.val.toLinearMap
  map_mem' hx := (S.mem_grading_iff 𝒜).1 hx
  map_conj' := X.coe_restrict_conj hconj hdel
  map_del' := X.coe_restrict_del hconj hdel
  map_delBar' := X.coe_restrict_delBar hconj hdel

/-- The inclusion of a stable subalgebra is the coercion. -/
@[simp]
theorem restrictSubtype_apply (x : S) : X.restrictSubtype hconj hdel x = x :=
  (rfl)

variable {X} {B : Type*} [Ring B] [Algebra ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  {Y : DolbeaultAlgebra ℬ} {T : Subalgebra ℂ B}
  (hconj' : ∀ y ∈ T, Y.conj.toEquiv y ∈ T) (hdel' : ∀ y ∈ T, Y.del y ∈ T)

/-- The morphism between stable subalgebras induced by a morphism of real Dolbeault complexes which
carries one into the other. -/
def restrictHom (f : DolbeaultComplex.Hom X.toDolbeaultComplex Y.toDolbeaultComplex)
    (hf : ∀ x ∈ S, f x ∈ T) :
    DolbeaultComplex.Hom (X.restrict S hconj hdel).toDolbeaultComplex
      (Y.restrict T hconj' hdel').toDolbeaultComplex where
  -- The restricted map is `f` on underlying elements, by `LinearMap.coe_restrict_apply`. Rewriting
  -- with that lemma is not possible, as it is stated for the coercion out of
  -- `Subalgebra.toSubmodule T` and not out of `T`; the two agree by definition.
  toLinearMap := f.toLinearMap.restrict (p := Subalgebra.toSubmodule S)
    (q := Subalgebra.toSubmodule T) hf
  map_mem' hx := (T.mem_grading_iff ℬ).2 (f.map_mem ((S.mem_grading_iff 𝒜).1 hx))
  map_conj' x := Subtype.ext <| (congrArg f (X.coe_restrict_conj hconj hdel x)).trans <|
    (f.map_conj x).trans (Y.coe_restrict_conj hconj' hdel' ⟨f x, hf x x.property⟩).symm
  map_del' x := Subtype.ext <| (congrArg f (X.coe_restrict_del hconj hdel x)).trans <|
    (f.map_del x).trans (Y.coe_restrict_del hconj' hdel' ⟨f x, hf x x.property⟩).symm
  map_delBar' x := Subtype.ext <| (congrArg f (X.coe_restrict_delBar hconj hdel x)).trans <|
    (f.map_delBar x).trans (Y.coe_restrict_delBar hconj' hdel' ⟨f x, hf x x.property⟩).symm

/-- The morphism induced between stable subalgebras acts as the ambient one. -/
@[simp]
theorem coe_restrictHom_apply
    (f : DolbeaultComplex.Hom X.toDolbeaultComplex Y.toDolbeaultComplex)
    (hf : ∀ x ∈ S, f x ∈ T) (x : S) :
    (restrictHom hconj hdel hconj' hdel' f hf x : B) = f x :=
  (rfl)

end Restrict

/-! ### Stability of generated subalgebras -/

section Adjoin

variable {G : Set A}

/-- The subalgebra generated by a set is stable under the conjugation if the conjugates of the
generators lie in it. -/
theorem conj_mem_adjoin (hG : ∀ x ∈ G, X.conj.toEquiv x ∈ Algebra.adjoin ℂ G) {x : A}
    (hx : x ∈ Algebra.adjoin ℂ G) : X.conj.toEquiv x ∈ Algebra.adjoin ℂ G := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, LinearEquiv.map_smulₛₗ, X.conj_one]
    exact Subalgebra.smul_mem _ (one_mem _) _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [X.conj_mul]; exact mul_mem hx hy

/-- If the unit has type `(0, 0)`, then the subalgebra generated by a set of vectors of pure type is
stable under `∂` as soon as `∂` maps the generators into it. -/
theorem del_mem_adjoin [SetLike.GradedOne 𝒜] (hG : ∀ x ∈ G, SetLike.IsHomogeneousElem 𝒜 x)
    (hdel : ∀ x ∈ G, X.del x ∈ Algebra.adjoin ℂ G) {x : A} (hx : x ∈ Algebra.adjoin ℂ G) :
    X.del x ∈ Algebra.adjoin ℂ G :=
  (Algebra.adjoin ℂ G).apply_mem_of_mem_adjoin_of_isHomogeneousElem (fun _ _ ↦ X.del_mul)
    (X.del_one ▸ zero_mem _) hG Algebra.subset_adjoin hdel hx

end Adjoin

end TauCeti.Hodge.DolbeaultAlgebra
