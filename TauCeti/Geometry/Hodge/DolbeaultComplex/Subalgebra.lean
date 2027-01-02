/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Algebra
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Restrict
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra
import TauCeti.RingTheory.GradedAlgebra.SignedDerivation.Generators

/-!
# Subalgebras of real Dolbeault algebras

Let `X` be a unital real Dolbeault algebra on a bigraded complex algebra `A`. A subalgebra `S` of
`A` stable under the conjugation and under `∂` is stable under `∂bar`, the conjugate of `∂`, and is
a real Dolbeault algebra for the induced pieces `S.grading 𝒜`. Forms with prescribed singularities
along a divisor are of this kind: they are defined inside the algebra of all smooth forms on the
complement. The complex underlying this algebra is the one on a stable subspace
(`TauCeti.Hodge.DolbeaultComplex.restrict`). The pieces decompose `S` if it is homogeneous
(`Subalgebra.gradedAlgebra`).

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

/-- The real Dolbeault algebra on a subalgebra `S` stable under the conjugation and under `∂`. Its
vectors of type `(p, q)` are those of the ambient algebra which lie in `S`. Its underlying complex
is the restriction of that of `X` to the subspace `S`. -/
def restrict (S : Subalgebra ℂ A) (hconj : ∀ x ∈ S, X.conj.toEquiv x ∈ S)
    (hdel : ∀ x ∈ S, X.del x ∈ S) : DolbeaultAlgebra (S.grading 𝒜) where
  -- The carrier of `Subalgebra.toSubmodule S` is by definition that of `S`.
  __ := X.toDolbeaultComplex.restrict (Subalgebra.toSubmodule S) hconj hdel
  conj_mem hx := (S.mem_grading_iff 𝒜).2 <| Submodule.mem_comap.1 <|
    (X.toDolbeaultComplex.restrict (Subalgebra.toSubmodule S) hconj hdel).conj_mem <|
      Submodule.mem_comap.2 ((S.mem_grading_iff 𝒜).1 hx)
  del_mem hx := (S.mem_grading_iff 𝒜).2 <| Submodule.mem_comap.1 <|
    (X.toDolbeaultComplex.restrict (Subalgebra.toSubmodule S) hconj hdel).del_mem <|
      Submodule.mem_comap.2 ((S.mem_grading_iff 𝒜).1 hx)
  delBar_mem hx := (S.mem_grading_iff 𝒜).2 <| Submodule.mem_comap.1 <|
    (X.toDolbeaultComplex.restrict (Subalgebra.toSubmodule S) hconj hdel).delBar_mem <|
      Submodule.mem_comap.2 ((S.mem_grading_iff 𝒜).1 hx)
  conj_mul x y := Subtype.ext <| by
    have h (z : S) := X.toDolbeaultComplex.coe_restrict_conj (U := Subalgebra.toSubmodule S)
      hconj hdel z
    rw [Subalgebra.coe_mul, h, h, h, Subalgebra.coe_mul, X.conj_mul]
  del_mul {r s x} hx y := Subtype.ext <| by
    have h (z : S) := X.toDolbeaultComplex.coe_restrict_del (U := Subalgebra.toSubmodule S)
      hconj hdel z
    rw [Units.smul_def, Subalgebra.coe_add, AddSubgroupClass.coe_zsmul, Subalgebra.coe_mul,
      Subalgebra.coe_mul, h, h, h, Subalgebra.coe_mul, X.del_mul ((S.mem_grading_iff 𝒜).1 hx),
      Units.smul_def]
  mul_comm_of_mem hx hy := Subtype.ext <| by
    rw [Subalgebra.mem_grading_iff] at hx hy
    simp [X.mul_comm_of_mem hx hy, Units.smul_def]

variable (hconj : ∀ x ∈ S, X.conj.toEquiv x ∈ S) (hdel : ∀ x ∈ S, X.del x ∈ S)

/-- The conjugation of a stable subalgebra is the ambient one. -/
@[simp]
theorem coe_restrict_conj (x : S) :
    ((X.restrict S hconj hdel).conj.toEquiv x : A) = X.conj.toEquiv x :=
  X.toDolbeaultComplex.coe_restrict_conj (U := Subalgebra.toSubmodule S) hconj hdel x

/-- The operator `∂` of a stable subalgebra is the ambient one. -/
@[simp]
theorem coe_restrict_del (x : S) : ((X.restrict S hconj hdel).del x : A) = X.del x :=
  X.toDolbeaultComplex.coe_restrict_del (U := Subalgebra.toSubmodule S) hconj hdel x

/-- The operator `∂bar` of a stable subalgebra is the ambient one. -/
@[simp]
theorem coe_restrict_delBar (x : S) : ((X.restrict S hconj hdel).delBar x : A) = X.delBar x :=
  X.toDolbeaultComplex.coe_restrict_delBar (U := Subalgebra.toSubmodule S) hconj hdel x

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
  __ := DolbeaultComplex.restrictHom (U := Subalgebra.toSubmodule S)
    (V := Subalgebra.toSubmodule T) hconj hdel hconj' hdel' f hf
  map_mem' hx := (T.mem_grading_iff ℬ).2 <| Submodule.mem_comap.1 <|
    (DolbeaultComplex.restrictHom (U := Subalgebra.toSubmodule S) (V := Subalgebra.toSubmodule T)
      hconj hdel hconj' hdel' f hf).map_mem <| Submodule.mem_comap.2 ((S.mem_grading_iff 𝒜).1 hx)

/-- The morphism induced between stable subalgebras acts as the ambient one. -/
@[simp]
theorem coe_restrictHom_apply
    (f : DolbeaultComplex.Hom X.toDolbeaultComplex Y.toDolbeaultComplex)
    (hf : ∀ x ∈ S, f x ∈ T) (x : S) :
    (restrictHom hconj hdel hconj' hdel' f hf x : B) = f x :=
  DolbeaultComplex.coe_restrictHom_apply (U := Subalgebra.toSubmodule S)
    (V := Subalgebra.toSubmodule T) hconj hdel hconj' hdel' f hf x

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
