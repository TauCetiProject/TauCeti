/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.DolbeaultComplex.Algebra
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

/-!
# Subalgebras of real Dolbeault algebras

Let `X` be a unital real Dolbeault algebra on a bigraded complex algebra `A`. A subalgebra `S` of
`A` stable under the conjugation and under `∂` is stable under `∂bar`, the conjugate of `∂`, and is
a real Dolbeault algebra for the induced pieces `S.grading 𝒜`. Forms with prescribed singularities
along a divisor are of this kind: they are defined inside the algebra of all smooth forms on the
complement. The pieces decompose `S` if it is homogeneous (`Subalgebra.gradedAlgebra`).

For a subalgebra given by generators, both stability conditions need only be checked on the
generators, if these have pure types: this is the graded Leibniz rule.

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

/-- The real Dolbeault algebra on a subalgebra `S` stable under the conjugation and under `∂`. Its
vectors of type `(p, q)` are those of the ambient algebra which lie in `S`. -/
def restrict (S : Subalgebra ℂ A) (hconj : ∀ x ∈ S, X.conj.toEquiv x ∈ S)
    (hdel : ∀ x ∈ S, X.del x ∈ S) : DolbeaultAlgebra (S.grading 𝒜) where
  conj := X.restrictConj hconj
  conj_mem hx := by
    rw [Subalgebra.mem_grading_iff] at hx ⊢
    exact X.coe_restrictConj hconj _ ▸ X.conj_mem hx
  del := X.del.restrict (p := Subalgebra.toSubmodule S) (q := Subalgebra.toSubmodule S) hdel
  delBar := X.delBar.restrict (p := Subalgebra.toSubmodule S) (q := Subalgebra.toSubmodule S)
    fun _ ↦ X.delBar_mem_of_stable hconj hdel
  del_mem hx := (S.mem_grading_iff 𝒜).2 (X.del_mem ((S.mem_grading_iff 𝒜).1 hx))
  delBar_mem hx := (S.mem_grading_iff 𝒜).2 (X.delBar_mem ((S.mem_grading_iff 𝒜).1 hx))
  del_del x := Subtype.ext (X.del_del x)
  delBar_delBar x := Subtype.ext (X.delBar_delBar x)
  del_delBar_add_delBar_del x := Subtype.ext (X.del_delBar_add_delBar_del x)
  conj_del x := Subtype.ext <| (X.coe_restrictConj hconj _).trans <|
    (X.conj_del x).trans (congrArg X.delBar (X.coe_restrictConj hconj x).symm)
  conj_mul x y := Subtype.ext <| by simp [coe_restrictConj, X.conj_mul]
  del_mul hx y := Subtype.ext (X.del_mul ((S.mem_grading_iff 𝒜).1 hx) y)
  mul_comm_of_mem hx hy := Subtype.ext <|
    X.mul_comm_of_mem ((S.mem_grading_iff 𝒜).1 hx) ((S.mem_grading_iff 𝒜).1 hy)

variable (hconj : ∀ x ∈ S, X.conj.toEquiv x ∈ S) (hdel : ∀ x ∈ S, X.del x ∈ S)

/-- The conjugation of a stable subalgebra is the ambient one. -/
@[simp]
theorem coe_restrict_conj (x : S) :
    ((X.restrict S hconj hdel).conj.toEquiv x : A) = X.conj.toEquiv x :=
  X.coe_restrictConj hconj x

/-- The operator `∂` of a stable subalgebra is the ambient one. -/
@[simp]
theorem coe_restrict_del (x : S) : ((X.restrict S hconj hdel).del x : A) = X.del x :=
  (rfl)

/-- The operator `∂bar` of a stable subalgebra is the ambient one. -/
@[simp]
theorem coe_restrict_delBar (x : S) : ((X.restrict S hconj hdel).delBar x : A) = X.delBar x :=
  (rfl)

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
  toLinearMap := f.toLinearMap.restrict (p := Subalgebra.toSubmodule S)
    (q := Subalgebra.toSubmodule T) hf
  map_mem' hx := (T.mem_grading_iff ℬ).2 (f.map_mem ((S.mem_grading_iff 𝒜).1 hx))
  map_conj' x := Subtype.ext <| (congrArg f (X.coe_restrict_conj hconj hdel x)).trans <|
    (f.map_conj x).trans (Y.coe_restrict_conj hconj' hdel' ⟨f x, hf x x.property⟩).symm
  map_del' x := Subtype.ext (f.map_del x)
  map_delBar' x := Subtype.ext (f.map_delBar x)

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

/-- The subalgebra generated by a set of vectors of pure type is stable under `∂` if `∂` maps the
generators into it. -/
theorem del_mem_adjoin [SetLike.GradedOne 𝒜] (hG : ∀ x ∈ G, SetLike.IsHomogeneousElem 𝒜 x)
    (hdel : ∀ x ∈ G, X.del x ∈ Algebra.adjoin ℂ G) {x : A} (hx : x ∈ Algebra.adjoin ℂ G) :
    X.del x ∈ Algebra.adjoin ℂ G := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx c
  | mem x hx =>
    induction hx using Submonoid.closure_induction_left with
    | one => rw [X.del_one]; exact zero_mem _
    | mul_left x hx y hy ih =>
      obtain ⟨⟨r, s⟩, hrs⟩ := hG x hx
      have hy' : y ∈ Algebra.adjoin ℂ G :=
        Submonoid.closure_le (S := (Algebra.adjoin ℂ G).toSubmonoid).2 Algebra.subset_adjoin hy
      rw [X.del_mul hrs, Units.smul_def]
      exact add_mem (mul_mem (hdel x hx) hy')
        (zsmul_mem (mul_mem (Algebra.subset_adjoin hx) ih) _)

end Adjoin

end TauCeti.Hodge.DolbeaultAlgebra
