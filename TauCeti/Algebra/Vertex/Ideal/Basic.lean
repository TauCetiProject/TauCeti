/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Hom
public import TauCeti.Algebra.Vertex.Module.Restrict
import TauCeti.Algebra.Vertex.SkewSymmetry

/-!
# Ideals of formal vertex algebras

A (two-sided) ideal of a formal vertex algebra `A` on `V` is a submodule `p` of `V` containing
`a₍ₙ₎ b` for every `n : ℤ` as soon as one of `a`, `b` lies in `p`. It is stable under translation,
since `T a = a₍₋₂₎|0⟩`. Kernels of morphisms, and more generally preimages of ideals, are ideals.

One of the two conditions often suffices. By locality, it is always enough that `x₍ₙ₎ b ∈ p` for
`x ∈ p`. By skew symmetry, over a `ℚ`-algebra it is also enough that `p` is stable under every mode
of every state and under translation. Translation stability cannot be dropped there: in the
commutative vertex algebra of a differential algebra, the submodules stable under every mode are the
ring ideals, while the vertex algebra ideals are the differential ideals.

## Main definitions

* `TauCeti.FormalVertexAxioms.IsIdeal`: the predicate that a submodule is an ideal.

## Main results

* `TauCeti.FormalVertexAxioms.IsIdeal.translation_mem`: ideals are stable under translation.
* `TauCeti.FormalVertexAxioms.IsIdeal.comap`, `TauCeti.FormalVertexAxioms.Hom.isIdeal_ker`:
  preimages of ideals and kernels of morphisms are ideals.
* `TauCeti.FormalVertexAxioms.isIdeal_iff_ncoeff_mem_right`: `p` is an ideal if and only if
  `x₍ₙ₎ b ∈ p` for all `x ∈ p`.
* `TauCeti.FormalVertexAxioms.isIdeal_iff_ncoeff_mem_left_and_translation_mem`: over a
  `ℚ`-algebra, `p` is an ideal if and only if it is stable under all modes and translation.

## References

* V. Kac, *Vertex Algebras for Beginners*, 2nd ed.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §1.3 and §3.2.
-/

public section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {A : FormalVertexAxioms R V} {B : FormalVertexAxioms R W} {p : Submodule R V}

/-- A submodule `p` is an ideal of the formal vertex algebra `A` if `a₍ₙ₎ b ∈ p` for every `n : ℤ`
whenever `a ∈ p` or `b ∈ p`. -/
structure IsIdeal (A : FormalVertexAxioms R V) (p : Submodule R V) : Prop where
  /-- An ideal is stable under every mode of every state. -/
  ncoeff_mem_left : ∀ (a : V) (n : ℤ) {x : V}, x ∈ p → ((A.field a)[[n]]) x ∈ p
  /-- Every mode of a state in an ideal maps every state into the ideal. -/
  ncoeff_mem_right : ∀ {x : V}, x ∈ p → ∀ (n : ℤ) (b : V), ((A.field x)[[n]]) b ∈ p

/-- The zero submodule is an ideal. -/
theorem isIdeal_bot (A : FormalVertexAxioms R V) : A.IsIdeal ⊥ where
  ncoeff_mem_left a n x hx := by simp [(Submodule.mem_bot R).1 hx]
  ncoeff_mem_right hx n b := by simp [(Submodule.mem_bot R).1 hx]

/-- The whole state space is an ideal. -/
theorem isIdeal_top (A : FormalVertexAxioms R V) : A.IsIdeal ⊤ where
  ncoeff_mem_left _ _ _ _ := Submodule.mem_top
  ncoeff_mem_right _ _ _ := Submodule.mem_top

namespace IsIdeal

/-- An ideal is stable under the translation operator. -/
theorem translation_mem (hp : A.IsIdeal p) {x : V} (hx : x ∈ p) : A.translation x ∈ p := by
  rw [A.translation_apply]
  exact hp.ncoeff_mem_right hx _ _

/-- An ideal is a stable subspace of the adjoint weak module. -/
theorem isStable_adjointWeakModule [HasUniqueDiv V] (hp : A.IsIdeal p) :
    A.adjointWeakModule.IsStable p :=
  (A.adjointWeakModule.isStable_iff p).2 fun a n _ hx ↦ by
    simpa only [adjointWeakModule_field] using hp.ncoeff_mem_left a n hx

/-- The preimage of an ideal under a morphism is an ideal. -/
theorem comap {q : Submodule R W} (hq : B.IsIdeal q) (f : A.Hom B) :
    A.IsIdeal (q.comap f.toLinearMap) where
  ncoeff_mem_left a n x hx := by
    simp only [Submodule.mem_comap, Hom.coe_toLinearMap, f.map_ncoeff_field_apply] at hx ⊢
    exact hq.ncoeff_mem_left _ _ hx
  ncoeff_mem_right hx n b := by
    simp only [Submodule.mem_comap, Hom.coe_toLinearMap, f.map_ncoeff_field_apply] at hx ⊢
    exact hq.ncoeff_mem_right hx _ _

end IsIdeal

/-- The kernel of a morphism of formal vertex algebras is an ideal. -/
theorem Hom.isIdeal_ker (f : A.Hom B) : A.IsIdeal (LinearMap.ker f.toLinearMap) :=
  B.isIdeal_bot.comap f

/-- A submodule `p` is an ideal as soon as `x₍ₙ₎ b ∈ p` for all `x ∈ p`. The other condition follows
from locality, which expresses `a₍ₙ₎ x` as a finite sum of terms `x₍ₖ₎ c`. -/
theorem isIdeal_iff_ncoeff_mem_right :
    A.IsIdeal p ↔ ∀ x ∈ p, ∀ (n : ℤ) (b : V), ((A.field x)[[n]]) b ∈ p := by
  refine ⟨fun hp x hx ↦ hp.ncoeff_mem_right hx, fun h ↦ ⟨fun a n x hx ↦ ?_, fun hx ↦ h _ hx⟩⟩
  obtain ⟨N, hN⟩ := A.exists_isLocalOfOrder a x
  rw [← sub_add_cancel n N, A.ncoeff_add_apply_eq_sum hN]
  exact p.sum_mem fun ij _ ↦ nsmul_mem (zsmul_mem (h x hx _ _) _) _

/-- Over a `ℚ`-algebra, the ideals are the submodules stable under every mode of every state and
under translation; the other condition follows by skew symmetry. -/
theorem isIdeal_iff_ncoeff_mem_left_and_translation_mem [Algebra ℚ R] :
    A.IsIdeal p ↔ (∀ (a : V) (n : ℤ), ∀ x ∈ p, ((A.field a)[[n]]) x ∈ p) ∧
      ∀ x ∈ p, A.translation x ∈ p := by
  refine ⟨fun hp ↦ ⟨fun a n x ↦ hp.ncoeff_mem_left a n, fun x ↦ hp.translation_mem⟩,
    fun ⟨h, hT⟩ ↦ ⟨fun a n x hx ↦ h a n x hx, fun {x} hx n b ↦ ?_⟩⟩
  let : Module ℚ V := Module.compHom V (algebraMap ℚ R)
  obtain ⟨K, hK⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero x
  rw [A.ncoeff_field_apply_eq_sum_translation_pow x b n (K := (K - n).toNat)
    fun j hj ↦ hK _ (by omega)]
  refine p.sum_mem fun s _ ↦ ?_
  rw [Units.smul_def]
  -- The rational scalar action is, by definition, the action of its image in `R`.
  exact zsmul_mem (p.smul_mem (algebraMap ℚ R _)
    (Module.End.pow_apply_mem_of_forall_mem s hT _ (h b _ x hx))) _

end TauCeti.FormalVertexAxioms
