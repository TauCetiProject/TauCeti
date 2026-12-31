/-
Copyright (c) 2026 Fedor K. Popov and Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli
-/
module

public import TauCeti.Algebra.Vertex.Poisson.Equiv

/-!
# Transport of a Poisson vertex algebra through an actual algebra equivalence

The caller supplies a derivation `T` of `A` together with a proof `hT` that the algebra
equivalence `e` already intertwines `T` with the translation of the target PVA. Transport then
pulls back the modes along `e` and proves every PVA law for `T` and the pulled-back modes; no
structural law is assumed.
-/

/-!
Modified port of VOA/Maintained/Foundations/Commutative/PoissonVertexTransport.lean
in jcguu95/Lean_VOA,
commit 72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1. The source authors are Fedor K. Popov
and Leonardo Rastelli. See their *Vertex Operator Algebras in Lean*, v1.1,
Definition 20.12, printed pages 1040–1041. This contribution was aided by Muse Spark
and Codex; Claude also assisted.
-/
public section

namespace TauCeti.PoissonVertexAlgebra
open scoped BigOperators
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
variable (Q : TauCeti.PoissonVertexAlgebra R B) (e : A ≃ₐ[R] B)
    (T : Derivation R A A) (hT : ∀ x, e (T x) = Q.translation (e x))

/-- Pull back the actual bilinear nonnegative products. -/
def transportedMode (n : ℕ) : A →ₗ[R] A →ₗ[R] A :=
  ((Q.mode n).compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap

/-- The pulled-back mode is the inverse image of the target mode. -/
@[simp] theorem transportedMode_apply (n : ℕ) (x y : A) :
    transportedMode Q e n x y = e.symm (Q.mode n (e x) (e y)) :=
  (rfl)

/-- The algebra equivalence carries each pulled-back mode to the target mode. -/
theorem map_transportedMode (n : ℕ) (x y : A) :
    e (transportedMode Q e n x y) = Q.mode n (e x) (e y) := by
  rw [transportedMode_apply, AlgEquiv.apply_symm_apply]

/-- The pulled-back modes inherit locality from the target PVA. -/
theorem transportedMode_locality (x y : A) :
    ∃ b : ℕ, ∀ n, b ≤ n → transportedMode Q e n x y = 0 := by
  obtain ⟨b, hb⟩ := Q.locality (e x) (e y)
  exact ⟨b, fun n hn => by rw [transportedMode_apply, hb n hn, map_zero]⟩

/-- An algebra equivalence `e` transports all PVA axioms to a supplied derivation `T` of `A`.
The caller must provide `hT`, stating that `e` already intertwines `T` with the translation of
`Q`; transport supplies the modes and proves the PVA laws. -/
def transport : TauCeti.PoissonVertexAlgebra R A where
  translation := T
  mode := transportedMode Q e
  locality := transportedMode_locality Q e
  mode_zero_translation_left x y := e.injective (by
    simp only [map_transportedMode, hT, Q.mode_zero_translation_left, map_zero])
  mode_succ_translation_left n x y := e.injective (by
    simp only [map_transportedMode, hT, map_smul, Q.mode_succ_translation_left])
  translation_mode n x y := e.injective (by
    simp only [hT, map_transportedMode, map_add, Q.translation_mode])
  leibniz n x y z := e.injective (by
    simp only [map_transportedMode, map_add, map_mul, Q.leibniz])
  skew n x y := by
    have hT' : ∀ b, e.symm (Q.translation b) = T (e.symm b) := fun b ↦
      e.injective (by rw [hT, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply])
    rw [transportedMode_apply, ← AlgEquiv.toLinearMap_apply,
      Q.map_skew e.symm.toLinearMap T hT' n (e x) (e y)]
    simp only [AlgEquiv.toLinearMap_apply, transportedMode_apply]
  jacobi m n x y z := e.injective (by
    simp only [map_sub, map_transportedMode, map_sum, map_smul, Q.jacobi])

/-- The translation of the transported PVA is the supplied derivation. -/
@[simp] theorem transport_translation : (transport Q e T hT).translation = T :=
  (rfl)

/-- The modes of the transported PVA are the inverse images of the target modes. -/
@[simp] theorem transport_mode (n : ℕ) (x y : A) :
    (transport Q e T hT).mode n x y = e.symm (Q.mode n (e x) (e y)) :=
  (rfl)

/-- Transport identifies the pulled-back PVA with the original PVA. -/
def transportEquiv : Equiv (transport Q e T hT) Q where
  toAlgEquiv := e
  map_translation := hT
  map_mode := map_transportedMode Q e

/-- The canonical transport equivalence acts by the given algebra equivalence. -/
@[simp] theorem transportEquiv_apply (x : A) : transportEquiv Q e T hT x = e x :=
  (rfl)

end
end TauCeti.PoissonVertexAlgebra
