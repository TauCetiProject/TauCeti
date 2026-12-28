/-
Copyright (c) 2026 Fedor K. Popov and Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli
-/
module

public import TauCeti.Algebra.Vertex.Poisson.Equiv

/-!
# Transport of a Poisson vertex algebra through an actual algebra equivalence

The supplied translation is retained, with a proved intertwining identity. Every
mode identity is transported through injectivity; no structural law is assumed.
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
@[expose] def transportedMode (n : ℕ) : A →ₗ[R] A →ₗ[R] A where
  toFun x := e.symm.toLinearMap.comp ((Q.mode n (e x)).comp e.toLinearMap)
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

@[simp] theorem map_transportedMode (n : ℕ) (x y : A) :
    e (transportedMode Q e n x y) = Q.mode n (e x) (e y) := e.apply_symm_apply _

theorem transportedMode_locality (x y : A) :
    ∃ b : ℕ, ∀ n, b ≤ n → transportedMode Q e n x y = 0 := by
  obtain ⟨b, hb⟩ := Q.locality (e x) (e y)
  exact ⟨b, fun n hn => e.injective (by simpa using hb n hn)⟩

/-- An actual algebra equivalence transports all PVA axioms to the supplied translation. -/
@[expose] def transport : TauCeti.PoissonVertexAlgebra R A where
  translation := T
  mode := transportedMode Q e
  locality := transportedMode_locality Q e
  translation_left_zero x y := e.injective (by
    simp only [map_transportedMode, hT, Q.translation_left_zero, map_zero])
  translation_left_succ n x y := e.injective (by
    simp only [map_transportedMode, hT, map_smul, Q.translation_left_succ])
  translation_mode n x y := e.injective (by
    simp only [hT, map_transportedMode, map_add, Q.translation_mode])
  leibniz n x y z := e.injective (by
    simp only [map_transportedMode, map_add, map_mul, Q.leibniz])
  skew n x y := by
    apply e.injective
    rw [map_transportedMode, Q.skew]
    have hm := e.toLinearMap.toAddMonoidHom.map_finsum_of_injective e.injective
      (fun j : ℕ => algebraMap ℚ R ((j.factorial : ℚ)⁻¹) • (-1 : R) ^ (n + j + 1) •
        ((T.toLinearMap ^ j) (transportedMode Q e (n + j) y x)))
    change e (∑ᶠ j : ℕ, _) = _ at hm
    rw [hm]
    apply finsum_congr
    intro j
    change _ = e (algebraMap ℚ R ((j.factorial : ℚ)⁻¹) • (-1 : R) ^ (n + j + 1) •
      ((T.toLinearMap ^ j) (transportedMode Q e (n + j) y x)))
    have hpow : e ((T.toLinearMap ^ j) (transportedMode Q e (n + j) y x)) =
        (Q.translation.toLinearMap ^ j) (e (transportedMode Q e (n + j) y x)) := by
      simpa only [pow_apply_eq_iterate, Derivation.coeFn_coe] using
        Function.Semiconj.iterate_right hT j (transportedMode Q e (n + j) y x)
    rw [map_smul, map_smul, hpow, map_transportedMode]
  jacobi m n x y z := e.injective (by
    simp only [map_sub, map_transportedMode, map_sum, map_smul, Q.jacobi])

/-- The transport equivalence is a genuine PVA homomorphism. -/
@[expose] def transportHom : Hom (transport Q e T hT) Q where
  toAlgHom := e.toAlgHom
  map_translation := hT
  map_mode := map_transportedMode Q e

/-- Transport identifies the pulled-back PVA with the original PVA. -/
@[expose] def transportEquiv : Equiv (transport Q e T hT) Q where
  toAlgEquiv := e
  map_translation := hT
  map_mode := map_transportedMode Q e

/-- The canonical transport homomorphism acts by the given algebra equivalence. -/
@[simp] theorem transportHom_apply (x : A) : transportHom Q e T hT x = e x := rfl

/-- The canonical transport equivalence acts by the given algebra equivalence. -/
@[simp] theorem transportEquiv_apply (x : A) : transportEquiv Q e T hT x = e x := rfl

end
end TauCeti.PoissonVertexAlgebra
