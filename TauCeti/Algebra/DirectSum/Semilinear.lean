/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.CongrAlgebra

/-!
# Semilinear operations on graded algebras

A degree-preserving family over a homomorphism of scalar rings induces
a ring homomorphism on direct sums. A degreewise intertwining identity
then gives a commuting square on the total algebras.
-/

public noncomputable section

open scoped DirectSum

namespace DirectSum

variable {ι R S : Type*} [AddMonoid ι] [DecidableEq ι]
  [CommSemiring R] [CommSemiring S] {φ : R →+* S}
  {A B : ι → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
  [∀ i, Module R (A i)] [∀ i, Module S (B i)] [GSemiring A] [GSemiring B]
  (f : ∀ i, A i →ₛₗ[φ] B i)
  (ho : f 0 (GradedMonoid.GOne.one (A := A)) = GradedMonoid.GOne.one (A := B))
  (hm : ∀ i j (x : A i) (y : A j),
    f (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (f i x) (f j y))

/-- Extend a semilinear, unital, multiplicative family to the direct sums. -/
@[expose] def mapSemilinearRingHom : (⨁ i, A i) →+* ⨁ i, B i :=
  toSemiring (fun i ↦ (of B i).comp (f i).toAddMonoidHom)
    (congrArg (of B 0) ho)
    (fun {i j} x y ↦ (congrArg (of B (i + j)) (hm i j x y)).trans
      (of_mul_of (f i x) (f j y)).symm)

@[simp] theorem mapSemilinearRingHom_of (i : ι) (x : A i) :
    mapSemilinearRingHom f ho hm (of A i x) = of B i (f i x) :=
  toSemiring_of _ _ _ i x

theorem mapSemilinearRingHom_smul (r : R) (x : ⨁ i, A i) :
    mapSemilinearRingHom f ho hm (r • x) = φ r • mapSemilinearRingHom f ho hm x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | of i a => rw [← of_smul, mapSemilinearRingHom_of, mapSemilinearRingHom_of,
                    map_smulₛₗ, of_smul]

theorem mapSemilinearRingHom_algebraMap [GAlgebra R A] [GAlgebra S B] (r : R) :
    mapSemilinearRingHom f ho hm (algebraMap R (⨁ i, A i) r) =
      algebraMap S (⨁ i, B i) (φ r) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    mapSemilinearRingHom_smul, map_one]

variable {C D : ι → Type*} [∀ i, AddCommMonoid (C i)] [∀ i, AddCommMonoid (D i)]
  [∀ i, Module R (C i)] [∀ i, Module S (D i)] [GSemiring C] [GSemiring D]
  (g : ∀ i, C i →ₛₗ[φ] D i)
  (go : g 0 (GradedMonoid.GOne.one (A := C)) = GradedMonoid.GOne.one (A := D))
  (gm : ∀ i j (x : C i) (y : C j),
    g (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (g i x) (g j y))
  (e : ∀ i, A i ≃ₗ[R] C i) (d : ∀ i, B i ≃ₗ[S] D i)
  (he : ∀ i j (x : A i) (y : A j),
    e (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (e i x) (e j y))
  (hd : ∀ i j (x : B i) (y : B j),
    d (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (d i x) (d j y))

theorem congrAlgEquiv_mapSemilinearRingHom (h : ∀ i (x : A i), d i (f i x) = g i (e i x))
    (x : ⨁ i, A i) :
    congrAlgEquiv d hd (mapSemilinearRingHom f ho hm x) =
      mapSemilinearRingHom g go gm (congrAlgEquiv e he x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of i a => simp only [mapSemilinearRingHom_of, congrAlgEquiv_of, h]

end DirectSum
