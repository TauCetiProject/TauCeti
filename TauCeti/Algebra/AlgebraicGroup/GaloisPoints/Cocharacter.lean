/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.Polynomial.Laurent.Detection

/-!
# Cocharacters over an extension and Galois points

Let `G` be an affine group over `k` with coordinate Hopf algebra `H`, and let `L` be a commutative
`k`-algebra. A cocharacter `ν : 𝔾ₘ → G_L` is given by its coordinate map
`L ⊗[k] H →ₐc[L] L[T;T⁻¹]`. This file records how the cocharacters of `G_L` interact with the group
`G(L)` of `TauCeti.GaloisPoints k H L`, which carries the action of `Gal(L/k)`.

* A cocharacter `ν` has values `ν(z) ∈ G(L)` for `z ∈ Lˣ`, and `σ(ν(z)) = (σν)(σ z)` for
  `σ ∈ Gal(L/k)`. If `L` is a domain with infinitely many units, `ν` is determined by its values.
* The group `G(L)` acts on the cocharacters by conjugation, `(g • ν)(z) = g ν(z) g⁻¹`, and
  `σ(g • ν) = σ(g) • σν`.

## Main definitions

* `TauCeti.GaloisPoints.ofCocharacter`: the homomorphism `Lˣ → G(L)` of a cocharacter of `G_L`.
* `TauCeti.GaloisPoints.trivialCocharacter`: the trivial cocharacter of `G_L`.
* The action of `TauCeti.GaloisPoints k H L` on the cocharacters of `G_L` by conjugation.

## Main results

* `TauCeti.GaloisPoints.smul_ofCocharacter`: the Galois action on the values of a cocharacter.
* `TauCeti.GaloisPoints.ofCocharacter_injective`: a cocharacter is determined by its values.
* `TauCeti.GaloisPoints.scalarConjCocharacter_smul`: the Galois action on conjugate cocharacters.
-/

public section

open TauCeti.Cocharacter WithConv
open scoped TensorProduct

namespace TauCeti.GaloisPoints

variable {k L H H' : Type*} [CommSemiring k]

section Values

variable [CommSemiring L] [Algebra k L] [Semiring H] [HopfAlgebra k H]
  [Semiring H'] [HopfAlgebra k H']

variable (k L H) in
/-- The trivial cocharacter of `G_L`. -/
noncomputable abbrev trivialCocharacter : L ⊗[k] H →ₐc[L] LaurentPolynomial L :=
  (Bialgebra.unitBialgHom L (LaurentPolynomial L)).comp (Bialgebra.counitBialgHom L (L ⊗[k] H))

/-- The trivial cocharacter is defined over `k`: it is fixed by `Gal(L/k)`. -/
@[simp]
theorem scalarConjCocharacter_trivialCocharacter (σ : L ≃ₐ[k] L) :
    (trivialCocharacter k L H).scalarConjCocharacter σ = trivialCocharacter k L H := by
  have h₀ (r : k) : AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv
      (LaurentPolynomial.C (algebraMap k L r)) = LaurentPolynomial.C (algebraMap k L r) := by
    rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingEquiv_single]
    simp
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  simp [Algebra.smul_def, h₀]

/-- The image of the trivial cocharacter under a homomorphism `G → G'` over `k` is trivial. -/
@[simp]
theorem trivialCocharacter_comp (φ : H' →ₐc[k] H) :
    (trivialCocharacter k L H).comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ) =
      trivialCocharacter k L H' := by
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  simp

/-- The homomorphism `Lˣ → G(L)`, `z ↦ ν(z)`, of a cocharacter `ν : 𝔾ₘ → G_L`. -/
noncomputable def ofCocharacter (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    Lˣ →* GaloisPoints k H L :=
  ((equiv k H L).toMonoidHom.comp
    (AlgHom.baseChangePointsMulEquiv (k := k)).symm.toMonoidHom).comp (pointsHom L ν)

/-- The point `ν(z)` is the point of `G_L` that `ν` attaches to `z`, restricted to `O(G)`. -/
theorem ofCocharacter_apply (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (z : Lˣ) :
    ofCocharacter ν z =
      equiv k H L ((AlgHom.baseChangePointsMulEquiv (k := k)).symm (pointsHom L ν z)) :=
  (rfl)

/-- The trivial cocharacter has trivial values. -/
@[simp]
theorem ofCocharacter_trivialCocharacter (z : Lˣ) :
    ofCocharacter (trivialCocharacter k L H) z = 1 := by
  rw [ofCocharacter_apply, pointsHom_apply, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom,
    map_one, map_one]

/-- **The Galois action on the values of a cocharacter**: `σ(ν(z)) = (σν)(σ z)`. -/
theorem smul_ofCocharacter (σ : L ≃ₐ[k] L) (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (z : Lˣ) :
    σ • ofCocharacter ν z = ofCocharacter (ν.scalarConjCocharacter σ) (σ • z) := by
  rw [ofCocharacter_apply, smul_equiv, ofCocharacter_apply, AlgEquiv.smul_units_def]
  exact congrArg _ (BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom σ ν (fun _ ↦ rfl) z)

/-- A homomorphism `f : G → G'` over `k` carries the values of `ν` to those of `f ∘ ν`. -/
@[simp]
theorem map_ofCocharacter (φ : H' →ₐc[k] H) (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (z : Lˣ) :
    map L φ (ofCocharacter ν z) =
      ofCocharacter (ν.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ)) z := by
  ext a
  simp [ofCocharacter_apply, pointsHom_apply]

end Values

/-- **A cocharacter is determined by its values** if `L` is a domain with infinitely many units, for
instance an infinite field. -/
theorem ofCocharacter_injective [CommRing L] [IsDomain L] [Infinite Lˣ] [Algebra k L] [Semiring H]
    [HopfAlgebra k H] :
    Function.Injective
      (ofCocharacter : (L ⊗[k] H →ₐc[L] LaurentPolynomial L) → Lˣ →* GaloisPoints k H L) := by
  intro ν ν' h
  ext x : 1
  refine RingHom.laurent_eval₂_family_injective (algebraMap L L) Function.injective_id
    (id : Lˣ → Lˣ) (by simpa using Set.infinite_univ) (funext fun z ↦ ?_)
  have hz : pointsHom L ν z = pointsHom L ν' z :=
    (AlgHom.baseChangePointsMulEquiv (k := k)).symm.injective <|
      (equiv k H L).injective <| DFunLike.congr_fun h z
  simpa [pointsHom_apply, BialgHom.mapDomain_apply, laurentEval_eq_eval₂] using
    DFunLike.congr_fun (congrArg WithConv.ofConv hz) x

section Conj

variable [CommSemiring L] [Algebra k L] [CommSemiring H] [HopfAlgebra k H]
  [CommSemiring H'] [HopfAlgebra k H']

/-- The group `G(L)` acts on the cocharacters of `G_L` by conjugation. -/
noncomputable instance : SMul (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] LaurentPolynomial L) where
  smul g ν := ν.conjCocharacter (AlgHom.baseChangePointsMulEquiv ((equiv k H L).symm g))

/-- The action of `G(L)` on the cocharacters of `G_L` is conjugation. -/
theorem smul_cocharacter_def (g : GaloisPoints k H L) (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    g • ν = ν.conjCocharacter (AlgHom.baseChangePointsMulEquiv ((equiv k H L).symm g)) :=
  (rfl)

noncomputable instance :
    MulAction (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] LaurentPolynomial L) where
  one_smul ν := by simp [smul_cocharacter_def]
  mul_smul g h ν := by simp [smul_cocharacter_def]

/-- The values of a conjugate cocharacter: `(g • ν)(z) = g ν(z) g⁻¹`. -/
@[simp]
theorem ofCocharacter_smul (g : GaloisPoints k H L) (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L)
    (z : Lˣ) : ofCocharacter (g • ν) z = g * ofCocharacter ν z * g⁻¹ := by
  rw [ofCocharacter_apply, smul_cocharacter_def, BialgHom.pointsHom_conjCocharacter,
    Algebra.ofId_self, AlgHom.mapValue_id]
  simp [ofCocharacter_apply]

/-- The values of a cocharacter centralize it. -/
theorem ofCocharacter_smul_self (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (z : Lˣ) :
    ofCocharacter ν z • ν = ν := by
  rw [smul_cocharacter_def, BialgHom.conjCocharacter_eq_self_iff, ofCocharacter_apply,
    MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]
  exact pointsHom_mem_levi ..

/-- **The Galois action on conjugate cocharacters**: `σ(g • ν) = σ(g) • σν`. -/
theorem scalarConjCocharacter_smul (σ : L ≃ₐ[k] L) (g : GaloisPoints k H L)
    (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    (g • ν).scalarConjCocharacter σ = (σ • g) • ν.scalarConjCocharacter σ := by
  rw [smul_cocharacter_def, BialgHom.scalarConjCocharacter_conjCocharacter, smul_cocharacter_def,
    equiv_symm_smul]

/-- The composite of a conjugate `g • ν` with a homomorphism `f` over `k` is the conjugate of
`f ∘ ν` by `f(g)`. -/
theorem smul_cocharacter_comp (φ : H' →ₐc[k] H) (g : GaloisPoints k H L)
    (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    (g • ν).comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ) =
      map L φ g • ν.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ) := by
  obtain ⟨g, rfl⟩ := (equiv k H L).surjective g
  rw [smul_cocharacter_def, BialgHom.conjCocharacter_comp, smul_cocharacter_def, map_equiv,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    BialgHom.baseChangePointsMulEquiv_mapDomain]

/-- Conjugation fixes the trivial cocharacter. -/
@[simp]
theorem smul_trivialCocharacter (g : GaloisPoints k H L) :
    g • trivialCocharacter k L H = trivialCocharacter k L H := by
  ext x : 1
  have h := CoalgHomClass.counit_comp_apply (R := L) (HopfAlgebra.pointConjugationBialgEquiv
    (AlgHom.baseChangePointsMulEquiv (K := L) ((equiv k H L).symm g))).toBialgHom x
  rw [← BialgHom.coe_toAlgHom, HopfAlgebra.pointConjugationBialgEquiv_toAlgHom] at h
  simp [smul_cocharacter_def, h]

end Conj

section Central

variable [CommRing L] [Algebra k L] [CommRing H] [HopfAlgebra k H] (g : GaloisPoints k H L)
  {ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L}

/-- Conjugation fixes the central cocharacters. In particular it is trivial if `G` is
commutative. -/
theorem smul_eq_self_of_isCentralPoint
    (hν : HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv ν.toAlgHom)) :
    g • ν = ν := by
  ext x : 1
  rw [smul_cocharacter_def, BialgHom.conjCocharacter_apply]
  exact DFunLike.congr_fun
    (HopfAlgebra.IsCentralPoint.comp_pointConjugationAlgHom_eq_self hν _) x

/-- A conjugate of a cocharacter is central exactly when the cocharacter is. -/
@[simp]
theorem isCentralPoint_smul_iff :
    HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv (g • ν).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv ν.toAlgHom) := by
  rw [← HopfAlgebra.isCentralPoint_mapDomain_bialgEquiv_iff
    (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv ((equiv k H L).symm g))) (toConv ν.toAlgHom),
    BialgHom.mapDomain_apply, HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]
  refine iff_of_eq (congrArg _ (congrArg toConv (AlgHom.ext fun x ↦ ?_)))
  exact BialgHom.conjCocharacter_apply ..

end Central

end TauCeti.GaloisPoints
