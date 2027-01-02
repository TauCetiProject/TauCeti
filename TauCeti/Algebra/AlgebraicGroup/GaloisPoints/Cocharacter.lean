/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Central.Point
import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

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
* The action of `TauCeti.GaloisPoints k H L` on the cocharacters of `G_L` by conjugation.
* `TauCeti.GaloisPoints.mapCocharacterQuotient`: the map on conjugacy classes of cocharacters
  induced by a homomorphism of groups over `k`.
* The action of `Gal(L/k)` on the conjugacy classes of cocharacters of `G_L`.

## Main results

* `TauCeti.GaloisPoints.quotientMk_eq_quotientMk_iff_of_isCentralPoint`: over a commutative
  ring, a central cocharacter is the only representative of its conjugacy class.
* `TauCeti.GaloisPoints.smul_ofCocharacter`: the Galois action on the values of a cocharacter.
* `TauCeti.GaloisPoints.ofCocharacter_injective`: a cocharacter is determined by its values.
* `TauCeti.GaloisPoints.scalarConjCocharacter_smul`: the Galois action on conjugate cocharacters.
* `TauCeti.GaloisPoints.smul_scalarConjCocharacter_eq_self_iff`: the condition `Ad(g) ∘ σ(ν) = ν`
  in terms of the values of `ν`.
* `TauCeti.GaloisPoints.isCentralPoint_ofCocharacter`: the values of a central cocharacter are
  central.
* `TauCeti.GaloisPoints.isCentralPoint_cocharacter_iff_forall_ofCocharacter`: if `L` is a domain
  with infinitely many units and `L ⊗[k] H` is a torsion-free `L`-module, a cocharacter is central
  exactly when its values are.
-/

public section

open TauCeti.Cocharacter WithConv
open scoped TensorProduct

namespace TauCeti.GaloisPoints

variable {k L H H' : Type*} [CommSemiring k]

section Values

variable [CommSemiring L] [Algebra k L] [Semiring H] [HopfAlgebra k H]
  [Semiring H'] [HopfAlgebra k H']

/-- The homomorphism `Lˣ → G(L)`, `z ↦ ν(z)`, of a cocharacter `ν : 𝔾ₘ → G_L`. -/
noncomputable def ofCocharacter (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    Lˣ →* GaloisPoints k H L :=
  (baseChangeEquiv k L H).symm.toMonoidHom.comp (pointsHom L ν)

/-- The point `ν(z)` is the point of `G_L` that `ν` attaches to `z`, restricted to `O(G)`. -/
theorem ofCocharacter_apply (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (z : Lˣ) :
    ofCocharacter ν z = (baseChangeEquiv k L H).symm (pointsHom L ν z) :=
  (rfl)

/-- The trivial cocharacter has trivial values. -/
@[simp]
theorem ofCocharacter_trivialCocharacter (z : Lˣ) :
    ofCocharacter (trivialCocharacter L (L ⊗[k] H)) z = 1 := by
  rw [ofCocharacter_apply, pointsHom_trivialCocharacter, one_apply, map_one]

/-- The values of the opposite cocharacter are the inverses of those of the cocharacter. -/
@[simp]
theorem ofCocharacter_oppositeCocharacter (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (z : Lˣ) :
    ofCocharacter ν.oppositeCocharacter z = (ofCocharacter ν z)⁻¹ := by
  rw [ofCocharacter_apply, pointsHom_oppositeCocharacter, ← ofCocharacter_apply, map_inv]

/-- The values of a power of a cocharacter are the powers of those of the cocharacter. -/
@[simp]
theorem ofCocharacter_powCocharacter (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (n : ℤ) (z : Lˣ) :
    ofCocharacter (ν.powCocharacter n) z = ofCocharacter ν z ^ n := by
  rw [ofCocharacter_apply, BialgHom.pointsHom_powCocharacter, map_zpow, map_zpow,
    ← ofCocharacter_apply]

/-- If `G` is commutative, the values of a product of cocharacters are the products of their
values. -/
@[simp]
theorem ofCocharacter_convMul [Coalgebra.IsCocomm k H]
    (ν ν' : WithConv (L ⊗[k] H →ₐc[L] LaurentPolynomial L)) (z : Lˣ) :
    ofCocharacter (ν * ν').ofConv z = ofCocharacter ν.ofConv z * ofCocharacter ν'.ofConv z := by
  simp only [ofCocharacter_apply, pointsHom_convMul, map_mul]

/-- **The Galois action on the values of a cocharacter**: `σ(ν(z)) = (σν)(σ z)`. -/
theorem smul_ofCocharacter (σ : L ≃ₐ[k] L) (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (z : Lˣ) :
    σ • ofCocharacter ν z = ofCocharacter (ν.scalarConjCocharacter σ) (σ • z) := by
  have hz : Units.map σ.toAlgHom.toMonoidHom z = σ • z := Units.ext (by simp)
  rw [ofCocharacter_apply, baseChangeEquiv_symm_apply, smul_equiv, ofCocharacter_apply,
    baseChangeEquiv_symm_apply,
    BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom σ ν (fun _ ↦ by simp), hz]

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
  refine fun ν ν' h ↦ BialgHom.eq_of_infinite_setOf_pointsHom_eq (A := L) Function.injective_id <|
    Set.infinite_univ.mono fun z _ ↦ ?_
  rw [Set.mem_ofPred_eq]
  apply (baseChangeEquiv k L H).symm.injective
  rw [← ofCocharacter_apply, ← ofCocharacter_apply, h]

section Conj

variable [CommSemiring L] [Algebra k L] [CommSemiring H] [HopfAlgebra k H]
  [CommSemiring H'] [HopfAlgebra k H']

/-- The group `G(L)` acts on the cocharacters of `G_L` by conjugation. -/
noncomputable instance : SMul (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] LaurentPolynomial L) where
  smul g ν := ν.conjCocharacter (baseChangeEquiv k L H g)

/-- The action of `G(L)` on the cocharacters of `G_L` is conjugation. -/
theorem smul_cocharacter_def (g : GaloisPoints k H L) (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    g • ν = ν.conjCocharacter (baseChangeEquiv k L H g) :=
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
@[simp]
theorem ofCocharacter_smul_self (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) (z : Lˣ) :
    ofCocharacter ν z • ν = ν := by
  rw [smul_cocharacter_def, BialgHom.conjCocharacter_eq_self_iff, ofCocharacter_apply,
    MulEquiv.apply_symm_apply]
  exact pointsHom_mem_levi ..

/-- If `G` is commutative, conjugation fixes every cocharacter. -/
@[simp]
theorem smul_cocharacter_eq_self_of_isCocomm [Coalgebra.IsCocomm k H] (g : GaloisPoints k H L)
    (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) : g • ν = ν := by
  rw [smul_cocharacter_def, BialgHom.conjCocharacter_eq_self_iff, levi_eq_top]
  exact Subgroup.mem_top _

/-- **The Galois action on conjugate cocharacters**: `σ(g • ν) = σ(g) • σν`. -/
theorem scalarConjCocharacter_smul (σ : L ≃ₐ[k] L) (g : GaloisPoints k H L)
    (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    (g • ν).scalarConjCocharacter σ = (σ • g) • ν.scalarConjCocharacter σ := by
  rw [smul_cocharacter_def, baseChangeEquiv_apply, BialgHom.scalarConjCocharacter_conjCocharacter,
    smul_cocharacter_def, baseChangeEquiv_apply, equiv_symm_smul]

/-- The composite of a conjugate `g • ν` with a homomorphism `f` over `k` is the conjugate of
`f ∘ ν` by `f(g)`. -/
theorem smul_cocharacter_comp (φ : H' →ₐc[k] H) (g : GaloisPoints k H L)
    (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    (g • ν).comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ) =
      map L φ g • ν.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ) := by
  rw [smul_cocharacter_def, BialgHom.conjCocharacter_comp, smul_cocharacter_def,
    baseChangeEquiv_map]

/-- The map on conjugacy classes of cocharacters, `[ν] ↦ [f ∘ ν]`, of a homomorphism `f : G → G'`
over `k`, given by its coordinate map `φ`. -/
noncomputable def mapCocharacterQuotient (φ : H' →ₐc[k] H) :
    MulAction.orbitRel.Quotient (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] LaurentPolynomial L) →
      MulAction.orbitRel.Quotient (GaloisPoints k H' L) (L ⊗[k] H' →ₐc[L] LaurentPolynomial L) :=
  MulActionHom.orbitRelQuotientMap (σ := map L φ)
    ⟨fun ν ↦ ν.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ), smul_cocharacter_comp φ⟩

/-- The class of `ν` goes to the class of `f ∘ ν`. -/
@[simp]
theorem mapCocharacterQuotient_mk (φ : H' →ₐc[k] H) (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    mapCocharacterQuotient φ (Quotient.mk _ ν) =
      Quotient.mk _ (ν.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) φ)) :=
  MulActionHom.orbitRelQuotientMap_mk _ ν

variable (k L H) in
/-- The identity of `G` induces the identity on conjugacy classes of cocharacters. -/
@[simp]
theorem mapCocharacterQuotient_id :
    mapCocharacterQuotient (L := L) (BialgHom.id k H) = id := by
  refine funext <| Quotient.ind fun ν ↦ ?_
  rw [mapCocharacterQuotient_mk, TauCeti.Bialgebra.TensorProduct.map_id, BialgHom.comp_id, id_eq]

/-- The map on conjugacy classes of cocharacters respects composition of homomorphisms. -/
@[simp]
theorem mapCocharacterQuotient_comp {H'' : Type*} [CommSemiring H''] [HopfAlgebra k H'']
    (φ : H' →ₐc[k] H) (ψ : H'' →ₐc[k] H')
    (q : MulAction.orbitRel.Quotient (GaloisPoints k H L)
      (L ⊗[k] H →ₐc[L] LaurentPolynomial L)) :
    mapCocharacterQuotient (φ.comp ψ) q =
      mapCocharacterQuotient ψ (mapCocharacterQuotient φ q) := by
  induction q using Quotient.inductionOn with
  | h ν =>
    simp only [mapCocharacterQuotient_mk, TauCeti.Bialgebra.TensorProduct.map_id_comp,
      BialgHom.comp_assoc]

/-- The group `Gal(L/k)` acts on the conjugacy classes of cocharacters of `G_L` by
`σ • [ν] = [σν]`. -/
@[no_expose] noncomputable instance : MulAction (L ≃ₐ[k] L)
    (MulAction.orbitRel.Quotient (GaloisPoints k H L)
      (L ⊗[k] H →ₐc[L] LaurentPolynomial L)) where
  smul σ := MulActionHom.orbitRelQuotientMap (σ := fun g : GaloisPoints k H L ↦ σ • g)
    ⟨fun ν ↦ ν.scalarConjCocharacter σ, scalarConjCocharacter_smul σ⟩
  one_smul := Quotient.ind fun ν ↦ (MulActionHom.orbitRelQuotientMap_mk _ ν).trans <|
    congrArg _ (BialgHom.scalarConjCocharacter_one ν)
  mul_smul σ τ := Quotient.ind fun ν ↦ (MulActionHom.orbitRelQuotientMap_mk _ ν).trans <|
    (congrArg _ (BialgHom.scalarConjCocharacter_mul σ τ ν)).trans <| Eq.symm <|
      (congrArg _ (MulActionHom.orbitRelQuotientMap_mk _ ν)).trans <|
        MulActionHom.orbitRelQuotientMap_mk _ _

/-- The Galois conjugate of the class of `ν` is the class of `σν`. -/
@[simp]
theorem smul_quotientMk_cocharacter (σ : L ≃ₐ[k] L) (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    σ • (Quotient.mk _ ν : MulAction.orbitRel.Quotient (GaloisPoints k H L) _) =
      Quotient.mk _ (ν.scalarConjCocharacter σ) :=
  MulActionHom.orbitRelQuotientMap_mk _ ν

/-- Conjugation fixes the trivial cocharacter. -/
@[simp]
theorem smul_trivialCocharacter (g : GaloisPoints k H L) :
    g • trivialCocharacter L (L ⊗[k] H) = trivialCocharacter L (L ⊗[k] H) := by
  rw [smul_cocharacter_def, BialgHom.conjCocharacter_trivialCocharacter]

/-- The conjugacy class of the trivial cocharacter contains only the trivial cocharacter. -/
@[simp]
theorem quotientMk_eq_quotientMk_trivialCocharacter_iff
    {ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L} :
    (Quotient.mk _ ν : MulAction.orbitRel.Quotient (GaloisPoints k H L) _) =
        Quotient.mk _ (trivialCocharacter L (L ⊗[k] H)) ↔
      ν = trivialCocharacter L (L ⊗[k] H) := by
  rw [TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  simp [smul_eq_iff_eq_inv_smul]

end Conj

/-- **The condition `Ad(g) ∘ σ(ν) = ν` on values**: if `L` is a domain with infinitely many units,
for instance an infinite field, it means that `g σ(ν(z)) = ν(σ z) g` for all `z ∈ Lˣ`. -/
theorem smul_scalarConjCocharacter_eq_self_iff [CommRing L] [IsDomain L] [Infinite Lˣ] [Algebra k L]
    [CommSemiring H] [HopfAlgebra k H] {σ : L ≃ₐ[k] L} {g : GaloisPoints k H L}
    {ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L} :
    g • ν.scalarConjCocharacter σ = ν ↔
      ∀ z : Lˣ, g * σ • ofCocharacter ν z = ofCocharacter ν (σ • z) * g := by
  refine ⟨fun h z ↦ ?_, fun h ↦ ofCocharacter_injective (MonoidHom.ext fun z ↦ ?_)⟩
  · rw [smul_ofCocharacter, ← mul_inv_eq_iff_eq_mul, ← ofCocharacter_smul, h]
  · obtain ⟨z, rfl⟩ := MulAction.surjective σ z
    rw [ofCocharacter_smul, ← smul_ofCocharacter, h, mul_inv_cancel_right]

section Central

variable [CommRing L] [Algebra k L] [CommSemiring H] [HopfAlgebra k H] (g : GaloisPoints k H L)
  {ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L}

/-- Conjugation fixes the central cocharacters. If `G` is commutative, it fixes all of them; see
`TauCeti.GaloisPoints.smul_cocharacter_eq_self_of_isCocomm`. -/
theorem smul_cocharacter_eq_self_of_isCentralPoint
    (hν : HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv ν.toAlgHom)) :
    g • ν = ν := by
  rw [smul_cocharacter_def, BialgHom.conjCocharacter_eq_self_of_isCentralPoint hν]

-- Keep this rewrite explicit because it requires a proof of centrality for the second argument.
/-- A cocharacter is conjugate to a central cocharacter precisely when they are equal. -/
theorem quotientMk_eq_quotientMk_iff_of_isCentralPoint
    {μ : L ⊗[k] H →ₐc[L] LaurentPolynomial L}
    (hν : HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv ν.toAlgHom)) :
    (Quotient.mk _ μ : MulAction.orbitRel.Quotient (GaloisPoints k H L) _) =
        Quotient.mk _ ν ↔ μ = ν := by
  rw [TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  simp [smul_eq_iff_eq_inv_smul, smul_cocharacter_eq_self_of_isCentralPoint _ hν]

/-- A conjugate of a cocharacter is central exactly when the cocharacter is. -/
@[simp]
theorem isCentralPoint_smul_cocharacter_iff :
    HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv (g • ν).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv ν.toAlgHom) := by
  rw [smul_cocharacter_def]
  exact BialgHom.isCentralPoint_conjCocharacter_iff ..

/-- The values of a central cocharacter are central. -/
theorem isCentralPoint_ofCocharacter
    (hν : HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv ν.toAlgHom)) (z : Lˣ) :
    HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H)
      (baseChangeEquiv k L H (ofCocharacter ν z)) := by
  rw [ofCocharacter_apply, MulEquiv.apply_symm_apply]
  exact hν.pointsHom z

/-- **A cocharacter is central exactly when its values are central**, if `L` is a domain with
infinitely many units and the coordinate algebra `L ⊗[k] H` of `G_L` is a torsion-free `L`-module,
for instance if `L` is an infinite field. -/
theorem isCentralPoint_cocharacter_iff_forall_ofCocharacter [NoZeroDivisors L] [Infinite Lˣ]
    [Module.IsTorsionFree L (L ⊗[k] H)] :
    HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (toConv ν.toAlgHom) ↔
      ∀ z : Lˣ, HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H)
        (baseChangeEquiv k L H (ofCocharacter ν z)) := by
  simp only [ofCocharacter_apply, MulEquiv.apply_symm_apply]
  exact BialgHom.isCentralPoint_iff_forall_isCentralPoint_pointsHom Function.injective_id

end Central

end TauCeti.GaloisPoints
