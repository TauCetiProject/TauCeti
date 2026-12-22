/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
public import TauCeti.RepresentationTheory.Tensor.Product

/-!
# Hilbert 90 and inflation for the points of a split torus

Let `X` be a lattice, that is, a finite free `ℤ`-module, with a continuous action of the absolute
Galois group `G_K` of a field `K` for the discrete topology on `X`. The discrete `G_K`-module
`X ⊗ (Kˢ)ˣ` with the diagonal action (`TauCeti.DiagonalTensorProduct`) is the Galois module of the
points of the torus with cocharacter lattice `X`. Let `N` be a closed subgroup of `G_K` that acts
trivially on `X`, for example the subgroup fixing a Galois extension `E/K` that splits the torus.
A basis of `X` identifies `X ⊗ (Kˢ)ˣ` with a finite power of `(Kˢ)ˣ` compatibly with `N`
(`Module.Basis.diagonalTensorProductAddEquiv_smul_of_forall_smul_eq`), so Hilbert 90 for split
tori (`TauCeti.subsingleton_H1_of_addEquiv_pi_unitsCoeff`) applies:

```text
H¹(N, X ⊗ (Kˢ)ˣ) = 0.
```

For `N` normal, inflation `H¹(G_K ⧸ N, (X ⊗ (Kˢ)ˣ)^N) → H¹(G_K, X ⊗ (Kˢ)ˣ)` is then bijective,
and inflation on `H²` is injective. The coefficients of these results are the invariants
`(X ⊗ (Kˢ)ˣ)^N`, not the points of the torus.

For an embedding `σ : L →ₐ[K] Kˢ` of a field such that `Gal(Kˢ/σ(L))` acts trivially on `X`, the
`Gal(Kˢ/σ(L))`-invariants of `X ⊗ (Kˢ)ˣ` are `X ⊗ Lˣ` as abelian groups
(`TauCeti.tensorEmbeddedUnitsEquivInvariants`). For `L = E` and `N = G_E` these are the points
`S(E) = X ⊗ Eˣ`. The statement that `H¹(Gal(E/K), S(E)) → H¹(K, S)` is an isomorphism follows from
the inflation result after two further identifications: of `G_K ⧸ G_E` with `Gal(E/K)`, and of
the invariants with `S(E)` compatibly with the actions of these groups. For `L/K` normal the
isomorphism `X ⊗ Lˣ ≃+ (X ⊗ (Kˢ)ˣ)^{Gal(Kˢ/σ(L))}` is equivariant: `g ∈ G_K` acts on `X ⊗ Lˣ` by
`g` on `X` and by its restriction to `L` on `Lˣ`, and on the invariants through the quotient
`G_K ⧸ Gal(Kˢ/σ(L))` (`TauCeti.tensorEmbeddedUnitsEquivInvariants_map_restrictNormalHom`). The
action on `X ⊗ Lˣ` is given through `g`, not through a bundled `Gal(L/K)`-module.

## Main definitions

* `TauCeti.tensorEmbeddedUnitsEquivInvariants`: `X ⊗ Lˣ ≃+ (X ⊗ (Kˢ)ˣ)^{Gal(Kˢ/σ(L))}`.

## Main results

* `TauCeti.coe_tensorEmbeddedUnitsEquivInvariants_tmul`: the isomorphism
  `X ⊗ Lˣ ≃+ (X ⊗ (Kˢ)ˣ)^{Gal(Kˢ/σ(L))}` sends `x ⊗ b` to `x ⊗ σ(b)`.
* `TauCeti.tensorEmbeddedUnitsEquivInvariants_map_restrictNormalHom`: for `L/K` normal, this
  isomorphism turns the action of `g ∈ G_K` on `X ⊗ Lˣ` into the action of its class in
  `G_K ⧸ Gal(Kˢ/σ(L))`, with the form in `X ⊗ (Kˢ)ˣ`
  `TauCeti.coe_tensorEmbeddedUnitsEquivInvariants_map_restrictNormalHom`.
* `TauCeti.subsingleton_H1_diagonalTensorProduct_unitsCoeff`: `H¹(N, X ⊗ (Kˢ)ˣ) = 0`.
* `TauCeti.explicitInfl1_bijective_diagonalTensorProduct_unitsCoeff`: inflation
  `H¹(G_K ⧸ N, (X ⊗ (Kˢ)ˣ)^N) → H¹(G_K, X ⊗ (Kˢ)ˣ)` is bijective.
* `TauCeti.explicitInfl2_injective_diagonalTensorProduct_unitsCoeff`: inflation
  `H²(G_K ⧸ N, (X ⊗ (Kˢ)ˣ)^N) → H²(G_K, X ⊗ (Kˢ)ˣ)` is injective.

## References

* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986).
* J.-P. Serre, *Galois Cohomology*, Springer (1997), Chapter III, §1.
-/

public section

namespace TauCeti

open ContCohomology TensorProduct

section Invariants

variable {K : Type*} [Field K] {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [DistribMulAction (AbsoluteGaloisGroup K) X]

/-- **The invariants of a split torus are `X ⊗ Lˣ`.** Let `X` be a finite free `ℤ`-module with
an action of `G_K`, and let `σ : L →ₐ[K] Kˢ` be an embedding of a field `L` such that the
subgroup `Gal(Kˢ/σ(L))` acts trivially on `X`. Then `x ⊗ b ↦ x ⊗ σ(b)` is an isomorphism from
`X ⊗[ℤ] Lˣ` onto the `Gal(Kˢ/σ(L))`-invariants of `X ⊗[ℤ] (Kˢ)ˣ` with the diagonal action
(`TauCeti.coe_tensorEmbeddedUnitsEquivInvariants_tmul`). -/
noncomputable def tensorEmbeddedUnitsEquivInvariants {L : Type*} [Field L] [Algebra K L]
    (σ : L →ₐ[K] SeparableClosure K)
    (hX : ∀ g ∈ σ.fieldRange.fixingSubgroup, ∀ x : X, g • x = x) :
    X ⊗[ℤ] Additive Lˣ ≃+ H0 σ.fieldRange.fixingSubgroup
      (DiagonalTensorProduct (AbsoluteGaloisGroup K) X (UnitsCoeff K)) :=
  ((embeddedUnitsEquivInvariants K L σ).toIntLinearEquiv.lTensor X).toAddEquiv.trans
    (DiagonalTensorProduct.tensorFixedPointsAddEquiv
      (S := σ.fieldRange.fixingSubgroup.toSubmonoid) hX)

/-- `TauCeti.tensorEmbeddedUnitsEquivInvariants` sends `x ⊗ b` to `x ⊗ σ(b)`. -/
@[simp]
theorem coe_tensorEmbeddedUnitsEquivInvariants_tmul {L : Type*} [Field L] [Algebra K L]
    (σ : L →ₐ[K] SeparableClosure K)
    (hX : ∀ g ∈ σ.fieldRange.fixingSubgroup, ∀ x : X, g • x = x) (x : X) (b : Additive Lˣ) :
    (tensorEmbeddedUnitsEquivInvariants σ hX (x ⊗ₜ b) :
        DiagonalTensorProduct (AbsoluteGaloisGroup K) X (UnitsCoeff K)) =
      DiagonalTensorProduct.equiv _ X _
        (x ⊗ₜ Additive.ofMul (Units.map σ.toRingHom.toMonoidHom b.toMul)) := by
  rw [← toMul_coe_embeddedUnitsInvariants, ofMul_toMul, ← embeddedUnitsEquivInvariants_apply]
  exact DiagonalTensorProduct.coe_tensorFixedPointsAddEquiv_tmul hX x _

/-- **`TauCeti.tensorEmbeddedUnitsEquivInvariants` is Galois-equivariant**: for `L/K` normal and
`g : G_K`, the action `x ⊗ b ↦ (g • x) ⊗ σ.restrictNormalHom g b` on `X ⊗[ℤ] Lˣ` corresponds to
the diagonal action of `g` on `X ⊗[ℤ] (Kˢ)ˣ`. -/
theorem coe_tensorEmbeddedUnitsEquivInvariants_map_restrictNormalHom {L : Type*} [Field L]
    [Algebra K L] [Normal K L] (σ : L →ₐ[K] SeparableClosure K)
    (hX : ∀ g ∈ σ.fieldRange.fixingSubgroup, ∀ x : X, g • x = x) (g : AbsoluteGaloisGroup K)
    (t : X ⊗[ℤ] Additive Lˣ) :
    (tensorEmbeddedUnitsEquivInvariants σ hX (TensorProduct.map
        (DistribMulAction.toModuleEnd ℤ X g)
        (MonoidHom.toAdditive (Units.map (σ.restrictNormalHom g : L →* L))).toIntLinearMap t) :
        DiagonalTensorProduct (AbsoluteGaloisGroup K) X (UnitsCoeff K)) =
      g • (tensorEmbeddedUnitsEquivInvariants σ hX t :
        DiagonalTensorProduct (AbsoluteGaloisGroup K) X (UnitsCoeff K)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x b =>
    simp only [map_tmul, coe_tensorEmbeddedUnitsEquivInvariants_tmul,
      DiagonalTensorProduct.smul_tmul, DistribMulAction.toModuleEnd_apply,
      AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
      DistribSMul.toLinearMap_apply]
    -- write both images of units of `L` as invariants, so that main's equivariance applies
    rw [← toMul_coe_embeddedUnitsInvariants, ← toMul_coe_embeddedUnitsInvariants, ofMul_toMul,
      ofMul_toMul, coe_embeddedUnitsInvariants_map_restrictNormalHom]
  | add s t hs ht => simp only [map_add, AddSubgroup.coe_add, smul_add, hs, ht]

/-- **The points `X ⊗ Lˣ` and the invariants as modules over `Gal(L/K)`**: for `L/K` normal, the
quotient `G_K ⧸ Gal(Kˢ/σ(L))` acts on the invariants of `X ⊗[ℤ] (Kˢ)ˣ`, and
`TauCeti.tensorEmbeddedUnitsEquivInvariants` turns the action of `g : G_K` on `X ⊗[ℤ] Lˣ`, by `g`
on `X` and by its restriction `σ.restrictNormalHom g ∈ Gal(L/K)` on `Lˣ`, into the action of the
class of `g`. The quotient is `Gal(L/K)` by `TauCeti.quotientFixingSubgroupFieldRangeEquiv`. -/
theorem tensorEmbeddedUnitsEquivInvariants_map_restrictNormalHom {L : Type*} [Field L]
    [Algebra K L] [Normal K L] (σ : L →ₐ[K] SeparableClosure K)
    (hX : ∀ g ∈ σ.fieldRange.fixingSubgroup, ∀ x : X, g • x = x) (g : AbsoluteGaloisGroup K)
    (t : X ⊗[ℤ] Additive Lˣ) :
    tensorEmbeddedUnitsEquivInvariants σ hX (TensorProduct.map
        (DistribMulAction.toModuleEnd ℤ X g)
        (MonoidHom.toAdditive (Units.map (σ.restrictNormalHom g : L →* L))).toIntLinearMap t) =
      (g : AbsoluteGaloisGroup K ⧸ σ.fieldRange.fixingSubgroup) •
        tensorEmbeddedUnitsEquivInvariants σ hX t :=
  Subtype.ext (coe_tensorEmbeddedUnitsEquivInvariants_map_restrictNormalHom σ hX g t)

end Invariants

variable {K : Type*} [Field K] {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [DistribMulAction (AbsoluteGaloisGroup K) X] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul (AbsoluteGaloisGroup K) X] {N : Subgroup (AbsoluteGaloisGroup K)}

/-- **Hilbert 90 for a split torus.** Let `X` be a finite free `ℤ`-module with a continuous
action of `G_K` for the discrete topology on `X`, and let `N` be a closed subgroup of `G_K` that
acts trivially on `X`. Then `H¹(N, X ⊗ (Kˢ)ˣ) = 0`, with `G_K` acting diagonally on the
tensor product. -/
theorem subsingleton_H1_diagonalTensorProduct_unitsCoeff
    (hN : IsClosed (N : Set (AbsoluteGaloisGroup K))) (hX : ∀ n ∈ N, ∀ x : X, n • x = x) :
    Subsingleton (H1 N (DiagonalTensorProduct (AbsoluteGaloisGroup K) X (UnitsCoeff K))) := by
  classical
  exact subsingleton_H1_of_addEquiv_pi_unitsCoeff hN
    (Module.Free.chooseBasis ℤ X).diagonalTensorProductAddEquiv
    fun n hn ↦ (Module.Free.chooseBasis ℤ X).diagonalTensorProductAddEquiv_smul_of_forall_smul_eq
      (hX n hn)

/-- **Inflation is bijective on `H¹` for a split torus.** Let `X` be a finite free `ℤ`-module
with a continuous action of `G_K` for the discrete topology on `X`, and let `N` be a closed normal
subgroup of `G_K` that acts trivially on `X`, and let `M = X ⊗ (Kˢ)ˣ`. Then inflation
`H¹(G_K ⧸ N, M ^ N) → H¹(G_K, M)` is bijective. -/
theorem explicitInfl1_bijective_diagonalTensorProduct_unitsCoeff [N.Normal]
    (hN : IsClosed (N : Set (AbsoluteGaloisGroup K))) (hX : ∀ n ∈ N, ∀ x : X, n • x = x) :
    Function.Bijective (explicitInfl1 (AbsoluteGaloisGroup K)
      (DiagonalTensorProduct (AbsoluteGaloisGroup K) X (UnitsCoeff K)) N) :=
  have := subsingleton_H1_diagonalTensorProduct_unitsCoeff hN hX
  explicitInfl1_bijective_of_subsingleton _ _ N

/-- **Inflation is injective on `H²` for a split torus.** Let `X` be a finite free `ℤ`-module
with a continuous action of `G_K` for the discrete topology on `X`, and let `N` be a closed normal
subgroup of `G_K` that acts trivially on `X`, and let `M = X ⊗ (Kˢ)ˣ`. Then inflation
`H²(G_K ⧸ N, M ^ N) → H²(G_K, M)` is injective. -/
theorem explicitInfl2_injective_diagonalTensorProduct_unitsCoeff [N.Normal]
    (hN : IsClosed (N : Set (AbsoluteGaloisGroup K))) (hX : ∀ n ∈ N, ∀ x : X, n • x = x) :
    Function.Injective (explicitInfl2 (AbsoluteGaloisGroup K)
      (DiagonalTensorProduct (AbsoluteGaloisGroup K) X (UnitsCoeff K)) N) :=
  have := subsingleton_H1_diagonalTensorProduct_unitsCoeff hN hX
  explicitInfl2_injective _ _ N

end TauCeti
