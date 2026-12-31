/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.Product
public import TauCeti.LinearAlgebra.RootSystem.Empty
public import TauCeti.LinearAlgebra.RootSystem.ProdTorus
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# The root datum of a product with a split torus

Let `P k`, for `k` in a finite type, be root data on standard lattices, and let `𝔾ₘᵐ` be a split
torus. The product of the orthogonal sum of the `P k` with the root datum of the torus
(`RootPairing.prodTorus`) is the orthogonal sum, over `Option κ`, of the family with the root datum
of `𝔾ₘᵐ`, which has no roots, at `none` and `P k` at `some k`. If `P k` is the root datum of a split
group `G k`, then this is the root datum of `(∏ k, G k) × 𝔾ₘᵐ`.

## Main definitions

* `TauCeti.SplitTorus.prodTorusFactorRootDatum`: the family over `Option κ` of the root data of the
  factors.
* `RootPairing.Equiv.prodTorusRootDatumEquiv`: an isomorphism of the product with a root datum `Q`,
  as an isomorphism of the orthogonal sum of this family with `Q`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXI, §6.
-/

public section

universe u v w

namespace TauCeti.SplitTorus

variable {κ : Type*} {m : ℕ} {r : κ → ℕ} {ι : κ → Type v} {Y : κ → Type w}
  [∀ k, AddCommGroup (Y k)] {Z : Type w} [AddCommGroup Z]

/-- The index types of the roots of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
abbrev prodTorusFactorIndex (ι : κ → Type v) : Option κ → Type v
  | none => PEmpty
  | some k => ι k

/-- The coweight lattices of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
abbrev prodTorusFactorCoweight (Y : κ → Type w) (Z : Type w) : Option κ → Type w
  | none => Z
  | some k => Y k

instance addCommGroupProdTorusFactorCoweight : ∀ o, AddCommGroup (prodTorusFactorCoweight Y Z o)
  | none => inferInstanceAs (AddCommGroup Z)
  | some k => inferInstanceAs (AddCommGroup (Y k))

instance isEmpty_prodTorusFactorIndex_none : IsEmpty (prodTorusFactorIndex ι none) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The root data of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
noncomputable abbrev prodTorusFactorRootDatum
    (P : ∀ k, RootDatum (ι k) (ULift.{u} (Fin (r k)) →₀ ℤ) (Y k))
    (p : (ULift.{u} (Fin m) →₀ ℤ) →ₗ[ℤ] Z →ₗ[ℤ] ℤ) [p.IsPerfPair] :
    ∀ o : Option κ, RootDatum (prodTorusFactorIndex ι o)
      (ULift.{u} (Fin (prodTorusFactorRank m r o)) →₀ ℤ) (prodTorusFactorCoweight Y Z o)
  | none => (RootPairing.ofIsEmpty PEmpty p : RootDatum PEmpty _ Z)
  | some k => P k

end TauCeti.SplitTorus

namespace RootPairing.Equiv

open TauCeti.SplitTorus

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {m n : ℕ} {r : κ → ℕ}
  {ι : κ → Type v} {Y : κ → Type w} [∀ k, AddCommGroup (Y k)]
  {P : ∀ k, RootDatum (ι k) (ULift.{u} (Fin (r k)) →₀ ℤ) (Y k)}
  {Z : Type w} [AddCommGroup Z] {p : (ULift.{u} (Fin m) →₀ ℤ) →ₗ[ℤ] Z →ₗ[ℤ] ℤ} [p.IsPerfPair]
  {ι' Y' : Type*} [AddCommGroup Y'] {Q : RootDatum ι' (ULift.{u} (Fin n) →₀ ℤ) Y'}
  (e : ((RootPairing.pi P).prodTorus p).Equiv Q)

/-- The isomorphism `e` for the family `TauCeti.SplitTorus.prodTorusFactorRootDatum`: the root
datum `Q` of `(∏ k, G k) × 𝔾ₘᵐ` is the orthogonal sum, over `Option κ`, of those of the factors. -/
noncomputable def prodTorusRootDatumEquiv :
    (RootPairing.pi (prodTorusFactorRootDatum P p)).Equiv Q :=
  comp e (piOptionEquivProdTorus (prodTorusFactorRootDatum P p) p)

@[simp]
theorem prodTorusRootDatumEquiv_weightEquiv : e.prodTorusRootDatumEquiv.weightEquiv.toAddEquiv =
    e.weightEquiv.toAddEquiv.prodTorusLatticeEquiv := by
  refine AddEquiv.ext fun x ↦ ?_
  rw [AddEquiv.prodTorusLatticeEquiv_apply, prodTorusRootDatumEquiv, weightEquiv_comp]
  exact congrArg e.weightEquiv ((weightEquiv_apply _ x).trans
    (piOptionEquivProdTorus_weightMap_apply _ _ x))

@[simp]
theorem prodTorusRootDatumEquiv_indexEquiv (k : κ) (i : ι k) :
    e.prodTorusRootDatumEquiv.indexEquiv ⟨some k, i⟩ = e.indexEquiv ⟨k, i⟩ :=
  congrArg e.indexEquiv
    (piOptionEquivProdTorus_indexEquiv_mk (prodTorusFactorRootDatum P p) p k i)

@[simp]
theorem prodTorusRootDatumEquiv_coweightMap_apply_some (y : Y') (k : κ) :
    e.prodTorusRootDatumEquiv.coweightMap y (some k) = (e.coweightMap y).1 k :=
  piOptionEquivProdTorus_coweightMap_apply_some (prodTorusFactorRootDatum P p) p _ k

@[simp]
theorem prodTorusRootDatumEquiv_coweightMap_apply_none (y : Y') :
    e.prodTorusRootDatumEquiv.coweightMap y none = (e.coweightMap y).2 := by
  refine (piOptionEquivProdTorus_coweightMap_apply_none (prodTorusFactorRootDatum P p) p
    (e.coweightMap y)).trans ((LinearEquiv.symm_apply_eq _).2 (LinearMap.ext fun x ↦ ?_))
  exact congr($(ofIsEmpty_toLinearMap (ι := PEmpty) p) x (e.coweightMap y).2).symm

end RootPairing.Equiv
