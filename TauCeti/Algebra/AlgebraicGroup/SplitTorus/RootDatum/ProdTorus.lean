/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.Product
public import TauCeti.LinearAlgebra.RootSystem.Empty
public import TauCeti.LinearAlgebra.RootSystem.ProdTorus

/-!
# The root datum of a product with a split torus

Let `P k`, for `k` in a finite type, be root data on standard lattices, and let `𝔾ₘᵐ` be a split
torus. The product of the orthogonal sum of the `P k` with the root datum of the torus
(`RootPairing.prodTorus`) is the orthogonal sum, over `Option κ`, of the family with the root datum
of `𝔾ₘᵐ`, which has no roots, at `none` and `P k` at `some k`. If `P k` is the root datum of a split
group `G k`, then this is the root datum of `(∏ k, G k) × 𝔾ₘᵐ`.

## Main definitions

* `TauCeti.SplitTorus.prodTorusFactorRootDatum`: the family over `Option κ` with the root datum of
  `𝔾ₘᵐ` at `none` and `P k` at `some k`.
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

/-- The index types of the roots of the family `TauCeti.SplitTorus.prodTorusFactorRootDatum`: empty
at `none` and `ι k` at `some k`. -/
abbrev prodTorusFactorIndex (ι : κ → Type v) : Option κ → Type v
  | none => PEmpty
  | some k => ι k

/-- The coweight lattices of the family `TauCeti.SplitTorus.prodTorusFactorRootDatum`: `Z` at `none`
and `Y k` at `some k`. -/
abbrev prodTorusFactorCoweight (Y : κ → Type w) (Z : Type w) : Option κ → Type w
  | none => Z
  | some k => Y k

instance addCommGroupProdTorusFactorCoweight : ∀ o, AddCommGroup (prodTorusFactorCoweight Y Z o)
  | none => inferInstanceAs (AddCommGroup Z)
  | some k => inferInstanceAs (AddCommGroup (Y k))

instance isEmpty_prodTorusFactorIndex_none : IsEmpty (prodTorusFactorIndex ι none) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The family over `Option κ` with the root datum of `𝔾ₘᵐ`, which has no roots and the pairing `p`,
at `none` and the root datum `P k` at `some k`. -/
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

/-- The isomorphism `e` for the family `TauCeti.SplitTorus.prodTorusFactorRootDatum`: a root datum
`Q` isomorphic to the product of the orthogonal sum of the `P k` with the root datum of `𝔾ₘᵐ` is
isomorphic to the orthogonal sum, over `Option κ`, of this family. -/
noncomputable def prodTorusRootDatumEquiv :
    (RootPairing.pi (prodTorusFactorRootDatum P p)).Equiv Q :=
  comp e (piOptionEquivProdTorus (prodTorusFactorRootDatum P p) p)

@[simp]
theorem prodTorusRootDatumEquiv_weightMap_apply
    (x : ∀ o, ULift.{u} (Fin (prodTorusFactorRank m r o)) →₀ ℤ) :
    e.prodTorusRootDatumEquiv.weightMap x = e.weightMap (fun k ↦ x (some k), x none) := by
  simp [prodTorusRootDatumEquiv]

@[simp]
theorem prodTorusRootDatumEquiv_weightEquiv : e.prodTorusRootDatumEquiv.weightEquiv.toAddEquiv =
    e.weightEquiv.toAddEquiv.prodTorusLatticeEquiv :=
  AddEquiv.ext fun x ↦ by simp

@[simp]
theorem prodTorusRootDatumEquiv_indexEquiv_mk (k : κ) (i : ι k) :
    e.prodTorusRootDatumEquiv.indexEquiv ⟨some k, i⟩ = e.indexEquiv ⟨k, i⟩ := by
  rw [prodTorusRootDatumEquiv, toHom_comp, Hom.comp_indexEquiv_apply]
  exact congrArg e.indexEquiv
    (piOptionEquivProdTorus_indexEquiv_mk (prodTorusFactorRootDatum P p) p k i)

@[simp]
theorem prodTorusRootDatumEquiv_coweightMap_apply_some (y : Y') (k : κ) :
    e.prodTorusRootDatumEquiv.coweightMap y (some k) = (e.coweightMap y).1 k := by
  simp [prodTorusRootDatumEquiv]

@[simp]
theorem prodTorusRootDatumEquiv_coweightMap_apply_none (y : Y') :
    e.prodTorusRootDatumEquiv.coweightMap y none = (e.coweightMap y).2 := by
  rw [prodTorusRootDatumEquiv, toHom_comp, Hom.comp_coweightMap_apply,
    piOptionEquivProdTorus_coweightMap_apply_none, LinearEquiv.symm_apply_eq]
  ext
  simp

end RootPairing.Equiv
