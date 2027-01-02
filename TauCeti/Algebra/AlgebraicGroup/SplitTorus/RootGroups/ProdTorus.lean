/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.ProdTorus
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Product
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Torus

/-!
# Root groups of a product with a split torus

Let `G k`, for `k` in a finite type, be affine groups over a ring `R`, each with a split maximal
torus `T k`, a root datum `P k` on its character lattice and a system of root groups. The root
groups of the factors `G k`, embedded in the product `(∏ k, G k) × 𝔾ₘᵐ` with a split torus, are a
system of root groups for the split maximal torus `TauCeti.SplitMaximalTorus.prodTorus` and the
product of the orthogonal sum of the `P k` with the root datum of a torus
(`RootPairing.prodTorus`).

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.prodTorus`: the root groups of `(∏ k, G k) × 𝔾ₘᵐ`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.prodTorus_rootHom` and
  `TauCeti.SplitMaximalTorus.RootGroups.prodTorus_rootPoints`: the root group of a root of a factor
  is the root group of this factor, followed by its embedding.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13 (split
  reductive groups).
-/

public section

open CategoryTheory TauCeti.SplitTorus

universe u v w x

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {H : κ → CommHopfAlgCat.{u} R} [∀ k, Algebra.FiniteType R (H k)] {m n : ℕ} {r : κ → ℕ}
  {T : ∀ k, SplitMaximalTorus R (H k) (r k)}
  {ι : κ → Type v} {Y : κ → Type w} [∀ k, AddCommGroup (Y k)]
  {P : ∀ k, RootDatum (ι k) (ULift.{u} (Fin (r k)) →₀ ℤ) (Y k)}
  {Z : Type w} [AddCommGroup Z] {p : (ULift.{u} (Fin m) →₀ ℤ) →ₗ[ℤ] Z →ₗ[ℤ] ℤ} [p.IsPerfPair]
  {ι' Y' : Type*} [AddCommGroup Y'] {Q : RootDatum ι' (ULift.{u} (Fin n) →₀ ℤ) Y'}
  (D : ∀ k, (T k).RootGroups (P k)) (e : ((RootPairing.pi P).prodTorus p).Equiv Q)

/-- The root groups of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
private noncomputable def prodTorusFactorRootGroups :
    ∀ o : Option κ, (prodTorusFactorTorus (m := m) T o).RootGroups (prodTorusFactorRootDatum P p o)
  | none => SplitTorus.rootGroups R m _
  | some k => D k

/-- **The root groups of `(∏ k, G k) × 𝔾ₘᵐ`.** For `k` in a finite type, let `D k` be a system of
root groups of the affine group `G k` for the split maximal torus `T k` and the root datum `P k`.
Let `e` be an isomorphism of a root datum `Q` on the standard lattice with the product of the
orthogonal sum of the `P k` and the root datum of a torus. The root groups of the factors, embedded
in `(∏ k, G k) × 𝔾ₘᵐ`, are a system of root groups for the product torus and `Q`. -/
noncomputable def RootGroups.prodTorus :
    (SplitMaximalTorus.prodTorus T e.weightEquiv.toAddEquiv).RootGroups Q :=
  (prodTorus_weightEquiv_eq_pi T e).symm ▸
    RootGroups.pi (prodTorusFactorRootGroups D) e.prodTorusRootDatumEquiv

/-- The root group of a root of the factor `G k` is the root group of that factor, embedded in the
product. -/
@[simp]
theorem RootGroups.prodTorus_rootHom (k : κ) (i : ι k) :
    (RootGroups.prodTorus D e).rootHom (e.indexEquiv ⟨k, i⟩) =
      CommHopfAlgCat.projectFactor.{u, u} R (prodTorusFactor H m) (some k) ≫ (D k).rootHom i := by
  rw [RootGroups.prodTorus, RootGroups.rootHom_eqRec,
    ← RootPairing.Equiv.prodTorusRootDatumEquiv_indexEquiv_mk]
  exact RootGroups.pi_rootHom (prodTorusFactorRootGroups D) e.prodTorusRootDatumEquiv (some k) i

section Points

variable {A : Type x} [CommRing A] [Algebra R A]

/-- On points, the root group of a root of the factor `G k` is the root group of that factor,
embedded in the product. -/
theorem RootGroups.prodTorus_rootPoints (k : κ) (i : ι k) (a : Multiplicative A) :
    (RootGroups.prodTorus D e).rootPoints (e.indexEquiv ⟨k, i⟩) a =
      (CommHopfAlgCat.projectFactor.{u, u} R (prodTorusFactor H m) (some k)).hom.mapDomain
        ((D k).rootPoints i a) := by
  rw [← ofAdd_toAdd a, rootPoints_ofAdd, rootPoints_ofAdd, prodTorus_rootHom]
  exact DFunLike.congr_fun (BialgHom.mapDomain_comp _ _) _

end Points

end TauCeti.SplitMaximalTorus
