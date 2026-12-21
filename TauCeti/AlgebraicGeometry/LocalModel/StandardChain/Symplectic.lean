/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Pairing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Antidiagonal.Basic
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
public import TauCeti.RingTheory.Grassmannian.Dual

/-!
# The incidence scheme of a standard self-dual symplectic lattice chain

Let `O` be a commutative ring with an element `π` (in the application, a discrete valuation ring
and a uniformizer), let `e₀, …, e_{2m-1}` be the standard basis of `V = O[1/π]^(2m)`, and let `Q`
be the antidiagonal alternating form `TauCeti.JAntidiag m`, which pairs `e_k` with `e_{2m-1-k}` to
`1` for `k < m` and to `-1` for `k ≥ m`. The standard lattices
`Λ_j = π O e₀ ⊕ ⋯ ⊕ π O e_{j-1} ⊕ O e_j ⊕ ⋯ ⊕ O e_{2m-1}`, `0 ≤ j < 2m`, and their periodic
extension `Λ_{j + 2m} = π Λ_j` satisfy `Λ_j^∨ = Λ_{-j}` for the dual lattice
`Λ^∨ = {v | Q(Λ, v) ⊆ O}`. In the standard basis `π e₀, …, π e_{j-1}, e_j, …` of `Λ_j` and the
basis `π⁻¹` times the standard basis of `Λ_{2m - j}` of `Λ_{-j} = π⁻¹ Λ_{2m - j}`, the perfect
pairing `Λ_j × Λ_{-j} → O` has Gram matrix `Q` itself, for every `j`.

A standard periodic lattice chain is given by a strictly increasing `a : Fin r → Fin (2m)`, as in
`TauCeti.AlgebraicGeometry.standardChainScheme`, and it is self-dual when its set of lattice
indices is stable under `j ↦ -j` in `Fin (2m)`. The *symplectic incidence scheme* of the chain
(`TauCeti.AlgebraicGeometry.standardSymplecticChainScheme`) is the closed subscheme of the
incidence scheme of the chain, of quotient rank `m`, cut out by the annihilator conditions: for all
`i` and `j` with `a j = -a i`, the summands `F_i` and `F_j` are orthogonal for the base change of
`Q`, which in the coordinates above says that the summand of `Λ_{a i}` and the summand of its dual
lattice annihilate each other. It is the pairing scheme
(`TauCeti.AlgebraicGeometry.pairingScheme`) of these conditions, so the morphism forgetting them,
`TauCeti.AlgebraicGeometry.pairingSchemeForget`, is a closed immersion into the incidence scheme of
the chain. When `O` is a discrete valuation ring and the chain is self-dual, this is the local
model of Rapoport and Zink of `GSp_{2m}` for the lattice chain and its minuscule cocharacter. Its
flatness is not treated here.

The summands attached to dual lattices are not merely orthogonal: each is the orthogonal of the
other (`TauCeti.AlgebraicGeometry.standardSymplecticChain_toSubmodule_eq_orthogonal`), because
`Q` is a perfect pairing over every ring (`TauCeti.isPerfPair_toBilin'_JAntidiag`) and the two
summands have the complementary rank `m`. In particular the summand of a self-dual lattice of the
chain, such as `Λ₀`, is Lagrangian: it is its own orthogonal
(`TauCeti.AlgebraicGeometry.standardSymplecticChain_toSubmodule_eq_orthogonal_self`).

## Main definitions

* `TauCeti.AlgebraicGeometry.standardSymplecticChainScheme O π m a`: the incidence scheme of the
  standard symplectic lattice chain `a` with its annihilator conditions.

## Main results

* `TauCeti.AlgebraicGeometry.standardSymplecticChainSchemeHomEquivFinOne`: for the chain of a
  single self-dual lattice, the points are the Lagrangian points of `G(m, A^(2m); A)`.
* `TauCeti.AlgebraicGeometry.standardSymplecticChain_toSubmodule_eq_orthogonal`: the summands
  attached to dual lattices are each other's orthogonals.
* `TauCeti.AlgebraicGeometry.standardSymplecticChain_toSubmodule_eq_orthogonal_self`: the summand
  attached to a self-dual lattice is Lagrangian.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27.
* U. Görtz, *On the flatness of local models for the symplectic group*, Adv. Math. 176 (2003), §2,
  for the standard self-dual lattice chains and the symplectic local models.
* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §2.3.4.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry Matrix Module.Grassmannian TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {r : ℕ} (R : Type u) [CommRing R] (π : R) (m : ℕ)

/-- The incidence scheme of the standard symplectic lattice chain `a`: the families of submodules
`F_i` of the base changes of `R^(2m)`, with finite projective quotients of rank `m`, such that the
`i`th transition of the chain maps `F_{i+1}` into `F_i`, cyclically, and such that `F_i` and `F_j`
are orthogonal for the antidiagonal form `TauCeti.JAntidiag m R` whenever `a j = -a i`, that is,
whenever the lattices `Λ_{a i}` and `Λ_{a j}` of the chain are dual to each other. -/
noncomputable abbrev standardSymplecticChainScheme (a : Fin r → Fin (m + m)) :
    Over (Spec (.of R)) :=
  pairingScheme R (Fin (m + m) → R) (fun _ ↦ m) (finRotate r) id (standardChainTransition R π a)
    (fun p : {p : Fin r × Fin r // a p.2 = -a p.1} ↦ p.val.1) (fun p ↦ p.val.2)
    fun _ ↦ toBilin' (JAntidiag m R)

variable {R π m}

/-- **The summands of dual lattices are each other's orthogonals.** For an affine point of the
symplectic incidence scheme over `A` and lattice indices with `a j = -a i`, the summand `F_j` is
the orthogonal of `F_i` for the base change of the antidiagonal form. -/
theorem standardSymplecticChain_toSubmodule_eq_orthogonal {A : Type u} [CommRing A] [Algebra R A]
    {a : Fin r → Fin (m + m)}
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardSymplecticChainScheme R π m a) {i j : Fin r} (hij : a j = -a i) :
    ((pairingSchemeHomEquiv g).val j).toSubmodule =
      ((toBilin' (JAntidiag m R)).baseChange A).orthogonal
        ((pairingSchemeHomEquiv g).val i).toSubmodule := by
  -- the base change of `R^(2m)` is free of rank `m + m`
  have hrank (p : PrimeSpectrum A) :
      Module.rankAtStalk (R := A) (A ⊗[R] (Fin (m + m) → R)) p = m + m := by
    have := p.nontrivial
    have := (algebraMap R A).domain_nontrivial
    rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Module.finrank_baseChange,
      Module.finrank_fin_fun, Nat.cast_id]
  rw [← toSubmodule_orthogonal hrank,
    (eq_orthogonal_iff hrank _ _ _).mpr ((pairingSchemeHomEquiv g).property.2 ⟨(i, j), hij⟩)]

/-- **The summand of a self-dual lattice is Lagrangian.** For an affine point of the symplectic
incidence scheme over `A` and a lattice index with `a i = -a i`, the summand `F_i` is its own
orthogonal for the base change of the antidiagonal form. -/
theorem standardSymplecticChain_toSubmodule_eq_orthogonal_self {A : Type u} [CommRing A]
    [Algebra R A] {a : Fin r → Fin (m + m)}
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardSymplecticChainScheme R π m a) {i : Fin r} (hi : a i = -a i) :
    ((pairingSchemeHomEquiv g).val i).toSubmodule =
      ((toBilin' (JAntidiag m R)).baseChange A).orthogonal
        ((pairingSchemeHomEquiv g).val i).toSubmodule :=
  standardSymplecticChain_toSubmodule_eq_orthogonal g hi

/-- **A single self-dual lattice gives the Lagrangian points.** For the chain of one self-dual
lattice, `a 0 = -a 0`, the affine points of the symplectic incidence scheme over `A` are the points
of `G(m, A^(2m); A)` that are isotropic for the base change of the antidiagonal form; the
periodicity condition is vacuous because the only transition is multiplication by `π`. -/
noncomputable def standardSymplecticChainSchemeHomEquivFinOne {A : Type u} [CommRing A]
    [Algebra R A] {a : Fin 1 → Fin (m + m)} (ha : a 0 = -a 0) :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
        standardSymplecticChainScheme R π m a) ≃
      {N : G(m, A ⊗[R] (Fin (m + m) → R); A) //
        N.toSubmodule ≤ ((toBilin' (JAntidiag m R)).baseChange A).orthogonal N.toSubmodule} :=
  pairingSchemeHomEquiv.trans <| Equiv.subtypeEquiv (Equiv.funUnique (Fin 1) _) fun N ↦ by
    -- the transition is multiplication by `π`, which preserves every submodule
    have htrans : (N 0).toSubmodule.map ((standardChainTransition R π a 0).baseChange A) ≤
        (N 0).toSubmodule := by
      rw [standardChainTransition_eq_smul_one, LinearMap.baseChange_smul, LinearMap.baseChange_one,
        ← algebraMap_smul A]
      exact (Submodule.map_smul_le_map _ _ _).trans (Submodule.map_id _).le
    -- every pairing condition pairs the unique summand with itself, and there is one
    simp only [Fin.forall_fin_one, Subtype.forall, Prod.forall, Equiv.funUnique_apply,
      Fin.default_eq_zero, finRotate_one, Equiv.refl_apply, id_eq, htrans, true_and]
    exact ⟨fun h y hy x hx ↦ h ha x hx y hy, fun h _ x hx y hy ↦ h hy x hx⟩

end TauCeti.AlgebraicGeometry
