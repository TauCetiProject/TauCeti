/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.CoeffTwist
public import Mathlib.RepresentationTheory.FDRep
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.LittleWedderburn
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Finite fields with enough roots of unity split finite groups

Let `k` be a finite field of characteristic `p` containing a primitive `m`-th root of unity, and
`G` a finite group in which the order of every `p`-regular element divides `m` (for instance
`m = e'`, the `p'`-part of the exponent of `G`). Then every simple `k[G]`-module `M` has
`End_{k[G]}(M) = k` (`TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`): `k` is a
splitting field for `G` in the scalar-Schur form of `TauCeti.finrank_end_eq_one_of_scalarSchur`
(`TauCeti.scalarSchur_of_finite_of_hasEnoughRootsOfUnity`).

The proof uses the Galois stability of semisimple representations
(`Representation.nonempty_equiv_coeffTwist_of_isSemisimpleRepresentation`). By Schur's lemma and
Wedderburn's little theorem, `E = End_{k[G]}(M)` is a finite field containing `k`, and `M` is a
representation of `G` over `E` (`TauCeti.Representation.ofModuleEnd`), irreducible since its
`E`-subrepresentations are `k[G]`-submodules. Let `σ` be a `k`-algebra automorphism of `E`. It
fixes the `m`-th roots of unity of `E`, which are the powers of a primitive `m`-th root of unity of
`k`, so the `E`-representation `M` is `σ`-stable: there is an `E`-linear isomorphism `M^σ ≅ M`
commuting with `G`. Its composite with the identity `M → M^σ` is a bijection `ψ : M → M` commuting
with `G` and with `k`, so `ψ ∈ E`, and `ψ (a • v) = σ(a) • ψ v` for `a ∈ E`. As `E` is
commutative, also `ψ (a • v) = a • ψ v`; since `ψ` is injective and `M ≠ 0`, `σ(a) = a`. So
`E / k` has only the trivial automorphism, and as an extension of finite fields it is Galois, so
`[E : k] = |Aut(E / k)| = 1`.

## Main results

* `TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`: every simple `k[G]`-module has
  a one-dimensional endomorphism ring.
* `TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity_of_injective`: the same
  conclusion for simple modules over a finite group `H` with an injective homomorphism into `G`.
* `TauCeti.scalarSchur_of_finite_of_hasEnoughRootsOfUnity`: every simple finite-dimensional
  representation of `G` over `k` has a one-dimensional endomorphism space, in the form of the
  hypothesis of `TauCeti.finrank_end_eq_one_of_scalarSchur`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Theorem 9.2.7, p. 144 (Brauer's splitting-field theorem) and Theorem 10.2.2, p. 176
  (recognition by Brauer characters).
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

variable {k G M : Type*} [Field k] [Finite k] [Group G] [Finite G] {m : ℕ} [NeZero m]

/-- **Finite fields with enough roots of unity split finite groups.** Let `k` be a finite field of
characteristic `p` containing a primitive `m`-th root of unity, and `G` a finite group in which
the order of every `p`-regular element divides `m`. Then every simple `k[G]`-module has a
one-dimensional ring of `k[G]`-linear endomorphisms. -/
theorem finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity (p : ℕ) [Fact p.Prime] [CharP k p]
    [HasEnoughRootsOfUnity k m] (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]
    [IsSimpleModule k[G] M] :
    Module.finrank k (Module.End k[G] M) = 1 := by
  classical
  have : Module.Finite k M := Module.Finite.trans k[G] M
  have : Finite M := Module.finite_of_finite k
  have : Finite (Module.End k[G] M) :=
    Finite.of_injective (fun f : Module.End k[G] M ↦ (f : M → M)) DFunLike.coe_injective
  have : Nontrivial M := IsSimpleModule.nontrivial k[G] M
  -- `E = End_{k[G]}(M)` is a finite field of characteristic `p` with a primitive `m`-th root of 1.
  let E := Module.End k[G] M
  have hsmulE (c : k) (v : M) : algebraMap k E c • v = c • v := by simp [E]
  have : Module.Finite E M := Module.Finite.of_finite
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  have hζE : IsPrimitiveRoot (algebraMap k E ζ) m := hζ.map_of_injective (algebraMap k E).injective
  have : HasEnoughRootsOfUnity E m := ⟨⟨_, hζE⟩, rootsOfUnity.isCyclic E m⟩
  -- Every `k`-algebra automorphism of `E` is the identity.
  have haut (σ : E ≃ₐ[k] E) (a : E) : σ a = a := by
    have hσ (z : E) (hz : z ^ m = 1) : σ.toRingEquiv z = z := by
      obtain ⟨i, -, rfl⟩ := hζE.eq_pow_of_pow_eq_one hz
      simp
    -- The irreducible `E`-representation `M` is `σ`-stable.
    obtain ⟨e⟩ := Representation.nonempty_equiv_coeffTwist_of_isSemisimpleRepresentation
      (ρ := Representation.ofModuleEnd k G M) (σ := σ.toRingEquiv) p hdvd hσ
    let ι := CoeffTwist.of σ.toRingEquiv M
    -- `ψ = e ∘ ι` is `σ`-semilinear over `E`, and `k[G]`-linear, so `ψ ∈ E`.
    have hE (a : E) (v : M) : e (ι (a • v)) = σ a • e (ι v) := by
      rw [CoeffTwist.of_smul, map_smul, AlgEquiv.coe_toRingEquiv]
    let ψ : E := MonoidAlgebra.equivariantOfLinearOfComm
      { toFun v := e (ι v)
        map_add' v w := by rw [map_add, map_add]
        map_smul' c v := by rw [RingHom.id_apply, ← hsmulE, hE, σ.commutes, hsmulE] }
      fun g v ↦ by
        have := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g (ι v)
        rwa [Representation.coeffTwist_apply_of, Representation.ofModuleEnd_apply,
          Representation.ofModuleEnd_apply] at this
    have hψ (v : M) : ψ v = e (ι v) := MonoidAlgebra.equivariantOfLinearOfComm_apply _ _ v
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    have hψv : ψ v ≠ 0 := by simpa [hψ, ι] using hv
    -- As `E` is commutative, `ψ` is also `E`-linear: `E` acts on `M` by evaluation, so
    -- `ψ (a • v)` and `a • ψ v` are `(ψ * a) v` and `(a * ψ) v`.
    refine smul_left_injective E hψv ?_
    calc σ a • ψ v = ψ (a • v) := by rw [hψ, hψ, hE]
      _ = a • ψ v := LinearMap.congr_fun (mul_comm ψ a) v
  -- `E / k` is a Galois extension of finite fields with trivial automorphism group.
  have : Module.Finite k E := Module.Finite.of_finite
  rw [← IsGalois.card_aut_eq_finrank]
  exact Nat.card_eq_one_iff_unique.2
    ⟨⟨fun σ τ ↦ AlgEquiv.ext fun a ↦ (haut σ a).trans (haut τ a).symm⟩, ⟨1⟩⟩

variable {H : Type*} [Group H] [Finite H]

omit [Finite G] in
/-- **Splitting passes to subgroups.** Let `k` be a finite field of
characteristic `p` containing a primitive `m`-th root of unity, where the
order of every `p`-regular element of the finite group `G` divides `m`. Then
for every subgroup of `G`, in the form of a finite group `H` with an injective
homomorphism `φ : H →* G`, every simple `k[H]`-module has a one-dimensional
endomorphism ring. -/
theorem finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity_of_injective
    (p : ℕ) [Fact p.Prime] [CharP k p] [HasEnoughRootsOfUnity k m]
    (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (φ : H →* G) (hφ : Function.Injective φ)
    [AddCommGroup M] [Module k[H] M] [Module k M] [IsScalarTower k k[H] M]
    [IsSimpleModule k[H] M] :
    Module.finrank k (Module.End k[H] M) = 1 := by
  -- The `p`-regular elements of `H` map to `p`-regular elements of `G` of the
  -- same order, so the divisibility hypothesis descends along `φ`.
  refine finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity (m := m) p fun h hh ↦ ?_
  have e : orderOf (φ h) = orderOf h := orderOf_injective φ hφ h
  exact e ▸ hdvd (φ h) (e ▸ hh)

open CategoryTheory in
/-- **Finite fields with enough roots of unity are splitting fields.** Let `k` be a finite field
of characteristic `p` containing a primitive `m`-th root of unity, and `G` a finite group in which
the order of every `p`-regular element divides `m`. Then every simple finite-dimensional
representation of `G` over `k` has a one-dimensional endomorphism space. -/
theorem scalarSchur_of_finite_of_hasEnoughRootsOfUnity (p : ℕ) [Fact p.Prime] [CharP k p]
    [HasEnoughRootsOfUnity k m] (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m) :
    ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1 := by
  intro V _
  have : IsSimpleModule k[G] (Representation.asModule V.ρ) :=
    (Representation.irreducible_iff_isSimpleModule_asModule V.ρ).1
      ((FDRep.simple_iff_isIrreducible V).1 inferInstance)
  rw [FDRep.finrank_end_eq_finrank_moduleEnd]
  exact finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity p hdvd

end TauCeti
