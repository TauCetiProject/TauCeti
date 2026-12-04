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
import TauCeti.RepresentationTheory.Simple.Basic

/-!
# Finite fields with enough roots of unity split finite groups

Let `k` be a finite field of characteristic `p` containing a primitive `m`-th root of unity, and
`G` a finite group in which the order of every `p`-regular element divides `m` (for instance
`m = e'`, the `p'`-part of the exponent of `G`). Then every simple `k[G]`-module `M` has
`End_{k[G]}(M) = k` (`TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`): `k` is a
splitting field for `G` in the scalar-Schur form of `TauCeti.finrank_end_eq_one_of_scalarSchur`
(`TauCeti.scalarSchur_of_finite_of_hasEnoughRootsOfUnity`). This is the finite-field descent of
ModularCharactersAndBlocks §2.3.

The proof uses the Galois stability of semisimple representations
(`Representation.nonempty_equiv_coeffTwist_of_isSemisimpleRepresentation`). By Schur's lemma and
Wedderburn's little theorem, `E = End_{k[G]}(M)` is a finite field containing `k`, and `M` is a
representation of `G` over `E`, irreducible since its `E`-subrepresentations are `k[G]`-submodules.
Let `σ` be a `k`-algebra automorphism of `E`. It fixes the `m`-th roots of unity of `E`, which are
the powers of a primitive `m`-th root of unity of `k`, so the `E`-representation `M` is
`σ`-stable: there is an `E`-linear isomorphism `M^σ ≅ M` commuting with `G`. Its composite with
the identity `M → M^σ` is a bijection `ψ : M → M` commuting with `G` and with `k`, so `ψ ∈ E`, and
`ψ (a • v) = σ(a) • ψ v` for `a ∈ E`. As `E` is commutative, also `ψ (a • v) = a • ψ v`; since `ψ`
is injective and `M ≠ 0`, `σ(a) = a`. So `E / k` has only the trivial automorphism, and as an
extension of finite fields it is Galois, so `[E : k] = |Aut(E / k)| = 1`.

## Main results

* `TauCeti.finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity`: every simple `k[G]`-module has
  a one-dimensional endomorphism ring.
* `TauCeti.scalarSchur_of_finite_of_hasEnoughRootsOfUnity`: every simple finite-dimensional
  representation of `G` over `k` has a one-dimensional endomorphism space.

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
  -- `E = End_{k[G]}(M)` is a finite field.
  let E := Module.End k[G] M
  have hsmulE (c : k) (v : M) : algebraMap k E c • v = c • v := by
    simp [E]
  -- `G` acts on `M` by `E`-linear maps.
  let ρ : Representation E G M :=
    { toFun g :=
        { toFun v := MonoidAlgebra.of k G g • v
          map_add' := smul_add _
          map_smul' f v := (f.map_smul _ v).symm }
      map_one' := by
        ext v
        change MonoidAlgebra.of k G 1 • v = v
        rw [map_one, one_smul]
      map_mul' g h := by
        ext v
        change MonoidAlgebra.of k G (g * h) • v =
          MonoidAlgebra.of k G g • MonoidAlgebra.of k G h • v
        rw [map_mul, mul_smul] }
  -- Every `E`-subrepresentation is a `k[G]`-submodule, so `ρ` is irreducible.
  have hmem (W : Subrepresentation ρ) (x : k[G]) {v : M} (hv : v ∈ W.toSubmodule) :
      x • v ∈ W.toSubmodule := by
    induction x using MonoidAlgebra.induction_on with
    | of g => exact W.apply_mem_toSubmodule g hv
    | add x y hx hy => rw [add_smul]; exact add_mem hx hy
    | smul c x hx =>
      rw [smul_assoc, ← hsmulE]
      exact W.toSubmodule.smul_mem _ hx
  have : IsSimpleOrder (Subrepresentation ρ) := by
    refine
      { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ ?_⟩
        eq_bot_or_eq_top W := ?_ }
    · obtain ⟨v, hv⟩ := exists_ne (0 : M)
      have : v ∈ (⊥ : Subrepresentation ρ).toSubmodule := h ▸ (Submodule.mem_top : v ∈ ⊤)
      exact hv ((Submodule.mem_bot E).1 this)
    · let N : Submodule k[G] M :=
        { carrier := W.toSubmodule
          add_mem' := W.toSubmodule.add_mem
          zero_mem' := W.toSubmodule.zero_mem
          smul_mem' x _ hv := hmem W x hv }
      have hN (v : M) : v ∈ N ↔ v ∈ W.toSubmodule := Iff.rfl
      rcases IsSimpleOrder.eq_bot_or_eq_top N with h | h
      · refine Or.inl (Subrepresentation.ext (Submodule.ext fun v ↦ ?_))
        change v ∈ W.toSubmodule ↔ v ∈ (⊥ : Submodule E M)
        rw [← hN, h, Submodule.mem_bot, Submodule.mem_bot]
      · refine Or.inr (Subrepresentation.ext (Submodule.ext fun v ↦ ?_))
        change v ∈ W.toSubmodule ↔ v ∈ (⊤ : Submodule E M)
        rw [← hN, h]
        simp
  -- `E` contains a primitive `m`-th root of unity, and has characteristic `p`.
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
    obtain ⟨e⟩ := Representation.nonempty_equiv_coeffTwist_of_isSemisimpleRepresentation
      (ρ := ρ) (σ := σ.toRingEquiv) p hdvd hσ
    let ι := CoeffTwist.of σ.toRingEquiv M
    -- `ψ = e ∘ ι` is `σ`-semilinear over `E` and commutes with `G`.
    have hE (a : E) (v : M) : e (ι (a • v)) = σ a • e (ι v) := by
      rw [CoeffTwist.of_smul, map_smul]
      rfl
    have hG (g : G) (v : M) :
        e (ι (MonoidAlgebra.of k G g • v)) = MonoidAlgebra.of k G g • e (ι v) :=
      Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g (ι v)
    have hlin (x : k[G]) (v : M) : e (ι (x • v)) = x • e (ι v) := by
      induction x using MonoidAlgebra.induction_on with
      | of g => exact hG g v
      | add x y hx hy => rw [add_smul, add_smul, map_add, map_add, hx, hy]
      | smul c x hx => rw [smul_assoc, smul_assoc, ← hsmulE, hE, σ.commutes, hx, hsmulE]
    let ψ : E :=
      { toFun v := e (ι v)
        map_add' v w := by rw [map_add, map_add]
        map_smul' := hlin }
    have hψ : Function.Injective ψ := e.toLinearEquiv.injective.comp (CoeffTwist.of _ M).injective
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    have hψv : ψ v ≠ 0 := fun h ↦ hv (hψ (h.trans (map_zero ψ).symm))
    -- As `E` is commutative, `ψ` is also `E`-linear.
    have hcomm : ψ (a • v) = a • ψ v := LinearMap.congr_fun (mul_comm ψ a) v
    exact smul_left_injective E hψv ((hE a v).symm.trans hcomm)
  -- `E / k` is a Galois extension of finite fields with trivial automorphism group.
  have : Module.Finite k E := Module.Finite.of_finite
  rw [← IsGalois.card_aut_eq_finrank]
  exact Nat.card_eq_one_iff_unique.2
    ⟨⟨fun σ τ ↦ AlgEquiv.ext fun a ↦ (haut σ a).trans (haut τ a).symm⟩, ⟨1⟩⟩

open CategoryTheory in
/-- **Finite fields with enough roots of unity are splitting fields.** Let `k` be a finite field
of characteristic `p` containing a primitive `m`-th root of unity, and `G` a finite group in which
the order of every `p`-regular element divides `m`. Then every simple finite-dimensional
representation of `G` over `k` has a one-dimensional endomorphism space. -/
theorem scalarSchur_of_finite_of_hasEnoughRootsOfUnity (p : ℕ) [Fact p.Prime] [CharP k p]
    [HasEnoughRootsOfUnity k m] (hdvd : ∀ g : G, p.Coprime (orderOf g) → orderOf g ∣ m)
    (V : FDRep k G) [Simple V] : Module.finrank k (V ⟶ V) = 1 := by
  have : IsSimpleModule k[G] (Representation.asModule V.ρ) :=
    (Representation.irreducible_iff_isSimpleModule_asModule V.ρ).1
      ((FDRep.simple_iff_isIrreducible V).1 inferInstance)
  rw [FDRep.finrank_end_eq_finrank_moduleEnd]
  exact finrank_end_eq_one_of_finite_of_hasEnoughRootsOfUnity p hdvd

end TauCeti
