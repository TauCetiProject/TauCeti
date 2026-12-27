/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.Cocharacter
import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The character of the root lattice with one value on all simple roots

Let `P` be a root pairing over a commutative ring of characteristic zero with a base `b`, and let
`Q = P.rootSpan ℤ` be its root lattice. For a unit `u` of a commutative monoid `A` there is a unique
character `Q → Aˣ` which takes each simple root to `u`; it takes a root `α` to `u ^ ht α`. Written
additively, this is `RootPairing.Base.rootCharacter b u : P.rootSpan ℤ →+ Additive Aˣ`.

Let `P` be a root datum over `ℤ` and `A` a commutative ring. The root lattice `Q` is the character
lattice of the adjoint torus of `P`, so the characters `Q → Aˣ` are the `A`-points of the adjoint
torus of `P`. Let `P` be finite and reduced, and let `ρ^∨` be half the sum of the positive coroots.
Then `⟨α, ρ^∨⟩ = ht α` for each root `α`. So `ρ^∨` is a cocharacter of the adjoint torus, and
`rootCharacter b u` is its value `ρ^∨ (u)`. The cocharacter `ρ^∨` need not lift to the torus with
character lattice `M`, but `2ρ^∨` does, and `rootCharacter b (u ^ 2)` is `x ↦ u ^ ⟨x, 2ρ^∨⟩`, the
image of the point `2ρ^∨ (u)`. At `u = -1` the character is the sign `ρ^∨ (-1)`, which takes `α` to
`(-1) ^ ht α`.

For the adjoint torus of the dual group, apply this to `P.flip` and `b.flip`: its character lattice
is the coroot lattice of `P`, and the cocharacter is half the sum of the positive roots of `P`.

## Main definitions

* `RootPairing.Base.rootCharacter`: the character of the root lattice with value `u` on every
  simple root.

## Main results

* `RootPairing.Base.rootCharacter_root`: its value on a root `α` is `u ^ ht α`.
* `RootPairing.Base.rootCharacter_apply_eq_of_mem_basedAut`: it is invariant under the
  automorphisms of the root datum which preserve the base.
* `RootPairing.Base.rootCharacter_map`: it commutes with homomorphisms of monoids.
* `RootPairing.Base.rootCharacter_sq`: the character attached to `u ^ 2` is `u ^ ⟨·, 2ρ^∨⟩`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, Section VI.12,
  for the sign in the Chevalley involution of the dual group. It is `rootCharacter b.flip (-1)`.
-/

public section

open TauCeti Module

namespace RootPairing.Base

variable {ι R M N A B : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [CommMonoid A] [CommMonoid B] {P : RootPairing ι R M N} (b : P.Base)

/-- **The character of the root lattice with value `u` on every simple root**, written
additively. -/
noncomputable def rootCharacter (u : Aˣ) : P.rootSpan ℤ →+ Additive Aˣ :=
  (b.toWeightBasisInt.constr ℤ fun _ ↦ Additive.ofMul u).toAddMonoidHom

/-- The value of the character on a simple root is `u`. -/
@[simp high]
theorem rootCharacter_simpleRoot (u : Aˣ) {i : ι} (hi : i ∈ b.support) :
    b.rootCharacter u (P.rootSpanMem ℤ i) = Additive.ofMul u := by
  have h : P.rootSpanMem ℤ i = b.toWeightBasisInt ⟨i, hi⟩ :=
    Subtype.ext (b.coe_toWeightBasisInt_apply ⟨i, hi⟩).symm
  rw [h]
  exact b.toWeightBasisInt.constr_basis ℤ _ _

/-- **The value of the character on a root `α` is `u ^ ht α`.** -/
@[simp]
theorem rootCharacter_root (u : Aˣ) (i : ι) :
    b.rootCharacter u (P.rootSpanMem ℤ i) = Additive.ofMul (u ^ b.height i) := by
  have h : b.rootCoefficients i = b.toWeightBasisInt.equivFun (P.rootSpanMem ℤ i) :=
    b.rootCoefficients_eq_iff.2 <| by
      rw [← coe_toWeightBasisInt_equivFun_symm, LinearEquiv.symm_apply_apply]
  rw [rootCharacter, LinearMap.toAddMonoidHom_coe, Basis.constr_apply_fintype, ← h,
    ← Finset.sum_smul, b.sum_rootCoefficients_eq_height i, ofMul_zpow]

/-- The character attached to `1` is trivial. In characteristic two this applies to `u = -1`. -/
@[simp]
theorem rootCharacter_one : b.rootCharacter (1 : Aˣ) = 0 :=
  b.rootSpan_addMonoidHom_ext fun i hi ↦ by
    rw [b.rootCharacter_simpleRoot _ hi, ofMul_one, zero_apply]

/-- The character is multiplicative in the unit `u`. -/
theorem rootCharacter_mul (u v : Aˣ) :
    b.rootCharacter (u * v) = b.rootCharacter u + b.rootCharacter v :=
  b.rootSpan_addMonoidHom_ext fun i hi ↦ by
    simp only [add_apply, b.rootCharacter_simpleRoot _ hi, ofMul_mul]

/-- **The character commutes with homomorphisms of monoids.** -/
theorem rootCharacter_map (φ : A →* B) (u : Aˣ) :
    b.rootCharacter (Units.map φ u) =
      (Units.map φ).toAdditive.comp (b.rootCharacter u) :=
  b.rootSpan_addMonoidHom_ext fun i hi ↦ by
    simp only [AddMonoidHom.comp_apply, b.rootCharacter_simpleRoot _ hi,
      MonoidHom.toAdditive_apply_apply, toMul_ofMul]

/-- **The character is invariant under the automorphisms of the root datum which preserve the
base.** -/
theorem rootCharacter_apply_eq_of_mem_basedAut {g : P.Aut} (hg : g ∈ b.basedAut) (u : Aˣ)
    {x y : P.rootSpan ℤ} (hxy : (y : M) = g.weightMap x) :
    b.rootCharacter u y = b.rootCharacter u x := by
  let G : P.rootSpan ℤ →ₗ[ℤ] P.rootSpan ℤ :=
    (g.weightMap.restrictScalars ℤ).restrict fun _ hz ↦ g.toHom.weightMap_mem_rootSpan hz
  have key : (b.rootCharacter u).comp G.toAddMonoidHom = b.rootCharacter u :=
    b.rootSpan_addMonoidHom_ext fun i hi ↦ by
      have hG : G (P.rootSpanMem ℤ i) = P.rootSpanMem ℤ (g.indexEquiv i) :=
        Subtype.ext (Hom.root_weightMap_apply ..)
      rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hG,
        b.rootCharacter_simpleRoot u hi,
        b.rootCharacter_simpleRoot u (mem_basedAut_iff_forall_mem_support.1 hg i hi)]
  have hy : y = G x := Subtype.ext hxy
  rw [hy]
  exact DFunLike.congr_fun key x

/-- **The character attached to `u ^ 2` is `x ↦ u ^ ⟨x, 2ρ^∨⟩`**, the value at `u` of the sum
`2ρ^∨` of the positive coroots. -/
theorem rootCharacter_sq {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
    (b : P.Base) [Finite ι] [P.IsReduced] (u : Aˣ) (x : P.rootSpan ℤ) :
    b.rootCharacter (u ^ 2) x =
      Additive.ofMul (u ^ P.toLinearMap x (twoWeylVector P.flip b.flip)) := by
  have key : b.rootCharacter (u ^ 2) =
      (P.cocharacterHom (twoWeylVector P.flip b.flip) u).toAdditiveRight.comp
        (P.rootSpan ℤ).subtype.toAddMonoidHom :=
    b.rootSpan_addMonoidHom_ext fun i hi ↦ by
      have : P.flip.IsReduced := P.flip_isReduced
      have h : P.toLinearMap (P.root i) (twoWeylVector P.flip b.flip) = 2 := by
        have h := coroot'_twoWeylVector P.flip b.flip (i := i) (by rwa [flip_support])
        rwa [coroot', flip_coroot, flip_toLinearMap, LinearMap.flip_flip] at h
      rw [b.rootCharacter_simpleRoot _ hi]
      simp [h]
  rw [key]
  simp

end RootPairing.Base
