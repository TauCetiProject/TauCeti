/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Base.CorootBasis
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The character of the root lattice with one value on all simple roots

Let `P` be a root datum over `ℤ` with a base `b`, and let `Q = P.rootSpan ℤ` be its root lattice.
For a unit `u` of a commutative ring `A` there is a unique character `Q → Aˣ` which takes each
simple root to `u`; it takes a root `α` to `u ^ ht α`. Written additively, this is
`RootPairing.Base.rootCharacter b u : P.rootSpan ℤ →+ Additive Aˣ`.

The root lattice `Q` is the character lattice of the adjoint torus of `P`, so the characters
`Q → Aˣ` are the `A`-points of the adjoint torus of `P`. Let `P` be finite and reduced, and let
`ρ^∨` be half the sum of the positive coroots. Then `⟨α, ρ^∨⟩ = ht α` for each root `α`. So `ρ^∨`
is a cocharacter of the adjoint torus, and `rootCharacter b u` is its value `ρ^∨ (u)`. The
cocharacter `ρ^∨` need not lift to the torus with character lattice `M`, but `2ρ^∨` does, and
`rootCharacter b (u ^ 2)` is `x ↦ u ^ ⟨x, 2ρ^∨⟩`, the image of the point `2ρ^∨ (u)`. At `u = -1`
the character is the sign `ρ^∨ (-1)`, which takes `α` to `(-1) ^ ht α`.

For the adjoint torus of the dual group, apply this to `P.flip` and `b.flip`: its character lattice
is the coroot lattice of `P`, and the cocharacter is half the sum of the positive roots of `P`.

## Main definitions

* `RootPairing.Base.rootCharacter`: the character of the root lattice with value `u` on every
  simple root.

## Main results

* `RootPairing.Base.rootCharacter_root`: its value on a root `α` is `u ^ ht α`.
* `RootPairing.Base.rootCharacter_apply_eq_of_mem_basedAut`: it is invariant under the
  automorphisms of the root datum which preserve the base.
* `RootPairing.Base.rootCharacter_map`: it commutes with ring homomorphisms.
* `RootPairing.Base.rootCharacter_sq`: the character attached to `u ^ 2` is `u ^ ⟨·, 2ρ^∨⟩`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, Section VI.12,
  for the sign in the Chevalley involution of the dual group. It is `rootCharacter b.flip (-1)`.
-/

public section

open TauCeti Module

namespace RootPairing.Base

variable {ι M N A B : Type*} [AddCommGroup M] [AddCommGroup N] [CommRing A] [CommRing B]
  {P : RootPairing ι ℤ M N} (b : P.Base)

/-- **The character of the root lattice with value `u` on every simple root**, written
additively. -/
noncomputable def rootCharacter (u : Aˣ) : P.rootSpan ℤ →+ Additive Aˣ :=
  ((b.flip.corootSpanBasis).constr ℤ fun _ ↦ Additive.ofMul u :
    P.flip.corootSpan ℤ →ₗ[ℤ] Additive Aˣ).toAddMonoidHom

/-- A character of the root lattice is determined by its values on the simple roots. -/
theorem rootSpan_addMonoidHom_ext {G : Type*} [AddCommGroup G] {f g : P.rootSpan ℤ →+ G}
    (h : ∀ i ∈ b.support, f ⟨P.root i, Submodule.subset_span ⟨i, rfl⟩⟩ =
      g ⟨P.root i, Submodule.subset_span ⟨i, rfl⟩⟩) : f = g := by
  have key : (f.toIntLinearMap : P.flip.corootSpan ℤ →ₗ[ℤ] G) = g.toIntLinearMap :=
    (b.flip.corootSpanBasis).ext fun i ↦ by
      rw [corootSpanBasis_apply]
      exact h i i.property
  exact AddMonoidHom.ext fun x ↦ LinearMap.congr_fun key x

/-- The value of the character on a simple root is `u`. -/
theorem rootCharacter_simpleRoot (u : Aˣ) {i : ι} (hi : i ∈ b.support)
    (h : P.root i ∈ P.rootSpan ℤ) : b.rootCharacter u ⟨P.root i, h⟩ = Additive.ofMul u := by
  have e : (⟨P.root i, h⟩ : P.flip.corootSpan ℤ) = b.flip.corootSpanBasis ⟨i, hi⟩ := by
    rw [corootSpanBasis_apply]
    rfl
  exact (congrArg _ e).trans ((b.flip.corootSpanBasis).constr_basis ℤ _ _)

/-- **The value of the character on a root `α` is `u ^ ht α`.** -/
theorem rootCharacter_root (u : Aˣ) (i : ι) (h : P.root i ∈ P.rootSpan ℤ) :
    b.rootCharacter u ⟨P.root i, h⟩ = Additive.ofMul (u ^ b.height i) := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  have e : (⟨P.root i, h⟩ : P.rootSpan ℤ) =
      ∑ j ∈ b.support.attach, f j • ⟨P.root j, Submodule.subset_span ⟨j, rfl⟩⟩ := by
    ext
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    rw [hf, Finset.sum_attach b.support fun j ↦ f j • P.root j]
  rw [e, map_sum, height_eq_sum hf, ofMul_zpow]
  refine Eq.trans ?_
    (map_sum ((smulAddHom ℤ (Additive Aˣ)).flip (Additive.ofMul u)) f b.support).symm
  rw [← Finset.sum_attach b.support fun j ↦
    (smulAddHom ℤ (Additive Aˣ)).flip (Additive.ofMul u) (f j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, b.rootCharacter_simpleRoot u j.property]
  rfl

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

/-- **The character commutes with ring homomorphisms.** -/
theorem rootCharacter_map (φ : A →+* B) (u : Aˣ) :
    b.rootCharacter (Units.map (φ : A →* B) u) =
      (Units.map (φ : A →* B)).toAdditive.comp (b.rootCharacter u) :=
  b.rootSpan_addMonoidHom_ext fun i hi ↦ by
    simp only [AddMonoidHom.comp_apply, b.rootCharacter_simpleRoot _ hi,
      MonoidHom.toAdditive_apply_apply, toMul_ofMul]

/-- **The character is invariant under the automorphisms of the root datum which preserve the
base.** -/
theorem rootCharacter_apply_eq_of_mem_basedAut {g : P.Aut} (hg : g ∈ b.basedAut) (u : Aˣ)
    {x y : P.rootSpan ℤ} (hxy : (y : M) = g.weightMap x) :
    b.rootCharacter u y = b.rootCharacter u x := by
  have hmaps : ∀ z ∈ P.rootSpan ℤ, g.weightMap z ∈ P.rootSpan ℤ := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rw [Hom.root_weightMap_apply]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add z w _ _ hz hw => simpa only [map_add] using add_mem hz hw
    | smul c z _ hz => simpa only [map_zsmul] using Submodule.smul_mem _ c hz
  let G : P.rootSpan ℤ →ₗ[ℤ] P.rootSpan ℤ := g.weightMap.restrict hmaps
  have key : (b.rootCharacter u).comp G.toAddMonoidHom = b.rootCharacter u :=
    b.rootSpan_addMonoidHom_ext fun i hi ↦ by
      have hG : G ⟨P.root i, Submodule.subset_span ⟨i, rfl⟩⟩ =
          ⟨P.root (g.indexEquiv i), Submodule.subset_span ⟨_, rfl⟩⟩ :=
        Subtype.ext (Hom.root_weightMap_apply ..)
      rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hG,
        b.rootCharacter_simpleRoot u hi,
        b.rootCharacter_simpleRoot u (mem_basedAut_iff_forall_mem_support.1 hg i hi)]
  have hy : y = G x := Subtype.ext hxy
  rw [hy]
  exact DFunLike.congr_fun key x

/-- **The character attached to `u ^ 2` is `x ↦ u ^ ⟨x, 2ρ^∨⟩`**, the value at `u` of the sum
`2ρ^∨` of the positive coroots. -/
theorem rootCharacter_sq [Finite ι] [P.IsReduced] (u : Aˣ) (x : P.rootSpan ℤ) :
    b.rootCharacter (u ^ 2) x =
      Additive.ofMul (u ^ P.toLinearMap x (twoWeylVector P.flip b.flip)) := by
  have key : b.rootCharacter (u ^ 2) =
      (zmultiplesHom (Additive Aˣ) (Additive.ofMul u)).comp
        ((P.toLinearMap.flip (twoWeylVector P.flip b.flip)).comp
          (P.rootSpan ℤ).subtype).toAddMonoidHom :=
    b.rootSpan_addMonoidHom_ext fun i hi ↦ by
      have : P.flip.IsReduced := P.flip_isReduced
      have h : P.toLinearMap (P.root i) (twoWeylVector P.flip b.flip) = 2 := by
        have h := coroot'_twoWeylVector_eq_two_mul_height_flip P.flip b.flip i
        rw [coroot', LinearMap.flip_apply] at h
        refine h.trans ?_
        have h1 : b.height i = 1 := height_one_of_mem_support hi
        change 2 * (b.height i : ℤ) = 2
        rw [h1]
        rfl
      rw [b.rootCharacter_simpleRoot _ hi]
      simp [h, two_zsmul, sq]
  rw [key, ofMul_zpow]
  simp

end RootPairing.Base
