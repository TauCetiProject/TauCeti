/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Free

/-!
# Finitely generated graded modules over locally finite graded algebras

Let `A` be a `ℤ`-graded algebra over a Noetherian commutative ring `k` whose homogeneous pieces
`𝒜 p` are finitely generated `k`-modules, for instance a quiver Hecke algebra, which is
infinite-dimensional but has finite-dimensional graded pieces. A finitely generated graded
`A`-module `M` is a graded quotient of a finite graded free module `⨁ᵢ A{dᵢ}`, so each of its
pieces `M_p` is a quotient of the finitely generated `k`-module `⨁ᵢ 𝒜 (p - dᵢ)`. Graded maps
`M ⟶ N` between two such modules are determined by the images of finitely many homogeneous
generators, so they form a finitely generated `k`-module: the category of finitely generated
graded `A`-modules is Hom-finite, the setting of the graded Krull–Schmidt theorem.

If moreover `A` vanishes in sufficiently negative degrees, so does every finitely generated
graded `A`-module, and a nonzero such module is not isomorphic to any nontrivial shift of itself.
Without the lower bound this fails: the Laurent polynomial ring `k[t, t⁻¹]` with `t` in degree
`1` has one-dimensional pieces, and multiplication by `t` is a graded isomorphism `A ≅ A{1}`.

## Main results

* `TauCeti.GradedModuleCat.instFinitePiece`: the pieces of a finitely generated graded module
  over a locally finite graded algebra are finitely generated over `k`.
* `TauCeti.GradedModuleCat.instFiniteHom`: graded maps between finitely generated graded modules
  over a locally finite graded algebra form a finitely generated `k`-module.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics
  1836, Springer (2004), Section 2.3.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.GradedModuleCat

universe uk uA v

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

section Finite

variable [IsNoetherianRing k] [∀ p, Module.Finite k (𝒜 p)]

/-- The pieces of a finite graded free module over a locally finite graded algebra are finitely
generated: the degree-`p` piece of `⨁ᵢ A{dᵢ}` embeds in `∏ᵢ 𝒜 (p - dᵢ)`. -/
private theorem finite_free_piece {I : Type*} [Finite I] (d : I → ℤ) (p : ℤ) :
    Module.Finite k ((free 𝒜 d).grading.piece p) := by
  let f : (free 𝒜 d).grading.piece p →ₗ[k] ∀ i, 𝒜 (p - d i) :=
    { toFun x i := ⟨(x : free 𝒜 d) i, (mem_free_piece_iff 𝒜 d p x).1 x.property i⟩
      map_add' x y := by ext; simp
      map_smul' c x := by ext; simp [DirectSum.smul_apply] }
  exact Module.Finite.of_injective f fun x y h ↦ Subtype.ext <| DFinsupp.ext fun i ↦
    congrArg Subtype.val (congrFun h i)

/-- **The pieces of a finitely generated graded module over a locally finite graded algebra are
finitely generated** over the Noetherian coefficient ring. -/
instance instFinitePiece (M : GradedModuleCat.{max uA v} 𝒜) [Module.Finite A M] (p : ℤ) :
    Module.Finite k (M.grading.piece p) := by
  obtain ⟨I, hI, d, π, hπ⟩ := exists_finite_free_surjection M
  have := finite_free_piece (𝒜 := 𝒜) d p
  refine Module.Finite.of_surjective
    ((π.hom.restrictScalars k).restrict fun x hx ↦ map_mem π hx) fun y ↦ ?_
  obtain ⟨x, hx, hxy⟩ := exists_mem_piece_of_surjective π hπ p y.property
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

end Finite

/-- Graded maps from a finitely generated module to a module with finitely generated homogeneous
pieces form a finitely generated module over the Noetherian coefficient ring. -/
instance instFiniteHom [IsNoetherianRing k] (M N : GradedModuleCat.{max uA v} 𝒜) [Module.Finite A M]
    [∀ p, Module.Finite k (N.grading.piece p)] : Module.Finite k (M ⟶ N) := by
  obtain ⟨I, hI, d, π, hπ⟩ := exists_finite_free_surjection M
  have : Epi π := (epi_iff_surjective π).2 hπ
  have : Module.Finite k (free 𝒜 d ⟶ N) := Module.Finite.equiv (freeHomEquiv N).symm
  exact Module.Finite.of_injective (Linear.leftComp k N π) fun _ _ h ↦ (cancel_epi π).1 h

end TauCeti.GradedModuleCat
