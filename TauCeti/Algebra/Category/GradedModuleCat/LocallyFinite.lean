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
* `TauCeti.GradedModuleCat.exists_piece_eq_bot_of_lt`: over a graded algebra vanishing below some
  degree, a finitely generated graded module vanishes below some degree.
* `TauCeti.GradedModuleCat.eq_zero_of_iso_shiftObj_of_forall_lt_piece_eq_bot`: a nonzero graded
  module vanishing below some degree is not isomorphic to a nontrivial shift of itself.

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
finitely generated** over the Noetherian coefficient ring: a graded surjection from a finite
graded free module is surjective on each piece. -/
instance instFinitePiece (M : GradedModuleCat.{max uA v} 𝒜) [Module.Finite A M] (p : ℤ) :
    Module.Finite k (M.grading.piece p) := by
  obtain ⟨I, hI, d, π, hπ⟩ := exists_finite_free_surjection M
  have := finite_free_piece (𝒜 := 𝒜) d p
  refine Module.Finite.of_surjective
    ((π.hom.restrictScalars k).restrict fun x hx ↦ map_mem π hx) fun y ↦ ?_
  obtain ⟨x, hx, hxy⟩ := exists_mem_piece_of_surjective π hπ p y.property
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- **Graded maps between finitely generated graded modules over a locally finite graded algebra
form a finitely generated module** over the Noetherian coefficient ring: a graded surjection
`⨁ᵢ A{dᵢ} → M` embeds `M ⟶ N` in `∏ᵢ N_{dᵢ}`. -/
instance instFiniteHom (M N : GradedModuleCat.{max uA v} 𝒜) [Module.Finite A M]
    [Module.Finite A N] : Module.Finite k (M ⟶ N) := by
  obtain ⟨I, hI, d, π, hπ⟩ := exists_finite_free_surjection M
  have : Epi π := (epi_iff_surjective π).2 hπ
  have : Module.Finite k (free 𝒜 d ⟶ N) := Module.Finite.equiv (freeHomEquiv N).symm
  exact Module.Finite.of_injective (Linear.leftComp k N π) fun _ _ h ↦ (cancel_epi π).1 h

end Finite

/-- **A finitely generated graded module over a graded algebra vanishing below some degree
vanishes below some degree.** A graded surjection from a finite graded free module `⨁ᵢ A{dᵢ}`
is onto each piece, and the degree-`p` piece of the free module vanishes once every `p - dᵢ` lies
below the bound for `A`. -/
theorem exists_piece_eq_bot_of_lt (M : GradedModuleCat.{max uA v} 𝒜) [Module.Finite A M]
    {b : ℤ} (h𝒜 : ∀ p < b, 𝒜 p = ⊥) : ∃ c : ℤ, ∀ p < c, M.grading.piece p = ⊥ := by
  obtain ⟨I, hI, d, π, hπ⟩ := exists_finite_free_surjection M
  obtain ⟨m, hm⟩ := (Set.finite_range d).bddBelow
  refine ⟨b + m, fun p hp ↦ piece_eq_bot_of_surjective π hπ p <| (Submodule.eq_bot_iff _).2
    fun x hx ↦ DFinsupp.ext fun i ↦ ?_⟩
  have hi : p - d i < b := by linarith [hm (Set.mem_range_self i)]
  simpa [h𝒜 _ hi] using (mem_free_piece_iff 𝒜 d p x).1 hx i

omit [GradedAlgebra 𝒜] in
/-- **A nonzero graded module vanishing below some degree is not isomorphic to a nontrivial shift
of itself.** An isomorphism `M ≅ M{n}` moves the lowest nonzero piece `M_e` injectively to
`M_{e-n}`, and its inverse moves it to `M_{e+n}`; one of these lies below `e`. -/
theorem eq_zero_of_iso_shiftObj_of_forall_lt_piece_eq_bot (M : GradedModuleCat.{v} 𝒜)
    [Nontrivial M] {b : ℤ} (hM : ∀ p < b, M.grading.piece p = ⊥) {n : ℤ}
    (i : M ≅ M.shiftObj n) : n = 0 := by
  obtain ⟨e, he, hlow⟩ := exists_least_piece_ne_bot M hM
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  have hinj {X Y : GradedModuleCat.{v} 𝒜} (f : X ≅ Y) {z : X} (hz : f.hom.hom z = 0) : z = 0 := by
    rw [← LinearMap.id_apply (R := A) z, ← hom_id, ← f.hom_inv_id, hom_comp,
      LinearMap.comp_apply, hz, map_zero]
  by_contra hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · -- The inverse sends `M_e = (M{n})_{e+n}` into `M_{e+n}`, which vanishes.
    have hx' : x ∈ (M.shiftObj n).grading.piece (e + n) := by
      rwa [mem_shiftObj_piece_iff, add_sub_cancel_right]
    have := map_mem i.inv hx'
    rw [hlow _ (by omega), Submodule.mem_bot] at this
    exact hx₀ (hinj i.symm this)
  · -- `i` sends `M_e` into `(M{n})_e = M_{e-n}`, which vanishes.
    have := map_mem i.hom hx
    rw [mem_shiftObj_piece_iff, hlow _ (by omega), Submodule.mem_bot] at this
    exact hx₀ (hinj i this)

end TauCeti.GradedModuleCat
