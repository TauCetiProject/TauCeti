/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Category.GradedModuleCat.Shift
import TauCeti.Algebra.Module.GradedModule.Finite.Basic
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators

/-!
# Finitely generated graded modules over locally finite graded algebras

Let `A` be a `ℤ`-graded algebra over a commutative ring `k` whose homogeneous pieces
`𝒜 p` are finitely generated `k`-modules, for instance a quiver Hecke algebra over a field,
which can be infinite-dimensional while having finite-dimensional graded pieces. A finitely
generated graded `A`-module `M` has homogeneous generators `gᵢ` of degrees `dᵢ`, finite in number,
so each of its pieces `M_p` is a quotient of the finitely generated `k`-module `⨁ᵢ 𝒜 (p - dᵢ)`.
Graded maps `M ⟶ N` between two such modules are determined by the images of finitely many
homogeneous generators, so over a Noetherian coefficient ring they form a finitely generated
`k`-module. When `M` is projective this holds over any commutative coefficient ring.
Over an Artinian coefficient ring, in particular a field, this Hom-finiteness gives the setting
of the graded Krull–Schmidt theorem.

If moreover `A` vanishes in sufficiently negative degrees, so does every finitely generated
graded `A`-module, and a nonzero such module is not isomorphic to any nontrivial shift of itself.
Without the lower bound this fails: the Laurent polynomial ring `k[t, t⁻¹]` with `t` in degree
`1` has one-dimensional pieces, and multiplication by `t⁻¹` is a graded isomorphism `A ≅ A{1}`.

## Main results

* `TauCeti.GradedModuleCat.instFinitePiece`: the pieces of a finitely generated graded module
  over a locally finite graded algebra are finitely generated over `k`.
* `TauCeti.GradedModuleCat.instFiniteHom`: over a Noetherian coefficient ring `k`, graded maps from
  a finitely generated graded module to a graded module with finitely generated pieces form a
  finitely generated `k`-module.
* `TauCeti.GradedModuleCat.finite_piece_of_surjective`: finite generation of the pieces passes to
  quotients. It is also inherited by the shifts of a graded module.
* `TauCeti.GradedModuleCat.instFiniteHomOfFinite`: over a Noetherian coefficient ring `k`, graded
  maps between modules finite over `k` form a finitely generated `k`-module.
* `TauCeti.GradedModuleCat.instFiniteHomOfProjective`: the same for a projective source, without the
  Noetherian hypothesis.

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
  {𝒜 : ℤ → Submodule k A}

/-- **The pieces of a finitely generated graded module over a locally finite graded algebra are
finitely generated** over the coefficient ring. -/
instance instFinitePiece [DirectSum.Decomposition 𝒜] [∀ p, Module.Finite k (𝒜 p)]
    (M : GradedModuleCat.{v} 𝒜) [Module.Finite A M] (p : ℤ) :
    Module.Finite k (M.grading.piece p) :=
  GradedModule.moduleFinite_piece 𝒜 inferInstance M.grading.piece id
    (fun d ↦ Set.finite_singleton d) (fun i j a ha m hm ↦ by
      rw [id_eq, add_comm]
      exact SetLike.GradedSMul.smul_mem ha hm) p

/-- If the degree-`p` piece of a graded module is finitely generated over the coefficient ring, then
so is the degree-`p` piece of every quotient. -/
theorem finite_piece_of_surjective {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N)
    (hf : Function.Surjective f.hom) (p : ℤ) [Module.Finite k (M.grading.piece p)] :
    Module.Finite k (N.grading.piece p) :=
  Module.Finite.of_surjective
    ((f.hom.restrictScalars k).restrict fun _ hx ↦ map_mem f hx :
      M.grading.piece p →ₗ[k] N.grading.piece p) fun y ↦
    let ⟨x, hx, h⟩ := exists_mem_piece_of_surjective f hf p y.property
    ⟨⟨x, hx⟩, Subtype.ext h⟩

/-- The pieces of the shift `M{n}` are finitely generated if those of `M` are. -/
instance instFinitePieceShiftObj (M : GradedModuleCat.{v} 𝒜)
    [∀ p, Module.Finite k (M.grading.piece p)] (n p : ℤ) :
    Module.Finite k ((M.shiftObj n).grading.piece p) := by
  rw [InternalGrading.shift_piece]
  infer_instance

/-- The pieces of the image of `M` under a power of the grading shift are finitely generated if
those of `M` are. -/
instance instFinitePieceShiftPow (M : GradedModuleCat.{v} 𝒜)
    [∀ p, Module.Finite k (M.grading.piece p)] (n p : ℤ) :
    Module.Finite k ((((shift 𝒜) ^ n).functor.obj M).grading.piece p) :=
  have e := (shiftPowIso 𝒜 n).app M
  have : Module.Finite k (((shiftFunctor n).obj M).grading.piece p) := by
    rw [shiftFunctor_obj]
    infer_instance
  finite_piece_of_surjective e.inv ((epi_iff_surjective e.inv).1 inferInstance) p

/-- Graded maps from a finitely generated module to a module with finitely generated homogeneous
pieces form a finitely generated module over the Noetherian coefficient ring. -/
instance instFiniteHom [IsNoetherianRing k] (M N : GradedModuleCat.{v} 𝒜) [Module.Finite A M]
    [∀ p, Module.Finite k (N.grading.piece p)] : Module.Finite k (M ⟶ N) := by
  classical
  obtain ⟨G, hG, hspan⟩ := GradedModule.exists_finset_homogeneous_span (B := A) M.grading.piece
  let f : (M ⟶ N) →ₗ[k] ∀ i : G, N.grading.piece i.val.1 :=
    { toFun φ i := ⟨φ.hom i.val.2, map_mem φ (hG _ i.property)⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  refine Module.Finite.of_injective f fun φ ψ h ↦ hom_ext ?_
  apply LinearMap.ext_on (s := Set.range fun i : G ↦ i.val.2) hspan
  rintro _ ⟨i, rfl⟩
  exact congrArg Subtype.val (congrFun h i)

/-- Graded maps between modules finite over a Noetherian commutative coefficient ring form a
finitely generated module over that ring. -/
instance instFiniteHomOfFinite [IsNoetherianRing k] (M N : GradedModuleCat.{v} 𝒜)
    [Module.Finite k M] [Module.Finite k N] : Module.Finite k (M ⟶ N) := by
  let : Module.Finite A M := Module.Finite.of_restrictScalars_finite k A M
  exact instFiniteHom M N

/-- Graded maps from a finitely generated projective module to a module with finitely generated
homogeneous pieces form a finitely generated module over the coefficient ring. Projectivity splits
a finite graded free cover, so the coefficient ring need not be Noetherian. -/
instance instFiniteHomOfProjective [GradedAlgebra 𝒜] (M N : GradedModuleCat.{max uA v} 𝒜)
    [Module.Finite A M] [Projective M] [∀ p, Module.Finite k (N.grading.piece p)] :
    Module.Finite k (M ⟶ N) := by
  obtain ⟨I, hI, d, π, hπ⟩ := exists_finite_free_surjection M
  have : Epi π := (epi_iff_surjective π).2 hπ
  have : Module.Finite k (free 𝒜 d ⟶ N) := Module.Finite.equiv (freeHomEquiv N).symm
  refine Module.Finite.of_surjective (Linear.leftComp k N (Projective.factorThru (𝟙 M) π))
    fun f ↦ ⟨π ≫ f, ?_⟩
  rw [Linear.leftComp_apply, ← Category.assoc, Projective.factorThru_comp, Category.id_comp]

end TauCeti.GradedModuleCat
