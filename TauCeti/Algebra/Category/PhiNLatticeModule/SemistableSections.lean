/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.PhiNLatticeModule.Basic
public import TauCeti.RingTheory.Isocrystal.PhiNAlgebra.LatticeSections

/-!
# The functor `V_st` on `(φ, N)`-modules with a lattice

Let `M` be a `(φ, N)`-module with a lattice `Λ ⊆ B ⊗[L] M` in the sense of
`TauCeti.PhiNLatticeModule`, let `S` be a `(φ, N)`-algebra over the same `(L, σ, c)`, and let
`ι : S → B` be a map of `L`-algebras. The *semistable sections* of `M` are the `E`-module

`V(M) = {x ∈ (S ⊗[L] M)^{N = 0, φ = 1} | ι(x) ∈ Λ}`,

the kernel of `(S ⊗[L] M)^{N = 0, φ = 1} → (B ⊗[L] M) ⧸ Λ`, and `V` is a functor to `E`-modules. For
`E = ℚ_p`, `S = B_st`, `A = B_dR⁺` and `B = B_dR` this is Colmez and Nizioł's functor `V_st` on
filtered `(φ, N)`-modules over `C`, whose value is the space of global sections of the vector bundle
on the Fargues–Fontaine curve attached to `M`. Here `S` is any `(φ, N)`-algebra with a map to
`B`; the ring `B_st` itself is not constructed in this file.

Suppose that `S`, `A` and `B` are `ℚ`-algebras, that the monodromy `N` of `M` is nilpotent, and that
`u ∈ S` satisfies `N u = -1` and `φ u = c u` and has image in `B` coming from `A`, as for the
logarithm `u ∈ B_st`. When the lattice is stable under the monodromy, as is the standard lattice
`B_dR⁺ ⊗ M` (`LinearMap.baseChange_mem_standardLattice`), the horizontal lift `exp(u N)` identifies
`V(M)` with the semistable sections of the module obtained from `M` by setting the monodromy to
zero: up to isomorphism, `V_st(M)` then depends only on the underlying isocrystal and the lattice.

The nilpotence of the monodromy, which the horizontal lift requires, is automatic for filtered
`(φ, N)`-modules over `ℂ_p` (`TauCeti.DeRhamPhiNModule.isNilpotent_monodromy`), and more generally
by `TauCeti.PhiNLatticeModule.isNilpotent_monodromy`.

## Main definitions

* `TauCeti.PhiNLatticeModule.semistableSections P ι M`: the `E`-module `V(M)`.
* `TauCeti.PhiNLatticeModule.semistableSectionsFunctor P ι`: the functor `M ↦ V(M)`.
* `TauCeti.PhiNLatticeModule.semistableSectionsEquiv`: the isomorphism between `V` of
  `zeroMonodromy M` and `V(M)` for a stable lattice.

## Main results

* `TauCeti.PhiNLatticeModule.mem_semistableSections_iff`: the three conditions defining `V(M)`.
* `TauCeti.PhiNLatticeModule.tmul_one_mem_semistableSections_trivialLine_iff`: on the unit
  isocrystal with lattice `A (b ⊗ 1)`, the vector `s ⊗ 1` is a semistable section exactly when
  `s ∈ S^{N = 0, φ = 1}` and `ι s ∈ A b`.

## References

* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II: The
  `C_st`-conjecture*, Duke Math. J. 174 (2025), §5.3.1.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Chapitre 10.
-/

public section

open CategoryTheory Module TensorProduct

universe u v w

namespace TauCeti

namespace PhiNLatticeModule

variable {E L : Type*} [CommRing E] [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L}
  {A : Type v} {B : Type w} [CommRing A] [CommRing B] [Algebra A B] [Algebra L B]

/-! ### Semistable sections -/

variable {S : Type*} [CommRing S] [Algebra L S] [Algebra E S] [IsScalarTower E L S]
  [Algebra E A] [Algebra E B] [IsScalarTower E A B] [IsScalarTower E L B]
  (P : PhiNAlgebra σ c S) (ι : S →ₐ[L] B)

/-- The **semistable sections** `{x ∈ (S ⊗[L] M)^{N = 0, φ = 1} | ι(x) ∈ Λ}` of a `(φ, N)`-module
`M` with lattice `Λ`. For `B_st → B_dR` this is `V_st(M)`. -/
abbrev semistableSections (M : PhiNLatticeModule.{u} σ c A B) : Submodule E (S ⊗[L] M) :=
  P.latticeSections E ι M.frobenius M.monodromy 1 M.lattice

/-- A vector is a semistable section exactly when it is killed by the diagonal monodromy, fixed by
the diagonal Frobenius, and has image in the lattice. -/
theorem mem_semistableSections_iff {M : PhiNLatticeModule.{u} σ c A B} {x : S ⊗[L] M} :
    x ∈ semistableSections P ι M ↔ P.tensorMonodromy M.monodromy x = 0 ∧
      P.tensorFrobenius M.frobenius x = x ∧ ι.toLinearMap.rTensor M x ∈ M.lattice := by
  simp [and_assoc]

/-- The map of semistable sections induced by a morphism. -/
noncomputable def semistableSectionsMap {M M' : PhiNLatticeModule.{u} σ c A B} (f : M ⟶ M') :
    semistableSections P ι M →ₗ[E] semistableSections P ι M' :=
  P.latticeSectionsMap E ι 1 f.hom f.hom_frobenius f.hom_monodromy fun _ ↦ f.baseChange_mem_lattice

@[simp]
theorem coe_semistableSectionsMap_apply {M M' : PhiNLatticeModule.{u} σ c A B} (f : M ⟶ M')
    (x : semistableSections P ι M) :
    (semistableSectionsMap P ι f x : S ⊗[L] M') = f.hom.baseChange S x :=
  P.coe_latticeSectionsMap_apply ι f.hom_frobenius f.hom_monodromy
    (fun _ ↦ f.baseChange_mem_lattice) x

@[simp]
theorem semistableSectionsMap_id (M : PhiNLatticeModule.{u} σ c A B) :
    semistableSectionsMap P ι (𝟙 M) = LinearMap.id :=
  P.latticeSectionsMap_id ι

@[simp]
theorem semistableSectionsMap_comp {M M' M'' : PhiNLatticeModule.{u} σ c A B} (f : M ⟶ M')
    (g : M' ⟶ M'') : semistableSectionsMap P ι (f ≫ g) =
      semistableSectionsMap P ι g ∘ₗ semistableSectionsMap P ι f :=
  P.latticeSectionsMap_comp ι f.hom_frobenius f.hom_monodromy g.hom_frobenius g.hom_monodromy
    (fun _ ↦ f.baseChange_mem_lattice) fun _ ↦ g.baseChange_mem_lattice

/-- **The functor `V_st`**: semistable sections as a functor from `(φ, N)`-modules with a lattice to
`E`-modules. Its body is exposed so that its objects are the semistable sections by definition. -/
@[expose, simps]
noncomputable def semistableSectionsFunctor : PhiNLatticeModule.{u} σ c A B ⥤ ModuleCat E where
  obj M := ModuleCat.of E (semistableSections P ι M)
  map f := ModuleCat.ofHom (semistableSectionsMap P ι f)
  map_id M := ModuleCat.hom_ext (semistableSectionsMap_id P ι M)
  map_comp f g := ModuleCat.hom_ext (semistableSectionsMap_comp P ι f g)

/-! ### Removal of the monodromy -/

section HorizontalLift

variable [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ S] {u : S} {ℓ : A}

/-- **Removal of the monodromy.** Let `S`, `A` and `B` be `ℚ`-algebras, let `M` have nilpotent
monodromy `N` and a lattice stable under `N`, and let `u ∈ S` satisfy `N u = -1`, `φ u = c u` and
`ι u ∈ A`. Then `exp(u N)` is an isomorphism from the semistable sections of `M` with its monodromy
replaced by zero to those of `M`. -/
noncomputable def semistableSectionsEquiv (M : PhiNLatticeModule.{u} σ c A B)
    (hM : IsNilpotent M.monodromy) (hΛ : ∀ y ∈ M.lattice, M.monodromy.baseChange B y ∈ M.lattice)
    (hu : P.monodromy u = -1) (hu' : P.frobenius u = c • u) (hℓ : ι u = algebraMap A B ℓ) :
    semistableSections P ι M.zeroMonodromy ≃ₗ[E] semistableSections P ι M :=
  P.latticeSectionsEquiv E ι 1 hM.exists_pow_apply_eq_zero hu hu' hℓ M.monodromy_frobenius hΛ

@[simp]
theorem coe_semistableSectionsEquiv_apply (M : PhiNLatticeModule.{u} σ c A B)
    (hM : IsNilpotent M.monodromy) (hΛ : ∀ y ∈ M.lattice, M.monodromy.baseChange B y ∈ M.lattice)
    (hu : P.monodromy u = -1) (hu' : P.frobenius u = c • u) (hℓ : ι u = algebraMap A B ℓ)
    (x : semistableSections P ι M.zeroMonodromy) :
    (semistableSectionsEquiv P ι M hM hΛ hu hu' hℓ x : S ⊗[L] M) =
      PhiNAlgebra.horizontalLift u hM.exists_pow_apply_eq_zero x :=
  P.coe_latticeSectionsEquiv_apply ι _ hu hu' hℓ M.monodromy_frobenius hΛ x

/-- The inverse of `semistableSectionsEquiv` is `exp(-u N)`. -/
@[simp]
theorem coe_semistableSectionsEquiv_symm_apply (M : PhiNLatticeModule.{u} σ c A B)
    (hM : IsNilpotent M.monodromy) (hΛ : ∀ y ∈ M.lattice, M.monodromy.baseChange B y ∈ M.lattice)
    (hu : P.monodromy u = -1) (hu' : P.frobenius u = c • u) (hℓ : ι u = algebraMap A B ℓ)
    (x : semistableSections P ι M) :
    ((semistableSectionsEquiv P ι M hM hΛ hu hu' hℓ).symm x : S ⊗[L] M) =
      PhiNAlgebra.horizontalLift (-u) hM.exists_pow_apply_eq_zero x :=
  P.coe_latticeSectionsEquiv_symm_apply ι _ hu hu' hℓ M.monodromy_frobenius hΛ x

end HorizontalLift

/-! ### The unit isocrystal -/

/-- **Semistable sections of the unit isocrystal** with the lattice `A (b ⊗ 1)`: `s ⊗ 1` is a
semistable section exactly when `s ∈ S^{N = 0, φ = 1}` and `ι s ∈ A b`. For `B_st → B_dR` and
`b = t ^ m` the second condition is `s ∈ t ^ m B_dR⁺`. -/
theorem tmul_one_mem_semistableSections_trivialLine_iff {L : Type u} [Field L] [Algebra E L]
    {σ : L ≃ₐ[E] L} {c : L} {B : Type w} [Field B] [Algebra A B] [Algebra L B] [FaithfulSMul A B]
    [Algebra L S] [IsScalarTower E L S] [Algebra E B] [IsScalarTower E A B] [IsScalarTower E L B]
    (P : PhiNAlgebra σ c S) (ι : S →ₐ[L] B) (b : Bˣ) {s : S} :
    s ⊗ₜ[L] (1 : L) ∈ semistableSections P ι (trivialLine σ c A b) ↔
      s ∈ P.horizontalFixedSubalgebra E ∧ ∃ a : A, a • (b : B) = ι s := by
  have hS : Function.Injective fun r : S ↦ r ⊗ₜ[L] (1 : L) := fun r r' h ↦ by
    simpa using congrArg (TensorProduct.rid L S) h
  have hB : Function.Injective fun r : B ↦ r ⊗ₜ[L] (1 : L) := fun r r' h ↦ by
    simpa using congrArg (TensorProduct.rid L B) h
  rw [mem_semistableSections_iff, PhiNAlgebra.mem_horizontalFixedSubalgebra_iff,
    lattice_trivialLine, Submodule.mem_span_singleton, and_assoc]
  refine and_congr ?_ (and_congr ?_ (exists_congr fun a ↦ ?_))
  · simpa using hS.eq_iff (a := P.monodromy s) (b := 0)
  · simpa using hS.eq_iff (a := P.frobenius s) (b := s)
  · simpa [smul_tmul'] using hB.eq_iff (a := a • (b : B)) (b := ι s)

end PhiNLatticeModule

end TauCeti
