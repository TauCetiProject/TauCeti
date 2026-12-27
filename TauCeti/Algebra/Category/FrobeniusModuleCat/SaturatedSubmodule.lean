/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import Mathlib.RingTheory.Flat.Rank
import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Basic

/-!
# Saturated Frobenius-stable submodules

Let `M` be a linearized Frobenius module over `(S, σ)`, and let `N` be a submodule of `M` with
`F(N) ⊆ N`. In general the linearization `S ⊗_{S,σ} N → N` is not surjective. This file proves that
it is bijective if `M ⧸ N` is finite projective and its rank function is invariant under `σ`, for
instance if `S` is a domain. Then `N` and `M ⧸ N` are linearized Frobenius modules.

The linearization of `M ⧸ N` is surjective, because that of `M` is. It is a map between finite
projective modules of the same rank, so it is bijective. The statement for `N` follows from the five
lemma: extension of scalars along `σ` preserves the short exact sequence `0 → N → M → M ⧸ N → 0`,
because `M ⧸ N` is flat.

The condition on the rank is necessary. For `S = k × k` and `σ (a, b) = (a, a)` the module `S` with
`F = σ` has the stable submodule `N = 0 × k` with projective quotient `k × 0`, and `F` is zero
on `N`.

## Main declarations

* `TauCeti.FrobeniusModuleCat.isIso_linearization_quotient` and
  `TauCeti.FrobeniusModuleCat.isIso_linearization_submodule`: the linearizations of `M ⧸ N` and of
  `N` are isomorphisms.
* `TauCeti.FrobeniusModuleCat.ofSaturated` and `TauCeti.FrobeniusModuleCat.ofSaturatedQuotient`: the
  linearized Frobenius modules `N` and `M ⧸ N`, with the morphisms
  `TauCeti.FrobeniusModuleCat.ofSaturatedι` and `TauCeti.FrobeniusModuleCat.ofSaturatedπ`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), Lemma 6.2.13.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S : Type u} [CommRing S] {σ : S →+* S} (M : FrobeniusModuleCat σ)
  {N : Submodule S M.carrier} (hN : ∀ x ∈ N, M.frobenius x ∈ N)

private theorem submodule_square :
    (ModuleCat.extendScalars σ).map (ModuleCat.ofHom N.subtype) ≫ M.linearization.hom =
      (ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S N) (.of S N)).symm
        (M.frobenius.restrict hN) ≫ ModuleCat.ofHom N.subtype := by
  rw [M.linearization_hom_eq]
  exact (ModuleCat.extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff σ
    (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.subtype) _ _).2 fun _ ↦ rfl

private theorem quotient_square :
    (ModuleCat.extendScalars σ).map (ModuleCat.ofHom N.mkQ) ≫
        (ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S (M.carrier ⧸ N))
          (.of S (M.carrier ⧸ N))).symm (N.mapQ N M.frobenius hN) =
      M.linearization.hom ≫ ModuleCat.ofHom N.mkQ := by
  rw [M.linearization_hom_eq]
  exact (ModuleCat.extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff σ
    (ModuleCat.ofHom N.mkQ) (ModuleCat.ofHom N.mkQ) _ _).2 fun _ ↦ rfl

variable [Module.Finite S (M.carrier ⧸ N)] [Module.Projective S (M.carrier ⧸ N)]
  (hrank : ∀ p : PrimeSpectrum S, Module.rankAtStalk (R := S) (M.carrier ⧸ N) (p.comap σ) =
    Module.rankAtStalk (R := S) (M.carrier ⧸ N) p)

include hrank in
/-- **The quotient by a stable submodule.** If `M ⧸ N` is finite projective with a rank function
that is invariant under `σ`, then its linearization is an isomorphism. -/
theorem isIso_linearization_quotient :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S (M.carrier ⧸ N))
      (.of S (M.carrier ⧸ N))).symm (N.mapQ N M.frobenius hN)) := by
  have : Epi (ModuleCat.ofHom N.mkQ) := (ModuleCat.epi_iff_surjective _).2 N.mkQ_surjective
  have := epi_of_epi_fac (M.quotient_square hN)
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  refine Module.bijective_of_surjective_of_rankAtStalk_eq
    ((ModuleCat.epi_iff_surjective _).1 this) fun m _ ↦ ?_
  exact (Module.rankAtStalk_extendScalars_obj σ (.of S (M.carrier ⧸ N)) _).trans (hrank _)

include hrank in
/-- **A saturated stable submodule.** If `M ⧸ N` is finite projective with a rank function that is
invariant under `σ`, then the linearization of `N` is an isomorphism. -/
theorem isIso_linearization_submodule :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S N) (.of S N)).symm
      (M.frobenius.restrict hN)) := by
  have hQ := (ConcreteCategory.isIso_iff_bijective _).1
    (M.isIso_linearization_quotient hN hrank)
  have : Module.Flat S N.quotientShortComplex.X₃ :=
    inferInstanceAs (Module.Flat S (M.carrier ⧸ N))
  have hσX := N.shortExact_quotientShortComplex.map_extendScalars σ
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
    ((ModuleCat.extendScalars σ).map (ModuleCat.ofHom N.subtype)).hom
    ((ModuleCat.extendScalars σ).map (ModuleCat.ofHom N.mkQ)).hom N.subtype N.mkQ
    _ M.linearization.hom.hom _
    (congrArg ModuleCat.Hom.hom (M.submodule_square hN)).symm
    (congrArg ModuleCat.Hom.hom (M.quotient_square hN)).symm
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hσX.exact)
    (LinearMap.exact_subtype_mkQ N)
    ((ConcreteCategory.isIso_iff_bijective M.linearization.hom).1 inferInstance)
    hQ.1 hσX.moduleCat_injective_f N.subtype_injective

/-- A stable submodule with finite projective quotient of `σ`-invariant rank, as a linearized
Frobenius module. -/
@[expose] noncomputable def ofSaturated : FrobeniusModuleCat σ :=
  have := M.isIso_linearization_submodule hN hrank
  ofFrobenius (.of S N) (M.frobenius.restrict hN)

/-- The quotient by a stable submodule, if it is finite projective of `σ`-invariant rank, as a
linearized Frobenius module. -/
@[expose] noncomputable def ofSaturatedQuotient : FrobeniusModuleCat σ :=
  have := M.isIso_linearization_quotient hN hrank
  ofFrobenius (.of S (M.carrier ⧸ N)) (N.mapQ N M.frobenius hN)

/-- The Frobenius of a saturated stable submodule is the restriction of the Frobenius. -/
@[simp]
theorem coe_frobenius_ofSaturated (x : N) :
    ((M.ofSaturated hN hrank).frobenius x : N).val = M.frobenius x :=
  have := M.isIso_linearization_submodule hN hrank
  congrArg Subtype.val (LinearMap.congr_fun (frobenius_ofFrobenius (.of S N) _) x)

/-- The Frobenius of the quotient by a saturated stable submodule is induced by the Frobenius. -/
@[simp]
theorem frobenius_ofSaturatedQuotient_mk (x : M.carrier) :
    (M.ofSaturatedQuotient hN hrank).frobenius (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (M.frobenius x) :=
  have := M.isIso_linearization_quotient hN hrank
  LinearMap.congr_fun (frobenius_ofFrobenius (.of S (M.carrier ⧸ N)) _) (N.mkQ x)

/-- The inclusion of a saturated stable submodule. -/
noncomputable def ofSaturatedι : M.ofSaturated hN hrank ⟶ M :=
  homMkOfFrobenius (ModuleCat.ofHom N.subtype) (M.coe_frobenius_ofSaturated hN hrank)

/-- The projection to the quotient by a saturated stable submodule. -/
noncomputable def ofSaturatedπ : M ⟶ M.ofSaturatedQuotient hN hrank :=
  homMkOfFrobenius (ModuleCat.ofHom N.mkQ) fun x ↦
    (M.frobenius_ofSaturatedQuotient_mk hN hrank x).symm

@[simp]
theorem ofSaturatedι_hom_f : (M.ofSaturatedι hN hrank).hom.f = ModuleCat.ofHom N.subtype :=
  homMkOfFrobenius_hom_f _ _

@[simp]
theorem ofSaturatedπ_hom_f : (M.ofSaturatedπ hN hrank).hom.f = ModuleCat.ofHom N.mkQ :=
  homMkOfFrobenius_hom_f _ _

omit hrank in
/-- Over a domain the rank of a finite projective module is constant, so the condition on the rank
holds. -/
theorem rankAtStalk_comap_eq_of_isDomain [IsDomain S] (p : PrimeSpectrum S) :
    Module.rankAtStalk (R := S) (M.carrier ⧸ N) (p.comap σ) =
      Module.rankAtStalk (R := S) (M.carrier ⧸ N) p :=
  have := Module.finitePresentation_of_projective S (M.carrier ⧸ N)
  Module.isLocallyConstant_rankAtStalk.apply_eq_of_preconnectedSpace _ _

end TauCeti.FrobeniusModuleCat
