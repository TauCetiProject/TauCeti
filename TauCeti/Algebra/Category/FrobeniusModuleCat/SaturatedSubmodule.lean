/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.CategoryTheory.Exact.KernelCokernelPair
import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Basic

/-!
# Saturated Frobenius-stable submodules

Let `M` be a linearized Frobenius module over `(S, σ)`, and let `N` be a submodule of `M` with
`F(N) ⊆ N`. In general the linearization `S ⊗_{S,σ} N → N` is not surjective. This file proves that
it is bijective if `M ⧸ N` is finite flat and its rank function is invariant under `σ`. Then `N` and
`M ⧸ N` are linearized Frobenius modules, and `N → M → M ⧸ N` is a short complex of such modules
which is short exact both before and after forgetting the Frobenius.

The linearization of `M ⧸ N` is surjective, because that of `M` is. It is a map between finite flat
modules of the same rank, so it is bijective. The statement for `N` follows from the five lemma:
extension of scalars along `σ` preserves the short exact sequence `0 → N → M → M ⧸ N → 0`, because
`M ⧸ N` is flat.

The condition on the rank holds if `S` is a domain, by `Module.rankAtStalk_eq_finrank_of_isDomain`.
It also holds if the spectrum of `S` is connected and `M ⧸ N` is finitely presented, because the
rank function is then locally constant (`Module.isLocallyConstant_rankAtStalk`).
In general the condition is necessary. For `S = k × k` and `σ (a, b) = (a, a)` the module `S` with
`F = σ` has the stable submodule `N = 0 × k` with projective quotient `k × 0`, and `F` is zero
on `N`.

## Main declarations

* `extendScalars_map_subtype_comp_linearization_hom` gives the naturality square
  for the inclusion of any stable submodule.
* `extendScalars_map_mkQ_comp_extendScalarsHomEquivSemilinearMap_symm` gives the corresponding
  square for the quotient projection, without assuming invertibility on the quotient.
* `TauCeti.FrobeniusModuleCat.isIso_linearization_quotient`: the quotient by a stable submodule
  has invertible linearization if it is finite flat with `σ`-invariant rank.
* `TauCeti.FrobeniusModuleCat.stableQuotient` and `stableQuotientπ`: the quotient and
  its epimorphic projection given invertibility of the quotient linearization.
  `stableQuotientDesc` factors any morphism vanishing on `N` through this projection.
* Under that invertibility hypothesis, if the quotient is flat,
  `TauCeti.FrobeniusModuleCat.isIso_linearization_submodule` gives invertibility on `N`.
* Given invertibility on `N`, `stableSub` and `stableSubι` give the submodule and its inclusion.
  `stableSubLift` factors morphisms with image in `N` through this inclusion.
  Even surjectivity on `N` suffices for `isIso_linearization_quotient_of_epi`, which gives
  invertibility on the quotient without flatness.
* With both linearizations invertible, `stableShortComplex` is short exact in the Frobenius category
  (`shortExact_stableShortComplex`) and on underlying modules
  (`shortExact_stableShortComplex_map_forget`). Under the same hypotheses,
  `isKernelCokernelPair_stableShortComplex` gives both universal properties.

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

/-- Linearization of the restricted Frobenius commutes with the submodule inclusion. -/
theorem extendScalars_map_subtype_comp_linearization_hom :
    (ModuleCat.extendScalars σ).map (ModuleCat.ofHom N.subtype) ≫ M.linearization.hom =
      (ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S N) (.of S N)).symm
        (M.frobenius.restrict hN) ≫ ModuleCat.ofHom N.subtype := by
  rw [M.linearization_hom_eq]
  exact (ModuleCat.extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff σ
    (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.subtype) _ _).2 fun _ ↦ rfl

/-- Linearization of the induced Frobenius commutes with the quotient projection. -/
theorem extendScalars_map_mkQ_comp_extendScalarsHomEquivSemilinearMap_symm :
    (ModuleCat.extendScalars σ).map (ModuleCat.ofHom N.mkQ) ≫
        (ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S (M.carrier ⧸ N))
          (.of S (M.carrier ⧸ N))).symm (N.mapQ N M.frobenius hN) =
      M.linearization.hom ≫ ModuleCat.ofHom N.mkQ := by
  rw [M.linearization_hom_eq]
  exact (ModuleCat.extendScalars_map_comp_extendScalarsHomEquivSemilinearMap_symm_eq_iff σ
    (ModuleCat.ofHom N.mkQ) (ModuleCat.ofHom N.mkQ) _ _).2 fun _ ↦ rfl

section

variable [Module.Finite S (M.carrier ⧸ N)] [Module.Flat S (M.carrier ⧸ N)]
  (hrank : ∀ p : PrimeSpectrum S, Module.rankAtStalk (R := S) (M.carrier ⧸ N) (p.comap σ) =
    Module.rankAtStalk (R := S) (M.carrier ⧸ N) p)

include hrank in
/-- **The quotient by a stable submodule.** If `M ⧸ N` is finite flat with a rank function that
is invariant under `σ`, then its linearization is an isomorphism. -/
theorem isIso_linearization_quotient :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S (M.carrier ⧸ N))
      (.of S (M.carrier ⧸ N))).symm (N.mapQ N M.frobenius hN)) := by
  have : Epi (ModuleCat.ofHom N.mkQ) := (ModuleCat.epi_iff_surjective _).2 N.mkQ_surjective
  have := epi_of_epi_fac (M.extendScalars_map_mkQ_comp_extendScalarsHomEquivSemilinearMap_symm hN)
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  refine Module.bijective_of_surjective_of_rankAtStalk_eq
    ((ModuleCat.epi_iff_surjective _).1 this) fun m _ ↦ ?_
  exact (Module.rankAtStalk_extendScalars_obj σ (.of S (M.carrier ⧸ N)) _).trans (hrank _)

end

/-- If the linearization on a stable submodule is surjective, the quotient linearization
is invertible. Extension of scalars preserves the right exact quotient sequence. -/
theorem isIso_linearization_quotient_of_epi
    [Epi ((ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S N) (.of S N)).symm
      (M.frobenius.restrict hN))] :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S (M.carrier ⧸ N))
      (.of S (M.carrier ⧸ N))).symm (N.mapQ N M.frobenius hN)) := by
  have hσX := N.shortExact_quotientShortComplex.exact.map_of_epi_of_preservesCokernel
    (ModuleCat.extendScalars σ) N.shortExact_quotientShortComplex.epi_g inferInstance
  have : Epi (ModuleCat.ofHom N.mkQ) := (ModuleCat.epi_iff_surjective _).2 N.mkQ_surjective
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    ((ModuleCat.extendScalars σ).map (ModuleCat.ofHom N.subtype)).hom
    ((ModuleCat.extendScalars σ).map (ModuleCat.ofHom N.mkQ)).hom N.subtype N.mkQ
    _ M.linearization.hom.hom _
    (congrArg ModuleCat.Hom.hom (M.extendScalars_map_subtype_comp_linearization_hom hN)).symm
    (congrArg ModuleCat.Hom.hom
      (M.extendScalars_map_mkQ_comp_extendScalarsHomEquivSemilinearMap_symm hN)).symm
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hσX)
    (LinearMap.exact_subtype_mkQ N)
    ((ModuleCat.epi_iff_surjective ((ModuleCat.extendScalarsHomEquivSemilinearMap σ
      (.of S N) (.of S N)).symm (M.frobenius.restrict hN))).1 inferInstance)
    ((ConcreteCategory.isIso_iff_bijective M.linearization.hom).1 inferInstance)
    ((ModuleCat.epi_iff_surjective ((ModuleCat.extendScalars σ).map
      (ModuleCat.ofHom N.mkQ))).1 inferInstance) N.mkQ_surjective

section

variable [IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S (M.carrier ⧸ N))
  (.of S (M.carrier ⧸ N))).symm (N.mapQ N M.frobenius hN))]

/-- The quotient by a stable submodule as a linearized Frobenius module when the quotient
linearization is invertible. -/
@[expose] noncomputable def stableQuotient : FrobeniusModuleCat σ :=
  ofFrobenius (.of S (M.carrier ⧸ N)) (N.mapQ N M.frobenius hN)

@[simp]
theorem stableQuotient_carrier :
    (M.stableQuotient hN).carrier = .of S (M.carrier ⧸ N) := (rfl)

/-- The Frobenius of the quotient by a stable submodule is induced by the Frobenius. -/
@[simp]
theorem frobenius_stableQuotient_mk (x : M.carrier) :
    (M.stableQuotient hN).frobenius (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (M.frobenius x) :=
  LinearMap.congr_fun (frobenius_ofFrobenius (.of S (M.carrier ⧸ N)) _) (N.mkQ x)

/-- The projection to the quotient by a stable submodule. -/
noncomputable def stableQuotientπ : M ⟶ M.stableQuotient hN :=
  homMkOfFrobenius (ModuleCat.ofHom N.mkQ) fun x ↦
    (M.frobenius_stableQuotient_mk hN x).symm

@[simp]
theorem stableQuotientπ_hom_f :
    (M.stableQuotientπ hN).hom.f = ModuleCat.ofHom N.mkQ :=
  homMkOfFrobenius_hom_f _ _

instance : Epi (M.stableQuotientπ hN) := by
  apply (forget σ).epi_of_epi_map
  rw [forget_map, stableQuotientπ_hom_f]
  exact (ModuleCat.epi_iff_surjective _).2 N.mkQ_surjective

section

variable {P : FrobeniusModuleCat σ} (f : M ⟶ P) (hf : N ≤ LinearMap.ker f.hom.f.hom)

/-- A morphism that vanishes on `N` descends to the stable quotient. -/
noncomputable def stableQuotientDesc : M.stableQuotient hN ⟶ P := by
  refine homMkOfFrobenius (ModuleCat.ofHom (N.liftQ f.hom.f.hom hf)) ?_
  intro q
  obtain ⟨x, rfl⟩ := N.mkQ_surjective q
  rw [Submodule.mkQ_apply, frobenius_stableQuotient_mk]
  exact map_frobenius f x

@[simp]
theorem stableQuotientDesc_hom_f :
    (M.stableQuotientDesc hN f hf).hom.f = ModuleCat.ofHom (N.liftQ f.hom.f.hom hf) :=
  homMkOfFrobenius_hom_f _ _

@[reassoc (attr := simp)]
theorem stableQuotientπ_stableQuotientDesc :
    M.stableQuotientπ hN ≫ M.stableQuotientDesc hN f hf = f := by
  apply hom_ext
  rw [comp_hom_f, stableQuotientπ_hom_f, stableQuotientDesc_hom_f]
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ N.liftQ_apply f.hom.f.hom (h := hf) x)

end

variable [Module.Flat S (M.carrier ⧸ N)]

/-- If the quotient by a stable submodule is flat and its linearization is an isomorphism,
then the linearization of the submodule is an isomorphism. -/
theorem isIso_linearization_submodule :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S N) (.of S N)).symm
      (M.frobenius.restrict hN)) := by
  have hQ := (ConcreteCategory.isIso_iff_bijective _).1
    (inferInstance : IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ
      (.of S (M.carrier ⧸ N)) (.of S (M.carrier ⧸ N))).symm (N.mapQ N M.frobenius hN)))
  have : Module.Flat S N.quotientShortComplex.X₃ :=
    inferInstanceAs (Module.Flat S (M.carrier ⧸ N))
  have hσX := N.shortExact_quotientShortComplex.map_extendScalars σ
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
    ((ModuleCat.extendScalars σ).map (ModuleCat.ofHom N.subtype)).hom
    ((ModuleCat.extendScalars σ).map (ModuleCat.ofHom N.mkQ)).hom N.subtype N.mkQ
    _ M.linearization.hom.hom _
    (congrArg ModuleCat.Hom.hom (M.extendScalars_map_subtype_comp_linearization_hom hN)).symm
    (congrArg ModuleCat.Hom.hom
      (M.extendScalars_map_mkQ_comp_extendScalarsHomEquivSemilinearMap_symm hN)).symm
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hσX.exact)
    (LinearMap.exact_subtype_mkQ N)
    ((ConcreteCategory.isIso_iff_bijective M.linearization.hom).1 inferInstance)
    hQ.1 hσX.moduleCat_injective_f N.subtype_injective

end

variable [IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S N) (.of S N)).symm
  (M.frobenius.restrict hN))]

/-- A stable submodule as a linearized Frobenius module when its linearization is invertible. -/
@[expose] noncomputable def stableSub : FrobeniusModuleCat σ :=
  ofFrobenius (.of S N) (M.frobenius.restrict hN)

@[simp]
theorem stableSub_carrier : (M.stableSub hN).carrier = .of S N := (rfl)

/-- The Frobenius of a stable submodule is the restriction of the Frobenius. -/
@[simp]
theorem coe_frobenius_stableSub (x : N) :
    ((M.stableSub hN).frobenius x : N).val = M.frobenius x :=
  congrArg Subtype.val (LinearMap.congr_fun (frobenius_ofFrobenius (.of S N) _) x)

/-- The inclusion of a stable submodule. -/
noncomputable def stableSubι : M.stableSub hN ⟶ M :=
  homMkOfFrobenius (ModuleCat.ofHom N.subtype) (M.coe_frobenius_stableSub hN)

@[simp]
theorem stableSubι_hom_f : (M.stableSubι hN).hom.f = ModuleCat.ofHom N.subtype :=
  homMkOfFrobenius_hom_f _ _

instance : Mono (M.stableSubι hN) := by
  apply (forget σ).mono_of_mono_map
  rw [forget_map, stableSubι_hom_f]
  exact (ModuleCat.mono_iff_injective _).2 N.subtype_injective

section

variable {P : FrobeniusModuleCat σ} (f : P ⟶ M) (hf : ∀ x, f.hom.f x ∈ N)

/-- A morphism with image in `N` lifts to the stable submodule. -/
noncomputable def stableSubLift : P ⟶ M.stableSub hN :=
  homMkOfFrobenius (ModuleCat.ofHom (LinearMap.codRestrict N f.hom.f.hom hf)) fun x ↦
    Subtype.ext ((map_frobenius f x).trans
      (M.coe_frobenius_stableSub hN ⟨f.hom.f x, hf x⟩).symm)

@[simp]
theorem stableSubLift_hom_f :
    (M.stableSubLift hN f hf).hom.f = ModuleCat.ofHom (LinearMap.codRestrict N f.hom.f.hom hf) :=
  homMkOfFrobenius_hom_f _ _

@[reassoc (attr := simp)]
theorem stableSubLift_stableSubι :
    M.stableSubLift hN f hf ≫ M.stableSubι hN = f := by
  apply hom_ext
  rw [comp_hom_f, stableSubLift_hom_f, stableSubι_hom_f]
  exact ModuleCat.hom_ext (LinearMap.subtype_comp_codRestrict (f := f.hom.f.hom) N hf)

end

variable [IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap σ (.of S (M.carrier ⧸ N))
  (.of S (M.carrier ⧸ N))).symm (N.mapQ N M.frobenius hN))]

@[reassoc (attr := simp)]
theorem stableSubι_comp_stableQuotientπ :
    M.stableSubι hN ≫ M.stableQuotientπ hN = 0 := by
  apply hom_ext
  rw [comp_hom_f, stableSubι_hom_f, stableQuotientπ_hom_f, zero_hom_f]
  exact N.quotientShortComplex.zero

/-- The short complex `N → M → M ⧸ N` of linearized Frobenius modules, for a stable
submodule `N`. -/
@[expose, simps]
noncomputable def stableShortComplex : ShortComplex (FrobeniusModuleCat σ) where
  f := M.stableSubι hN
  g := M.stableQuotientπ hN
  zero := M.stableSubι_comp_stableQuotientπ hN

/-- The underlying sequence of modules `0 → N → M → M ⧸ N → 0` is short exact. -/
theorem shortExact_stableShortComplex_map_forget :
    ((M.stableShortComplex hN).map (forget σ)).ShortExact := by
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := N.quotientShortComplex)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_) N.shortExact_quotientShortComplex
  -- The modules of the two complexes agree after unfolding `stableSub`, `stableQuotient`
  -- and `forget`, so all three isomorphisms are the identity.
  · exact (Category.id_comp _).trans
      ((M.stableSubι_hom_f hN).trans (Category.comp_id _).symm)
  · exact (Category.id_comp _).trans
      ((M.stableQuotientπ_hom_f hN).trans (Category.comp_id _).symm)

/-- For a stable submodule with both end linearizations invertible,
the inclusion and projection form a short exact sequence of linearized Frobenius modules. -/
theorem shortExact_stableShortComplex :
    (M.stableShortComplex hN).ShortExact :=
  .of_map (forget σ) (M.shortExact_stableShortComplex_map_forget hN)

/-- When both end linearizations are invertible, the inclusion is the kernel of the
projection and the projection is the cokernel of the inclusion. -/
theorem isKernelCokernelPair_stableShortComplex :
    IsKernelCokernelPair (M.stableShortComplex hN) :=
  .of_map (forget σ) (.of_shortExact (M.shortExact_stableShortComplex_map_forget hN))

end TauCeti.FrobeniusModuleCat
