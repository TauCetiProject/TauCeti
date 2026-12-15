/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Hyperfunction.GermDuality
public import TauCeti.Analysis.Hyperfunction.LocalCohomology
import TauCeti.Analysis.Complex.SeparationOfSingularities
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Leray

/-!
# Compact analytic duality in one variable, as local cohomology

Let `K ⊆ ℂ` be compact and `V ⊆ ℂ` an open neighbourhood of `K`, and write `𝒪` for the sheaf of
holomorphic functions on `ℂ` (`TauCeti.holomorphicStructureSheafModules 𝓘(ℂ) ℂ`). This file
identifies the local cohomology of `𝒪` with supports in `K` in degrees zero and one:

* `H⁰_K(V, 𝒪) = 0`: a holomorphic function on `V` vanishing off `K` is zero
  (`TauCeti.Hyperfunction.subsingleton_supportedModuleH_zero_holomorphicStructureSheafModules`);
* `H¹_K(V, 𝒪) ≃ A[K]′`: the degree one local cohomology is the space of analytic functionals
  carried by `K`, the continuous dual of the space `A[K]` of germs of holomorphic functions along
  `K` (`TauCeti.Hyperfunction.supportedModuleHOneEquivGermDual`).

The second isomorphism is the composite of two identifications. Since `H¹(V, 𝒪) = 0`, the long
exact sequence of supports identifies `O(V ∖ K) / O(V)` with `H¹_K(V, 𝒪)` through its connecting
map (`TauCeti.Hyperfunction.quotientEquivSupportedModuleH`, which holds for every open `V`); and
the contour pairing identifies `O(V ∖ K) / O(V)` with `A[K]′`
(`TauCeti.Hyperfunction.quotientEquivGermDual`). Explicitly, the connecting image of
`f ∈ O(V ∖ K)` is the functional sending the germ of `φ` to `∮_Γ f(z) φ(z) dz`
(`TauCeti.Hyperfunction.supportedModuleHOneEquivGermDual_supportedModuleHSectionsδ_apply`).

The isomorphism is natural in both variables:

* for `K ⊆ V' ⊆ V`, it commutes with the restriction `H¹_K(V, 𝒪) → H¹_K(V', 𝒪)`, an isomorphism by
  excision (`TauCeti.Hyperfunction.supportedModuleHOneEquivGermDual_map`);
* for compact `K ⊆ L ⊆ V`, the map `H¹_K(V, 𝒪) → H¹_L(V, 𝒪)` enlarging the support is the
  transpose `A[K]′ → A[L]′` of the restriction of germs `A[L] → A[K]`
  (`TauCeti.Hyperfunction.supportedModuleHOneEquivGermDual_supportedModuleHPresheafMap`).

This is the one-dimensional case of Martineau's compact analytic duality
`Hⁿ_K(V, 𝒪) ≃ A[K]′`, in degrees zero and one.

## References

* G. Köthe, *Dualität in der Funktionentheorie*, J. Reine Angew. Math. **191** (1953), 30–49.
* A. Martineau, *Les hyperfonctions de M. Sato*, Séminaire Bourbaki **214** (1960–61).
* N. Honda, T. Izawa, T. Suwa, *Sato hyperfunctions via relative Dolbeault cohomology*,
  J. Math. Soc. Japan **75** (2023), Theorem 6.10.
-/

public section

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.Hyperfunction

open HolomorphicGermSpace

/-! ### Degree zero -/

/-- **`H⁰_K(V, 𝒪) = 0`.** For a compact `K` contained in an open `V ⊆ ℂ`, a holomorphic function
on `V` vanishing on `V ∖ K` is zero, so the local cohomology of the holomorphic structure sheaf with
supports in `K` vanishes in degree zero. -/
theorem subsingleton_supportedModuleH_zero_holomorphicStructureSheafModules {K : Compacts ℂ}
    {V : Opens ℂ} (hKV : (K : Set ℂ) ⊆ V) :
    Subsingleton ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH K.toCloseds V 0) := by
  refine ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHZeroEquiv K.toCloseds V)
    |>.subsingleton_congr.2 (subsingleton_of_forall_eq 0 fun s ↦ ?_)
  have hs := (CategoryTheory.Sheaf.mem_supportedSubmodule_iff _).1 s.property
  set f := (holomorphicSectionsEquiv V).symm s.val
  -- `f` is holomorphic on `V` and vanishes on `V ∖ K`, hence on `V`
  have hf : EqOn (f : ℂ → ℂ) 0 V :=
    (K.isCompact.eqOn_zero_of_eqOn_of_tendsto_cocompact V.isOpen hKV
      (mem_holomorphicSections_iff.1 f.property).1 (differentiableOn_const 0) (fun z hz ↦ ?_)
      tendsto_const_nhds).1
  · refine Subtype.ext (holomorphicStructureSheafModules.ext fun x ↦ ?_)
    rw [Submodule.coe_zero, holomorphicStructureSheafModules.zero_apply,
      ← coe_holomorphicSectionsEquiv_symm_apply]
    exact hf x.property
  · have hz' : z ∈ V ⊓ K.toCloseds.compl := Compacts.mem_inf_compl_toCloseds.2 hz
    have := congr($hs ⟨z, hz'⟩)
    rw [holomorphicStructureSheafModules.map_apply, holomorphicStructureSheafModules.zero_apply]
      at this
    exact (coe_holomorphicSectionsEquiv_symm_apply s.val ⟨z, hz.1⟩).trans this

/-! ### Degree one: singular parts -/

/-- Under the identification of holomorphic functions with sections of the structure sheaf, the
holomorphic functions on `V ∖ K` that extend across `K` are the restrictions of sections over
`V`. -/
private theorem map_throughCompact (K : Compacts ℂ) (V : Opens ℂ) :
    (throughCompact K V).map (holomorphicSectionsEquiv (V ⊓ K.toCloseds.compl)).toLinearMap =
      LinearMap.range ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.map
        (K.toCloseds.complInclusion V).op).hom := by
  rw [throughCompact_def, ← LinearMap.range_comp]
  have h : (holomorphicSectionsEquiv (V ⊓ K.toCloseds.compl)).toLinearMap ∘ₗ
      holomorphicRestrict inf_le_left =
      ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.map (K.toCloseds.complInclusion V).op).hom ∘ₗ
        (holomorphicSectionsEquiv V).toLinearMap :=
    LinearMap.ext fun f ↦ holomorphicSectionsEquiv_holomorphicRestrict inf_le_left f
  rw [h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- **Singular parts are local cohomology.** For a compact `K` and an open `V` in `ℂ`, the quotient
`O(V ∖ K) / O(V)` of the holomorphic functions on `V ∖ K` by those extending holomorphically across
`K` is isomorphic to the local cohomology `H¹_K(V, 𝒪)` of the holomorphic structure sheaf, by the
connecting map of the long exact sequence of supports; this uses `H¹(V, 𝒪) = 0`. -/
def quotientEquivSupportedModuleH (K : Compacts ℂ) (V : Opens ℂ) :
    (holomorphicSections (V ⊓ K.toCloseds.compl) ⧸ throughCompact K V) ≃ₗ[ℂ]
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH K.toCloseds V 1 :=
  (Submodule.Quotient.equiv _ _ (holomorphicSectionsEquiv _) (map_throughCompact K V)).trans
    ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHOneEquiv K.toCloseds V)

/-- The class of `f ∈ O(V ∖ K)` goes to the connecting image of `f`, viewed as a section of the
structure sheaf over `V ∖ K`. -/
@[simp]
theorem quotientEquivSupportedModuleH_mk (K : Compacts ℂ) (V : Opens ℂ)
    (f : holomorphicSections (V ⊓ K.toCloseds.compl)) :
    quotientEquivSupportedModuleH K V (Submodule.Quotient.mk f) =
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHSectionsδ K.toCloseds V
        (holomorphicSectionsEquiv _ f) := by
  rw [quotientEquivSupportedModuleH, LinearEquiv.trans_apply, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, CategoryTheory.Sheaf.supportedModuleHOneEquiv_mk,
    LinearEquiv.coe_toLinearMap]

/-- The inverse of `quotientEquivSupportedModuleH` sends the connecting image of a section `s` of
the structure sheaf over `V ∖ K` to the class of `s`, as a holomorphic function on `V ∖ K`. -/
@[simp]
theorem quotientEquivSupportedModuleH_symm_supportedModuleHSectionsδ (K : Compacts ℂ)
    (V : Opens ℂ)
    (s : (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.obj (op (V ⊓ K.toCloseds.compl))) :
    (quotientEquivSupportedModuleH K V).symm
        ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHSectionsδ K.toCloseds V s) =
      Submodule.Quotient.mk ((holomorphicSectionsEquiv _).symm s) := by
  rw [LinearEquiv.symm_apply_eq, quotientEquivSupportedModuleH_mk, LinearEquiv.apply_symm_apply]

/-- Every class in `H¹_K(V, 𝒪)` is the connecting image of a holomorphic function on `V ∖ K`. -/
theorem exists_supportedModuleHSectionsδ_eq (K : Compacts ℂ) (V : Opens ℂ)
    (x : (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH K.toCloseds V 1) :
    ∃ f : holomorphicSections (V ⊓ K.toCloseds.compl),
      (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHSectionsδ K.toCloseds V
        (holomorphicSectionsEquiv _ f) = x := by
  obtain ⟨q, rfl⟩ := (quotientEquivSupportedModuleH K V).surjective x
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨f, (quotientEquivSupportedModuleH_mk K V f).symm⟩

/-! ### Degree one: analytic functionals -/

/-- **Compact analytic duality in one variable.** For a compact `K` contained in an open `V ⊆ ℂ`,
the local cohomology `H¹_K(V, 𝒪)` of the holomorphic structure sheaf is the space `A[K]′` of
analytic functionals carried by `K`, the continuous dual of the germs of holomorphic functions
along `K`. The connecting image of `f ∈ O(V ∖ K)` is the contour pairing with `f`
(`TauCeti.Hyperfunction.supportedModuleHOneEquivGermDual_supportedModuleHSectionsδ_apply`). -/
def supportedModuleHOneEquivGermDual {K : Compacts ℂ} {V : Opens ℂ} (hKV : (K : Set ℂ) ⊆ V) :
    (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH K.toCloseds V 1 ≃ₗ[ℂ]
      StrongDual ℂ (HolomorphicGermSpace (K : Set ℂ)) :=
  (quotientEquivSupportedModuleH K V).symm.trans (quotientEquivGermDual hKV)

variable {K : Compacts ℂ} {V : Opens ℂ}

/-- The analytic functional of the connecting image of a section `s` over `V ∖ K` is the contour
pairing with `s`, as a holomorphic function on `V ∖ K`. -/
@[simp]
theorem supportedModuleHOneEquivGermDual_supportedModuleHSectionsδ (hKV : (K : Set ℂ) ⊆ V)
    (s : (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.obj (op (V ⊓ K.toCloseds.compl))) :
    supportedModuleHOneEquivGermDual hKV
        ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHSectionsδ K.toCloseds V s) =
      quotientEquivGermDual hKV (Submodule.Quotient.mk ((holomorphicSectionsEquiv _).symm s)) := by
  rw [supportedModuleHOneEquivGermDual, LinearEquiv.trans_apply,
    quotientEquivSupportedModuleH_symm_supportedModuleHSectionsδ]

/-- The analytic functional of the connecting image of `f ∈ O(V ∖ K)` is the contour pairing with
`f`. -/
theorem supportedModuleHOneEquivGermDual_supportedModuleHSectionsδ_holomorphicSectionsEquiv
    (hKV : (K : Set ℂ) ⊆ V) (f : holomorphicSections (V ⊓ K.toCloseds.compl)) :
    supportedModuleHOneEquivGermDual hKV
        ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHSectionsδ K.toCloseds V
          (holomorphicSectionsEquiv _ f)) =
      quotientEquivGermDual hKV (Submodule.Quotient.mk f) := by
  rw [supportedModuleHOneEquivGermDual_supportedModuleHSectionsδ, LinearEquiv.symm_apply_apply]

/-- **The duality is a contour integral.** Let `s` be a section of the structure sheaf over
`V ∖ K` with values given by `f`. If `φ` is holomorphic on an open neighbourhood `U` of `K` with
germ `g`, and `Γ` is a cycle in `(U ∩ V) ∖ K`, null-homologous in `U ∩ V` and winding once around
every point of `K`, then the connecting image of `s` pairs with `g` to `∮_Γ f(z) φ(z) dz`. -/
theorem supportedModuleHOneEquivGermDual_supportedModuleHSectionsδ_apply (hKV : (K : Set ℂ) ⊆ V)
    (s : (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).obj.obj (op (V ⊓ K.toCloseds.compl)))
    {f : ℂ → ℂ} (hsf : ∀ x, s x = f x) {g : HolomorphicGermSpace (K : Set ℂ)} {U : Set ℂ}
    (hU : IsOpen U) (hKU : (K : Set ℂ) ⊆ U) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U)
    (hφg : toGerm g = φ) {Γ : Contour.Cycle} (hΓ : Γ.IsIn ((U ∩ V) \ K))
    (hΓU : Γ.IsNullHomologous (U ∩ V))
    (hΓK : ∀ z ∈ (K : Set ℂ), Contour.Cycle.windingNumber z Γ = 1) :
    supportedModuleHOneEquivGermDual hKV
        ((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHSectionsδ K.toCloseds V s) g =
      Contour.Cycle.integral (fun z ↦ f z * φ z) Γ := by
  rw [supportedModuleHOneEquivGermDual_supportedModuleHSectionsδ,
    quotientEquivGermDual_mk_apply hKV _ hU hKU hφ hφg hΓ hΓU hΓK]
  refine Contour.Cycle.integral_congr fun z hz ↦ ?_
  have hz' := Contour.Cycle.isIn_iff.1 hΓ hz
  have hzV : z ∈ V ⊓ K.toCloseds.compl := Compacts.mem_inf_compl_toCloseds.2 ⟨hz'.1.2, hz'.2⟩
  rw [coe_holomorphicSectionsEquiv_symm_apply s ⟨z, hzV⟩, hsf]

/-- The class in `H¹_K(V, 𝒪)` of an analytic functional `T` is the connecting image of its
Fantappiè transform, restricted to `V ∖ K`. -/
theorem supportedModuleHOneEquivGermDual_symm_apply (hKV : (K : Set ℂ) ⊆ V)
    (T : StrongDual ℂ (HolomorphicGermSpace (K : Set ℂ))) :
    (supportedModuleHOneEquivGermDual hKV).symm T =
      quotientEquivSupportedModuleH K V
        (zeroAtInftyToQuotient K V ⟨fantappieTransform K T, fantappieTransform_mem K T⟩) := by
  rw [supportedModuleHOneEquivGermDual, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    quotientEquivGermDual_symm_apply]

/-! ### Naturality -/

/-- **Naturality in `V`.** For compact `K ⊆ V' ⊆ V`, restricting classes from `H¹_K(V, 𝒪)` to
`H¹_K(V', 𝒪)` does not change the analytic functionals they define. -/
theorem supportedModuleHOneEquivGermDual_map {V' : Opens ℂ} (hKV' : (K : Set ℂ) ⊆ V')
    (h : V' ≤ V)
    (x : (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH K.toCloseds V 1) :
    supportedModuleHOneEquivGermDual hKV'
        (((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHPresheaf K.toCloseds 1).map
          (homOfLE h).op x) =
      supportedModuleHOneEquivGermDual (hKV'.trans h) x := by
  obtain ⟨f, rfl⟩ := exists_supportedModuleHSectionsδ_eq K V x
  rw [CategoryTheory.Sheaf.supportedModuleHPresheaf_map_supportedModuleHSectionsδ,
    ← holomorphicSectionsEquiv_holomorphicRestrict,
    supportedModuleHOneEquivGermDual_supportedModuleHSectionsδ_holomorphicSectionsEquiv,
    supportedModuleHOneEquivGermDual_supportedModuleHSectionsδ_holomorphicSectionsEquiv,
    ← quotientEquivGermDual_mapQ hKV' h, Submodule.mapQ_apply]

/-- **Naturality in `K`: enlarging the support is the transpose of restriction of germs.** For
compact `K ⊆ L ⊆ V`, the map `H¹_K(V, 𝒪) → H¹_L(V, 𝒪)` enlarging the support corresponds to
composing analytic functionals on `A[K]` with the restriction of germs `A[L] → A[K]`. -/
theorem supportedModuleHOneEquivGermDual_supportedModuleHPresheafMap {L : Compacts ℂ}
    (hKL : (K : Set ℂ) ⊆ L) (hLV : (L : Set ℂ) ⊆ V)
    (x : (holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleH K.toCloseds V 1) :
    supportedModuleHOneEquivGermDual hLV
        (((holomorphicStructureSheafModules 𝓘(ℂ) ℂ).supportedModuleHPresheafMap
          (Compacts.toCloseds_mono hKL) 1).app (op V) x) =
      (supportedModuleHOneEquivGermDual (hKL.trans hLV) x).comp (restrict hKL) := by
  obtain ⟨f, rfl⟩ := exists_supportedModuleHSectionsδ_eq K V x
  rw [CategoryTheory.Sheaf.supportedModuleHPresheafMap_app_supportedModuleHSectionsδ,
    ← holomorphicSectionsEquiv_holomorphicRestrict,
    supportedModuleHOneEquivGermDual_supportedModuleHSectionsδ_holomorphicSectionsEquiv,
    supportedModuleHOneEquivGermDual_supportedModuleHSectionsδ_holomorphicSectionsEquiv,
    quotientEquivGermDual_mk_holomorphicRestrict]

end TauCeti.Hyperfunction
