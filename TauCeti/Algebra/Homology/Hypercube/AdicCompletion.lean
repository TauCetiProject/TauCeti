/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Perturbation.Adic
public import TauCeti.Algebra.Homology.Hypercube.Transfer
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Adic completions of hypercubes of chain complexes

Let `I` be an ideal of a commutative ring `R`, such as `I = (U)` in `R = 𝔽₂[U]`. The surgery
hypercubes of Heegaard Floer theory are built over polynomial rings, while the comparisons of
Manolescu and Ozsváth are stated over the power series ring `𝔽₂[[U]]`, the `(U)`-adic completion
of `𝔽₂[U]`. This file passes hypercubes, their maps and their homotopies to `I`-adic completions,
and shows that completion commutes with the homological perturbation transfer of
`TauCeti.Algebra.Homology.Hypercube.Transfer`.

**Completion.** The `I`-adic completion `H.adicCompletion I` of a hypercube `H` with modules `C S`
at the vertices and arrows `D_{S,T}` is the hypercube over `AdicCompletion I R` with the completed
modules `AdicCompletion I (C S)` and the completed arrows `AdicCompletion.map I D_{S,T}`
(`TauCeti.ChainHypercube.adicCompletion`). Completion is linear in the maps and compatible with
composition, so the hypercube relation passes to the completion. In the same way maps and
homotopies of hypercubes complete to maps and homotopies of the completed hypercubes
(`TauCeti.ChainHypercube.Hom.adicCompletion`, `TauCeti.ChainHypercube.Hom.Homotopy.adicCompletion`),
compatibly with identities and composition. On total complexes, the comparison
`AdicCompletion.pi` of the completion of the product `Π S, C S` with the product of the completions
carries the completion of the total differential to the total differential of the completed
hypercube (`TauCeti.ChainHypercube.pi_comp_map_total`), and likewise for the total maps and
homotopies; for finitely many vertices this comparison is an isomorphism,
`AdicCompletion.piEquivOfFintype`.

**Completion commutes with the transfer.** Let `c S` be special contractions of the vertex
complexes `(C S, D_{S,S})` onto complexes `(N S, dN S)`. Their completions
(`TauCeti.LinearSpecialContraction.adicCompletion`) contract the vertex complexes of the completed
hypercube. The components `X_{S,T}` of the perturbation operator are determined by the recursion
`X_{S,T} = D_{S,T} - ∑_{S ⊂ U ⊂ T} D_{U,T} h_U X_{S,U}` along strictly increasing paths of the
cube, a finite expression in the arrows and the homotopies, so the components for the completed
data are the completions of the `X_{S,T}`
(`TauCeti.ChainHypercube.transferSeries_adicCompletion`). Hence transferring the completed hypercube
along the completed contractions gives the completion of the transferred hypercube
(`TauCeti.ChainHypercube.transfer_adicCompletion`), and the components of the inclusion, the
projection and the homotopy relating a hypercube to its transfer complete to those for the
completed data (`TauCeti.ChainHypercube.arrow_transferIncl_adicCompletion`,
`TauCeti.ChainHypercube.arrow_transferProj_adicCompletion`,
`TauCeti.ChainHypercube.arrow_transferHomotopy_adicCompletion`). So a hypercube transferred over
`𝔽₂[U]` and then completed is the hypercube transferred over `𝔽₂[[U]]`, and the maps and the
homotopy exhibiting the completed transfer as a deformation retract of the completed hypercube are
the completions of those for `H`.

## Main definitions

* `TauCeti.ChainHypercube.adicCompletion`: the `I`-adic completion of a hypercube.
* `TauCeti.ChainHypercube.Hom.adicCompletion`: the `I`-adic completion of a map of hypercubes.
* `TauCeti.ChainHypercube.Hom.Homotopy.adicCompletion`: the `I`-adic completion of a homotopy.

## Main results

* `TauCeti.ChainHypercube.pi_comp_map_total`, `TauCeti.ChainHypercube.Hom.pi_comp_map_total`,
  `TauCeti.ChainHypercube.Hom.Homotopy.pi_comp_map_total`: completion of the total differential,
  of total maps and of total homotopies.
* `TauCeti.ChainHypercube.Hom.adicCompletion_id`, `TauCeti.ChainHypercube.Hom.adicCompletion_comp`:
  completion preserves identities and composition of maps.
* `TauCeti.ChainHypercube.transferSeries_adicCompletion`,
  `TauCeti.ChainHypercube.transfer_adicCompletion`: completion commutes with the transfer.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (hypercubes of chain complexes over power series rings, and homological
  perturbation).
-/

public section

open Finset

namespace TauCeti.ChainHypercube

variable {R ι : Type*} [CommRing R] (I : Ideal R) [Fintype ι]
  {C C' C'' : Finset ι → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommGroup (C' S)] [∀ S, Module R (C' S)]
  [∀ S, AddCommGroup (C'' S)] [∀ S, Module R (C'' S)]

/-! ### Completed hypercubes -/

/-- The **`I`-adic completion of a hypercube** of chain complexes: the hypercube over the completed
ring `AdicCompletion I R` whose vertex modules are the completions `AdicCompletion I (C S)` and
whose arrows are the completions `AdicCompletion.map I D_{S,T}` of the arrows of `H`. -/
-- `@[expose]` is mandated by the module system: the exported transfer statements below take the
-- completed vertex contractions `(c S).adicCompletion I`, contractions of
-- `AdicCompletion.map I (H.arrow S S)`, as contractions of the vertex differentials
-- `(H.adicCompletion I).arrow S S`, and an exported statement may unfold only exposed definitions.
@[expose]
noncomputable def adicCompletion (H : ChainHypercube R C) :
    ChainHypercube (AdicCompletion I R) (fun S ↦ AdicCompletion I (C S)) where
  arrow S T := AdicCompletion.map I (H.arrow S T)
  arrow_eq_zero S T h := by rw [H.arrow_eq_zero h, AdicCompletion.map_zero]
  sum_arrow_comp_arrow_of_subset S T _ := by
    simp only [AdicCompletion.map_comp, ← map_sum, H.sum_arrow_comp_arrow, map_zero]

/-- The arrows of the completed hypercube are the completions of the arrows. -/
@[simp]
theorem arrow_adicCompletion (H : ChainHypercube R C) (S T : Finset ι) :
    (H.adicCompletion I).arrow S T = AdicCompletion.map I (H.arrow S T) :=
  (rfl)

/-- **The total complex of the completion is the completion of the total complex**: the
comparison `AdicCompletion.pi` of the completion of `Π S, C S` with `Π S, AdicCompletion I (C S)`
carries the completion of the total differential of `H` to the total differential of
`H.adicCompletion I`. -/
theorem pi_comp_map_total (H : ChainHypercube R C) :
    AdicCompletion.pi I C ∘ₗ AdicCompletion.map I H.total =
      (H.adicCompletion I).total ∘ₗ AdicCompletion.pi I C := by
  rw [total_def, total_def, AdicCompletion.pi_comp_map_ofBlocks]
  exact congrArg (fun a ↦ LinearMap.ofBlocks a ∘ₗ AdicCompletion.pi I C)
    (funext₂ fun S T ↦ (arrow_adicCompletion I H S T).symm)

/-! ### Completed maps and homotopies -/

namespace Hom

variable {H : ChainHypercube R C} {H' : ChainHypercube R C'} {H'' : ChainHypercube R C''}

/-- The **`I`-adic completion of a map of hypercubes** `F` from `H` to `H'`: the map from the
completion of `H` to the completion of `H'` whose components are the completions
`AdicCompletion.map I F_{S,T}` of the components of `F`. -/
noncomputable def adicCompletion (F : Hom H H') :
    Hom (H.adicCompletion I) (H'.adicCompletion I) where
  arrow S T := AdicCompletion.map I (F.arrow S T)
  arrow_eq_zero S T h := by rw [F.arrow_eq_zero h, AdicCompletion.map_zero]
  sum_comp_arrow_eq_sum_arrow_comp_of_subset S T _ := by
    simp only [arrow_adicCompletion, AdicCompletion.map_comp, ← map_sum,
      F.sum_comp_arrow_eq_sum_arrow_comp]

/-- The components of the completed map are the completions of the components. -/
@[simp]
theorem arrow_adicCompletion (F : Hom H H') (S T : Finset ι) :
    (F.adicCompletion I).arrow S T = AdicCompletion.map I (F.arrow S T) :=
  (rfl)

/-- The comparison `AdicCompletion.pi` carries the completion of the total map of `F` to the total
map of its completion. -/
theorem pi_comp_map_total (F : Hom H H') :
    AdicCompletion.pi I C' ∘ₗ AdicCompletion.map I F.total =
      (F.adicCompletion I).total ∘ₗ AdicCompletion.pi I C := by
  rw [total_def, total_def, AdicCompletion.pi_comp_map_ofBlocks]
  exact congrArg (fun a ↦ LinearMap.ofBlocks a ∘ₗ AdicCompletion.pi I C)
    (funext₂ fun S T ↦ (arrow_adicCompletion I F S T).symm)

variable [DecidableEq ι]

variable (H) in
/-- **Completion preserves identities**: the completion of the identity map of `H` is the identity
map of the completion of `H`. -/
@[simp]
theorem adicCompletion_id : (Hom.id H).adicCompletion I = Hom.id (H.adicCompletion I) := by
  ext1
  funext S T
  by_cases h : S = T
  · subst h
    simp
  · rw [arrow_adicCompletion, arrow_id_of_ne h, arrow_id_of_ne h, AdicCompletion.map_zero]

/-- **Completion preserves composition**: the completion of a composite of maps of hypercubes is
the composite of their completions. -/
@[simp]
theorem adicCompletion_comp (G : Hom H' H'') (F : Hom H H') :
    (G.comp F).adicCompletion I = (G.adicCompletion I).comp (F.adicCompletion I) := by
  ext1
  funext S T
  simp [AdicCompletion.map_comp]

end Hom

namespace Hom.Homotopy

variable {H : ChainHypercube R C} {H' : ChainHypercube R C'} {F G : Hom H H'}

/-- The **`I`-adic completion of a homotopy** `K` between maps `F` and `G` of hypercubes: the
homotopy between the completions of `F` and `G` whose components are the completions
`AdicCompletion.map I K_{S,T}` of the components of `K`. -/
noncomputable def adicCompletion (K : Homotopy F G) :
    Homotopy (F.adicCompletion I) (G.adicCompletion I) where
  arrow S T := AdicCompletion.map I (K.arrow S T)
  arrow_eq_zero S T h := by rw [K.arrow_eq_zero h, AdicCompletion.map_zero]
  arrow_sub_arrow_of_subset S T _ := by
    simp only [Hom.arrow_adicCompletion, ChainHypercube.arrow_adicCompletion,
      AdicCompletion.map_comp, ← map_sum, ← map_add, ← map_sub, K.arrow_sub_arrow]

/-- The components of the completed homotopy are the completions of the components. -/
@[simp]
theorem arrow_adicCompletion (K : Homotopy F G) (S T : Finset ι) :
    (K.adicCompletion I).arrow S T = AdicCompletion.map I (K.arrow S T) :=
  (rfl)

/-- The comparison `AdicCompletion.pi` carries the completion of the total homotopy of `K` to the
total homotopy of its completion. -/
theorem pi_comp_map_total (K : Homotopy F G) :
    AdicCompletion.pi I C' ∘ₗ AdicCompletion.map I K.total =
      (K.adicCompletion I).total ∘ₗ AdicCompletion.pi I C := by
  rw [total_def, total_def, AdicCompletion.pi_comp_map_ofBlocks]
  exact congrArg (fun a ↦ LinearMap.ofBlocks a ∘ₗ AdicCompletion.pi I C)
    (funext₂ fun S T ↦ (arrow_adicCompletion I K S T).symm)

end Hom.Homotopy

/-! ### Completion commutes with the transfer -/

section Transfer

variable [DecidableEq ι] {N : Finset ι → Type*} [∀ S, AddCommGroup (N S)] [∀ S, Module R (N S)]
  (H : ChainHypercube R C) {dN : ∀ S, Module.End R (N S)}
  (c : ∀ S, LinearSpecialContraction (H.arrow S S) (dN S))

/-- **Completion commutes with the perturbation operator.** The components `X_{S,T}` of the
perturbation operator of the completed hypercube, for the completed vertex contractions, are the
completions of the components of the perturbation operator of `H`. -/
@[simp]
theorem transferSeries_adicCompletion (S T : Finset ι) :
    (H.adicCompletion I).transferSeries (fun U ↦ (c U).adicCompletion I) S T =
      AdicCompletion.map I (H.transferSeries c S T) := by
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hST : S = T
    · subst hST
      rw [(H.adicCompletion I).transferSeries_self (fun U ↦ (c U).adicCompletion I),
        transferSeries_self, map_zero]
    · rw [(H.adicCompletion I).transferSeries_eq_sub_sum (fun U ↦ (c U).adicCompletion I) hST,
        transferSeries_eq_sub_sum _ _ hST, map_sub, map_sum]
      refine congrArg₂ (· - ·) rfl (sum_congr rfl fun U hU ↦ ?_)
      rw [ih U (mem_Ioo.1 hU).2, arrow_adicCompletion I H U T,
        LinearSpecialContraction.adicCompletion_homotopy, AdicCompletion.map_comp,
        AdicCompletion.map_comp]

/-- **Completion commutes with the transfer.** Transferring the completion of `H` along the
completions of the vertex contractions gives the completion of the hypercube transferred along the
vertex contractions. -/
@[simp]
theorem transfer_adicCompletion :
    (H.adicCompletion I).transfer (fun S ↦ (c S).adicCompletion I) =
      (H.transfer c).adicCompletion I := by
  refine ChainHypercube.ext (funext₂ fun S T ↦ ?_)
  by_cases h : S = T
  · subst h
    rw [(H.adicCompletion I).arrow_transfer_self (fun U ↦ (c U).adicCompletion I),
      arrow_adicCompletion I (H.transfer c), arrow_transfer_self]
  · rw [(H.adicCompletion I).arrow_transfer_of_ne (fun U ↦ (c U).adicCompletion I) h,
      arrow_adicCompletion I (H.transfer c), arrow_transfer_of_ne _ _ h,
      transferSeries_adicCompletion, LinearSpecialContraction.adicCompletion_proj,
      LinearSpecialContraction.adicCompletion_incl, AdicCompletion.map_comp,
      AdicCompletion.map_comp]

/-- The components of the inclusion of the transfer of the completed hypercube are the
completions of the components of the inclusion of the transfer of `H`. -/
@[simp]
theorem arrow_transferIncl_adicCompletion (S T : Finset ι) :
    ((H.adicCompletion I).transferIncl (fun U ↦ (c U).adicCompletion I)).arrow S T =
      AdicCompletion.map I ((H.transferIncl c).arrow S T) := by
  by_cases h : S = T
  · subst h
    rw [(H.adicCompletion I).arrow_transferIncl_self (fun U ↦ (c U).adicCompletion I),
      arrow_transferIncl_self,
      LinearSpecialContraction.adicCompletion_incl]
  · rw [(H.adicCompletion I).arrow_transferIncl_of_ne (fun U ↦ (c U).adicCompletion I) h,
      arrow_transferIncl_of_ne _ _ h,
      transferSeries_adicCompletion, LinearSpecialContraction.adicCompletion_homotopy,
      LinearSpecialContraction.adicCompletion_incl, map_neg, AdicCompletion.map_comp,
      AdicCompletion.map_comp]

/-- The components of the projection onto the transfer of the completed hypercube are the
completions of the components of the projection onto the transfer of `H`. -/
@[simp]
theorem arrow_transferProj_adicCompletion (S T : Finset ι) :
    ((H.adicCompletion I).transferProj (fun U ↦ (c U).adicCompletion I)).arrow S T =
      AdicCompletion.map I ((H.transferProj c).arrow S T) := by
  by_cases h : S = T
  · subst h
    rw [(H.adicCompletion I).arrow_transferProj_self (fun U ↦ (c U).adicCompletion I),
      arrow_transferProj_self,
      LinearSpecialContraction.adicCompletion_proj]
  · rw [(H.adicCompletion I).arrow_transferProj_of_ne (fun U ↦ (c U).adicCompletion I) h,
      arrow_transferProj_of_ne _ _ h,
      transferSeries_adicCompletion, LinearSpecialContraction.adicCompletion_proj,
      LinearSpecialContraction.adicCompletion_homotopy, map_neg, AdicCompletion.map_comp,
      AdicCompletion.map_comp]

/-- The components of the homotopy relating the completed hypercube to its transfer are the
completions of the components of the homotopy relating `H` to its transfer. -/
@[simp]
theorem arrow_transferHomotopy_adicCompletion (S T : Finset ι) :
    ((H.adicCompletion I).transferHomotopy (fun U ↦ (c U).adicCompletion I)).arrow S T =
      AdicCompletion.map I ((H.transferHomotopy c).arrow S T) := by
  by_cases h : S = T
  · subst h
    rw [(H.adicCompletion I).arrow_transferHomotopy_self (fun U ↦ (c U).adicCompletion I),
      arrow_transferHomotopy_self,
      LinearSpecialContraction.adicCompletion_homotopy]
  · rw [(H.adicCompletion I).arrow_transferHomotopy_of_ne (fun U ↦ (c U).adicCompletion I) h,
      arrow_transferHomotopy_of_ne _ _ h,
      transferSeries_adicCompletion, LinearSpecialContraction.adicCompletion_homotopy,
      LinearSpecialContraction.adicCompletion_homotopy, map_neg, AdicCompletion.map_comp,
      AdicCompletion.map_comp]

end Transfer

end TauCeti.ChainHypercube
