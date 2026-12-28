/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.NormalizedDecalage.Bockstein
public import TauCeti.Algebra.Homology.DieudonneComplex.Saturation
public import TauCeti.Algebra.Homology.DieudonneComplex.Verschiebung.Cohomology
import Mathlib.Algebra.Category.Grp.AB
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits

/-!
# The Cartier criterion for saturation

Let `M` be a Dieudonné complex whose terms are `p`-torsion-free. Since `d (F x) = p F (d x)`, the
reduction of `F x` modulo `p` is a cocycle of `M / p`, so the Frobenius induces a map of graded
groups `M / p ⟶ H*(M / p)`, `[x] ↦ [F x]`. It is a cochain map for the Bockstein differential on
`H*(M / p)`: it is the reduction modulo `p` of `α_F : M ⟶ E_p(M)` followed by the Bockstein
comparison `E_p(M) / p ⟶ (H*(M / p), β)`. We call it the *Cartier map*: for the `p`-completed de
Rham complex of a smooth algebra with a Frobenius lift it is the inverse Cartier operator, which
motivates the name.

`M` is *of Cartier type* (Bhatt–Lurie–Mathew) if the Cartier map is an isomorphism. The
**Cartier criterion** says that then the saturation `M ⟶ Sat(M)` induces a quasi-isomorphism
`M / p ⟶ Sat(M) / p`. So for such `M` the cohomology of `M` modulo `p`, which for a de Rham complex
is algebraic de Rham cohomology in characteristic `p`, is computed by `Sat(M) / p`, and so by the
first finite quotient `W_1(Sat(M))`. More generally, for every `r ≥ 1` the cohomology of `M / pʳ`
is computed by `Sat(M) / pʳ` and by the finite quotient `W_r(Sat(M))`; these quotients are the
terms from which the saturated de Rham–Witt complex is built.

The proof follows Bhatt–Lurie–Mathew. Since the Bockstein comparison is a quasi-isomorphism, the
Cartier condition says that `α_F` is a quasi-isomorphism modulo `p`. The décalage `E_p` preserves
quasi-isomorphisms modulo `p`, and `E_p(α_F)` is `α_F` for `E_p(M)`, so every transition map of the
sequence `M ⟶ E_p(M) ⟶ E_p(E_p(M)) ⟶ ⋯` whose colimit is `Sat(M)` is a quasi-isomorphism modulo
`p`. Reduction modulo `p` and cohomology commute with sequential colimits, so the map from the first
term to the colimit is one too.

## Main definitions

* `TauCeti.DieudonneComplex.cartierMap`: the Cartier map `M / p ⟶ (H*(M / p), β)`,
  `[x] ↦ [F x]`.
* `TauCeti.DieudonneComplex.IsCartierType`: Dieudonné complexes of Cartier type.

## Main results

* `TauCeti.DieudonneComplex.isCartierType_iff_isIso_cartierMap`: a `p`-torsion-free Dieudonné
  complex is of Cartier type iff its Cartier map is an isomorphism of complexes.
* `TauCeti.DieudonneComplex.IsCartierType.quasiIso_quotSMulTopMap_toNormalizedDecalage`: for `M`
  of Cartier type, `α_F : M ⟶ E_p(M)` is a quasi-isomorphism modulo `p`.
* `TauCeti.DieudonneComplex.quasiIso_quotSMulTopMap_toSaturation_of_toDecalage`: if
  `α_F : M ⟶ E_p(M)` is a quasi-isomorphism modulo `p`, then so is the saturation `M ⟶ Sat(M)`.
* `TauCeti.DieudonneComplex.IsCartierType.quasiIso_quotSMulTopMap_toSaturation`: the Cartier
  criterion, `M / p ⟶ Sat(M) / p` is a quasi-isomorphism.
* `TauCeti.DieudonneComplex.IsCartierType.quasiIso_quotSMulTopMap_pow_succ_toSaturation` and
  (in the same namespace)
  `quasiIso_quotSMulTopMap_toSaturation_comp_quotSMulTopToVerschiebungQuotient`:
  `M / pʳ ⟶ Sat(M) / pʳ` and `M / pʳ ⟶ W_r(Sat(M))` are quasi-isomorphisms for every `r ≥ 1`.

## References

* B. Bhatt, J. Lurie, A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque 424 (2021),
  arXiv:1805.05501, §2.4: Definition 2.4.1, Theorem 2.4.2 and its proof, Proposition 2.4.5 and
  Corollary 2.4.6.
-/

public section

open CategoryTheory Limits CochainComplex HomologicalComplex

universe u

namespace TauCeti

namespace DieudonneComplex

variable {p : ℕ} (M : DieudonneComplex.{u} p) (hM : ∀ n, IsSMulRegular (M.X n) p)

section CartierMap

/-- The *Cartier map* `M / p ⟶ (H*(M / p), β)` of a `p`-torsion-free Dieudonné complex, sending the
class of `x` to the cohomology class of `F x`: the reduction modulo `p` of `α_F : M ⟶ E_p(M)`
followed by the Bockstein comparison `E_p(M) / p ⟶ (H*(M / p), β)`. -/
noncomputable def cartierMap :
    M.quotSMulTop p ⟶ bocksteinComplex M.toCochainComplex p hM :=
  quotSMulTopMap p (M.toNormalizedDecalage hM) ≫ quotSMulTopToBocksteinComplex hM

/-- The Cartier map is the reduction modulo `p` of `α_F` followed by the Bockstein comparison. -/
lemma quotSMulTopMap_toNormalizedDecalage_comp_quotSMulTopToBocksteinComplex :
    quotSMulTopMap p (M.toNormalizedDecalage hM) ≫ quotSMulTopToBocksteinComplex hM =
      M.cartierMap hM :=
  (rfl)

/-- The Cartier map sends the class of `x` to the cohomology class of the cocycle `F x` of
`M / p`. -/
@[simp]
lemma cartierMap_f_apply {n : ℤ} (x : M.X n) :
    ((M.cartierMap hM).f n).hom (((M.toQuotSMulTop p).f n).hom x) =
      ((M.quotSMulTop p).homologyπ n).hom
        ((normalizedDecalageToCycles p hM n).hom (((M.toNormalizedDecalage hM).f n).hom x)) := by
  rw [← quotSMulTopMap_toNormalizedDecalage_comp_quotSMulTopToBocksteinComplex, comp_f,
    AddCommGrpCat.comp_apply, quotSMulTopMap_f_apply, quotSMulTopToBocksteinComplex_f_apply]

variable {M hM} in
/-- The Cartier map is natural in morphisms of `p`-torsion-free Dieudonné complexes. -/
@[reassoc]
lemma cartierMap_naturality {N : DieudonneComplex.{u} p} (hN : ∀ n, IsSMulRegular (N.X n) p)
    (f : M ⟶ N) :
    M.cartierMap hM ≫ bocksteinComplexMap hM hN f.hom =
      quotSMulTopMap p f.hom ≫ N.cartierMap hN := by
  rw [← quotSMulTopMap_toNormalizedDecalage_comp_quotSMulTopToBocksteinComplex,
    ← quotSMulTopMap_toNormalizedDecalage_comp_quotSMulTopToBocksteinComplex, Category.assoc,
    ← quotSMulTopMap_comp_quotSMulTopToBocksteinComplex, ← quotSMulTopMap_comp_assoc,
    toNormalizedDecalage_naturality, quotSMulTopMap_comp_assoc]

end CartierMap

section IsCartierType

/-- A Dieudonné complex `M` is *of Cartier type* (Bhatt–Lurie–Mathew, Definition 2.4.1) if its terms
are `p`-torsion-free and the Frobenius induces an isomorphism of graded groups
`M / p ⟶ H*(M / p)`, `[x] ↦ [F x]`. -/
structure IsCartierType : Prop where
  /-- Multiplication by `p` is injective in every degree. -/
  isSMulRegular (n : ℤ) : IsSMulRegular (M.X n) p
  /-- The Cartier map `[x] ↦ [F x]` is bijective in every degree. -/
  bijective_cartierMap (n : ℤ) : Function.Bijective ((M.cartierMap isSMulRegular).f n).hom

/-- A `p`-torsion-free Dieudonné complex is of Cartier type iff its Cartier map is an isomorphism
of complexes. -/
lemma isCartierType_iff_isIso_cartierMap : M.IsCartierType ↔ IsIso (M.cartierMap hM) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hM, fun n ↦ ?_⟩⟩
  · have (n : ℤ) : IsIso ((M.cartierMap hM).f n) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (h.bijective_cartierMap n)
    exact Hom.isIso_of_components _
  · exact ConcreteCategory.bijective_of_isIso ((M.cartierMap hM).f n)

variable {M}

namespace IsCartierType

variable (hC : M.IsCartierType)
include hC

/-- The Cartier map of a Dieudonné complex of Cartier type is an isomorphism of complexes. -/
lemma isIso_cartierMap : IsIso (M.cartierMap hC.isSMulRegular) :=
  (isCartierType_iff_isIso_cartierMap M hC.isSMulRegular).1 hC

/-- For a Dieudonné complex of Cartier type, `α_F : M ⟶ E_p(M)` is a quasi-isomorphism modulo `p`
(Bhatt–Lurie–Mathew, proof of Theorem 2.4.2). -/
lemma quasiIso_quotSMulTopMap_toNormalizedDecalage :
    QuasiIso (quotSMulTopMap p (M.toNormalizedDecalage hC.isSMulRegular)) := by
  have := hC.isIso_cartierMap
  rw [← quasiIso_iff_comp_right _ (quotSMulTopToBocksteinComplex hC.isSMulRegular),
    quotSMulTopMap_toNormalizedDecalage_comp_quotSMulTopToBocksteinComplex]
  infer_instance

end IsCartierType

end IsCartierType

section Criterion

variable {M}

/-- If `α_F : N ⟶ E_p(N)` is a quasi-isomorphism modulo `p`, then so is `α_F` for `E_p(N)`, which
is `E_p(α_F)`. -/
private lemma quasiIso_quotSMulTopMap_toDecalage_decalage {N : DieudonneComplex.{u} p}
    (hN : ∀ n, IsSMulRegular (N.X n) p) (h : QuasiIso (quotSMulTopMap p (N.toDecalage hN).hom)) :
    QuasiIso (quotSMulTopMap p ((N.decalage hN).toDecalage (isSMulRegular_decalage hN)).hom) := by
  rw [← decalageMap_toDecalage, decalageMap_hom]
  exact quasiIso_quotSMulTopMap_normalizedDecalageMap hN (isSMulRegular_decalage hN) _

/-- If `α_F : M ⟶ E_p(M)` is a quasi-isomorphism modulo `p`, then so is every transition map of
the sequence `M ⟶ E_p(M) ⟶ E_p(E_p(M)) ⟶ ⋯` of iterated décalages. -/
private lemma quasiIso_quotSMulTopMap_decalageSequence_map
    [QuasiIso (quotSMulTopMap p (M.toDecalage hM).hom)] (k : ℕ) :
    QuasiIso (quotSMulTopMap p ((M.decalageSequence hM).map (homOfLE (Nat.le_succ k))).hom) := by
  rw [decalageSequence_map_succ]
  -- The goals below match the hypotheses by the defining equations `iteratedDecalage_zero` and
  -- `iteratedDecalage_succ`, which `rw` cannot apply because the regularity proof in each goal
  -- depends on the iterated décalage.
  induction k with
  | zero => assumption
  | succ k ih => exact quasiIso_quotSMulTopMap_toDecalage_decalage _ ih

/-- If `α_F : M ⟶ E_p(M)` is a quasi-isomorphism modulo `p`, then so is the saturation
`M ⟶ Sat(M)` (Bhatt–Lurie–Mathew, proof of Theorem 2.4.2). -/
theorem quasiIso_quotSMulTopMap_toSaturation_of_toDecalage
    (h : QuasiIso (quotSMulTopMap p (M.toDecalage hM).hom)) :
    QuasiIso (quotSMulTopMap p M.toSaturation.hom) := by
  -- `M ⟶ Sat(M)` is the leg at `0` of the colimit of the iterated décalages, and reduction modulo
  -- `p` commutes with this colimit.
  let G := M.decalageSequence hM ⋙ forget p
  -- The reduced diagram and cocone are unfolded to `quotSMulTopMap` by the `simps` lemmas with
  -- `dsimp`: `simp` cannot rewrite them, as the homology instances in `QuasiIso` depend on them.
  have hι := quasiIso_ι_of_isColimit_of_quasiIso_map_succ (m := 0)
    (isColimitMapCoconeQuotSMulTopFunctor p (colimit.isColimit G)) fun k _ ↦ by
      dsimp only [G, Functor.comp_obj, Functor.comp_map, quotSMulTopFunctor_obj,
        quotSMulTopFunctor_map, forget_obj, forget_map]
      exact quasiIso_quotSMulTopMap_decalageSequence_map hM k
  dsimp only [Functor.mapCocone_pt, Functor.mapCocone_ι_app, quotSMulTopFunctor_obj,
    quotSMulTopFunctor_map, colimit.cocone_x, colimit.cocone_ι] at hι
  have : IsIso (quotSMulTopMap p (M.saturationForgetIsoColimit hM).hom) := by
    rw [← quotSMulTopFunctor_map]
    exact Functor.map_isIso _ _
  rw [← quasiIso_iff_comp_right _ (quotSMulTopMap p (M.saturationForgetIsoColimit hM).hom),
    ← quotSMulTopMap_comp, toSaturation_hom_comp_saturationForgetIsoColimit_hom]
  exact hι

namespace IsCartierType

variable (hC : M.IsCartierType)
include hC

/-- **The Cartier criterion** (Bhatt–Lurie–Mathew, Theorem 2.4.2). For a Dieudonné complex `M` of
Cartier type, the saturation `M ⟶ Sat(M)` induces a quasi-isomorphism `M / p ⟶ Sat(M) / p`. -/
theorem quasiIso_quotSMulTopMap_toSaturation : QuasiIso (quotSMulTopMap p M.toSaturation.hom) :=
  have : QuasiIso (quotSMulTopMap p (M.toDecalage hC.isSMulRegular).hom) := by
    rw [toDecalage_hom]
    exact hC.quasiIso_quotSMulTopMap_toNormalizedDecalage
  quasiIso_quotSMulTopMap_toSaturation_of_toDecalage hC.isSMulRegular this

/-- For a Dieudonné complex `M` of Cartier type, the saturation `M ⟶ Sat(M)` induces a
quasi-isomorphism `M / pʳ ⟶ Sat(M) / pʳ` for every `r ≥ 1`. -/
theorem quasiIso_quotSMulTopMap_pow_succ_toSaturation (r : ℕ) :
    QuasiIso (quotSMulTopMap (p ^ (r + 1)) M.toSaturation.hom) :=
  quasiIso_quotSMulTopMap_pow_succ _ hC.isSMulRegular M.isSaturated_saturation.isSMulRegular
    hC.quasiIso_quotSMulTopMap_toSaturation r

/-- For a Dieudonné complex `M` of Cartier type, the composite `M / pʳ ⟶ Sat(M) / pʳ ⟶ W_r(Sat(M))`
of the reduction of the saturation and the projection to the finite Verschiebung quotient is a
quasi-isomorphism for every `r ≥ 1`. -/
theorem quasiIso_quotSMulTopMap_toSaturation_comp_quotSMulTopToVerschiebungQuotient (r : ℕ) :
    QuasiIso (quotSMulTopMap (p ^ (r + 1)) M.toSaturation.hom ≫
      M.isSaturated_saturation.quotSMulTopToVerschiebungQuotient (r + 1)) :=
  have := hC.quasiIso_quotSMulTopMap_pow_succ_toSaturation r
  inferInstance

end IsCartierType

end Criterion

end DieudonneComplex

end TauCeti
