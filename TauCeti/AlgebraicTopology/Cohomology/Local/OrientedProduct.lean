/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import TauCeti.AlgebraicTopology.Cohomology.Local.Product
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Cross
public import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.AlgebraicTopology.Cohomology.CrossProduct

/-!
# Products of oriented local cohomology generators

Let `E` and `F` be finite-dimensional real normed spaces of dimensions `p` and `q`. Integral local
cohomology and homology at the origin are taken with chain coefficients `ULift ℤ`, the convention
of local orientations, and products of classes use the identification
`ULift ℤ ⊗ ULift ℤ ≅ ULift ℤ` by multiplication (`ModuleCat.uliftTensorSelfIso`) as the diagonal of
the chain coefficients. This file computes the product `pr₁^* g₁ ⌣ pr₂^* g₂`
(`TauCeti.complZeroPairCross`) of the generators of `Hᵖ(E, E ∖ {0}; ℤ)` and `H^q(F, F ∖ {0}; ℤ)`
selected by orientations of `E` and `F`.

* **The Kronecker pairing.** For classes `a ∈ Hᵖ(E, E ∖ {0}; ℤ, A)` and `b ∈ H^q(F, F ∖ {0}; ℤ, B)`
  with arbitrary cochain values and a pairing `μ : A ⊗ B ⟶ L`, the product of `a` and `b` evaluates
  on the local cross product `z × z'` (`TauCeti.localHomologyCross`) of classes
  `z ∈ Hₚ(E, E ∖ {0}; ℤ)` and `z' ∈ H_q(F, F ∖ {0}; ℤ)` to `μ (⟨a, z⟩ ⊗ ⟨b, z'⟩)`
  (`TauCeti.singularKronecker_complZeroPairCross_localHomologyCross`). The proof embeds `E` and `F`
  openly into Hausdorff spaces, spheres in positive dimension
  (`TauCeti.exists_isOpenEmbedding_span_singularHomologyπ_eq_top`), where `z` and `z'` are
  multiples of images of absolute classes `x` and `y`. There the local cross product is
  the image of the homology cross product `x × y`
  (`TauCeti.localHomologyCross_singularHomologyπ_tmul`),
  and the Kronecker pairing of the cup product of pullbacks along the projections with `x × y` is
  the product of the pairings
  (`TopCat.singularKronecker_singularRelativeCupPullback_fst_snd_of_map_eq_singularHomologyCross`).
* **The sign.** For orientations `ω₁` of `E` and `ω₂` of `F`, of dimensions `m + 1` and `n + 1`, the
  product of the selected generators is `(-1) ^ ((m + 1) (n + 1))` times the generator selected by
  the product orientation `ω₁.prod ω₂`, which lists a basis of `E` before one of `F`
  (`Orientation.complZeroPairCross_localCohomologyClass`). The local cross product of the selected
  local orientations is the same sign times the local orientation of `ω₁.prod ω₂`
  (`TauCeti.localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod`), and the
  generators pair to one with the local orientations, so this is the Kronecker pairing above.

These are the fibre values of the product of the integral Thom classes of two oriented vector
bundles, which give the Whitney product formulas for integral Thom and Euler classes
(`TauCeti.VectorBundleOrientation.thomClass_prod`,
`TauCeti.VectorBundleOrientation.eulerClass_prod`).

## Main results

* `TauCeti.singularKronecker_complZeroPairCross_localHomologyCross`: the Kronecker pairing of the
  product of local classes with the local cross product of local homology classes.
* `Orientation.complZeroPairCross_localCohomologyClass`: the product of the generators selected by
  two orientations is the Koszul sign times the generator selected by the product orientation.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2 (cross products and the Kronecker pairing) and Section 3.3 (local orientations).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and §10 (the cross product of fibre generators).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module Set

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TauCeti

/-- A finite-dimensional real normed space `V` embeds openly into a Hausdorff space with a class of
homology with coefficients `ULift ℤ`, in degree `dim V`, mapping to a generator of the local
homology at the image of `0`: the class with coefficients `ℤ` given by
`TauCeti.exists_isOpenEmbedding_span_singularHomologyπ_eq_top`, read with coefficients `ULift ℤ`. -/
private theorem exists_isOpenEmbedding_span_singularHomologyπ_uliftInt_eq_top (V : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (e : C(V, M)),
      Topology.IsOpenEmbedding e ∧
      ∃ μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ))
          (finrank ℝ V) : ModuleCat.{0} ℤ),
        Submodule.span ℤ {((TopPair.ofSubset ({e 0}ᶜ : Set (TopCat.of M))).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (finrank ℝ V) μ)} = ⊤ := by
  obtain ⟨M, _, _, e, he, μ, hμ⟩ := exists_isOpenEmbedding_span_singularHomologyπ_eq_top (K := ℤ) V
  refine ⟨M, inferInstance, inferInstance, e, he, (uliftIntHomologyIso (TopCat.of M) _).inv μ, ?_⟩
  -- Changing coefficients to `ℤ` is a linear equivalence carrying the image of the class to `π μ`.
  have hπ := TopPair.uliftIntSingularHomologyIso_hom_singularHomologyπ_apply
    (TopPair.ofSubset ({e 0}ᶜ : Set (TopCat.of M))) (finrank ℝ V)
    ((uliftIntHomologyIso (TopCat.of M) _).inv μ)
  -- `erw`: the ambient space of the pair is `TopCat.of M` only after unfolding `TopPair.ofSubset`.
  erw [Iso.inv_hom_id_apply] at hπ
  rw [← ((TopPair.ofSubset ({e 0}ᶜ : Set (TopCat.of M))).uliftIntSingularHomologyIso
      (finrank ℝ V)).toLinearEquiv.span_singleton_apply_eq_top_iff, Iso.toLinearEquiv_apply, hπ]
  exact hμ

/-- **The Kronecker pairing of a product of local classes at points carrying absolute classes.**
For classes `a ∈ Hᵖ(M₁, M₁ ∖ {x₁}; ℤ, A)` and `b ∈ H^q(M₂, M₂ ∖ {x₂}; ℤ, B)`, and absolute classes
`α ∈ Hₚ(M₁; ℤ)` and `β ∈ H_q(M₂; ℤ)`, the relative cup product `pr₁^* a ⌣ pr₂^* b` evaluates on the
local cross product of the images of `α` and `β` to `μ (⟨a, α⟩ ⊗ ⟨b, β⟩)`. -/
private theorem singularKronecker_singularRelativeCupPullback_localHomologyCross
    {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂] [T1Space M₁] [T1Space M₂]
    (x₁ : M₁) (x₂ : M₂) {A B L : ModuleCat.{0} ℤ} (μ : A ⊗ B ⟶ L) {p q : ℕ}
    (a : (TopPair.ofSubset ({x₁}ᶜ : Set (TopCat.of M₁))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ A p)
    (b : (TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of M₂))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ B q)
    (α : ((TopCat.toSSet.obj (TopCat.of M₁)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) p :
      ModuleCat.{0} ℤ))
    (β : ((TopCat.toSSet.obj (TopCat.of M₂)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) q :
      ModuleCat.{0} ℤ)) :
    (TopPair.ofSubset ({(x₁, x₂)}ᶜ : Set (TopCat.of (M₁ × M₂)))).singularKronecker ℤ (p + q)
        (TopCat.singularRelativeCupPullback ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv μ
          (CartesianMonoidalCategory.fst (TopCat.of M₁) (TopCat.of M₂))
          (CartesianMonoidalCategory.snd (TopCat.of M₁) (TopCat.of M₂)) isOpen_compl_singleton
          isOpen_compl_singleton (compl_singleton_prod_subset x₁ x₂) p q (p + q) rfl a b)
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (singleton_prod_singleton.ge : ({(x₁, x₂)} : Set (M₁ × M₂)) ⊆ {x₁} ×ˢ {x₂}) (p + q)
          (localHomologyCross {x₁} {x₂} p q
            ((TopPair.ofSubset ({x₁}ᶜ : Set (TopCat.of M₁))).singularHomologyπ
                (ModuleCat.of ℤ (ULift.{0} ℤ)) p α ⊗ₜ
              (TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of M₂))).singularHomologyπ
                (ModuleCat.of ℤ (ULift.{0} ℤ)) q β))) =
      μ ((TopPair.ofSubset ({x₁}ᶜ : Set (TopCat.of M₁))).singularKronecker ℤ p a
          ((TopPair.ofSubset ({x₁}ᶜ : Set (TopCat.of M₁))).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) p α) ⊗ₜ
        (TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of M₂))).singularKronecker ℤ q b
          ((TopPair.ofSubset ({x₂}ᶜ : Set (TopCat.of M₂))).singularHomologyπ
            (ModuleCat.of ℤ (ULift.{0} ℤ)) q β)) := by
  -- The local cross product of the images of `α` and `β` is the image of the class `c` below,
  -- which the diagonal `ULift ℤ ⟶ ULift ℤ ⊗ ULift ℤ` carries to the cross product `α × β`.
  have hc : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).map
      (ModuleCat.uliftTensorSelfIso ℤ).inv).app (TopCat.of M₁ ⊗ TopCat.of M₂)
      ((uliftIntHomologyIso (TopCat.of M₁ ⊗ TopCat.of M₂) (p + q)).inv
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M₁) (TopCat.of M₂) p q (p + q) rfl
          ((uliftIntHomologyIso (TopCat.of M₁) p).hom α)
          ((uliftIntHomologyIso (TopCat.of M₂) q).hom β))) =
      TopCat.singularHomologyCross (TopCat.of M₁) (TopCat.of M₂) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) p q (p + q) rfl (α ⊗ₜ β) := by
    rw [singularHomologyCrossBilinear_uliftIntHomologyIso_hom]
    -- `erw`: the homology of `TopCat.of M₁ ⊗ TopCat.of M₂` with coefficients `ULift ℤ` is the
    -- target of the singular cross product only after unfolding `singularHomologyFunctor`.
    erw [Iso.hom_inv_id_apply]
    exact Iso.hom_inv_id_apply (((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).mapIso
      (ModuleCat.uliftTensorSelfIso ℤ)).app (TopCat.of M₁ ⊗ TopCat.of M₂)) _
  refine Eq.trans ?_
    (TopCat.singularKronecker_singularRelativeCupPullback_fst_snd_of_map_eq_singularHomologyCross
      _ _ isOpen_compl_singleton isOpen_compl_singleton (compl_singleton_prod_subset x₁ x₂) _ μ rfl
      a b α β _ hc)
  rw [localHomologyCross_singularHomologyπ_tmul]
  congr 1
  exact singularHomologyπ_localHomologyRestriction_apply (M := M₁ × M₂) _
    singleton_prod_singleton.ge (p + q) _

/-- **The Kronecker pairing of a product of local classes with a local cross product.** Let `E` and
`F` be finite-dimensional real normed spaces of dimensions `p` and `q`. For classes
`a ∈ Hᵖ(E, E ∖ {0}; ℤ, A)` and `b ∈ H^q(F, F ∖ {0}; ℤ, B)`, with chain coefficients `ULift ℤ`,
arbitrary cochain values and a pairing `μ : A ⊗ B ⟶ L`, and local homology classes
`z ∈ Hₚ(E, E ∖ {0}; ℤ)` and `z' ∈ H_q(F, F ∖ {0}; ℤ)`, the product `pr₁^* a ⌣ pr₂^* b`
(`TauCeti.complZeroPairCross`, along the multiplication of `ULift ℤ`) evaluates on the local cross
product `z × z'` (`TauCeti.localHomologyCross`), read at the origin of `E × F`, to
`μ (⟨a, z⟩ ⊗ ⟨b, z'⟩)`. -/
theorem singularKronecker_complZeroPairCross_localHomologyCross {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {A B L : ModuleCat.{0} ℤ} (μ : A ⊗ B ⟶ L) {p q : ℕ} (hp : finrank ℝ E = p)
    (hq : finrank ℝ F = q)
    (a : (TopPair.ofSubset (X := TopCat.of E) ({0}ᶜ : Set E)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ A p)
    (b : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ B q)
    (z : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set E) p)
    (z' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set F) q) :
    (TopPair.ofSubset (X := TopCat.of (E × F)) ({0}ᶜ : Set (E × F))).singularKronecker ℤ (p + q)
        (complZeroPairCross ℤ E F (ModuleCat.uliftTensorSelfIso ℤ).inv μ p q (p + q) rfl a b)
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
          (singleton_prod_singleton.ge : ({0} : Set (E × F)) ⊆ {0} ×ˢ {0}) (p + q)
          (localHomologyCross {0} {0} p q (z ⊗ₜ z'))) =
      μ ((TopPair.ofSubset (X := TopCat.of E) ({0}ᶜ : Set E)).singularKronecker ℤ p a z ⊗ₜ
        (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularKronecker ℤ q b z') := by
  subst hp hq
  obtain ⟨M₁, _, _, e₁, he₁, μ₁, hμ₁⟩ :=
    exists_isOpenEmbedding_span_singularHomologyπ_uliftInt_eq_top E
  obtain ⟨M₂, _, _, e₂, he₂, μ₂, hμ₂⟩ :=
    exists_isOpenEmbedding_span_singularHomologyπ_uliftInt_eq_top F
  have hiso₁ := TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_singleton
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := A) (f := TopCat.ofHom e₁) he₁ 0
    (Module.finrank ℝ E)
  have hiso₂ := TopCat.isIso_singularCohomologyMap_ofSubsetMap_compl_singleton
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := B) (f := TopCat.ofHom e₂) he₂ 0
    (Module.finrank ℝ F)
  obtain ⟨a, rfl⟩ := (@asIso _ _ _ _ _ hiso₁).toLinearEquiv.surjective a
  obtain ⟨b, rfl⟩ := (@asIso _ _ _ _ _ hiso₂).toLinearEquiv.surjective b
  simp only [Iso.toLinearEquiv_apply, asIso_hom]
  rw [complZeroPairCross_singularCohomologyMap_ofSubsetMap ℤ _ μ he₁.injective he₂.injective]
  refine (ConcreteCategory.congr_hom (TopPair.singularKronecker_naturality _ ℤ _ _) _).trans ?_
  rw [TopPair.singularKronecker_naturality, ConcreteCategory.comp_apply,
    TopPair.singularKronecker_naturality, ConcreteCategory.comp_apply]
  have hf₁ : e₁ ⁻¹' {e₁ 0} ⊆ {0} := fun v hv ↦ he₁.injective hv
  have hf₂ : e₂ ⁻¹' {e₂ 0} ⊆ {0} := fun v hv ↦ he₂.injective hv
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1
    (hμ₁.ge (Submodule.mem_top (x := localHomologyMap (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) e₁ hf₁ (Module.finrank ℝ E) z)))
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.1
    (hμ₂.ge (Submodule.mem_top (x := localHomologyMap (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) e₂ hf₂ (Module.finrank ℝ F) z')))
  have hfg : ⇑(e₁.prodMap e₂) ⁻¹' {e₁.prodMap e₂ 0} ⊆ ({0} : Set (E × F)) :=
    fun _ hv ↦ (he₁.injective.prodMap he₂.injective) hv
  have hP : ({e₁.prodMap e₂ 0} : Set (M₁ × M₂)) ⊆ {e₁ 0} ×ˢ {e₂ 0} :=
    singleton_subset_iff.2 ⟨rfl, rfl⟩
  rw [← localHomologyMap_def _ (e₁.prodMap e₂) hfg,
    ← localHomologyRestriction_localHomologyCross_localHomologyMap_tmul e₁ e₂ hf₁ hf₂ hP hfg,
    ← localHomologyMap_def _ e₁ hf₁, ← localHomologyMap_def _ e₂ hf₂]
  simp only [ConcreteCategory.comp_apply]
  rw [← hc₁, ← hc₂, TensorProduct.smul_tmul_smul, LinearMap.map_smul, LinearMap.map_smul]
  refine (LinearMap.map_smul _ (c₁ * c₂) _).trans ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, TensorProduct.smul_tmul_smul, LinearMap.map_smul]
  exact congrArg _ (singularKronecker_singularRelativeCupPullback_localHomologyCross
    (e₁ 0) (e₂ 0) μ a b μ₁ μ₂)

end TauCeti

namespace Orientation

open TauCeti

/-- **The product of oriented local cohomology generators.** For orientations `ω₁` and `ω₂` of
real normed spaces `E` and `F` of dimensions `m + 1` and `n + 1`, the product
`pr₁^* g₁ ⌣ pr₂^* g₂` (`TauCeti.complZeroPairCross`, along the multiplication of `ULift ℤ`) of the
integral local cohomology generators `g₁` and `g₂` they select is `(-1) ^ ((m + 1) (n + 1))` times
the generator selected by the product orientation `ω₁.prod ω₂`, which lists a basis of `E` before
one of `F`. -/
theorem complZeroPairCross_localCohomologyClass {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {m n : ℕ} (ω₁ : Orientation ℝ E (Fin (m + 1)))
    (ω₂ : Orientation ℝ F (Fin (n + 1))) (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1) :
    complZeroPairCross ℤ E F (ModuleCat.uliftTensorSelfIso ℤ).inv
        (ModuleCat.uliftTensorSelfIso ℤ).hom (m + 1) (n + 1) (m + 1 + n + 1) rfl
        (ω₁.localCohomologyClass hE) (ω₂.localCohomologyClass hF) =
      (-1 : ℤ) ^ ((m + 1) * (n + 1)) •
        (ω₁.prod ω₂ hE hF).localCohomologyClass (n := m + 1 + n)
          (finrank_prod_eq_succ hE hF rfl) := by
  refine (ω₁.prod ω₂ hE hF).localCohomology_ext (n := m + 1 + n) (finrank_prod_eq_succ hE hF rfl) ?_
  have hlo : ((ω₁.prod ω₂ hE hF).localOrientation (n := m + 1 + n)
      (finrank_prod_eq_succ hE hF rfl)).val =
      (-1 : ℤ) ^ ((m + 1) * (n + 1)) • localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_prod_singleton.ge : ({0} : Set (E × F)) ⊆ {0} ×ˢ {0}) (m + 1 + (n + 1))
        (localHomologyCross {0} {0} (m + 1) (n + 1)
          ((ω₁.localOrientation hE).val ⊗ₜ (ω₂.localOrientation hF).val)) := by
    rw [localHomologyRestriction_localHomologyCross_eq_neg_one_pow_smul_prod hE hF,
      LocalOrientation.prod_localOrientation, finCongr_refl, Orientation.reindex_refl,
      Equiv.refl_apply, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [map_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply,
    kronecker_localCohomologyClass, hlo, map_zsmul]
  refine congrArg _
    ((singularKronecker_complZeroPairCross_localHomologyCross _ hE hF _ _ _ _).trans ?_)
  rw [kronecker_localCohomologyClass, kronecker_localCohomologyClass]
  exact (ModuleCat.uliftTensorSelfIso_hom_tmul ℤ 1 1).trans (ULift.ext (mul_one _))

end Orientation
