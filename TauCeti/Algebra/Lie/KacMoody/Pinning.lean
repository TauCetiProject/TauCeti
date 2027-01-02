/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Functoriality
public import TauCeti.Algebra.Lie.KacMoody.RootSpace
import TauCeti.Algebra.Lie.KacMoody.CartanInjective
import TauCeti.Algebra.Lie.Presentation.Serre.FiniteType
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Transport

/-!
# Pinned Lie algebras and the isomorphism theorem

Let `R` be a realization of an integral matrix `A` in a vector space `H` over a field `K` of
characteristic zero. A *pinning* of a Lie algebra `L` along `R` consists of an injective linear map
`φ : H → L` and of families `E` and `F` in `L` that satisfy the relations of the Kac–Moody algebra
of `R` and, together with the image of `φ`, generate `L`. The model is a split reductive Lie
algebra: `H` is a splitting Cartan subalgebra, `R` consists of the simple coroots and the simple
roots, and `E i`, `F i` are opposite simple root vectors with `⁅E i, F i⁆` the simple coroot. The
centre of `L` may be nonzero, so the simple coroots need not span `H`.

When `A` is a Cartan matrix of finite type, a pinned Lie algebra is presented by the Chevalley and
Serre relations. The kernel of the map from the presented algebra to `L` meets the derived algebra
trivially, by the semisimple case, so it is central. The centre of the presented algebra lies in
`H`, on which the map is injective.

This gives the **isomorphism theorem**: an isomorphism between two realizations, that is, a
bijection of the nodes and a linear equivalence of the Cartan spaces matching simple coroots and
simple roots, extends uniquely to an isomorphism between the pinned Lie algebras that matches the
raising generators. Conversely, if both matrices have diagonal entries `2`, every isomorphism that
matches the Cartan spaces and the raising generators comes from an isomorphism of realizations; this
does not need finite type.

The semisimple case, where the simple coroots span the Cartan subalgebra, is
`LieAlgebra.Basis.serreLiftEquiv` and `LieAlgebra.Basis.lieEquivOfCartanMatrixEq` in
`TauCeti/Algebra/Lie/Presentation/Serre/Injective.lean`. The construction here follows it: two
presentations of the same algebra are composed. It extends it to the full Cartan space, on which the
simple coroots need not span, and to bijections of the nodes.

## Main definitions

* `TauCeti.KacMoody.IsPinning`: pinnings of a Lie algebra along a realization.
* `TauCeti.KacMoody.IsPinning.presentationEquiv`: the presentation of a pinned Lie algebra of finite
  type.
* `TauCeti.KacMoody.IsPinning.lieEquiv`: the isomorphism of pinned Lie algebras extending an
  isomorphism of realizations.

## Main results

* `TauCeti.KacMoody.SatisfiesRelations.lift_injective`: in finite type, the homomorphism out of the
  presented algebra is injective as soon as it is injective on `H`.
* `TauCeti.KacMoody.IsPinning.neg_swap`: the opposite pinning, with the raising and lowering
  generators exchanged.
* `TauCeti.KacMoody.IsPinning.finiteDimensional`: a Lie algebra with a pinning of finite type is
  finite-dimensional if its Cartan space is.
* `TauCeti.KacMoody.IsPinning.range_serreLift_eq_derivedSeries`: the raising and lowering generators
  generate the derived algebra.
* `TauCeti.KacMoody.IsPinning.mem_map_rootSpace_iff`: the weight spaces of a pinned Lie algebra are
  the images of the root spaces of the presented algebra.
* `TauCeti.KacMoody.IsPinning.center_toSubmodule_eq_map_cartanCenter`,
  `TauCeti.KacMoody.IsPinning.finrank_center_add_card`: the centre of a pinned Lie algebra and its
  dimension.
* `TauCeti.KacMoody.IsPinning.eq_negative`: the lowering generators are determined by `φ` and the
  raising generators.
* `TauCeti.KacMoody.IsPinning.equiv_ext`: an isomorphism out of a pinned Lie algebra is determined
  by its values on the image of `φ` and on the raising generators.
* `TauCeti.KacMoody.IsPinning.existsUnique_lieHom`: a homomorphism out of a pinned Lie algebra of
  finite type is given by a linear map on `H` that matches simple coroots and simple roots.
* `TauCeti.KacMoody.IsPinning.existsUnique_lieEquiv`: the isomorphism theorem.
* `TauCeti.KacMoody.IsPinning.exists_iso_of_lieEquiv`: for matrices with diagonal entries `2`, an
  isomorphism of pinned Lie algebras matching the Cartan spaces and the raising generators comes
  from an isomorphism of realizations.
* `TauCeti.KacMoody.IsPinning.exists_lieEquiv_eq`: if moreover the first matrix is of finite type,
  it is the isomorphism `TauCeti.KacMoody.IsPinning.lieEquiv` of that isomorphism of realizations.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  §14.2 and §18.4
* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §§1.1–1.3 and Proposition 1.6
-/

public section

open LieAlgebra

namespace TauCeti.KacMoody

variable {I J J' K H H' H'' L L' L'' : Type*} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup H'] [Module K H'] [AddCommGroup H''] [Module K H'']
  [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L'] [LieRing L''] [LieAlgebra K L'']
  {A : Matrix I I ℤ} {B : Matrix J J ℤ} {C : Matrix J' J' ℤ}

/-- A *pinning* of a Lie algebra `L` along a realization `R` with ambient space `H`: an injective
linear map `φ : H → L` and families `E`, `F` in `L` satisfying the relations of the Kac–Moody
algebra of `R` and generating `L` together with the image of `φ`. -/
structure IsPinning (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (φ : H →ₗ[K] L)
    (E F : I → L) : Prop extends SatisfiesRelations R φ E F where
  /-- The ambient space of the realization embeds in the Lie algebra. -/
  injective : Function.Injective φ
  /-- The Lie algebra is generated by the pinning. -/
  lieSpan_eq_top :
    LieSubalgebra.lieSpan K L (Set.range φ ∪ Set.range E ∪ Set.range F) = ⊤

variable {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {S : CartanRealization (B.map (Int.cast : ℤ → K)) H'}
  {T : CartanRealization (C.map (Int.cast : ℤ → K)) H''}
  {φ : H →ₗ[K] L} {E F : I → L} {φ' : H' →ₗ[K] L'} {E' F' : J → L'}
  {φ'' : H'' →ₗ[K] L''} {E'' F'' : J' → L''}

/-- The generators of the presented algebra are a pinning whenever its Cartan elements are
faithful. -/
theorem isPinning_generators (hinj : Function.Injective (cartanElement R)) :
    IsPinning R (cartanElement R) (positiveGenerator R) (negativeGenerator R) where
  toSatisfiesRelations := satisfiesRelations_generators R
  injective := hinj
  lieSpan_eq_top := lieSpan_generators_eq_top R

namespace IsPinning

/-- Pinnings are carried along isomorphisms of Lie algebras. -/
theorem map (h : IsPinning R φ E F) (g : L ≃ₗ⁅K⁆ L') :
    IsPinning R ((g : L →ₗ[K] L') ∘ₗ φ) (g ∘ E) (g ∘ F) where
  toSatisfiesRelations := h.toSatisfiesRelations.map (g : L →ₗ⁅K⁆ L')
  injective := g.injective.comp h.injective
  lieSpan_eq_top := by
    have hg := congrArg (LieSubalgebra.map (g : L →ₗ⁅K⁆ L')) h.lieSpan_eq_top
    rw [LieSubalgebra.map_lieSpan, ← LieHom.range_eq_map,
      (LieHom.range_eq_top (g : L →ₗ⁅K⁆ L')).2 g.surjective, Set.image_union, Set.image_union,
      ← Set.range_comp, ← Set.range_comp, ← Set.range_comp] at hg
    simpa using hg

open scoped Pointwise in
/-- **The opposite pinning.** Negating the embedding of the Cartan space and exchanging the raising
and lowering generators with a sign gives a pinning along the same realization. -/
theorem neg_swap (h : IsPinning R φ E F) : IsPinning R (-φ) (-F) (-E) where
  toSatisfiesRelations := h.toSatisfiesRelations.neg_swap
  injective := neg_injective.comp h.injective
  lieSpan_eq_top := by
    have hs : Set.range ⇑(-φ) ∪ Set.range (-F) ∪ Set.range (-E) =
        -(Set.range φ ∪ Set.range E ∪ Set.range F) := by
      rw [LinearMap.coe_neg, ← Set.neg_range', ← Set.neg_range', ← Set.neg_range', Set.union_neg,
        Set.union_neg, Set.union_right_comm]
    rw [hs, LieSubalgebra.lieSpan_neg, h.lieSpan_eq_top]

/-- A pinning along `S` is a pinning along every realization isomorphic to `S`, after renumbering
the raising and lowering generators. -/
theorem comp_iso [CharZero K] (h : IsPinning S φ' E' F') (e : R.Iso S) :
    IsPinning R (φ' ∘ₗ e.toLinearEquiv) (E' ∘ e.indexEquiv) (F' ∘ e.indexEquiv) where
  toSatisfiesRelations := h.toSatisfiesRelations.comp_iso e
  injective := h.injective.comp e.toLinearEquiv.injective
  lieSpan_eq_top := by
    rw [e.indexEquiv.surjective.range_comp, e.indexEquiv.surjective.range_comp, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, e.toLinearEquiv.surjective.range_comp, h.lieSpan_eq_top]

/-- The raising generators of a pinning are nonzero. -/
theorem positive_ne_zero (h : IsPinning R φ E F) (i : I) : E i ≠ 0 := fun h0 ↦
  R.coroot_linearIndependent.ne_zero i <| h.injective <| by
    rw [← h.lie_positive_negative_self, h0, zero_lie, map_zero]

/-- The lowering generators of a pinning are nonzero. -/
theorem negative_ne_zero (h : IsPinning R φ E F) (i : I) : F i ≠ 0 := fun h0 ↦
  R.coroot_linearIndependent.ne_zero i <| h.injective <| by
    rw [← h.lie_positive_negative_self, h0, lie_zero, map_zero]

/-- The homomorphism from the presented algebra to a pinned Lie algebra is surjective. -/
theorem lift_surjective (h : IsPinning R φ E F) :
    Function.Surjective (lift h.toSatisfiesRelations) := by
  rw [← LieHom.range_eq_top, eq_top_iff, ← h.lieSpan_eq_top, LieSubalgebra.lieSpan_le]
  rintro _ ((⟨x, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact ⟨cartanElement R x, lift_cartanElement _ x⟩
  · exact ⟨positiveGenerator R i, lift_positiveGenerator _ i⟩
  · exact ⟨negativeGenerator R i, lift_negativeGenerator _ i⟩

/-- Two homomorphisms out of a pinned Lie algebra that agree on the pinning are equal. -/
theorem hom_ext (h : IsPinning R φ E F) {f g : L →ₗ⁅K⁆ L'} (hφ : ∀ x, f (φ x) = g (φ x))
    (hE : ∀ i, f (E i) = g (E i)) (hF : ∀ i, f (F i) = g (F i)) : f = g := by
  have hcomp : f.comp (lift h.toSatisfiesRelations) = g.comp (lift h.toSatisfiesRelations) :=
    KacMoody.hom_ext (by simpa using hφ) (by simpa using hE) (by simpa using hF)
  refine LieHom.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := h.lift_surjective x
  exact DFunLike.congr_fun hcomp y

/-- The linear equivalence of Cartan spaces underlying an isomorphism of pinned Lie algebras. -/
private theorem exists_linearEquiv_of_map_range (h : IsPinning R φ E F)
    (h' : IsPinning S φ' E' F') {θ : L ≃ₗ⁅K⁆ L'}
    (hθφ : (LinearMap.range φ).map (θ : L →ₗ[K] L') = LinearMap.range φ') :
    ∃ f : H ≃ₗ[K] H', ∀ x, φ' (f x) = θ (φ x) := by
  refine ⟨(LinearEquiv.ofInjective φ h.injective).trans <|
    (θ.toLinearEquiv.ofSubmodules (LinearMap.range φ) (LinearMap.range φ') hθφ).trans
      (LinearEquiv.ofInjective φ' h'.injective).symm, fun x ↦ ?_⟩
  rw [← LinearEquiv.ofInjective_apply (h := h'.injective)]
  simp

end IsPinning

/-- The raising and lowering generators of a pinned Lie algebra generate its derived algebra. -/
theorem IsPinning.range_serreLift_eq_derivedSeries [DecidableEq I] (h : IsPinning R φ E F) :
    (serreLift h.isSerreSystem).range = (derivedSeries K L 1 : LieSubalgebra K L) := by
  refine LieSubalgebra.toSubmodule_injective ?_
  have hmap := LieIdeal.coe_map_of_surjective (I := derivedSeries K (PresentedLieAlgebra R) 1)
    h.lift_surjective
  rw [LieIdeal.derivedSeries_map_eq 1 h.lift_surjective] at hmap
  rw [LieIdeal.toLieSubalgebra_toSubmodule, hmap, ← LieIdeal.toLieSubalgebra_toSubmodule,
    ← range_serreHom_eq_derivedSeries, ← lift_comp_serreHom h.toSatisfiesRelations,
    LieHom.range_toSubmodule, LieHom.range_toSubmodule, LieHom.toLinearMap_comp,
    LinearMap.range_comp]

namespace IsPinning

/-! ## Weight vectors in a pinned Lie algebra -/

/-- The vectors of weight `α` in a pinned Lie algebra are the images of the vectors in the root
space of `α` in the presented algebra. -/
theorem mem_map_rootSpace_iff (h : IsPinning R φ E F) (α : Module.Dual K H) {y : L} :
    y ∈ (rootSpace R α).map (lift h.toSatisfiesRelations).toLinearMap ↔
      ∀ x, ⁅φ x, y⁆ = α x • y := by
  have hspan : ⨆ χ : H → K, ⨅ x,
      (ad K (PresentedLieAlgebra R) (cartanElement R x)).eigenspace (χ x) = ⊤ := by
    rw [eq_top_iff, ← iSup_rootSpace_eq_top R]
    exact iSup_le fun β ↦ (rootSpace_def R β).trans_le (le_iSup_of_le (⇑β) le_rfl)
  have heq := map_iInf_eigenspace_eq_of_intertwine (e := (lift h.toSatisfiesRelations).toLinearMap)
    h.lift_surjective (g := fun x ↦ ad K L (φ x)) (fun x z ↦ by simp) hspan α
  rw [rootSpace_def, heq]
  simp

end IsPinning

variable [CharZero K]

namespace IsPinning

/-- **The centre of a pinned Lie algebra** is the image of the vectors of the Cartan space on which
all simple roots vanish. -/
theorem center_toSubmodule_eq_map_cartanCenter (h : IsPinning R φ E F) :
    (center K L).toSubmodule = R.cartanCenter.map φ := by
  refine le_antisymm (fun z hz ↦ ?_) ?_
  · have hz (y : L) : ⁅y, z⁆ = 0 := (LieModule.mem_maxTrivSubmodule K _ _ z).1 hz y
    have h0 := (h.mem_map_rootSpace_iff 0 (y := z)).2 fun x ↦ by simp [hz]
    rw [rootSpace_zero_eq, cartanSubalgebra_toSubmodule] at h0
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := h0
    refine ⟨x, (R.mem_cartanCenter_iff x).2 fun i ↦ ?_, (lift_cartanElement _ x).symm⟩
    have hx := hz (E i)
    rw [LieHom.coe_toLinearMap, lift_cartanElement, ← lie_skew, neg_eq_zero,
      h.lie_cartan_positive] at hx
    exact (smul_eq_zero.1 hx).resolve_right (h.positive_ne_zero i)
  · rintro _ ⟨x, hx, rfl⟩
    refine (LieModule.mem_maxTrivSubmodule K _ _ _).2 fun y ↦ ?_
    obtain ⟨y, rfl⟩ := h.lift_surjective y
    rw [← lift_cartanElement h.toSatisfiesRelations, ← LieHom.map_lie,
      (LieModule.mem_maxTrivSubmodule K _ _ _).1 (cartanElement_mem_center R hx) y, map_zero]

/-- **The dimension of the centre of a pinned Lie algebra** is the dimension of the Cartan space
minus the number of simple roots. -/
theorem finrank_center_add_card [Fintype I] [FiniteDimensional K H] (h : IsPinning R φ E F) :
    Module.finrank K (center K L) + Fintype.card I = Module.finrank K H := by
  rw [← R.finrank_cartanCenter_add_card,
    (Submodule.equivMapOfInjective φ h.injective R.cartanCenter).finrank_eq,
    ← h.center_toSubmodule_eq_map_cartanCenter, LieSubmodule.finrank_toSubmodule]

/-- In a pinned Lie algebra, the vectors of weight `αᵢ` are the multiples of `E i`. -/
theorem mem_span_positive_iff (h : IsPinning R φ E F) (i : I) {y : L} :
    y ∈ K ∙ E i ↔ ∀ x, ⁅φ x, y⁆ = R.root i x • y := by
  rw [← h.mem_map_rootSpace_iff, rootSpace_root_eq_span_singleton, Submodule.map_span,
    Set.image_singleton, LieHom.coe_toLinearMap, lift_positiveGenerator]

/-- In a pinned Lie algebra, the vectors of weight `-αᵢ` are the multiples of `F i`. -/
theorem mem_span_negative_iff (h : IsPinning R φ E F) (i : I) {y : L} :
    y ∈ K ∙ F i ↔ ∀ x, ⁅φ x, y⁆ = -(R.root i x • y) := by
  have := h.mem_map_rootSpace_iff (-R.root i) (y := y)
  rw [rootSpace_neg_root_eq_span_singleton, Submodule.map_span, Set.image_singleton,
    LieHom.coe_toLinearMap, lift_negativeGenerator] at this
  simpa only [LinearMap.neg_apply, neg_smul] using this

/-- The lowering generators of a pinning are determined by the map `φ` and the raising
generators. -/
theorem eq_negative (h : IsPinning R φ E F) {G : I → L}
    (hG : ∀ x i, ⁅φ x, G i⁆ = -(R.root i x • G i)) (hEG : ∀ i, ⁅E i, G i⁆ = φ (R.coroot i)) :
    G = F := by
  funext i
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((h.mem_span_negative_iff i).2 fun x ↦ hG x i)
  have h1 : c • φ (R.coroot i) = (1 : K) • φ (R.coroot i) := by
    rw [one_smul, ← h.lie_positive_negative_self, ← lie_smul, hc, hEG,
      h.lie_positive_negative_self]
  have hne : φ (R.coroot i) ≠ 0 :=
    (map_ne_zero_iff φ h.injective).2 (R.coroot_linearIndependent.ne_zero i)
  rw [← hc, smul_left_injective K hne h1, one_smul]

/-- Two isomorphisms out of a pinned Lie algebra that agree on the image of `φ` and on the raising
generators are equal. The matrix need not be of finite type. -/
theorem equiv_ext (h : IsPinning R φ E F) {θ θ' : L ≃ₗ⁅K⁆ L'} (hφ : ∀ x, θ (φ x) = θ' (φ x))
    (hE : ∀ i, θ (E i) = θ' (E i)) : θ = θ' := by
  have hF := (h.map θ').eq_negative (G := θ ∘ F)
    (fun x i ↦ by simp [← hφ, ← LieEquiv.map_lie, h.lie_cartan_negative])
    (fun i ↦ by simp [← hE, ← LieEquiv.map_lie, h.lie_positive_negative_self, hφ])
  have heq : (θ : L →ₗ⁅K⁆ L') = θ' := h.hom_ext hφ hE (congrFun hF)
  exact LieEquiv.ext fun x ↦ DFunLike.congr_fun heq x

/-- **Every isomorphism of pinned Lie algebras comes from an isomorphism of realizations**, provided
that both matrices have diagonal entries `2`: if `θ` matches the Cartan spaces and matches the
raising generators along a bijection of the nodes, then the map of Cartan spaces also matches the
simple coroots and the simple roots. The matrices need not be of finite type. -/
theorem exists_iso_of_lieEquiv (h : IsPinning R φ E F) (h' : IsPinning S φ' E' F')
    (hA : ∀ i, A i i = 2) (hB : ∀ j, B j j = 2) {θ : L ≃ₗ⁅K⁆ L'} (σ : I ≃ J)
    (hθφ : (LinearMap.range φ).map (θ : L →ₗ[K] L') = LinearMap.range φ')
    (hθE : ∀ i, θ (E i) = E' (σ i)) :
    ∃ e : R.Iso S, e.indexEquiv = σ ∧ ∀ x, θ (φ x) = φ' (e.toLinearEquiv x) := by
  obtain ⟨f, hf⟩ := h.exists_linearEquiv_of_map_range h' hθφ
  have hroot (i : I) (x : H) : S.root (σ i) (f x) = R.root i x := by
    refine smul_left_injective K (h'.positive_ne_zero (σ i)) <| calc
      S.root (σ i) (f x) • E' (σ i) = θ ⁅φ x, E i⁆ := by
        rw [← h'.lie_cartan_positive, hf, ← hθE, LieEquiv.map_lie]
      _ = R.root i x • E' (σ i) := by rw [h.lie_cartan_positive, map_smul, hθE]
  have hcoroot (i : I) : f (R.coroot i) = S.coroot (σ i) := by
    -- The preimage of `F' (σ i)` has weight `-αᵢ`, so it is a multiple `c • F i`.
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      ((h.mem_span_negative_iff i (y := θ.symm (F' (σ i)))).2 fun x ↦ by
        apply θ.injective
        simp [← hf, h'.lie_cartan_negative, hroot])
    have hF : c • θ (F i) = F' (σ i) := by rw [← map_smul, hc, LieEquiv.apply_symm_apply]
    have hcf : S.coroot (σ i) = c • f (R.coroot i) := h'.injective <| calc
      φ' (S.coroot (σ i)) = c • θ ⁅E i, F i⁆ := by
        rw [← h'.lie_positive_negative_self, ← hF, ← hθE, lie_smul, LieEquiv.map_lie]
      _ = φ' (c • f (R.coroot i)) := by rw [h.lie_positive_negative_self, map_smul, hf]
    -- Evaluating the simple root gives `c * 2 = 2`.
    have h2 : c * 2 = 2 := by simpa [hroot, hA, hB] using (congrArg (S.root (σ i)) hcf).symm
    have hc1 : c = 1 := by simpa using h2
    rw [hcf, hc1, one_smul]
  exact ⟨⟨σ, f, hcoroot, hroot⟩, rfl, fun x ↦ (hf x).symm⟩

end IsPinning

/-! ## The presentation of a pinned Lie algebra of finite type -/

section FiniteType

variable [Fintype I] [DecidableEq I]

/-- For a Cartan matrix of finite type, the homomorphism out of the presented algebra is injective
as soon as it is injective on the ambient space `H` of the realization. The target may be any Lie
algebra. -/
theorem SatisfiesRelations.lift_injective (h : SatisfiesRelations R φ E F)
    (hA : A.IsFiniteCartan) (hφ : Function.Injective φ) : Function.Injective (lift h) := by
  have hs := hA.serreLift_injective h.isSerreSystem fun i ↦
    (map_ne_zero_iff φ hφ).2 (R.coroot_linearIndependent.ne_zero i)
  -- The kernel meets the derived algebra trivially, by the semisimple case.
  have hinj : Set.InjOn (lift h) (Set.range (serreHom R)) :=
    Function.Injective.injOn_range <| by rwa [← LieHom.coe_comp, lift_comp_serreHom]
  have key (y : PresentedLieAlgebra R) (hy : y ∈ derivedSeries K (PresentedLieAlgebra R) 1)
      (h0 : lift h y = 0) : y = 0 := by
    rw [← LieIdeal.mem_toLieSubalgebra, ← range_serreHom_eq_derivedSeries, LieHom.mem_range] at hy
    exact hinj hy ⟨0, map_zero _⟩ (h0.trans (map_zero _).symm)
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  -- Hence it is central, so it lies in the image of `H`.
  have hcenter : x ∈ (center K (PresentedLieAlgebra R)).toSubmodule :=
    (LieModule.mem_maxTrivSubmodule K _ _ x).2 fun y ↦
      key _ (LieAlgebra.lie_mem_derivedSeries_one y x) (by rw [LieHom.map_lie, hx, lie_zero])
  rw [center_toSubmodule_eq_map_cartanCenter
    (cartanElement_injective hA.diag hA.offDiag_nonpos fun i j ↦ (hA.zero_comm i j).1)] at hcenter
  obtain ⟨c, -, rfl⟩ := hcenter
  rw [lift_cartanElement] at hx
  rw [(injective_iff_map_eq_zero _).1 hφ c hx, map_zero]

namespace IsPinning

/-- **The presentation of a pinned Lie algebra of finite type**: the isomorphism from the Lie
algebra presented by the Chevalley and Serre relations. -/
noncomputable def presentationEquiv (h : IsPinning R φ E F) (hA : A.IsFiniteCartan) :
    PresentedLieAlgebra R ≃ₗ⁅K⁆ L :=
  LieEquiv.ofBijective (lift h.toSatisfiesRelations)
    ⟨h.toSatisfiesRelations.lift_injective hA h.injective, h.lift_surjective⟩

/-- The presentation of a pinned Lie algebra is the lift of its pinning. -/
@[simp]
theorem coe_presentationEquiv (h : IsPinning R φ E F) (hA : A.IsFiniteCartan) :
    ⇑(h.presentationEquiv hA) = lift h.toSatisfiesRelations := (rfl)

/-- The inverse of the presentation sends the pinned copy of `H` to the Cartan elements. -/
@[simp]
theorem presentationEquiv_symm_cartan (h : IsPinning R φ E F) (hA : A.IsFiniteCartan) (x : H) :
    (h.presentationEquiv hA).symm (φ x) = cartanElement R x := by
  simp [LieEquiv.symm_apply_eq]

/-- The inverse of the presentation sends raising generators to raising generators. -/
@[simp]
theorem presentationEquiv_symm_positive (h : IsPinning R φ E F) (hA : A.IsFiniteCartan) (i : I) :
    (h.presentationEquiv hA).symm (E i) = positiveGenerator R i := by
  simp [LieEquiv.symm_apply_eq]

/-- The inverse of the presentation sends lowering generators to lowering generators. -/
@[simp]
theorem presentationEquiv_symm_negative (h : IsPinning R φ E F) (hA : A.IsFiniteCartan) (i : I) :
    (h.presentationEquiv hA).symm (F i) = negativeGenerator R i := by
  simp [LieEquiv.symm_apply_eq]

/-- A Lie algebra with a pinning of finite type is finite-dimensional if its Cartan space is. -/
theorem finiteDimensional [FiniteDimensional K H] (h : IsPinning R φ E F)
    (hA : A.IsFiniteCartan) : FiniteDimensional K L := by
  have := hA.finite_toLieAlgebra K
  have h1 : FiniteDimensional K (serreHom R).range.toSubmodule := by
    rw [LieHom.range_toSubmodule]
    exact LinearMap.finiteDimensional_range _
  have htop : FiniteDimensional K (⊤ : Submodule K (PresentedLieAlgebra R)) := by
    rw [← range_serreHom_sup_range_cartanElement]
    infer_instance
  have : FiniteDimensional K (PresentedLieAlgebra R) :=
    Module.finite_def.2 (Module.Finite.iff_fg.1 htop)
  exact Module.Finite.of_surjective (lift h.toSatisfiesRelations).toLinearMap h.lift_surjective

/-- **Homomorphisms out of a pinned Lie algebra of finite type.** Let `L` be pinned along `R`, let
`(φ', E', F')` be data in a Lie algebra `L'` satisfying the relations of a realization `S`, and let
`ψ` be a linear map of the ambient spaces that matches the simple coroots and the simple roots of
`R` with those of `S` along a map `σ` of the nodes. Then exactly one homomorphism `L → L'` restricts
to `φ' ∘ ψ` and matches the raising and the lowering generators along `σ`. -/
theorem existsUnique_lieHom (h : IsPinning R φ E F) (hA : A.IsFiniteCartan)
    (h' : SatisfiesRelations S φ' E' F') {ψ : H →ₗ[K] H'} {σ : I → J}
    (hcoroot : ∀ i, ψ (R.coroot i) = S.coroot (σ i))
    (hroot : ∀ i x, S.root (σ i) (ψ x) = R.root i x) :
    ∃! θ : L →ₗ⁅K⁆ L', (∀ x, θ (φ x) = φ' (ψ x)) ∧ (∀ i, θ (E i) = E' (σ i)) ∧
      ∀ i, θ (F i) = F' (σ i) := by
  refine ⟨(lift (h'.comp_linearMap hcoroot hroot)).comp (h.presentationEquiv hA).symm.toLieHom,
    by simp, fun θ hθ ↦ h.hom_ext ?_ ?_ ?_⟩ <;> simp [hθ]

/-! ## The isomorphism theorem -/

/-- The isomorphism between two pinned Lie algebras of finite type extending an isomorphism of
their realizations. -/
noncomputable def lieEquiv (h : IsPinning R φ E F) (h' : IsPinning S φ' E' F')
    (hA : A.IsFiniteCartan) (e : R.Iso S) : L ≃ₗ⁅K⁆ L' :=
  (h.presentationEquiv hA).symm.trans ((h'.comp_iso e).presentationEquiv hA)

section LieEquiv

variable (h : IsPinning R φ E F) (h' : IsPinning S φ' E' F') (hA : A.IsFiniteCartan)

/-- The isomorphism of pinned Lie algebras extends the given map of Cartan spaces. -/
@[simp]
theorem lieEquiv_cartan (e : R.Iso S) (x : H) :
    h.lieEquiv h' hA e (φ x) = φ' (e.toLinearEquiv x) := by
  simp [lieEquiv]

/-- The isomorphism of pinned Lie algebras matches the raising generators. -/
@[simp]
theorem lieEquiv_positive (e : R.Iso S) (i : I) :
    h.lieEquiv h' hA e (E i) = E' (e.indexEquiv i) := by
  simp [lieEquiv]

/-- The isomorphism of pinned Lie algebras matches the lowering generators. -/
@[simp]
theorem lieEquiv_negative (e : R.Iso S) (i : I) :
    h.lieEquiv h' hA e (F i) = F' (e.indexEquiv i) := by
  simp [lieEquiv]

/-- The inverse of the isomorphism of pinned Lie algebras extends the inverse map of Cartan
spaces. -/
@[simp]
theorem lieEquiv_symm_cartan (e : R.Iso S) (x : H') :
    (h.lieEquiv h' hA e).symm (φ' x) = φ (e.toLinearEquiv.symm x) := by
  simp [LieEquiv.symm_apply_eq]

/-- The inverse of the isomorphism of pinned Lie algebras matches the raising generators. -/
@[simp]
theorem lieEquiv_symm_positive (e : R.Iso S) (j : J) :
    (h.lieEquiv h' hA e).symm (E' j) = E (e.indexEquiv.symm j) := by
  simp [LieEquiv.symm_apply_eq]

/-- The inverse of the isomorphism of pinned Lie algebras matches the lowering generators. -/
@[simp]
theorem lieEquiv_symm_negative (e : R.Iso S) (j : J) :
    (h.lieEquiv h' hA e).symm (F' j) = F (e.indexEquiv.symm j) := by
  simp [LieEquiv.symm_apply_eq]

/-- `TauCeti.KacMoody.IsPinning.lieEquiv` is the only isomorphism extending the map of Cartan spaces
and matching the raising generators. -/
theorem eq_lieEquiv_iff (e : R.Iso S) {θ : L ≃ₗ⁅K⁆ L'} :
    θ = h.lieEquiv h' hA e ↔
      (∀ x, θ (φ x) = φ' (e.toLinearEquiv x)) ∧ ∀ i, θ (E i) = E' (e.indexEquiv i) :=
  ⟨fun hθ ↦ hθ ▸ ⟨by simp, by simp⟩,
    fun ⟨hφ, hE⟩ ↦ h.equiv_ext (by simpa using hφ) (by simpa using hE)⟩

include h h' hA in
/-- **The isomorphism theorem.** An isomorphism between the realizations of two pinned Lie algebras
of finite type over a field of characteristic zero extends uniquely to an isomorphism of Lie
algebras matching the raising generators. The Lie algebras may have nonzero centre. -/
theorem existsUnique_lieEquiv (e : R.Iso S) :
    ∃! θ : L ≃ₗ⁅K⁆ L',
      (∀ x, θ (φ x) = φ' (e.toLinearEquiv x)) ∧ ∀ i, θ (E i) = E' (e.indexEquiv i) :=
  ⟨h.lieEquiv h' hA e, (h.eq_lieEquiv_iff h' hA e).1 rfl,
    fun _ ↦ (h.eq_lieEquiv_iff h' hA e).2⟩

/-- The isomorphism extending the identity is the identity. -/
@[simp]
theorem lieEquiv_refl : h.lieEquiv h hA (.refl R) = LieEquiv.refl :=
  ((h.eq_lieEquiv_iff h hA _).2 ⟨by simp, by simp⟩).symm

/-- The isomorphisms of pinned Lie algebras are compatible with composition. -/
theorem lieEquiv_trans [Fintype J] [DecidableEq J] (h'' : IsPinning T φ'' E'' F'')
    (e : R.Iso S) (g : S.Iso T) :
    (h.lieEquiv h' hA e).trans (h'.lieEquiv h'' (e.isFiniteCartan_iff.1 hA) g) =
      h.lieEquiv h'' hA (e.trans g) :=
  (h.eq_lieEquiv_iff h'' hA _).2 ⟨by simp, by simp⟩

/-- The isomorphisms of pinned Lie algebras are compatible with inverses. -/
theorem lieEquiv_symm [Fintype J] [DecidableEq J] (e : R.Iso S) :
    (h.lieEquiv h' hA e).symm = h'.lieEquiv h (e.isFiniteCartan_iff.1 hA) e.symm :=
  (h'.eq_lieEquiv_iff h _ _).2 ⟨by simp, by simp⟩

/-- Distinct isomorphisms of realizations have distinct extensions. -/
theorem lieEquiv_injective : Function.Injective (h.lieEquiv h' hA) := fun e g heg ↦
  CartanRealization.Iso.ext_toLinearEquiv <| LinearEquiv.ext fun x ↦ h'.injective <| by
    rw [← h.lieEquiv_cartan h' hA, heg, h.lieEquiv_cartan]

end LieEquiv

/-- **Every isomorphism of pinned Lie algebras of finite type comes from an isomorphism of
realizations**: if `θ` matches the Cartan spaces and matches the raising generators along a
bijection of the nodes, and the diagonal entries of the second matrix are `2`, then `θ` is the
extension of an isomorphism of realizations. -/
theorem exists_lieEquiv_eq (h : IsPinning R φ E F) (h' : IsPinning S φ' E' F')
    (hA : A.IsFiniteCartan) (hB : ∀ j, B j j = 2) {θ : L ≃ₗ⁅K⁆ L'} (σ : I ≃ J)
    (hθφ : (LinearMap.range φ).map (θ : L →ₗ[K] L') = LinearMap.range φ')
    (hθE : ∀ i, θ (E i) = E' (σ i)) :
    ∃ e : R.Iso S, e.indexEquiv = σ ∧ h.lieEquiv h' hA e = θ := by
  obtain ⟨e, rfl, he⟩ := h.exists_iso_of_lieEquiv h' hA.diag hB σ hθφ hθE
  exact ⟨e, rfl, ((h.eq_lieEquiv_iff h' hA e).2 ⟨he, hθE⟩).symm⟩

end IsPinning

end FiniteType

end TauCeti.KacMoody
