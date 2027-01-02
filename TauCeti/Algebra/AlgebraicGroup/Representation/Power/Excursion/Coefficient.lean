/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion.Product
public import TauCeti.Algebra.Coalgebra.Comodule.SemiInvariant.Pairing
public import TauCeti.RingTheory.PruferDomain.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.PruferDomain
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.PruferDomain.Dedekind

/-!
# Excursion operators depend only on coefficient functions

Consider a coherent action of the representations of the powers of a split extension of a
finite constant group by `N` on an `R`-linear monoidal category. Assume the action is linear
over the representations of the powers of the quotient and the section is compatible with
the quotient map. Fix a finite family of legs and a tuple.

* `excursionPairing` pairs invariant vectors and functionals naturally on finite projective
  representations. Its values are excursion operators (`excursionPairing_apply`).
* `excursion_eq_of_coefficient_eq` identifies the operators of any two presentations of the
  same coefficient over a Prüfer domain when the coordinate ring of the power is flat.
  `excursion_eq_of_counit_comp` treats a presentation mapping to the regular comodule
  with the coefficient itself as vector and evaluation at the identity as functional.
* `excursionAlgHom`, over a Dedekind domain and for projective `H`, is the map from the algebra of
  bi-invariant functions to the endomorphisms of the unit that sends the coefficient function of
  each presentation to its operator. It is the only linear map with this property
  (`eq_excursionAlgHom`). The stronger hypotheses give a presentation of each bi-invariant function.
  For this, `N` must be flat, and it is: as a module it is a direct summand of `H`, because the
  extension is split.
* `excursionAlgHom_reindex` and `excursionAlgHom_externalProduct`: pullback of functions
  corresponds to reindexing of the tuple, and the external product of two functions at a
  concatenated tuple goes to the product of the operators.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  proof of Theorem VIII.4.1, pp. 291–292, https://arxiv.org/abs/2102.13459.
* `LinearMap.SemiInvariantPairing.pairing_eq_of_matrixCoefficient_eq`.
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
open TauCeti.FGComoduleCat TauCeti.ConstantGroup

universe u v w x

namespace TauCeti.PowerRepAction.RepLinear

variable {R : Type u} [CommRing R] {H N : CommHopfAlgCat.{u} R}
  {I : Type} [Finite I] {n : H ⟶ N} {V : PowerRep R H I}
  {Γ : Type v} [Monoid Γ] {E : Type w} [Category.{x} E] [MonoidalCategory E]
  [Preadditive E] [Linear R E] {T : PowerRepAction R H Γ E} {Q : Type u} [Group Q] [Finite Q]
  {p : .of R (coordinateRing R Q) ⟶ H} {s : Q →* WithConv (H →ₐ[R] R)}
  {q : Γ →* WithConv (coordinateRing R Q →ₐ[R] R)} (L : T.RepLinear p q)
  {ρ : Representation R Q N} (h : IsSplitExtension n.hom s ρ)
  (hp : ∀ y x, n.hom.restrictMulRight (s y) (p.hom x) = algebraMap R N (eval R Q y x))

/-- The natural pairing of diagonal invariant vectors and functionals at a fixed tuple. -/
noncomputable def excursionPairing (γ : I → Γ) :
    (diagonalHom n I).hom.toAlgHom.toLinearMap.SemiInvariantPairing 1 1 (End (𝟙_ E))
      (isProjective.{u, u, u} R (tensorPower R H I)) where
  pairing V hV := (L.excursion h hp ⟨V, hV⟩ γ).compl₁₂
    ((diagonalVectorEquiv n ⟨V, hV⟩).symm.toLinearMap ∘ₗ
      (LinearEquiv.ofEq _ _
        (PowerRep.diagonalInvariants_eq_semiInvariants n
          (⟨V, hV⟩ : PowerRep R H I))).symm.toLinearMap)
    ((diagonalFunctionalEquiv n ⟨V, hV⟩).symm.toLinearMap ∘ₗ
      (LinearEquiv.ofEq _ _ (PowerRep.diagonalInvariantFunctionals_eq_semiInvariantFunctionals
        n (⟨V, hV⟩ : PowerRep R H I))).symm.toLinearMap)
  naturality {V W} hV hW i m φ := by
    let g : (⟨V, hV⟩ : PowerRep R H I) ⟶ ⟨W, hW⟩ := ObjectProperty.homMk (FGComoduleCat.ofHom i)
    simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    refine Eq.trans ?_ ((L.excursion_comp_map h hp g γ
      ((diagonalVectorEquiv n ⟨V, hV⟩).symm ((LinearEquiv.ofEq _ _
        (PowerRep.diagonalInvariants_eq_semiInvariants n
          (⟨V, hV⟩ : PowerRep R H I))).symm m))
      ((diagonalFunctionalEquiv n ⟨W, hW⟩).symm ((LinearEquiv.ofEq _ _
        (PowerRep.diagonalInvariantFunctionals_eq_semiInvariantFunctionals n
          (⟨W, hW⟩ : PowerRep R H I))).symm φ))).trans ?_)
    · refine congrArg (fun a ↦ L.excursion h hp ⟨W, hW⟩ γ a _) ?_
      apply (diagonalVectorEquiv n ⟨W, hW⟩).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [diagonalVectorEquiv_comp_map, LinearEquiv.apply_symm_apply]
      -- Corestriction keeps the carrier, so both sides are the same linear map by definition.
      -- The underlying comodule morphism of `g` is `i` by definition.
      rfl
    · apply congrArg
      apply (diagonalFunctionalEquiv n ⟨V, hV⟩).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [diagonalFunctionalEquiv_map_comp, LinearEquiv.apply_symm_apply]
      -- Corestriction keeps the carrier, so both sides are the same linear map by definition.
      -- The underlying comodule morphism of `g` is `i` by definition.
      rfl

/-- At the vector and functional of a datum the pairing gives its excursion operator. -/
@[simp↓]
theorem excursionPairing_apply (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) :
    (L.excursionPairing h hp γ).pairing V.obj V.property
      (LinearEquiv.ofEq _ _ (V.diagonalInvariants_eq_semiInvariants n)
        (diagonalVectorEquiv n V α))
      (LinearEquiv.ofEq _ _ (V.diagonalInvariantFunctionals_eq_semiInvariantFunctionals n)
        (diagonalFunctionalEquiv n V β)) = L.excursion h hp V γ α β := by
  simp only [excursionPairing, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- Over a Prüfer domain with flat coordinate ring of the power, equal coefficient functions
give equal excursion operators at each fixed tuple. -/
theorem excursion_eq_of_coefficient_eq [IsDomain R] [IsPruferDomain R]
    [Module.Flat R (tensorPower R H I)]
    {W : PowerRep R H I} (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _)
    (α' : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj W)
    (β' : (repDiagonalRestrictProjective n I).obj W ⟶ 𝟙_ _)
    (hc : V.coefficient β.hom.hom.toLinearMap (α.hom.hom.toLinearMap (1 : R)) =
      W.coefficient β'.hom.hom.toLinearMap (α'.hom.hom.toLinearMap (1 : R))) :
    L.excursion h hp V γ α β = L.excursion h hp W γ α' β' := by
  refine (L.excursionPairing_apply h hp γ α β).symm.trans (Eq.trans ?_
    (L.excursionPairing_apply h hp γ α' β'))
  have he := (PowerRep.coefficient_def V _ _).symm.trans
    (hc.trans (PowerRep.coefficient_def W _ _))
  refine (L.excursionPairing h hp γ).pairing_eq_of_matrixCoefficient_eq ?_
    V.property W.property _ _ _ _ (by
      simpa only [LinearEquiv.coe_ofEq_apply, diagonalFunctionalEquiv_apply,
        diagonalVectorEquiv_apply] using he)
  exact fun U i hi ↦ isProjective_of_hom_injective U i hi

/-- Over a Prüfer domain with flat coordinate ring of the power, a presentation mapping to the
regular comodule with vector the given coefficient and functional the counit gives the same
operator. This applies in particular to the inclusion of a finite projective subcomodule. -/
theorem excursion_eq_of_counit_comp [IsDomain R] [IsPruferDomain R]
    [Module.Flat R (tensorPower R H I)]
    {W : PowerRep R H I} (γ : I → Γ)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _)
    (α' : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj W)
    (β' : (repDiagonalRestrictProjective n I).obj W ⟶ 𝟙_ _)
    (j : Comodule.Hom R (tensorPower R H I) W.obj (tensorPower R H I))
    (hα : V.coefficient β.hom.hom.toLinearMap (α.hom.hom.toLinearMap (1 : R)) =
      j (α'.hom.hom.toLinearMap (1 : R)))
    (hβ : β'.hom.hom.toLinearMap = Coalgebra.counit (R := R) ∘ₗ j.toLinearMap) :
    L.excursion h hp V γ α β = L.excursion h hp W γ α' β' := by
  refine L.excursion_eq_of_coefficient_eq h hp γ α β α' β' (hα.trans (Eq.symm ?_))
  refine (PowerRep.coefficient_def W _ _).trans ?_
  exact (congrArg (fun φ : Module.Dual R W.obj ↦
    Comodule.matrixCoefficient (C := tensorPower R H I) φ (α'.hom.hom.toLinearMap (1 : R)))
      hβ).trans (Comodule.matrixCoefficient_counit_comp j _)

/-! ### The algebra map on bi-invariant functions -/

omit [Finite Q] in
include h in
/-- For a split extension with projective `H`, each bi-invariant function is the coefficient
function of maps from and to the unit. The module `N` is flat, because it is a retract of `H`. -/
private theorem exists_coefficient_hom_eq [IsDedekindDomain R] [Module.Projective R H]
    (c : diagonalBiInvariants n I) :
    ∃ (V : PowerRep R H I) (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
      (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _),
      V.coefficient β.hom.hom.toLinearMap (α.hom.hom.toLinearMap (1 : R)) = c.val := by
  let e : H ≃ₗ[R] (Q → N) := h.isRightTransversal.algEquiv.toLinearEquiv
  -- The inclusion of the constant functions and the evaluation at `1`.
  have : Module.Flat R N := .of_retract (e.symm.toLinearMap ∘ₗ LinearMap.pi fun _ ↦ LinearMap.id)
    (LinearMap.proj 1 ∘ₗ e.toLinearMap) (LinearMap.ext fun x ↦ by simp)
  exact PowerRep.exists_coefficient_hom_eq_of_mem_diagonalBiInvariants n c.property

/-- The linear map under `excursionAlgHom`. -/
private noncomputable def excursionLinearMap [IsDedekindDomain R] [Module.Projective R H]
    (γ : I → Γ) : diagonalBiInvariants n I →ₗ[R] End (𝟙_ E) :=
  (L.excursionPairing h hp γ).coefficientMap isProjective_of_hom_injective
    (Subalgebra.toSubmodule (diagonalBiInvariants n I)) fun c hc ↦ by
    obtain ⟨V, α, β, hV⟩ := exists_coefficient_hom_eq h ⟨c, hc⟩
    refine ⟨V.obj, V.property,
      LinearEquiv.ofEq _ _ (V.diagonalInvariants_eq_semiInvariants n) (diagonalVectorEquiv n V α),
      LinearEquiv.ofEq _ _ (V.diagonalInvariantFunctionals_eq_semiInvariantFunctionals n)
        (diagonalFunctionalEquiv n V β), ?_⟩
    simpa only [LinearEquiv.coe_ofEq_apply, diagonalFunctionalEquiv_apply,
      diagonalVectorEquiv_apply] using (PowerRep.coefficient_def V _ _).symm.trans hV

/-- The value of the linear map at a function with a given presentation is the operator of that
presentation. -/
private theorem excursionLinearMap_apply [IsDedekindDomain R] [Module.Projective R H]
    (γ : I → Γ) (c : diagonalBiInvariants n I)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _)
    (hc : V.coefficient β.hom.hom.toLinearMap (α.hom.hom.toLinearMap (1 : R)) = c.val) :
    L.excursionLinearMap h hp γ c = L.excursion h hp V γ α β := by
  refine Eq.trans ?_ (L.excursionPairing_apply h hp γ α β)
  refine LinearMap.SemiInvariantPairing.coefficientMap_apply (L.excursionPairing h hp γ) _ _ _
    V.property _ _ ⟨c.val, c.property⟩ ?_
  refine Eq.trans ?_ ((PowerRep.coefficient_def V β.hom.hom.toLinearMap
    (α.hom.hom.toLinearMap (1 : R))).symm.trans hc)
  simp only [LinearEquiv.coe_ofEq_apply, diagonalFunctionalEquiv_apply, diagonalVectorEquiv_apply]

/-- **The excursion operators as an algebra map on bi-invariant functions.** Over a Dedekind
domain, for projective `H`, the map sends a function on `G^I` that is invariant under
left and right translation by the diagonal copy of the subgroup to the excursion operator, at the
tuple `γ`, of any presentation of the function as a coefficient function. -/
noncomputable def excursionAlgHom [IsDedekindDomain R] [Module.Projective R H] (γ : I → Γ) :
    diagonalBiInvariants n I →ₐ[R] End (𝟙_ E) :=
  AlgHom.ofLinearMap (L.excursionLinearMap h hp γ)
    (by
      refine (L.excursionLinearMap_apply h hp γ 1 (ε (repDiagonalRestrictProjective n I))
        (η (repDiagonalRestrictProjective n I)) ?_).trans
          ((L.excursionOperator_def h hp (ExcursionDatum.tensorUnit n γ)).symm.trans
            (L.excursionOperator_tensorUnit h hp γ))
      refine (PowerRep.coefficient_tensorUnit _ _).trans ?_
      exact (congrArg (· • (1 : tensorPower R H I))
        ((repDiagonalRestrictProjective_η_apply (I := I) n _).trans
          (repDiagonalRestrictProjective_ε_apply n 1))).trans (one_smul R _))
    (fun c d ↦ by
      obtain ⟨V, α, β, hc⟩ := exists_coefficient_hom_eq h c
      obtain ⟨W, α', β', hd⟩ := exists_coefficient_hom_eq h d
      rw [L.excursionLinearMap_apply h hp γ c α β hc, L.excursionLinearMap_apply h hp γ d α' β' hd]
      refine (L.excursionLinearMap_apply h hp γ (c * d) _ _ ?_).trans
        (L.excursion_tensor h hp V W γ α β α' β')
      rw [PowerRep.coefficient_δ_tensorHom_μ, hc, hd, Subalgebra.coe_mul])

section AlgHom

variable [IsDedekindDomain R] [Module.Projective R H]

/-- The algebra map sends the coefficient function of a presentation to its excursion operator. -/
theorem excursionAlgHom_apply_of_coefficient_eq (γ : I → Γ) (c : diagonalBiInvariants n I)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _)
    (hc : V.coefficient β.hom.hom.toLinearMap (α.hom.hom.toLinearMap (1 : R)) = c.val) :
    L.excursionAlgHom h hp γ c = L.excursion h hp V γ α β :=
  L.excursionLinearMap_apply h hp γ c α β hc

/-- The value of the algebra map at the coefficient function of an invariant vector and an
invariant functional. -/
@[simp]
theorem excursionAlgHom_coefficient (γ : I → Γ) {φ : Module.Dual R V.obj} {m : V.obj}
    (hφ : φ ∈ V.diagonalInvariantFunctionals n) (hm : m ∈ V.diagonalInvariants n) :
    L.excursionAlgHom h hp γ
        ⟨V.coefficient φ m, PowerRep.coefficient_mem_diagonalBiInvariants n hφ hm⟩ =
      L.excursion h hp V γ ((diagonalVectorEquiv n V).symm ⟨m, hm⟩)
        ((diagonalFunctionalEquiv n V).symm ⟨φ, hφ⟩) :=
  L.excursionAlgHom_apply_of_coefficient_eq h hp γ _ _ _ <| by
    rw [diagonalVectorEquiv_symm_apply_one, diagonalFunctionalEquiv_symm_apply]

/-- A linear map on the bi-invariant functions that sends the coefficient function of each
presentation to its excursion operator is `excursionAlgHom`. -/
theorem eq_excursionAlgHom (γ : I → Γ) (F : diagonalBiInvariants n I →ₗ[R] End (𝟙_ E))
    (hF : ∀ (V : PowerRep R H I) (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V)
      (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) (c : diagonalBiInvariants n I),
      V.coefficient β.hom.hom.toLinearMap (α.hom.hom.toLinearMap (1 : R)) = c.val →
        F c = L.excursion h hp V γ α β) :
    F = (L.excursionAlgHom h hp γ).toLinearMap := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨V, α, β, hc⟩ := exists_coefficient_hom_eq h c
  exact (hF V α β c hc).trans (L.excursionAlgHom_apply_of_coefficient_eq h hp γ c α β hc).symm

variable {J : Type} [Finite J]

/-- **Reindexing.** For `f : I → J`, the value at the tuple `γ` of the pullback of a function along
`G^J → G^I` is the value of the function at the tuple `γ ∘ f`. -/
@[simp]
theorem excursionAlgHom_reindex (f : I → J) (γ : J → Γ) (c : diagonalBiInvariants n I) :
    L.excursionAlgHom h hp γ ⟨(iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom c.val,
      reindex_mem_diagonalBiInvariants n f c.property⟩ = L.excursionAlgHom h hp (γ ∘ f) c := by
  obtain ⟨V, α, β, hc⟩ := exists_coefficient_hom_eq h c
  refine Eq.trans ?_ ((L.excursion_repPullbackProjective h hp f V γ α β).trans
    (L.excursionAlgHom_apply_of_coefficient_eq h hp (γ ∘ f) c α β hc).symm)
  refine L.excursionAlgHom_apply_of_coefficient_eq h hp γ _ _ _ ?_
  refine Eq.trans ?_ ((PowerRep.coefficient_repPullbackProjective f V β.hom.hom.toLinearMap
    (α.hom.hom.toLinearMap (1 : R))).trans (congrArg _ hc))
  refine congrArg₂ (fun φ m ↦ PowerRep.coefficient (H := H) (I := J)
    ((repPullbackProjective R H f).obj V) φ m) (LinearMap.ext fun x ↦ ?_) ?_
  -- The restrictions keep the modules, so the two comparison maps are identities.
  · let g := (repRestrictProjective n).map ((PowerRep.diagonalComp R H f).hom.app V)
    have hg : g.hom.hom.toLinearMap x = x :=
      (LinearMap.congr_fun (repRestrictProjective_map_toLinearMap n
        ((PowerRep.diagonalComp R H f).hom.app V)) x).trans
          (LinearMap.congr_fun (PowerRep.diagonalComp_hom_app_toLinearMap R H f V) x)
    exact (LinearMap.congr_fun (FGComoduleCat.toLinearMap_comp g.hom β.hom) x).trans
      (congrArg β.hom.hom.toLinearMap hg)
  · let g := (repRestrictProjective n).map ((PowerRep.diagonalComp R H f).inv.app V)
    exact (LinearMap.congr_fun (FGComoduleCat.toLinearMap_comp α.hom g.hom) (1 : R)).trans
      ((LinearMap.congr_fun (repRestrictProjective_map_toLinearMap n
        ((PowerRep.diagonalComp R H f).inv.app V)) _).trans
          (LinearMap.congr_fun (PowerRep.diagonalComp_inv_app_toLinearMap R H f V) _))

/-- **External products.** The value at a concatenated tuple of the external product of two
functions, a function on `G^(I ⊕ J)`, is the product of the two values. -/
@[simp]
theorem excursionAlgHom_externalProduct (γ : I → Γ) (γ' : J → Γ) (c : diagonalBiInvariants n I)
    (d : diagonalBiInvariants n J) :
    L.excursionAlgHom h hp (Sum.elim γ γ')
      ⟨(iteratedTensorProductReindex R (fun _ : I ⊕ J ↦ H) Sum.inl).hom c.val *
          (iteratedTensorProductReindex R (fun _ : I ⊕ J ↦ H) Sum.inr).hom d.val,
        mul_mem (reindex_mem_diagonalBiInvariants n Sum.inl c.property)
          (reindex_mem_diagonalBiInvariants n Sum.inr d.property)⟩ =
      L.excursionAlgHom h hp γ c * L.excursionAlgHom h hp γ' d :=
  (map_mul (L.excursionAlgHom h hp (Sum.elim γ γ'))
    ⟨_, reindex_mem_diagonalBiInvariants n Sum.inl c.property⟩
    ⟨_, reindex_mem_diagonalBiInvariants n Sum.inr d.property⟩).trans
      (congrArg₂ (· * ·)
        ((L.excursionAlgHom_reindex h hp Sum.inl _ c).trans (by rw [Sum.elim_comp_inl]))
        ((L.excursionAlgHom_reindex h hp Sum.inr _ d).trans (by rw [Sum.elim_comp_inr])))

end AlgHom

end TauCeti.PowerRepAction.RepLinear
