/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Basic
public import TauCeti.Algebra.Category.HopfModuleCat.Exact
public import TauCeti.Algebra.Category.HopfModuleCat.Frobenius
public import TauCeti.Algebra.Category.HopfModuleCat.Projective
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
public import TauCeti.Algebra.HopfAlgebra.Module.Integral
public import TauCeti.CategoryTheory.Exact.Stable.Loop
public import TauCeti.CategoryTheory.Exact.Stable.ProjectivePresentation
public import TauCeti.CategoryTheory.Exact.Stable.Suspension

/-!
# Suspension and loops in the stable module category of a finite Hopf algebra

Let `H` be a finite-dimensional Hopf algebra over a field `k`. All left `H`-modules form a
Frobenius category (`TauCeti.HopfModuleCat.abelian_isFrobenius`), whose stable category `H-StMod`
is triangulated with suspension `T` computed from injective presentations and its inverse, the
loop functor `Ω`, computed from projective presentations. Following Khovanov, this file shows
that both are tensor products: `T(M) ≅ M ⊗ (H ⧸ ∫)` and `Ω(M) ≅ M ⊗ ker ε`, naturally in `M`,
where `∫` is the line of left integrals of `H` and `ker ε` is its augmentation ideal.

The argument is general. Tensoring `M` on the left with a short exact sequence
`𝟙 ⟶ P ⟶ Q` whose middle term is projective gives a short exact sequence
`M ≅ M ⊗ 𝟙 ⟶ M ⊗ P ⟶ M ⊗ Q` (`TauCeti.HopfModuleCat.shortExact_map_tensorLeft`), and `M ⊗ P` is
projective, hence injective. So this is an injective presentation of `M`, natural in `M`, and the
stable suspension is tensoring with `Q`
(`TauCeti.HopfModuleCat.stableSuspensionIsoTensorRight`). For a nonzero left integral `Λ`, the
map `c ↦ c • Λ` from the unit to the regular module (`TauCeti.BialgebraModule.integralMap`) is
`H`-linear and injective, and its cokernel
is `H ⧸ ∫` because the left integrals are the line `k ∙ Λ` (Larson–Sweedler,
`TauCeti.finrank_leftIntegral`). The regular module is projective, so this is such a sequence.

The quotient `H ⧸ ∫` does not depend on `Λ`; only the comparison isomorphism does.

Dually, tensoring `M` with a short exact sequence `K ⟶ P ⟶ 𝟙` with `P` projective gives a
projective presentation `M ⊗ K ⟶ M ⊗ P ⟶ M`, so the loop functor is tensoring with `K`
(`TauCeti.HopfModuleCat.stableLoopIsoTensorRight`). The counit `H ⟶ 𝟙`
(`TauCeti.BialgebraModule.counitMap`) is split by the unit, and its kernel is the augmentation
ideal.

## Main declarations

* `TauCeti.HopfModuleCat.tensorInjectivePresentation`: the injective presentation
  `M ⟶ M ⊗ P ⟶ M ⊗ Q` obtained by tensoring a short exact sequence `𝟙 ⟶ P ⟶ Q`.
* `TauCeti.HopfModuleCat.stableSuspensionIsoTensorRight`: the stable suspension is naturally
  isomorphic to tensoring with `Q`.
* `TauCeti.HopfModuleCat.integralQuotient`: the finite-dimensional module `H ⧸ ∫`.
* `TauCeti.HopfModuleCat.integralShortComplex` and its exactness
  `TauCeti.HopfModuleCat.integralShortComplex_shortExact`: the sequence `𝟙 ⟶ H ⟶ H ⧸ ∫` given
  by a nonzero left integral.
* `TauCeti.HopfModuleCat.stableSuspensionIsoTensorIntegralQuotient`: `T(M) ≅ M ⊗ (H ⧸ ∫)`,
  naturally in `M`.
* `TauCeti.HopfModuleCat.tensorProjectivePresentation` and
  `TauCeti.HopfModuleCat.stableLoopIsoTensorRight`: the loop functor is naturally isomorphic to
  tensoring with `K`, for a short exact sequence `K ⟶ P ⟶ 𝟙` with `P` projective.
* `TauCeti.HopfModuleCat.augmentationShortComplex`,
  `TauCeti.HopfModuleCat.augmentationShortComplex_shortExact` and
  `TauCeti.HopfModuleCat.stableLoopIsoTensorAugmentation`: `Ω(M) ≅ M ⊗ ker ε`, naturally in `M`.

## References

* M. Khovanov, *Hopfological algebra and categorification at a root of unity: the first steps*,
  J. Knot Theory Ramifications 25 (2016), §1, p. 3.
* Y. Qi, *Hopfological algebra*, Compos. Math. 150 (2014), §2.
* D. Happel, *Triangulated Categories in the Representation Theory of Finite Dimensional Algebras*,
  Chapter I, Section 2.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u v

namespace TauCeti.HopfModuleCat

open BialgebraModule

variable {k : Type u} [Field k] {H : Type v} [Ring H]

variable [HopfAlgebra k H] [FiniteDimensional k H]

section Presentation

variable (S : ShortComplex (HopfModuleCat k H)) (hS : S.ShortExact) [Projective S.X₂]
  (e : 𝟙_ (HopfModuleCat k H) ≅ S.X₁)

/-- Tensoring `M` on the left with a short exact sequence `𝟙 ⟶ P ⟶ Q` whose middle term is
projective gives an injective presentation `M ⟶ M ⊗ P ⟶ M ⊗ Q` of `M` for the canonical exact
structure. -/
-- The presentation's endpoints must compute when typing maps between presentations.
@[expose] def tensorInjectivePresentation (M : HopfModuleCat k H) :
    (ExactStructure.abelian (HopfModuleCat k H)).InjectivePresentation M where
  I := M ⊗ S.X₂
  K := M ⊗ S.X₃
  i := (ρ_ M).inv ≫ M ◁ (e.hom ≫ S.f)
  p := M ◁ S.g
  zero := by simp [← whiskerLeft_comp]
  conflation := by
    rw [ExactStructure.abelian_conflation]
    refine ShortComplex.shortExact_of_iso ?_ (shortExact_map_tensorLeft hS M)
    exact ShortComplex.isoMk (whiskerLeftIso M e.symm ≪≫ ρ_ M) (Iso.refl _) (Iso.refl _)
      (by simp [← whiskerLeft_comp_assoc]) (by simp)
  isInjective := by
    rw [ExactStructure.abelian_isInjective_iff, ← projective_iff_injective]
    infer_instance

@[simp]
theorem tensorInjectivePresentation_I (M : HopfModuleCat k H) :
    (tensorInjectivePresentation S hS e M).I = M ⊗ S.X₂ := (rfl)

@[simp]
theorem tensorInjectivePresentation_K (M : HopfModuleCat k H) :
    (tensorInjectivePresentation S hS e M).K = M ⊗ S.X₃ := (rfl)

@[simp]
theorem tensorInjectivePresentation_i (M : HopfModuleCat k H) :
    (tensorInjectivePresentation S hS e M).i = (ρ_ M).inv ≫ M ◁ (e.hom ≫ S.f) := (rfl)

@[simp]
theorem tensorInjectivePresentation_p (M : HopfModuleCat k H) :
    (tensorInjectivePresentation S hS e M).p = M ◁ S.g := (rfl)

/-- On the cokernel terms of the presentations `M ⟶ M ⊗ P ⟶ M ⊗ Q`, a morphism `f` induces
`f ▷ Q` in the projective stable category. -/
@[simp]
theorem projectiveStableFunctor_map_tensorInjectivePresentation_cokernelMap
    {X Y : HopfModuleCat k H} (f : X ⟶ Y) :
    (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.map
        ((tensorInjectivePresentation S hS e X).cokernelMap
          (tensorInjectivePresentation S hS e Y) f) =
      (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.map (f ▷ S.X₃) := by
  refine ExactStructure.projectiveStableFunctor_map_cokernelMap_eq
    (tensorInjectivePresentation S hS e X) (tensorInjectivePresentation S hS e Y) ?_ f
    (f ▷ S.X₂) (f ▷ S.X₃) ?_ ?_
  · rw [ExactStructure.abelian_isProjective_iff]
    exact inferInstanceAs (Projective (Y ⊗ S.X₂))
  · -- Reduce the presentation endpoints to align the dependent hom-group instances.
    dsimp only [tensorInjectivePresentation]
    rw [Category.assoc, whisker_exchange, ← rightUnitor_inv_naturality_assoc]
  · exact whisker_exchange f S.g

/-- The identity comparison of the cokernel terms of the presentations `M ⟶ M ⊗ P ⟶ M ⊗ Q` with
the tensor products `M ⊗ Q` is natural in the projective stable category. -/
private theorem projectiveStableFunctor_map_tensorInjectivePresentation_cokernelMap_comp
    {X Y : HopfModuleCat k H} (f : X ⟶ Y) :
    (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.map
          ((tensorInjectivePresentation S hS e X).cokernelMap
            (tensorInjectivePresentation S hS e Y) f) ≫
        (Iso.refl ((ExactStructure.abelian _).projectiveStableFunctor.obj (Y ⊗ S.X₃))).hom =
      (Iso.refl ((ExactStructure.abelian _).projectiveStableFunctor.obj (X ⊗ S.X₃))).hom ≫
        (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.map
          ((tensorRight S.X₃).map f) :=
  -- The cokernel terms are the tensor products only definitionally, beyond `simp`.
  (Category.comp_id _).trans
    ((projectiveStableFunctor_map_tensorInjectivePresentation_cokernelMap S hS e f).trans
      (Category.id_comp _).symm)

/-- **Suspension as a tensor product.** If `𝟙 ⟶ P ⟶ Q` is a short exact sequence of modules over
a finite-dimensional Hopf algebra with `P` projective, then the suspension of the stable module
category is naturally isomorphic to tensoring on the right with `Q`. -/
def stableSuspensionIsoTensorRight :
    (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor ⋙
        (abelian_isFrobenius k H).stableSuspension ≅
      tensorRight S.X₃ ⋙ (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor :=
  (abelian_isFrobenius k H).stableSuspensionIsoOfPresentations (tensorRight S.X₃)
    (tensorInjectivePresentation S hS e)
    (fun M ↦ Iso.refl ((ExactStructure.abelian _).projectiveStableFunctor.obj (M ⊗ S.X₃)))
    (projectiveStableFunctor_map_tensorInjectivePresentation_cokernelMap_comp S hS e)

/-- On an object represented by a module `M`, the component of
`stableSuspensionIsoTensorRight` compares the chosen suspension presentation of `M` with the
presentation `M ⟶ M ⊗ P ⟶ M ⊗ Q`. -/
@[simp]
theorem stableSuspensionIsoTensorRight_hom_app (M : HopfModuleCat k H) :
    (stableSuspensionIsoTensorRight S hS e).hom.app M =
      eqToHom ((abelian_isFrobenius k H).stableSuspension_obj_projectiveStableFunctor_obj M) ≫
        (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.map
          (((abelian_isFrobenius k H).suspensionPresentation M).cokernelMap
            (tensorInjectivePresentation S hS e M) (𝟙 M)) := by
  unfold stableSuspensionIsoTensorRight
  exact ((abelian_isFrobenius k H).stableSuspensionIsoOfPresentations_hom_app _ _ _
    (projectiveStableFunctor_map_tensorInjectivePresentation_cokernelMap_comp S hS e) M).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))

end Presentation

section LoopPresentation

variable (S : ShortComplex (HopfModuleCat k H)) (hS : S.ShortExact) [Projective S.X₂]
  (e : S.X₃ ≅ 𝟙_ (HopfModuleCat k H))

/-- Tensoring `M` on the left with a short exact sequence `K ⟶ P ⟶ 𝟙` whose middle term is
projective gives a projective presentation `M ⊗ K ⟶ M ⊗ P ⟶ M` of `M` for the canonical exact
structure. -/
-- The presentation's endpoints must compute when typing maps between presentations.
@[expose] def tensorProjectivePresentation (M : HopfModuleCat k H) :
    (ExactStructure.abelian (HopfModuleCat k H)).ProjectivePresentation M where
  K := M ⊗ S.X₁
  P := M ⊗ S.X₂
  i := M ◁ S.f
  p := M ◁ (S.g ≫ e.hom) ≫ (ρ_ M).hom
  zero := by rw [← whiskerLeft_comp_assoc, S.zero_assoc]; simp
  conflation := by
    rw [ExactStructure.abelian_conflation]
    refine ShortComplex.shortExact_of_iso ?_ (shortExact_map_tensorLeft hS M)
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (whiskerLeftIso M e ≪≫ ρ_ M)
      (by simp) (by simp)
  isProjective := by
    rw [ExactStructure.abelian_isProjective_iff]
    infer_instance

@[simp]
theorem tensorProjectivePresentation_K (M : HopfModuleCat k H) :
    (tensorProjectivePresentation S hS e M).K = M ⊗ S.X₁ := (rfl)

@[simp]
theorem tensorProjectivePresentation_P (M : HopfModuleCat k H) :
    (tensorProjectivePresentation S hS e M).P = M ⊗ S.X₂ := (rfl)

@[simp]
theorem tensorProjectivePresentation_i (M : HopfModuleCat k H) :
    (tensorProjectivePresentation S hS e M).i = M ◁ S.f := (rfl)

@[simp]
theorem tensorProjectivePresentation_p (M : HopfModuleCat k H) :
    (tensorProjectivePresentation S hS e M).p = M ◁ (S.g ≫ e.hom) ≫ (ρ_ M).hom := (rfl)

/-- On the kernel terms of the presentations `M ⊗ K ⟶ M ⊗ P ⟶ M`, a morphism `f` induces
`f ▷ K` in the projective stable category. -/
@[simp]
theorem projectiveStableFunctor_map_tensorProjectivePresentation_kernelMap
    {X Y : HopfModuleCat k H} (f : X ⟶ Y) :
    (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.map
        ((tensorProjectivePresentation S hS e X).kernelMap
          (tensorProjectivePresentation S hS e Y) f) =
      (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.map (f ▷ S.X₁) := by
  refine ExactStructure.projectiveStableFunctor_map_kernelMap_eq
    (tensorProjectivePresentation S hS e X) (tensorProjectivePresentation S hS e Y) f
    (f ▷ S.X₂) (f ▷ S.X₁) ?_ ?_
  · -- Reduce the presentation endpoints to align the dependent hom-group instances.
    dsimp only [tensorProjectivePresentation]
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  · exact (whisker_exchange f S.f).symm

/-- **Loops as a tensor product.** If `K ⟶ P ⟶ 𝟙` is a short exact sequence of modules over a
finite-dimensional Hopf algebra with `P` projective, then the loop functor of the stable module
category is naturally isomorphic to tensoring on the right with `K`. -/
def stableLoopIsoTensorRight :
    (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor ⋙
        (abelian_isFrobenius k H).enoughProjectives.stableLoop ≅
      tensorRight S.X₁ ⋙ (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor :=
  NatIso.ofComponents
    (fun M ↦ (abelian_isFrobenius k H).enoughProjectives.stableLoopObjIso
      (tensorProjectivePresentation S hS e M))
    fun f ↦
      ((abelian_isFrobenius k H).enoughProjectives.stableLoop_map_comp_stableLoopObjIso_hom
        _ _ f).trans
        (congrArg (_ ≫ ·)
          (projectiveStableFunctor_map_tensorProjectivePresentation_kernelMap S hS e f))

/-- The component of `stableLoopIsoTensorRight` at a module `M` is the comparison of the stable
loop object of `M` with the kernel term of the presentation `M ⊗ K ⟶ M ⊗ P ⟶ M`. -/
@[simp]
theorem stableLoopIsoTensorRight_hom_app (M : HopfModuleCat k H) :
    (stableLoopIsoTensorRight S hS e).hom.app M =
      ((abelian_isFrobenius k H).enoughProjectives.stableLoopObjIso
        (tensorProjectivePresentation S hS e M)).hom := (rfl)

end LoopPresentation

section Integral

variable (k H) in
/-- The regular module `H`, with carrier in the universe of `k`. -/
abbrev regular : HopfModuleCat k H :=
  (FiniteHopfModuleCat.ofShrink k H H).obj

variable (k H) in
/-- The quotient `H ⧸ ∫` of the regular module by its left integrals, a finite-dimensional module
(an object of `FiniteHopfModuleCat k H`) with carrier in the universe of `k`. Tensoring with it
models the suspension of the stable module category
(`TauCeti.HopfModuleCat.stableSuspensionIsoTensorIntegralQuotient`). -/
abbrev integralQuotient : HopfModuleCat k H :=
  (FiniteHopfModuleCat.ofShrink k H (H ⧸ leftIntegralIdeal k H)).obj

/-- The regular module is projective. -/
instance projective_regular : Projective (regular k H) :=
  have : Module.Projective H (FiniteHopfModuleCat.ofShrink k H H) :=
    Module.Projective.of_equiv (FiniteHopfModuleCat.ofShrinkEquiv k H H).symm
  projective_of_module_projective (regular k H)

/-- The short complex `𝟙 ⟶ H ⟶ H ⧸ ∫`, whose first map sends a scalar `c` to `c • Λ` for a left
integral `Λ` and whose second map is the quotient map. -/
-- The terms of the complex must compute when it is fed to `stableSuspensionIsoTensorRight`.
@[expose] def integralShortComplex {Λ : H} (hΛ : Λ ∈ leftIntegral k H) :
    ShortComplex (HopfModuleCat k H) :=
  ShortComplex.mk (X₁ := 𝟙_ (HopfModuleCat k H)) (X₂ := regular k H) (X₃ := integralQuotient k H)
    (ModuleCat.ofHom ((FiniteHopfModuleCat.ofShrinkEquiv k H H).symm.toLinearMap ∘ₗ
      integralMap hΛ))
    (ModuleCat.ofHom ((FiniteHopfModuleCat.ofShrinkEquiv k H _).symm.toLinearMap ∘ₗ
      (leftIntegralIdeal k H).mkQ ∘ₗ (FiniteHopfModuleCat.ofShrinkEquiv k H H).toLinearMap)) <| by
    ext c
    simp only [hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, Submodule.mkQ_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply, LinearEquiv.map_eq_zero_iff,
      Submodule.Quotient.mk_eq_zero, mem_leftIntegralIdeal]
    exact integralMap_mem_leftIntegral hΛ c

@[simp]
theorem integralShortComplex_X₁ {Λ : H} (hΛ : Λ ∈ leftIntegral k H) :
    (integralShortComplex hΛ).X₁ = 𝟙_ (HopfModuleCat k H) := (rfl)

@[simp]
theorem integralShortComplex_X₂ {Λ : H} (hΛ : Λ ∈ leftIntegral k H) :
    (integralShortComplex hΛ).X₂ = regular k H := (rfl)

@[simp]
theorem integralShortComplex_X₃ {Λ : H} (hΛ : Λ ∈ leftIntegral k H) :
    (integralShortComplex hΛ).X₃ = integralQuotient k H := (rfl)

/-- The first map of `𝟙 ⟶ H ⟶ H ⧸ ∫` sends a scalar `c` to `c • Λ`. -/
@[simp]
theorem integralShortComplex_f_hom_apply {Λ : H} (hΛ : Λ ∈ leftIntegral k H) (c : Trivial k H) :
    (integralShortComplex hΛ).f.hom c =
      (FiniteHopfModuleCat.ofShrinkEquiv k H H).symm (integralMap hΛ c) := (rfl)

/-- The second map of `𝟙 ⟶ H ⟶ H ⧸ ∫` is the quotient map. -/
@[simp]
theorem integralShortComplex_g_hom_apply {Λ : H} (hΛ : Λ ∈ leftIntegral k H) (x : regular k H) :
    (integralShortComplex hΛ).g.hom x =
      (FiniteHopfModuleCat.ofShrinkEquiv k H _).symm
        (Submodule.Quotient.mk (p := leftIntegralIdeal k H)
          (FiniteHopfModuleCat.ofShrinkEquiv k H H x)) := (rfl)

instance projective_integralShortComplex_X₂ {Λ : H} (hΛ : Λ ∈ leftIntegral k H) :
    Projective (integralShortComplex hΛ).X₂ :=
  projective_regular

/-- For a nonzero left integral `Λ`, the sequence `𝟙 ⟶ H ⟶ H ⧸ ∫` is short exact: the left
integrals are the line spanned by `Λ` (Larson–Sweedler). -/
theorem integralShortComplex_shortExact {Λ : H} (hΛ : Λ ∈ leftIntegral k H) (hΛ0 : Λ ≠ 0) :
    (integralShortComplex hΛ).ShortExact := by
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one
    (finrank_leftIntegral k H) hΛ hΛ0
  refine shortExact_of_ladder _ (LinearEquiv.refl k (Trivial k H))
    ((FiniteHopfModuleCat.ofShrinkEquiv k H H).restrictScalars k)
    ((FiniteHopfModuleCat.ofShrinkEquiv k H _).restrictScalars k)
    (f := (integralMap hΛ).restrictScalars k) (g := (leftIntegralIdeal k H).mkQ.restrictScalars k)
    (LinearMap.ext fun c ↦ ((FiniteHopfModuleCat.ofShrinkEquiv k H H).apply_symm_apply _).symm)
    (LinearMap.ext fun x ↦ ((FiniteHopfModuleCat.ofShrinkEquiv k H _).apply_symm_apply _).symm)
    (fun a b h ↦ (trivialEquiv k H).injective <| smul_left_injective k hΛ0 <| by simpa using h)
    (leftIntegralIdeal k H).mkQ_surjective fun x ↦ ?_
  rw [LinearMap.restrictScalars_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_leftIntegralIdeal, hspan, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨(trivialEquiv k H).symm c, by simpa using hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨trivialEquiv k H c, by simpa using hc⟩⟩

/-- **Khovanov's model of the suspension.** For a finite-dimensional Hopf algebra and a nonzero
left integral `Λ`, the suspension of the stable module category is naturally isomorphic to
tensoring on the right with `H ⧸ ∫`: `T(M) ≅ M ⊗ (H ⧸ ∫)`. -/
def stableSuspensionIsoTensorIntegralQuotient {Λ : H} (hΛ : Λ ∈ leftIntegral k H) (hΛ0 : Λ ≠ 0) :
    (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor ⋙
        (abelian_isFrobenius k H).stableSuspension ≅
      tensorRight (integralQuotient k H) ⋙
        (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor :=
  stableSuspensionIsoTensorRight (integralShortComplex hΛ)
    (integralShortComplex_shortExact hΛ hΛ0) (Iso.refl _)

/-- On an object represented by a module `M`, the component of
`stableSuspensionIsoTensorIntegralQuotient` compares the chosen suspension presentation of `M`
with the presentation `M ⟶ M ⊗ H ⟶ M ⊗ (H ⧸ ∫)`. -/
@[simp]
theorem stableSuspensionIsoTensorIntegralQuotient_hom_app {Λ : H} (hΛ : Λ ∈ leftIntegral k H)
    (hΛ0 : Λ ≠ 0) (M : HopfModuleCat k H) :
    (stableSuspensionIsoTensorIntegralQuotient hΛ hΛ0).hom.app M =
      eqToHom ((abelian_isFrobenius k H).stableSuspension_obj_projectiveStableFunctor_obj M) ≫
        (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor.map
          (((abelian_isFrobenius k H).suspensionPresentation M).cokernelMap
            (tensorInjectivePresentation (integralShortComplex hΛ)
              (integralShortComplex_shortExact hΛ hΛ0) (Iso.refl _) M) (𝟙 M)) :=
  stableSuspensionIsoTensorRight_hom_app _ _ _ M

variable (k H) in
/-- The augmentation ideal `ker ε` of `H`, a finite-dimensional module with carrier in the
universe of `k`. Tensoring with it models the loop functor of the stable module category
(`TauCeti.HopfModuleCat.stableLoopIsoTensorAugmentation`). -/
abbrev augmentation : HopfModuleCat k H :=
  (FiniteHopfModuleCat.ofShrink k H (HopfIdeal.augmentation k H).toIdeal).obj

variable (k H) in
/-- The short complex `ker ε ⟶ H ⟶ 𝟙`, whose first map is the inclusion of the augmentation
ideal and whose second map is the counit. -/
-- The terms of the complex must compute when it is fed to `stableLoopIsoTensorRight`.
@[expose] def augmentationShortComplex : ShortComplex (HopfModuleCat k H) :=
  ShortComplex.mk (X₁ := augmentation k H) (X₂ := regular k H) (X₃ := 𝟙_ (HopfModuleCat k H))
    (ModuleCat.ofHom ((FiniteHopfModuleCat.ofShrinkEquiv k H H).symm.toLinearMap ∘ₗ
      (HopfIdeal.augmentation k H).toIdeal.subtype ∘ₗ
        (FiniteHopfModuleCat.ofShrinkEquiv k H _).toLinearMap))
    (ModuleCat.ofHom (counitMap k H ∘ₗ (FiniteHopfModuleCat.ofShrinkEquiv k H H).toLinearMap)) <| by
    ext x
    refine (trivialEquiv k H).injective ?_
    simpa using (HopfIdeal.mem_augmentation k H).1
      (HopfIdeal.mem_toIdeal.1 ((FiniteHopfModuleCat.ofShrinkEquiv k H _) x).property)

@[simp]
theorem augmentationShortComplex_X₁ : (augmentationShortComplex k H).X₁ = augmentation k H :=
  (rfl)

@[simp]
theorem augmentationShortComplex_X₂ : (augmentationShortComplex k H).X₂ = regular k H := (rfl)

@[simp]
theorem augmentationShortComplex_X₃ :
    (augmentationShortComplex k H).X₃ = 𝟙_ (HopfModuleCat k H) := (rfl)

/-- The first map of `ker ε ⟶ H ⟶ 𝟙` is the inclusion of the augmentation ideal. -/
@[simp]
theorem augmentationShortComplex_f_hom_apply (x : augmentation k H) :
    (augmentationShortComplex k H).f.hom x =
      (FiniteHopfModuleCat.ofShrinkEquiv k H H).symm
        (FiniteHopfModuleCat.ofShrinkEquiv k H (HopfIdeal.augmentation k H).toIdeal x : H) :=
  (rfl)

/-- The second map of `ker ε ⟶ H ⟶ 𝟙` is the counit. -/
@[simp]
theorem augmentationShortComplex_g_hom_apply (x : regular k H) :
    (augmentationShortComplex k H).g.hom x =
      counitMap k H (FiniteHopfModuleCat.ofShrinkEquiv k H H x) := (rfl)

instance projective_augmentationShortComplex_X₂ :
    Projective (augmentationShortComplex k H).X₂ :=
  projective_regular

variable (k H) in
/-- The sequence `ker ε ⟶ H ⟶ 𝟙` is short exact: the counit is split by the unit. -/
theorem augmentationShortComplex_shortExact : (augmentationShortComplex k H).ShortExact := by
  refine shortExact_of_ladder _ ((FiniteHopfModuleCat.ofShrinkEquiv k H _).restrictScalars k)
    ((FiniteHopfModuleCat.ofShrinkEquiv k H H).restrictScalars k) (LinearEquiv.refl k (Trivial k H))
    (f := (HopfIdeal.augmentation k H).toIdeal.subtype.restrictScalars k)
    (g := (counitMap k H).restrictScalars k)
    (LinearMap.ext fun x ↦ ((FiniteHopfModuleCat.ofShrinkEquiv k H H).apply_symm_apply _).symm)
    (LinearMap.ext fun _ ↦ rfl) Subtype.val_injective
    (fun c ↦ ⟨algebraMap k H (trivialEquiv k H c), (trivialEquiv k H).injective (by simp)⟩)
    fun x ↦ ?_
  rw [LinearMap.restrictScalars_apply, ← (trivialEquiv k H).map_eq_zero_iff,
    trivialEquiv_counitMap]
  refine ⟨fun h ↦ ⟨⟨x, HopfIdeal.mem_toIdeal.2 ((HopfIdeal.mem_augmentation k H).2 h)⟩, rfl⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact (HopfIdeal.mem_augmentation k H).1 (HopfIdeal.mem_toIdeal.1 y.property)

/-- **The inverse suspension as a tensor product.** For a finite-dimensional Hopf algebra, the
loop functor of the stable module category, the inverse of its suspension, is naturally
isomorphic to tensoring on the right with the augmentation ideal: `Ω(M) ≅ M ⊗ ker ε`. -/
def stableLoopIsoTensorAugmentation :
    (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor ⋙
        (abelian_isFrobenius k H).enoughProjectives.stableLoop ≅
      tensorRight (augmentation k H) ⋙
        (ExactStructure.abelian (HopfModuleCat k H)).projectiveStableFunctor :=
  stableLoopIsoTensorRight (augmentationShortComplex k H)
    (augmentationShortComplex_shortExact k H) (Iso.refl _)

/-- The component of `stableLoopIsoTensorAugmentation` at a module `M` is the comparison of the
stable loop object of `M` with the kernel term of the presentation `M ⊗ ker ε ⟶ M ⊗ H ⟶ M`. -/
@[simp]
theorem stableLoopIsoTensorAugmentation_hom_app (M : HopfModuleCat k H) :
    (stableLoopIsoTensorAugmentation (k := k) (H := H)).hom.app M =
      ((abelian_isFrobenius k H).enoughProjectives.stableLoopObjIso
        (tensorProjectivePresentation (augmentationShortComplex k H)
          (augmentationShortComplex_shortExact k H) (Iso.refl _) M)).hom :=
  stableLoopIsoTensorRight_hom_app _ _ _ M

end Integral

end TauCeti.HopfModuleCat
