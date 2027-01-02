/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Vanishing
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-!
# Restriction of modules to a closed subscheme

For a scheme morphism `i : X ⟶ S` with kernel ideal `J`, the sequence
`M ⊗ J ⟶ M ⟶ i_* i^* M` is a short complex, natural in the sheaf of modules `M`.
For a closed immersion it is exact and the second arrow is epi.

The restriction sequence and its naturality map are adapted from Richard Eager's unpublished
Lean formalization of Grassmannians.

## Main results

* `AlgebraicGeometry.Scheme.Hom.tensorKerSequenceMap`: the morphism of restriction sequences
  induced by a module map for any scheme morphism `i`.

For a closed immersion `i`:

* `AlgebraicGeometry.Scheme.Hom.isIso_unit_app_iff_tensorSheafι_eq_zero`: `M ⟶ i_* i^* M` is an
  isomorphism if and only if `M ⊗ J ⟶ M` is zero.
* `AlgebraicGeometry.Scheme.Hom.exact_tensorSheafι_unit_app`: `M ⊗ J ⟶ M ⟶ i_* i^* M` is exact.
* `AlgebraicGeometry.Scheme.Hom.exists_comp_tensorSheafι_eq_iff`: if `N ⊗ J ⟶ N` is mono, a morphism
  `A ⟶ N` factors through it exactly when its pullback along `i` is zero.
* `AlgebraicGeometry.Scheme.Hom.shortExact_tensorKerSequence`: this sequence is short exact
  when its first arrow is mono.
* `AlgebraicGeometry.Scheme.Hom.isIso_tensorPushforwardHom_of_isClosedImmersion`: the projection
  formula `M ⊗ i_* N ≅ i_* (i^* M ⊗ N)`.

These statements hold for arbitrary sheaves of modules.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Scheme.Modules
  TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (i : X ⟶ S) [IsClosedImmersion i]

omit [IsClosedImmersion i] in
/-- The ideal sheaf of a morphism `i` kills pushforwards along `i`. -/
theorem tensorSheafι_pushforward_eq_zero (G : X.Modules) :
    i.ker.tensorSheafι ((pushforward i).obj G) = 0 :=
  (i.ker.tensorSheafι_eq_zero_iff _).2 (i.ker_ideal_le_annihilator_pushforward G)

omit [IsClosedImmersion i] in
/-- The multiplication `M ⊗ J ⟶ M` by the ideal sheaf `J` of `i` followed by the unit
`M ⟶ i_* i^* M` is zero. -/
theorem tensorSheafι_comp_unit_app_eq_zero (M : S.Modules) :
    i.ker.tensorSheafι M ≫ (pullbackPushforwardAdjunction i).unit.app M = 0 := by
  rw [← IdealSheafData.tensorSheafι_naturality]
  dsimp only [Functor.comp_obj]
  rw [i.tensorSheafι_pushforward_eq_zero, comp_zero]

/-- For a closed immersion `i`, the unit `M ⟶ i_* i^* M` is an isomorphism if and only if
multiplication by the ideal sheaf of `i` is zero on `M`. -/
theorem isIso_unit_app_iff_tensorSheafι_eq_zero (M : S.Modules) :
    IsIso ((pullbackPushforwardAdjunction i).unit.app M) ↔ i.ker.tensorSheafι M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    isIso_unit_app_of_ker_ideal_le_annihilator i M ((i.ker.tensorSheafι_eq_zero_iff M).1 h)⟩
  exact (cancel_mono ((pullbackPushforwardAdjunction i).unit.app M)).1
    ((i.tensorSheafι_comp_unit_app_eq_zero M).trans zero_comp.symm)

/-- For a closed immersion `i` with ideal sheaf `J`, the sequence
`M ⊗ J ⟶ M ⟶ i_* i^* M` is exact. -/
theorem exact_tensorSheafι_unit_app (M : S.Modules) :
    (ShortComplex.mk _ _ (i.tensorSheafι_comp_unit_app_eq_zero M)).Exact := by
  let μ := i.ker.tensorSheafι M
  let η := (pullbackPushforwardAdjunction i).unit
  -- the cokernel `Q` of the multiplication is killed by the ideal, so it is a pushforward
  have hQ : i.ker.tensorSheafι (cokernel μ) = 0 := by
    have : (tensorRight i.ker.sheaf).PreservesEpimorphisms := inferInstance
    have : Epi (cokernel.π μ ▷ i.ker.sheaf) :=
      inferInstanceAs (Epi ((tensorRight i.ker.sheaf).map (cokernel.π μ)))
    rw [← cancel_epi (cokernel.π μ ▷ i.ker.sheaf), IdealSheafData.tensorSheafι_naturality,
      cokernel.condition, comp_zero]
  have := (i.isIso_unit_app_iff_tensorSheafι_eq_zero (cokernel μ)).2 hQ
  -- so `M ⟶ Q` factors through the unit, and the kernel of the unit is the image of `μ`
  let r := (pushforward i).map ((Modules.pullback i).map (cokernel.π μ)) ≫ inv (η.app (cokernel μ))
  have hr : η.app M ≫ r = cokernel.π μ := by
    have h : cokernel.π μ ≫ η.app (cokernel μ) =
      η.app M ≫ (pushforward i).map ((Modules.pullback i).map (cokernel.π μ)) := η.naturality _
    rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).2 ?_
  exact (congrArg (kernel.ι (η.app M) ≫ ·) hr).symm.trans
    ((kernel.condition_assoc (η.app M) r).trans zero_comp)

/-- **Morphisms vanishing along a closed subscheme.** Let `i` be a closed immersion with ideal sheaf
`J` such that `N ⊗ J ⟶ N` is a monomorphism, for instance because `N` is a vector bundle. A morphism
`u : A ⟶ N` factors through `N ⊗ J` exactly when its pullback along `i` is zero. -/
theorem exists_comp_tensorSheafι_eq_iff {A N : S.Modules} [Mono (i.ker.tensorSheafι N)]
    (u : A ⟶ N) : (∃ v : A ⟶ N ⊗ i.ker.sheaf, v ≫ i.ker.tensorSheafι N = u) ↔
      (Modules.pullback i).map u = 0 := by
  let adj := pullbackPushforwardAdjunction i
  have h : (Modules.pullback i).map u = 0 ↔ u ≫ adj.unit.app N = 0 := by
    rw [← (adj.homEquiv _ _).injective.eq_iff, adj.homEquiv_unit, ← adj.unit_naturality,
      adj.homEquiv_unit, Functor.map_zero, comp_zero]
  rw [h]
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨v, rfl⟩
    rw [Category.assoc, i.tensorSheafι_comp_unit_app_eq_zero, comp_zero]
  · exact ⟨(i.exact_tensorSheafι_unit_app N).lift u hu,
      (i.exact_tensorSheafι_unit_app N).lift_f _ _⟩

omit [IsClosedImmersion i] in
/-- If `N ⊗ J ⟶ N` is a monomorphism, a morphism `u : A ⟶ N` factors through `N ⊗ J` exactly when
its restriction to the closed subscheme `V(J)` is zero. -/
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.exists_comp_tensorSheafι_eq_iff
    (J : S.IdealSheafData) {A N : S.Modules} [Mono (J.tensorSheafι N)] (u : A ⟶ N) :
    (∃ v : A ⟶ N ⊗ J.sheaf, v ≫ J.tensorSheafι N = u) ↔
      (Modules.pullback J.subschemeι).map u = 0 := by
  have : Mono (J.subschemeι.ker.tensorSheafι N) := by rwa [J.ker_subschemeι]
  have h := J.subschemeι.exists_comp_tensorSheafι_eq_iff u
  rwa [J.ker_subschemeι] at h

omit [IsClosedImmersion i] in
/-- A morphism to the tensor unit factors through the ideal sheaf exactly when it vanishes
on the corresponding closed subscheme. -/
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.exists_comp_sheafιUnit_eq_iff
    (J : S.IdealSheafData) {A : S.Modules} (u : A ⟶ 𝟙_ S.Modules) :
    (∃ v : A ⟶ J.sheaf, v ≫ J.sheafιUnit = u) ↔ (Modules.pullback J.subschemeι).map u = 0 := by
  have : Mono (J.tensorSheafι (𝟙_ S.Modules)) := by
    rw [J.tensorSheafι_tensorUnit]
    infer_instance
  rw [← J.exists_comp_tensorSheafι_eq_iff u, J.tensorSheafι_tensorUnit]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v ≫ (λ_ J.sheaf).inv, by simp only [Category.assoc, Iso.inv_hom_id_assoc]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v ≫ (λ_ J.sheaf).hom, Category.assoc ..⟩

-- The types of the three map component lemmas below require the objects to reduce.
/-- The sequence `E ⊗ J ⟶ E ⟶ i_* i^* E` for a morphism `i` with kernel ideal `J`. -/
@[expose, simps] noncomputable def tensorKerSequence (E : S.Modules) : ShortComplex S.Modules :=
  ShortComplex.mk (i.ker.tensorSheafι E) ((pullbackPushforwardAdjunction i).unit.app E)
    (i.tensorSheafι_comp_unit_app_eq_zero E)

omit [IsClosedImmersion i] in
theorem tensorKerSequence_eq_mk (E : S.Modules) :
    i.tensorKerSequence E =
      ShortComplex.mk (i.ker.tensorSheafι E) ((pullbackPushforwardAdjunction i).unit.app E)
        (i.tensorSheafι_comp_unit_app_eq_zero E) :=
  (rfl)

/-- Restricting a module to a closed subscheme gives a short exact sequence whenever
multiplication by the ideal of the immersion is mono. This holds for every vector bundle. -/
theorem shortExact_tensorKerSequence (E : S.Modules)
    [h : Mono (i.ker.tensorSheafι E)] :
    (i.tensorKerSequence E).ShortExact :=
  .mk' (i.exact_tensorSheafι_unit_app E) h
    (epi_pullbackPushforwardAdjunction_unit_app i E)

/-- The restriction sequence is natural in the module. -/
noncomputable def tensorKerSequenceMap {E F : S.Modules} (a : E ⟶ F) :
    i.tensorKerSequence E ⟶ i.tensorKerSequence F where
  τ₁ := a ▷ i.ker.sheaf
  τ₂ := a
  τ₃ := (pushforward i).map ((Modules.pullback i).map a)
  comm₁₂ := i.ker.tensorSheafι_naturality a
  comm₂₃ := (pullbackPushforwardAdjunction i).unit.naturality a

section

omit [IsClosedImmersion i]

variable {E F : S.Modules} (a : E ⟶ F)

@[simp]
lemma tensorKerSequenceMap_τ₁ : (i.tensorKerSequenceMap a).τ₁ = a ▷ i.ker.sheaf :=
  (rfl)

@[simp]
lemma tensorKerSequenceMap_τ₂ : (i.tensorKerSequenceMap a).τ₂ = a :=
  (rfl)

@[simp]
lemma tensorKerSequenceMap_τ₃ :
    (i.tensorKerSequenceMap a).τ₃ = (pushforward i).map ((Modules.pullback i).map a) :=
  (rfl)

end

/-- **The projection formula for a closed immersion.** For sheaves of modules `M` on `S` and `N` on
`X`, the projection morphism `M ⊗ i_* N ⟶ i_* (i^* M ⊗ N)` is an isomorphism. -/
instance isIso_tensorPushforwardHom_of_isClosedImmersion (M : S.Modules)
    (N : X.Modules) : IsIso (i.tensorPushforwardHom M N) := by
  -- the source is annihilated by the ideal sheaf, so the unit is an isomorphism there
  have : IsIso ((pullbackPushforwardAdjunction i).unit.app (M ⊗ (pushforward i).obj N)) :=
    (i.isIso_unit_app_iff_tensorSheafι_eq_zero _).2
      (i.ker.tensorSheafι_tensor_eq_zero_right M (i.tensorSheafι_pushforward_eq_zero N))
  -- and the transpose is an isomorphism because the counit is
  rw [← ((pullbackPushforwardAdjunction i).homEquiv _ _).apply_symm_apply
    (i.tensorPushforwardHom M N), Scheme.Hom.homEquiv_symm_tensorPushforwardHom,
    Adjunction.homEquiv_unit]
  infer_instance

end AlgebraicGeometry.Scheme.Hom
