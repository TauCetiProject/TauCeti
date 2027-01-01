/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.DualMap
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import TauCeti.CategoryTheory.Monoidal.Closed.Kernels
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.AlgebraicGeometry.Modules.Dual
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Restriction
import TauCeti.AlgebraicGeometry.Modules.Restriction.Lifting
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

/-!
# Internal Hom and short exact sequences

Let `0 → K → E → Q → 0` be a short exact sequence of `𝒪_X`-modules on a scheme `X`, with `Q` finite
locally free. For every `𝒪_X`-module `N` the sequence of internal Homs
`0 → 𝓗om(Q, N) → 𝓗om(E, N) → 𝓗om(K, N) → 0` is short exact. There is no condition on `E` or `K`.
The map `𝓗om(E, N) ⟶ 𝓗om(K, N)` is an epimorphism because the given sequence splits locally on `X`.

For `N` the structure sheaf, this says that the dual sequence `0 → Q^∨ → E^∨ → K^∨ → 0` is short
exact, where `M^∨` is the internal Hom from `M` to `𝒪_X`. If the middle term is the pullback `g^* M`
of a vector bundle `M` on `Y` along `g : X ⟶ Y`, the composite `g^* M^∨ ≅ (g^* M)^∨ ⟶ K^∨` is an
epimorphism too.

In the other variable, `𝓗om(E, -)` is exact and preserves injectives for a finite locally free `E`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.shortExact_pre_app`: the sequence of internal Homs is short
  exact;
* `AlgebraicGeometry.Scheme.Modules.shortExact_map_ihom`: `𝓗om(E, -)` preserves short exact
  sequences when `E` is finite locally free;
* `AlgebraicGeometry.Scheme.Modules.preservesInjectiveObjects_ihom`: `𝓗om(E, -)` preserves injective
  sheaves of modules when `E` is finite locally free;
* `CategoryTheory.ShortComplex.ShortExact.epi_pullbackDualMap`: for a short exact sequence
  `0 → K → g^* M → Q → 0` with `M` and `Q` finite locally free, `g^* M^∨ ⟶ K^∨` is an epimorphism.
* `AlgebraicGeometry.Scheme.Modules.Hom.exists_pullbackDualMap_comp_eq_of_exists_comp_eq`: if
  `K₁ ≤ K₂` are the kernels of two quotients of `g^* M`, then `g^* M^∨ ⟶ K₁^∨` factors through
  `g^* M^∨ ⟶ K₂^∨`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed

universe u

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} {S : ShortComplex X.Modules}

/-- For a short exact sequence `0 → K → E → Q → 0` with `Q` finite locally free, restriction
`𝓗om(E, N) ⟶ 𝓗om(K, N)` is an epimorphism. -/
private theorem epi_pre_app_of_shortExact (hS : S.ShortExact) (h₃ : isFiniteLocallyFree X S.X₃)
    (N : X.Modules) : Epi ((pre S.f).app N) := by
  have := hS.epi_g
  -- near each point the identity of `S.X₃` lifts through `S.g`
  choose V j hj hxj t ht using exists_restrict_lift_of_exact h₃
    (S := .mk S.g (0 : S.X₃ ⟶ S.X₃) comp_zero) ((ShortComplex.exact_iff_epi _ rfl).2 ‹_›) (𝟙 S.X₃)
    comp_zero
  have hc := jointlyFaithful_pullback_of_isOpenCover_opensRange j
    (.mk (top_le_iff.1 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxj x⟩))
  suffices ∀ x, Epi ((pullback (j x)).map ((pre S.f).app N)) from
    hc.jointlyReflectEpimorphisms.epi _
  intro x
  let F := pullback (j x)
  let e := restrictFunctorIsoPullback (j x)
  have hσ : (e.inv.app S.X₃ ≫ t x ≫ e.hom.app S.X₂) ≫ F.map S.g = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, ← e.hom.naturality, reassoc_of% ht x,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
  have hS' := hS.map_of_exact F
  let s : (S.map F).Splitting := .ofExactOfSection _ hS'.exact _ hσ hS'.mono_f
  -- so `S.f` has a retraction near `x`, and restriction along `S.f` has a section
  let r : F.obj S.X₂ ⟶ F.obj S.X₁ := s.r
  have hr : F.map S.f ≫ r = 𝟙 _ := s.f_r
  have : IsSplitEpi ((pre (F.map S.f)).app (F.obj N)) :=
    ⟨⟨(pre r).app _, by rw [← NatTrans.comp_app, ← pre_map, hr, pre_id, NatTrans.id_app]⟩⟩
  have : Epi (F.map ((pre S.f).app N) ≫ (F.ihomComparison S.X₁).app N) := by
    rw [F.map_pre_app_comp_ihomComparison_app]
    infer_instance
  exact (epi_comp_iff_of_isIso _ _).1 this

/-- **Internal Hom out of a short exact sequence with finite locally free quotient.** If
`0 → K → E → Q → 0` is a short exact sequence of `𝒪_X`-modules with `Q` finite locally free, then
`0 → 𝓗om(Q, N) → 𝓗om(E, N) → 𝓗om(K, N) → 0` is short exact for every `𝒪_X`-module `N`. For
`N = 𝟙_ X.Modules`, the structure sheaf, this is the dual sequence `0 → Q^∨ → E^∨ → K^∨ → 0`. -/
theorem shortExact_pre_app (hS : S.ShortExact) (h₃ : isFiniteLocallyFree X S.X₃) (N : X.Modules) :
    (S.ihomShortComplex N).ShortExact := by
  have := hS.epi_g
  have := epi_pre_app_of_shortExact hS h₃ N
  exact hS.exact.ihomShortComplex_shortExact N

/-- **Internal Hom from a vector bundle is exact.** For a finite locally free sheaf `E`, the functor
`𝓗om(E, -) ≅ E^∨ ⊗ -` preserves short exact sequences of sheaves of modules. -/
theorem shortExact_map_ihom (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType]
    (hS : S.ShortExact) : (S.map (ihom E)).ShortExact := by
  have : PreservesColimits (ihom E) :=
    preservesColimits_of_natIso (asIso (TauCeti.dualTensorIhom E))
  have : PreservesLimits (ihom E) := (ihom.adjunction E).rightAdjoint_preservesLimits
  exact hS.map_of_exact (ihom E)

/-- **Internal Hom from a vector bundle preserves injectives.** For a finite locally free sheaf `E`,
the functor `𝓗om(E, -)` sends injective sheaves of modules to injective ones: `E` is flat, so its
left adjoint `E ⊗ -` preserves monomorphisms. -/
instance preservesInjectiveObjects_ihom (E : X.Modules) [E.IsLocallyFree] [E.IsFiniteType] :
    (ihom E).PreservesInjectiveObjects := by
  have : PreservesLimits (tensorLeft E) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree E
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (ihom.adjunction E)

/-- For a short exact sequence `0 → K → g^* M → Q → 0` with `M` and `Q` finite locally free,
restriction of functionals `g^* M^∨ ⟶ K^∨` is an epimorphism. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.epi_pullbackDualMap {Y : Scheme.{u}}
    {g : X ⟶ Y} {M : Y.Modules} {K Q : X.Modules} {i : K ⟶ (pullback g).obj M}
    {q : (pullback g).obj M ⟶ Q} {w : i ≫ q = 0} (hS : (ShortComplex.mk i q w).ShortExact)
    (hM : isFiniteLocallyFree Y M) (hQ : isFiniteLocallyFree X Q) : Epi i.pullbackDualMap := by
  have := epi_pre_app_of_shortExact hS hQ (𝟙_ X.Modules)
  have := FiniteLocallyFreeSheaf.isIso_pullbackInternalDualComparison g ⟨M, hM⟩
  rw [Hom.pullbackDualMap_def]
  infer_instance

/-- **Duals of nested kernels are nested in the opposite order.** Let `i₁ : K₁ ⟶ g^* M` and
`p₁ : g^* M ⟶ Q₁` compose to zero, and let `i₂ : K₂ ⟶ g^* M` be a kernel of `p₂ : g^* M ⟶ Q₂`. If
`p₂` factors through `p₁`, then `i₁` factors through `i₂`, so restriction of functionals
`g^* M^∨ ⟶ K₁^∨` factors through `g^* M^∨ ⟶ K₂^∨`. -/
theorem Hom.exists_pullbackDualMap_comp_eq_of_exists_comp_eq {Y : Scheme.{u}} {g : X ⟶ Y}
    {M : Y.Modules} {K₁ K₂ Q₁ Q₂ : X.Modules} {i₁ : K₁ ⟶ (pullback g).obj M}
    {p₁ : (pullback g).obj M ⟶ Q₁} (w₁ : i₁ ≫ p₁ = 0) {i₂ : K₂ ⟶ (pullback g).obj M}
    {p₂ : (pullback g).obj M ⟶ Q₂} {w₂ : i₂ ≫ p₂ = 0} (hS₂ : (ShortComplex.mk i₂ p₂ w₂).Exact)
    [Mono i₂] (h : ∃ r, p₁ ≫ r = p₂) :
    ∃ r, i₂.pullbackDualMap ≫ r = i₁.pullbackDualMap := by
  obtain ⟨r, hr⟩ := h
  -- `i₁` vanishes after `p₂`, so it factors through the kernel `i₂` of `p₂`
  have hi : i₁ ≫ p₂ = 0 := by rw [← hr, reassoc_of% w₁, zero_comp]
  exact ⟨(pre (hS₂.lift i₁ hi)).app (𝟙_ X.Modules), by
    rw [← Hom.pullbackDualMap_comp, hS₂.lift_f]⟩

end AlgebraicGeometry.Scheme.Modules
