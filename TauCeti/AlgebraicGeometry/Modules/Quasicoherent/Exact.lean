/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.Algebra.Category.ModuleCat.Kernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.WeakSerre
import TauCeti.LinearAlgebra.Exact

/-!
# Exactness of quasicoherent modules and their sections over affine opens

Over an affine open of an arbitrary scheme, taking sections carries a complex
`M₁ ⟶ M₂ ⟶ M₃` of quasicoherent module sheaves that is exact in the category of all module
sheaves to an exact sequence of modules. Sections are left exact, the kernel of `M₂ ⟶ M₃` is
quasicoherent, and an epimorphism between quasicoherent modules is surjective on sections over
an affine open (`AlgebraicGeometry.Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen`);
applied to the map from `M₁` onto that kernel, this gives exactness in the middle. In particular
sections over an affine open take short exact sequences of module sheaves with quasicoherent end
terms to short exact sequences of modules
(`AlgebraicGeometry.Scheme.Modules.shortExact_map_sectionsFunctor`), so sections of the quotient
lift to the middle term (`AlgebraicGeometry.Scheme.Modules.exists_comp_eq_of_shortExact`); these
sequences split when the quotient has projective sections
(`AlgebraicGeometry.Scheme.Modules.nonempty_linearEquiv_prod_sections`).

Over an arbitrary open, and for arbitrary modules, sections are exact if `M₁ ⟶ M₂` is a
monomorphism (`AlgebraicGeometry.Scheme.Modules.exact_app_of_mono`).

This turns resolutions of quasicoherent sheaves into resolutions of their modules of sections over
affine opens, as used for pseudo-coherent sheaves.

In the other direction, exactness can be checked on sections over one affine open cover: a complex
`M₁ ⟶ M₂ ⟶ M₃` of module sheaves is exact if the kernel of `M₂ ⟶ M₃` is quasicoherent, for
instance if `M₂` and `M₃` are, and the sections over each member of the cover are exact
(`AlgebraicGeometry.Scheme.Modules.exact_of_forall_exact_app`). The case `M₃ = 0` is
`AlgebraicGeometry.Scheme.Modules.Hom.epi_of_forall_surjective_app`, and the case `M₁ = 0` is
`AlgebraicGeometry.Scheme.Modules.Hom.mono_of_forall_injective_app`. Likewise a morphism `M ⟶ N`
with `M` quasicoherent factors through a submodule of `N` if its values on the sections over each
member of the cover lie in that submodule
(`AlgebraicGeometry.Scheme.Modules.exists_comp_eq_of_forall_range_app_subset`).

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.6.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- **Sections are left exact.** A complex `M₁ ⟶ M₂ ⟶ M₃` of module sheaves that is exact, with
`M₁ ⟶ M₂` a monomorphism, gives an exact sequence of sections over every open. -/
theorem exact_app_of_mono {S : ShortComplex X.Modules} (hS : S.Exact) [Mono S.f] (U : X.Opens) :
    Function.Exact (S.f.app U) (S.g.app U) := by
  let T : X.Modules ⥤ _ := SheafOfModules.evaluation X.ringCatSheaf (Opposite.op U)
  have : PreservesFiniteLimits T :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf _))
  have : T.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_terminal_object
  -- `(S.map T).f` and `(S.map T).g` are the components of `S.f` and `S.g` at `U`, as maps of
  -- modules.
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hS.map_of_mono_of_preservesKernel T ‹_› inferInstance)

/-- Sections over an affine open are exact on quasicoherent modules: a complex
`M₁ ⟶ M₂ ⟶ M₃` of quasicoherent module sheaves that is exact in the ambient category of module
sheaves gives an exact sequence of sections over every affine open. -/
theorem exact_app_of_isAffineOpen {S : ShortComplex X.Modules} (hS : S.Exact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] (U : X.Opens)
    (hU : IsAffineOpen U) : Function.Exact (S.f.app U) (S.g.app U) := by
  -- Sections are left exact: a section killed by `S.g` comes from the kernel of `S.g`.
  let K : ShortComplex X.Modules := ShortComplex.mk (kernel.ι S.g) S.g (kernel.condition S.g)
  have hK : Function.Exact ((kernel.ι S.g).app U) (S.g.app U) :=
    exact_app_of_mono (ShortComplex.exact_of_f_is_kernel K (kernelIsKernel S.g)) U
  -- The map from `S.X₁` to the quasicoherent kernel is an epimorphism, hence surjective on `U`.
  have : Epi (kernel.lift S.g S.f S.zero) := hS.epi_kernelLift
  have hf : ⇑(S.f.app U) = (kernel.ι S.g).app U ∘ (kernel.lift S.g S.f S.zero).app U := by
    rw [← ConcreteCategory.coe_comp, ← Hom.comp_app, kernel.lift_ι]
  intro y
  rw [hK y, hf,
    ((kernel.lift S.g S.f S.zero).app_surjective_of_epi_of_isAffineOpen U hU).range_comp]

/-- **Exactness is detected on an affine open cover.** A complex `M₁ ⟶ M₂ ⟶ M₃` of module sheaves
such that the kernel of `M₂ ⟶ M₃` is quasicoherent is exact if its sections over each member `V i`
of an affine open cover are exact. The kernel is quasicoherent if `M₂` and `M₃` are
(`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_kernel`). -/
theorem exact_of_forall_exact_app {S : ShortComplex X.Modules} [(kernel S.g).IsQuasicoherent]
    {ι : Type*} {V : ι → X.Opens} (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
    (h : ∀ i, Function.Exact (S.f.app (V i)) (S.g.app (V i))) : S.Exact := by
  -- It suffices that the map from `S.X₁` to the quasicoherent kernel of `S.g` is surjective on
  -- sections over each `V i`. Taking sections preserves this kernel.
  rw [S.exact_iff_epi_kernel_lift]
  refine Hom.epi_of_forall_surjective_app _ hV hcov fun i ↦ ?_
  let F := sectionsFunctor (V i)
  have happ {M N : X.Modules} (φ : M ⟶ N) : ⇑(F.map φ).hom = φ.app (V i) :=
    funext (sectionsFunctor_map_hom_apply (V i) φ)
  have hF : Function.Exact (F.map S.f).hom (F.map S.g).hom := by
    rw [happ, happ]
    exact h i
  have hepi : Epi (F.map (kernel.lift S.g S.f S.zero)) := by
    rw [← epi_comp_iff_of_isIso _ (kernelComparison S.g F), map_lift_kernelComparison]
    exact (ModuleCat.shortComplex_exact (S.map F) hF).epi_kernelLift
  rw [← happ]
  exact (ModuleCat.epi_iff_surjective _).1 hepi

/-- A morphism of modules whose kernel is quasicoherent, for instance a morphism of quasicoherent
modules, is a monomorphism if it is injective on the sections over each member of an affine open
cover. -/
theorem Hom.mono_of_forall_injective_app {M N : X.Modules} (φ : M ⟶ N)
    [hφ : (kernel φ).IsQuasicoherent] {ι : Type*} {V : ι → X.Opens}
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
    (h : ∀ i, Function.Injective (φ.app (V i))) : Mono φ := by
  let S : ShortComplex X.Modules := .mk (0 : M ⟶ M) φ zero_comp
  have : (kernel S.g).IsQuasicoherent := hφ
  refine (S.exact_iff_mono rfl).mp (exact_of_forall_exact_app hV hcov fun i y ↦ ?_)
  simpa [S, Hom.zero_app, eq_comm] using map_eq_zero_iff _ (h i)

/-- **Factoring through a submodule is detected on an affine open cover.** Let `f : L ⟶ N` be a
monomorphism and `g : M ⟶ N` a morphism of modules with `M` quasicoherent. If over each member of an
affine open cover the values of `g` on sections are values of `f`, then `g` factors through `f`. -/
theorem exists_comp_eq_of_forall_range_app_subset {L M N : X.Modules} [M.IsQuasicoherent]
    (f : L ⟶ N) [Mono f] (g : M ⟶ N) {ι : Type*} {V : ι → X.Opens}
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
    (h : ∀ i, Set.range (g.app (V i)) ⊆ Set.range (f.app (V i))) : ∃ l : M ⟶ L, l ≫ f = g := by
  -- It suffices that the composite of `g` with the cokernel of `f` is zero, that is, that its
  -- kernel is all of `M`. This is checked on sections over the cover.
  let q := g ≫ cokernel.π f
  have : Epi (kernel.ι q) := Hom.epi_of_forall_surjective_app _ hV hcov fun i s ↦ by
    obtain ⟨t, ht⟩ := h i ⟨s, rfl⟩
    have hs : q.app (V i) s = 0 := by
      rw [Hom.comp_app, ConcreteCategory.comp_apply, ← ht, ← ConcreteCategory.comp_apply,
        ← Hom.comp_app, cokernel.condition, Hom.zero_app]
      simp
    obtain ⟨r, hr⟩ := (sectionsFunctor (V i)).exists_map_kernel_ι_eq q s
      ((sectionsFunctor_map_hom_apply (V i) q s).trans hs)
    exact ⟨r, (sectionsFunctor_map_hom_apply (V i) (kernel.ι q) r).symm.trans hr⟩
  have hq : g ≫ cokernel.π f = 0 := by
    rw [← cancel_epi (kernel.ι q), kernel.condition, comp_zero]
  exact ⟨Abelian.monoLift f g hq, Abelian.monoLift_comp f g hq⟩

/-- Sections over an affine open take a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of
module sheaves whose end terms are quasicoherent (so the middle term is quasicoherent too) to a
short exact sequence of modules over `Γ(X, U)`. -/
theorem shortExact_map_sectionsFunctor {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) : (S.map (sectionsFunctor U)).ShortExact := by
  have : S.X₂.IsQuasicoherent := (isQuasicoherent X).prop_X₂_of_shortExact hS ‹_› ‹_›
  have := hS.mono_f
  have := hS.epi_g
  exact
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        (exact_app_of_isAffineOpen hS.exact U hU)
      mono_f := inferInstanceAs (Mono ((sectionsFunctor U).map S.f))
      epi_g := (ModuleCat.epi_iff_surjective _).2
        (Hom.app_surjective_of_epi_of_isAffineOpen S.g U hU) }

/-- Over an affine open, a family of sections of the quotient of a short exact sequence of module
sheaves with quasicoherent end terms lifts to the middle term. -/
theorem exists_comp_eq_of_shortExact {A B C : X.Modules} {f : A ⟶ B} {g : B ⟶ C}
    {hz : f ≫ g = 0} (hS : (ShortComplex.mk f g hz).ShortExact) [A.IsQuasicoherent]
    [C.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {ι : Type*} (w : ι → Γ(C, U)) :
    ∃ z : ι → Γ(B, U), g.app U ∘ z = w :=
  (shortExact_map_sectionsFunctor hS hU).moduleCat_surjective_g.comp_left w

/-- Over an affine open, the sections of an extension of quasicoherent sheaves whose quotient has
projective sections split: `Γ(M₂, U) ≅ Γ(M₁, U) × Γ(M₃, U)`. -/
lemma nonempty_linearEquiv_prod_sections {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) [Module.Projective Γ(X, U) Γ(S.X₃, U)] :
    Nonempty (Γ(S.X₂, U) ≃ₗ[Γ(X, U)] Γ(S.X₁, U) × Γ(S.X₃, U)) := by
  have hs := shortExact_map_sectionsFunctor hS hU
  have : Module.Projective Γ(X, U) ((S.map (sectionsFunctor U)).X₃) :=
    inferInstanceAs (Module.Projective Γ(X, U) Γ(S.X₃, U))
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hs.exact
  obtain ⟨e, -, -⟩ :=
    hex.exists_linearEquiv_prod_of_projective hs.moduleCat_injective_f hs.moduleCat_surjective_g
  exact ⟨e⟩

end AlgebraicGeometry.Scheme.Modules
