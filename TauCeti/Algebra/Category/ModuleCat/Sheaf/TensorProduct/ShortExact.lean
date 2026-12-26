/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk

/-!
# Tensoring a short exact sequence with flat last term

Let `R` be a sheaf of commutative rings on a topological space. Tensoring with a sheaf of
`R`-modules `G` is right exact, but in general not exact. A short exact sequence
`0 → M₁ → M₂ → M₃ → 0` whose last term `M₃` has flat stalks, for instance with `M₃` finite locally
free, nevertheless stays short exact after tensoring with any `G`, flat or not
(`TauCeti.SheafOfModules.shortExact_map_tensorLeft_of_flat_X₃`).

The stalk of `G ⊗ M` at `x` is `G_x ⊗ M_x`, naturally in `M`, and injectivity of a morphism of
sheaves of modules can be checked on stalks. So the statement reduces to the one for modules,
`LinearMap.lTensor_injective_of_exact_of_flat`.

## References

* The Stacks Project, *Commutative Algebra*, Tag 00HL: tensoring keeps a short exact sequence of
  modules with flat last term short exact.
-/

public section

open CategoryTheory MonoidalCategory Limits
open SheafOfModules (mono_iff_forall_injective_stalkMapCommRing)
open scoped TensorProduct

universe u

namespace TauCeti.SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {S : ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf R))}

/-- **Tensoring a short exact sequence with flat last term.** Let `0 → M₁ → M₂ → M₃ → 0` be a short
exact sequence of sheaves of `R`-modules such that the stalks of `M₃` are flat. Then
`0 → G ⊗ M₁ → G ⊗ M₂ → G ⊗ M₃ → 0` is short exact for every sheaf of `R`-modules `G`. -/
theorem shortExact_map_tensorLeft_of_flat_X₃ (hS : S.ShortExact)
    (h : ∀ x, Module.Flat ↑(TopCat.Presheaf.stalk R.obj x)
      ↑(TopCat.Presheaf.stalk S.X₃.val.presheaf x))
    (G : _root_.SheafOfModules.{u} (ringCatSheaf R)) : (S.map (tensorLeft G)).ShortExact := by
  have := hS.epi_g
  refine .mk' (hS.exact.map_of_epi_of_preservesCokernel _ inferInstance inferInstance) ?_
    ((tensorLeft G).map_epi S.g)
  rw [ShortComplex.map_f, mono_iff_forall_injective_stalkMapCommRing]
  intro x
  let e₁ := tensorStalkEquivMonoidal R G S.X₁ x
  let e₂ := tensorStalkEquivMonoidal R G S.X₂ x
  -- The stalk maps of `S.f` and `S.g`, linear for the module structures of `e₁` and `e₂`.
  let f : ↑(TopCat.Presheaf.stalk S.X₁.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk R.obj x)]
    ↑(TopCat.Presheaf.stalk S.X₂.val.presheaf x) :=
      PresheafOfModules.stalkMapCommRing (S := R.obj) x S.f.val
  let g : ↑(TopCat.Presheaf.stalk S.X₂.val.presheaf x) →ₗ[↑(TopCat.Presheaf.stalk R.obj x)]
    ↑(TopCat.Presheaf.stalk S.X₃.val.presheaf x) :=
      PresheafOfModules.stalkMapCommRing (S := R.obj) x S.g.val
  have := h x
  have hinj := LinearMap.lTensor_injective_of_exact_of_flat g
    (SheafOfModules.stalkMapCommRing_surjective_of_epi S.g x) f
    ((mono_iff_forall_injective_stalkMapCommRing S.f).1 hS.mono_f x)
    (SheafOfModules.exact_stalkMapCommRing_of_exact hS.exact x)
    ↑(TopCat.Presheaf.stalk G.val.presheaf x)
  have hfac (t) : PresheafOfModules.stalkMapCommRing (S := R.obj) x (G ◁ S.f).val (e₁.symm t) =
      e₂.symm (f.lTensor ↑(TopCat.Presheaf.stalk G.val.presheaf x) t) := by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [← id_tensorHom, LinearMap.lTensor_tmul]
      refine (stalkMapCommRing_tensorHom_tensorStalkEquivMonoidal_symm_tmul
        R G S.X₁ x (𝟙 G) S.f a b).trans ?_
      rw [_root_.SheafOfModules.id_val, PresheafOfModules.stalkMapCommRing_id]
      -- `f` is the stalk map of `S.f` by definition; only the module structures are spelled
      -- differently.
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  refine (Function.Injective.of_comp_iff' _ e₁.symm.bijective).1 ?_
  exact (funext hfac : _ ∘ _ = _ ∘ _) ▸ e₂.symm.injective.comp hinj

end TauCeti.SheafOfModules
