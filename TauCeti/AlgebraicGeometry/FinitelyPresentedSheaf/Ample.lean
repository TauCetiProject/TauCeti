/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Finitely presented sheaves on a scheme with an ample line bundle

Let `L` be an ample line bundle on a scheme `X`. The finitely presented `𝒪_X`-modules are generated
under finite colimits by the negative powers `L^{⊗(-n)}`, and any infinite set of exponents `n`
suffices: a property of finitely presented sheaves that is closed under finite colimits and holds
for infinitely many negative powers of `L` holds for all of them
(`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.prop_of_isAmple`). The scheme need not be
Noetherian.

This reduces statements about morphisms out of a finitely presented sheaf to statements about
sections of twists by powers of `L`. The case of a quasi-affine scheme is `L = 𝒪_X`.

## References

* [The Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Filter

universe u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

variable {X : Scheme.{u}} (P : ObjectProperty (FinitelyPresentedSheaf X))
  [P.IsClosedUnderFiniteColimits] {L : InvertibleSheaf X}

/-- If `P` is closed under finite colimits and holds for infinitely many negative powers of the
ample line bundle `L`, then every quasi-coherent module of finite type is a quotient of a finitely
presented sheaf satisfying `P`. -/
private theorem exists_epi_of_isAmple (hL : (LineBundleClass.mk L).IsAmple)
    (h : ∃ᶠ n in atTop,
      P ((InvertibleSheaf.toFinitelyPresented X).obj (TauCeti.tensorPow L n).dual))
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ (B : FinitelyPresentedSheaf X) (p : (toModules X).obj B ⟶ F), P B ∧ Epi p := by
  obtain ⟨n, ⟨k, p, hp⟩, hP⟩ :=
    ((F.eventually_exists_epi_biproduct_tensorPow_dual_of_isAmple L hL).and_frequently h).exists
  let f (_ : Fin k) : FinitelyPresentedSheaf X :=
    (InvertibleSheaf.toFinitelyPresented X).obj (TauCeti.tensorPow L n).dual
  let e : (toModules X).obj (⨁ f) ≅ ⨁ fun j ↦ (toModules X).obj (f j) :=
    (toModules X).mapBiproduct f
  exact ⟨⨁ f, e.hom ≫ p, P.prop_of_isColimit (biproduct.isColimit f) fun _ ↦ hP,
    epi_comp' inferInstance hp⟩

/-- **The negative powers of an ample line bundle generate the finitely presented sheaves under
finite colimits.** Let `L` be an ample line bundle on `X` and `P` a property of finitely presented
sheaves that is closed under finite colimits. If `P` holds for `L^{⊗(-n)}` for infinitely many `n`,
for instance for all large `n`, then it holds for every finitely presented sheaf. -/
theorem prop_of_isAmple (hL : (LineBundleClass.mk L).IsAmple)
    (h : ∃ᶠ n in atTop,
      P ((InvertibleSheaf.toFinitelyPresented X).obj (TauCeti.tensorPow L n).dual))
    (F : FinitelyPresentedSheaf X) : P F := by
  -- `F` is a quotient of some `B` satisfying `P`, and the kernel is a quotient of some `C`
  -- satisfying `P`, so that `F` is the cokernel of the composite `r : C ⟶ B`.
  obtain ⟨B, p, hB, _⟩ := exists_epi_of_isAmple P hL h ((toModules X).obj F)
  obtain ⟨p, rfl⟩ := (toModules X).map_surjective p
  have := Scheme.Modules.isFiniteType_kernel_of_epi ((toModules X).map p)
  obtain ⟨C, q, hC, _⟩ := exists_epi_of_isAmple P hL h (kernel ((toModules X).map p))
  obtain ⟨r, hr⟩ := (toModules X).map_surjective (q ≫ kernel.ι ((toModules X).map p))
  have w : r ≫ p = 0 := (toModules X).map_injective (by
    rw [Functor.map_comp, hr, Category.assoc, kernel.condition, comp_zero, Functor.map_zero])
  have hc : IsColimit (CokernelCofork.ofπ p w) :=
    isColimitOfReflects (toModules X) ((isColimitMapCoconeCoforkEquiv' _ w).symm
      (isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel ((toModules X).map p)))
        q hr))
  exact P.prop_of_isColimit hc (by rintro (_ | _) <;> assumption)

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
