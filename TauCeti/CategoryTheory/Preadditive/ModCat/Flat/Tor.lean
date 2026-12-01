/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Lambek
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Generator.Abelian
import TauCeti.CategoryTheory.Abelian.Projective.Dimension
import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Balance
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact

/-!
# The Tor criterion for flat modules over preadditive categories

For an essentially small preadditive category `C`, a left module `F : ModCat C` is flat if and
only if `Tor₁(G, F)` vanishes for every right module `G`, and then `Tor` vanishes in every
positive degree (`TauCeti.ModCat.Flat.isZero_tor_succ`). Together with the ideal test and
Lambek's criterion this gives the list of equivalent characterizations of flatness
`TauCeti.ModCat.flat_tfae`.

## Main results

* `TauCeti.ModCat.Flat.isZero_tor_succ`: if `F` is flat, then `Tor_{n+1}(G, F) = 0` for every
  right module `G`.
* `TauCeti.ModCat.flat_tfae`: flatness of `F` is equivalent to the ideal test for finitely
  generated and for arbitrary right ideals of representables, to preservation of monomorphisms by
  `- ⊗_C F`, to vanishing of `Tor₁(-, F)` (or of all positive-degree `Tor`), to vanishing of
  `Tor₁(Hom(X, -) ⧸ I, F)` for finitely generated `I`, and to injectivity of the duals of `F` with
  respect to injective cogenerators of abelian groups.

## Proof

For flat `F`, choose a short exact sequence `0 → K → P → G → 0` with `P` projective. Since
`Tor₁(P, F) = 0`, `Tor₁(G, F)` is the kernel of `K ⊗_C F → P ⊗_C F`, which vanishes because
`- ⊗_C F` preserves monomorphisms; dimension shifting along the same sequence gives the
higher degrees. Conversely, vanishing of `Tor₁(Hom(X, -) ⧸ I, F)` makes `I ⊗_C F → Hom(X, -) ⊗_C F`
monic by the long exact sequence, which is the ideal test.

## References

* U. Oberst and H. Röhrl, *Flat and coherent functors*, J. Algebra 14 (1970), 91–105,
  Theorem 3.2, (1) ⇔ (3) ⇔ (4), pp. 96–97.
* J. Lambek, *A module is flat if and only if its character module is injective*,
  Canad. Math. Bull. 7 (1964), 237–243, Theorem, p. 239.
* T. Y. Lam, *Lectures on modules and rings*, (4.12), p. 125.
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]
variable {F : ModCat.{v} C}

/-- Degree-one Tor against a flat left module vanishes. -/
theorem Flat.isZero_tor_one [F.Flat] (G : ModCat.{v} Cᵒᵖ) :
    IsZero (((tor 1).obj G).obj F) := by
  have hS := Projective.kernelShortComplex_shortExact G
  have h₂ := isZero_tor_succ_of_projective_right (Projective.kernelShortComplex G).X₂ F 0
  have := preservesMonomorphisms_tensor_flip_obj_of_flat (F := F)
  have : Mono ((tensor.map (Projective.kernelShortComplex G).f).app F) :=
    (tensor.flip.obj F).map_mono (Projective.kernelShortComplex G).f
  exact (isZero_kernel_of_mono _).of_iso (hS.torOneIsoTensorKernel F h₂)

/-- Positive-degree Tor against a flat left module vanishes. -/
theorem Flat.isZero_tor_succ [F.Flat] (n : ℕ) (G : ModCat.{v} Cᵒᵖ) :
    IsZero (((tor (n + 1)).obj G).obj F) := by
  induction n generalizing G with
  | zero => exact Flat.isZero_tor_one G
  | succ n ih =>
    have hS := Projective.kernelShortComplex_shortExact G
    -- Dimension shifting: `Tor_{n+2}(P, F) → Tor_{n+2}(G, F) → Tor_{n+1}(K, F)` is exact.
    exact ((hS.tor_exact F (n + 1)).exact 1).isZero_X₂
      ((isZero_tor_succ_of_projective_right _ F (n + 1)).eq_of_src _ _)
      ((ih _).eq_of_tgt _ _)

/-- A module is flat if `Tor₁(Hom(X, -) ⧸ I, F)` vanishes for every finitely generated right
ideal `I` of a representable `Hom(X, -)`. -/
theorem flat_of_isZero_tor_one_cokernel_coyonedaSpan
    (h : ∀ ⦃X : C⦄ ⦃n : ℕ⦄ ⦃Y : Fin n → C⦄ (β : ∀ j, X ⟶ Y j),
      IsZero (((tor 1).obj (cokernel (coyonedaSpan β).arrow)).obj F)) : F.Flat :=
  flat_of_mono_tensor_map_coyonedaSpan fun _ _ _ β ↦
    ShortComplex.ShortExact.mono_tensor_map_app_of_isZero_tor_one
      { exact := ShortComplex.exact_cokernel (coyonedaSpan β).arrow } F (h β)

/-- A module is flat if and only if `Tor₁(-, F)` vanishes. -/
theorem flat_iff_forall_isZero_tor_one :
    F.Flat ↔ ∀ G : ModCat.{v} Cᵒᵖ, IsZero (((tor 1).obj G).obj F) :=
  ⟨fun _ ↦ Flat.isZero_tor_one, fun h ↦ flat_of_isZero_tor_one_cokernel_coyonedaSpan fun _ _ _ _ ↦
    h _⟩

/-- Equivalent characterizations of flat modules over an essentially small preadditive category:
1. `F` is flat;
2. (ideal test) `I ⊗_C F → Hom(X, -) ⊗_C F` is monic for each finitely generated right ideal `I`
   of a representable `Hom(X, -)`;
3. `I ⊗_C F → Hom(X, -) ⊗_C F` is monic for each right ideal `I` of `Hom(X, -)`;
4. `- ⊗_C F` preserves monomorphisms;
5. `Tor₁(G, F) = 0` for every right module `G`;
6. `Tor₁(Hom(X, -) ⧸ I, F) = 0` for each finitely generated right ideal `I` of `Hom(X, -)`;
7. (Lambek's criterion) the dual `Hom_ℤ(F(-), E)` is injective for every injective cogenerator `E`
   of abelian groups;
8. `Tor_{n+1}(G, F) = 0` for every right module `G` and every `n`. -/
theorem flat_tfae : List.TFAE [
    F.Flat,
    ∀ ⦃X : C⦄ ⦃n : ℕ⦄ ⦃Y : Fin n → C⦄ (β : ∀ j, X ⟶ Y j),
      Mono ((tensor.map (coyonedaSpan β).arrow).app F),
    ∀ (X : C) (I : Subobject ((yoneda Cᵒᵖ).obj (op X))), Mono ((tensor.map I.arrow).app F),
    (tensor.flip.obj F).PreservesMonomorphisms,
    ∀ G : ModCat.{v} Cᵒᵖ, IsZero (((tor 1).obj G).obj F),
    ∀ ⦃X : C⦄ ⦃n : ℕ⦄ ⦃Y : Fin n → C⦄ (β : ∀ j, X ⟶ Y j),
      IsZero (((tor 1).obj (cokernel (coyonedaSpan β).arrow)).obj F),
    ∀ E : ModuleCat.{v} ℤ, Injective E → IsCoseparator E → Injective ((dual ℤ E).obj (op F)),
    ∀ (n : ℕ) (G : ModCat.{v} Cᵒᵖ), IsZero (((tor (n + 1)).obj G).obj F)] := by
  tfae_have 1 → 3 := fun _ _ I ↦ Flat.mono_tensor_map_of_yoneda I.arrow
  tfae_have 3 → 2 := fun h X _ _ β ↦ h X (coyonedaSpan β)
  tfae_have 2 → 1 := flat_of_mono_tensor_map_coyonedaSpan
  tfae_have 1 ↔ 4 := flat_iff_tensor_preservesMonomorphisms
  tfae_have 1 → 8 := fun _ ↦ Flat.isZero_tor_succ
  tfae_have 8 → 5 := fun h ↦ h 0
  tfae_have 5 → 6 := fun h _ _ _ _ ↦ h _
  tfae_have 6 → 1 := flat_of_isZero_tor_one_cokernel_coyonedaSpan
  tfae_have 1 → 7 := fun _ E _ _ ↦ Flat.injective_dual ℤ E
  tfae_have 7 → 1 := fun h ↦ by
    obtain ⟨E, _, hE⟩ := Abelian.has_injective_coseparator _ (ModuleCat.isSeparator.{0, v} ℤ)
    exact (flat_iff_injective_dual ℤ E hE).mpr (h E inferInstance hE)
  tfae_finish

end TauCeti.ModCat
