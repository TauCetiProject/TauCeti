/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Injective
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# The PBW symbol

Let `L` be a Lie algebra over a commutative ring `R` that is free as an `R`-module, and filter
its enveloping algebra `U = U(L)` by the PBW filtration `U_{≤ n}`. By the
Poincaré–Birkhoff–Witt theorem (`TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedEquiv`)
the associated graded algebra of `U` is the symmetric algebra `Sym L`. The *symbol* of
`u ∈ U_{≤ n}` is the class of `u` in `U_{≤ n} / U_{≤ n - 1}`, read in `Sym L`. It is a linear map
`U_{≤ n} → Sym L` whose image is the homogeneous component `Symⁿ L` and whose kernel is
`U_{≤ n - 1}`. Symbols are multiplicative: for `u ∈ U_{≤ m}` and `v ∈ U_{≤ n}`, the symbol of `u v`
in degree `m + n` is the product of the symbols of `u` and `v`, and the symbols of `1` and `ι(x)`
are `1` and `x`.

Symbols turn questions about the PBW filtration into questions about the graded algebra `Sym L`.
For instance, they carry the associated graded of the standard complex `U(L) ⊗ ⋀ L` of `L` to
the Koszul complex `Sym L ⊗ ⋀ L` (see `TauCeti.Algebra.Lie.Cohomology.StandardComplex.Exact`).

## Main definitions

* `TauCeti.UniversalEnvelopingAlgebra.pbwSymbol`: the symbol `U_{≤ n} → Sym L`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.pbwAssociatedGradedMap_pbwSymbol`: the map
  `Sym L → gr U(L)` carries the symbol of `u` to the class of `u`.
* `TauCeti.UniversalEnvelopingAlgebra.pbwSymbol_eq_zero_iff`,
  `TauCeti.UniversalEnvelopingAlgebra.exact_inclusion_pbwSymbol`: the kernel of the symbol in
  degree `n` is `U_{≤ n - 1}`.
* `TauCeti.UniversalEnvelopingAlgebra.range_pbwSymbol`: the symbols of degree `n` are the
  homogeneous elements of degree `n`.
* `TauCeti.UniversalEnvelopingAlgebra.pbwSymbol_one`,
  `TauCeti.UniversalEnvelopingAlgebra.pbwSymbol_ι`,
  `TauCeti.UniversalEnvelopingAlgebra.pbwSymbol_mul`: the symbols of `1` and `ι(x)` are `1` and
  `x`, and the symbol of a product is the product of the symbols.
* `TauCeti.UniversalEnvelopingAlgebra.pbwSymbol_prod_map_ι`: the symbol in degree `n` of a word of
  `n` elements of `L` is their product in `Sym L`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Chapter V, §17.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §2.7.
-/

public section

open scoped TensorProduct

namespace TauCeti.UniversalEnvelopingAlgebra

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L

/-- The **PBW symbol** `U_{≤ n} → Sym L` of a Lie algebra that is free as a module: the class of
`u` in `U_{≤ n} / U_{≤ n - 1}`, read in `Sym L` through the Poincaré–Birkhoff–Witt theorem. -/
noncomputable def pbwSymbol (n : ℕ) : pbwFiltration R L n →ₗ[R] SymmetricAlgebra R L :=
  (pbwAssociatedGradedEquiv R L).symm.toLinearMap ∘ₗ
    DirectSum.lof R ℕ (PBWGradedPiece R L) n ∘ₗ pbwGradedPieceMk R L n

variable {R L}

/-- The map `Sym L → gr U(L)` of the Poincaré–Birkhoff–Witt theorem carries the symbol of `u` to
the class of `u` in degree `n`. -/
@[simp]
theorem pbwAssociatedGradedMap_pbwSymbol {n : ℕ} (u : pbwFiltration R L n) :
    pbwAssociatedGradedMap R L (pbwSymbol R L n u) =
      DirectSum.of (PBWGradedPiece R L) n (pbwGradedPieceMk R L n u) := by
  rw [← coe_pbwAssociatedGradedEquiv, pbwSymbol, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply, DirectSum.lof_eq_of]

/-- The symbol of `u` vanishes exactly when `u` has PBW degree below `n`. -/
@[simp]
theorem pbwSymbol_eq_zero_iff {n : ℕ} (u : pbwFiltration R L n) :
    pbwSymbol R L n u = 0 ↔ (u : U) ∈ pbwFiltrationPrevious R L n := by
  rw [← pbwGradedPieceMk_eq_zero_iff, ← (pbwAssociatedGradedMap_injective R L).eq_iff, map_zero,
    pbwAssociatedGradedMap_pbwSymbol, ← map_zero (DirectSum.of (PBWGradedPiece R L) n),
    (DirectSum.of_injective n).eq_iff]

variable (R L) in
/-- The symbol is injective in degree zero. -/
theorem pbwSymbol_zero_injective : Function.Injective (pbwSymbol R L 0) :=
  (injective_iff_map_eq_zero _).2 fun u hu ↦ by
    rwa [pbwSymbol_eq_zero_iff, pbwFiltrationPrevious_zero, Submodule.mem_bot,
      ZeroMemClass.coe_eq_zero] at hu

/-- `U_{≤ n} → U_{≤ n + 1} → Sym L` is exact: the symbol in degree `n + 1` vanishes exactly on
`U_{≤ n}`. -/
theorem exact_inclusion_pbwSymbol (n : ℕ) :
    Function.Exact (Submodule.inclusion (pbwFiltration_mono R L n.le_succ))
      (pbwSymbol R L (n + 1)) := fun u ↦ by
  rw [pbwSymbol_eq_zero_iff, pbwFiltrationPrevious_succ]
  refine ⟨fun hu ↦ ⟨⟨u, hu⟩, Subtype.ext (Submodule.coe_inclusion _ _)⟩, ?_⟩
  rintro ⟨v, rfl⟩
  rw [Submodule.coe_inclusion]
  exact v.property

/-- The symbol of `1` in degree zero is `1`. -/
@[simp]
theorem pbwSymbol_one : pbwSymbol R L 0 ⟨1, one_mem_pbwFiltration R L 0⟩ = 1 := by
  apply pbwAssociatedGradedMap_injective R L
  simp [pbwGradedPieceMk_apply]

/-- The symbol of `ι(x)` in degree one is `x`. -/
-- `simp`-normal form is `pbwSymbol_ι'`, since `simp` unfolds `ι` through `ι_apply`.
theorem pbwSymbol_ι (x : L) :
    pbwSymbol R L 1 ⟨_root_.UniversalEnvelopingAlgebra.ι R x, ι_mem_pbwFiltration_one R L x⟩ =
      SymmetricAlgebra.ι R L x := by
  apply pbwAssociatedGradedMap_injective R L
  rw [pbwAssociatedGradedMap_pbwSymbol, pbwAssociatedGradedMap_ι, pbwGradedGenerator_apply,
    pbwGradedPieceMk_apply]

/-- The `simp`-normal form of `pbwSymbol_ι`, stated for the canonical generators as `simp` writes
them: `ι R x` unfolds to `mkAlgHom R L (TensorAlgebra.ι R x)`. -/
@[simp]
theorem pbwSymbol_ι' (x : L) :
    pbwSymbol R L 1 ⟨_root_.UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x),
        by simpa only [_root_.UniversalEnvelopingAlgebra.ι_apply] using
          ι_mem_pbwFiltration_one R L x⟩ =
      SymmetricAlgebra.ι R L x := by
  simpa only [_root_.UniversalEnvelopingAlgebra.ι_apply] using pbwSymbol_ι x

/-- **Symbols are multiplicative**: for `u ∈ U_{≤ m}` and `v ∈ U_{≤ n}`, the symbol of `u v` in
degree `m + n` is the product of the symbols of `u` and `v`. -/
theorem pbwSymbol_mul {m n : ℕ} (u : pbwFiltration R L m) (v : pbwFiltration R L n) :
    pbwSymbol R L (m + n) ⟨u * v, mul_mem_pbwFiltration R L u.property v.property⟩ =
      pbwSymbol R L m u * pbwSymbol R L n v := by
  apply pbwAssociatedGradedMap_injective R L
  simp

/-- The symbol of `u ι(x)` is the symbol of `u` times `x`. -/
theorem pbwSymbol_mul_ι {n : ℕ} (u : pbwFiltration R L n) (x : L) :
    pbwSymbol R L (n + 1) ⟨u * _root_.UniversalEnvelopingAlgebra.ι R x,
        mul_mem_pbwFiltration R L u.property (ι_mem_pbwFiltration_one R L x)⟩ =
      pbwSymbol R L n u * SymmetricAlgebra.ι R L x := by
  rw [← pbwSymbol_ι, ← pbwSymbol_mul]

/-- A homogeneous element of degree `n` whose PBW class is the class of `u` is the symbol of
`u`. -/
theorem pbwSymbol_eq_of_pbwHomogeneousComponentMap_eq {n : ℕ} {u : pbwFiltration R L n}
    {s : SymmetricAlgebra.homogeneousSubmodule R L n}
    (h : pbwHomogeneousComponentMap R L n s = pbwGradedPieceMk R L n u) :
    pbwSymbol R L n u = s := by
  apply pbwAssociatedGradedMap_injective R L
  rw [pbwAssociatedGradedMap_pbwSymbol, pbwAssociatedGradedMap_apply_homogeneous, h]

/-- The symbol in degree `n` of a word of `n` elements of `L` is their product in `Sym L`. -/
theorem pbwSymbol_prod_map_ι {n : ℕ} (l : List L) (hl : l.length = n)
    (h : (l.map (_root_.UniversalEnvelopingAlgebra.ι R)).prod ∈ pbwFiltration R L n) :
    pbwSymbol R L n ⟨(l.map (_root_.UniversalEnvelopingAlgebra.ι R)).prod, h⟩ =
      (l.map (SymmetricAlgebra.ι R L)).prod :=
  pbwSymbol_eq_of_pbwHomogeneousComponentMap_eq (u := ⟨_, h⟩) <| by
    rw [pbwHomogeneousComponentMap_prod_map_ι_of_length_eq R L l hl, pbwGradedPieceMk_apply]

/-- Symbols in degree `n` are homogeneous of degree `n`. -/
theorem pbwSymbol_mem_homogeneousSubmodule {n : ℕ} (u : pbwFiltration R L n) :
    pbwSymbol R L n u ∈ SymmetricAlgebra.homogeneousSubmodule R L n := by
  obtain ⟨s, hs⟩ := pbwHomogeneousComponentMap_surjective R L n (pbwGradedPieceMk R L n u)
  rw [pbwSymbol_eq_of_pbwHomogeneousComponentMap_eq hs]
  exact s.property

variable (R L) in
/-- The symbols in degree `n` are exactly the homogeneous elements of degree `n`. -/
theorem range_pbwSymbol (n : ℕ) :
    LinearMap.range (pbwSymbol R L n) = SymmetricAlgebra.homogeneousSubmodule R L n := by
  refine le_antisymm (LinearMap.range_le_iff_comap.2 (eq_top_iff.2 fun u _ ↦
    pbwSymbol_mem_homogeneousSubmodule u)) fun s hs ↦ ?_
  obtain ⟨u, hu⟩ := pbwGradedPieceMk_surjective R L n
    (pbwHomogeneousComponentMap R L n ⟨s, hs⟩)
  exact ⟨u, pbwSymbol_eq_of_pbwHomogeneousComponentMap_eq hu.symm⟩

/-- The component of degree `n` of an element of `Sym L ⊗ N` is the symbol of an element of
`U_{≤ n} ⊗ N`. -/
theorem exists_rTensor_pbwSymbol_eq_rTensor_proj {N : Type*} [AddCommMonoid N] [Module R N]
    (n : ℕ) (t : SymmetricAlgebra R L ⊗[R] N) :
    ∃ w : pbwFiltration R L n ⊗[R] N, (pbwSymbol R L n).rTensor N w =
      (GradedAlgebra.proj (SymmetricAlgebra.homogeneousSubmodule R L) n).rTensor N t := by
  induction t using TensorProduct.inductionOn with
  | tmul a y =>
    have ha : GradedAlgebra.proj (SymmetricAlgebra.homogeneousSubmodule R L) n a ∈
        LinearMap.range (pbwSymbol R L n) := by
      rw [range_pbwSymbol]
      exact TauCeti.GradedAlgebra.proj_mem _ n a
    obtain ⟨u, hu⟩ := ha
    exact ⟨u ⊗ₜ y, by rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hu]⟩
  | add a b ha hb =>
    obtain ⟨w, hw⟩ := ha
    obtain ⟨w', hw'⟩ := hb
    exact ⟨w + w', by rw [map_add, map_add, hw, hw']⟩

end TauCeti.UniversalEnvelopingAlgebra
