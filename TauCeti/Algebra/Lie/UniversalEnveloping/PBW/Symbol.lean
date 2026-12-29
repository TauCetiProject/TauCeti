/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Injective
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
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
* `TauCeti.UniversalEnvelopingAlgebra.pbwSymbol_envelopingDerivation`: the symbol of `Dᵁ u`, for the
  extension `Dᵁ` to `U(L)` of a derivation `D` of `L`, is the image of the symbol of `u` under the
  derivation of `Sym L` extending `D`.
* `TauCeti.UniversalEnvelopingAlgebra.pbwSymbol_lie_ι`: the symbol of `[ι(x), u]` is the image of
  the symbol of `u` under the derivation of `Sym L` extending `ad x`.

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

omit [Module.Free R L] in
/-- **The extension of a Lie derivation to `U(L)` preserves the PBW filtration.** -/
theorem envelopingDerivation_mem_pbwFiltration (D : LieDerivation R L L) {n : ℕ} {u : U}
    (hu : u ∈ pbwFiltration R L n) :
    (envelopingDerivation R L D : Module.End R U) u ∈ pbwFiltration R L n := by
  suffices h : ∀ (l : List L) (n : ℕ), l.length ≤ n → (envelopingDerivation R L D : Module.End R U)
      (l.map (_root_.UniversalEnvelopingAlgebra.ι R)).prod ∈ pbwFiltration R L n from
    (pbwFiltration_le_iff R L (p := (pbwFiltration R L n).comap (envelopingDerivation R L D).val)).2
      (fun l hl ↦ h l n hl) hu
  intro l
  induction l with
  | nil => simp [derivationLieAlgebra.apply_one_eq_zero]
  | cons x l ih =>
    intro n hl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by simp at hl; omega)
    replace hl : l.length ≤ n := by simpa using hl
    rw [List.map_cons, List.prod_cons, envelopingDerivation_mul, envelopingDerivation_ι, add_comm n]
    exact add_mem
      (mul_mem_pbwFiltration R L (ι_mem_pbwFiltration_one R L _)
        (prod_map_ι_mem_pbwFiltration R L hl))
      (mul_mem_pbwFiltration R L (ι_mem_pbwFiltration_one R L _) (ih n hl))

/-- The extension of a Lie derivation, as a linear endomorphism of `U_{≤ n}`. -/
private noncomputable def derivationFiltration (D : LieDerivation R L L) (n : ℕ) :
    pbwFiltration R L n →ₗ[R] pbwFiltration R L n :=
  (envelopingDerivation R L D : Module.End R U).restrict fun _ ↦
    envelopingDerivation_mem_pbwFiltration D

omit [Module.Free R L] in
private theorem coe_derivationFiltration (D : LieDerivation R L L) (n : ℕ)
    (u : pbwFiltration R L n) :
    (derivationFiltration D n u : U) = (envelopingDerivation R L D : Module.End R U) u :=
  (rfl)

/-- The case of a word in `pbwSymbol_envelopingDerivation`, by induction on its length. -/
private theorem pbwSymbol_derivationFiltration_prod_map_ι (D : LieDerivation R L L) (l : List L)
    {n : ℕ} (hl : l.length ≤ n) :
    pbwSymbol R L n (derivationFiltration D n ⟨_, prod_map_ι_mem_pbwFiltration R L hl⟩) =
      SymmetricAlgebra.derivationOfEnd R L D
        (pbwSymbol R L n ⟨_, prod_map_ι_mem_pbwFiltration R L hl⟩) := by
  induction l using List.reverseRecOn generalizing n with
  | nil =>
    have h0 : derivationFiltration D n ⟨_, prod_map_ι_mem_pbwFiltration R L (l := []) hl⟩ = 0 :=
      Subtype.ext (by simp [coe_derivationFiltration, derivationLieAlgebra.apply_one_eq_zero])
    rw [h0, map_zero]
    cases n with
    | zero => simp
    | succ n =>
      rw [(pbwSymbol_eq_zero_iff _).2 (by simpa using one_mem_pbwFiltration R L n), map_zero]
  | append_singleton l y ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by simp at hl; omega)
    let u : pbwFiltration R L n :=
      ⟨_, prod_map_ι_mem_pbwFiltration R L (l := l) (by simpa using hl)⟩
    -- the Leibniz rule
    have h1 : derivationFiltration D (n + 1) ⟨_, prod_map_ι_mem_pbwFiltration R L hl⟩ =
        ⟨_, mul_mem_pbwFiltration R L (derivationFiltration D n u).property
            (ι_mem_pbwFiltration_one R L y)⟩ +
          ⟨_, mul_mem_pbwFiltration R L u.property (ι_mem_pbwFiltration_one R L (D y))⟩ :=
      Subtype.ext <| by
        simp only [coe_derivationFiltration, u, Submodule.coe_add, List.map_append,
          List.prod_append, List.map_singleton, List.prod_singleton, envelopingDerivation_mul,
          envelopingDerivation_ι]
    have h2 : (⟨_, prod_map_ι_mem_pbwFiltration R L hl⟩ : pbwFiltration R L (n + 1)) =
        ⟨_, mul_mem_pbwFiltration R L u.property (ι_mem_pbwFiltration_one R L y)⟩ :=
      Subtype.ext (by simp [u])
    rw [h1, h2, map_add, pbwSymbol_mul_ι, pbwSymbol_mul_ι, pbwSymbol_mul_ι,
      ih (by simpa using hl), Derivation.leibniz, SymmetricAlgebra.derivationOfEnd_ι,
      smul_eq_mul, smul_eq_mul, LieDerivation.coeFn_coe]
    ring

/-- **Lie derivations act on symbols by derivations.** For a derivation `D` of `L` with extension
`Dᵁ` to `U(L)`, the symbol in degree `n` of `Dᵁ u`, for `u ∈ U_{≤ n}`, is obtained from the symbol
of `u` by the derivation of `Sym L` extending `D`. -/
theorem pbwSymbol_envelopingDerivation (D : LieDerivation R L L) {n : ℕ} (u : pbwFiltration R L n)
    (h : (envelopingDerivation R L D : Module.End R U) u ∈ pbwFiltration R L n) :
    pbwSymbol R L n ⟨_, h⟩ =
      SymmetricAlgebra.derivationOfEnd R L D (pbwSymbol R L n u) := by
  -- both sides are linear in `u`, and words of length at most `n` span
  have hle : pbwFiltration R L n ≤
      (LinearMap.eqLocus (pbwSymbol R L n ∘ₗ derivationFiltration D n)
        ((SymmetricAlgebra.derivationOfEnd R L D).toLinearMap ∘ₗ pbwSymbol R L n)).map
          (pbwFiltration R L n).subtype :=
    (pbwFiltration_le_iff R L).2 fun l hl ↦
      ⟨⟨_, _⟩, pbwSymbol_derivationFiltration_prod_map_ι D l hl, rfl⟩
  obtain ⟨v, hv, hvu⟩ := hle u.property
  obtain rfl : v = u := Subtype.ext hvu
  exact (congrArg _ (Subtype.ext (coe_derivationFiltration D n v).symm)).trans hv

/-- **The commutator with a Lie algebra element is a derivation on symbols.** The symbol in degree
`n` of `[ι(x), u]`, for `u ∈ U_{≤ n}`, is obtained from the symbol of `u` by the derivation of
`Sym L` extending `ad x`. -/
theorem pbwSymbol_lie_ι (x : L) {n : ℕ} (u : pbwFiltration R L n)
    (h : ⁅_root_.UniversalEnvelopingAlgebra.ι R x, (u : U)⁆ ∈ pbwFiltration R L n) :
    pbwSymbol R L n ⟨⁅_root_.UniversalEnvelopingAlgebra.ι R x, (u : U)⁆, h⟩ =
      SymmetricAlgebra.lieModuleDerivation R L L x (pbwSymbol R L n u) := by
  have hu : (envelopingDerivation R L (LieDerivation.ad R L x) : Module.End R U) u =
      ⁅_root_.UniversalEnvelopingAlgebra.ι R x, (u : U)⁆ := by
    rw [envelopingDerivation_ad, coe_innerDerivation, LieAlgebra.ad_apply]
  have hx : (LieDerivation.ad R L x : L →ₗ[R] L) = LieModule.toEnd R L L x :=
    LinearMap.ext fun y ↦ by simp
  simpa only [hu, hx, ← SymmetricAlgebra.lieModuleDerivation_apply] using
    pbwSymbol_envelopingDerivation (LieDerivation.ad R L x) u (hu ▸ h)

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
