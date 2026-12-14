/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.FullyFaithful
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.MaximalCohenMacaulay
public import Mathlib.LinearAlgebra.Unimodular
import TauCeti.Algebra.Module.LinearMap.EndQuotient
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.CategoryTheory.EpiMono
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal

/-!
# Reduced matrix factorizations and modules without free summands

Let `(S, 𝔪)` be a local ring, `w ∈ 𝔪` a non-zero-divisor and `R = S/(w)`. A finite-projective
matrix factorization `X = (X₀ --d₀--> X₁ --d₁--> X₀)` of `w` is *reduced*
(`TauCeti.MatrixFactorization.IsReduced`) when both differentials take values in `𝔪` times their
targets; for finite free components this says that both matrices have entries in `𝔪`.

This file proves Eisenbud's minimality clause: through the cokernel of the reduction modulo `w`,
reduced matrix factorizations correspond bijectively, up to isomorphism, to the `R`-modules
without a nonzero free direct summand among the cokernels of all matrix factorizations. Over a
regular local ring these cokernels are the maximal Cohen–Macaulay `R`-modules.

A free direct summand of an `R`-module `M` is spanned by a unimodular element, one sent to `1` by
some linear functional `M → R` (`Module.IsUnimodular`), and conversely such an element spans a
summand isomorphic to `R`. So `M` has no nonzero free summand exactly when no element of `M` is
unimodular.

* **The odd differential.** The odd differential `d₁` takes values in `𝔪 X₀` exactly when the
  cokernel `M` of the reduction has no unimodular element
  (`TauCeti.MatrixFactorization.range_d₁_le_iff_forall_not_isUnimodular`). A functional
  `φ : M → R` lifts to `ψ : X₁ → S` with `ψ ∘ d₀` divisible by `w`. If `d₁` is reduced, then
  `w ψ(y) = ψ(d₀ d₁ y)` lies in `w 𝔪`, so `ψ` and hence `φ` take values in the maximal ideal.
  Conversely, if `d₁ y ∉ 𝔪 X₀`, a functional `χ` on `X₀` with `χ(d₁ y) = 1` gives
  `χ ∘ d₁ : X₁ → S`, which sends the image of `d₀` into `(w)` and so descends to `M → R`, sending
  the class of `y` to `1`.
* **Existence.** If `M` is finitely presented over `S` with projective dimension at most one, a
  minimal cover `Sⁿ → M`, with kernel `K ≤ 𝔪 Sⁿ`, has projective kernel. Eisenbud's factorization
  `K --⊆--> Sⁿ --d₁--> K` has cokernel `M` and reduced `d₀`; when `M` has no free summand, `d₁`
  is reduced too.
* **Uniqueness.** Isomorphic cokernels lift to maps `f : X ⟶ Y` and `g : Y ⟶ X` such that
  `g ∘ f` and `f ∘ g` are the identity up to homotopy. For reduced factorizations the boundary
  `d h + h d` takes values in `𝔪` times the target, so by Nakayama's lemma `g ∘ f` and `f ∘ g` are
  isomorphisms, and so is `f`.

## Main definitions

* `TauCeti.MatrixFactorization.IsReduced`: both differentials take values in `𝔪` times their
  targets. It is invariant under isomorphism (`TauCeti.MatrixFactorization.IsReduced.of_iso`), and
  in bases of the components it says that both matrices have entries in `𝔪`
  (`TauCeti.MatrixFactorization.isReduced_iff_forall_toMatrix_mem`).

## Main results

In the namespace `TauCeti.MatrixFactorization`:

* `range_d₁_le_iff_forall_not_isUnimodular`: `d₁` takes values in `𝔪 X₀` exactly when the
  cokernel of the reduction has no nonzero free summand; in particular
  `IsReduced.forall_not_isUnimodular`.
* `exists_isReduced_quotientCokernel_iso_iff_forall_not_isUnimodular`: among the `R`-modules
  that are finitely presented of projective dimension at most one over `S`, the cokernels of
  reduced matrix factorizations are those without a nonzero free summand.
* `IsReduced.nonempty_iso_of_quotientCokernel_iso`: reduced matrix factorizations with
  isomorphic cokernels are isomorphic.
* `exists_isReduced_quotientCokernel_iso_iff_ringKrullDim_le_depth_and_forall_not_isUnimodular`:
  over a regular local ring, the cokernels of reduced matrix factorizations are the maximal
  Cohen–Macaulay `R`-modules without a nonzero free summand.

## References

* D. Eisenbud, *Homological algebra on a complete intersection, with an application to group
  representations*, Trans. Amer. Math. Soc. **260** (1980), Section 6 and Corollary 6.3.
* R.-O. Buchweitz, *Maximal Cohen–Macaulay Modules and Tate Cohomology*, Mathematical Surveys
  and Monographs **262** (2021), Section 4.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits IsLocalRing

namespace TauCeti.MatrixFactorization

variable {S : Type u} [CommRing S] {w : S}

/-! ### Reduced matrix factorizations -/

section IsLocalRing

variable [IsLocalRing S]

variable (X : MatrixFactorization S w) in
/-- A matrix factorization over a local ring is *reduced* when both differentials take values in
the maximal ideal times their targets. For finite free components this says that the matrices of
`d₀` and `d₁` have all their entries in the maximal ideal. -/
structure IsReduced : Prop where
  /-- The even-to-odd differential takes values in `𝔪 X₁`. -/
  range_d₀_le : LinearMap.range X.obj.d₀.hom.hom ≤ maximalIdeal S • (⊤ : Submodule S X.obj.X₁)
  /-- The odd-to-even differential takes values in `𝔪 X₀`. -/
  range_d₁_le : LinearMap.range X.obj.d₁.hom.hom ≤ maximalIdeal S • (⊤ : Submodule S X.obj.X₀)

/-- Reducedness is invariant under isomorphisms of matrix factorizations. -/
theorem IsReduced.of_iso {X Y : MatrixFactorization S w} (hX : X.IsReduced) (e : X ≅ Y) :
    Y.IsReduced where
  -- The components of `e.hom` are onto: evaluating `e.inv ≫ e.hom = 𝟙` at `y` composes the
  -- component maps.
  range_d₀_le := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ : ∃ x, e.hom.hom.f₀.hom.hom x = y :=
      ⟨e.inv.hom.f₀.hom.hom y, congrArg (fun k ↦ k.hom.f₀.hom.hom y) e.inv_hom_id⟩
    rw [comm₀_apply]
    exact Submodule.smul_top_le_comap_smul_top _ _ (hX.range_d₀_le ⟨x, rfl⟩)
  range_d₁_le := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ : ∃ x, e.hom.hom.f₁.hom.hom x = y :=
      ⟨e.inv.hom.f₁.hom.hom y, congrArg (fun k ↦ k.hom.f₁.hom.hom y) e.inv_hom_id⟩
    rw [comm₁_apply]
    exact Submodule.smul_top_le_comap_smul_top _ _ (hX.range_d₁_le ⟨x, rfl⟩)

/-- **Reducedness in bases.** For bases `b₀` of `X₀` and `b₁` of `X₁`, a matrix factorization is
reduced exactly when the matrices of `d₀` and `d₁` have all their entries in the maximal ideal. -/
theorem isReduced_iff_forall_toMatrix_mem {X : MatrixFactorization S w} {ι₀ ι₁ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] (b₀ : Module.Basis ι₀ S X.obj.X₀)
    (b₁ : Module.Basis ι₁ S X.obj.X₁) :
    X.IsReduced ↔ (∀ i j, LinearMap.toMatrix b₀ b₁ X.obj.d₀.hom.hom i j ∈ maximalIdeal S) ∧
      ∀ i j, LinearMap.toMatrix b₁ b₀ X.obj.d₁.hom.hom i j ∈ maximalIdeal S := by
  rw [← LinearMap.range_le_smul_top_iff_forall_toMatrix_mem,
    ← LinearMap.range_le_smul_top_iff_forall_toMatrix_mem]
  exact ⟨fun h ↦ ⟨h.range_d₀_le, h.range_d₁_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- If the cokernel of the reduction modulo `w` of a matrix factorization has no unimodular
element, that is, no nonzero free direct summand over `S/(w)`, then the odd differential `d₁` takes
values in `𝔪 X₀`. -/
theorem range_d₁_le_of_forall_not_isUnimodular (X : MatrixFactorization S w)
    (h : ∀ m : (cokernelFunctor.obj ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
      X)).obj, ¬ Module.IsUnimodular (S ⧸ Ideal.span {w}) m) :
    LinearMap.range X.obj.d₁.hom.hom ≤ maximalIdeal S • (⊤ : Submodule S X.obj.X₀) := by
  rintro _ ⟨y, rfl⟩
  by_contra hy
  -- A functional `χ` on `X₀` with `χ (d₁ y) = 1` makes `[1 ⊗ y]` unimodular: `χ ∘ d₁` sends the
  -- image of `d₀` into `(w)`, so it descends to the cokernel of the reduction.
  obtain ⟨χ, hχ⟩ := Module.isUnimodular_iff.1
    (Module.isUnimodular_iff_notMem_maximalIdeal_smul_top.2 hy)
  let g := (Ideal.Quotient.mkₐ S (Ideal.span {w})).toLinearMap ∘ₗ χ ∘ₗ X.obj.d₁.hom.hom
  have hg (x : X.obj.X₀) : g (X.obj.d₀.hom.hom x) = 0 := by
    simp only [g, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      d₀_comp_d₁_apply, map_smul, smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self w)
  refine h (quotientCokernelπ X y)
    (Module.isUnimodular_of_apply_eq_one (f := quotientCokernelLift X g hg) ?_)
  simp [g, hχ]

/-- **The odd differential and free summands.** Let `w ∈ 𝔪` be a non-zero-divisor. The odd
differential `d₁` of a matrix factorization takes values in `𝔪 X₀` exactly when no element of the
cokernel of the reduction modulo `w` is unimodular, that is, when this cokernel has no nonzero free
direct summand over `S/(w)`. -/
theorem range_d₁_le_iff_forall_not_isUnimodular (hw : w ∈ nonZeroDivisors S)
    (hwm : w ∈ maximalIdeal S) (X : MatrixFactorization S w) :
    LinearMap.range X.obj.d₁.hom.hom ≤ maximalIdeal S • (⊤ : Submodule S X.obj.X₀) ↔
      ∀ m : (cokernelFunctor.obj ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
        X)).obj, ¬ Module.IsUnimodular (S ⧸ Ideal.span {w}) m := by
  constructor
  · intro hd₁ m hm
    obtain ⟨φ, hφ⟩ := Module.isUnimodular_iff.1 hm
    obtain ⟨y, rfl⟩ := quotientCokernelπ_surjective X m
    -- Lift `φ ∘ [1 ⊗ -]` to `ψ : X₁ → S`; then `ψ ∘ d₀` takes values in `(w)`.
    obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property
      (Ideal.Quotient.mkₐ S (Ideal.span {w})).toLinearMap (compQuotientCokernelπ X φ)
      (Ideal.Quotient.mkₐ_surjective S _)
    have hψ' (y : X.obj.X₁) : Ideal.Quotient.mk _ (ψ y) = φ (quotientCokernelπ X y) := by
      simpa using LinearMap.congr_fun hψ y
    have hrange : LinearMap.range (ψ ∘ₗ X.obj.d₀.hom.hom) ≤ Ideal.span {w} := by
      rintro _ ⟨x, rfl⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, LinearMap.comp_apply, hψ']
      exact (congrArg φ ((exact_d₀_quotientCokernelπ X _).2 ⟨x, rfl⟩)).trans φ.map_zero
    -- Since `d₁ y ∈ 𝔪 X₀`, `w ψ(y) = ψ(d₀ (d₁ y))` lies in `𝔪 • (w) = (w) 𝔪`.
    have hmem : w * ψ y ∈ Ideal.span {w} * maximalIdeal S := by
      have h : ψ (X.obj.d₀.hom.hom (X.obj.d₁.hom.hom y)) ∈
          maximalIdeal S • Submodule.map (ψ ∘ₗ X.obj.d₀.hom.hom) ⊤ := by
        rw [← Submodule.map_smul'']
        exact Submodule.mem_map_of_mem (hd₁ ⟨y, rfl⟩)
      rw [d₁_comp_d₀_apply, map_smul, smul_eq_mul, Submodule.map_top] at h
      rw [mul_comm (Ideal.span {w})]
      exact Submodule.smul_mono le_rfl hrange h
    obtain ⟨z, hz, hwz⟩ := Ideal.mem_span_singleton_mul.1 hmem
    have hzy : z = ψ y := by
      have h0 : (z - ψ y) * w = 0 := by rw [sub_mul, mul_comm z, hwz, mul_comm, sub_self]
      exact sub_eq_zero.1 (mem_nonZeroDivisors_iff.1 hw |>.2 _ h0)
    -- But `ψ(y) ≡ φ([1 ⊗ y]) = 1` modulo `(w) ⊆ 𝔪`, so `1 ∈ 𝔪`.
    have h1 : ψ y - 1 ∈ maximalIdeal S := by
      refine (Ideal.span_singleton_le_iff_mem _).2 hwm (Ideal.Quotient.eq.1 ?_)
      rw [map_one, ← hφ]
      exact hψ' y
    have h1' := sub_mem (hzy ▸ hz) h1
    rw [sub_sub_cancel] at h1'
    exact (maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).2 h1')
  · exact range_d₁_le_of_forall_not_isUnimodular X

/-- **Reduced factorizations have no free summand.** For a non-zero-divisor `w ∈ 𝔪`, the cokernel
of the reduction modulo `w` of a reduced matrix factorization has no unimodular element, that is,
no nonzero free direct summand over `S/(w)`. -/
theorem IsReduced.forall_not_isUnimodular (hw : w ∈ nonZeroDivisors S)
    (hwm : w ∈ maximalIdeal S) {X : MatrixFactorization S w} (hX : X.IsReduced) :
    ∀ m : (cokernelFunctor.obj ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
      X)).obj, ¬ Module.IsUnimodular (S ⧸ Ideal.span {w}) m :=
  (range_d₁_le_iff_forall_not_isUnimodular hw hwm X).1 hX.range_d₁_le

/-! ### Existence -/

/-- **Cokernels of reduced matrix factorizations.** Let `w ∈ 𝔪` be a non-zero-divisor and `M` an
`S/(w)`-module that is finitely presented over `S` with projective dimension at most one over `S`.
Then `M` is isomorphic to the cokernel of the reduction modulo `w` of a reduced matrix
factorization exactly when `M` has no unimodular element, that is, no nonzero free direct summand
over `S/(w)`. -/
theorem exists_isReduced_quotientCokernel_iso_iff_forall_not_isUnimodular
    (hw : w ∈ nonZeroDivisors S) (hwm : w ∈ maximalIdeal S) (M : ModuleCat.{u} (S ⧸ Ideal.span {w}))
    [Module.FinitePresentation S
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).obj M)]
    (hM : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).obj M) 1) :
    (∃ X : MatrixFactorization S w, X.IsReduced ∧ Nonempty
      ((cokernelFunctor.obj ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
        X)).obj ≅ M)) ↔
      ∀ m : M, ¬ Module.IsUnimodular (S ⧸ Ideal.span {w}) m := by
  constructor
  · rintro ⟨X, hX, ⟨e⟩⟩ m hm
    refine hX.forall_not_isUnimodular hw hwm (e.toLinearEquiv.symm m) ?_
    exact hm.map_linearEquiv e.toLinearEquiv.symm
  · intro hfree
    let M' := (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).obj M
    -- A minimal cover `π : Sⁿ → M`, whose kernel lies in `𝔪 Sⁿ` and is finite projective.
    obtain ⟨π, hπ, hker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul S M'
    have : Module.Finite S (LinearMap.ker π) :=
      Module.Finite.iff_fg.2 (Module.FinitePresentation.fg_ker π hπ)
    have hK : Module.Projective S (LinearMap.ker π) := by
      rw [IsProjective.iff_projective, projective_iff_hasProjectiveDimensionLE_zero]
      exact (π.hasProjectiveDimensionLE_succ_iff_ker hπ 0).1 hM
    let f : FGModuleCat.of S (LinearMap.ker π) ⟶ FGModuleCat.of S _ :=
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.ker π).subtype)
    let g : (FGModuleCat.of S _).obj ⟶ M' := ModuleCat.ofHom (Y := M') π
    have hf : Function.Injective f.hom.hom := Subtype.val_injective
    have hfg : Function.Exact f.hom.hom g.hom := LinearMap.exact_subtype_ker_map π
    -- Eisenbud's factorization `ker π ⊆ Sⁿ → ker π` of the minimal cover has cokernel `M`.
    let e := quotientCokernelIsoOfExact hf hfg hπ
    refine ⟨_, ⟨?_, ?_⟩, ⟨e⟩⟩
    · rw [ofInjective_obj_d₀]
      exact (Submodule.range_subtype _).trans_le hker
    · refine (range_d₁_le_iff_forall_not_isUnimodular hw hwm _).2 fun m hm ↦ hfree (e.hom m) ?_
      exact hm.map_linearEquiv e.toLinearEquiv

/-! ### Uniqueness -/

/-- A self-map of a reduced matrix factorization inducing the identity on the cokernel of the
reduction is an isomorphism: it is the identity up to homotopy, and on a reduced factorization
the boundary `d h + h d` of an odd map takes values in `𝔪` times the target. -/
private theorem IsReduced.isIso_of_cokernelFunctor_map_eq_id (hw : w ∈ nonZeroDivisors S)
    {X : MatrixFactorization S w} (hX : X.IsReduced) (φ : X ⟶ X)
    (hφ : cokernelFunctor.map ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).map φ) =
      𝟙 _) : IsIso φ := by
  have hnull : φ - 𝟙 X ∈ (nullHomotopic (S := S) (w := w)).hom X X := by
    refine mem_nullHomotopic_of_cokernelFunctor_map_baseChangeFunctor_map_eq_comp hw (φ - 𝟙 X)
      (Q := ModuleCat.of (S ⧸ Ideal.span {w}) (S ⧸ Ideal.span {w})) 0 0 ?_
    rw [Functor.map_sub, Functor.map_sub, hφ, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, sub_self, ObjectProperty.zero_hom, Limits.comp_zero]
  obtain ⟨h₀, h₁, hh⟩ := (mem_nullHomotopic_iff _).1 hnull
  -- Each component of `φ` is the identity plus a component of the boundary `d h + h d`.
  rw [← ObjectProperty.isIso_hom_iff, CurvedDuplex.isIso_iff, ← ObjectProperty.isIso_hom_iff,
    ← ObjectProperty.isIso_hom_iff, ConcreteCategory.isIso_iff_bijective,
    ConcreteCategory.isIso_iff_bijective]
  refine ⟨(Module.End.isUnit_iff _).1 (Ideal.isUnit_of_sub_one_eq_add_of_le_jacobson _ _
      (ringJacobson_eq_maximalIdeal S).ge hX.range_d₀_le hX.range_d₁_le
      (b := h₁.hom.hom) (c := h₀.hom.hom) ?_),
    (Module.End.isUnit_iff _).1 (Ideal.isUnit_of_sub_one_eq_add_of_le_jacobson _ _
      (ringJacobson_eq_maximalIdeal S).ge hX.range_d₁_le hX.range_d₀_le
      (b := h₀.hom.hom) (c := h₁.hom.hom) ?_)⟩
  · simpa [Module.End.one_eq_id] using
      congrArg (fun k ↦ k.hom.hom) (congrArg CurvedDuplex.Hom.f₀ hh).symm
  · simpa [Module.End.one_eq_id] using
      congrArg (fun k ↦ k.hom.hom) (congrArg CurvedDuplex.Hom.f₁ hh).symm

/-- **Uniqueness of reduced matrix factorizations.** For a non-zero-divisor `w`, two reduced matrix
factorizations whose reductions modulo `w` have isomorphic cokernels are isomorphic. -/
theorem IsReduced.nonempty_iso_of_quotientCokernel_iso (hw : w ∈ nonZeroDivisors S)
    {X Y : MatrixFactorization S w} (hX : X.IsReduced) (hY : Y.IsReduced)
    (e : (cokernelFunctor.obj ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
      X)).obj ≅ (cokernelFunctor.obj ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
        Y)).obj) :
    Nonempty (X ≅ Y) := by
  obtain ⟨f, hf⟩ :=
    exists_cokernelFunctor_map_baseChangeFunctor_map_eq hw (ObjectProperty.homMk e.hom)
  obtain ⟨g, hg⟩ :=
    exists_cokernelFunctor_map_baseChangeFunctor_map_eq hw (ObjectProperty.homMk e.inv)
  have : IsIso (f ≫ g) := hX.isIso_of_cokernelFunctor_map_eq_id hw _ <| by
    rw [Functor.map_comp, Functor.map_comp, hf, hg]
    ext1
    simp
  have : IsIso (g ≫ f) := hY.isIso_of_cokernelFunctor_map_eq_id hw _ <| by
    rw [Functor.map_comp, Functor.map_comp, hf, hg]
    ext1
    simp
  have : IsIso f := IsIso.of_isIso_comp_of_isIso_comp (f := g) (h := g) ‹_› ‹_›
  exact ⟨asIso f⟩

end IsLocalRing

/-! ### Regular local rings -/

/-- **Eisenbud's minimality clause.** Let `S` be a regular local ring, `w` a non-zero-divisor such
that `R = S/(w)` is local, so that `w ∈ 𝔪`. A finitely generated `R`-module `M` is isomorphic to
the cokernel of the reduction modulo `w` of a reduced matrix factorization of `w` exactly when `M`
is maximal Cohen–Macaulay, `dim R ≤ depth M`, and has no unimodular element, that is, no nonzero
free direct summand. The reduced factorization is then unique up to isomorphism
(`TauCeti.MatrixFactorization.IsReduced.nonempty_iso_of_quotientCokernel_iso`). -/
theorem exists_isReduced_quotientCokernel_iso_iff_ringKrullDim_le_depth_and_forall_not_isUnimodular
    {S : Type u} [CommRing S] [IsRegularLocalRing S] {w : S} [IsLocalRing (S ⧸ Ideal.span {w})]
    (hw : w ∈ nonZeroDivisors S) (M : ModuleCat.{u} (S ⧸ Ideal.span {w}))
    [Module.Finite (S ⧸ Ideal.span {w}) M] :
    (∃ X : MatrixFactorization S w, X.IsReduced ∧ Nonempty
      ((cokernelFunctor.obj ((baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {w}))).obj
        X)).obj ≅ M)) ↔
      ringKrullDim (S ⧸ Ideal.span {w}) ≤ (depth M : WithBot ℕ∞) ∧
        ∀ m : M, ¬ Module.IsUnimodular (S ⧸ Ideal.span {w}) m := by
  -- `S/(w)` is nonzero, so `w` is not a unit.
  have hwm : w ∈ maximalIdeal S := (mem_maximalIdeal w).2 fun hu ↦ not_subsingleton
    (S ⧸ Ideal.span {w}) (Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hu))
  have : Module.Finite S ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).obj M) :=
    ((Ideal.Quotient.mk (Ideal.span {w})).finite_restrictScalars_iff
      Ideal.Quotient.mk_surjective M).2 ‹_›
  have := Module.finitePresentation_of_finite S
    ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).obj M)
  rw [← hasProjectiveDimensionLE_restrictScalars_quotient_iff_ringKrullDim_le_depth hw M]
  constructor
  · rintro ⟨X, hX, he⟩
    have hM := (exists_quotientCokernel_iso_iff_hasProjectiveDimensionLE hw M).1 ⟨X, he⟩
    exact ⟨hM, (exists_isReduced_quotientCokernel_iso_iff_forall_not_isUnimodular hw hwm M hM).1
      ⟨X, hX, he⟩⟩
  · rintro ⟨hM, hfree⟩
    exact (exists_isReduced_quotientCokernel_iso_iff_forall_not_isUnimodular hw hwm M hM).2 hfree

end TauCeti.MatrixFactorization
