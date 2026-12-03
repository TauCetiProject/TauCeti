/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.RestrictScalars
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Eigenspaces of Hodge–Tate maps under restriction of scalars

For a commutative `R₀`-algebra `R` with `PadicAlgCl p ⊗[R₀] R` totally split over `PadicAlgCl p`
and an `R`-linear representation `ρ` of a monoid `Γ` on `T`, this file decomposes the eigenspace
of `ζ ∈ R` with eigenvalue `w ∈ ℂ_[p]` inside the weight-`u` Hodge–Tate space
`hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u` (for `γ₀ : R₀ →+* ℂ_[p]` compatible with
`algebraMap R₀ (PadicAlgCl p)`).

## Main definitions and results

* `PadicComplex.hodgeTateMaps.smulEigenspace`, `PadicComplex.hodgeTateMaps.mem_smulEigenspace_iff`:
  the `PadicAlgCl p`-submodule of `hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u` consisting of maps
  `f` satisfying `f (ζ • t) = w * f t` for all `t : T`, and its membership characterization.
* `PadicComplex.hodgeTateMaps.forall_apply_smul_eq_iff`: a weight-`u` Hodge–Tate map satisfies
  `f (ζ • t) = w * f t` for all `t` if and only if its `restrictScalarsEquiv` component vanishes
  at every `φ : R →ₐ[R₀] PadicAlgCl p` with `(φ ζ : ℂ_[p]) ≠ w`.
* `PadicComplex.hodgeTateMaps.smulEigenspaceEquiv`,
  `PadicComplex.hodgeTateMaps.smulEigenspaceEquiv_symm_apply`: `PadicAlgCl p`-linear equivalence
  identifying `smulEigenspace u ζ w` with the product of the weight-`u` Hodge–Tate spaces at
  embeddings `φ` with `(φ ζ : ℂ_[p]) = w`.
* `PadicComplex.hodgeTateMaps.finrank_smulEigenspace`: exact `PadicAlgCl p`-dimension of
  `smulEigenspace u ζ w` as the sum of `hodgeTateJump` over `{φ | (φ ζ : ℂ_[p]) = w}`, assuming
  finite-dimensionality at those embeddings.
* `PadicComplex.finrank_span_le_sum_hodgeTateJump_of_apply_smul_eq`: any set of weight-`u`
  Hodge–Tate maps satisfying `f (ζ • t) = w * f t` spans over `ℂ_[p]` a space of dimension at most
  `∑ φ with (φ ζ : ℂ_[p]) = w, hodgeTateJump j ρ ((algebraMap _ ℂ_[p]).comp φ.toRingHom) u`.
* `PadicComplex.finrank_span_smulEigenspace`: when `Set.range j ∈ 𝓝 1`, the `ℂ_[p]`-span of the
  full eigenspace attains this bound with equality.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), Exp. III.
* O. Brinon, B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009).

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean`
(`New.Period.IsPotentiallyCrystalline.sum_jump_eq_jump_overZp`).
-/

public section

open Topology Filter Module
open scoped TensorProduct

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ R₀ R T : Type*} [Monoid Γ] [CommRing R₀] [CommRing R]
  [Algebra R₀ R] [AddCommMonoid T] [Module R₀ T] [Module R T] [IsScalarTower R₀ R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T} {γ₀ : R₀ →+* ℂ_[p]}

/-- The `PadicAlgCl p`-submodule of weight-`u` Hodge–Tate maps for `ρ.restrictScalars R₀` on which
scalar multiplication by `ζ : R` acts as multiplication by `w : ℂ_[p]`. -/
def hodgeTateMaps.smulEigenspace (u : ℤ) (ζ : R) (w : ℂ_[p]) :
    Submodule (PadicAlgCl p) (hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) where
  carrier := {f | ∀ t : T, f.val (ζ • t) = w * f.val t}
  add_mem' hf hg t := by simp [hf t, hg t, mul_add]
  zero_mem' t := by simp
  smul_mem' c f hf t := by
    simp only [Submodule.coe_smul_of_tower, LinearMap.smul_apply, Algebra.smul_def, hf t]
    ring

/-- Membership in `hodgeTateMaps.smulEigenspace u ζ w`. -/
@[simp]
theorem hodgeTateMaps.mem_smulEigenspace_iff (u : ℤ) (ζ : R) (w : ℂ_[p])
    {f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u} :
    f ∈ hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w ↔
      ∀ t : T, f.val (ζ • t) = w * f.val t :=
  Iff.rfl

section Split

variable [Algebra R₀ (PadicAlgCl p)]
  [RingHomCompTriple (algebraMap R₀ (PadicAlgCl p)) (algebraMap (PadicAlgCl p) ℂ_[p]) γ₀]
  [Fintype (R →ₐ[R₀] PadicAlgCl p)]
  [Algebra.IsFiniteSplit (PadicAlgCl p) (PadicAlgCl p ⊗[R₀] R)]

/-- Under restriction of scalars for a totally split algebra `PadicAlgCl p ⊗[R₀] R`, a weight-`u`
Hodge–Tate map satisfies `f (ζ • t) = w * f t` for all `t` if and only if its
`restrictScalarsEquiv` component vanishes at every embedding `φ : R →ₐ[R₀] PadicAlgCl p` with
`(φ ζ : ℂ_[p]) ≠ w`. -/
theorem hodgeTateMaps.forall_apply_smul_eq_iff (u : ℤ) (ζ : R) (w : ℂ_[p])
    (f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) :
    (∀ t : T, f.val (ζ • t) = w * f.val t) ↔
      ∀ φ : R →ₐ[R₀] PadicAlgCl p, algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) ≠ w →
        hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u f φ = 0 := by
  set g := hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u f
  have hsum (t : T) : f.val t = ∑ φ : R →ₐ[R₀] PadicAlgCl p, (g φ).val t := by
    simpa [g] using hodgeTateMaps.restrictScalarsEquiv_symm_apply (R₀ := R₀) (j := j) (ρ := ρ)
      (γ₀ := γ₀) u g t
  refine ⟨fun hf φ hφ ↦ ?_, fun hg t ↦ ?_⟩
  · let emb : (R →ₐ[R₀] PadicAlgCl p) → (R →* ℂ_[p]) :=
      fun ψ ↦ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (ψ : R →+* PadicAlgCl p)).toMonoidHom
    have hlin : LinearIndependent ℂ_[p] (fun ψ ↦ (emb ψ : R → ℂ_[p])) :=
      (linearIndependent_monoidHom R ℂ_[p]).comp emb fun _ _ h ↦ AlgHom.ext fun r ↦
        FaithfulSMul.algebraMap_injective (PadicAlgCl p) ℂ_[p] (DFunLike.congr_fun h r)
    ext t
    have hmul : (algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) - w) * (g φ).val t = 0 := by
      refine Fintype.linearIndependent_iff.mp hlin
        (fun ψ ↦ (algebraMap (PadicAlgCl p) ℂ_[p] (ψ ζ) - w) * (g ψ).val t) ?_ φ
      ext r
      rw [Pi.zero_apply, ← sub_eq_zero.mpr (hf (r • t)), Finset.sum_apply, hsum, hsum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      have hemb : emb ψ r = algebraMap (PadicAlgCl p) ℂ_[p] (ψ r) := rfl
      rw [(g ψ).val.map_smulₛₗ ζ (r • t), (g ψ).val.map_smulₛₗ r t]
      simp only [Pi.smul_apply, smul_eq_mul, hemb, RingHom.comp_apply, RingHom.coe_coe]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hφ)
  · rw [hsum (ζ • t), hsum t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hφ : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w
    · rw [(g φ).val.map_smulₛₗ ζ t]; simp [hφ]
    · simp [hg φ hφ]

/-- `PadicAlgCl p`-linear equivalence identifying the `ζ`-eigenspace of weight-`u` Hodge–Tate maps
for `ρ.restrictScalars R₀` with the product of the weight-`u` Hodge–Tate spaces over all embeddings
`φ : R →ₐ[R₀] PadicAlgCl p` satisfying `(φ ζ : ℂ_[p]) = w`. -/
noncomputable def hodgeTateMaps.smulEigenspaceEquiv (u : ℤ) (ζ : R) (w : ℂ_[p]) :
    hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w ≃ₗ[PadicAlgCl p]
      ∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
        hodgeTateMaps j ρ
          ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u := by
  classical
  exact
    { toFun := fun f φ ↦ hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u f.val φ.val
      map_add' := fun _ _ ↦ by ext φ t; simp
      map_smul' := fun _ _ ↦ by ext φ t; simp
      invFun := fun g ↦
        ⟨(hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u).symm
            (fun φ ↦ if h : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w then g ⟨φ, h⟩ else 0),
          (hodgeTateMaps.forall_apply_smul_eq_iff u ζ w _).mpr fun φ hφ ↦ by simp [hφ]⟩
      left_inv := fun f ↦ Subtype.ext <|
        (hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u).injective <| funext fun φ ↦ by
          by_cases hφ : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w
          · simp [hφ]
          · simp [hφ, (hodgeTateMaps.forall_apply_smul_eq_iff u ζ w f.val).mp f.property φ hφ]
      right_inv := fun g ↦ funext fun φ ↦ by simp [φ.property] }

/-- The inverse of `hodgeTateMaps.smulEigenspaceEquiv` sums the component Hodge–Tate maps over all
embeddings `φ` with `(φ ζ : ℂ_[p]) = w`. -/
@[simp]
theorem hodgeTateMaps.smulEigenspaceEquiv_symm_apply (u : ℤ) (ζ : R) (w : ℂ_[p])
    [DecidablePred fun φ : R →ₐ[R₀] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w]
    (g : ∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      hodgeTateMaps j ρ
        ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)
    (t : T) :
    ((((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w).symm g :
        hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w) :
        hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u) : T →ₛₗ[γ₀] ℂ_[p]) t =
      ∑ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
        (g φ).val t := by
  rw [hodgeTateMaps.smulEigenspaceEquiv]
  dsimp only [LinearEquiv.coe_symm_mk]
  rw [hodgeTateMaps.restrictScalarsEquiv_symm_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun φ : R →ₐ[R₀] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w)]
  conv_lhs =>
    arg 2
    rw [Finset.sum_eq_zero fun φ hφ ↦ by simp [(Finset.mem_filter.mp hφ).right]]
  rw [add_zero, Finset.sum_subtype (p := fun φ ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w)
      (Finset.univ.filter _) (by simp)]
  exact Finset.sum_congr rfl fun φ _ ↦ by simp [φ.property]

/-- The `PadicAlgCl p`-dimension of the `ζ`-eigenspace `hodgeTateMaps.smulEigenspace u ζ w` equals
the sum of `hodgeTateJump` over all embeddings `φ : R →ₐ[R₀] PadicAlgCl p` with
`(φ ζ : ℂ_[p]) = w`. -/
theorem hodgeTateMaps.finrank_smulEigenspace (u : ℤ) (ζ : R) (w : ℂ_[p])
    [DecidablePred fun φ : R →ₐ[R₀] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w]
    [∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ
          ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)] :
    Module.finrank (PadicAlgCl p)
        (hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w) =
      ∑ φ : R →ₐ[R₀] PadicAlgCl p with algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w,
        hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u := by
  have (φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w}) :
      Module.Free (PadicAlgCl p) _ := Module.Free.of_basis
    (Basis.ofVectorSpace (PadicAlgCl p)
      (hodgeTateMaps j ρ
        ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u))
  rw [(hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) u ζ w).finrank_eq, Module.finrank_pi_fintype]
  simp only [← hodgeTateJump_def]
  exact (Finset.sum_subtype (Finset.univ.filter _) (by simp)
    (fun φ : R →ₐ[R₀] PadicAlgCl p ↦
      hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u)).symm

/-- Any set of weight-`u` Hodge–Tate maps for `ρ.restrictScalars R₀` satisfying
`f (ζ • t) = w * f t` spans over `ℂ_[p]` a space of dimension at most the sum of `hodgeTateJump`
over all embeddings `φ : R →ₐ[R₀] PadicAlgCl p` with `(φ ζ : ℂ_[p]) = w`. -/
theorem finrank_span_le_sum_hodgeTateJump_of_apply_smul_eq (u : ℤ) (ζ : R) (w : ℂ_[p])
    [DecidablePred fun φ : R →ₐ[R₀] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w]
    [∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ
          ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)]
    (F : Set (T →ₛₗ[γ₀] ℂ_[p]))
    (hF : ∀ f ∈ F, f ∈ hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u ∧
      ∀ t : T, f (ζ • t) = w * f t) :
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] F) ≤
      ∑ φ : R →ₐ[R₀] PadicAlgCl p with algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w,
        hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u := by
  classical
  let E := hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w
  have (φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w}) :
      Module.Free (PadicAlgCl p) _ := Module.Free.of_basis (Basis.ofVectorSpace (PadicAlgCl p)
    (hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u))
  have hfin : Module.Finite (PadicAlgCl p) E :=
    Module.Finite.equiv (hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) u ζ w).symm
  have hfree : Module.Free (PadicAlgCl p) E :=
    Module.Free.of_equiv (hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) u ζ w).symm
  have b := Module.finBasis (PadicAlgCl p) E
  have hle : Submodule.span ℂ_[p] F ≤ Submodule.span ℂ_[p] (Set.range fun i ↦ (b i).val.val) := by
    refine Submodule.span_le.mpr fun f hf ↦ ?_
    let f' : E := ⟨⟨f, (hF f hf).left⟩, (hF f hf).right⟩
    have hf_eq : f = ∑ i, algebraMap (PadicAlgCl p) ℂ_[p] (b.repr f' i) • (b i).val.val := by
      simpa only [f', Submodule.coe_sum, Submodule.coe_smul_of_tower, algebraMap_smul] using
        congrArg (fun x : E ↦ x.val.val) (b.sum_repr f').symm
    rw [hf_eq]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin_span : Module.Finite ℂ_[p] (Submodule.span ℂ_[p] (Set.range fun i ↦ (b i).val.val)) :=
    Module.Finite.span_of_finite ℂ_[p] (Set.finite_range _)
  calc Module.finrank ℂ_[p] (Submodule.span ℂ_[p] F)
      ≤ Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range fun i ↦ (b i).val.val)) :=
        Submodule.finrank_mono hle
    _ ≤ (Set.range fun i ↦ (b i).val.val).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (Fin (Module.finrank (PadicAlgCl p) E)) := by
        rw [Set.toFinset_range]; exact Finset.card_image_le
    _ = ∑ φ : R →ₐ[R₀] PadicAlgCl p with algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w,
          hodgeTateJump j ρ
            ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u := by
        rw [Fintype.card_fin, hodgeTateMaps.finrank_smulEigenspace]

/-- When `Set.range j ∈ 𝓝 1`, the `ℂ_[p]`-span of the full `ζ`-eigenspace
`hodgeTateMaps.smulEigenspace u ζ w` has dimension equal to the sum of `hodgeTateJump` over all
embeddings `φ : R →ₐ[R₀] PadicAlgCl p` with `(φ ζ : ℂ_[p]) = w`. -/
theorem finrank_span_smulEigenspace (hj : Set.range j ∈ 𝓝 1) (u : ℤ) (ζ : R) (w : ℂ_[p])
    [DecidablePred fun φ : R →ₐ[R₀] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w]
    [∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ
          ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)] :
    Module.finrank ℂ_[p]
        (Submodule.span ℂ_[p]
          ((fun f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u ↦ f.val) ''
            (hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w :
              Set _))) =
      ∑ φ : R →ₐ[R₀] PadicAlgCl p with algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w,
        hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u := by
  let E := hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w
  have (φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w}) :
      Module.Free (PadicAlgCl p) _ := Module.Free.of_basis (Basis.ofVectorSpace (PadicAlgCl p)
    (hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u))
  have hfin : Module.Finite (PadicAlgCl p) E :=
    Module.Finite.equiv (hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) u ζ w).symm
  have hfree : Module.Free (PadicAlgCl p) E :=
    Module.Free.of_equiv (hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) u ζ w).symm
  have b := Module.finBasis (PadicAlgCl p) E
  have hspan : Submodule.span ℂ_[p]
      ((fun f : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u ↦ f.val) '' (E : Set _)) =
      Submodule.span ℂ_[p] (Set.range fun i ↦ (b i).val.val) := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ ?_)
      (Submodule.span_mono fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨(b i).val, (b i).property, rfl⟩)
    have hf_eq : f.val = ∑ i, algebraMap (PadicAlgCl p) ℂ_[p] (b.repr ⟨f, hf⟩ i) • (b i).val.val :=
      by simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, algebraMap_smul] using
        congrArg (fun x : E ↦ x.val.val) (b.sum_repr ⟨f, hf⟩).symm
    dsimp only
    rw [hf_eq]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli_alg : LinearIndependent (PadicAlgCl p) (fun i ↦ (b i).val.val) :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have h0 : ∑ k, c k • b k = 0 := Subtype.ext <| Subtype.ext <| by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using hc
      simpa [map_sum, map_smul, Finsupp.single_apply] using congrArg (fun x ↦ b.repr x i) h0
  have hli_cp : LinearIndependent ℂ_[p] (fun i ↦ (b i).val.val) := by
    have hsig := linearIndependent_sigma_of_hodgeTateMaps (j := j) (ρ := ρ.restrictScalars R₀)
      (γ := γ₀) hj (ι := fun v ↦ PLift (v = u) × Fin (Module.finrank (PadicAlgCl p) E))
      (f := fun _ x ↦ (b x.snd).val.val) (fun _ x ↦ x.fst.down ▸ (b x.snd).val.property)
      (fun v ↦ by
        rcases eq_or_ne v u with rfl | hne
        · exact hli_alg.comp Prod.snd fun ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _⟩ h ↦ by cases h; rfl
        · have : IsEmpty (PLift (v = u)) := ⟨fun x ↦ hne x.down⟩
          exact linearIndependent_empty_type)
    exact hsig.comp (fun i ↦ ⟨u, ⟨rfl⟩, i⟩) fun _ _ h ↦ by simpa using h
  rw [hspan, finrank_span_eq_card hli_cp, Fintype.card_fin, hodgeTateMaps.finrank_smulEigenspace]

end Split

end PadicComplex
