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
`algebraMap R₀ (PadicAlgCl p)`). It also provides general `ℂ_[p]`-span dimension bounds for
arbitrary finite-dimensional `PadicAlgCl p`-submodules of `hodgeTateMaps`.

## Main definitions and results

* `PadicComplex.hodgeTateMaps.span_image_eq_span_range_basis`: the `ℂ_[p]`-span of a
  `PadicAlgCl p`-submodule `E` of `hodgeTateMaps j ρ γ u` equals the `ℂ_[p]`-span of any
  `PadicAlgCl p`-basis of `E`.
* `PadicComplex.hodgeTateMaps.finite_span_image`,
  `PadicComplex.hodgeTateMaps.finrank_span_image_le`,
  `PadicComplex.hodgeTateMaps.finrank_span_image_eq`: for any finite-dimensional
  `PadicAlgCl p`-submodule `E` of `hodgeTateMaps j ρ γ u`, its `ℂ_[p]`-span is finite-dimensional
  with dimension at most `Module.finrank (PadicAlgCl p) E`, and equal to
  `Module.finrank (PadicAlgCl p) E` when `Set.range j ∈ 𝓝 1`.
* `PadicComplex.hodgeTateMaps.smulEigenspace`, `PadicComplex.hodgeTateMaps.mem_smulEigenspace_iff`:
  the `PadicAlgCl p`-submodule of `hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u` consisting of maps
  `f` satisfying `f (ζ • t) = w * f t` for all `t : T`, and its membership characterization.
* `PadicComplex.hodgeTateMaps.forall_apply_smul_eq_iff`: a weight-`u` Hodge–Tate map satisfies
  `f (ζ • t) = w * f t` for all `t` if and only if its `restrictScalarsEquiv` component vanishes
  at every `φ : R →ₐ[R₀] PadicAlgCl p` with `(φ ζ : ℂ_[p]) ≠ w`.
* `PadicComplex.hodgeTateMaps.smulEigenspaceEquiv`,
  `PadicComplex.hodgeTateMaps.smulEigenspaceEquiv_apply`,
  `PadicComplex.hodgeTateMaps.restrictScalarsEquiv_smulEigenspaceEquiv_symm`,
  `PadicComplex.hodgeTateMaps.smulEigenspaceEquiv_symm_apply`: `PadicAlgCl p`-linear equivalence
  identifying `smulEigenspace u ζ w` with the product of the weight-`u` Hodge–Tate spaces at
  embeddings `φ` with `(φ ζ : ℂ_[p]) = w`, together with evaluation lemmas in both directions.
* `PadicComplex.hodgeTateMaps.finite_smulEigenspace`,
  `PadicComplex.hodgeTateMaps.finrank_smulEigenspace`: finite-dimensionality and exact
  `PadicAlgCl p`-dimension of `smulEigenspace u ζ w` as the sum of `hodgeTateJump` over
  `{φ | (φ ζ : ℂ_[p]) = w}`, assuming finite-dimensionality at those embeddings.
* `PadicComplex.finrank_span_le_sum_hodgeTateJump_of_apply_smul_eq`: any set of weight-`u`
  Hodge–Tate maps satisfying `f (ζ • t) = w * f t` spans over `ℂ_[p]` a space of dimension at most
  `∑ φ with (φ ζ : ℂ_[p]) = w, hodgeTateJump j ρ ((algebraMap _ ℂ_[p]).comp φ.toRingHom) u`,
  assuming finite-dimensionality at those embeddings.
* `PadicComplex.finrank_span_smulEigenspace`: when `Set.range j ∈ 𝓝 1` and assuming
  finite-dimensionality at those embeddings, the `ℂ_[p]`-span of the full eigenspace attains this
  bound with equality.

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

section SubmoduleSpan

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid T]
  [Module R T] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T}
  {γ : R →+* ℂ_[p]} {u : ℤ}

/-- The `ℂ_[p]`-span of a `PadicAlgCl p`-submodule `E` of `hodgeTateMaps j ρ γ u` equals the
`ℂ_[p]`-span of the image of any `PadicAlgCl p`-basis of `E`. -/
theorem hodgeTateMaps.span_image_eq_span_range_basis {ι : Type*}
    (E : Submodule (PadicAlgCl p) (hodgeTateMaps j ρ γ u)) (b : Basis ι (PadicAlgCl p) E) :
    Submodule.span ℂ_[p]
        ((Subtype.val : hodgeTateMaps j ρ γ u → (T →ₛₗ[γ] ℂ_[p])) '' (E : Set _)) =
      Submodule.span ℂ_[p] (Set.range fun i ↦ (b i).val.val) := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ ?_)
    (Submodule.span_mono fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨(b i).val, (b i).property, rfl⟩)
  have hf_eq : f.val =
      ∑ i ∈ (b.repr ⟨f, hf⟩).support,
        algebraMap (PadicAlgCl p) ℂ_[p] (b.repr ⟨f, hf⟩ i) • (b i).val.val := by
    have h := congrArg (fun x : E ↦ x.val.val) (b.linearCombination_repr ⟨f, hf⟩).symm
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, algebraMap_smul] using h
  rw [hf_eq]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Helper supplying `Module.Free (PadicAlgCl p) E` for a submodule `E` of `hodgeTateMaps`:
`Module.Free.of_divisionRing` is not synthesized automatically because `LinearMap.addCommGroup`
does not unify with `LinearMap.addCommMonoid` during `Submodule.addCommGroup` lookup. -/
private theorem hodgeTateMaps.free_submodule
    (E : Submodule (PadicAlgCl p) (hodgeTateMaps j ρ γ u)) :
    Module.Free (PadicAlgCl p) E := by
  have := Module.Free.of_divisionRing (PadicAlgCl p) (E.map (hodgeTateMaps j ρ γ u).subtype)
  exact Module.Free.of_equiv
    (Submodule.equivMapOfInjective (hodgeTateMaps j ρ γ u).subtype Subtype.val_injective E).symm

/-- For any finite-dimensional `PadicAlgCl p`-submodule `E` of `hodgeTateMaps j ρ γ u`, the
`ℂ_[p]`-span of `E` in `T →ₛₗ[γ] ℂ_[p]` is finite-dimensional over `ℂ_[p]`. -/
theorem hodgeTateMaps.finite_span_image
    (E : Submodule (PadicAlgCl p) (hodgeTateMaps j ρ γ u)) [Module.Finite (PadicAlgCl p) E] :
    Module.Finite ℂ_[p]
      (Submodule.span ℂ_[p]
        ((Subtype.val : hodgeTateMaps j ρ γ u → (T →ₛₗ[γ] ℂ_[p])) '' (E : Set _))) := by
  have := hodgeTateMaps.free_submodule E
  rw [hodgeTateMaps.span_image_eq_span_range_basis E (Module.finBasis (PadicAlgCl p) E)]
  exact Module.Finite.span_of_finite ℂ_[p] (Set.finite_range _)

/-- For any finite-dimensional `PadicAlgCl p`-submodule `E` of `hodgeTateMaps j ρ γ u`, the
`ℂ_[p]`-span of `E` in `T →ₛₗ[γ] ℂ_[p]` has dimension at most
`Module.finrank (PadicAlgCl p) E`. -/
theorem hodgeTateMaps.finrank_span_image_le
    (E : Submodule (PadicAlgCl p) (hodgeTateMaps j ρ γ u)) [Module.Finite (PadicAlgCl p) E] :
    Module.finrank ℂ_[p]
        (Submodule.span ℂ_[p]
          ((Subtype.val : hodgeTateMaps j ρ γ u → (T →ₛₗ[γ] ℂ_[p])) '' (E : Set _))) ≤
      Module.finrank (PadicAlgCl p) E := by
  classical
  have := hodgeTateMaps.free_submodule E
  have b := Module.finBasis (PadicAlgCl p) E
  rw [hodgeTateMaps.span_image_eq_span_range_basis E b]
  calc Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range fun i ↦ (b i).val.val))
      ≤ (Set.range fun i ↦ (b i).val.val).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (Fin (Module.finrank (PadicAlgCl p) E)) := by
        rw [Set.toFinset_range]; exact Finset.card_image_le
    _ = Module.finrank (PadicAlgCl p) E := Fintype.card_fin _

/-- When `Set.range j ∈ 𝓝 1`, for any finite-dimensional `PadicAlgCl p`-submodule `E` of
`hodgeTateMaps j ρ γ u`, the `ℂ_[p]`-span of `E` in `T →ₛₗ[γ] ℂ_[p]` has dimension equal to
`Module.finrank (PadicAlgCl p) E`. -/
theorem hodgeTateMaps.finrank_span_image_eq (hj : Set.range j ∈ 𝓝 1)
    (E : Submodule (PadicAlgCl p) (hodgeTateMaps j ρ γ u)) [Module.Finite (PadicAlgCl p) E] :
    Module.finrank ℂ_[p]
        (Submodule.span ℂ_[p]
          ((Subtype.val : hodgeTateMaps j ρ γ u → (T →ₛₗ[γ] ℂ_[p])) '' (E : Set _))) =
      Module.finrank (PadicAlgCl p) E := by
  have := hodgeTateMaps.free_submodule E
  have b := Module.finBasis (PadicAlgCl p) E
  have hli_alg : LinearIndependent (PadicAlgCl p) (fun i ↦ (b i).val.val) :=
    (LinearMap.linearIndependent_iff_of_injOn
      ((hodgeTateMaps j ρ γ u).subtype.comp E.subtype) (v := b)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))).mpr b.linearIndependent
  have hli_cp : LinearIndependent ℂ_[p] (fun i ↦ (b i).val.val) := by
    have hsig := linearIndependent_sigma_of_hodgeTateMaps (j := j) (ρ := ρ) (γ := γ) hj
      (ι := fun v ↦ PLift (v = u) × Fin (Module.finrank (PadicAlgCl p) E))
      (f := fun _ x ↦ (b x.snd).val.val) (fun _ x ↦ x.fst.down ▸ (b x.snd).val.property)
      (fun v ↦ by
        rcases eq_or_ne v u with rfl | hne
        · exact hli_alg.comp Prod.snd fun ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _⟩ h ↦ by cases h; rfl
        · have : IsEmpty (PLift (v = u)) := ⟨fun x ↦ hne x.down⟩
          exact linearIndependent_empty_type)
    exact hsig.comp (fun i ↦ ⟨u, ⟨rfl⟩, i⟩) fun _ _ h ↦ by simpa using h
  rw [hodgeTateMaps.span_image_eq_span_range_basis E b, finrank_span_eq_card hli_cp,
    Fintype.card_fin]

end SubmoduleSpan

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
  · ext t
    have hmul : (algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) - w) * (g φ).val t = 0 := by
      refine Fintype.linearIndependent_iff.mp
        (linearIndependent_algebraMap_comp_algHom (p := p) (R₀ := R₀) (R := R))
        (fun ψ ↦ (algebraMap (PadicAlgCl p) ℂ_[p] (ψ ζ) - w) * (g ψ).val t) ?_ φ
      ext r
      rw [Pi.zero_apply, ← sub_eq_zero.mpr (hf (r • t)), Finset.sum_apply, hsum, hsum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [(g ψ).val.map_smulₛₗ ζ (r • t), (g ψ).val.map_smulₛₗ r t]
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, RingHom.comp_apply,
        RingHom.coe_coe]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hφ)
  · rw [hsum (ζ • t), hsum t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hφ : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w
    · rw [(g φ).val.map_smulₛₗ ζ t]; simp [hφ]
    · simp [hg φ hφ]

open Classical in
/-- `PadicAlgCl p`-linear equivalence identifying the `ζ`-eigenspace of weight-`u` Hodge–Tate maps
for `ρ.restrictScalars R₀` with the product of the weight-`u` Hodge–Tate spaces over all embeddings
`φ : R →ₐ[R₀] PadicAlgCl p` satisfying `(φ ζ : ℂ_[p]) = w`. -/
noncomputable def hodgeTateMaps.smulEigenspaceEquiv (u : ℤ) (ζ : R) (w : ℂ_[p]) :
    hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w ≃ₗ[PadicAlgCl p]
      ∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
        hodgeTateMaps j ρ
          ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u where
  toFun f φ := hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u f.val φ.val
  map_add' _ _ := by ext φ t; simp
  map_smul' _ _ := by ext φ t; simp
  invFun g :=
    ⟨(hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u).symm
        (fun φ ↦ if h : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w then g ⟨φ, h⟩ else 0),
      (hodgeTateMaps.forall_apply_smul_eq_iff u ζ w _).mpr fun φ hφ ↦ by simp [hφ]⟩
  left_inv f := Subtype.ext <|
    (hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u).injective <| funext fun φ ↦ by
      by_cases hφ : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w
      · simp [hφ]
      · simp [hφ, (hodgeTateMaps.forall_apply_smul_eq_iff u ζ w f.val).mp f.property φ hφ]
  right_inv g := funext fun φ ↦ by simp [φ.property]

/-- The forward map of `hodgeTateMaps.smulEigenspaceEquiv` restricts `restrictScalarsEquiv` to
embeddings `φ` with `(φ ζ : ℂ_[p]) = w`. -/
@[simp]
theorem hodgeTateMaps.smulEigenspaceEquiv_apply (u : ℤ) (ζ : R) (w : ℂ_[p])
    (f : hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w)
    (φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w}) :
    hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w f φ =
      hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u f.val φ.val := by
  rfl

/-- The `restrictScalarsEquiv` components of `(smulEigenspaceEquiv u ζ w).symm g` agree with `g` at
embeddings `φ` with `(φ ζ : ℂ_[p]) = w` and vanish elsewhere. -/
@[simp]
theorem hodgeTateMaps.restrictScalarsEquiv_smulEigenspaceEquiv_symm (u : ℤ) (ζ : R) (w : ℂ_[p])
    [DecidablePred fun φ : R →ₐ[R₀] PadicAlgCl p ↦ algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w]
    (g : ∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      hodgeTateMaps j ρ
        ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)
    (φ : R →ₐ[R₀] PadicAlgCl p) :
    hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u
        ((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀)
          u ζ w).symm g).val φ =
      if h : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w then g ⟨φ, h⟩ else 0 := by
  by_cases hφ : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w
  · simpa [hφ] using congrFun
      ((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀)
        u ζ w).apply_symm_apply g) ⟨φ, hφ⟩
  · simp [hφ, (hodgeTateMaps.forall_apply_smul_eq_iff u ζ w _).mp
      ((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀)
        u ζ w).symm g).property φ hφ]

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
  rw [← (hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u).symm_apply_apply
      ((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀)
        u ζ w).symm g).val,
    hodgeTateMaps.restrictScalarsEquiv_symm_apply]
  have hterm :
      (fun φ : R →ₐ[R₀] PadicAlgCl p ↦
        (hodgeTateMaps.restrictScalarsEquiv (R₀ := R₀) u
          ((hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀)
            u ζ w).symm g).val φ).val t) =
      fun φ ↦ if h : algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w then (g ⟨φ, h⟩).val t else 0 := by
    ext φ
    rw [hodgeTateMaps.restrictScalarsEquiv_smulEigenspaceEquiv_symm]
    split_ifs <;> simp
  rw [hterm, Finset.sum_dite, Finset.sum_const_zero, add_zero]
  exact Finset.sum_bij (fun x _ ↦ ⟨x.val, (Finset.mem_filter.mp x.property).right⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (by simpa using h))
    (fun φ _ ↦ ⟨⟨φ.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.property⟩⟩,
      Finset.mem_attach _ _, rfl⟩)
    (fun _ _ ↦ rfl)

omit [Fintype (R →ₐ[R₀] PadicAlgCl p)] in
/-- The `ζ`-eigenspace `hodgeTateMaps.smulEigenspace u ζ w` is finite-dimensional over
`PadicAlgCl p`, assuming the Hodge–Tate spaces at embeddings with `(φ ζ : ℂ_[p]) = w` are
finite-dimensional over `PadicAlgCl p`. -/
theorem hodgeTateMaps.finite_smulEigenspace (u : ℤ) (ζ : R) (w : ℂ_[p])
    [Finite (R →ₐ[R₀] PadicAlgCl p)]
    [∀ φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w},
      Module.Finite (PadicAlgCl p)
        (hodgeTateMaps j ρ
          ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)] :
    Module.Finite (PadicAlgCl p)
      (hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w) := by
  classical
  have := Fintype.ofFinite (R →ₐ[R₀] PadicAlgCl p)
  exact Module.Finite.equiv (hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) u ζ w).symm

/-- The `PadicAlgCl p`-dimension of the `ζ`-eigenspace `hodgeTateMaps.smulEigenspace u ζ w` equals
the sum of `hodgeTateJump` over all embeddings `φ : R →ₐ[R₀] PadicAlgCl p` with
`(φ ζ : ℂ_[p]) = w`, assuming the Hodge–Tate spaces at embeddings with `(φ ζ : ℂ_[p]) = w` are
finite-dimensional over `PadicAlgCl p`. -/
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
  have (φ : {φ : R →ₐ[R₀] PadicAlgCl p // algebraMap (PadicAlgCl p) ℂ_[p] (φ ζ) = w}) :=
    Module.Free.of_divisionRing (PadicAlgCl p)
      (hodgeTateMaps j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ.val : R →+* PadicAlgCl p)) u)
  rw [(hodgeTateMaps.smulEigenspaceEquiv (R₀ := R₀) u ζ w).finrank_eq, Module.finrank_pi_fintype]
  simp only [← hodgeTateJump_def]
  exact (Finset.sum_subtype (Finset.univ.filter _) (by simp)
    (fun φ : R →ₐ[R₀] PadicAlgCl p ↦
      hodgeTateJump j ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (φ : R →+* PadicAlgCl p)) u)).symm

/-- Any set of weight-`u` Hodge–Tate maps for `ρ.restrictScalars R₀` satisfying
`f (ζ • t) = w * f t` spans over `ℂ_[p]` a space of dimension at most the sum of `hodgeTateJump`
over all embeddings `φ : R →ₐ[R₀] PadicAlgCl p` with `(φ ζ : ℂ_[p]) = w`, assuming the Hodge–Tate
spaces at embeddings with `(φ ζ : ℂ_[p]) = w` are finite-dimensional over `PadicAlgCl p`. -/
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
  have := hodgeTateMaps.finite_smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w
  have := hodgeTateMaps.finite_span_image
    (hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w)
  have hle : Submodule.span ℂ_[p] F ≤ Submodule.span ℂ_[p]
      ((Subtype.val : hodgeTateMaps j (ρ.restrictScalars R₀) γ₀ u → (T →ₛₗ[γ₀] ℂ_[p])) ''
        (hodgeTateMaps.smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w : Set _)) :=
    Submodule.span_mono fun f hf ↦ ⟨⟨f, (hF f hf).left⟩, (hF f hf).right, rfl⟩
  exact (Submodule.finrank_mono hle).trans <|
    (hodgeTateMaps.finrank_span_image_le _).trans_eq (hodgeTateMaps.finrank_smulEigenspace u ζ w)

/-- When `Set.range j ∈ 𝓝 1` and the Hodge–Tate spaces at embeddings with `(φ ζ : ℂ_[p]) = w` are
finite-dimensional over `PadicAlgCl p`, the `ℂ_[p]`-span of the full `ζ`-eigenspace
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
  have := hodgeTateMaps.finite_smulEigenspace (R₀ := R₀) (j := j) (ρ := ρ) (γ₀ := γ₀) u ζ w
  rw [hodgeTateMaps.finrank_span_image_eq hj, hodgeTateMaps.finrank_smulEigenspace]

end Split

end PadicComplex
