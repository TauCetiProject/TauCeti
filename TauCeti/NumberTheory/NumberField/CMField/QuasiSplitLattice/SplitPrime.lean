/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice
public import TauCeti.NumberTheory.HeckeRing.UnitarySimilitude.SplitPrime
public import TauCeti.NumberTheory.NumberField.CMField.QuasiSplitLattice.SplitPoints
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Module.Finite.Dual
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.NumberFieldEmbedding
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.UnitFiltration

/-!
# The unitary similitude group at a completely split prime

Let `F` be a CM field, `n ≥ 1`, and let `D` be a unitary similitude datum with lattice
`L ⊆ F^(2n)`, self-dual for the trace of the quasi-split skew-hermitian form. Let `G` be its unitary
similitude group scheme over `ℤ`, with similitude character `c` and unitary group `G⁰ = ker c`. Let
`q` be a prime which splits completely in `F`, and let `Φ` be a CM type with values in `ℚ_[q]`: a
set of embeddings `φ : F → ℚ_[q]` containing one of `φ` and `φ ∘ conj` for every `φ`. Such a set
corresponds to a set of places of `F` above `q`, one from each pair of conjugate places. If `q`
splits in an imaginary quadratic subfield `F₀` of `F` as `𝔮 𝔮'`, the places above `𝔮` are such a set
(`TauCeti.isValuedCMType_setOf_comp_eq`).

Over `ℚ_[q]` there are isomorphisms

* `G(ℚ_[q]) ≃ ∏_(φ ∈ Φ) GL_(2n)(ℚ_[q]) × ℚ_[q]ˣ`, with `c` the last coordinate,
* `G⁰(ℚ_[q]) ≃ ∏_(φ ∈ Φ) GL_(2n)(ℚ_[q])`.

This file shows that, in suitable bases, they identify the integral points with

* `G(ℤ_[q]) ≃ ∏_(φ ∈ Φ) GL_(2n)(ℤ_[q]) × ℤ_[q]ˣ`,
* `G⁰(ℤ_[q]) ≃ ∏_(φ ∈ Φ) GL_(2n)(ℤ_[q])`.

So the pairs of groups whose Hecke rings are studied in
`TauCeti.NumberTheory.HeckeRing.UnitarySimilitude.SplitPrime` are the pairs `(G(ℚ_[q]), G(ℤ_[q]))`
and `(G⁰(ℚ_[q]), G⁰(ℤ_[q]))` of the datum.

The bases are bases of the local lattices. For an embedding `φ` let `L_φ ⊆ ℚ_[q]^(2n)` be the
`ℤ_[q]`-span of the vectors `φ(x)` for `x ∈ L`. As `L` is self-dual, `L_(φ ∘ conj)` is the dual of
`L_φ` for the alternating form `xᵀ J y`; this holds for every prime `q`. As `q` splits completely,
`ℤ_[q] ⊗ L` is the product of the `L_φ`. So a similitude with multiplier in `ℤ_[q]ˣ` preserves
`L_φ` if and only if it preserves `L_(φ ∘ conj)`, and the integral points are the similitudes with
such a multiplier preserving `L_φ` for `φ ∈ Φ`. For the standard datum `L = (𝓞 F)^n ⊕ (𝔡⁻¹)^n`,
every `L_φ` is the standard lattice `ℤ_[q]^(2n)`, and no change of basis is needed.

The assumption on `q` is stated as `Algebra.IsFiniteSplit ℚ_[q] (ℚ_[q] ⊗[ℚ] F)`. It holds when `F`
has `[F : ℚ]` primes above `q`, by `NumberField.isFiniteSplit_padic_tensorProduct`.

## Main definitions

* `TauCeti.UnitarySimilitudeDatum.embeddingLattice`: the local lattice `L_φ`.
* `TauCeti.UnitarySimilitudeDatum.similitudePointsEquivSplit`,
  `TauCeti.UnitarySimilitudeDatum.isometryPointsEquivSplit`: similitudes and isometries of
  `ℚ_[q] ⊗ L` in split coordinates.
* `TauCeti.UnitarySimilitudeDatum.coordinatePointsEquivSplit`,
  `TauCeti.UnitarySimilitudeDatum.isometryCoordinatePointsEquivSplit`: the same for the
  `ℚ_[q]`-points of the group schemes `G` and `G⁰`.

## Main results

* `TauCeti.UnitarySimilitudeDatum.mem_embeddingLattice_iff`: `L_φ` is the dual of `L_(φ ∘ conj)`,
  for every prime `q`.
* `TauCeti.UnitarySimilitudeDatum.exists_smul_standard_eq_embeddingLattice`: the local lattices have
  bases.
* `TauCeti.UnitarySimilitudeDatum.map_range_similitudeMap`,
  `TauCeti.UnitarySimilitudeDatum.map_range_isometryMap`: the integral points in split coordinates.
* `TauCeti.UnitarySimilitudeDatum.coordinatePointsEquivSplit_mem_similitudeInt_iff`,
  `TauCeti.UnitarySimilitudeDatum.isometryCoordinatePointsEquivSplit_mem_unitaryInt_iff`: the same
  for the points of the group schemes.
* `TauCeti.UnitarySimilitudeDatum.embeddingLattice_standard`: the local lattices of the standard
  datum are `ℤ_[q]^(2n)`, for every prime `q`.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of non-compact unitary
  Shimura varieties*, Ann. of Math. 199 (2024), §2.1 and §5.1.
-/

public section

noncomputable section

open Algebra.TensorProduct (liftEquivRight)
open HeckeRing.UnitarySimilitude Matrix Module NumberField NumberField.IsCMField WithConv
open scoped TensorProduct

namespace TauCeti.UnitarySimilitudeDatum

variable {F : Type*} [Field F] [NumberField F] [IsCMField F] {n : ℕ} [NeZero n]
  (D : UnitarySimilitudeDatum F n) {q : ℕ} [Fact q.Prime]

/-! ### The local lattices -/

/-- The map `L → ℚ_[q]^(2n)` applying the embedding `φ` to the coordinates. -/
private def embeddingMap (φ : F →ₐ[ℚ] ℚ_[q]) : D.lattice →ₗ[ℤ] (Fin (n + n) → ℚ_[q]) :=
  ((φ.toLinearMap.compLeft (Fin (n + n))).restrictScalars ℤ).comp D.lattice.subtype

private theorem embeddingMap_apply (φ : F →ₐ[ℚ] ℚ_[q]) (x : D.lattice) (i : Fin (n + n)) :
    D.embeddingMap φ x i = φ ((x : Fin (n + n) → F) i) :=
  rfl

/-- **The local lattice at an embedding** `φ : F → ℚ_[q]` of a unitary similitude datum with lattice
`L`: the `ℤ_[q]`-lattice in `ℚ_[q]^(2n)` spanned by the vectors `φ(x)` for `x ∈ L`. For the prime
`w` of `F` given by `φ` it is the completion of `L` at `w`. -/
def embeddingLattice (φ : F →ₐ[ℚ] ℚ_[q]) :
    ProjectiveLattice ℤ_[q] ℚ_[q] (Fin (n + n) → ℚ_[q]) :=
  have hfg : (Submodule.span ℤ_[q] (Set.range (D.embeddingMap φ))).FG := by
    let b := Module.Free.chooseBasis ℤ D.lattice
    have h : Submodule.span ℤ_[q] (Set.range (D.embeddingMap φ)) =
        Submodule.span ℤ_[q] (Set.range (D.embeddingMap φ ∘ b)) := by
      rw [← LinearMap.coe_range, LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span,
        Submodule.span_span_of_tower, ← Set.range_comp]
    exact h ▸ Submodule.fg_span (Set.finite_range _)
  { toSubmodule := Submodule.span ℤ_[q] (Set.range (D.embeddingMap φ))
    fg := hfg
    projective := by
      have := Module.Finite.iff_fg.mpr hfg
      exact Module.Projective.of_free
    span_eq_top := by
      rw [Submodule.span_span_of_tower, eq_top_iff, ← (Pi.basisFun ℚ_[q] (Fin (n + n))).span_eq,
        Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have key (x : Fin (n + n) → F) (hx : x ∈ Submodule.span ℚ (D.lattice : Set _)) :
          (fun j ↦ φ (x j)) ∈ Submodule.span ℚ_[q] (Set.range (D.embeddingMap φ)) := by
        induction hx using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
        | zero => simp [← Pi.zero_def]
        | add x y _ _ hx hy =>
          convert add_mem hx hy
          simp
        | smul r x _ hx =>
          convert Submodule.smul_mem _ (r : ℚ_[q]) hx
          simp [Algebra.smul_def]
      have hi : Pi.basisFun ℚ_[q] (Fin (n + n)) i =
          fun j ↦ φ ((Pi.single i 1 : Fin (n + n) → F) j) := by
        ext j
        rw [Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      rw [hi]
      exact key _ (by rw [Submodule.IsFullLattice.span_eq_top]; trivial) }

/-- The local lattice at `φ` is spanned by the vectors `φ(x)` for `x` in the lattice. -/
theorem toSubmodule_embeddingLattice (φ : F →ₐ[ℚ] ℚ_[q]) :
    (D.embeddingLattice φ).toSubmodule = Submodule.span ℤ_[q]
      (Set.range fun (x : D.lattice) (i : Fin (n + n)) ↦ φ ((x : Fin (n + n) → F) i)) :=
  (rfl)

/-- The vector `φ(x)` of a lattice vector `x` lies in the local lattice at `φ`. -/
theorem comp_mem_embeddingLattice (φ : F →ₐ[ℚ] ℚ_[q]) {x : Fin (n + n) → F} (hx : x ∈ D.lattice) :
    (fun i ↦ φ (x i)) ∈ D.embeddingLattice φ :=
  Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩

/-- The component at `φ` of a vector of `ℚ_[q] ⊗ L = (ℚ_[q] ⊗[ℚ] F)^(2n)`. -/
private def embeddingVector (φ : F →ₐ[ℚ] ℚ_[q]) :
    ℚ_[q] ⊗[ℤ] D.lattice →ₗ[ℚ_[q]] (Fin (n + n) → ℚ_[q]) :=
  ((liftEquivRight ℚ ℚ_[q] F ℚ_[q] φ).toLinearMap.compLeft (Fin (n + n))).comp
    (D.vectorEquiv ℚ_[q]).toLinearMap

private theorem embeddingVector_apply (φ : F →ₐ[ℚ] ℚ_[q]) (x : ℚ_[q] ⊗[ℤ] D.lattice)
    (i : Fin (n + n)) :
    D.embeddingVector φ x i = liftEquivRight ℚ ℚ_[q] F ℚ_[q] φ (D.vectorEquiv ℚ_[q] x i) :=
  rfl

/-- The component at `φ` of a vector is the composite of its coordinates with evaluation at `φ`. -/
private theorem embeddingVector_eq_comp (φ : F →ₐ[ℚ] ℚ_[q]) (x : ℚ_[q] ⊗[ℤ] D.lattice) :
    D.embeddingVector φ x = liftEquivRight ℚ ℚ_[q] F ℚ_[q] φ ∘ D.vectorEquiv ℚ_[q] x :=
  funext (D.embeddingVector_apply φ x)

private theorem embeddingVector_tmul (φ : F →ₐ[ℚ] ℚ_[q]) (r : ℚ_[q]) (x : D.lattice) :
    D.embeddingVector φ (r ⊗ₜ x) = r • fun i ↦ φ ((x : Fin (n + n) → F) i) := by
  ext i
  simp [embeddingVector_apply, Algebra.TensorProduct.liftEquivRight_apply]

/-- A similitude acts on the component at `φ` of a vector through the component at `φ` of its
matrix. -/
private theorem embeddingVector_similitudePoints (φ : F →ₐ[ℚ] ℚ_[q]) (p : D.similitudePoints ℚ_[q])
    (x : ℚ_[q] ⊗[ℤ] D.lattice) :
    D.embeddingVector φ (p.val.1 x) =
      (φ.embeddingComponent (D.similitudePointsEquivUnitarySimilitudeMatrices ℚ_[q] p).val.1 :
        Matrix _ _ ℚ_[q]) *ᵥ D.embeddingVector φ x := by
  ext i
  rw [embeddingVector_apply, D.vectorEquiv_similitudePoints, AlgHom.coe_embeddingComponent,
    embeddingVector_eq_comp]
  exact RingHom.map_mulVec (liftEquivRight ℚ ℚ_[q] F ℚ_[q] φ : ℚ_[q] ⊗[ℚ] F →+* ℚ_[q]) _ _ i

/-- The inclusion `ℤ_[q] ⊗ L → ℚ_[q] ⊗ L`. -/
private abbrev integralMap : ℤ_[q] ⊗[ℤ] D.lattice →ₗ[ℤ] ℚ_[q] ⊗[ℤ] D.lattice :=
  (algebraMap ℤ_[q] ℚ_[q]).toIntAlgHom.toLinearMap.rTensor D.lattice

private theorem embeddingVector_integralMap_mem (φ : F →ₐ[ℚ] ℚ_[q])
    (t : ℤ_[q] ⊗[ℤ] D.lattice) : D.embeddingVector φ (D.integralMap t) ∈ D.embeddingLattice φ := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | tmul r x =>
    rw [LinearMap.rTensor_tmul, embeddingVector_tmul]
    have h := SMulMemClass.smul_mem r (D.comp_mem_embeddingLattice φ x.property)
    rwa [← algebraMap_smul ℚ_[q] r] at h

private theorem integralMap_smul (r : ℤ_[q]) (t : ℤ_[q] ⊗[ℤ] D.lattice) :
    D.integralMap (r • t) = algebraMap ℤ_[q] ℚ_[q] r • D.integralMap t :=
  (algebraMap ℤ_[q] ℚ_[q]).toIntAlgHom.rTensor_toLinearMap_apply_smul r t

/-- The `ℤ_[q]`-span of `𝓞 F` in the product of the fields `ℚ_[q]` acts on `ℤ_[q] ⊗ L`: this is its
action on a vector of `L`, in components. -/
private theorem exists_embeddingVector_integralMap_eq_smul (x : D.lattice)
    {e : (F →ₐ[ℚ] ℚ_[q]) → ℚ_[q]} (he : e ∈ Submodule.span ℤ_[q]
      (Set.range fun (a : 𝓞 F) (ψ : F →ₐ[ℚ] ℚ_[q]) ↦ ψ (a : F))) :
    ∃ t : ℤ_[q] ⊗[ℤ] D.lattice, ∀ ψ, D.embeddingVector ψ (D.integralMap t) =
      e ψ • fun i ↦ ψ ((x : Fin (n + n) → F) i) := by
  induction he using Submodule.span_induction with
  | mem e he =>
    obtain ⟨a, rfl⟩ := he
    refine ⟨1 ⊗ₜ (a • x), fun ψ ↦ ?_⟩
    rw [LinearMap.rTensor_tmul, embeddingVector_tmul]
    ext i
    simp [Algebra.smul_def]
  | zero => exact ⟨0, fun ψ ↦ by simp⟩
  | add e e' _ _ he he' =>
    obtain ⟨t, ht⟩ := he
    obtain ⟨t', ht'⟩ := he'
    exact ⟨t + t', fun ψ ↦ by rw [map_add, map_add, ht, ht', Pi.add_apply, add_smul]⟩
  | smul r e _ he =>
    obtain ⟨t, ht⟩ := he
    refine ⟨r • t, fun ψ ↦ ?_⟩
    rw [integralMap_smul, map_smul, ht, Pi.smul_apply, smul_smul, ← algebraMap_smul ℚ_[q] r (e ψ),
      smul_eq_mul]

/-- **The localized lattice contains its components.** Every vector of the local lattice at `φ` is
the component at `φ` of a vector of `ℤ_[q] ⊗ L` whose other components vanish. -/
private theorem exists_embeddingVector_integralMap_eq_single [DecidableEq (F →ₐ[ℚ] ℚ_[q])]
    (φ : F →ₐ[ℚ] ℚ_[q]) {y : Fin (n + n) → ℚ_[q]} (hy : y ∈ D.embeddingLattice φ) :
    ∃ t : ℤ_[q] ⊗[ℤ] D.lattice, ∀ ψ,
      D.embeddingVector ψ (D.integralMap t) = if ψ = φ then y else 0 := by
  rw [← ProjectiveLattice.mem_toSubmodule, toSubmodule_embeddingLattice] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    -- the idempotent of `φ` lies in the `ℤ_[q]`-span of `𝓞 F`
    obtain ⟨t, ht⟩ := D.exists_embeddingVector_integralMap_eq_smul x (e := Pi.single φ 1) <|
      mem_span_range_algHom_padic_iff.mpr fun ψ ↦ by
        rcases eq_or_ne ψ φ with rfl | h
        · simp
        · simp [Pi.single_eq_of_ne h]
    refine ⟨t, fun ψ ↦ (ht ψ).trans ?_⟩
    rcases eq_or_ne ψ φ with rfl | h
    · rw [Pi.single_eq_same, one_smul, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne h, zero_smul, ite_eq_right h]
  | zero => exact ⟨0, fun ψ ↦ by simp⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨t, ht⟩ := hy
    obtain ⟨t', ht'⟩ := hy'
    exact ⟨t + t', fun ψ ↦ by rw [map_add, map_add, ht, ht']; split_ifs <;> simp⟩
  | smul r y _ hy =>
    obtain ⟨t, ht⟩ := hy
    exact ⟨r • t, fun ψ ↦ by
      rw [integralMap_smul, map_smul, ht, algebraMap_smul, smul_ite, smul_zero]⟩

/-! ### The standard datum -/

/-- The vectors in a local lattice of the standard datum are integral, since an embedding into
`ℚ_[q]` maps `𝓞 F` and the inverse different to `ℤ_[q]`. -/
private theorem norm_le_one_of_mem_embeddingLattice_standard (φ : F →ₐ[ℚ] ℚ_[q])
    {y : Fin (n + n) → ℚ_[q]} (hy : y ∈ (standard F n).embeddingLattice φ) (j : Fin (n + n)) :
    ‖y j‖ ≤ 1 := by
  rw [← ProjectiveLattice.mem_toSubmodule, toSubmodule_embeddingLattice] at hy
  refine (LinearMap.proj j : (Fin (n + n) → ℚ_[q]) →ₗ[ℤ_[q]] ℚ_[q]).norm_apply_le_of_mem_span
    PadicInt.norm_algebraMap_le_one zero_le_one ?_ hy
  rintro _ ⟨x, rfl⟩
  obtain ⟨h₁, h₂⟩ := mem_lattice_standard_iff.mp x.property
  rw [LinearMap.proj_apply]
  dsimp only
  induction j using Fin.addCases with
  | left i =>
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).mp (h₁ i)
    rw [← ha]
    exact (φ : F →+* ℚ_[q]).norm_apply_ringOfIntegers_le_one a
  | right i =>
    rw [Fin.natAdd_eq_addNat]
    exact (φ : F →+* ℚ_[q]).norm_apply_le_one_of_mem_inv_differentIdeal (h₂ i)

/-- The standard basis vectors lie in the local lattices of the standard datum. -/
private theorem single_mem_embeddingLattice_standard (φ : F →ₐ[ℚ] ℚ_[q]) (j : Fin (n + n)) :
    Pi.single j 1 ∈ (standard F n).embeddingLattice φ := by
  have hmem : (Pi.single j 1 : Fin (n + n) → F) ∈ (standard F n).lattice := by
    refine mem_lattice_standard_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> rw [Pi.single_apply] <;>
      split_ifs
    exacts [FractionalIdeal.one_mem_one _, FractionalIdeal.zero_mem _,
      FractionalIdeal.one_mem_inv_coeIdeal differentIdeal_ne_bot, FractionalIdeal.zero_mem _]
  convert (standard F n).comp_mem_embeddingLattice φ hmem using 1
  ext i
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- **The local lattices of the standard datum are standard.** For the lattice
`(𝓞 F)^n ⊕ (𝔡⁻¹)^n`, with `𝔡⁻¹` the inverse different, the local lattice at every embedding
`F → ℚ_[q]` is `ℤ_[q]^(2n)`, for every prime `q`. So `h = 1` is allowed in
`TauCeti.UnitarySimilitudeDatum.map_range_similitudeMap`. -/
@[simp]
theorem embeddingLattice_standard (φ : F →ₐ[ℚ] ℚ_[q]) :
    (standard F n).embeddingLattice φ =
      ProjectiveLattice.standard ℤ_[q] ℚ_[q] (Fin (n + n)) := by
  refine ProjectiveLattice.ext fun y ↦ ⟨fun hy ↦ ProjectiveLattice.mem_standard.mpr fun j ↦
    PadicInt.isInteger_iff_norm_le_one.mpr
      (norm_le_one_of_mem_embeddingLattice_standard φ hy j), fun hy ↦ ?_⟩
  rw [← ProjectiveLattice.mem_toSubmodule, ProjectiveLattice.toSubmodule_standard_eq_span] at hy
  refine Submodule.span_le.mpr ?_ hy
  rintro _ ⟨j, rfl⟩
  exact single_mem_embeddingLattice_standard φ j

/-! ### Duality of the local lattices -/

omit [NeZero n] in
/-- The form `xᵀ J y` at the images of `x` under `φ ∘ conj` and of `y` under `φ` is the image under
`φ` of the skew-hermitian form `conj(x)ᵀ J y`. -/
private theorem conjEmbedding_comp_dotProduct (φ : F →ₐ[ℚ] ℚ_[q]) (x y : Fin (n + n) → F) :
    (fun i ↦ φ.conjEmbedding (x i)) ⬝ᵥ JAntidiag n ℚ_[q] *ᵥ (fun i ↦ φ (y i)) =
      φ ((complexConj F ∘ x) ⬝ᵥ JAntidiag n F *ᵥ y) := by
  have hJ : (φ : F →+* ℚ_[q]) ∘ (JAntidiag n F *ᵥ y) = JAntidiag n ℚ_[q] *ᵥ fun i ↦ φ (y i) := by
    ext i
    rw [Function.comp_apply, RingHom.map_mulVec, JAntidiag_map]
    simp only [Function.comp_def, AlgHom.coe_toRingHom]
  have h := (φ : F →+* ℚ_[q]).map_dotProduct (complexConj F ∘ x) (JAntidiag n F *ᵥ y)
  rw [hJ, AlgHom.coe_toRingHom] at h
  rw [h]
  simp only [Function.comp_def, AlgHom.conjEmbedding_apply]

/-- The local lattices at `φ ∘ conj` and at `φ` pair to `ℤ_[q]`. -/
private theorem norm_dotProduct_le_one {φ : F →ₐ[ℚ] ℚ_[q]} {x y : Fin (n + n) → ℚ_[q]}
    (hx : x ∈ D.embeddingLattice φ.conjEmbedding) (hy : y ∈ D.embeddingLattice φ) :
    ‖x ⬝ᵥ JAntidiag n ℚ_[q] *ᵥ y‖ ≤ 1 := by
  rw [← ProjectiveLattice.mem_toSubmodule, toSubmodule_embeddingLattice] at hx hy
  let B := (toBilin' (JAntidiag n ℚ_[q])).restrictScalars₁₂ ℤ_[q] ℤ_[q]
  have hB (x y) : B x y = x ⬝ᵥ JAntidiag n ℚ_[q] *ᵥ y := toBilin'_apply' _ x y
  rw [← hB]
  refine (B x).norm_apply_le_of_mem_span PadicInt.norm_algebraMap_le_one zero_le_one ?_ hy
  rintro _ ⟨y, rfl⟩
  refine (B.flip _).norm_apply_le_of_mem_span PadicInt.norm_algebraMap_le_one zero_le_one ?_ hx
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.flip_apply, hB, conjEmbedding_comp_dotProduct]
  exact (φ : F →+* ℚ_[q]).norm_apply_le_one_of_mem_inv_differentIdeal <|
    D.mem_lattice_iff_forall_mem_inv_differentIdeal.mp y.property x x.property

/-- Every vector over `ℚ_[q]` is the image under `φ` of a vector over `F`, up to the local lattice
at `φ`. -/
private theorem exists_sub_mem_embeddingLattice (φ : F →ₐ[ℚ] ℚ_[q]) (y : Fin (n + n) → ℚ_[q]) :
    ∃ z : Fin (n + n) → F, (y - fun i ↦ φ (z i)) ∈ D.embeddingLattice φ := by
  have hy : y ∈ Submodule.span ℚ_[q] (D.embeddingLattice φ : Set (Fin (n + n) → ℚ_[q])) := by
    rw [ProjectiveLattice.span_coe_eq_top]
    exact Submodule.mem_top
  rw [← ProjectiveLattice.coe_toSubmodule, toSubmodule_embeddingLattice,
    Submodule.span_span_of_tower] at hy
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  -- approximate the coefficients by rational numbers
  choose r hr using fun x ↦ Padic.rat_dense q (c x) one_pos
  refine ⟨∑ x ∈ c.support, r x • (x : Fin (n + n) → F), ?_⟩
  have h : (c.sum fun x a ↦ a • fun i ↦ φ ((x : Fin (n + n) → F) i)) -
      (fun i ↦ φ ((∑ x ∈ c.support, r x • (x : Fin (n + n) → F)) i)) =
        ∑ x ∈ c.support, Padic.lift (c x - (r x : ℚ_[q])) (hr x).le •
          fun i ↦ φ ((x : Fin (n + n) → F) i) := by
    ext i
    simp [Finsupp.sum, Finset.sum_apply, Algebra.smul_def, PadicInt.algebraMap_apply, sub_mul]
  rw [h]
  exact sum_mem fun x _ ↦ SMulMemClass.smul_mem _ (D.comp_mem_embeddingLattice φ x.property)

/-- A vector `z` over `F` whose image under `φ` pairs to `ℤ_[q]` with the local lattice at
`φ ∘ conj` has its image in the local lattice at `φ`: a multiple `a z`, with `a ∈ 𝓞 F` and `φ(a)` a
unit, lies in the lattice, because the lattice is its own dual. -/
private theorem comp_mem_embeddingLattice_of_forall {φ : F →ₐ[ℚ] ℚ_[q]} {z : Fin (n + n) → F}
    (h : ∀ x ∈ D.lattice, ‖φ ((complexConj F ∘ x) ⬝ᵥ JAntidiag n F *ᵥ z)‖ ≤ 1) :
    (fun i ↦ φ (z i)) ∈ D.embeddingLattice φ := by
  let b := Module.Free.chooseBasis ℤ D.lattice
  obtain ⟨a, ha, hab⟩ := (φ : F →+* ℚ_[q]).exists_norm_apply_eq_one_and_forall_coe_eq_mul
    fun i ↦ h (b i) (b i).property
  rw [AlgHom.coe_toRingHom] at ha
  have haz : (a : F) • z ∈ D.lattice := by
    -- `x ↦ conj(x)ᵀ J (a z)` is additive, and its values at the basis `b` are integers
    let g : D.lattice →ₗ[ℤ] F :=
      (((toBilin' (JAntidiag n F)).flip ((a : F) • z)).restrictScalars ℤ ∘ₗ
        ((complexConj F).toLinearMap.restrictScalars ℤ).compLeft (Fin (n + n))) ∘ₗ D.lattice.subtype
    have hg (x : D.lattice) : g x = (complexConj F ∘ x) ⬝ᵥ JAntidiag n F *ᵥ ((a : F) • z) :=
      toBilin'_apply' (JAntidiag n F) (complexConj F ∘ x) ((a : F) • z)
    let I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := (differentIdeal ℤ (𝓞 F))⁻¹
    have H : ⊤ ≤ ((I : Submodule (𝓞 F) F).restrictScalars ℤ).comap g := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := hab i
      rw [SetLike.mem_coe, Submodule.mem_comap, hg, mulVec_smul, dotProduct_smul, smul_eq_mul, ← hc,
        RingOfIntegers.coe_eq_algebraMap, ← mul_one (algebraMap (𝓞 F) F c), ← Algebra.smul_def]
      exact Submodule.smul_mem _ c (FractionalIdeal.one_mem_inv_coeIdeal differentIdeal_ne_bot)
    refine D.mem_lattice_iff_forall_mem_inv_differentIdeal.mpr fun x hx ↦ ?_
    rw [← hg ⟨x, hx⟩]
    exact H Submodule.mem_top
  have hφ := D.comp_mem_embeddingLattice φ haz
  have hu : IsUnit (Padic.lift (φ a) ha.le) := PadicInt.isUnit_iff.mpr <| by
    rwa [PadicInt.norm_def, PadicInt.coe_lift]
  have hsmul : (fun i ↦ φ (((a : F) • z) i)) = Padic.lift (φ a) ha.le • fun i ↦ φ (z i) := by
    ext i
    simp [Algebra.smul_def, PadicInt.algebraMap_apply]
  rw [hsmul] at hφ
  exact (Submodule.smul_mem_iff_of_isUnit (D.embeddingLattice φ).toSubmodule hu).mp hφ

/-- **The local lattices at conjugate embeddings are dual to each other**: for every prime `q`, a
vector `y` lies in the local lattice at `φ` exactly when `xᵀ J y` is a `q`-adic integer for every
`x` in the local lattice at `φ ∘ conj`. -/
theorem mem_embeddingLattice_iff {φ : F →ₐ[ℚ] ℚ_[q]} {y : Fin (n + n) → ℚ_[q]} :
    y ∈ D.embeddingLattice φ ↔
      ∀ x ∈ D.embeddingLattice φ.conjEmbedding, ‖x ⬝ᵥ JAntidiag n ℚ_[q] *ᵥ y‖ ≤ 1 := by
  refine ⟨fun hy x hx ↦ D.norm_dotProduct_le_one hx hy, fun h ↦ ?_⟩
  obtain ⟨z, hz⟩ := D.exists_sub_mem_embeddingLattice φ y
  rw [← sub_add_cancel y fun i ↦ φ (z i)]
  refine add_mem hz (D.comp_mem_embeddingLattice_of_forall fun x hx ↦ ?_)
  have hx' := D.comp_mem_embeddingLattice φ.conjEmbedding hx
  rw [← conjEmbedding_comp_dotProduct, ← sub_sub_cancel y fun i ↦ φ (z i), mulVec_sub,
    dotProduct_sub]
  exact (IsUltrametricDist.norm_sub_le_max _ _).trans
    (max_le (h _ hx') (D.norm_dotProduct_le_one hx' hz))

/-- If a similitude has unit multiplier and its component at `φ ∘ conj` preserves the local lattice
there, then its component at `φ` preserves the local lattice at `φ`. -/
private theorem smul_embeddingLattice_eq_of_conjEmbedding {φ : F →ₐ[ℚ] ℚ_[q]}
    {p : quasiSplitUnitarySimilitudeMatrices F n ℚ_[q]} (hc : ‖(p.val.2 : ℚ_[q])‖ = 1)
    (h : φ.conjEmbedding.embeddingComponent p.val.1 •
      D.embeddingLattice φ.conjEmbedding =
        D.embeddingLattice φ.conjEmbedding) :
    φ.embeddingComponent p.val.1 • D.embeddingLattice φ = D.embeddingLattice φ := by
  set ψ := φ.conjEmbedding
  refine ProjectiveLattice.GL_smul_eq_self_iff.mpr fun y ↦ ?_
  rw [mem_embeddingLattice_iff, mem_embeddingLattice_iff]
  have hform (x : Fin (n + n) → ℚ_[q]) :
      ‖((ψ.embeddingComponent p.val.1 : Matrix _ _ ℚ_[q]) *ᵥ x) ⬝ᵥ
        JAntidiag n ℚ_[q] *ᵥ ((φ.embeddingComponent p.val.1 : Matrix _ _ ℚ_[q]) *ᵥ y)‖ =
          ‖x ⬝ᵥ JAntidiag n ℚ_[q] *ᵥ y‖ := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      φ.transpose_embeddingComponent_conjEmbedding_mul_mul p, smul_mulVec,
      dotProduct_smul, smul_eq_mul, norm_mul, hc, one_mul]
  constructor
  · intro hy x hx
    rw [← hform]
    exact hy _ ((ProjectiveLattice.GL_smul_eq_self_iff.mp h x).mpr hx)
  · intro hy x hx
    have hx' : x = (ψ.embeddingComponent p.val.1 : Matrix _ _ ℚ_[q]) *ᵥ
        (((ψ.embeddingComponent p.val.1)⁻¹ : GL (Fin (n + n)) ℚ_[q]).val *ᵥ x) := by
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    rw [hx', hform]
    exact hy _ ((ProjectiveLattice.GL_smul_eq_self_iff.mp h _).mp (hx' ▸ hx))

/-! ### The local lattices at a completely split prime -/

section Split

variable [Algebra.IsFiniteSplit ℚ_[q] (ℚ_[q] ⊗[ℚ] F)]

/-- Vectors of `ℚ_[q] ⊗ L` have arbitrary components, and are determined by them. -/
private theorem embeddingVector_bijective : Function.Bijective fun (x : ℚ_[q] ⊗[ℤ] D.lattice)
    (φ : F →ₐ[ℚ] ℚ_[q]) ↦ D.embeddingVector φ x := by
  let e := Algebra.IsFiniteSplit.tensorProductEquivPi ℚ ℚ_[q] F
  have he (φ : F →ₐ[ℚ] ℚ_[q]) (x : ℚ_[q] ⊗[ℤ] D.lattice) (i : Fin (n + n)) :
      D.embeddingVector φ x i = e (D.vectorEquiv ℚ_[q] x i) φ :=
    (D.embeddingVector_apply φ x i).trans
      (Algebra.IsFiniteSplit.tensorProductEquivPi_apply _ φ).symm
  constructor
  · intro x y hxy
    refine (D.vectorEquiv ℚ_[q]).injective (funext fun i ↦ e.injective (funext fun φ ↦ ?_))
    rw [← he, ← he]
    exact congrFun (congrFun hxy φ) i
  · intro y
    refine ⟨(D.vectorEquiv ℚ_[q]).symm fun i ↦ e.symm fun φ ↦ y φ i, funext₂ fun φ i ↦ ?_⟩
    dsimp only
    rw [he, LinearEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- **The localized lattice is the product of its components**: a vector of `ℚ_[q] ⊗ L` lies in
`ℤ_[q] ⊗ L` exactly when its component at every `φ` lies in the local lattice at `φ`. -/
private theorem mem_range_integralMap_iff {x : ℚ_[q] ⊗[ℤ] D.lattice} :
    x ∈ LinearMap.range D.integralMap ↔ ∀ φ, D.embeddingVector φ x ∈ D.embeddingLattice φ := by
  classical
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨t, rfl⟩ φ
    exact D.embeddingVector_integralMap_mem φ t
  · have := Fintype.ofFinite (F →ₐ[ℚ] ℚ_[q])
    choose t ht using fun φ ↦ D.exists_embeddingVector_integralMap_eq_single φ (h φ)
    refine ⟨∑ φ, t φ, D.embeddingVector_bijective.injective (funext fun ψ ↦ ?_)⟩
    rw [map_sum, map_sum, Finset.sum_congr rfl fun φ _ ↦ ht φ ψ]
    simp

/-! ### Integral points -/

/-- A similitude preserves `ℤ_[q] ⊗ L` exactly when its components preserve the local lattices. -/
private theorem forall_mem_range_integralMap_iff (p : D.similitudePoints ℚ_[q]) :
    (∀ x, p.val.1 x ∈ LinearMap.range D.integralMap ↔ x ∈ LinearMap.range D.integralMap) ↔
      ∀ φ : F →ₐ[ℚ] ℚ_[q], φ.embeddingComponent
        (D.similitudePointsEquivUnitarySimilitudeMatrices ℚ_[q] p).val.1 •
          D.embeddingLattice φ = D.embeddingLattice φ := by
  classical
  simp only [mem_range_integralMap_iff, embeddingVector_similitudePoints,
    ProjectiveLattice.GL_smul_eq_self_iff]
  refine ⟨fun h φ y ↦ ?_, fun h x ↦ forall_congr' fun φ ↦ h φ _⟩
  obtain ⟨z, hz⟩ := D.embeddingVector_bijective.surjective fun ψ ↦ if ψ = φ then y else 0
  have hz' := congrFun hz
  dsimp only at hz'
  have hz := h z
  simp only [hz'] at hz
  constructor
  · intro hy
    have h1 := hz.mp (fun ψ ↦ by
      split_ifs with hψ
      · exact hψ ▸ hy
      · rw [mulVec_zero]
        exact zero_mem _) φ
    rwa [ite_eq_left rfl] at h1
  · intro hy
    have h1 := hz.mpr (fun ψ ↦ by
      split_ifs with hψ
      · exact hψ ▸ hy
      · exact zero_mem _) φ
    rwa [ite_eq_left rfl] at h1

/-! ### Points in split coordinates -/

variable {Φ : Set (F →ₐ[ℚ] ℚ_[q])}

/-- **The `ℚ_[q]`-points of the unitary similitude group in split coordinates.** Let `q` be a prime
which splits completely in `F`, let `Φ` be a CM type with values in `ℚ_[q]`, and let
`h φ ∈ GL_(2n)(ℚ_[q])` for `φ ∈ Φ`. This is the isomorphism from `G(ℚ_[q])` to
`∏_(φ ∈ Φ) GL_(2n)(ℚ_[q]) × ℚ_[q]ˣ` sending a similitude with matrix `g` and multiplier `c` to
`((h φ)⁻¹ g_φ (h φ))_φ` and `c`. If the columns of `h φ` are a basis of the local lattice at `φ`,
for every `φ ∈ Φ`, then it identifies `G(ℤ_[q])` with the product of the groups of integral points
(`TauCeti.UnitarySimilitudeDatum.similitudePointsEquivSplit_mem_similitudeInt_iff`). -/
def similitudePointsEquivSplit (hΦ : IsValuedCMType Φ) (h : Φ → GL (Fin (n + n)) ℚ_[q]) :
    D.similitudePoints ℚ_[q] ≃* Similitude Φ (n + n) q :=
  (D.similitudePointsEquivUnitarySimilitudeMatrices ℚ_[q]).trans <|
    (quasiSplitUnitarySimilitudeMatricesEquivPi n hΦ).trans <|
      MulAut.conj ((h, 1)⁻¹ : Similitude Φ (n + n) q)

/-- The coordinate at `φ` of a similitude is the component of its matrix at `φ` in the basis
`h φ`. -/
@[simp]
theorem similitudePointsEquivSplit_fst (hΦ : IsValuedCMType Φ) (h : Φ → GL (Fin (n + n)) ℚ_[q])
    (p : D.similitudePoints ℚ_[q]) (φ : Φ) :
    (D.similitudePointsEquivSplit hΦ h p).1 φ = (h φ)⁻¹ * φ.val.embeddingComponent
      (D.similitudePointsEquivUnitarySimilitudeMatrices ℚ_[q] p).val.1 * h φ := by
  simp [similitudePointsEquivSplit]

/-- **The last split coordinate is the similitude character.** -/
@[simp]
theorem similitudePointsEquivSplit_snd (hΦ : IsValuedCMType Φ) (h : Φ → GL (Fin (n + n)) ℚ_[q])
    (p : D.similitudePoints ℚ_[q]) : (D.similitudePointsEquivSplit hΦ h p).2 = p.val.2 := by
  simp [similitudePointsEquivSplit]

/-- **Scalar similitudes in split coordinates**: the similitude `x ↦ r x` has all its matrices equal
to the scalar matrix `r`, and multiplier `r²`. -/
@[simp]
theorem similitudePointsEquivSplit_scalarSimilitude (hΦ : IsValuedCMType Φ)
    (h : Φ → GL (Fin (n + n)) ℚ_[q]) (r : ℚ_[q]ˣ) :
    D.similitudePointsEquivSplit hΦ h (D.scalarSimilitude r) =
      (fun _ ↦ GeneralLinearGroup.scalar _ r, r ^ 2) := by
  refine Prod.ext (funext fun φ ↦ ?_) (by simp)
  have hcomm : GeneralLinearGroup.scalar (Fin (n + n)) r * h φ =
      h φ * GeneralLinearGroup.scalar _ r :=
    Units.ext (scalar_commute (r : ℚ_[q]) (fun _ ↦ .all _ _) _).eq
  rw [similitudePointsEquivSplit_fst,
    similitudePointsEquivUnitarySimilitudeMatrices_scalarSimilitude,
    AlgHom.embeddingComponent_scalar, mul_assoc, hcomm, inv_mul_cancel_left]

omit [Algebra.IsFiniteSplit ℚ_[q] (ℚ_[q] ⊗[ℚ] F)] in
/-- **The local lattices have bases**: there are `h φ ∈ GL_(2n)(ℚ_[q])` carrying the standard
lattice `ℤ_[q]^(2n)` to the local lattice at `φ`. -/
theorem exists_smul_standard_eq_embeddingLattice (Φ : Set (F →ₐ[ℚ] ℚ_[q])) :
    ∃ h : Φ → GL (Fin (n + n)) ℚ_[q], ∀ φ,
      h φ • ProjectiveLattice.standard ℤ_[q] ℚ_[q] (Fin (n + n)) = D.embeddingLattice φ.val :=
  ⟨_, fun φ ↦ (ProjectiveLattice.exists_GL_smul_standard_eq (nonZeroDivisors ℤ_[q])
    (D.embeddingLattice φ.val)).choose_spec⟩

/-- **The `ℤ_[q]`-points in split coordinates.** Let `q` split completely in `F` and let `Φ` be a CM
type with values in `ℚ_[q]`. If `h φ` carries `ℤ_[q]^(2n)` to the local lattice at `φ` for every
`φ ∈ Φ`, then a similitude lies in `G(ℤ_[q])` exactly when its split coordinates lie in
`∏_(φ ∈ Φ) GL_(2n)(ℤ_[q]) × ℤ_[q]ˣ`. -/
theorem similitudePointsEquivSplit_mem_similitudeInt_iff (hΦ : IsValuedCMType Φ)
    {h : Φ → GL (Fin (n + n)) ℚ_[q]}
    (hh : ∀ φ, h φ • ProjectiveLattice.standard ℤ_[q] ℚ_[q] (Fin (n + n)) =
      D.embeddingLattice φ.val) {p : D.similitudePoints ℚ_[q]} :
    D.similitudePointsEquivSplit hΦ h p ∈ similitudeInt Φ (n + n) q ↔
      p ∈ (D.similitudeMap (algebraMap ℤ_[q] ℚ_[q])).range := by
  have hunits (c : ℚ_[q]ˣ) :
      c ∈ (Units.map (algebraMap ℤ_[q] ℚ_[q] : ℤ_[q] →* ℚ_[q])).range ↔ ‖(c : ℚ_[q])‖ = 1 := by
    rw [MonoidHom.range_eq_map, ← unitsPrincipal_zero,
      ← Padic.mem_unitFiltration_zero_iff_norm_eq_one, ← map_unitsPrincipal_eq_unitFiltration,
      RingHom.toMonoidHom_eq_coe]
  rw [mem_similitudeInt_iff, D.mem_range_similitudeMap_iff (FaithfulSMul.algebraMap_injective _ _),
    D.forall_mem_range_integralMap_iff, D.similitudeMultiplier_apply, hunits,
    similitudePointsEquivSplit_snd, and_comm]
  refine and_congr_right fun hc ↦ ?_
  simp only [similitudePointsEquivSplit_fst, GLPadicInt.mem_iff_exists_map,
    ← PadicInt.algebraMap_eq_coe_ringHom, ← MonoidHom.mem_range,
    ← ProjectiveLattice.smul_smul_standard_eq_iff, hh]
  refine ⟨fun H φ ↦ ?_, fun H φ ↦ H φ⟩
  by_cases hφ : φ ∈ Φ
  · exact H ⟨φ, hφ⟩
  · refine D.smul_embeddingLattice_eq_of_conjEmbedding ?_ (H ⟨_, hΦ.conjEmbedding_mem_iff.mpr hφ⟩)
    rwa [coe_similitudePointsEquivUnitarySimilitudeMatrices_snd]

/-- **The pair `(G(ℚ_[q]), G(ℤ_[q]))` at a completely split prime**: in the coordinates given by
bases of the local lattices, the image of `G(ℤ_[q])` is the subgroup
`∏_(φ ∈ Φ) GL_(2n)(ℤ_[q]) × ℤ_[q]ˣ`. -/
theorem map_range_similitudeMap (hΦ : IsValuedCMType Φ) {h : Φ → GL (Fin (n + n)) ℚ_[q]}
    (hh : ∀ φ, h φ • ProjectiveLattice.standard ℤ_[q] ℚ_[q] (Fin (n + n)) =
      D.embeddingLattice φ.val) :
    (D.similitudeMap (algebraMap ℤ_[q] ℚ_[q])).range.map
        (D.similitudePointsEquivSplit hΦ h : D.similitudePoints ℚ_[q] →* Similitude Φ (n + n) q) =
      similitudeInt Φ (n + n) q :=
  Subgroup.map_equiv_eq_of_forall_mem_iff _ fun _ ↦
    D.similitudePointsEquivSplit_mem_similitudeInt_iff hΦ hh

/-! ### Isometries in split coordinates -/

/-- **The `ℚ_[q]`-points of the unitary group in split coordinates**: the isomorphism from
`G⁰(ℚ_[q])` to `∏_(φ ∈ Φ) GL_(2n)(ℚ_[q])` sending an isometry with matrix `g` to
`((h φ)⁻¹ g_φ (h φ))_φ`. -/
def isometryPointsEquivSplit (hΦ : IsValuedCMType Φ) (h : Φ → GL (Fin (n + n)) ℚ_[q]) :
    D.isometryPoints ℚ_[q] ≃* Unitary Φ (n + n) q :=
  (D.isometryPointsEquivUnitaryMatrices ℚ_[q]).trans <|
    (quasiSplitUnitaryMatricesEquivPi n hΦ).trans <| MulAut.conj (h⁻¹ : Unitary Φ (n + n) q)

/-- The coordinate at `φ` of an isometry is the component of its matrix at `φ` in the basis
`h φ`. -/
@[simp]
theorem isometryPointsEquivSplit_apply (hΦ : IsValuedCMType Φ) (h : Φ → GL (Fin (n + n)) ℚ_[q])
    (g : D.isometryPoints ℚ_[q]) (φ : Φ) :
    D.isometryPointsEquivSplit hΦ h g φ = (h φ)⁻¹ * φ.val.embeddingComponent
      (D.isometryPointsEquivUnitaryMatrices ℚ_[q] g).val * h φ := by
  simp [isometryPointsEquivSplit]

/-- The inclusion of the isometries in the similitudes is `g ↦ (g, 1)` in split coordinates. -/
@[simp]
theorem similitudePointsEquivSplit_isometryPointsEquivKer (hΦ : IsValuedCMType Φ)
    (h : Φ → GL (Fin (n + n)) ℚ_[q]) (g : D.isometryPoints ℚ_[q]) :
    D.similitudePointsEquivSplit hΦ h (D.isometryPointsEquivKer ℚ_[q] g) =
      (D.isometryPointsEquivSplit hΦ h g, 1) := by
  refine Prod.ext (funext fun φ ↦ ?_) (by simp)
  dsimp only
  rw [similitudePointsEquivSplit_fst, isometryPointsEquivSplit_apply,
    coe_similitudePointsEquivUnitarySimilitudeMatrices_isometryPointsEquivKer]

/-- **The `ℤ_[q]`-points of the unitary group in split coordinates.** Under the hypotheses of
`TauCeti.UnitarySimilitudeDatum.similitudePointsEquivSplit_mem_similitudeInt_iff`, an isometry lies
in `G⁰(ℤ_[q])` exactly when its split coordinates lie in `∏_(φ ∈ Φ) GL_(2n)(ℤ_[q])`. -/
theorem isometryPointsEquivSplit_mem_unitaryInt_iff (hΦ : IsValuedCMType Φ)
    {h : Φ → GL (Fin (n + n)) ℚ_[q]}
    (hh : ∀ φ, h φ • ProjectiveLattice.standard ℤ_[q] ℚ_[q] (Fin (n + n)) =
      D.embeddingLattice φ.val) {g : D.isometryPoints ℚ_[q]} :
    D.isometryPointsEquivSplit hΦ h g ∈ unitaryInt Φ (n + n) q ↔
      g ∈ (D.isometryMap (algebraMap ℤ_[q] ℚ_[q])).range := by
  have H := D.similitudePointsEquivSplit_mem_similitudeInt_iff hΦ hh
    (p := D.isometryPointsEquivKer ℚ_[q] g)
  rw [similitudePointsEquivSplit_isometryPointsEquivKer, Subgroup.mem_prod,
    and_iff_left (one_mem _), D.mem_range_similitudeMap_iff (FaithfulSMul.algebraMap_injective _ _),
    D.similitudeMultiplier_apply, D.coe_isometryPointsEquivKer, and_iff_right (one_mem _)] at H
  exact H.trans (D.mem_range_isometryMap_iff (FaithfulSMul.algebraMap_injective _ _)).symm

/-- **The pair `(G⁰(ℚ_[q]), G⁰(ℤ_[q]))` at a completely split prime**: in the coordinates given by
bases of the local lattices, the image of `G⁰(ℤ_[q])` is the subgroup
`∏_(φ ∈ Φ) GL_(2n)(ℤ_[q])`. -/
theorem map_range_isometryMap (hΦ : IsValuedCMType Φ) {h : Φ → GL (Fin (n + n)) ℚ_[q]}
    (hh : ∀ φ, h φ • ProjectiveLattice.standard ℤ_[q] ℚ_[q] (Fin (n + n)) =
      D.embeddingLattice φ.val) :
    (D.isometryMap (algebraMap ℤ_[q] ℚ_[q])).range.map
        (D.isometryPointsEquivSplit hΦ h : D.isometryPoints ℚ_[q] →* Unitary Φ (n + n) q) =
      unitaryInt Φ (n + n) q :=
  Subgroup.map_equiv_eq_of_forall_mem_iff _ fun _ ↦
    D.isometryPointsEquivSplit_mem_unitaryInt_iff hΦ hh

/-! ### Points of the group schemes -/

section Coordinate

variable {m : ℕ} (b : Basis (Fin m) ℤ D.lattice)

/-- **`G(ℚ_[q]) = ∏_(φ ∈ Φ) GL_(2n)(ℚ_[q]) × ℚ_[q]ˣ`** for the unitary similitude group scheme `G`
over `ℤ` of a unitary similitude datum, at a prime `q` which splits completely in `F`. -/
def coordinatePointsEquivSplit (hΦ : IsValuedCMType Φ) (h : Φ → GL (Fin (n + n)) ℚ_[q]) :
    HopfAlgebra.points (R := ℤ) (H := D.coordinate b) (CommAlgCat.of ℤ ℚ_[q]) ≃*
      Similitude Φ (n + n) q :=
  (D.coordinatePoints b ℚ_[q]).trans (D.similitudePointsEquivSplit hΦ h)

/-- The split coordinates of a point of the group scheme are those of its similitude. -/
@[simp]
theorem coordinatePointsEquivSplit_apply (hΦ : IsValuedCMType Φ)
    (h : Φ → GL (Fin (n + n)) ℚ_[q])
    (f : HopfAlgebra.points (R := ℤ) (H := D.coordinate b) (CommAlgCat.of ℤ ℚ_[q])) :
    D.coordinatePointsEquivSplit b hΦ h f =
      D.similitudePointsEquivSplit hΦ h (D.coordinatePoints b ℚ_[q] f) :=
  (rfl)

/-- **`G(ℤ_[q]) = ∏_(φ ∈ Φ) GL_(2n)(ℤ_[q]) × ℤ_[q]ˣ`** for the unitary similitude group scheme `G`
over `ℤ`: in bases of the local lattices, the `ℚ_[q]`-points of `G` which come from `ℤ_[q]`-points
are those with integral split coordinates. -/
theorem coordinatePointsEquivSplit_mem_similitudeInt_iff (hΦ : IsValuedCMType Φ)
    {h : Φ → GL (Fin (n + n)) ℚ_[q]}
    (hh : ∀ φ, h φ • ProjectiveLattice.standard ℤ_[q] ℚ_[q] (Fin (n + n)) =
      D.embeddingLattice φ.val)
    {f : HopfAlgebra.points (R := ℤ) (H := D.coordinate b) (CommAlgCat.of ℤ ℚ_[q])} :
    D.coordinatePointsEquivSplit b hΦ h f ∈ similitudeInt Φ (n + n) q ↔
      ∃ f₀ : HopfAlgebra.points (R := ℤ) (H := D.coordinate b) (CommAlgCat.of ℤ ℤ_[q]),
        AlgHom.mapValue (H := D.coordinate b) (algebraMap ℤ_[q] ℚ_[q]).toIntAlgHom f₀ = f := by
  rw [coordinatePointsEquivSplit_apply, D.similitudePointsEquivSplit_mem_similitudeInt_iff hΦ hh,
    MonoidHom.mem_range]
  refine (D.coordinatePoints b ℤ_[q]).surjective.exists.trans (exists_congr fun f₀ ↦ ?_)
  rw [← D.coordinatePoints_mapValue, EmbeddingLike.apply_eq_iff_eq]

/-- **`G⁰(ℚ_[q]) = ∏_(φ ∈ Φ) GL_(2n)(ℚ_[q])`** for the kernel `G⁰` of the similitude character. -/
def isometryCoordinatePointsEquivSplit (hΦ : IsValuedCMType Φ)
    (h : Φ → GL (Fin (n + n)) ℚ_[q]) :
    HopfAlgebra.points (R := ℤ) (H := D.isometryCoordinate b) (CommAlgCat.of ℤ ℚ_[q]) ≃*
      Unitary Φ (n + n) q :=
  (D.isometryCoordinatePoints b ℚ_[q]).trans (D.isometryPointsEquivSplit hΦ h)

/-- The split coordinates of a point of the kernel of the similitude character are those of its
isometry. -/
@[simp]
theorem isometryCoordinatePointsEquivSplit_apply (hΦ : IsValuedCMType Φ)
    (h : Φ → GL (Fin (n + n)) ℚ_[q])
    (f : HopfAlgebra.points (R := ℤ) (H := D.isometryCoordinate b) (CommAlgCat.of ℤ ℚ_[q])) :
    D.isometryCoordinatePointsEquivSplit b hΦ h f =
      D.isometryPointsEquivSplit hΦ h (D.isometryCoordinatePoints b ℚ_[q] f) :=
  (rfl)

/-- **`G⁰(ℤ_[q]) = ∏_(φ ∈ Φ) GL_(2n)(ℤ_[q])`** for the kernel `G⁰` of the similitude character: in
bases of the local lattices, the `ℚ_[q]`-points of `G⁰` which come from `ℤ_[q]`-points are those
with integral split coordinates. -/
theorem isometryCoordinatePointsEquivSplit_mem_unitaryInt_iff (hΦ : IsValuedCMType Φ)
    {h : Φ → GL (Fin (n + n)) ℚ_[q]}
    (hh : ∀ φ, h φ • ProjectiveLattice.standard ℤ_[q] ℚ_[q] (Fin (n + n)) =
      D.embeddingLattice φ.val)
    {f : HopfAlgebra.points (R := ℤ) (H := D.isometryCoordinate b) (CommAlgCat.of ℤ ℚ_[q])} :
    D.isometryCoordinatePointsEquivSplit b hΦ h f ∈ unitaryInt Φ (n + n) q ↔
      ∃ f₀ : HopfAlgebra.points (R := ℤ) (H := D.isometryCoordinate b) (CommAlgCat.of ℤ ℤ_[q]),
        AlgHom.mapValue (H := D.isometryCoordinate b) (algebraMap ℤ_[q] ℚ_[q]).toIntAlgHom f₀ =
          f := by
  rw [isometryCoordinatePointsEquivSplit_apply,
    D.isometryPointsEquivSplit_mem_unitaryInt_iff hΦ hh, MonoidHom.mem_range]
  refine (D.isometryCoordinatePoints b ℤ_[q]).surjective.exists.trans (exists_congr fun f₀ ↦ ?_)
  rw [← D.isometryCoordinatePoints_mapValue, EmbeddingLike.apply_eq_iff_eq]

end Coordinate

end Split

end TauCeti.UnitarySimilitudeDatum
