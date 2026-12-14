/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic
public import TauCeti.NumberTheory.ModularForms.WeakForm
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-!
# The carrier of uniformly bounded-pole vector-valued modular forms

This file sets up the actual holomorphic and covariant function space used by the bounded-pole
finite-dimensionality theorem.  A representation is a homomorphism into the general linear group
of the given complex vector space.  Its kernel has finite index as soon as its image is finite;
no congruence-kernel hypothesis is introduced.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Pointwise

namespace TauCeti.BoundedPoleFiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- An actual complex representation of `SL₂(ℤ)` on `V`. -/
abbrev Representation (V : Type*) [AddCommMonoid V] [Module ℂ V] :=
  SL(2, ℤ) →* LinearMap.GeneralLinearGroup ℂ V

/-- The scalar subgroup on which a representation is trivial. -/
@[expose] def kernel (ρ : Representation V) : Subgroup SL(2, ℤ) :=
  ρ.ker

/-- A finite-image representation has finite-index kernel. -/
instance kernelFiniteIndex (ρ : Representation V) [Finite ρ.range] : (kernel ρ).FiniteIndex := by
  change ρ.ker.FiniteIndex
  infer_instance

/-- The trivial representation has finite image on every complex module. -/
instance trivialRepresentation_range_finite : Finite (1 : Representation V).range := by
  have hrange : (1 : Representation V).range = ⊥ := by
    ext g
    simp
  rw [hrange]
  infer_instance

/-- The conjugate of the representation kernel attached to the cusp represented by `δ`. -/
def cuspKernel (ρ : Representation V) (δ : SL(2, ℤ)) : Subgroup SL(2, ℤ) :=
  ConjAct.toConjAct δ⁻¹ • kernel ρ

/-- Left multiplication of a cusp representative by an element of the representation kernel
does not change its conjugated cusp kernel. -/
theorem cuspKernel_mul_left_of_mem_kernel (ρ : Representation V) (γ δ : SL(2, ℤ))
    (hγ : γ ∈ kernel ρ) : cuspKernel ρ (γ * δ) = cuspKernel ρ δ := by
  ext x
  simp only [cuspKernel, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    inv_inv, ConjAct.toConjAct_smul]
  change ρ ((γ * δ) * x * (γ * δ)⁻¹) = 1 ↔ ρ (δ * x * δ⁻¹) = 1
  have hργ : ρ γ = 1 := hγ
  simp [map_mul, hργ]

/-- Conjugating a finite-index representation kernel preserves finite index. -/
instance cuspKernelFiniteIndex (ρ : Representation V) [Finite ρ.range] (δ : SL(2, ℤ)) :
    (cuspKernel ρ δ).FiniteIndex := by
  refine ⟨?_⟩
  change (ConjAct.toConjAct δ⁻¹ • kernel ρ).index ≠ 0
  rw [← Subgroup.relIndex_top_right]
  have hrel := Subgroup.relIndex_pointwise_smul
    (ConjAct.toConjAct δ⁻¹) (kernel ρ) (⊤ : Subgroup SL(2, ℤ))
  rw [smul_top] at hrel
  rw [hrel, Subgroup.relIndex_top_right]
  exact Subgroup.FiniteIndex.index_ne_zero

/-- The positive integral strict width at the cusp represented by `δ`. -/
def cuspWidth (ρ : Representation V) (δ : SL(2, ℤ)) : ℕ :=
  Subgroup.integerCuspWidth (cuspKernel ρ δ : Subgroup (GL (Fin 2) ℝ))

/-- Equivalent representatives obtained by left multiplication from the kernel have the same
strict integral cusp width. -/
theorem cuspWidth_mul_left_of_mem_kernel (ρ : Representation V) (γ δ : SL(2, ℤ))
    (hγ : γ ∈ kernel ρ) : cuspWidth ρ (γ * δ) = cuspWidth ρ δ := by
  exact congrArg
    (fun Γ : Subgroup SL(2, ℤ) ↦
      Subgroup.integerCuspWidth (Γ : Subgroup (GL (Fin 2) ℝ)))
    (cuspKernel_mul_left_of_mem_kernel ρ γ δ hγ)

/-- Every cusp has width one for a trivial representation. -/
theorem cuspWidth_one (δ : SL(2, ℤ)) : cuspWidth (1 : Representation V) δ = 1 := by
  apply Nat.cast_injective (R := ℝ)
  rw [cuspWidth, ← Subgroup.strictWidthInfty_coe_eq_integerCuspWidth]
  have hkernel : cuspKernel (1 : Representation V) δ = ⊤ := by
    ext γ
    simp [cuspKernel, kernel]
  rw [hkernel]
  simpa [MonoidHom.range_eq_map] using Subgroup.strictWidthInfty_SL2Z

theorem cuspWidth_pos (ρ : Representation V) [Finite ρ.range] (δ : SL(2, ℤ)) :
    0 < cuspWidth ρ δ :=
  Subgroup.integerCuspWidth_pos

/-- The translation by the integral cusp width belongs to the conjugated kernel itself. -/
theorem T_pow_cuspWidth_mem (ρ : Representation V) (δ : SL(2, ℤ)) :
    ModularGroup.T ^ cuspWidth ρ δ ∈ cuspKernel ρ δ := by
  have h := Subgroup.T_pow_integerCuspWidth_mem
    (𝒢 := (cuspKernel ρ δ : Subgroup (GL (Fin 2) ℝ)))
  rcases h with ⟨x, hx, hxmap⟩
  change Matrix.SpecialLinearGroup.mapGL ℝ x =
    (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) ^ cuspWidth ρ δ at hxmap
  have hxmap' : Matrix.SpecialLinearGroup.mapGL ℝ x =
      Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ cuspWidth ρ δ) := by
    rw [map_pow]
    exact hxmap
  have hxT : x = ModularGroup.T ^ cuspWidth ρ δ :=
    Matrix.SpecialLinearGroup.mapGL_injective hxmap'
  simpa [← hxT] using hx

/-- The `i`-th scalar coordinate of a vector-valued function in the fixed basis `b`. -/
@[expose] def coordinate {ι : Type*} (b : Module.Basis ι ℂ V) (i : ι) (F : ℍ → V) : ℍ → ℂ :=
  fun τ ↦ b.repr (F τ) i

/-- Taking a fixed coordinate is a complex-linear map on the entire function space. -/
@[expose] def coordinateLinearMap {ι : Type*} (b : Module.Basis ι ℂ V) (i : ι) :
    (ℍ → V) →ₗ[ℂ] ℍ → ℂ where
  toFun := coordinate b i
  map_add' F G := by
    funext τ
    simp [coordinate]
  map_smul' c F := by
    funext τ
    simp [coordinate]

@[simp]
theorem coordinateLinearMap_apply {ι : Type*} (b : Module.Basis ι ℂ V) (i : ι) (F : ℍ → V) :
    coordinateLinearMap b i F = coordinate b i F :=
  rfl

/-- The integral-weight covariance equation for an actual vector-valued function. -/
@[expose]
def IsCovariant (ρ : Representation V) (k : ℤ) (F : ℍ → V) : Prop :=
  ∀ (γ : SL(2, ℤ)) (τ : ℍ),
    F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k) •
        ((ρ γ : V →ₗ[ℂ] V) (F τ))

theorem isCovariant_zero (ρ : Representation V) (k : ℤ) :
    IsCovariant ρ k (0 : ℍ → V) := by
  intro γ τ
  simp

theorem IsCovariant.add {ρ : Representation V} {k : ℤ} {F G : ℍ → V}
    (hF : IsCovariant ρ k F) (hG : IsCovariant ρ k G) :
    IsCovariant ρ k (F + G) := by
  intro γ τ
  simpa only [Pi.add_apply, map_add, smul_add] using
    congrArg₂ (· + ·) (hF γ τ) (hG γ τ)

theorem IsCovariant.const_smul {ρ : Representation V} {k : ℤ} {F : ℍ → V}
    (hF : IsCovariant ρ k F) (c : ℂ) : IsCovariant ρ k (c • F) := by
  intro γ τ
  change c • F (γ • τ) =
    (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k) •
      ((ρ γ : V →ₗ[ℂ] V) (c • F τ))
  rw [hF γ τ, map_smul]
  simp only [smul_smul, mul_comm]

/-- A scalar weak form on the full modular group is a vector-valued form for the trivial
one-dimensional representation. -/
theorem IsWeakForm.isCovariant_trivial {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm ⊤ k f) : IsCovariant (1 : Representation ℂ) k f := by
  intro γ τ
  have hslash := congrFun (hf.slash_eq γ (Subgroup.mem_top γ)) τ
  rw [ModularForm.SL_slash_apply] at hslash
  change f (γ • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k * f τ
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k ≠ 0 :=
    zpow_ne_zero k (denom_ne_zero _ _)
  rw [zpow_neg] at hslash
  change f (γ • τ) *
    (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k)⁻¹ = f τ at hslash
  calc
    f (γ • τ) = f (γ • τ) *
        ((denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k)⁻¹ *
          denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k) := by
      rw [inv_mul_cancel₀ hd, mul_one]
    _ = (f (γ • τ) *
          (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k)⁻¹) *
            denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k := by rw [mul_assoc]
    _ = f τ * denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k := by rw [hslash]
    _ = denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k * f τ := mul_comm _ _

/-- Covariance at the central element `-I` constrains every value to its signed representation
eigenspace. -/
theorem IsCovariant.neg_one_constraint {ρ : Representation V} {k : ℤ} {F : ℍ → V}
    (hF : IsCovariant ρ k F) (τ : ℍ) :
    F τ = ((-1 : ℂ) ^ k) • ((ρ (-1) : V →ₗ[ℂ] V) (F τ)) := by
  simpa using hF (-1) τ

/-- If the signed action of the central element has no nonzero fixed vector, covariance forces the
entire vector-valued function to vanish. -/
theorem IsCovariant.eq_zero_of_neg_one_no_fixed {ρ : Representation V} {k : ℤ} {F : ℍ → V}
    (hF : IsCovariant ρ k F)
    (hfixed : ∀ v : V, v = ((-1 : ℂ) ^ k) • ((ρ (-1) : V →ₗ[ℂ] V) v) → v = 0) :
    F = 0 := by
  funext τ
  exact hfixed (F τ) (hF.neg_one_constraint τ)

/-- On the representation kernel, every scalar coordinate satisfies the ordinary scalar
weight-`k` slash invariance equation. -/
theorem IsCovariant.coordinate_slash_eq {ι : Type*} (b : Module.Basis ι ℂ V) (i : ι)
    {ρ : Representation V} {k : ℤ} {F : ℍ → V} (hF : IsCovariant ρ k F)
    (γ : SL(2, ℤ)) (hγ : γ ∈ kernel ρ) : coordinate b i F ∣[k] γ = coordinate b i F := by
  ext τ
  rw [ModularForm.SL_slash_apply]
  change b.repr (F (γ • τ)) i * _ = b.repr (F τ) i
  rw [hF γ τ]
  have hργ : ρ γ = 1 := hγ
  simp only [hργ, map_smul, Finsupp.smul_apply, smul_eq_mul, zpow_neg]
  change denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k * b.repr (F τ) i *
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k)⁻¹ = b.repr (F τ) i
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k ≠ 0 :=
    zpow_ne_zero k (denom_ne_zero _ _)
  rw [mul_comm (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k), mul_assoc,
    mul_inv_cancel₀ hd, mul_one]

/-- In a finite basis, covariance is exactly the full matrix-valued slash relation between all
coordinates, not merely scalar invariance on the representation kernel. -/
theorem IsCovariant.coordinate_slash_eq_sum {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ V) (i : ι) {ρ : Representation V} {k : ℤ} {F : ℍ → V}
    (hF : IsCovariant ρ k F) (γ : SL(2, ℤ)) :
    coordinate b i F ∣[k] γ =
      ∑ j, (b.repr ((ρ γ : V →ₗ[ℂ] V) (b j)) i) • coordinate b j F := by
  ext τ
  rw [ModularForm.SL_slash_apply]
  change b.repr (F (γ • τ)) i * _ = _
  rw [hF γ τ]
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k ≠ 0 :=
    zpow_ne_zero k (denom_ne_zero _ _)
  simp only [coordinate, map_smul, Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, zpow_neg]
  rw [mul_comm (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k)]
  change b.repr ((ρ γ : V →ₗ[ℂ] V) (F τ)) i *
    denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k *
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k)⁻¹ = _
  rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
  conv_lhs => rw [← b.sum_repr (F τ)]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_comm _ _

/-- Holomorphy of a finite-dimensional vector-valued function passes to every basis
coordinate. -/
theorem coordinate_mdifferentiable {ι : Type*} (b : Module.Basis ι ℂ V) (i : ι)
    [FiniteDimensional ℂ V] {F : ℍ → V} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F) :
    MDiff (coordinate b i F) := by
  have hc : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ)
      (LinearMap.toContinuousLinearMap (b.coord i)) :=
    (LinearMap.toContinuousLinearMap (b.coord i)).contMDiff.mdifferentiable one_ne_zero
  change MDiff (fun τ ↦ b.coord i (F τ))
  exact hc.comp hF

/-- Holomorphic covariant functions form a complex submodule before imposing cusp bounds. -/
def covariantHolomorphicSubmodule (ρ : Representation V) (k : ℤ) : Submodule ℂ (ℍ → V) where
  carrier := {F | MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F ∧ IsCovariant ρ k F}
  zero_mem' := ⟨mdifferentiable_const, isCovariant_zero ρ k⟩
  add_mem' hF hG := ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  smul_mem' c _F hF := ⟨hF.1.const_smul c, hF.2.const_smul c⟩

theorem mem_covariantHolomorphicSubmodule {ρ : Representation V} {k : ℤ} {F : ℍ → V} :
    F ∈ covariantHolomorphicSubmodule ρ k ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F ∧ IsCovariant ρ k F :=
  Iff.rfl

/-! ### Uniform pole bounds -/

/-- A scalar function has pole order at most `P` in the `q`-parameter of period `h`. -/
@[expose] def HasPoleBound (h : ℝ) (P : ℕ) (f : ℍ → ℂ) : Prop :=
  MeromorphicAt (cuspFunction h f) 0 ∧
    ((-(P : ℤ) : ℤ) : WithTop ℤ) ≤
      (TauCeti.UpperHalfPlane.laurentQExpansion h f).orderTop

theorem hasPoleBound_zero (h : ℝ) (P : ℕ) : HasPoleBound h P (0 : ℍ → ℂ) := by
  refine ⟨by simpa only [Pi.zero_def] using
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (h := h) 0, ?_⟩
  simp

/-- Every constant scalar function has pole order at most every nonnegative cutoff. -/
theorem hasPoleBound_const (h : ℝ) (P : ℕ) (c : ℂ) :
    HasPoleBound h P (fun _ : ℍ ↦ c) := by
  have han : AnalyticAt ℂ (cuspFunction h (fun _ : ℍ ↦ c)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_const]
    exact analyticAt_const
  refine ⟨han.meromorphicAt, ?_⟩
  have hnonneg :
      (0 : WithTop ℤ) ≤
        (TauCeti.UpperHalfPlane.laurentQExpansion h (fun _ : ℍ ↦ c)).orderTop :=
    (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
      han.meromorphicAt).mp han
  have hP : (((-(P : ℤ) : ℤ) : WithTop ℤ)) ≤ 0 := by
    norm_cast
    omega
  exact hP.trans hnonneg

theorem HasPoleBound.add {h : ℝ} {P : ℕ} {f g : ℍ → ℂ}
    (hf : HasPoleBound h P f) (hg : HasPoleBound h P g) : HasPoleBound h P (f + g) := by
  refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add hf.1 hg.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_add hf.1 hg.1]
  exact (le_min hf.2 hg.2).trans HahnSeries.min_orderTop_le_orderTop_add

theorem HasPoleBound.const_smul {h : ℝ} {P : ℕ} {f : ℍ → ℂ}
    (hf : HasPoleBound h P f) (c : ℂ) : HasPoleBound h P (c • f) := by
  have hcf : MeromorphicAt (cuspFunction h (c • f)) 0 := by
    rw [show c • f = (fun _ : ℍ ↦ c) * f by ext; simp]
    exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const c) hf.1
  refine ⟨hcf, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_smul hf.1 c]
  exact hf.2.trans (HahnSeries.orderTop_le_orderTop_smul c _)

/-- A finite sum of scalar functions with a common pole bound has the same pole bound. -/
theorem HasPoleBound.finset_sum {α : Type*} {h : ℝ} {P : ℕ} {s : Finset α}
    {f : α → ℍ → ℂ} (hf : ∀ i ∈ s, HasPoleBound h P (f i)) :
    HasPoleBound h P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPoleBound_zero h P
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Reindexing from a positive period `h` to the multiple `d h` multiplies the Laurent pole
cutoff by `d`; this records the exact width scaling rather than silently changing parameters. -/
theorem HasPoleBound.pnat_mul {h : ℝ} {P : ℕ} {f : ℍ → ℂ}
    (hf : HasPoleBound h P f) (hh : 0 < h) (hper : Function.Periodic (f ∘ ofComplex) h)
    (d : ℕ+) : HasPoleBound ((d : ℕ) * h) ((d : ℕ) * P) f := by
  refine ⟨UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul hh hper hf.1 d, ?_⟩
  rw [UpperHalfPlane.laurentQExpansion_pnat_mul hper hf.1 d,
    LaurentSeries.orderTop_expand]
  have hscale := nsmul_le_nsmul_right hf.2 (d : ℕ)
  convert hscale using 1
  norm_cast
  simp [mul_comm]

/-- For a holomorphic periodic function, replacing a positive period by a positive integral
multiple is equivalent to scaling the pole cutoff by the same factor. -/
theorem HasPoleBound.pnat_mul_iff {h : ℝ} {P : ℕ} {f : ℍ → ℂ}
    (hh : 0 < h) (hper : Function.Periodic (f ∘ ofComplex) h) (hfhol : MDiff f)
    (d : ℕ+) :
    HasPoleBound ((d : ℕ) * h) ((d : ℕ) * P) f ↔ HasPoleBound h P f := by
  constructor
  · intro hf
    have hmer := UpperHalfPlane.meromorphicAt_cuspFunction_of_pnat_mul
      hh hper hfhol d hf.1
    refine ⟨hmer, ?_⟩
    have horder := hf.2
    rw [UpperHalfPlane.laurentQExpansion_pnat_mul hper hmer d,
      LaurentSeries.orderTop_expand] at horder
    cases ho : (UpperHalfPlane.laurentQExpansion h f).orderTop with
    | top => simp
    | coe z =>
        rw [ho, ← WithTop.coe_nsmul] at horder
        norm_cast at horder ⊢
        have hd : (0 : ℤ) < d := by exact_mod_cast d.pos
        simp only [nsmul_eq_mul] at horder
        push_cast at horder
        nlinarith
  · intro hf
    exact hf.pnat_mul hh hper d

/-- The scalar coordinate viewed from the cusp represented by `g`. -/
@[expose] def scalarAtCusp {ι : Type*} (b : Module.Basis ι ℂ V) (i : ι) (k : ℤ)
    (F : ℍ → V) (g : SL(2, ℤ)) : ℍ → ℂ :=
  coordinate b i F ∣[k] g

/-- Covariance forces each translated scalar coordinate to have the actual positive integral
width of the corresponding conjugated representation kernel. -/
theorem IsCovariant.scalarAtCusp_periodic {ι : Type*} (b : Module.Basis ι ℂ V) (i : ι)
    {ρ : Representation V} {k : ℤ} {F : ℍ → V} (hF : IsCovariant ρ k F)
    (δ : SL(2, ℤ)) :
    Function.Periodic ((scalarAtCusp b i k F δ) ∘ ofComplex) (cuspWidth ρ δ) :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    have hT := ModularForm.slash_T_zpow_apply k (cuspWidth ρ δ)
      (scalarAtCusp b i k F δ) τ
    rw [zpow_natCast, Int.cast_natCast] at hT
    have hw := T_pow_cuspWidth_mem ρ δ
    rw [cuspKernel, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
      ConjAct.toConjAct_smul] at hw
    rw [← hT, scalarAtCusp, ← SlashAction.slash_mul,
      show δ * ModularGroup.T ^ cuspWidth ρ δ =
        δ * ModularGroup.T ^ cuspWidth ρ δ * δ⁻¹ * δ by group,
      SlashAction.slash_mul, hF.coordinate_slash_eq b i _ hw]

/-- Replacing a cusp representative by left multiplication from the representation kernel does
not change the translated scalar coordinate. -/
theorem IsCovariant.scalarAtCusp_mul_left_of_mem_kernel {ι : Type*}
    (b : Module.Basis ι ℂ V) (i : ι) {ρ : Representation V} {k : ℤ} {F : ℍ → V}
    (hF : IsCovariant ρ k F) (γ δ : SL(2, ℤ)) (hγ : γ ∈ kernel ρ) :
    scalarAtCusp b i k F (γ * δ) = scalarAtCusp b i k F δ := by
  rw [scalarAtCusp, scalarAtCusp, SlashAction.slash_mul,
    hF.coordinate_slash_eq b i γ hγ]

/-- The pole-bound predicate itself is invariant under changing a cusp representative by left
multiplication from the representation kernel: both the translated function and its width agree. -/
theorem IsCovariant.hasPoleBound_scalarAtCusp_mul_left_iff {ι : Type*}
    (b : Module.Basis ι ℂ V) (i : ι) {ρ : Representation V} {k : ℤ} {F : ℍ → V}
    (hF : IsCovariant ρ k F) (P : ℕ) (γ δ : SL(2, ℤ)) (hγ : γ ∈ kernel ρ) :
    HasPoleBound (cuspWidth ρ (γ * δ) : ℝ) P (scalarAtCusp b i k F (γ * δ)) ↔
      HasPoleBound (cuspWidth ρ δ : ℝ) P (scalarAtCusp b i k F δ) := by
  rw [cuspWidth_mul_left_of_mem_kernel ρ γ δ hγ,
    hF.scalarAtCusp_mul_left_of_mem_kernel b i γ δ hγ]

/-- Every basis coordinate has pole order at most `P` at every cusp, using the single strict-level
period of the finite-index representation kernel. -/
@[expose]
def IsUniformlyPoleBounded {ι : Type*} (b : Module.Basis ι ℂ V) (ρ : Representation V)
    (k : ℤ) (P : ℕ) (F : ℍ → V) : Prop :=
  ∀ (i : ι) (g : SL(2, ℤ)),
    HasPoleBound (cuspWidth ρ g : ℝ) P (scalarAtCusp b i k F g)

/-- A coordinate in one finite basis is a fixed finite linear combination of the coordinates in
another finite basis. -/
theorem coordinate_eq_sum_coordinates {ι κ : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ V) (j : κ) (F : ℍ → V) :
    coordinate c j F = ∑ i, (c.repr (b i) j) • coordinate b i F := by
  funext τ
  simp only [coordinate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    c.repr (F τ) j = c.repr (∑ i, (b.repr (F τ) i) • b i) j :=
      congrArg (fun v : V ↦ c.repr v j) (b.sum_repr (F τ)).symm
    _ = ∑ i, b.repr (F τ) i * c.repr (b i) j := by
      rw [map_sum]
      rw [Finsupp.finsetSum_apply]
      simp only [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
    _ = ∑ i, c.repr (b i) j * b.repr (F τ) i := by
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The uniform pole-bound condition is independent of the chosen finite basis. -/
theorem IsUniformlyPoleBounded.changeBasis {ι κ : Type*} [Finite ι]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ V) {ρ : Representation V}
    {k : ℤ} {P : ℕ} {F : ℍ → V} (hF : IsUniformlyPoleBounded b ρ k P F) :
    IsUniformlyPoleBounded c ρ k P F := by
  let _ := Fintype.ofFinite ι
  intro j g
  rw [scalarAtCusp, coordinate_eq_sum_coordinates b c j F, SlashAction.sum_slash]
  simp_rw [ModularForm.SL_smul_slash]
  exact HasPoleBound.finset_sum fun i _ ↦ (hF i g).const_smul (c.repr (b i) j)

/-- Extract the pole bound at one coordinate and one cusp without exposing the carrier's
implementation to downstream files. -/
theorem IsUniformlyPoleBounded.hasPoleBound {ι : Type*} {b : Module.Basis ι ℂ V}
    {ρ : Representation V} {k : ℤ} {P : ℕ} {F : ℍ → V}
    (hF : IsUniformlyPoleBounded b ρ k P F) (i : ι) (g : SL(2, ℤ)) :
    HasPoleBound (cuspWidth ρ g : ℝ) P (scalarAtCusp b i k F g) :=
  hF i g

/-- The scalar weak-form condition is derived from vector holomorphy, covariance, and the
actual meromorphic germs in the uniformly bounded-pole condition. -/
theorem coordinate_isWeakForm {ι : Type*} [FiniteDimensional ℂ V]
    (b : Module.Basis ι ℂ V) (i : ι) {ρ : Representation V} [Finite ρ.range]
    {k : ℤ} {P : ℕ} {F : ℍ → V} (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F)
    (hcov : IsCovariant ρ k F) (hpole : IsUniformlyPoleBounded b ρ k P F) :
    IsWeakForm (kernel ρ) k (coordinate b i F) := by
  refine isWeakForm_iff_meromorphicAt_cuspFunction.mpr
    ⟨coordinate_mdifferentiable b i hhol, hcov.coordinate_slash_eq b i, fun δ ↦ ?_⟩
  exact ⟨cuspWidth ρ δ, cuspWidth_pos ρ δ, hcov.scalarAtCusp_periodic b i δ,
    (hpole i δ).1⟩

theorem isUniformlyPoleBounded_zero {ι : Type*} (b : Module.Basis ι ℂ V)
    (ρ : Representation V) (k : ℤ) (P : ℕ) :
    IsUniformlyPoleBounded b ρ k P (0 : ℍ → V) := by
  intro i g
  have hc : coordinate b i (0 : ℍ → V) = 0 := by
    funext τ
    simp [coordinate]
  rw [scalarAtCusp, hc, SlashAction.zero_slash]
  exact hasPoleBound_zero (cuspWidth ρ g : ℝ) P

theorem IsUniformlyPoleBounded.add {ι : Type*} {b : Module.Basis ι ℂ V}
    {ρ : Representation V} {k : ℤ} {P : ℕ} {F G : ℍ → V}
    (hF : IsUniformlyPoleBounded b ρ k P F) (hG : IsUniformlyPoleBounded b ρ k P G) :
    IsUniformlyPoleBounded b ρ k P (F + G) := by
  intro i g
  have hc : coordinate b i (F + G) = coordinate b i F + coordinate b i G := by
    funext τ
    simp [coordinate]
  rw [scalarAtCusp, hc, SlashAction.add_slash]
  exact (hF i g).add (hG i g)

theorem IsUniformlyPoleBounded.const_smul {ι : Type*} {b : Module.Basis ι ℂ V}
    {ρ : Representation V} {k : ℤ} {P : ℕ} {F : ℍ → V}
    (hF : IsUniformlyPoleBounded b ρ k P F) (c : ℂ) :
    IsUniformlyPoleBounded b ρ k P (c • F) := by
  intro i g
  have hc : coordinate b i (c • F) = c • coordinate b i F := by
    funext τ
    simp [coordinate]
  rw [scalarAtCusp, hc, ModularForm.SL_smul_slash]
  exact (hF i g).const_smul c

/-- Uniformly bounded-pole, holomorphic, covariant vector-valued functions form a submodule. -/
@[expose] def boundedPoleSubmodule {ι : Type*} (b : Module.Basis ι ℂ V) (ρ : Representation V)
    (k : ℤ) (P : ℕ) : Submodule ℂ (ℍ → V) where
  carrier := {F | F ∈ covariantHolomorphicSubmodule ρ k ∧ IsUniformlyPoleBounded b ρ k P F}
  zero_mem' := ⟨Submodule.zero_mem _, isUniformlyPoleBounded_zero b ρ k P⟩
  add_mem' hF hG := ⟨Submodule.add_mem _ hF.1 hG.1, hF.2.add hG.2⟩
  smul_mem' c _F hF := ⟨Submodule.smul_mem _ c hF.1, hF.2.const_smul c⟩

theorem mem_boundedPoleSubmodule {ι : Type*} {b : Module.Basis ι ℂ V}
    {ρ : Representation V} {k : ℤ} {P : ℕ} {F : ℍ → V} :
    F ∈ boundedPoleSubmodule b ρ k P ↔
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F ∧ IsCovariant ρ k F) ∧
        IsUniformlyPoleBounded b ρ k P F :=
  by
    change (F ∈ covariantHolomorphicSubmodule ρ k ∧ IsUniformlyPoleBounded b ρ k P F) ↔ _
    rw [mem_covariantHolomorphicSubmodule]

/-- Membership in the uniformly bounded-pole carrier is independent of the chosen finite basis. -/
theorem mem_boundedPoleSubmodule_iff_changeBasis {ι κ : Type*} [Finite ι] [Finite κ]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ V) {ρ : Representation V}
    {k : ℤ} {P : ℕ} {F : ℍ → V} :
    F ∈ boundedPoleSubmodule b ρ k P ↔ F ∈ boundedPoleSubmodule c ρ k P := by
  rw [mem_boundedPoleSubmodule, mem_boundedPoleSubmodule]
  exact ⟨fun hF ↦ ⟨hF.1, hF.2.changeBasis b c⟩,
    fun hF ↦ ⟨hF.1, hF.2.changeBasis c b⟩⟩

/-- A zero ambient vector space gives a zero bounded-pole carrier for every weight and cutoff. -/
theorem boundedPoleSubmodule_subsingleton_of_subsingleton {ι : Type*} (b : Module.Basis ι ℂ V)
    (ρ : Representation V) (k : ℤ) (P : ℕ) [Subsingleton V] :
    Subsingleton (boundedPoleSubmodule b ρ k P) := by
  constructor
  intro F G
  apply Subtype.ext
  funext τ
  exact Subsingleton.elim _ _

/-- A central-character mismatch makes the bounded-pole carrier trivial. -/
theorem boundedPoleSubmodule_subsingleton_of_neg_one_no_fixed {ι : Type*}
    (b : Module.Basis ι ℂ V) (ρ : Representation V) (k : ℤ) (P : ℕ)
    (hfixed : ∀ v : V, v = ((-1 : ℂ) ^ k) • ((ρ (-1) : V →ₗ[ℂ] V) v) → v = 0) :
    Subsingleton (boundedPoleSubmodule b ρ k P) := by
  constructor
  intro F G
  apply Subtype.ext
  have hF := (mem_boundedPoleSubmodule.mp F.property).1.2
  have hG := (mem_boundedPoleSubmodule.mp G.property).1.2
  rw [hF.eq_zero_of_neg_one_no_fixed hfixed, hG.eq_zero_of_neg_one_no_fixed hfixed]

end TauCeti.BoundedPoleFiniteDimensional

