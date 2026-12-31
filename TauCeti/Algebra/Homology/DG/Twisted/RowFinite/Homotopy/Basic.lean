/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Continuation
public import TauCeti.Algebra.Homology.DG.Twisted.Homotopy

/-!
# Homotopies of row-finite twisted free modules

A finite row for each generator extends to a graded left-linear map of degree minus one
by applying the Koszul sign to its coefficient. A parametrized cocycle specifies that the
boundary of this map on generators is the difference of two continuation rows. The DG
Leibniz rule extends this equation to a chain homotopy on the entire free left module,
without any finiteness restriction on the generator sets.

This is the free-module homotopy needed to compare choices of attaching cycles in cellular
DG resolutions. It does not assert that the twisted modules are resolutions. For finite
bases, the signed map and parametrized equation recover `homotopyMap` and
`ParametrizedCocycle`, with the regular algebra as coefficients.

Parametrized cocycles compose like homotopies: they can be reversed
(`TauCeti.RowFiniteParametrizedCocycle.symm`), concatenated
(`TauCeti.RowFiniteParametrizedCocycle.trans`), and composed on either side with a continuation
cocycle (`TauCeti.RowFiniteParametrizedCocycle.compLeft`,
`TauCeti.RowFiniteParametrizedCocycle.compRight`).

Tensoring with a DG right module transports the homotopy to finite-support coefficient
vectors. Since the signed row map is graded linear of odd degree, the coefficient factor
carries its Koszul sign: `α ⊗ g ↦ (-1)^|α| α ⊗ H g`. The tensor differential then turns the
free-module identity into `D ∘ H + H ∘ D = Ψ¹ - Ψ⁰` on coefficient vectors
(`RowFiniteParametrizedCocycle.coefficientHomotopy_differential`). When the homotopy rows at the
generators of a set `s` are carried by a set `t`, the coefficient homotopy sends the vectors
carried by `s` to vectors carried by `t`
(`TauCeti.RowFiniteParametrizedCocycle.coefficientHomotopy_mem_supported`); in particular, when no
entry raises the index by more than `s`, as over an algebra concentrated in degrees `≤ 0` with
`s = 1` (`TauCeti.RowFiniteParametrizedCocycle.h_eq_zero_of_add_one_lt_of_nonpos`), it raises the
index filtration by at most `s`
(`TauCeti.RowFiniteParametrizedCocycle.coefficientHomotopy_mem_rowFiniteIndexFiltration`). For
finite bases this coefficient homotopy is the existing `homotopyMap`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 1.4, Definition 1.11.
* B. Keller, *Deriving DG categories*, Section 6.1.
-/

public noncomputable section

open DirectSum MulOpposite

namespace TauCeti

universe uR uA uM uP uQ uS

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {P : Type uP} {Q : Type uQ} {indP : P → ℤ} {indQ : Q → ℤ}

/-- A row-finite parametrized cocycle between continuation cocycles. Its generator equation
uses the signed extension, so the full chain-homotopy identity is a consequence, not a field. -/
structure RowFiniteParametrizedCocycle
    {mP : RowFiniteTwistingCocycle 𝒜 d P indP}
    {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}
    (ν₀ ν₁ : RowFiniteContinuationCocycle mP mQ) where
  /-- The finite homotopy row at each source generator. -/
  h : P → Q →₀ A
  /-- Each entry has the degree of a homotopy between shifted free generators. -/
  mem_graded : ∀ x y, h x y ∈ 𝒜 (indQ y - indP x - 1)
  /-- The boundary equation on source generators. -/
  parametrized : ∀ x,
    rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m (h x) +
      rowFiniteSignedMap (𝒜 := 𝒜) h (mP.m x) = ν₁.ν x - ν₀.ν x

namespace RowFiniteParametrizedCocycle

variable {mP : RowFiniteTwistingCocycle 𝒜 d P indP}
  {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}
  {ν₀ ν₁ : RowFiniteContinuationCocycle mP mQ}

@[ext]
theorem ext {η θ : RowFiniteParametrizedCocycle ν₀ ν₁}
    (hh : ∀ x y, η.h x y = θ.h x y) : η = θ := by
  cases η
  cases θ
  congr
  funext x
  exact Finsupp.ext (hh x)

/-- A parametrized cocycle from homotopy rows `h x` of total degree `-indP x - 1`, the degrees of
a homotopy, satisfying the generator equation. -/
def ofTotalGrading (h : P → Q →₀ A) (hh : ∀ x, h x ∈ rowFiniteTotalGrading 𝒜 indQ (-indP x - 1))
    (hhd : ∀ x, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m (h x) +
      rowFiniteSignedMap (𝒜 := 𝒜) h (mP.m x) = ν₁.ν x - ν₀.ν x) :
    RowFiniteParametrizedCocycle ν₀ ν₁ where
  h := h
  mem_graded x y := by
    convert (mem_rowFiniteTotalGrading_iff _ _).mp (hh x) y using 2
    ring
  parametrized := hhd

@[simp]
theorem ofTotalGrading_h (h : P → Q →₀ A)
    (hh : ∀ x, h x ∈ rowFiniteTotalGrading 𝒜 indQ (-indP x - 1))
    (hhd : ∀ x, rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m (h x) +
      rowFiniteSignedMap (𝒜 := 𝒜) h (mP.m x) = ν₁.ν x - ν₀.ν x) :
    (ofTotalGrading h hh hhd).h = h :=
  (rfl)

/-- Equal continuation cocycles are joined by the zero parametrized cocycle. -/
def ofEq (hν : ν₀ = ν₁) : RowFiniteParametrizedCocycle ν₀ ν₁ where
  h _ := 0
  mem_graded _ _ := zero_mem _
  parametrized x := by
    subst hν
    simp [rowFiniteSignedMap_apply]

@[simp]
theorem ofEq_h (hν : ν₀ = ν₁) : (ofEq hν).h = 0 :=
  (rfl)

/-- The same homotopy rows, viewed as a parametrized cocycle between equal endpoint continuation
cocycles. -/
def copyEndpoints {ν₀' ν₁' : RowFiniteContinuationCocycle mP mQ}
    (η : RowFiniteParametrizedCocycle ν₀ ν₁) (h₀ : ν₀ = ν₀') (h₁ : ν₁ = ν₁') :
    RowFiniteParametrizedCocycle ν₀' ν₁' where
  h := η.h
  mem_graded := η.mem_graded
  parametrized x := h₀ ▸ h₁ ▸ η.parametrized x

@[simp]
theorem copyEndpoints_h {ν₀' ν₁' : RowFiniteContinuationCocycle mP mQ}
    (η : RowFiniteParametrizedCocycle ν₀ ν₁) (h₀ : ν₀ = ν₀') (h₁ : ν₁ = ν₁') :
    (η.copyEndpoints h₀ h₁).h = η.h :=
  (rfl)

variable (η : RowFiniteParametrizedCocycle ν₀ ν₁)

/-- The signed map of a parametrized cocycle lowers total degree by one. -/
theorem rowFiniteSignedMap_mem_totalGrading {n : ℤ} {f : P →₀ A}
    (hf : f ∈ rowFiniteTotalGrading 𝒜 indP n) :
    rowFiniteSignedMap (𝒜 := 𝒜) η.h f ∈ rowFiniteTotalGrading 𝒜 indQ (n - 1) := by
  simpa only [sub_eq_add_neg] using
    TauCeti.rowFiniteSignedMap_mem_totalGrading η.h (k := -1)
      (fun x y ↦ by simpa only [sub_eq_add_neg] using η.mem_graded x y) hf

/-- The generator equation extends to the entire free left module: the signed row map is a
chain homotopy between the two continuation substitutions. -/
theorem rowFiniteSignedMap_differential (hA : IsDGAlgebra 𝒜 d) (f : P →₀ A) :
    rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m
        (rowFiniteSignedMap (𝒜 := 𝒜) η.h f) +
      rowFiniteSignedMap (𝒜 := 𝒜) η.h
        (rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mP.m f) =
      Finsupp.linearCombination A ν₁.ν f - Finsupp.linearCombination A ν₀.ν f := by
  have key := linearCombination_eq_add_rowFiniteSignedMap
    (mQ.isDGLeftModule_rowFiniteTwistedDifferential hA) mP.m
    (e := fun x ↦ ν₁.ν x - ν₀.ν x) (fun x ↦ (η.parametrized x).symm) f
  rw [← key]
  simp only [Finsupp.linearCombination_apply, smul_sub, Finsupp.sum_sub]

/-- A homogeneous row's Koszul contribution with an odd shifted degree has the opposite sign
from the corresponding index-difference sum. -/
private theorem signedRow_sum_eq_neg {X : Type*} (f : X →₀ A) (g : X → Q →₀ A)
    (i : X → ℤ) {k s : ℤ} (hs : Odd s) (hf : ∀ z, f z ∈ 𝒜 (i z - k + s)) :
    f.sum (fun z a ↦ (InternalGrading.ofDecomposition 𝒜).koszulTwist 1 a • g z) =
      -f.sum (fun z a ↦ (k - i z).negOnePow • (a • g z)) := by
  classical
  rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [koszulTwist_one_eq_negOnePow_smul (R := R) (hf z), Int.negOnePow_add,
    Int.negOnePow_odd _ hs, ← Int.negOnePow_neg (k - i z), neg_sub]
  simp

/-- The generator equation expanded into the signed finite-row homotopy equation. -/
theorem parametrized_iff (h : P → Q →₀ A)
    (hh : ∀ x y, h x y ∈ 𝒜 (indQ y - indP x - 1)) (x : P) :
    (rowFiniteTwistedDifferential (𝒜 := 𝒜) (d := d) mQ.m (h x) +
        rowFiniteSignedMap (𝒜 := 𝒜) h (mP.m x) = ν₁.ν x - ν₀.ν x) ↔
      Finsupp.mapRange.linearMap d (h x) = ν₁.ν x - ν₀.ν x +
        (mP.m x).sum (fun z a ↦ (indP x - indP z).negOnePow • (a • h z)) +
        (h x).sum (fun z a ↦ (indP x - indQ z).negOnePow • (a • mQ.m z)) := by
  classical
  -- Both twisting contributions move across the equality with the opposite sign.
  have hD := signedRow_sum_eq_neg (h x) mQ.m indQ (s := -1) (by decide)
    (fun z ↦ by simpa only [sub_eq_add_neg] using hh x z)
  have hH := signedRow_sum_eq_neg (mP.m x) h indP (by decide : Odd (1 : ℤ))
    (mP.mem_graded x)
  rw [rowFiniteTwistedDifferential_apply, rowFiniteSignedMap_apply, hD, hH]
  constructor
  · intro heq
    rw [← heq]
    abel
  · intro heq
    rw [heq]
    abel

/-! ### Composing parametrized cocycles -/

/-- The homotopy rows of a parametrized cocycle have total degree `-indP x - 1`. -/
theorem h_mem_rowFiniteTotalGrading (x : P) :
    η.h x ∈ rowFiniteTotalGrading 𝒜 indQ (-indP x - 1) := by
  rw [mem_rowFiniteTotalGrading_iff]
  intro y
  convert η.mem_graded x y using 2
  ring

/-- Over an algebra concentrated in cohomological degrees `≤ 0`, a row-finite parametrized cocycle
has no entries raising the index by more than one: `h x y` has degree `indQ y - indP x - 1`. -/
theorem h_eq_zero_of_add_one_lt_of_nonpos (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) {x : P} {y : Q}
    (hxy : indP x + 1 < indQ y) : η.h x y = 0 := by
  have hη := η.mem_graded x y
  rw [h𝒜 _ (by omega)] at hη
  exact (Submodule.mem_bot R).1 hη

/-- The reverse of a parametrized cocycle, with the opposite homotopy rows. -/
def symm : RowFiniteParametrizedCocycle ν₁ ν₀ where
  h := -η.h
  mem_graded x y := neg_mem (η.mem_graded x y)
  parametrized x := by
    rw [Pi.neg_apply, map_neg, rowFiniteSignedMap_neg, LinearMap.neg_apply, ← neg_add,
      η.parametrized x, neg_sub]

@[simp]
theorem symm_h : η.symm.h = -η.h :=
  (rfl)

/-- The concatenation of two parametrized cocycles, adding their homotopy rows. -/
def trans {ν₂ : RowFiniteContinuationCocycle mP mQ} (θ : RowFiniteParametrizedCocycle ν₁ ν₂) :
    RowFiniteParametrizedCocycle ν₀ ν₂ where
  h := η.h + θ.h
  mem_graded x y := add_mem (η.mem_graded x y) (θ.mem_graded x y)
  parametrized x := by
    rw [Pi.add_apply, map_add, rowFiniteSignedMap_add, LinearMap.add_apply,
      add_add_add_comm, η.parametrized x, θ.parametrized x]
    abel

@[simp]
theorem trans_h {ν₂ : RowFiniteContinuationCocycle mP mQ}
    (θ : RowFiniteParametrizedCocycle ν₁ ν₂) : (η.trans θ).h = η.h + θ.h :=
  (rfl)

variable {S : Type uS} {indS : S → ℤ} {mS : RowFiniteTwistingCocycle 𝒜 d S indS}

/-- A parametrized cocycle followed by a continuation cocycle `μ`: the homotopy rows are
substituted into `μ`, joining `ν₀` then `μ` to `ν₁` then `μ`. -/
def compRight (μ : RowFiniteContinuationCocycle mQ mS) (hA : IsDGAlgebra 𝒜 d) :
    RowFiniteParametrizedCocycle (ν₀.comp μ hA) (ν₁.comp μ hA) :=
  ofTotalGrading (fun x ↦ Finsupp.linearCombination A μ.ν (η.h x))
    (fun x ↦ μ.linearCombination_mem_totalGrading (η.h_mem_rowFiniteTotalGrading x))
    fun x ↦ by
      have hσ := (Finsupp.linearCombination A μ.ν).map_rowFiniteSignedMap (𝒜 := 𝒜) η.h (mP.m x)
      rw [Function.comp_def] at hσ
      rw [μ.linearCombination_differential hA, ← hσ, ← map_add, η.parametrized x, map_sub,
        RowFiniteContinuationCocycle.comp_ν, RowFiniteContinuationCocycle.comp_ν]

@[simp]
theorem compRight_h (μ : RowFiniteContinuationCocycle mQ mS) (hA : IsDGAlgebra 𝒜 d) (x : P) :
    (η.compRight μ hA).h x = Finsupp.linearCombination A μ.ν (η.h x) :=
  (rfl)

/-- A continuation cocycle `κ` followed by a parametrized cocycle: the homotopy is applied to the
rows of `κ`, joining `κ` then `ν₀` to `κ` then `ν₁`. -/
def compLeft (κ : RowFiniteContinuationCocycle mS mP) (hA : IsDGAlgebra 𝒜 d) :
    RowFiniteParametrizedCocycle (κ.comp ν₀ hA) (κ.comp ν₁ hA) :=
  ofTotalGrading (fun s ↦ rowFiniteSignedMap (𝒜 := 𝒜) η.h (κ.ν s))
    (fun s ↦ by
      simpa only [neg_sub, sub_neg_eq_add] using
        η.rowFiniteSignedMap_mem_totalGrading (κ.ν_mem_rowFiniteTotalGrading s))
    fun s ↦ by
      rw [rowFiniteSignedMap_linearCombination, ← κ.continuation s,
        η.rowFiniteSignedMap_differential hA, RowFiniteContinuationCocycle.comp_ν,
        RowFiniteContinuationCocycle.comp_ν]

@[simp]
theorem compLeft_h (κ : RowFiniteContinuationCocycle mS mP) (hA : IsDGAlgebra 𝒜 d) (s : S) :
    (η.compLeft κ hA).h s = rowFiniteSignedMap (𝒜 := 𝒜) η.h (κ.ν s) :=
  (rfl)

section Coefficients

open BalancedTensorProduct

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

variable (ℳ) in
/-- The homotopy rows tensored with right coefficients. A coefficient passes through with its
Koszul sign, `α ⊗ g ↦ (-1)^|α| α ⊗ H g`, where `H` is the signed row map. -/
def tensorHomotopy : BalancedTensorProduct R A M (P →₀ A) →ₗ[R]
    BalancedTensorProduct R A M (Q →₀ A) :=
  koszulMapRight ℳ (rowFiniteSignedMap_smul (𝒜 := 𝒜) η.h)

/-- On pure tensors, the coefficient acquires its Koszul twist and the free factor its signed
homotopy row. -/
@[simp]
theorem tensorHomotopy_tmul (α : M) (g : P →₀ A) :
    η.tensorHomotopy ℳ (tmul R A α g) =
      tmul R A ((InternalGrading.ofDecomposition ℳ).koszulTwist 1 α)
        (rowFiniteSignedMap (𝒜 := 𝒜) η.h g) :=
  koszulMapRight_tmul (rowFiniteSignedMap_smul (𝒜 := 𝒜) η.h) α g

/-- On a homogeneous coefficient of degree `q`, the Koszul twist is the sign `(-1)^q`. -/
theorem tensorHomotopy_tmul_of_mem {q : ℤ} {α : M} (hα : α ∈ ℳ q) (g : P →₀ A) :
    η.tensorHomotopy ℳ (tmul R A α g) =
      ((q.negOnePow : ℤ) : R) • tmul R A α (rowFiniteSignedMap (𝒜 := 𝒜) η.h g) :=
  koszulMapRight_tmul_of_mem (rowFiniteSignedMap_smul (𝒜 := 𝒜) η.h) hα g

variable [IsScalarTower R Aᵐᵒᵖ M] {hA : IsDGAlgebra 𝒜 d} {dM : M →ₗ[R] M}

/-- The tensored homotopy rows are a chain homotopy between the tensored continuation maps,
for the balanced tensor differentials. -/
theorem tensorHomotopy_differential (hM : IsDGRightModule hA ℳ dM)
    (z : BalancedTensorProduct R A M (P →₀ A)) :
    differential hM (mQ.isDGLeftModule_rowFiniteTwistedDifferential hA) (η.tensorHomotopy ℳ z) +
        η.tensorHomotopy ℳ (differential hM (mP.isDGLeftModule_rowFiniteTwistedDifferential hA) z) =
      ν₁.tensorMap z - ν₀.tensorMap z := by
  have key : differential hM (mQ.isDGLeftModule_rowFiniteTwistedDifferential hA) ∘ₗ
        η.tensorHomotopy ℳ +
      η.tensorHomotopy ℳ ∘ₗ differential hM (mP.isDGLeftModule_rowFiniteTwistedDifferential hA) =
      ν₁.tensorMap - ν₀.tensorMap := by
    refine hom_ext fun α g ↦ ?_
    simpa only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      RowFiniteContinuationCocycle.tensorMap_tmul, LinearMap.restrictScalars_apply,
      tensorHomotopy] using
      (tmul_sub_tmul_eq_add_koszulMapRight hM.isHomogeneous
        (rowFiniteSignedMap_smul (𝒜 := 𝒜) η.h)
        (g₁ := (Finsupp.linearCombination A ν₁.ν).restrictScalars R)
        (g₂ := (Finsupp.linearCombination A ν₀.ν).restrictScalars R)
        (fun g ↦ (η.rowFiniteSignedMap_differential hA g).symm)
        (fun hm x ↦ by
          rw [differential_tmul_of_mem hM _ hm, Units.smul_def, ← Int.cast_smul_eq_zsmul R])
        (fun hm x ↦ by
          rw [differential_tmul_of_mem hM _ hm, Units.smul_def, ← Int.cast_smul_eq_zsmul R])
        α g).symm
  exact LinearMap.congr_fun key z

variable (ℳ) in
/-- The chain homotopy on finite-support coefficient vectors, transported from the tensored
homotopy rows along the free-module tensor identification. -/
def coefficientHomotopy : (P →₀ M) →ₗ[R] (Q →₀ M) :=
  (finsuppScalarRight R A M Q).toLinearMap ∘ₗ η.tensorHomotopy ℳ ∘ₗ
    (finsuppScalarRight R A M P).symm.toLinearMap

/-- The coefficient homotopy is the tensored homotopy under the tensor identification. -/
@[simp]
theorem coefficientHomotopy_finsuppScalarRight (z : BalancedTensorProduct R A M (P →₀ A)) :
    η.coefficientHomotopy ℳ (finsuppScalarRight R A M P z) =
      finsuppScalarRight R A M Q (η.tensorHomotopy ℳ z) := by
  simp [coefficientHomotopy]

/-- The image of an elementary coefficient vector is its homotopy row acting on the
Koszul-twisted coefficient. -/
theorem coefficientHomotopy_single (x : P) (α : M) :
    η.coefficientHomotopy ℳ (Finsupp.single x α) =
      (η.h x).sum fun y a ↦
        Finsupp.single y (op a • (InternalGrading.ofDecomposition ℳ).koszulTwist 1 α) := by
  rw [single_eq_finsuppScalarRight_tmul R A M P x α, coefficientHomotopy_finsuppScalarRight,
    tensorHomotopy_tmul, rowFiniteSignedMap_single_one, finsuppScalarRight_tmul]

/-- The entry formula for an elementary coefficient vector:
`H (α ⊗ x) y = (-1)^|α| α · h x y`, with the sign given by the Koszul twist. -/
@[simp]
theorem coefficientHomotopy_single_apply (x : P) (α : M) (y : Q) :
    η.coefficientHomotopy ℳ (Finsupp.single x α) y =
      op (η.h x y) • (InternalGrading.ofDecomposition ℳ).koszulTwist 1 α := by
  rw [single_eq_finsuppScalarRight_tmul R A M P x α, coefficientHomotopy_finsuppScalarRight,
    tensorHomotopy_tmul, rowFiniteSignedMap_single_one, finsuppScalarRight_tmul_apply]

/-- The coefficient homotopy lowers total degree by one. -/
theorem coefficientHomotopy_mem_totalGrading {n : ℤ} {f : P →₀ M}
    (hf : f ∈ rowFiniteTotalGrading ℳ indP n) :
    η.coefficientHomotopy ℳ f ∈ rowFiniteTotalGrading ℳ indQ (n - 1) := by
  classical
  rw [mem_rowFiniteTotalGrading_iff] at hf ⊢
  intro y
  rw [← Finsupp.sum_single f, Finsupp.sum, map_sum, _root_.sum_apply]
  simp only [coefficientHomotopy_single_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have hε : (InternalGrading.ofDecomposition ℳ).koszulTwist 1 (f x) ∈ ℳ (n + indP x) := by
    rw [koszulTwist_one_eq_negOnePow_smul (R := R) (hf x)]
    exact Submodule.smul_of_tower_mem _ _ (hf x)
  have := op_smul_mem_of_mem_graded (η.mem_graded x y) hε
  convert this using 2; ring

/-- A row-finite parametrized cocycle whose homotopy rows at the generators of `s` are carried by
`t` has a coefficient homotopy sending coefficient vectors carried by `s` to coefficient vectors
carried by `t`. -/
theorem coefficientHomotopy_mem_supported {s : Set P} {t : Set Q}
    (hη : ∀ x ∈ s, η.h x ∈ Finsupp.supported A A t) {f : P →₀ M}
    (hf : f ∈ Finsupp.supported M R s) :
    η.coefficientHomotopy ℳ f ∈ Finsupp.supported M R t := by
  rw [← Finsupp.sum_single f, map_finsuppSum]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  dsimp only
  rw [coefficientHomotopy_single]
  exact Submodule.sum_mem _ fun y hy ↦ Finsupp.single_mem_supported R _
    ((Finsupp.mem_supported A _).1 (hη x ((Finsupp.mem_supported R f).1 hf hx)) hy)

/-- A row-finite parametrized cocycle with no entries raising the index by more than `s` has a
coefficient homotopy raising the index filtration by at most `s`: it sends the vectors carried by
generators of index at most `p` to vectors carried by generators of index at most `p + s`. -/
theorem coefficientHomotopy_mem_rowFiniteIndexFiltration {s : ℤ}
    (hη : ∀ x y, indP x + s < indQ y → η.h x y = 0) {p : ℤ} {f : P →₀ M}
    (hf : f ∈ rowFiniteIndexFiltration (R := R) indP p) :
    η.coefficientHomotopy ℳ f ∈ rowFiniteIndexFiltration (R := R) indQ (p + s) := by
  rw [rowFiniteIndexFiltration_eq_supported] at hf ⊢
  refine η.coefficientHomotopy_mem_supported (fun x hx ↦ (Finsupp.mem_supported' A _).2
    fun y hy ↦ hη x y ?_) hf
  have hx' : indP x ≤ p := hx
  have hy' : p + s < indQ y := not_le.1 hy
  omega

/-- **The chain homotopy with DG right coefficients.** The coefficient homotopy of a
row-finite parametrized cocycle satisfies `D ∘ H + H ∘ D = Ψ¹ - Ψ⁰` on finite-support
coefficient vectors, for an arbitrary graded basis. -/
theorem coefficientHomotopy_differential (hM : IsDGRightModule hA ℳ dM) (f : P →₀ M) :
    mQ.coefficientDifferential hM (η.coefficientHomotopy ℳ f) +
        η.coefficientHomotopy ℳ (mP.coefficientDifferential hM f) =
      ν₁.coefficientMap f - ν₀.coefficientMap f := by
  rw [← (finsuppScalarRight R A M P).apply_symm_apply f,
    coefficientHomotopy_finsuppScalarRight, mQ.coefficientDifferential_finsuppScalarRight,
    mP.coefficientDifferential_finsuppScalarRight, coefficientHomotopy_finsuppScalarRight,
    RowFiniteContinuationCocycle.coefficientMap_finsuppScalarRight,
    RowFiniteContinuationCocycle.coefficientMap_finsuppScalarRight, ← map_add, ← map_sub,
    η.tensorHomotopy_differential hM]

/-- For finite bases, the actual finite-support/function equivalence recovers the original
homotopy map, with the same right action and Koszul sign. -/
theorem linearEquivFunOnFinite_coefficientHomotopy [Fintype P] [Finite Q] (f : P →₀ M) :
    Finsupp.linearEquivFunOnFinite R M Q (η.coefficientHomotopy ℳ f) =
      homotopyMap (fun x y ↦ η.h x y) ℳ (Finsupp.linearEquivFunOnFinite R M P f) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x α =>
    rw [Finsupp.linearEquivFunOnFinite_single]
    ext y
    simp [Pi.single_apply, apply_ite]

end Coefficients

end RowFiniteParametrizedCocycle

/-- For finite bases the signed extension is precisely the original homotopy map, with
regular algebra coefficients, through the actual finite-support/function equivalence. -/
theorem linearEquivFunOnFinite_rowFiniteSignedMap [Fintype P] [Finite Q]
    (h : P → Q →₀ A) (f : P →₀ A) :
    Finsupp.linearEquivFunOnFinite R A Q (rowFiniteSignedMap (𝒜 := 𝒜) h f) =
      homotopyMap (fun x y ↦ h x y) 𝒜 (Finsupp.linearEquivFunOnFinite R A P f) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single x a =>
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous q a =>
      rw [rowFiniteSignedMap_single h x a.property, Finsupp.linearEquivFunOnFinite_single]
      ext y
      simp [homotopyMap_single_apply _ x a.property, MulOpposite.smul_eq_mul_unop]
    | add a b ha hb => simp only [Finsupp.single_add, map_add, ha, hb]

namespace ParametrizedCocycle

variable [Fintype P] [Fintype Q]
  {mP : TwistingCocycle 𝒜 d P indP} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {ν₀ ν₁ : ContinuationCocycle mP mQ}

/-- Regard a finite parametrized cocycle as finite homotopy rows on the row-finite modules. -/
def toRowFinite (η : ParametrizedCocycle ν₀ ν₁) :
    RowFiniteParametrizedCocycle ν₀.toRowFinite ν₁.toRowFinite where
  h x := (Finsupp.linearEquivFunOnFinite R A Q).symm (η.h x)
  mem_graded := η.mem_graded
  parametrized x := by
    apply (RowFiniteParametrizedCocycle.parametrized_iff _ η.mem_graded x).mpr
    ext y
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      _root_.add_apply, _root_.sub_apply, Finsupp.sum_apply, _root_.smul_apply, smul_eq_mul]
    rw [Finsupp.sum_fintype _ _ (by intro z; simp),
      Finsupp.sum_fintype _ _ (by intro z; simp)]
    simpa only [ContinuationCocycle.toRowFinite_ν, TwistingCocycle.toRowFinite_m,
      Finsupp.linearEquivFunOnFinite_symm_apply] using η.parametrized x y

@[simp]
theorem toRowFinite_h (η : ParametrizedCocycle ν₀ ν₁) (x : P) (y : Q) :
    η.toRowFinite.h x y = η.h x y := (rfl)

/-- **A row-finite parametrized cocycle on finite bases, as a parametrized cocycle.** The homotopy
rows of a row-finite parametrized cocycle `η` between `ν₀'` and `ν₁'` are the entries of a
parametrized cocycle between the finite continuation cocycles `ν₀` and `ν₁`, whenever the twisting
cocycles and the continuation cocycles have the same entries as their row-finite counterparts.
This is the converse of `toRowFinite`, stated entrywise so that it applies to row-finite cocycles
that agree with row-finite forms only up to equations, such as those of Brown models. -/
def ofRowFinite {mP' : RowFiniteTwistingCocycle 𝒜 d P indP}
    {mQ' : RowFiniteTwistingCocycle 𝒜 d Q indQ} {ν₀' ν₁' : RowFiniteContinuationCocycle mP' mQ'}
    (η : RowFiniteParametrizedCocycle ν₀' ν₁') (hP : ∀ x y, mP'.m x y = mP.m x y)
    (hQ : ∀ x y, mQ'.m x y = mQ.m x y) (h₀ : ∀ x y, ν₀'.ν x y = ν₀.ν x y)
    (h₁ : ∀ x y, ν₁'.ν x y = ν₁.ν x y) : ParametrizedCocycle ν₀ ν₁ where
  h x y := η.h x y
  mem_graded := η.mem_graded
  parametrized x y := by
    have h := congrArg (· y)
      ((RowFiniteParametrizedCocycle.parametrized_iff _ η.mem_graded x).mp (η.parametrized x))
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, _root_.add_apply,
      _root_.sub_apply, Finsupp.sum_apply, _root_.smul_apply, smul_eq_mul] at h
    rw [Finsupp.sum_fintype _ _ (by intro z; simp),
      Finsupp.sum_fintype _ _ (by intro z; simp)] at h
    simpa only [hP, hQ, h₀, h₁] using h

@[simp]
theorem ofRowFinite_h {mP' : RowFiniteTwistingCocycle 𝒜 d P indP}
    {mQ' : RowFiniteTwistingCocycle 𝒜 d Q indQ} {ν₀' ν₁' : RowFiniteContinuationCocycle mP' mQ'}
    (η : RowFiniteParametrizedCocycle ν₀' ν₁') (hP : ∀ x y, mP'.m x y = mP.m x y)
    (hQ : ∀ x y, mQ'.m x y = mQ.m x y) (h₀ : ∀ x y, ν₀'.ν x y = ν₀.ν x y)
    (h₁ : ∀ x y, ν₁'.ν x y = ν₁.ν x y) (x : P) (y : Q) :
    (ofRowFinite η hP hQ h₀ h₁).h x y = η.h x y := (rfl)

end ParametrizedCocycle

end TauCeti
