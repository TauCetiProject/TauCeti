/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Continuation
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Parametrized cocycles and the chain homotopy between continuation maps

A **parametrized cocycle** between two continuation cocycles `ν₀ ν₁ : mP → mQ` (the source's
Definition 1.11) is a matrix `h x y ∈ 𝒜 (indQ y - ind x - 1)` with
`d (h x y) = ν₁ x y - ν₀ x y + Σ_z (-1) ^ (ind x - ind z) • (mP x z * h z y)
  + Σ_z (-1) ^ (ind x - indQ z) • (h x z * mQ z y)`.
It induces, for every differential graded right module `(ℳ, dM)`, the map
`homotopyMap h ℳ : ℳ ⊗ ⟨P⟩ → ℳ ⊗ ⟨Q⟩`, `𝔥 (α ⊗ x) = (-1) ^ |α| Σ_y (α · h x y) ⊗ y`, which lowers
the total degree by one and is a **chain homotopy** between the two continuation maps:
`Ψ¹ - Ψ⁰ = D⁻ ∘ 𝔥 + 𝔥 ∘ D⁺` (`homotopyMap_twistedDifferential`).  So homotopic continuation
cocycles induce chain homotopic continuation maps.

As in `TauCeti.Algebra.Homology.DG.Twisted.Continuation`, the map is defined for any matrix, the
theorems take the degree and parametrized equations as hypotheses, and the bundled
`ParametrizedCocycle` comes last.  The Koszul sign `(-1) ^ |α|` is the Koszul twist of parameter
one of `TauCeti.Algebra.Homology.DG.Twisted.Complex`.

## Main definitions

* `TauCeti.homotopyMap h ℳ`: the map `(P → M) →ₗ[R] (Q → M)` of a matrix `h`.
* `TauCeti.ParametrizedCocycle ν₀ ν₁`: parametrized cocycles between continuation cocycles, and
  `TauCeti.ParametrizedCocycle.ofEq`: the zero parametrized cocycle between equal ones.
* `TauCeti.ParametrizedCocycle.congr`: a parametrized cocycle read between continuation cocycles
  with the same entries, over twisting cocycles with the same entries.
* `TauCeti.ParametrizedCocycle.symm`, `TauCeti.ParametrizedCocycle.trans`: parametrized cocycles
  reverse and compose, so being joined by one is an equivalence relation.
* `TauCeti.ParametrizedCocycle.compRight`, `TauCeti.ParametrizedCocycle.compLeft`: parametrized
  cocycles compose with continuation cocycles on either side.

## Main results

* `TauCeti.homotopyMap_mem_twistedTotalGrading`: the homotopy map lowers the total degree by one.
* `TauCeti.parametrized_iff_map`: the parametrized equation in matrix form,
  `d h = ν₁ - ν₀ + τ(mP) h + τ(h) mQ` with the sign twist `τ`.
* `TauCeti.homotopyMap_twistedDifferential`: the chain homotopy identity
  `Ψ¹ - Ψ⁰ = D⁻ ∘ 𝔥 + 𝔥 ∘ D⁺` for a differential graded right module.
* `TauCeti.homotopyMap_mem_twistedIndexFiltration`,
  `TauCeti.ParametrizedCocycle.h_eq_zero_of_add_one_lt_of_nonpos`: over an algebra concentrated in
  degrees `≤ 0`, the homotopy map raises the index filtration by at most one.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 1.11.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3–4.
-/

public section

open DirectSum MulOpposite

namespace TauCeti

universe uR uA uM uP uQ uS uT

section Map

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Semiring A]
  {P : Type uP} {Q : Type uQ} [Fintype P]
  [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]

/-- The map `ℳ ⊗ ⟨P⟩ → ℳ ⊗ ⟨Q⟩` of a matrix `h : P → Q → A` with the Koszul sign, on the models
`P → M` and `Q → M`: its `y`-component is `(𝔥 f) y = Σ_x op (h x y) • ε (f x)`, where `ε` is the
Koszul twist of parameter one, so that on a homogeneous elementary tensor
`𝔥 (α ⊗ x) = (-1) ^ |α| Σ_y (α · h x y) ⊗ y` (`homotopyMap_single`). -/
noncomputable def homotopyMap (h : P → Q → A) (ℳ : ℤ → Submodule R M)
    [DirectSum.Decomposition ℳ] : (P → M) →ₗ[R] (Q → M) where
  toFun f y := ∑ x, op (h x y) • (InternalGrading.ofDecomposition ℳ).koszulTwist 1 (f x)
  map_add' f g := by
    funext y
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum, smul_comm r]

variable (h : P → Q → A) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]

@[simp]
theorem homotopyMap_apply (f : P → M) (y : Q) :
    homotopyMap h ℳ f y =
      ∑ x, op (h x y) • (InternalGrading.ofDecomposition ℳ).koszulTwist 1 (f x) :=
  (rfl)

end Map

section Single

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [Semiring A]
  {P : Type uP} {Q : Type uQ} [Fintype P]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  (h : P → Q → A) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]

/-- The `y`-component of the homotopy map of a homogeneous elementary tensor `α ⊗ x`, with `α` of
degree `q`. -/
theorem homotopyMap_single_apply [DecidableEq P] (x : P) {q : ℤ} {α : M} (hα : α ∈ ℳ q) (y : Q) :
    homotopyMap h ℳ (Pi.single x α) y = q.negOnePow • (op (h x y) • α) := by
  -- The Koszul twist of parameter one acts on `α` by the `ℤˣ`-scalar `q.negOnePow`.
  have hα' : α ∈ (InternalGrading.ofDecomposition ℳ).piece q := by
    rwa [InternalGrading.ofDecomposition_piece]
  have hε : (InternalGrading.ofDecomposition ℳ).koszulTwist 1 α = q.negOnePow • α := by
    rw [InternalGrading.koszulTwist_one_apply_of_mem _ hα',
      negOnePow_smul_eq_negOnePowCast_smul (R := R), negOnePowCast_eq_intCast]
  simp only [homotopyMap_apply, Pi.single_apply, apply_ite, map_zero, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hε, smul_comm (op (h x y)) q.negOnePow]

/-- The homotopy map of a homogeneous elementary tensor:
`𝔥 (α ⊗ x) = (-1) ^ |α| Σ_y (α · h x y) ⊗ y`. -/
theorem homotopyMap_single [Fintype Q] [DecidableEq P] [DecidableEq Q] (x : P) {q : ℤ} {α : M}
    (hα : α ∈ ℳ q) :
    homotopyMap h ℳ (Pi.single x α) = ∑ y, Pi.single y (q.negOnePow • (op (h x y) • α)) := by
  funext y'
  rw [homotopyMap_single_apply h x hα, Finset.sum_apply]
  simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Single

section Properties

variable {R : Type uR} {A : Type uA} {M : Type uM}
  {P : Type uP} {Q : Type uQ} {ind : P → ℤ} {indQ : Q → ℤ}
  [Fintype P] (h : P → Q → A)

section Homogeneity

variable [CommRing R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- The homotopy map of a matrix with homogeneous entries of degree `indQ y - ind x - 1` lowers
the total degree by one. -/
theorem homotopyMap_mem_twistedTotalGrading (hh : ∀ x y, h x y ∈ 𝒜 (indQ y - ind x - 1))
    {n : ℤ} {f : P → M} (hf : f ∈ twistedTotalGrading ℳ ind n) :
    homotopyMap h ℳ f ∈ twistedTotalGrading ℳ indQ (n - 1) := by
  rw [mem_twistedTotalGrading_iff] at hf ⊢
  intro y
  rw [homotopyMap_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have hfx : f x ∈ (InternalGrading.ofDecomposition ℳ).piece (n + ind x) := by
    rw [InternalGrading.ofDecomposition_piece]
    exact hf x
  have hε : (InternalGrading.ofDecomposition ℳ).koszulTwist 1 (f x) ∈ ℳ (n + ind x) := by
    have := InternalGrading.koszulTwist_mem_piece _ hfx 1
    rwa [InternalGrading.ofDecomposition_piece] at this
  have := op_smul_mem_of_mem_graded (ℳ := ℳ) (hh x y) hε
  convert this using 2
  ring

end Homogeneity

section Filtration

variable [CommRing R] [Semiring A] [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M]
  [SMulCommClass R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]

/-- The homotopy map of a matrix with no entries raising the index by more than `s` raises the
index filtration by at most `s`: it sends families supported in indices `≤ p` to families
supported in indices `≤ p + s`. -/
theorem homotopyMap_mem_twistedIndexFiltration {s : ℤ} (hh : ∀ x y, ind x + s < indQ y → h x y = 0)
    {p : ℤ} {f : P → M} (hf : f ∈ twistedIndexFiltration (R := R) ind p) :
    homotopyMap h ℳ f ∈ twistedIndexFiltration (R := R) indQ (p + s) := by
  rw [mem_twistedIndexFiltration_iff] at hf ⊢
  intro y hy
  rw [homotopyMap_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases le_or_gt (ind x) p with hx | hx
  · rw [hh x y (by omega), MulOpposite.op_zero, zero_smul]
  · rw [hf x hx, map_zero, smul_zero]

end Filtration

variable [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Fintype Q]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 d}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  (mP : P → P → A) (mQ : Q → Q → A) (ν₀ ν₁ : P → Q → A) (dM : M →ₗ[R] M)

/-- **The chain homotopy identity**: for a matrix `h` with homogeneous entries which satisfies the
parametrized equation between the continuation cocycles `ν₀` and `ν₁`, and a differential graded
right module `(ℳ, dM)`, `Ψ¹ - Ψ⁰ = D⁻ ∘ 𝔥 + 𝔥 ∘ D⁺`. -/
theorem homotopyMap_twistedDifferential (hh : ∀ x y, h x y ∈ 𝒜 (indQ y - ind x - 1))
    (hm : ∀ x y, mP x y ∈ 𝒜 (ind y - ind x + 1))
    (hp : ∀ x y, d (h x y) = ν₁ x y - ν₀ x y + ∑ z, (ind x - ind z).negOnePow • (mP x z * h z y) +
      ∑ z, (ind x - indQ z).negOnePow • (h x z * mQ z y))
    (hM : IsDGRightModule hA ℳ dM) (f : P → M) :
    continuationMap R M ν₁ f - continuationMap R M ν₀ f =
      twistedDifferential mQ ℳ dM (homotopyMap h ℳ f) +
        homotopyMap h ℳ (twistedDifferential mP ℳ dM f) := by
  classical
  suffices key : ∀ (x : P) {q : ℤ} {α : M}, α ∈ ℳ q →
      continuationMap R M ν₁ (Pi.single x α) - continuationMap R M ν₀ (Pi.single x α) =
        twistedDifferential mQ ℳ dM (homotopyMap h ℳ (Pi.single x α)) +
          homotopyMap h ℳ (twistedDifferential mP ℳ dM (Pi.single x α)) by
    have hlin : continuationMap R M ν₁ - continuationMap R M ν₀ =
        twistedDifferential mQ ℳ dM ∘ₗ homotopyMap h ℳ +
          homotopyMap h ℳ ∘ₗ twistedDifferential mP ℳ dM :=
      LinearMap.pi_ext_of_decomposition ℳ fun x q α hα ↦ by simpa using key x hα
    simpa using LinearMap.congr_fun hlin f
  intro x q α hα
  funext w
  have hγ : ∀ y, q.negOnePow • (op (h x y) • α) ∈ ℳ (q + (indQ y - ind x - 1)) := fun y ↦
    Submodule.smul_of_tower_mem _ _ (op_smul_mem_of_mem_graded (hh x y) hα)
  have hδ : ∀ z, q.negOnePow • (op (mP x z) • α) ∈ ℳ (q + (ind z - ind x + 1)) := fun z ↦
    Submodule.smul_of_tower_mem _ _ (op_smul_mem_of_mem_graded (hm x z) hα)
  -- The two continuation maps.
  have hL : (continuationMap R M ν₁ (Pi.single x α) - continuationMap R M ν₀ (Pi.single x α)) w =
      op (ν₁ x w) • α - op (ν₀ x w) • α := by
    simp only [Pi.sub_apply, continuationMap_single_apply]
  -- `D⁻ ∘ 𝔥`.
  have hR₁ : twistedDifferential mQ ℳ dM (homotopyMap h ℳ (Pi.single x α)) w =
      dM (q.negOnePow • (op (h x w) • α)) +
        ∑ y, (q + (indQ y - ind x - 1)).negOnePow •
          (op (mQ y w) • (q.negOnePow • (op (h x y) • α))) := by
    rw [homotopyMap_single h x hα, map_sum, Finset.sum_apply]
    simp only [fun y ↦ twistedDifferential_single_apply mQ dM y w (hγ y), Finset.sum_add_distrib,
      Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- `𝔥 ∘ D⁺`.
  have hR₂ : homotopyMap h ℳ (twistedDifferential mP ℳ dM (Pi.single x α)) w =
      (q + 1).negOnePow • (op (h x w) • dM α) +
        ∑ z, (q + (ind z - ind x + 1)).negOnePow •
          (op (h z w) • (q.negOnePow • (op (mP x z) • α))) := by
    rw [twistedDifferential_single mP dM x hα, map_add, map_sum, Pi.add_apply, Finset.sum_apply,
      homotopyMap_single_apply h x (hM.isHomogeneous.map_mem hα) w]
    simp only [fun z ↦ homotopyMap_single_apply h z (hδ z) w]
  set SQ := ∑ y, (ind x - indQ y).negOnePow • (op (h x y * mQ y w) • α) with hSQ_def
  set SP := ∑ z, (ind x - ind z).negOnePow • (op (mP x z * h z w) • α) with hSP_def
  have hSQ : ∑ y, (q + (indQ y - ind x - 1)).negOnePow •
      (op (mQ y w) • (q.negOnePow • (op (h x y) • α))) = -SQ := by
    rw [hSQ_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦
      negOnePow_smul_op_smul_negOnePow_smul_op_smul ⟨-1, by ring⟩ _ _ α
  have hSP : ∑ z, (q + (ind z - ind x + 1)).negOnePow •
      (op (h z w) • (q.negOnePow • (op (mP x z) • α))) = -SP := by
    rw [hSP_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun z _ ↦
      negOnePow_smul_op_smul_negOnePow_smul_op_smul ⟨0, by ring⟩ _ _ α
  have hd : dM (q.negOnePow • (op (h x w) • α)) =
      q.negOnePow • (op (h x w) • dM α) + op (d (h x w)) • α := by
    rw [LinearMap.map_smul_of_tower, hM.leibniz hα (h x w), smul_add, smul_smul, Int.units_mul_self,
      one_smul]
  have hq : (q + 1).negOnePow • (op (h x w) • dM α) = -(q.negOnePow • (op (h x w) • dM α)) := by
    rw [Int.negOnePow_succ, Units.neg_smul]
  have hdh : op (d (h x w)) • α = (op (ν₁ x w) • α - op (ν₀ x w) • α) + SP + SQ := by
    rw [hp x w, op_add, op_add, op_sub, add_smul, add_smul, sub_smul, Finset.op_sum, Finset.op_sum,
      Finset.sum_smul, Finset.sum_smul]
    simp only [op_smul]
    simp only [smul_assoc, hSP_def, hSQ_def]
  rw [Pi.add_apply, hL, hR₁, hR₂, hSQ, hSP, hd, hq, hdh]
  abel

end Properties

/-! ### The matrix form of the parametrized equation -/

section MatrixForm

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P : Type uP} {Q : Type uQ} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  {d : A →ₗ[R] A}

/-- The parametrized equation, in matrix form: `d h = ν₁ - ν₀ + τ(mP) h + τ(h) mQ`, where `τ` is
the sign twist `Matrix.signTwist`. -/
theorem parametrized_iff_map (h ν₀ ν₁ : Matrix P Q A) (mP : Matrix P P A) (mQ : Matrix Q Q A) :
    (∀ x y, d (h x y) = ν₁ x y - ν₀ x y +
      ∑ z, (ind x - ind z).negOnePow • (mP x z * h z y) +
      ∑ z, (ind x - indQ z).negOnePow • (h x z * mQ z y)) ↔
      h.map d = ν₁ - ν₀ + mP.signTwist ind ind * h + h.signTwist ind indQ * mQ := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  have hsign : ∀ z, (ind x - ind z).negOnePow = (ind z - ind x).negOnePow := fun z ↦ by
    rw [← neg_sub, Int.negOnePow_neg]
  have hsign' : ∀ z, (ind x - indQ z).negOnePow = (indQ z - ind x).negOnePow := fun z ↦ by
    rw [← neg_sub, Int.negOnePow_neg]
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.signTwist_apply, smul_mul_assoc, hsign, hsign']

end MatrixForm

/-! ### Parametrized cocycles -/

section Cocycle

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  {P : Type uP} {Q : Type uQ} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A}
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}

/-- A **parametrized cocycle** between two continuation cocycles `ν₀` and `ν₁` (the source's
Definition 1.11): a matrix `h x y ∈ 𝒜 (indQ y - ind x - 1)` with
`d (h x y) = ν₁ x y - ν₀ x y + Σ_z (-1) ^ (ind x - ind z) • (mP x z * h z y)
  + Σ_z (-1) ^ (ind x - indQ z) • (h x z * mQ z y)`. -/
structure ParametrizedCocycle (ν₀ ν₁ : ContinuationCocycle mP mQ) where
  /-- The entries of the parametrized cocycle. -/
  h : P → Q → A
  /-- The entry `h x y` has cohomological degree `indQ y - ind x - 1`. -/
  mem_graded : ∀ x y, h x y ∈ 𝒜 (indQ y - ind x - 1)
  /-- The parametrized equation. -/
  parametrized : ∀ x y, d (h x y) = ν₁.ν x y - ν₀.ν x y +
    ∑ z, (ind x - ind z).negOnePow • (mP.m x z * h z y) +
    ∑ z, (ind x - indQ z).negOnePow • (h x z * mQ.m z y)

namespace ParametrizedCocycle

variable {ν₀ ν₁ : ContinuationCocycle mP mQ}

@[ext]
theorem ext {η₁ η₂ : ParametrizedCocycle ν₀ ν₁}
    (h : ∀ x y, η₁.h x y = η₂.h x y) : η₁ = η₂ := by
  obtain ⟨h₁, _, _⟩ := η₁
  obtain ⟨h₂, _, _⟩ := η₂
  obtain rfl : h₁ = h₂ := funext fun x ↦ funext fun y ↦ h x y
  rfl

/-- The zero matrix is a parametrized cocycle between equal continuation cocycles. -/
def ofEq (hν : ν₀ = ν₁) : ParametrizedCocycle ν₀ ν₁ where
  h := 0
  mem_graded _ _ := zero_mem _
  parametrized x y := by
    subst hν
    simp

@[simp]
theorem ofEq_h (hν : ν₀ = ν₁) : (ofEq hν).h = 0 :=
  (rfl)

/-- A parametrized cocycle between `ν₀` and `ν₁`, read as one between continuation cocycles `ν₀'`
and `ν₁'` with the same entries, over twisting cocycles with the same entries. The entries of the
two pairs of continuation cocycles need only agree as matrices, so this applies when the twisting
cocycles in their types are not syntactically equal. -/
def congr {mP' : TwistingCocycle 𝒜 d P ind} {mQ' : TwistingCocycle 𝒜 d Q indQ}
    {ν₀' ν₁' : ContinuationCocycle mP' mQ'} (η : ParametrizedCocycle ν₀ ν₁) (hP : mP.m = mP'.m)
    (hQ : mQ.m = mQ'.m) (h₀ : ν₀.ν = ν₀'.ν) (h₁ : ν₁.ν = ν₁'.ν) :
    ParametrizedCocycle ν₀' ν₁' where
  h := η.h
  mem_graded := η.mem_graded
  parametrized x y := by
    rw [← hP, ← hQ, ← h₀, ← h₁]
    exact η.parametrized x y

@[simp]
theorem congr_h {mP' : TwistingCocycle 𝒜 d P ind} {mQ' : TwistingCocycle 𝒜 d Q indQ}
    {ν₀' ν₁' : ContinuationCocycle mP' mQ'} (η : ParametrizedCocycle ν₀ ν₁) (hP : mP.m = mP'.m)
    (hQ : mQ.m = mQ'.m) (h₀ : ν₀.ν = ν₀'.ν) (h₁ : ν₁.ν = ν₁'.ν) :
    (η.congr hP hQ h₀ h₁).h = η.h :=
  (rfl)

/-- Over an algebra concentrated in cohomological degrees `≤ 0`, a parametrized cocycle has no
entries raising the index by more than one: `h x y` has degree `indQ y - ind x - 1`. -/
theorem h_eq_zero_of_add_one_lt_of_nonpos (η : ParametrizedCocycle ν₀ ν₁)
    (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) {x : P} {y : Q} (hxy : ind x + 1 < indQ y) : η.h x y = 0 := by
  have hη := η.mem_graded x y
  rw [h𝒜 _ (by omega)] at hη
  exact (Submodule.mem_bot R).1 hη

variable [GradedAlgebra 𝒜]

section Homogeneity

variable [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]

/-- The homotopy map of a parametrized cocycle lowers the total degree by one. -/
theorem homotopyMap_mem_twistedTotalGrading (η : ParametrizedCocycle ν₀ ν₁) {n : ℤ}
    {f : P → M} (hf : f ∈ twistedTotalGrading ℳ ind n) :
    homotopyMap η.h ℳ f ∈ twistedTotalGrading ℳ indQ (n - 1) :=
  TauCeti.homotopyMap_mem_twistedTotalGrading η.h η.mem_graded hf

end Homogeneity

variable [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} {hA : IsDGAlgebra 𝒜 d}

/-- **Homotopic continuation cocycles induce chain homotopic continuation maps**:
`Ψ¹ - Ψ⁰ = D⁻ ∘ 𝔥 + 𝔥 ∘ D⁺`. -/
theorem homotopyMap_twistedDifferential (η : ParametrizedCocycle ν₀ ν₁)
    (hM : IsDGRightModule hA ℳ dM) (f : P → M) :
    continuationMap R M ν₁.ν f - continuationMap R M ν₀.ν f =
      twistedDifferential mQ.m ℳ dM (homotopyMap η.h ℳ f) +
        homotopyMap η.h ℳ (twistedDifferential mP.m ℳ dM f) :=
  TauCeti.homotopyMap_twistedDifferential η.h mP.m mQ.m ν₀.ν ν₁.ν dM η.mem_graded
    mP.mem_graded η.parametrized hM f

end ParametrizedCocycle

end Cocycle

/-! ### Reversing, composing and whiskering parametrized cocycles -/

section Operations

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P : Type uP} {Q : Type uQ} {S : Type uS} {T : Type uT}
  {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ} {indT : T → ℤ}
  [Fintype P] [Fintype Q] [Fintype S] [Fintype T] {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A}
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {mS : TwistingCocycle 𝒜 d S indS} {mT : TwistingCocycle 𝒜 d T indT}

namespace ParametrizedCocycle

variable {ν₀ ν₁ ν₂ : ContinuationCocycle mP mQ}

/-- The parametrized equation of a parametrized cocycle, in matrix form. -/
theorem map_eq (η : ParametrizedCocycle ν₀ ν₁) :
    (Matrix.of η.h).map d = Matrix.of ν₁.ν - Matrix.of ν₀.ν +
      (Matrix.of mP.m).signTwist ind ind * Matrix.of η.h +
        (Matrix.of η.h).signTwist ind indQ * Matrix.of mQ.m :=
  (parametrized_iff_map _ _ _ _ _).1 η.parametrized

/-- **Parametrized cocycles reverse**: the negative of a parametrized cocycle from `ν₀` to `ν₁` is
a parametrized cocycle from `ν₁` to `ν₀`. -/
def symm (η : ParametrizedCocycle ν₀ ν₁) : ParametrizedCocycle ν₁ ν₀ where
  h := -η.h
  mem_graded x y := neg_mem (η.mem_graded x y)
  parametrized x y := by
    simp only [Pi.neg_apply, map_neg, η.parametrized x y, mul_neg, neg_mul, smul_neg,
      Finset.sum_neg_distrib]
    abel

@[simp]
theorem symm_h (η : ParametrizedCocycle ν₀ ν₁) : η.symm.h = -η.h :=
  (rfl)

/-- **Parametrized cocycles compose**: the sum of parametrized cocycles from `ν₀` to `ν₁` and from
`ν₁` to `ν₂` is a parametrized cocycle from `ν₀` to `ν₂`. -/
def trans (η₁ : ParametrizedCocycle ν₀ ν₁) (η₂ : ParametrizedCocycle ν₁ ν₂) :
    ParametrizedCocycle ν₀ ν₂ where
  h := η₁.h + η₂.h
  mem_graded x y := add_mem (η₁.mem_graded x y) (η₂.mem_graded x y)
  parametrized x y := by
    simp only [Pi.add_apply, map_add, η₁.parametrized x y, η₂.parametrized x y, mul_add, add_mul,
      smul_add, Finset.sum_add_distrib]
    abel

@[simp]
theorem trans_h (η₁ : ParametrizedCocycle ν₀ ν₁) (η₂ : ParametrizedCocycle ν₁ ν₂) :
    (η₁.trans η₂).h = η₁.h + η₂.h :=
  (rfl)

variable [GradedAlgebra 𝒜] (hA : IsDGAlgebra 𝒜 d)

/-- **Composing on the right with a continuation cocycle**: a parametrized cocycle `η` from `ν₀`
to `ν₁` gives the parametrized cocycle `η μ` from `ν₀ μ` to `ν₁ μ`. -/
def compRight (η : ParametrizedCocycle ν₀ ν₁) (μ : ContinuationCocycle mQ mS) :
    ParametrizedCocycle (ν₀.comp hA μ) (ν₁.comp hA μ) where
  h := Matrix.of η.h * Matrix.of μ.ν
  mem_graded x y := by
    rw [sub_sub]
    exact matMul_mem_graded (ind := fun x ↦ ind x + 1) η.h μ.ν
      (fun x y ↦ by rw [← sub_sub]; exact η.mem_graded x y) μ.mem_graded x y
  parametrized := by
    refine (parametrized_iff_map (d := d) (ind := ind) (indQ := indS)
      (Matrix.of η.h * Matrix.of μ.ν) (ν₀.comp hA μ).ν (ν₁.comp hA μ).ν
      (Matrix.of mP.m) (Matrix.of mS.m)).2 ?_
    have hshift : (Matrix.of η.h).signTwist (fun x ↦ ind x + 1) indQ =
        -(Matrix.of η.h).signTwist ind indQ := by
      ext x y
      rw [Matrix.signTwist_apply, Matrix.neg_apply, Matrix.signTwist_apply,
        Int.negOnePow_eq_neg_of_odd_sub (b := indQ y - ind x) ⟨-1, by ring⟩, Units.neg_smul]
    rw [hA.map_mul_matrix_of_mem (f := fun x ↦ ind x + 1) (g := indQ)
        (fun x y ↦ by rw [← sub_sub]; exact η.mem_graded x y), η.map_eq,
      (continuation_iff_map (Matrix.of μ.ν) (Matrix.of mQ.m) (Matrix.of mS.m)).1 μ.continuation,
      hshift, ContinuationCocycle.comp_ν, ContinuationCocycle.comp_ν,
      Matrix.signTwist_mul _ _ ind indQ indS]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc]
    abel

@[simp]
theorem compRight_h (η : ParametrizedCocycle ν₀ ν₁) (μ : ContinuationCocycle mQ mS) :
    (η.compRight hA μ).h = Matrix.of η.h * Matrix.of μ.ν :=
  (rfl)

/-- **Composing on the left with a continuation cocycle**: a parametrized cocycle `η` from `ν₀` to
`ν₁` gives the parametrized cocycle `τ(μ) η` from `μ ν₀` to `μ ν₁`, where `τ` is the sign twist. -/
def compLeft (η : ParametrizedCocycle ν₀ ν₁) (μ : ContinuationCocycle mT mP) :
    ParametrizedCocycle (μ.comp hA ν₀) (μ.comp hA ν₁) where
  h := (Matrix.of μ.ν).signTwist indT ind * Matrix.of η.h
  mem_graded x y := by
    rw [sub_right_comm]
    exact matMul_mem_graded (indS := fun y ↦ indQ y - 1) _ η.h
      (Matrix.signTwist_apply_mem (F := Matrix.of μ.ν) μ.mem_graded)
      (fun w y ↦ by rw [sub_right_comm]; exact η.mem_graded w y) x y
  parametrized := by
    refine (parametrized_iff_map (d := d) (ind := indT) (indQ := indQ)
      ((Matrix.of μ.ν).signTwist indT ind * Matrix.of η.h) (μ.comp hA ν₀).ν (μ.comp hA ν₁).ν
      (Matrix.of mT.m) (Matrix.of mQ.m)).2 ?_
    rw [hA.map_mul_matrix_of_mem (f := indT) (g := ind)
        (Matrix.signTwist_apply_mem (F := Matrix.of μ.ν) μ.mem_graded),
      Matrix.signTwist_signTwist, Matrix.map_signTwist,
      (continuation_iff_map (Matrix.of μ.ν) (Matrix.of mT.m) (Matrix.of mP.m)).1 μ.continuation,
      Matrix.signTwist_sub, Matrix.signTwist_mul (Matrix.of mT.m) (Matrix.of μ.ν) indT indT ind,
      Matrix.signTwist_mul ((Matrix.of μ.ν).signTwist indT ind) (Matrix.of mP.m) indT ind ind,
      Matrix.signTwist_signTwist, η.map_eq, ContinuationCocycle.comp_ν, ContinuationCocycle.comp_ν,
      Matrix.signTwist_mul ((Matrix.of μ.ν).signTwist indT ind) (Matrix.of η.h) indT ind indQ,
      Matrix.signTwist_signTwist]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    abel

@[simp]
theorem compLeft_h (η : ParametrizedCocycle ν₀ ν₁) (μ : ContinuationCocycle mT mP) :
    (η.compLeft hA μ).h = (Matrix.of μ.ν).signTwist indT ind * Matrix.of η.h :=
  (rfl)

end ParametrizedCocycle

end Operations

end TauCeti
