/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Graded
public import TauCeti.Algebra.Vertex.FieldDegree
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Separation
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.NormNum

/-!
# Vertex operator algebras on an existing native state space

A graded vertex operator algebra has an internal integer grading with finite-dimensional
pieces, bounded below, and a conformal state whose modes implement Virasoro symmetry,
weight and translation. The CFT extension additionally has only the vacuum line in degree
zero and no negative degrees. Both structures retain the native formal vertex algebra on
the same state space, hence its full Borcherds identity and its adjoint weak module.

The mathematical fields and the two-layer distinction follow Fedor Popov's
`VOA/Core/VertexOperatorAlgebra.lean`, revision faedf8eb9e3fe275d3ac09e645aac694e496e965.
General graded VOAs follow Frenkel–Lepowsky–Meurman, Section 8.10, and
Lepowsky–Li, Definition 3.1.22, as cited by the source. CFT type follows Gannon,
Definition 5.1.3(b), page 318. Leonardo Rastelli supplied the informal mathematics.
Native fields and their full identities
replace the source formal-distribution interface.

All VOA bundles require characteristic zero. On a subsingleton state space the central charge
is normalized to zero. The graded constructor retains its supplied charge on nontrivial
carriers, preserves the entire graded parent, and applies this zero-carrier normalization.
Formal vertex data, integer grading and the conformal state determine the normalized bundle.
-/

public section
open scoped VertexOperator

namespace TauCeti

variable (K V : Type*) [Field K] [charZeroK : CharZero K] [AddCommGroup V] [Module K V]

/-- A characteristic-zero integer-graded VOA, with finite pieces and a grading bounded below.
The central charge is normalized on subsingleton carriers. -/
structure VertexOperatorAlgebraAxioms (K V : Type*) [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] extends FormalVertexAxioms K V where
  /-- The integer weight spaces on the existing state space. -/
  grading : ℤ → Submodule K V
  /-- Every state has a unique finite homogeneous decomposition. -/
  isInternal_grading : DirectSum.IsInternal grading
  /-- Every weight space is finite-dimensional. -/
  finiteDimensional_grading : ∀ n, FiniteDimensional K (grading n)
  /-- The vacuum is homogeneous of weight zero. -/
  vacuum_mem_grading_zero : vacuum ∈ grading 0
  /-- Fields have their state weights on every integer degree. -/
  hasWeight_field : ∀ {d : ℤ} {v : V}, v ∈ grading d →
    VertexOperator.HasWeight grading d (field v)
  /-- The conformal state. -/
  conformalVector : V
  /-- The conformal state has weight two. -/
  conformalVector_mem_grading_two : conformalVector ∈ grading 2
  /-- The Virasoro central charge, normalized to zero on a subsingleton carrier. -/
  centralCharge : K
  /-- The central charge is normalized to zero on a zero state space. -/
  centralCharge_eq_zero_of_subsingleton : Subsingleton V → centralCharge = 0
  /-- All integer Virasoro commutators, including their central term. -/
  virasoro : ∀ m n : ℤ,
    ⁅(field conformalVector)[[m + 1]], (field conformalVector)[[n + 1]]⁆ =
      ((m : K) - n) • (field conformalVector)[[m + n + 1]] +
        (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * centralCharge) • (1 : Module.End K V)
          else 0)
  /-- The zero Virasoro mode acts by the integer weight. -/
  ncoeff_one_field_conformalVector_apply : ∀ {d : ℤ} {v : V}, v ∈ grading d →
    ((field conformalVector)[[1]]) v = (d : K) • v
  /-- The minus-one Virasoro mode generates field translation. -/
  field_ncoeff_zero_field_conformalVector_apply : ∀ v : V,
    field (((field conformalVector)[[0]]) v) = VertexOperator.derivative (field v)
  /-- All sufficiently negative weight spaces vanish. -/
  grading_bounded_below : ∃ N : ℤ, ∀ d : ℤ, d < N → grading d = ⊥

/-- A CFT-type VOA is a general bounded-below VOA with vacuum degree zero and no negative states. -/
structure CFTTypeVertexOperatorAlgebraAxioms (K V : Type*) [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] extends VertexOperatorAlgebraAxioms K V where
  /-- The degree-zero space is exactly the vacuum line. -/
  grading_zero : grading 0 = K ∙ vacuum
  /-- Every negative degree vanishes. -/
  grading_eq_bot_of_neg : ∀ d : ℤ, d < 0 → grading d = ⊥
  grading_bounded_below := ⟨0, grading_eq_bot_of_neg⟩

attribute [simp] VertexOperatorAlgebraAxioms.vacuum_mem_grading_zero
  VertexOperatorAlgebraAxioms.conformalVector_mem_grading_two


namespace VertexOperatorAlgebraAxioms

variable {K V} (A : VertexOperatorAlgebraAxioms K V)

/-- Internal structural extensionality with an explicit charge equality. -/
private theorem ext_of_centralCharge_eq {A B : VertexOperatorAlgebraAxioms K V}
    (h : A.toFormalVertexAxioms = B.toFormalVertexAxioms) (hg : A.grading = B.grading)
    (hc : A.conformalVector = B.conformalVector) (hk : A.centralCharge = B.centralCharge) :
    A = B := by
  cases A
  cases B
  simp_all

/-- The Virasoro mode with index n is the conformal-state mode with index n+1. -/
def L (n : ℤ) : Module.End K V := (A.field A.conformalVector)[[n + 1]]

/-- The mode accessor uses the native conformal-state coefficient. -/
theorem L_def (n : ℤ) : A.L n = (A.field A.conformalVector)[[n + 1]] := by
  simp only [L]

/-- The Virasoro modes satisfy the full integer commutator identity. -/
theorem lie_L (m n : ℤ) :
    ⁅A.L m, A.L n⁆ = ((m : K) - n) • A.L (m + n) +
      (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * A.centralCharge) • (1 : Module.End K V)
        else 0) :=
  A.virasoro m n

/-- L0 acts by the weight on every homogeneous state. -/
theorem L_zero_apply {d : ℤ} {v : V} (hv : v ∈ A.grading d) :
    A.L 0 v = (d : K) • v :=
  A.ncoeff_one_field_conformalVector_apply hv

/-- The integer grading is exactly the spectral grading of the zero Virasoro mode. -/
theorem grading_eq_eigenspace_L_zero (d : ℤ) :
    A.grading d = Module.End.eigenspace (A.L 0) (d : K) := by
  exact ((A.L 0).genEigenspace_eq_of_iSup_eq_top (n := 1)
    (fun j v hv ↦ Module.End.mem_eigenspace_iff.mpr (A.L_zero_apply hv))
    A.isInternal_grading.submodule_iSup_eq_top Int.cast_injective d).symm

/-- Injectivity of the native state-field map identifies L(-1) with the actual translation. -/
@[simp]
theorem L_neg_one_eq_translation : A.L (-1) = A.translation := by
  apply LinearMap.ext
  intro v
  apply A.field_injective
  rw [L_def]
  simpa only [neg_add_cancel] using
    (A.field_ncoeff_zero_field_conformalVector_apply v).trans (A.field_translation v).symm

/-- In characteristic zero, the field, conformal state and charge determine the VOA. -/
theorem ext_of_formal_conformal_charge {A B : VertexOperatorAlgebraAxioms K V}
    (hF : A.toFormalVertexAxioms = B.toFormalVertexAxioms)
    (hc : A.conformalVector = B.conformalVector) (hk : A.centralCharge = B.centralCharge) :
    A = B := by
  have hf : A.field = B.field :=
    congrArg (fun C : FormalVertexAxioms K V ↦ C.field) hF
  have hL : A.L 0 = B.L 0 := by
    rw [A.L_def, B.L_def, hf, hc]
  have hg : A.grading = B.grading := by
    funext d
    rw [A.grading_eq_eigenspace_L_zero, B.grading_eq_eigenspace_L_zero, hL]
  exact ext_of_centralCharge_eq hF hg hc hk

end VertexOperatorAlgebraAxioms
namespace CFTTypeVertexOperatorAlgebraAxioms

variable {K V}

omit charZeroK [AddCommGroup V] [Module K V] in
open Classical in
/-- A zero state space has normalized charge zero. -/
theorem normalized_charge_of_subsingleton [Subsingleton V] (c : K) :
    (if Subsingleton V then 0 else c) = 0 := by
  simp only [ite_eq_left (inferInstance : Subsingleton V)]

omit charZeroK [AddCommGroup V] [Module K V] in
open Classical in
/-- Normalization retains the charge on every nontrivial state space. -/
theorem normalized_charge_of_nontrivial [Nontrivial V] (c : K) :
    (if Subsingleton V then 0 else c) = c := by
  simp only [ite_eq_right (not_subsingleton V)]

omit charZeroK in
open Classical in
/-- The prescribed Virasoro relation survives normalization for every integer mode pair. -/
theorem normalized_virasoro (B : GradedFormalVertexAxioms K V)
    (conformalVector : V) (c : K)
    (hVir : ∀ m n : ℤ,
      ⁅(B.field conformalVector)[[m + 1]], (B.field conformalVector)[[n + 1]]⁆ =
        ((m : K) - n) • (B.field conformalVector)[[m + n + 1]] +
          (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * c) •
            (1 : Module.End K V) else 0)) :
    ∀ m n : ℤ,
      ⁅(B.field conformalVector)[[m + 1]], (B.field conformalVector)[[n + 1]]⁆ =
        ((m : K) - n) • (B.field conformalVector)[[m + n + 1]] +
          (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * (if Subsingleton V then 0 else c)) •
            (1 : Module.End K V) else 0) := by
  classical
  by_cases h : Subsingleton V
  · let _ := h
    intro m n
    ext v
    exact Subsingleton.elim _ _
  · intro m n
    simpa only [ite_eq_right h] using hVir m n


section OfGraded

include charZeroK

/-- Natural pieces spanning the carrier and integer scalar action force internality. -/
private theorem isInternal_of_naturalPieces (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hGnat : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (f : Module.End K V) (hf : ∀ {d : ℤ} {v : V}, v ∈ G d → f v = (d : K) • v) :
    DirectSum.IsInternal G := by
  have hle : ∀ d : ℤ, G d ≤ f.eigenspace (d : K) :=
    fun _ _ hv ↦ Module.End.mem_eigenspace_iff.mpr (hf hv)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(f.eigenspaces_iSupIndep.comp Int.cast_injective).mono hle, top_unique ?_⟩
  have htop : (⨆ n : ℕ, B.grading n) ≤ ⨆ d : ℤ, G d :=
    iSup_le fun n ↦ (le_of_eq (hGnat n)).trans (le_iSup G (n : ℤ))
  simpa only [B.isInternal_grading.submodule_iSup_eq_top] using htop

/-- No negative integer scalar occurs among a spanning family of natural pieces. -/
private theorem grading_eq_bot_of_neg_of_naturalPieces (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hGnat : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (f : Module.End K V) (hf : ∀ {d : ℤ} {v : V}, v ∈ G d → f v = (d : K) • v)
    (d : ℤ) (hd : d < 0) : G d = ⊥ := by
  have hle : ∀ n : ℕ, B.grading n ≤ f.maxGenEigenspace (n : K) := by
    intro n
    refine (show B.grading n ≤ f.eigenspace (n : K) from ?_).trans
      Module.End.eigenspace_le_maxGenEigenspace
    intro v hv
    apply Module.End.mem_eigenspace_iff.mpr
    simpa only [Int.cast_natCast] using hf (d := (n : ℤ)) ((hGnat n) ▸ hv)
  have hbot := f.maxGenEigenspace_eq_bot_of_iSup_eq_top hle
    B.isInternal_grading.submodule_iSup_eq_top (μ := (d : K)) (fun n _ hn ↦ by
      have hnd : (n : ℤ) = d := Int.cast_injective ((Int.cast_natCast n).trans hn)
      omega)
  apply le_bot_iff.mp
  intro v hv
  rw [← hbot]
  exact Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.mpr (hf hv))

omit [Field K] charZeroK in
/-- The `(0, -2)` Virasoro identity on the vacuum forces conformal weight two. -/
private theorem conformal_eigenvalue_of_virasoro {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] (B : FormalVertexAxioms R W) (ω : W)
    (hmode : ⁅(B.field ω)[[1]], (B.field ω)[[-1]]⁆ = (2 : R) • (B.field ω)[[-1]]) :
    ((B.field ω)[[1]]) ω = ((2 : ℤ) : R) • ω := by
  have h := LinearMap.congr_fun hmode B.vacuum
  simpa only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
    B.ncoeff_field_apply_vacuum_of_nonneg ω 1 (by norm_num),
    B.ncoeff_neg_one_field_apply_vacuum, map_zero, sub_zero, Int.cast_ofNat] using h

open Classical in
/-- Build a CFT-type VOA from its natural graded vertex algebra and a compatible integer grading.
The vacuum weight and all field weights come from the graded parent. Characteristic zero
separates the integer weights and rules out negative pieces; the conformal weight follows from
the `(0, -2)` Virasoro identity. The first conformal mode
also determines translation through translation covariance and its degree-one action. No derived
grading, conformal weight or translation premise is repeated by callers. The supplied charge
is retained on nontrivial carriers and normalized to zero on subsingleton carriers. -/
noncomputable def ofGraded (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hGnat : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (conformalVector : V) (centralCharge : K)
    (virasoro : ∀ m n : ℤ,
      ⁅(B.field conformalVector)[[m + 1]], (B.field conformalVector)[[n + 1]]⁆ =
        ((m : K) - n) • (B.field conformalVector)[[m + n + 1]] +
          (if m + n = 0 then (((m : K) ^ 3 - m) / 12 * centralCharge) •
            (1 : Module.End K V) else 0))
    (hLzero : ∀ {d : ℤ} {v : V}, v ∈ G d →
      ((B.field conformalVector)[[1]]) v = (d : K) • v) :
    CFTTypeVertexOperatorAlgebraAxioms K V where
  toFormalVertexAxioms := B.toFormalVertexAxioms
  grading := G
  isInternal_grading := isInternal_of_naturalPieces B G hGnat _ hLzero
  finiteDimensional_grading := hfinite
  vacuum_mem_grading_zero := by
    simpa only [hGnat, Nat.cast_zero] using B.vacuum_mem_grading_zero
  hasWeight_field := B.hasWeight_field_of_naturalPieces G hGnat
    (grading_eq_bot_of_neg_of_naturalPieces B G hGnat _ hLzero)
  conformalVector := conformalVector
  conformalVector_mem_grading_two := by
    rw [← ((B.field conformalVector)[[1]]).genEigenspace_eq_of_iSup_eq_top (n := 1)
      (fun j v hv ↦ Module.End.mem_eigenspace_iff.mpr (hLzero hv))
      (isInternal_of_naturalPieces B G hGnat _ hLzero).submodule_iSup_eq_top
      Int.cast_injective (2 : ℤ)]
    exact Module.End.mem_eigenspace_iff.mpr
      (conformal_eigenvalue_of_virasoro B.toFormalVertexAxioms conformalVector
        (by
          have h := virasoro 0 (-2)
          norm_num only [Int.reduceAdd, Int.cast_zero, Int.cast_neg, Int.cast_ofNat,
            zero_sub, neg_neg, ite_false, add_zero] at h
          exact h))
  centralCharge := if Subsingleton V then 0 else centralCharge
  centralCharge_eq_zero_of_subsingleton := fun h ↦ by simp only [ite_eq_left h]
  virasoro := normalized_virasoro B conformalVector centralCharge virasoro
  ncoeff_one_field_conformalVector_apply := hLzero
  field_ncoeff_zero_field_conformalVector_apply := by
    intro v
    rw [B.ncoeff_zero_field_eq_translation_of_ncoeff_one_field_apply conformalVector (by
      intro d w hw
      convert hLzero (d := (d : ℤ)) ((hGnat d) ▸ hw) using 1
      norm_cast)]
    exact B.field_translation v
  grading_zero := by
    simpa only [hGnat, Nat.cast_zero] using B.grading_zero
  grading_eq_bot_of_neg := grading_eq_bot_of_neg_of_naturalPieces B G hGnat _ hLzero

/-- The characteristic-zero constructor retains the formal vertex algebra of its graded input. -/
@[simp]
theorem ofGraded_toFormalVertexAxioms (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hGnat : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (conformalVector : V) (centralCharge : K)
    (virasoro hLzero) :
    (ofGraded B G hGnat hfinite conformalVector centralCharge virasoro
      hLzero).toFormalVertexAxioms = B.toFormalVertexAxioms := by
  unfold ofGraded
  rfl

/-- The characteristic-zero constructor exposes its prescribed integer grading. -/
@[simp]
theorem ofGraded_grading (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hGnat : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (conformalVector : V) (centralCharge : K)
    (virasoro hLzero) (d : ℤ) :
    (ofGraded B G hGnat hfinite conformalVector centralCharge virasoro
      hLzero).grading d = G d := by
  unfold ofGraded
  rfl

/-- The characteristic-zero constructor exposes its prescribed conformal vector. -/
@[simp]
theorem ofGraded_conformalVector (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hGnat : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (conformalVector : V) (centralCharge : K)
    (virasoro hLzero) :
    (ofGraded B G hGnat hfinite conformalVector centralCharge virasoro
      hLzero).conformalVector = conformalVector := by
  unfold ofGraded
  rfl

open Classical in
/-- The characteristic-zero constructor normalizes charge on the zero state space. -/
@[simp]
theorem ofGraded_centralCharge (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hGnat : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (conformalVector : V) (centralCharge : K)
    (virasoro hLzero) :
    (ofGraded B G hGnat hfinite conformalVector centralCharge virasoro
      hLzero).centralCharge = (if Subsingleton V then 0 else centralCharge) := by
  unfold ofGraded
  rfl

/-- The constructor retains the supplied charge on a nontrivial state space. -/
@[simp]
theorem ofGraded_centralCharge_of_nontrivial [Nontrivial V]
    (B : GradedFormalVertexAxioms K V) (G : ℤ → Submodule K V)
    (hGnat : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (conformalVector : V) (centralCharge : K)
    (virasoro hLzero) :
    (ofGraded B G hGnat hfinite conformalVector centralCharge virasoro
      hLzero).centralCharge = centralCharge := by
  rw [ofGraded_centralCharge, normalized_charge_of_nontrivial]

/-- The constructor has zero charge on a subsingleton state space. -/
@[simp]
theorem ofGraded_centralCharge_of_subsingleton [Subsingleton V]
    (B : GradedFormalVertexAxioms K V) (G : ℤ → Submodule K V)
    (hGnat : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (conformalVector : V) (centralCharge : K)
    (virasoro hLzero) :
    (ofGraded B G hGnat hfinite conformalVector centralCharge virasoro
      hLzero).centralCharge = 0 := by
  rw [ofGraded_centralCharge, normalized_charge_of_subsingleton]

end OfGraded

/-- A CFT-type VOA is determined by its formal vertex algebra, grading, conformal state
and central charge. -/
@[ext]
theorem ext {A B : CFTTypeVertexOperatorAlgebraAxioms K V}
    (h : A.toVertexOperatorAlgebraAxioms = B.toVertexOperatorAlgebraAxioms) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- Characteristic-zero CFT bundles need no separate grading equality premise. -/
theorem ext_of_formal_conformal_charge {A B : CFTTypeVertexOperatorAlgebraAxioms K V}
    (hF : A.toFormalVertexAxioms = B.toFormalVertexAxioms)
    (hc : A.conformalVector = B.conformalVector) (hk : A.centralCharge = B.centralCharge) :
    A = B := by
  have hp : A.toVertexOperatorAlgebraAxioms = B.toVertexOperatorAlgebraAxioms :=
    VertexOperatorAlgebraAxioms.ext_of_formal_conformal_charge hF hc hk
  exact CFTTypeVertexOperatorAlgebraAxioms.ext hp

variable (A : CFTTypeVertexOperatorAlgebraAxioms K V)

/-- The nonnegative pieces of a CFT-type VOA give the canonical natural graded vertex algebra. -/
def toGradedFormalVertexAxioms : GradedFormalVertexAxioms K V :=
  GradedFormalVertexAxioms.ofIntGrading A.toFormalVertexAxioms A.grading
    A.isInternal_grading A.grading_zero A.grading_eq_bot_of_neg A.hasWeight_field

/-- The CFT projection retains its original formal vertex algebra. -/
@[simp]
theorem toGradedFormalVertexAxioms_toFormalVertexAxioms :
    A.toGradedFormalVertexAxioms.toFormalVertexAxioms = A.toFormalVertexAxioms := by
  unfold toGradedFormalVertexAxioms
  exact GradedFormalVertexAxioms.ofIntGrading_toFormalVertexAxioms
    A.toFormalVertexAxioms A.grading A.isInternal_grading A.grading_zero
      A.grading_eq_bot_of_neg A.hasWeight_field

/-- Natural grading in the CFT projection is integer grading restricted along the natural cast. -/
@[simp]
theorem toGradedFormalVertexAxioms_grading (n : ℕ) :
    A.toGradedFormalVertexAxioms.grading n = A.grading (n : ℤ) := by
  unfold toGradedFormalVertexAxioms
  exact GradedFormalVertexAxioms.ofIntGrading_grading
    A.toFormalVertexAxioms A.grading A.isInternal_grading A.grading_zero
      A.grading_eq_bot_of_neg A.hasWeight_field n

/-- The characteristic-zero constructor retains its entire natural graded parent. -/
@[simp]
theorem ofGraded_toGradedFormalVertexAxioms
    (B : GradedFormalVertexAxioms K V) (G : ℤ → Submodule K V)
    (hGnat : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (conformalVector : V) (centralCharge : K)
    (virasoro hLzero) :
    (ofGraded B G hGnat hfinite conformalVector centralCharge virasoro
      hLzero).toGradedFormalVertexAxioms = B := by
  apply GradedFormalVertexAxioms.ext
  · simp only [toGradedFormalVertexAxioms_toFormalVertexAxioms, ofGraded_toFormalVertexAxioms]
  · funext n
    simp only [toGradedFormalVertexAxioms_grading, ofGraded_grading, ← hGnat]

end CFTTypeVertexOperatorAlgebraAxioms

end TauCeti

public section
namespace TauCeti
variable {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V]

namespace VertexOperatorAlgebraAxioms

/-- The `(2, -2)` Virasoro commutator in a form shared by charge comparisons. -/
private theorem lie_L_two_neg_two (A : VertexOperatorAlgebraAxioms K V) :
    ⁅A.L 2, A.L (-2)⁆ = (4 : K) • A.L 0 +
      ((2 : K)⁻¹ * A.centralCharge) • (1 : Module.End K V) := by
  convert A.lie_L 2 (-2) using 2 <;> norm_num

/-- On a nontrivial state space, the three relevant Virasoro modes determine the central charge.
The calculation uses nonzero `2` and `3`; the bundle explicitly requires characteristic zero. -/
theorem centralCharge_eq_of_same_L (A B : VertexOperatorAlgebraAxioms K V)
    [Nontrivial V]
    (h2 : A.L 2 = B.L 2) (hneg2 : A.L (-2) = B.L (-2))
    (h0 : A.L 0 = B.L 0) : A.centralCharge = B.centralCharge := by
  have hA := lie_L_two_neg_two A
  have hB := lie_L_two_neg_two B
  rw [h2, hneg2, h0] at hA
  have hcentral := add_left_cancel (hA.symm.trans hB)
  have hcoeff := smul_left_injective K
    (one_ne_zero : (1 : Module.End K V) ≠ 0) hcentral
  exact mul_left_cancel₀ (inv_ne_zero (NeZero.ne (2 : K))) hcoeff

end VertexOperatorAlgebraAxioms
end TauCeti

public section
namespace TauCeti
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

namespace VertexOperatorAlgebraAxioms

/-- On a nontrivial characteristic-zero state space, field and conformal state determine the
VOA. The nonzero numerals needed by the charge calculation are derived from characteristic zero. -/
theorem ext_of_field_conformal {A B : VertexOperatorAlgebraAxioms K V}
    [Nontrivial V]
    (hf : A.field = B.field) (hc : A.conformalVector = B.conformalVector) : A = B := by
  have : NeZero (2 : K) := ⟨by norm_num⟩
  have : NeZero (3 : K) := ⟨by norm_num⟩
  have hF : A.toFormalVertexAxioms = B.toFormalVertexAxioms :=
    FormalVertexAxioms.ext hf
  have hL (n : ℤ) : A.L n = B.L n := by
    rw [A.L_def, B.L_def, hf, hc]
  exact VertexOperatorAlgebraAxioms.ext_of_formal_conformal_charge hF hc
    (centralCharge_eq_of_same_L A B (hL 2) (hL (-2)) (hL 0))

/-- Formal vertex data, integer grading and conformal state determine the normalized VOA. -/
@[ext]
theorem ext {A B : VertexOperatorAlgebraAxioms K V}
    (hF : A.toFormalVertexAxioms = B.toFormalVertexAxioms) (hg : A.grading = B.grading)
    (hc : A.conformalVector = B.conformalVector) : A = B := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · let _ := hV
    exact ext_of_centralCharge_eq hF hg hc
      ((A.centralCharge_eq_zero_of_subsingleton hV).trans
        (B.centralCharge_eq_zero_of_subsingleton hV).symm)
  · let _ := hV
    exact ext_of_field_conformal
      (congrArg (fun C : FormalVertexAxioms K V ↦ C.field) hF) hc

end VertexOperatorAlgebraAxioms
namespace CFTTypeVertexOperatorAlgebraAxioms

/-- The CFT extension needs no grading or charge equality premise on a nontrivial space. -/
theorem ext_of_field_conformal {A B : CFTTypeVertexOperatorAlgebraAxioms K V}
    [Nontrivial V]
    (hf : A.field = B.field) (hc : A.conformalVector = B.conformalVector) : A = B := by
  apply CFTTypeVertexOperatorAlgebraAxioms.ext
  exact VertexOperatorAlgebraAxioms.ext_of_field_conformal hf hc

end CFTTypeVertexOperatorAlgebraAxioms
end TauCeti
