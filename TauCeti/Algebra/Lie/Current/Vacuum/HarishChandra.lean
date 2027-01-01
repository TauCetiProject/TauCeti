/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Center
import TauCeti.Algebra.Lie.Current.Grading
import TauCeti.Algebra.Lie.Filtration.Eigenvalue
import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition

/-!
# The Harish-Chandra homomorphism of the vacuum module

Let `L` be a Lie algebra over a field `K` of characteristic zero, and let `h ∈ L` be an element for
which `ad h` is diagonalizable with integer eigenvalues. Then `L = L₋ ⊕ L₀ ⊕ L₊`, where `L₀` is the
centralizer of `h`, and `L₋` and `L₊` are the sums of the eigenspaces for the negative and for the
positive eigenvalues. Let `A` be a commutative `K`-algebra with a derivation `δ`, and let
`β : L → A` be a linear map that vanishes on `L₋`, on `L₊` and on `[L₀, L₀]`
(`TauCeti.CurrentAlgebra.IsLeviCharacter`), that is a character of `L₀` extended by zero. The main
example is a semisimple Lie algebra with the coweight `h = ρ^∨`, where `L₀` is the Cartan
subalgebra.

By the Poincaré--Birkhoff--Witt theorem the vacuum module `V` of the affine Lie algebra of `L` is

`V = U(t⁻¹ L[t⁻¹]) |0⟩ ≃ U(t⁻¹ L₋[t⁻¹]) ⊗ U(t⁻¹ (L₀ ⊕ L₊)[t⁻¹])`.

The **Cartan projection** `p : V → A` (`TauCeti.CurrentAlgebra.vacuumCartanProjection`) is the
augmentation on the first factor and the character `x₋ₙ₋₁ ↦ δⁿ (β x) / n!` on the second one. It
satisfies `p |0⟩ = 1`, it kills `x₋ₙ₋₁ V` for `x ∈ L₋`, and
`p (x₋ₙ₋₁ v) = (δⁿ (β x) / n!) p v` for `x ∈ L₀`. It intertwines the translation operator `T` with
`δ`.

On the center `𝔷` of the affine vertex algebra, the projection is multiplicative. Indeed, a central
state `z` has weight zero for `h₀`, so that a product of modes of `L₀ ⊕ L₊` applied to `z` has
nonnegative weight. The projection vanishes on vectors of nonzero weight, and hence such a product
acts on the projections through its value under the character. This gives the **Harish-Chandra
homomorphism** `𝔷 → A` of differential algebras (`TauCeti.CurrentAlgebra.harishChandraHom`). It is
the affine analogue of the Harish-Chandra projection `TauCeti.hcProjection` of the center of `U(L)`.
No condition on the level is needed.

## Main definitions

* `TauCeti.CurrentAlgebra.IsLeviCharacter`: the characters of the centralizer of `h`, extended by
  zero.
* `TauCeti.CurrentAlgebra.vacuumCartanProjection`: the Cartan projection `V → A`.
* `TauCeti.CurrentAlgebra.harishChandraHom`: the Harish-Chandra homomorphism `𝔷 → A`.

## Main results

* `TauCeti.CurrentAlgebra.vacuumCartanProjection_smul_of_neg`,
  `TauCeti.CurrentAlgebra.vacuumCartanProjection_smul_of_lie_eq_zero`: the Cartan projection on the
  modes of `L₋` and of `L₀`.
* `TauCeti.CurrentAlgebra.vacuumCartanProjection_vacuumTranslation`: the Cartan projection
  intertwines translation with the derivation.
* `TauCeti.CurrentAlgebra.vacuumCartanProjection_center_smul`: the Cartan projection is linear over
  the center.
* `TauCeti.CurrentAlgebra.harishChandraHom_centerDerivation`: the Harish-Chandra homomorphism is a
  homomorphism of differential algebras.

## References

* B. Feigin and E. Frenkel, *Affine Kac--Moody algebras at the critical level and Gelfand--Dikii
  algebras*, Infinite Analysis, Adv. Ser. Math. Phys. 16 (1992), 197--215.
* A. Molev, *Sugawara Operators for Classical Lie Algebras*, Mathematical Surveys and Monographs
  229, American Mathematical Society, 2018, for the affine Harish-Chandra homomorphism.
-/

public section

noncomputable section

open scoped LaurentSeries VertexOperator TensorProduct DirectSum
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

/-! ### Characters of the centralizer of a semisimple element -/

/-- A linear map `β` on `L` is a **Levi character** for an element `h`, with `ad h` diagonalizable
with integer eigenvalues, if it vanishes on the image of `ad h` and on the commutators of the
centralizer of `h`. In other words, `β` is a character of the centralizer of `h`, extended by zero
to the eigenspaces of `ad h` for the nonzero eigenvalues. -/
structure IsLeviCharacter {K L A : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup A] [Module K A] (h : L) (β : L →ₗ[K] A) : Prop where
  /-- The eigenspaces of `ad h` at the integers span `L`. -/
  iSup_eigenspace_eq_top : ⨆ j : ℤ, (ad K L h).eigenspace (j : K) = ⊤
  /-- The map vanishes on the image of `ad h`. -/
  map_lie_left : ∀ x : L, β ⁅h, x⁆ = 0
  /-- The map vanishes on the commutators of the centralizer of `h`. -/
  map_lie : ∀ x y : L, ⁅h, x⁆ = 0 → ⁅h, y⁆ = 0 → β ⁅x, y⁆ = 0

section Loops

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

local notation "N" => negativeLieSubalgebra Φ hΦ hΦs

/-- The negative currents are spanned by their modes. -/
private theorem loops_induction {S : Submodule K L} {p : N → Prop} (zero : p 0)
    (add : ∀ z w, p z → p w → p (z + w)) (mode : ∀ n, ∀ x ∈ S, p (negativeMode Φ hΦ hΦs n x))
    (z : N) (hz : ∀ n, negativeModeCoeff Φ hΦ hΦs n z ∈ S) : p z := by
  classical
  obtain ⟨x, rfl⟩ := (negativeModeEquiv Φ hΦ hΦs).surjective z
  have hx (n : ℕ) : x n ∈ S := by
    simpa [← negativeModeEquiv_symm_apply] using hz n
  rw [← DirectSum.sum_support_of x, map_sum]
  refine Finset.sum_induction _ p add zero fun n _ ↦ ?_
  rw [← DirectSum.lof_eq_of K, negativeModeEquiv_lof]
  exact mode n _ (hx n)

/-- The negative currents with coefficients in a Lie subalgebra. -/
private def loops (S : LieSubalgebra K L) : LieSubalgebra K N where
  carrier := {z | ∀ n, negativeModeCoeff Φ hΦ hΦs n z ∈ S}
  zero_mem' n := by simp
  add_mem' hz hw n := by simpa using S.add_mem (hz n) (hw n)
  smul_mem' r z hz n := by simpa using S.smul_mem r (hz n)
  lie_mem' {z w} hz hw := by
    refine loops_induction Φ hΦ hΦs (S := S.toSubmodule)
      (p := fun z ↦ ∀ n, negativeModeCoeff Φ hΦ hΦs n ⁅z, w⁆ ∈ S) (by simp)
      (fun z z' hz hz' n ↦ by simpa using S.add_mem (hz n) (hz' n)) (fun i x hx ↦ ?_) z hz
    refine loops_induction Φ hΦ hΦs (S := S.toSubmodule)
      (p := fun w ↦ ∀ n, negativeModeCoeff Φ hΦ hΦs n ⁅negativeMode Φ hΦ hΦs i x, w⁆ ∈ S) (by simp)
      (fun z z' hz hz' n ↦ by simpa using S.add_mem (hz n) (hz' n)) (fun j y hy n ↦ ?_) w hw
    rw [lie_negativeMode_negativeMode, negativeModeCoeff_negativeMode]
    split_ifs
    exacts [S.lie_mem hx hy, S.zero_mem]

variable {Φ hΦ hΦs}

private theorem mem_loops {S : LieSubalgebra K L} {z : N} :
    z ∈ loops Φ hΦ hΦs S ↔ ∀ n, negativeModeCoeff Φ hΦ hΦs n z ∈ S := Iff.rfl

private theorem negativeMode_mem_loops {S : LieSubalgebra K L} {x : L} (hx : x ∈ S) (n : ℕ) :
    negativeMode Φ hΦ hΦs n x ∈ loops Φ hΦ hΦs S := fun i ↦ by
  rw [negativeModeCoeff_negativeMode]
  split_ifs
  exacts [hx, S.zero_mem]

private theorem isCompl_loops {S T : LieSubalgebra K L}
    (hST : IsCompl S.toSubmodule T.toSubmodule) :
    IsCompl (loops Φ hΦ hΦs S).toSubmodule (loops Φ hΦ hΦs T).toSubmodule := by
  refine ⟨Submodule.disjoint_def.2 fun z hz hz' ↦ ?_, codisjoint_iff_le_sup.2 fun z _ ↦ ?_⟩
  · apply (negativeModeEquiv Φ hΦ hΦs).symm.injective
    ext n
    rw [negativeModeEquiv_symm_apply, map_zero, DirectSum.zero_apply]
    exact Submodule.disjoint_def.1 hST.disjoint _ (hz n) (hz' n)
  · refine loops_induction Φ hΦ hΦs (S := ⊤) (zero_mem _) (fun _ _ ↦ add_mem) (fun n x _ ↦ ?_) z
      fun _ ↦ Submodule.mem_top
    obtain ⟨y, hy, y', hy', rfl⟩ :=
      Submodule.mem_sup.1 (hST.sup_eq_top.ge (Submodule.mem_top (x := x)))
    rw [map_add]
    exact Submodule.add_mem_sup (negativeMode_mem_loops hy n) (negativeMode_mem_loops hy' n)

end Loops

section Projection

variable {K L A : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [CommRing A] [Algebra K A] {h : L} {β : L →ₗ[K] A} (D : Derivation K A A)
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

local notation "N" => negativeLieSubalgebra Φ hΦ hΦs
local notation "V" => VacuumModule Φ hΦ hΦs a
local notation "Ω" => vacuum Φ hΦ hΦs a
local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "ι[" x ", " m "]" => envelopingι c a (HahnSeries.single m (1 : K) ⊗ₜ[K] x)

/-- The sum of the eigenspaces of `ad h` at the integers `≥ i`, for `i ≥ 0`, as a Lie subalgebra. -/
private def layerSubalgebra (h : L) {i : ℤ} (hi : 0 ≤ i) : LieSubalgebra K L where
  toSubmodule := (LieFiltration.ofEigenspaceAd K h).layer i
  lie_mem' hx hy := (LieFiltration.ofEigenspaceAd K h).antitone (by omega : i ≤ i + i)
    ((LieFiltration.ofEigenspaceAd K h).lie_mem hx hy)

omit [CharZero K] in
private theorem layerSubalgebra_toSubmodule (h : L) {i : ℤ} (hi : 0 ≤ i) :
    (layerSubalgebra (K := K) h hi).toSubmodule = (LieFiltration.ofEigenspaceAd K h).layer i := rfl

/-- Negative currents with coefficients of negative weight. -/
private abbrev negLoops (h : L) : LieSubalgebra K N :=
  loops Φ hΦ hΦs (layerSubalgebra (K := K) (-h) zero_le_one)

/-- Negative currents with coefficients of nonnegative weight. -/
private abbrev borelLoops (h : L) : LieSubalgebra K N :=
  loops Φ hΦ hΦs (layerSubalgebra (K := K) h le_rfl)

variable (β) in
/-- The value `δⁿ (β x) / n!` of the character on the mode `x₋ₙ₋₁`. -/
private def modeValue (n : ℕ) : L →ₗ[K] A :=
  (n.factorial : K)⁻¹ • (((D : A →ₗ[K] A) ^ n) ∘ₗ β)

private theorem derivation_modeValue (n : ℕ) (x : L) :
    D (modeValue β D n x) = ((n + 1 : ℕ) : K) • modeValue β D (n + 1) x := by
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  simp only [modeValue, LinearMap.smul_apply, LinearMap.comp_apply, D.map_smul, pow_succ',
    mul_apply_eq_comp, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
    mul_inv_cancel_left₀ hn, Derivation.coeFn_coe]

variable (β) in
/-- The linear form on the negative currents given by `modeValue`. -/
private def currentValue : N →ₗ[K] A :=
  DirectSum.toModule K ℕ A (modeValue β D) ∘ₗ (negativeModeEquiv Φ hΦ hΦs).symm.toLinearMap

omit [CharZero K] in
private theorem currentValue_negativeMode (n : ℕ) (x : L) :
    currentValue β D Φ hΦ hΦs (negativeMode Φ hΦ hΦs n x) = modeValue β D n x := by
  rw [currentValue, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← negativeModeEquiv_lof,
    LinearEquiv.symm_apply_apply, DirectSum.toModule_lof]

omit [CharZero K] in
/-- A Levi character kills the eigenvectors of nonzero weight. -/
theorem IsLeviCharacter.apply_eq_zero (hβ : IsLeviCharacter h β) {j : K} (hj : j ≠ 0) {x : L}
    (hx : ⁅h, x⁆ = j • x) : β x = 0 := by
  have h0 := hβ.map_lie_left x
  rw [hx, map_smul] at h0
  exact (smul_eq_zero_iff_right hj).1 h0

/-- A Levi character kills the commutators of nonnegative weight. -/
private theorem IsLeviCharacter.map_lie_of_mem (hβ : IsLeviCharacter h β) {x y : L}
    (hx : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 0)
    (hy : y ∈ (LieFiltration.ofEigenspaceAd K h).layer 0) : β ⁅x, y⁆ = 0 := by
  have h1 {z : L} (hz : z ∈ (LieFiltration.ofEigenspaceAd K h).layer 1) : β z = 0 := by
    refine (LieFiltration.ofEigenspaceAd_layer_le_iff (p := LinearMap.ker β)).2
      (fun j hj z hz ↦ hβ.apply_eq_zero (j := j) (by exact_mod_cast (by omega : j ≠ 0)) ?_) hz
    simpa using hz
  rw [LieFiltration.ofEigenspaceAd_layer_eq_eigenspace_sup] at hx hy
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := Submodule.mem_sup.1 hy
  have hF := LieFiltration.eigenspace_ad_zero_le_ofEigenspaceAd_layer_zero (R := K) h
  rw [Int.cast_zero] at hx₀ hy₀
  have h01 := h1 ((LieFiltration.ofEigenspaceAd K h).lie_mem (hF hx₀) hy₁)
  have h10 := h1 ((LieFiltration.ofEigenspaceAd K h).lie_mem hx₁ (hF hy₀))
  have h11 := h1 ((LieFiltration.ofEigenspaceAd K h).antitone (by norm_num)
    ((LieFiltration.ofEigenspaceAd K h).lie_mem hx₁ hy₁))
  have h00 := hβ.map_lie x₀ y₀ (by simpa using hx₀) (by simpa using hy₀)
  simp only [add_lie, lie_add, map_add, h00, h01, h10, h11, add_zero]

/-- The character of the currents of nonnegative weight. -/
private def loopCharacter (hβ : IsLeviCharacter h β) : borelLoops Φ hΦ hΦs h →ₗ⁅K⁆ A where
  toLinearMap := currentValue β D Φ hΦ hΦs ∘ₗ (borelLoops Φ hΦ hΦs h).toSubmodule.subtype
  map_lie' {z w} := by
    rw [Ring.lie_def, mul_comm, sub_self]
    refine loops_induction Φ hΦ hΦs (p := fun z ↦ currentValue β D Φ hΦ hΦs ⁅z, (w : N)⁆ = 0)
      (by simp) (fun _ _ h h' ↦ by rw [add_lie, map_add, h, h', add_zero]) (fun i x hx ↦ ?_)
      (z : N) z.property
    refine loops_induction Φ hΦ hΦs
      (p := fun w ↦ currentValue β D Φ hΦ hΦs ⁅negativeMode Φ hΦ hΦs i x, w⁆ = 0)
      (by simp) (fun _ _ h h' ↦ by rw [lie_add, map_add, h, h', add_zero]) (fun j y hy ↦ ?_)
      (w : N) w.property
    rw [lie_negativeMode_negativeMode, currentValue_negativeMode, modeValue, LinearMap.smul_apply,
      LinearMap.comp_apply, hβ.map_lie_of_mem hx hy, map_zero, smul_zero]

/-! ### Induction on ordered products -/

/-- The vectors whose weights for `ad h` are integers `≥ i`. -/
private def weightVectors (h : L) (i : ℤ) : Set L :=
  {x | ∃ j : ℕ, ⁅h, x⁆ = ((i + j : ℤ) : K) • x}

omit [CharZero K] in
private theorem weightVectors_subset (h : L) (i : ℤ) :
    weightVectors (K := K) h i ⊆ (LieFiltration.ofEigenspaceAd K h).layer i := by
  rintro x ⟨j, hj⟩
  refine LieFiltration.eigenspace_ad_le_ofEigenspaceAd_layer h (by omega : i ≤ i + j) ?_
  simpa using hj

omit [CharZero K] in
private theorem layer_le_span_weightVectors (h : L) (i : ℤ) :
    (LieFiltration.ofEigenspaceAd K h).layer i ≤ Submodule.span K (weightVectors (K := K) h i) := by
  refine LieFiltration.ofEigenspaceAd_layer_le_iff.2 fun j hj x hx ↦ Submodule.subset_span ?_
  refine ⟨(j - i).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]
  simpa using hx

omit [CharZero K] in
/-- Induction on the enveloping algebra of the currents with coefficients in a layer, by left
multiplication by the modes of the weight vectors. -/
private theorem loopEnveloping_induction {h : L} {i : ℤ} {hi : 0 ≤ i}
    {q : UniversalEnvelopingAlgebra K (loops Φ hΦ hΦs (layerSubalgebra (K := K) h hi)) → Prop}
    (one : q 1) (add : ∀ u v, q u → q v → q (u + v)) (smul : ∀ (r : K) u, q u → q (r • u))
    (mode : ∀ n, ∀ x, ∀ hx : x ∈ weightVectors (K := K) h i, ∀ u, q u →
      q (UniversalEnvelopingAlgebra.ι K
        ⟨negativeMode Φ hΦ hΦs n x, negativeMode_mem_loops (weightVectors_subset h i hx) n⟩ * u))
    (u) : q u := by
  have zero : q 0 := by simpa using smul 0 1 one
  suffices H : ∀ v, q v → q (u * v) by simpa using H 1 one
  induction u using induction_ι with
  | algebraMap r => exact fun v hv ↦ by simpa [← Algebra.smul_def] using smul r v hv
  | add a b ha hb => exact fun v hv ↦ by simpa only [add_mul] using add _ _ (ha v hv) (hb v hv)
  | mul a b ha hb => exact fun v hv ↦ by simpa only [mul_assoc] using ha _ (hb v hv)
  | ι z =>
    intro v hv
    obtain ⟨z, hz⟩ := z
    let Q : Submodule K (loops Φ hΦ hΦs (layerSubalgebra (K := K) h hi)) :=
      { carrier := {z | q (UniversalEnvelopingAlgebra.ι K z * v)}
        zero_mem' := by simpa using zero
        add_mem' := fun hz hw ↦ by
          simpa only [Set.mem_ofPred_eq, map_add, add_mul] using add _ _ hz hw
        smul_mem' := fun r _ hz ↦ by
          simpa only [Set.mem_ofPred_eq, map_smul, smul_mul_assoc] using smul r _ hz }
    have hQ : z ∈ Q.map (loops Φ hΦ hΦs (layerSubalgebra (K := K) h hi)).toSubmodule.subtype := by
      refine loops_induction Φ hΦ hΦs (S := (LieFiltration.ofEigenspaceAd K h).layer i)
        (zero_mem _) (fun _ _ ↦ add_mem) (fun n x hx ↦ ?_) z hz
      have hle : Submodule.span K (weightVectors (K := K) h i) ≤
          (Q.map (loops Φ hΦ hΦs (layerSubalgebra (K := K) h hi)).toSubmodule.subtype).comap
            (negativeMode Φ hΦ hΦs n) :=
        Submodule.span_le.2 fun x hx ↦ ⟨_, mode n x hx v hv, rfl⟩
      exact hle (layer_le_span_weightVectors h i hx)
    obtain ⟨w, hw, rfl⟩ := hQ
    exact hw

/-! ### The Cartan projection -/

private theorem isCompl_negLoops_borelLoops (hβ : IsLeviCharacter h β) :
    IsCompl (negLoops Φ hΦ hΦs h).toSubmodule (borelLoops Φ hΦ hΦs h).toSubmodule :=
  isCompl_loops <| by
    simpa [layerSubalgebra_toSubmodule] using (LieFiltration.isCompl_ofEigenspaceAd_layer_layer_neg
      hβ.iSup_eigenspace_eq_top (-1)).symm

variable {Φ hΦ hΦs} in
/-- **The Cartan projection of the vacuum module** for a Levi character `β` with values in a
differential algebra `(A, D)`. An ordered product `u w |0⟩`, where the modes in `u` have negative
weight for `ad h` and those in `w` have nonnegative weight, is mapped to `ε(u) χ(w)`, for the
augmentation `ε` and the character `χ` with `χ (x₋ₙ₋₁) = Dⁿ (β x) / n!`. -/
def vacuumCartanProjection (hβ : IsLeviCharacter h β) : V →ₗ[K] A :=
  (TensorProduct.lid K A).toLinearMap ∘ₗ
    TensorProduct.map (Coalgebra.counit (R := K))
      (UniversalEnvelopingAlgebra.lift K (loopCharacter D Φ hΦ hΦs hβ)).toLinearMap ∘ₗ
    (LieSubalgebra.mulEquiv _ _ (isCompl_negLoops_borelLoops Φ hΦ hΦs hβ)).symm.toLinearMap ∘ₗ
    (vacuumPBWEquiv Φ hΦ hΦs a).symm.toLinearMap

/-- The action of the currents of nonnegative weight. -/
private def borelAction (h : L) : UniversalEnvelopingAlgebra K (borelLoops Φ hΦ hΦs h) →ₐ[K]
    CentralQuotient K (centralElement c) a :=
  (negativeEnvelopingHom Φ hΦ hΦs a).comp
    (UniversalEnvelopingAlgebra.map K (borelLoops Φ hΦ hΦs h).incl)

/-- The action of the currents of negative weight. -/
private def negAction (h : L) : UniversalEnvelopingAlgebra K (negLoops Φ hΦ hΦs h) →ₐ[K]
    CentralQuotient K (centralElement c) a :=
  (negativeEnvelopingHom Φ hΦ hΦs a).comp
    (UniversalEnvelopingAlgebra.map K (negLoops Φ hΦ hΦs h).incl)

variable {Φ hΦ hΦs a}

private theorem vacuumCartanProjection_smul_smul (hβ : IsLeviCharacter h β) (u v) :
    vacuumCartanProjection D a hβ (negAction Φ hΦ hΦs a h u • borelAction Φ hΦ hΦs a h v • Ω) =
      Coalgebra.counit (R := K) u •
        UniversalEnvelopingAlgebra.lift K (loopCharacter D Φ hΦ hΦs hβ) v := by
  rw [negAction, borelAction, AlgHom.comp_apply, AlgHom.comp_apply, ← mul_smul, ← map_mul,
    vacuumCartanProjection]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, vacuumPBWEquiv_symm_smul_vacuum,
    LieSubalgebra.mulEquiv_symm_mul, TensorProduct.map_tmul, TensorProduct.lid_tmul,
    AlgHom.toLinearMap_apply]

/-- The Cartan projection of the vacuum is `1`. -/
@[simp]
theorem vacuumCartanProjection_vacuum (hβ : IsLeviCharacter h β) :
    vacuumCartanProjection D a hβ Ω = 1 := by
  simpa using vacuumCartanProjection_smul_smul (a := a) D hβ 1 1

private theorem vacuumCartanProjection_borelAction (hβ : IsLeviCharacter h β) (v) :
    vacuumCartanProjection D a hβ (borelAction Φ hΦ hΦs a h v • Ω) =
        UniversalEnvelopingAlgebra.lift K (loopCharacter D Φ hΦ hΦs hβ) v := by
  simpa using vacuumCartanProjection_smul_smul (a := a) D hβ 1 v

omit [CharZero K] in
private theorem negativeEnvelopingHom_ι_negativeMode (n : ℕ) (x : L) :
    negativeEnvelopingHom Φ hΦ hΦs a
      (UniversalEnvelopingAlgebra.ι K (negativeMode Φ hΦ hΦs n x)) = ι[x, -(n : ℤ) - 1] := by
  rw [negativeMode_apply, negativeEnvelopingHom_ι_negativeSingle]

omit [CharZero K] in
private theorem borelAction_ι_mul_smul {n : ℕ} {x : L}
    (hx : negativeMode Φ hΦ hΦs n x ∈ borelLoops Φ hΦ hΦs h) (u) (v : V) :
    borelAction Φ hΦ hΦs a h (UniversalEnvelopingAlgebra.ι K ⟨_, hx⟩ * u) • v =
      ι[x, -(n : ℤ) - 1] • borelAction Φ hΦ hΦs a h u • v := by
  rw [map_mul, mul_smul, borelAction, AlgHom.comp_apply, map_ι, LieSubalgebra.coe_incl,
    negativeEnvelopingHom_ι_negativeMode]

omit [CharZero K] in
private theorem negAction_ι_mul_smul {n : ℕ} {x : L}
    (hx : negativeMode Φ hΦ hΦs n x ∈ negLoops Φ hΦ hΦs h) (u) (v : V) :
    negAction Φ hΦ hΦs a h (UniversalEnvelopingAlgebra.ι K ⟨_, hx⟩ * u) • v =
      ι[x, -(n : ℤ) - 1] • negAction Φ hΦ hΦs a h u • v := by
  rw [map_mul, mul_smul, negAction, AlgHom.comp_apply, map_ι, LieSubalgebra.coe_incl,
    negativeEnvelopingHom_ι_negativeMode]

/-- Every vector is a sum of ordered products. -/
private theorem ordered_induction (hβ : IsLeviCharacter h β) {q : V → Prop}
    (add : ∀ v w, q v → q w → q (v + w))
    (smul_smul : ∀ u v, q (negAction Φ hΦ hΦs a h u • borelAction Φ hΦ hΦs a h v • Ω)) (v : V) :
    q v := by
  obtain ⟨u, rfl⟩ := (vacuumPBWEquiv Φ hΦ hΦs a).surjective v
  obtain ⟨t, rfl⟩ :=
    (LieSubalgebra.mulEquiv _ _ (isCompl_negLoops_borelLoops Φ hΦ hΦs hβ)).surjective u
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [LieSubalgebra.mulEquiv_tmul, vacuumPBWEquiv_apply, map_mul, mul_smul]
    exact smul_smul u v
  | add t t' ht ht' => simpa only [map_add] using add _ _ ht ht'

omit [CharZero K] in
private theorem mem_weightVectors_neg_one {x : L} {j : ℕ} (hx : ⁅h, x⁆ = -((j + 1 : ℕ) : K) • x) :
    x ∈ weightVectors (K := K) (-h) 1 :=
  ⟨j, by rw [neg_lie, hx, neg_smul, neg_neg]; push_cast; rw [add_comm]⟩

/-- Induction on the vacuum module by the modes of negative weight. -/
private theorem triangular_induction (hβ : IsLeviCharacter h β) {q : V → Prop}
    (add : ∀ v w, q v → q w → q (v + w)) (smul : ∀ (r : K) v, q v → q (r • v))
    (borel : ∀ u, q (borelAction Φ hΦ hΦs a h u • Ω))
    (neg : ∀ (n j : ℕ) (x : L), ⁅h, x⁆ = -((j + 1 : ℕ) : K) • x → ∀ v, q v →
      q (ι[x, -(n : ℤ) - 1] • v)) (v : V) : q v := by
  refine ordered_induction hβ add (fun u w ↦ ?_) v
  induction u using loopEnveloping_induction with
  | one => simpa using borel w
  | add u u' hu hu' => simpa only [map_add, add_smul] using add _ _ hu hu'
  | smul r u hu => simpa only [map_smul, smul_assoc] using smul r _ hu
  | mode n x hx u hu =>
    rw [negAction_ι_mul_smul]
    obtain ⟨j, hj⟩ := hx
    refine neg n j x ?_ _ hu
    rw [neg_lie, neg_eq_iff_eq_neg] at hj
    rw [hj, neg_smul]
    push_cast
    rw [add_comm]

/-- **The modes of negative weight are killed on the left by the Cartan projection.** -/
theorem vacuumCartanProjection_smul_of_neg (hβ : IsLeviCharacter h β) {n j : ℕ} {x : L}
    (hx : ⁅h, x⁆ = -((j + 1 : ℕ) : K) • x) (v : V) :
    vacuumCartanProjection D a hβ (ι[x, -(n : ℤ) - 1] • v) = 0 := by
  have hmem : negativeMode Φ hΦ hΦs n x ∈ negLoops Φ hΦ hΦs h :=
    negativeMode_mem_loops (weightVectors_subset _ _ (mem_weightVectors_neg_one hx)) n
  induction v using ordered_induction hβ with
  | add v w hv hw => rw [smul_add, map_add, hv, hw, add_zero]
  | smul_smul u v =>
    rw [← negAction_ι_mul_smul hmem, vacuumCartanProjection_smul_smul,
      Bialgebra.counit_mul, UniversalEnvelopingAlgebra.counit_ι, zero_mul, zero_smul]

/-- The Cartan projection on the modes of nonnegative weight, applied to a vector of the submodule
generated from the vacuum by the currents of nonnegative weight. -/
private theorem vacuumCartanProjection_smul_borelAction (hβ : IsLeviCharacter h β) (n : ℕ) {x : L}
    (hx : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 0) (u) :
    vacuumCartanProjection D a hβ (ι[x, -(n : ℤ) - 1] • borelAction Φ hΦ hΦs a h u • Ω) =
      modeValue β D n x * vacuumCartanProjection D a hβ (borelAction Φ hΦ hΦs a h u • Ω) := by
  have hmem : negativeMode Φ hΦ hΦs n x ∈ borelLoops Φ hΦ hΦs h := negativeMode_mem_loops hx n
  rw [← borelAction_ι_mul_smul hmem, vacuumCartanProjection_borelAction,
    vacuumCartanProjection_borelAction, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply]
  congr 1
  exact currentValue_negativeMode D Φ hΦ hΦs n x

omit [CharZero K] in
/-- The commutation of two modes whose indices do not add up to zero. -/
private theorem mode_smul_mode_smul (x y : L) {m n : ℤ} (hmn : m + n ≠ 0) (v : V) :
    ι[x, m] • ι[y, n] • v = ι[y, n] • ι[x, m] • v + ι[⁅x, y⁆, m + n] • v := by
  have H := congrArg (· • v) (envelopingι_single_tmul_mul_sub_mul Φ hΦ hΦs a x y m n)
  simp only [ite_eq_right hmn, map_zero, add_zero, sub_smul, mul_smul] at H
  rw [← H, add_sub_cancel]

omit [CharZero K] in
private theorem vacuumTranslation_mode_smul (x : L) (n : ℕ) (v : V) :
    vacuumTranslation Φ hΦ hΦs a (ι[x, -(n : ℤ) - 1] • v) =
      ι[x, -(n : ℤ) - 1] • vacuumTranslation Φ hΦ hΦs a v +
        ((n + 1 : ℕ) : K) • ι[x, -((n + 1 : ℕ) : ℤ) - 1] • v := by
  have H := vacuumTranslation_ncoeff_currentField_apply (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a)
    x (-(n : ℤ) - 1) v
  simp only [ncoeff_currentField, envelopingAction_apply] at H
  rw [H, sub_eq_add_neg, ← neg_smul,
    show -(n : ℤ) - 1 - 1 = -((n + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
  congr 2
  push_cast
  ring

/-- **The modes of the centralizer of `h` act by their values under the Cartan projection**:
`p (x₋ₙ₋₁ v) = (δⁿ (β x) / n!) p v` if `[h, x] = 0`. -/
theorem vacuumCartanProjection_smul_of_lie_eq_zero (hβ : IsLeviCharacter h β) (n : ℕ) {x : L}
    (hx : ⁅h, x⁆ = 0) (v : V) :
    vacuumCartanProjection D a hβ (ι[x, -(n : ℤ) - 1] • v) =
      (n.factorial : K)⁻¹ • D^[n] (β x) * vacuumCartanProjection D a hβ v := by
  have hval : modeValue β D n x = (n.factorial : K)⁻¹ • D^[n] (β x) := by
    rw [modeValue, LinearMap.smul_apply, LinearMap.comp_apply, pow_apply_eq_iterate,
      Derivation.coeFn_coe]
  rw [← hval]
  induction v using triangular_induction hβ with
  | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, mul_add]
  | smul r v hv => rw [smul_comm, map_smul, hv, map_smul, mul_smul_comm]
  | borel u =>
    exact vacuumCartanProjection_smul_borelAction D hβ n
      (weightVectors_subset h 0 ⟨0, by simpa using hx⟩) u
  | neg k j y hy v _ =>
    have hxy : ⁅h, ⁅x, y⁆⁆ = -((j + 1 : ℕ) : K) • ⁅x, y⁆ := by
      rw [leibniz_lie, hx, zero_lie, zero_add, hy, lie_smul]
    rw [mode_smul_mode_smul x y (by omega), map_add, vacuumCartanProjection_smul_of_neg D hβ hy,
      vacuumCartanProjection_smul_of_neg D hβ hy,
      show -(n : ℤ) - 1 + (-(k : ℤ) - 1) = -((n + k + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
      vacuumCartanProjection_smul_of_neg D hβ hxy, mul_zero, add_zero]

/-- The vectors generated from the vacuum by the currents of nonnegative weight. -/
private def borelVectors (h : L) : Submodule K V :=
  LinearMap.range
    ((LinearMap.toSpanSingleton (CentralQuotient K (centralElement c) a) V Ω).restrictScalars K ∘ₗ
      (borelAction Φ hΦ hΦs a h).toLinearMap)

omit [CharZero K] in
private theorem borelAction_smul_mem (u) : borelAction Φ hΦ hΦs a h u • Ω ∈ borelVectors h :=
  ⟨u, rfl⟩

omit [CharZero K] in
private theorem mode_smul_mem_borelVectors (n : ℕ) {x : L}
    (hx : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 0) {v : V} (hv : v ∈ borelVectors h) :
    ι[x, -(n : ℤ) - 1] • v ∈ borelVectors h := by
  obtain ⟨u, rfl⟩ := hv
  exact ⟨_, borelAction_ι_mul_smul (negativeMode_mem_loops hx n) u Ω⟩

private theorem vacuumCartanProjection_smul_of_mem (hβ : IsLeviCharacter h β) (n : ℕ) {x : L}
    (hx : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 0) {v : V} (hv : v ∈ borelVectors h) :
    vacuumCartanProjection D a hβ (ι[x, -(n : ℤ) - 1] • v) =
      modeValue β D n x * vacuumCartanProjection D a hβ v := by
  obtain ⟨u, rfl⟩ := hv
  exact vacuumCartanProjection_smul_borelAction D hβ n hx u

/-- **The Cartan projection intertwines the translation operator with the derivation.** -/
@[simp]
theorem vacuumCartanProjection_vacuumTranslation (hβ : IsLeviCharacter h β) (v : V) :
    vacuumCartanProjection D a hβ (vacuumTranslation Φ hΦ hΦs a v) =
      D (vacuumCartanProjection D a hβ v) := by
  induction v using triangular_induction hβ with
  | add v w hv hw => simp only [map_add, hv, hw]
  | smul r v hv => rw [map_smul, map_smul, hv, map_smul, D.map_smul]
  | borel u =>
    refine (?_ :
      vacuumTranslation Φ hΦ hΦs a (borelAction Φ hΦ hΦs a h u • Ω) ∈ borelVectors h ∧ _).2
    induction u using loopEnveloping_induction with
    | one => simp
    | add u u' hu hu' =>
      simp only [map_add, add_smul]
      exact ⟨add_mem hu.1 hu'.1, by rw [hu.2, hu'.2]⟩
    | smul r u hu =>
      simp only [map_smul, smul_assoc, D.map_smul]
      exact ⟨Submodule.smul_mem _ r hu.1, by rw [hu.2]⟩
    | mode n x hx u hu =>
      have hx := weightVectors_subset h 0 hx
      have hu' := borelAction_smul_mem (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) (h := h) u
      rw [borelAction_ι_mul_smul, vacuumTranslation_mode_smul]
      refine ⟨add_mem (mode_smul_mem_borelVectors n hx hu.1)
        (Submodule.smul_mem _ _ (mode_smul_mem_borelVectors _ hx hu')), ?_⟩
      rw [map_add, LinearMap.map_smul, vacuumCartanProjection_smul_of_mem D hβ n hx hu.1,
        vacuumCartanProjection_smul_of_mem D hβ _ hx hu', hu.2,
        vacuumCartanProjection_smul_of_mem D hβ n hx hu', D.leibniz, derivation_modeValue,
        smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_comm (vacuumCartanProjection D a hβ _)]
  | neg n j x hx v _ =>
    simp only [vacuumTranslation_mode_smul, map_add, LinearMap.map_smul,
      vacuumCartanProjection_smul_of_neg D hβ hx, smul_zero, add_zero, map_zero]

/-- **The zeroth modes of the centralizer of `h` are killed by the Cartan projection.** -/
theorem vacuumCartanProjection_zero_mode_smul (hβ : IsLeviCharacter h β) {x : L}
    (hx : ⁅h, x⁆ = 0) (v : V) : vacuumCartanProjection D a hβ (ι[x, 0] • v) = 0 := by
  have hx₀ : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 0 :=
    weightVectors_subset h 0 ⟨0, by simpa using hx⟩
  have hcomm (y : L) (n : ℕ) (v : V) : ι[x, 0] • ι[y, -(n : ℤ) - 1] • v =
      ι[y, -(n : ℤ) - 1] • ι[x, 0] • v + ι[⁅x, y⁆, -(n : ℤ) - 1] • v := by
    simpa only [zero_add] using
      mode_smul_mode_smul (a := a) x y (by omega : 0 + (-(n : ℤ) - 1) ≠ 0) v
  induction v using triangular_induction hβ with
  | add v w hv hw => rw [smul_add, map_add, hv, hw, add_zero]
  | smul r v hv => rw [smul_comm, LinearMap.map_smul, hv, smul_zero]
  | borel u =>
    refine (?_ : ι[x, 0] • borelAction Φ hΦ hΦs a h u • Ω ∈ borelVectors h ∧ _).2
    induction u using loopEnveloping_induction with
    | one =>
      rw [map_one (borelAction Φ hΦ hΦs a h), one_smul,
        envelopingι_smul_vacuum (single_tmul_mem_orderSubmodule K L le_rfl 1 x)]
      exact ⟨zero_mem _, map_zero _⟩
    | add u u' hu hu' =>
      simp only [map_add, add_smul, smul_add]
      exact ⟨add_mem hu.1 hu'.1, by rw [hu.2, hu'.2, add_zero]⟩
    | smul r u hu =>
      rw [map_smul, smul_assoc, smul_comm, LinearMap.map_smul]
      exact ⟨Submodule.smul_mem _ r hu.1, by rw [hu.2, smul_zero]⟩
    | mode n y hy u hu =>
      have hy := weightVectors_subset h 0 hy
      have hxy : ⁅x, y⁆ ∈ (LieFiltration.ofEigenspaceAd K h).layer 0 := by
        simpa using (LieFiltration.ofEigenspaceAd K h).lie_mem hx₀ hy
      have hu' := borelAction_smul_mem (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) (h := h) u
      rw [borelAction_ι_mul_smul, hcomm]
      refine ⟨add_mem (mode_smul_mem_borelVectors n hy hu.1) (mode_smul_mem_borelVectors n hxy hu'),
        ?_⟩
      rw [map_add, vacuumCartanProjection_smul_of_mem D hβ n hy hu.1, hu.2,
        vacuumCartanProjection_smul_of_mem D hβ n hxy hu', mul_zero, zero_add,
        modeValue, LinearMap.smul_apply, LinearMap.comp_apply, hβ.map_lie_of_mem hx₀ hy, map_zero,
        smul_zero, zero_mul]
  | neg n j y hy v _ =>
    have hxy : ⁅h, ⁅x, y⁆⁆ = -((j + 1 : ℕ) : K) • ⁅x, y⁆ := by
      rw [leibniz_lie, hx, zero_lie, zero_add, hy, lie_smul]
    rw [hcomm, map_add, vacuumCartanProjection_smul_of_neg D hβ hy,
      vacuumCartanProjection_smul_of_neg D hβ hxy, add_zero]

/-! ### Multiplicativity on the center -/

/-- The sum of the eigenspaces of the zeroth mode of `h` at the natural numbers. -/
private def nonnegVectors (h : L) : Submodule K V :=
  ⨆ k : ℕ, (envelopingAction (M := V) Φ hΦ hΦs a (HahnSeries.single 0 1 ⊗ₜ[K] h)).eigenspace (k : K)

omit [CharZero K] in
/-- A mode of a vector of weight `j` for `ad h` raises the eigenvalue of the zeroth mode of `h` by
`j`. -/
private theorem mode_smul_mem_eigenspace {x : L} {j k : K} (hx : ⁅h, x⁆ = j • x) (n : ℕ) {v : V}
    (hv : v ∈ (envelopingAction (M := V) Φ hΦ hΦs a (HahnSeries.single 0 1 ⊗ₜ[K] h)).eigenspace k) :
    ι[x, -(n : ℤ) - 1] • v ∈ (envelopingAction (M := V) Φ hΦ hΦs a
      (HahnSeries.single 0 1 ⊗ₜ[K] h)).eigenspace (k + j) := by
  rw [Module.End.mem_eigenspace_iff, envelopingAction_apply] at hv ⊢
  rw [mode_smul_mode_smul h x (by omega), hv, zero_add, hx, TensorProduct.tmul_smul, map_smul,
    smul_assoc, smul_comm, add_smul]

omit [CharZero K] in
private theorem mode_smul_mem_nonnegVectors {x : L} {j : ℕ} (hx : ⁅h, x⁆ = (j : K) • x) (n : ℕ)
    {v : V} (hv : v ∈ nonnegVectors h) : ι[x, -(n : ℤ) - 1] • v ∈ nonnegVectors h := by
  induction hv using Submodule.iSup_induction' with
  | mem k v hv =>
    refine Submodule.mem_iSup_of_mem (k + j) ?_
    rw [Nat.cast_add]
    exact mode_smul_mem_eigenspace hx n hv
  | zero => rw [smul_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [smul_add]; exact add_mem hv hw

/-- The modes of positive weight send the vectors of nonnegative weight to the kernel of the Cartan
projection. -/
private theorem vacuumCartanProjection_smul_of_pos (hβ : IsLeviCharacter h β) {x : L} {j : ℕ}
    (hx : ⁅h, x⁆ = ((j + 1 : ℕ) : K) • x) (n : ℕ) {v : V} (hv : v ∈ nonnegVectors h) :
    vacuumCartanProjection D a hβ (ι[x, -(n : ℤ) - 1] • v) = 0 := by
  induction hv using Submodule.iSup_induction' with
  | mem k v hv =>
    have H := vacuumCartanProjection_zero_mode_smul (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) D hβ
      (lie_self h) (ι[x, -(n : ℤ) - 1] • v)
    have hv' := mode_smul_mem_eigenspace hx n hv
    rw [Module.End.mem_eigenspace_iff, envelopingAction_apply] at hv'
    rw [hv', LinearMap.map_smul] at H
    exact (smul_eq_zero_iff_right (by norm_cast)).1 H
  | zero => rw [smul_zero, map_zero]
  | add v w _ _ hv hw => rw [smul_add, map_add, hv, hw, add_zero]

/-- The Cartan projection is multiplicative on `u • s` if `s` is killed by the zeroth mode of
`h`. -/
private theorem vacuumCartanProjection_borelAction_smul (hβ : IsLeviCharacter h β) {s : V}
    (hs : ι[h, 0] • s = 0) (u) :
    vacuumCartanProjection D a hβ (borelAction Φ hΦ hΦs a h u • s) =
      vacuumCartanProjection D a hβ (borelAction Φ hΦ hΦs a h u • Ω) *
        vacuumCartanProjection D a hβ s := by
  refine (?_ : borelAction Φ hΦ hΦs a h u • s ∈ nonnegVectors h ∧ _).2
  induction u using loopEnveloping_induction with
  | one =>
    refine ⟨Submodule.mem_iSup_of_mem 0 ?_, by simp⟩
    rw [Module.End.mem_eigenspace_iff, envelopingAction_apply, map_one (borelAction Φ hΦ hΦs a h),
      one_smul, hs, Nat.cast_zero, zero_smul]
  | add u u' hu hu' =>
    simp only [map_add, add_smul, add_mul]
    exact ⟨add_mem hu.1 hu'.1, by rw [hu.2, hu'.2]⟩
  | smul r u hu =>
    simp only [map_smul, smul_assoc, smul_mul_assoc]
    exact ⟨Submodule.smul_mem _ r hu.1, by rw [hu.2]⟩
  | mode n x hx u hu =>
    have hx₀ := weightVectors_subset h 0 hx
    obtain ⟨j, hj⟩ := hx
    rw [zero_add, Int.cast_natCast] at hj
    rw [borelAction_ι_mul_smul, borelAction_ι_mul_smul]
    refine ⟨mode_smul_mem_nonnegVectors hj n hu.1, ?_⟩
    rw [vacuumCartanProjection_smul_borelAction D hβ n hx₀]
    cases j with
    | zero =>
      have hj : ⁅h, x⁆ = 0 := by simpa using hj
      rw [vacuumCartanProjection_smul_of_lie_eq_zero D hβ n hj, hu.2, mul_assoc, modeValue,
        LinearMap.smul_apply, LinearMap.comp_apply, pow_apply_eq_iterate, Derivation.coeFn_coe]
    | succ j =>
      rw [vacuumCartanProjection_smul_of_pos D hβ hj n hu.1, modeValue, LinearMap.smul_apply,
        LinearMap.comp_apply, hβ.apply_eq_zero (Nat.cast_ne_zero.2 j.succ_ne_zero) hj, map_zero,
        smul_zero, zero_mul, zero_mul]

/-- **The Cartan projection is linear over the center** of the affine vertex algebra, which acts on
the target through its own Cartan projection. -/
theorem vacuumCartanProjection_center_smul (hβ : IsLeviCharacter h β)
    (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) (v : V) :
    vacuumCartanProjection D a hβ (z • v) =
      vacuumCartanProjection D a hβ (z : V) * vacuumCartanProjection D a hβ v := by
  induction v using triangular_induction hβ with
  | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, mul_add]
  | smul r v hv =>
    rw [← FormalVertexAxioms.centerToEnd_apply_eq_smul, map_smul,
      FormalVertexAxioms.centerToEnd_apply_eq_smul, map_smul, hv, map_smul, mul_smul_comm]
  | borel u =>
    have hz : ι[h, 0] • (z : V) = 0 :=
      (mem_center_vacuumFormalVertexAxioms_iff_forall_envelopingι_smul_eq_zero Φ hΦ hΦs a _).1
        z.property _ (single_tmul_mem_orderSubmodule K L le_rfl 1 h)
    rw [← smul_comm, center_vacuumFormalVertexAxioms_smul_vacuum,
      vacuumCartanProjection_borelAction_smul D hβ hz, mul_comm]
  | neg n j x hx v _ =>
    rw [← smul_comm, vacuumCartanProjection_smul_of_neg D hβ hx,
      vacuumCartanProjection_smul_of_neg D hβ hx, mul_zero]

variable (Φ hΦ hΦs a) in
/-- **The Harish-Chandra homomorphism** of the center of the affine vertex algebra, for a Levi
character with values in a differential algebra: the restriction of the Cartan projection. -/
def harishChandraHom (hβ : IsLeviCharacter h β) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).center →ₐ[K] A :=
  AlgHom.ofLinearMap
    (vacuumCartanProjection D a hβ ∘ₗ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center.subtype)
    (by simp [FormalVertexAxioms.coe_center_one])
    (fun z w ↦ by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      rw [← FormalVertexAxioms.center_smul_coe, vacuumCartanProjection_center_smul])

/-- The Harish-Chandra homomorphism is the restriction of the Cartan projection. -/
theorem harishChandraHom_apply (hβ : IsLeviCharacter h β)
    (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    harishChandraHom D Φ hΦ hΦs a hβ z = vacuumCartanProjection D a hβ (z : V) :=
  (rfl)

/-- **The Harish-Chandra homomorphism is a homomorphism of differential algebras.** -/
@[simp]
theorem harishChandraHom_centerDerivation (hβ : IsLeviCharacter h β)
    (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    harishChandraHom D Φ hΦ hΦs a hβ
        ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation z) =
      D (harishChandraHom D Φ hΦ hΦs a hβ z) := by
  rw [harishChandraHom_apply, harishChandraHom_apply,
    FormalVertexAxioms.coe_centerDerivation_apply, vacuumFormalVertexAxioms_translation,
    vacuumCartanProjection_vacuumTranslation]

end Projection

end TauCeti.CurrentAlgebra
