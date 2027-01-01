/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.Center
public import TauCeti.Algebra.Lie.Filtration.LeviCharacter
import TauCeti.Algebra.Lie.Current.Grading
import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition

/-!
# The Harish-Chandra homomorphism of the vacuum module

Let `L` be a Lie algebra over a field `K` of characteristic zero, and let `h ∈ L` be an element for
which `ad h` is diagonalizable with integer eigenvalues. Then `L = L₋ ⊕ L₀ ⊕ L₊`, where `L₀` is the
centralizer of `h`, and `L₋` and `L₊` are the sums of the eigenspaces for the negative and for the
positive eigenvalues. Let `A` be a commutative `K`-algebra with a derivation `δ`, and let
`β : L → A` be a linear map that vanishes on `L₋`, on `L₊` and on `[L₀, L₀]`
(`TauCeti.IsLeviCharacter`), that is a character of `L₀` extended by zero. The main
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

* `TauCeti.CurrentAlgebra.vacuumCartanProjection`: the Cartan projection `V → A`.
* `TauCeti.CurrentAlgebra.harishChandraHom`: the Harish-Chandra homomorphism `𝔷 → A`.

## Main results

* `TauCeti.CurrentAlgebra.vacuumCartanProjection_smul_eq_zero_of_neg`,
  `TauCeti.CurrentAlgebra.vacuumCartanProjection_smul_of_lie_eq_zero`: the Cartan projection on the
  modes of `L₋` and of `L₀`.
* `TauCeti.CurrentAlgebra.vacuumCartanProjection_eq_zero_of_mem_eigenspace`: the Cartan projection
  vanishes on the vectors of nonzero weight for `h₀`.
* `TauCeti.CurrentAlgebra.vacuumCartanProjection_vacuumTranslation`: the Cartan projection
  intertwines translation with the derivation.
* `TauCeti.CurrentAlgebra.eq_vacuumCartanProjection`: these properties determine the Cartan
  projection.
* `TauCeti.CurrentAlgebra.map_vacuumCartanProjection`,
  `TauCeti.CurrentAlgebra.map_harishChandraHom`: the Cartan projection and the Harish-Chandra
  homomorphism are natural in the differential algebra.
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

section Projection

variable {K L A : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [CommRing A] [Algebra K A] {h : L} {β : L →ₗ[K] A} (D : Derivation K A A)
variable (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

local notation "N" => negativeLieSubalgebra Φ hΦ hΦs
local notation "V" => VacuumModule Φ hΦ hΦs a
local notation "Ω" => vacuum Φ hΦ hΦs a
local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "ι[" x ", " m "]" => envelopingι c a (HahnSeries.single m (1 : K) ⊗ₜ[K] x)

/-- The negative currents whose coefficients have weights `≥ i`, for `i ≥ 0`. -/
private abbrev layerLoops (h : L) {i : ℤ} (hi : 0 ≤ i) : LieSubalgebra K N :=
  negativeLoopSubalgebra Φ hΦ hΦs ((LieFiltration.ofEigenspaceAd K h).layerLieSubalgebra i hi)

omit [CharZero K] in
variable {Φ hΦ hΦs} in
private theorem mem_layerLoops_iff {h : L} {i : ℤ} {hi : 0 ≤ i} {z : N} :
    z ∈ layerLoops Φ hΦ hΦs h hi ↔
      ∀ n, negativeModeCoeff Φ hΦ hΦs n z ∈ (LieFiltration.ofEigenspaceAd K h).layer i := by
  simp

omit [CharZero K] in
variable {Φ hΦ hΦs} in
private theorem negativeMode_mem_layerLoops {h x : L} {i : ℤ} (hi : 0 ≤ i)
    (hx : x ∈ (LieFiltration.ofEigenspaceAd K h).layer i) (n : ℕ) :
    negativeMode Φ hΦ hΦs n x ∈ layerLoops Φ hΦ hΦs h hi :=
  negativeMode_mem_negativeLoopSubalgebra_iff.2 <|
    (LieFiltration.mem_layerLieSubalgebra_iff _ i hi).2 hx

/-- Negative currents with coefficients of negative weight. -/
private abbrev negLoops (h : L) : LieSubalgebra K N :=
  layerLoops Φ hΦ hΦs (-h) zero_le_one

/-- Negative currents with coefficients of nonnegative weight. -/
private abbrev borelLoops (h : L) : LieSubalgebra K N :=
  layerLoops Φ hΦ hΦs h le_rfl

variable (β) in
/-- The value `δⁿ (β x) / n!` of the character on the mode `x₋ₙ₋₁`. -/
private def modeValue (n : ℕ) : L →ₗ[K] A :=
  (n.factorial : K)⁻¹ • (((D : A →ₗ[K] A) ^ n) ∘ₗ β)

omit [CharZero K] in
private theorem modeValue_apply (n : ℕ) (x : L) :
    modeValue β D n x = (n.factorial : K)⁻¹ • D^[n] (β x) := by
  rw [modeValue, LinearMap.smul_apply, LinearMap.comp_apply, pow_apply_eq_iterate,
    Derivation.coeFn_coe]

private theorem derivation_modeValue (n : ℕ) (x : L) :
    D (modeValue β D n x) = ((n + 1 : ℕ) : K) • modeValue β D (n + 1) x := by
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  simp only [modeValue_apply, D.map_smul, Function.iterate_succ_apply', smul_smul,
    Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_inv_cancel_left₀ hn]

variable (β) in
/-- The linear form on the negative currents given by `modeValue`. -/
private def currentValue : N →ₗ[K] A :=
  DirectSum.toModule K ℕ A (modeValue β D) ∘ₗ (negativeModeEquiv Φ hΦ hΦs).symm.toLinearMap

omit [CharZero K] in
private theorem currentValue_negativeMode (n : ℕ) (x : L) :
    currentValue β D Φ hΦ hΦs (negativeMode Φ hΦ hΦs n x) = modeValue β D n x := by
  rw [currentValue, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← negativeModeEquiv_lof,
    LinearEquiv.symm_apply_apply, DirectSum.toModule_lof]

/-- The character of the currents of nonnegative weight. -/
private def loopCharacter (hβ : IsLeviCharacter h β) : borelLoops Φ hΦ hΦs h →ₗ⁅K⁆ A where
  toLinearMap := currentValue β D Φ hΦ hΦs ∘ₗ (borelLoops Φ hΦ hΦs h).toSubmodule.subtype
  map_lie' {z w} := by
    have : HasUniqueDiv A := .of_isTorsionFree K A
    rw [Ring.lie_def, mul_comm, sub_self]
    refine lie_negativeMode_induction (S := (LieFiltration.ofEigenspaceAd K h).layer 0)
      (p := fun z ↦ currentValue β D Φ hΦ hΦs z = 0) (map_zero _)
      (fun _ _ h h' ↦ by rw [map_add, h, h', add_zero]) (fun n x hx y hy ↦ ?_)
      (mem_layerLoops_iff.1 z.property) (mem_layerLoops_iff.1 w.property)
    rw [currentValue_negativeMode, modeValue_apply, hβ.apply_lie_eq_zero_of_mem_layer_zero hx hy,
      iterate_map_zero, smul_zero]

private theorem loopCharacter_apply (hβ : IsLeviCharacter h β) (z : borelLoops Φ hΦ hΦs h) :
    loopCharacter D Φ hΦ hΦs hβ z = currentValue β D Φ hΦ hΦs z := rfl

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
    {q : UniversalEnvelopingAlgebra K (layerLoops Φ hΦ hΦs h hi) → Prop}
    (one : q 1) (add : ∀ u v, q u → q v → q (u + v)) (smul : ∀ (r : K) u, q u → q (r • u))
    (mode : ∀ n, ∀ x, ∀ hx : x ∈ weightVectors (K := K) h i, ∀ u, q u →
      q (UniversalEnvelopingAlgebra.ι K
        ⟨negativeMode Φ hΦ hΦs n x,
          negativeMode_mem_layerLoops hi (weightVectors_subset h i hx) n⟩ * u))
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
    let Q : Submodule K (layerLoops Φ hΦ hΦs h hi) :=
      { carrier := {z | q (UniversalEnvelopingAlgebra.ι K z * v)}
        zero_mem' := by simpa using zero
        add_mem' := fun hz hw ↦ by
          simpa only [Set.mem_ofPred_eq, map_add, add_mul] using add _ _ hz hw
        smul_mem' := fun r _ hz ↦ by
          simpa only [Set.mem_ofPred_eq, map_smul, smul_mul_assoc] using smul r _ hz }
    have hQ : z ∈ Q.map (layerLoops Φ hΦ hΦs h hi).toSubmodule.subtype := by
      refine negativeMode_induction (S := (LieFiltration.ofEigenspaceAd K h).layer i)
        (zero_mem _) (fun _ _ ↦ add_mem) (fun n x hx ↦ ?_) (mem_layerLoops_iff.1 hz)
      have hle : Submodule.span K (weightVectors (K := K) h i) ≤
          (Q.map (layerLoops Φ hΦ hΦs h hi).toSubmodule.subtype).comap
            (negativeMode Φ hΦ hΦs n) :=
        Submodule.span_le.2 fun x hx ↦ ⟨_, mode n x hx v hv, rfl⟩
      exact hle (layer_le_span_weightVectors h i hx)
    obtain ⟨w, hw, rfl⟩ := hQ
    exact hw

/-! ### The Cartan projection -/

private theorem isCompl_negLoops_borelLoops (hβ : IsLeviCharacter h β) :
    IsCompl (negLoops Φ hΦ hΦs h).toSubmodule (borelLoops Φ hΦ hΦs h).toSubmodule :=
  isCompl_negativeLoopSubalgebra <| by
    simpa using (LieFiltration.isCompl_ofEigenspaceAd_layer_layer_neg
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

/-- Induction on the vacuum module by the modes of negative weight. -/
private theorem triangular_induction (hβ : IsLeviCharacter h β) {q : V → Prop}
    (add : ∀ v w, q v → q w → q (v + w)) (smul : ∀ (r : K) v, q v → q (r • v))
    (borel : ∀ u, q (borelAction Φ hΦ hΦs a h u • Ω))
    (neg : ∀ (n : ℕ), ∀ x ∈ (LieFiltration.ofEigenspaceAd K (-h)).layer 1, ∀ v, q v →
      q (ι[x, -(n : ℤ) - 1] • v)) (v : V) : q v := by
  refine ordered_induction hβ add (fun u w ↦ ?_) v
  induction u using loopEnveloping_induction with
  | one => simpa using borel w
  | add u u' hu hu' => simpa only [map_add, add_smul] using add _ _ hu hu'
  | smul r u hu => simpa only [map_smul, smul_assoc] using smul r _ hu
  | mode n x hx u hu =>
    rw [negAction_ι_mul_smul]
    exact neg n x (weightVectors_subset _ _ hx) _ hu

omit [CharZero K] in
/-- The centralizer of `h` preserves the elements of negative weight. -/
private theorem lie_mem_layer_neg_one {x y : L} (hx : ⁅h, x⁆ = 0)
    (hy : y ∈ (LieFiltration.ofEigenspaceAd K (-h)).layer 1) :
    ⁅x, y⁆ ∈ (LieFiltration.ofEigenspaceAd K (-h)).layer 1 := by
  simpa using (LieFiltration.ofEigenspaceAd K (-h)).lie_mem
    (weightVectors_subset (-h) 0 ⟨0, by rw [neg_lie, hx]; simp⟩) hy

/-- **The modes of negative weight are killed on the left by the Cartan projection**:
`p (x₋ₙ₋₁ v) = 0` if `x` is a sum of eigenvectors of `ad h` for negative integers. -/
theorem vacuumCartanProjection_smul_eq_zero_of_neg (hβ : IsLeviCharacter h β) (n : ℕ) {x : L}
    (hx : x ∈ (LieFiltration.ofEigenspaceAd K (-h)).layer 1) (v : V) :
    vacuumCartanProjection D a hβ (ι[x, -(n : ℤ) - 1] • v) = 0 := by
  have hmem : negativeMode Φ hΦ hΦs n x ∈ negLoops Φ hΦ hΦs h :=
    negativeMode_mem_layerLoops zero_le_one hx n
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
  have hmem : negativeMode Φ hΦ hΦs n x ∈ borelLoops Φ hΦ hΦs h :=
    negativeMode_mem_layerLoops le_rfl hx n
  rw [← borelAction_ι_mul_smul hmem, vacuumCartanProjection_borelAction,
    vacuumCartanProjection_borelAction, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply,
    loopCharacter_apply, currentValue_negativeMode]

/-- **The modes of the centralizer of `h` act by their values under the Cartan projection**:
`p (x₋ₙ₋₁ v) = (δⁿ (β x) / n!) p v` if `[h, x] = 0`. -/
theorem vacuumCartanProjection_smul_of_lie_eq_zero (hβ : IsLeviCharacter h β) (n : ℕ) {x : L}
    (hx : ⁅h, x⁆ = 0) (v : V) :
    vacuumCartanProjection D a hβ (ι[x, -(n : ℤ) - 1] • v) =
      (n.factorial : K)⁻¹ • D^[n] (β x) * vacuumCartanProjection D a hβ v := by
  rw [← modeValue_apply]
  induction v using triangular_induction hβ with
  | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, mul_add]
  | smul r v hv => rw [smul_comm, map_smul, hv, map_smul, mul_smul_comm]
  | borel u =>
    exact vacuumCartanProjection_smul_borelAction D hβ n
      (weightVectors_subset h 0 ⟨0, by simpa using hx⟩) u
  | neg k y hy v _ =>
    rw [envelopingι_single_tmul_smul_smul Φ hΦ hΦs a x y (by omega), map_add,
      vacuumCartanProjection_smul_eq_zero_of_neg D hβ _ hy,
      vacuumCartanProjection_smul_eq_zero_of_neg D hβ _ hy,
      show -(n : ℤ) - 1 + (-(k : ℤ) - 1) = -((n + k + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
      vacuumCartanProjection_smul_eq_zero_of_neg D hβ _ (lie_mem_layer_neg_one hx hy), mul_zero,
      add_zero]

/-- The vectors generated from the vacuum by the currents of nonnegative weight. -/
private def borelVectors (h : L) : Submodule K V :=
  LinearMap.range
    ((LinearMap.toSpanSingleton (CentralQuotient K (centralElement c) a) V Ω).restrictScalars K ∘ₗ
      (borelAction Φ hΦ hΦs a h).toLinearMap)

omit [CharZero K] in
private theorem mem_borelVectors_iff {v : V} :
    v ∈ borelVectors h ↔ ∃ u, borelAction Φ hΦ hΦs a h u • Ω = v := by
  simp [borelVectors]

omit [CharZero K] in
private theorem borelAction_smul_mem (u) : borelAction Φ hΦ hΦs a h u • Ω ∈ borelVectors h :=
  mem_borelVectors_iff.2 ⟨u, rfl⟩

omit [CharZero K] in
private theorem mode_smul_mem_borelVectors (n : ℕ) {x : L}
    (hx : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 0) {v : V} (hv : v ∈ borelVectors h) :
    ι[x, -(n : ℤ) - 1] • v ∈ borelVectors h := by
  obtain ⟨u, rfl⟩ := mem_borelVectors_iff.1 hv
  rw [← borelAction_ι_mul_smul (negativeMode_mem_layerLoops le_rfl hx n)]
  exact borelAction_smul_mem _

private theorem vacuumCartanProjection_smul_of_mem (hβ : IsLeviCharacter h β) (n : ℕ) {x : L}
    (hx : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 0) {v : V} (hv : v ∈ borelVectors h) :
    vacuumCartanProjection D a hβ (ι[x, -(n : ℤ) - 1] • v) =
      modeValue β D n x * vacuumCartanProjection D a hβ v := by
  obtain ⟨u, rfl⟩ := mem_borelVectors_iff.1 hv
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
      rw [borelAction_ι_mul_smul, vacuumTranslation_envelopingι_single_neg_sub_one_tmul_smul]
      refine ⟨add_mem (mode_smul_mem_borelVectors n hx hu.1)
        (Submodule.smul_mem _ _ (mode_smul_mem_borelVectors _ hx hu')), ?_⟩
      rw [map_add, LinearMap.map_smul, vacuumCartanProjection_smul_of_mem D hβ n hx hu.1,
        vacuumCartanProjection_smul_of_mem D hβ _ hx hu', hu.2,
        vacuumCartanProjection_smul_of_mem D hβ n hx hu', D.leibniz, derivation_modeValue]
      simp only [smul_eq_mul, Algebra.smul_def]
      ring
  | neg n x hx v _ =>
    simp only [vacuumTranslation_envelopingι_single_neg_sub_one_tmul_smul, map_add,
      LinearMap.map_smul,
      vacuumCartanProjection_smul_eq_zero_of_neg D hβ _ hx, smul_zero, add_zero, map_zero]

/-- **The zeroth modes of the centralizer of `h` are killed by the Cartan projection.** -/
theorem vacuumCartanProjection_zero_mode_smul_eq_zero (hβ : IsLeviCharacter h β) {x : L}
    (hx : ⁅h, x⁆ = 0) (v : V) : vacuumCartanProjection D a hβ (ι[x, 0] • v) = 0 := by
  have : HasUniqueDiv A := .of_isTorsionFree K A
  have hx₀ : x ∈ (LieFiltration.ofEigenspaceAd K h).layer 0 :=
    weightVectors_subset h 0 ⟨0, by simpa using hx⟩
  have hcomm (y : L) (n : ℕ) (v : V) : ι[x, 0] • ι[y, -(n : ℤ) - 1] • v =
      ι[y, -(n : ℤ) - 1] • ι[x, 0] • v + ι[⁅x, y⁆, -(n : ℤ) - 1] • v := by
    simpa only [zero_add] using
      envelopingι_single_tmul_smul_smul Φ hΦ hΦs a x y (by omega : 0 + (-(n : ℤ) - 1) ≠ 0) v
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
        vacuumCartanProjection_smul_of_mem D hβ n hxy hu']
      simp [modeValue_apply, hβ.apply_lie_eq_zero_of_mem_layer_zero hx₀ hy]
  | neg n y hy v _ =>
    rw [hcomm, map_add, vacuumCartanProjection_smul_eq_zero_of_neg D hβ _ hy,
      vacuumCartanProjection_smul_eq_zero_of_neg D hβ _ (lie_mem_layer_neg_one hx hy), add_zero]

/-- **The Cartan projection vanishes on the vectors of nonzero weight**, that is on the eigenvectors
of the zeroth mode of `h` for the nonzero eigenvalues. -/
theorem vacuumCartanProjection_eq_zero_of_mem_eigenspace (hβ : IsLeviCharacter h β) {k : K}
    (hk : k ≠ 0) {v : V} (hv : v ∈ (envelopingAction (M := V) Φ hΦ hΦs a
      (HahnSeries.single 0 (1 : K) ⊗ₜ[K] h)).eigenspace k) :
    vacuumCartanProjection D a hβ v = 0 := by
  have H := vacuumCartanProjection_zero_mode_smul_eq_zero (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
    (a := a) D hβ (lie_self h) v
  rw [Module.End.mem_eigenspace_iff, envelopingAction_apply] at hv
  rw [hv, LinearMap.map_smul] at H
  exact (smul_eq_zero_iff_right hk).1 H

/-! ### Uniqueness and naturality -/

/-- The sum of the eigenspaces of the zeroth mode of `h` at the natural numbers. -/
private def nonnegVectors (h : L) : Submodule K V :=
  ⨆ k : ℕ, (envelopingAction (M := V) Φ hΦ hΦs a (HahnSeries.single 0 1 ⊗ₜ[K] h)).eigenspace (k : K)

omit [CharZero K] in
private theorem mode_smul_mem_nonnegVectors {x : L} {j : ℕ} (hx : ⁅h, x⁆ = (j : K) • x) (n : ℕ)
    {v : V} (hv : v ∈ nonnegVectors h) : ι[x, -(n : ℤ) - 1] • v ∈ nonnegVectors h := by
  induction hv using Submodule.iSup_induction' with
  | mem k v hv =>
    refine Submodule.mem_iSup_of_mem (k + j) ?_
    rw [Nat.cast_add]
    exact envelopingι_single_tmul_smul_mem_eigenspace hx _ hv
  | zero => rw [smul_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [smul_add]; exact add_mem hv hw

/-- A linear map that kills the image of the zeroth mode of `h` vanishes on the modes of positive
weight applied to the vectors of nonnegative weight. -/
private theorem apply_smul_eq_zero_of_pos {q : V →ₗ[K] A} (hq₀ : ∀ v, q (ι[h, 0] • v) = 0) {x : L}
    {j : ℕ} (hx : ⁅h, x⁆ = ((j + 1 : ℕ) : K) • x) (n : ℕ) {v : V} (hv : v ∈ nonnegVectors h) :
    q (ι[x, -(n : ℤ) - 1] • v) = 0 := by
  induction hv using Submodule.iSup_induction' with
  | mem k v hv =>
    have H := hq₀ (ι[x, -(n : ℤ) - 1] • v)
    have hw := envelopingι_single_tmul_smul_mem_eigenspace hx (-(n : ℤ) - 1) hv
    rw [Module.End.mem_eigenspace_iff, envelopingAction_apply] at hw
    rw [hw, map_smul] at H
    exact (smul_eq_zero_iff_right (by norm_cast)).1 H
  | zero => rw [smul_zero, map_zero]
  | add v w _ _ hv hw => rw [smul_add, map_add, hv, hw, add_zero]

variable {D} in
/-- Let a linear map satisfy the rule for the modes of the centralizer of `h` and kill the image of
the zeroth mode of `h`. If `s` is killed by the zeroth mode of `h`, then the map is given on `u • s`
by the character of the currents of nonnegative weight. -/
private theorem apply_borelAction_smul (hβ : IsLeviCharacter h β) {q : V →ₗ[K] A}
    (hq : ∀ (n : ℕ) (x : L), ⁅h, x⁆ = 0 → ∀ v,
      q (ι[x, -(n : ℤ) - 1] • v) = (n.factorial : K)⁻¹ • D^[n] (β x) * q v)
    (hq₀ : ∀ v, q (ι[h, 0] • v) = 0) {s : V} (hs : ι[h, 0] • s = 0) (u) :
    q (borelAction Φ hΦ hΦs a h u • s) =
      UniversalEnvelopingAlgebra.lift K (loopCharacter D Φ hΦ hΦs hβ) u * q s := by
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
    obtain ⟨j, hj⟩ := hx
    rw [zero_add, Int.cast_natCast] at hj
    rw [borelAction_ι_mul_smul, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply,
      loopCharacter_apply, currentValue_negativeMode, modeValue_apply]
    refine ⟨mode_smul_mem_nonnegVectors hj n hu.1, ?_⟩
    cases j with
    | zero => rw [hq n x (by simpa using hj), hu.2, mul_assoc]
    | succ j =>
      rw [apply_smul_eq_zero_of_pos hq₀ hj n hu.1, hβ.apply_eq_zero
        (Nat.cast_ne_zero.2 j.succ_ne_zero) hj, iterate_map_zero, smul_zero, zero_mul, zero_mul]

/-- **Uniqueness of the Cartan projection.** A linear map `q : V → A` is the Cartan projection if
`q |0⟩ = 1`, if it kills `x₋ₙ₋₁ V` for `x` of negative weight and the image of the zeroth mode of
`h`, and if `q (x₋ₙ₋₁ v) = (Dⁿ (β x) / n!) q v` for `[h, x] = 0`. -/
theorem eq_vacuumCartanProjection (hβ : IsLeviCharacter h β) {q : V →ₗ[K] A} (hq₁ : q Ω = 1)
    (hneg : ∀ (n : ℕ), ∀ x ∈ (LieFiltration.ofEigenspaceAd K (-h)).layer 1, ∀ v,
      q (ι[x, -(n : ℤ) - 1] • v) = 0)
    (hq : ∀ (n : ℕ) (x : L), ⁅h, x⁆ = 0 → ∀ v,
      q (ι[x, -(n : ℤ) - 1] • v) = (n.factorial : K)⁻¹ • D^[n] (β x) * q v)
    (hq₀ : ∀ v, q (ι[h, 0] • v) = 0) : q = vacuumCartanProjection D a hβ := by
  refine LinearMap.ext fun v ↦ ?_
  induction v using triangular_induction hβ with
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | smul r v hv => rw [map_smul, map_smul, hv]
  | borel u =>
    rw [vacuumCartanProjection_borelAction, apply_borelAction_smul hβ hq hq₀
      (envelopingι_smul_vacuum (single_tmul_mem_orderSubmodule K L le_rfl 1 h)), hq₁, mul_one]
  | neg n x hx v _ => rw [hneg n x hx, vacuumCartanProjection_smul_eq_zero_of_neg D hβ _ hx]

/-- **Naturality of the Cartan projection** in the differential algebra: a homomorphism `f` of
differential algebras maps the projection for `β` to the projection for `f ∘ β`. -/
theorem map_vacuumCartanProjection {A' : Type*} [CommRing A'] [Algebra K A']
    {D' : Derivation K A' A'} (hβ : IsLeviCharacter h β) (f : A →ₐ[K] A')
    (hf : ∀ x, f (D x) = D' (f x)) (v : V) :
    f (vacuumCartanProjection D a hβ v) =
      vacuumCartanProjection D' a (hβ.comp f.toLinearMap) v := by
  refine LinearMap.congr_fun (eq_vacuumCartanProjection (q := f.toLinearMap ∘ₗ _) D' _
    (by simp) (fun n x hx v ↦ ?_) (fun n x hx v ↦ ?_) fun v ↦ ?_) v
  · simp [vacuumCartanProjection_smul_eq_zero_of_neg D hβ n hx]
  · simp [vacuumCartanProjection_smul_of_lie_eq_zero D hβ n hx,
      (show Function.Semiconj f D D' from hf).iterate_right n (β x)]
  · rw [LinearMap.comp_apply, vacuumCartanProjection_zero_mode_smul_eq_zero D hβ (lie_self h),
      map_zero]

/-! ### Multiplicativity on the center -/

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
      apply_borelAction_smul hβ (fun n _ hx ↦ vacuumCartanProjection_smul_of_lie_eq_zero D hβ n hx)
        (vacuumCartanProjection_zero_mode_smul_eq_zero D hβ (lie_self h)) hz,
      vacuumCartanProjection_borelAction, mul_comm]
  | neg n x hx v _ =>
    rw [← smul_comm, vacuumCartanProjection_smul_eq_zero_of_neg D hβ _ hx,
      vacuumCartanProjection_smul_eq_zero_of_neg D hβ _ hx, mul_zero]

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

/-- **Naturality of the Harish-Chandra homomorphism** in the differential algebra: a homomorphism
`f` of differential algebras maps the Harish-Chandra homomorphism for `β` to the one for `f ∘ β`. -/
theorem map_harishChandraHom {A' : Type*} [CommRing A'] [Algebra K A']
    {D' : Derivation K A' A'} (hβ : IsLeviCharacter h β) (f : A →ₐ[K] A')
    (hf : ∀ x, f (D x) = D' (f x)) (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    f (harishChandraHom D Φ hΦ hΦs a hβ z) =
      harishChandraHom D' Φ hΦ hΦs a (hβ.comp f.toLinearMap) z := by
  rw [harishChandraHom_apply, harishChandraHom_apply, map_vacuumCartanProjection D hβ f hf]

end Projection

end TauCeti.CurrentAlgebra
