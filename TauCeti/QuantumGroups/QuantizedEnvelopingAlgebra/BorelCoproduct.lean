/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
import TauCeti.QuantumGroups.HalfAlgebra.Relations

/-!
# The positive Borel coproduct from the braided coproduct of `f`

The coproduct of the quantized enveloping algebra restricted to the positive half is recovered
from the braided coproduct `r₊` of Lusztig's half `f`:
`Δ(E(x)) = Σ E(x₁) K_(κ(|x₂|)) ⊗ E(x₂)` where `r₊(x) = Σ x₁ ⊗ x₂` and `κ(αᵢ) = dᵢhᵢ`, so that
`Δ(Eᵢ) = Eᵢ ⊗ 1 + Kᵢ ⊗ Eᵢ`.

The right-hand side is the algebra map `positiveBorelComul` out of the braided tensor square of
`f`, given by `a ⊗ b ↦ (E(a) ⊗ 1)(K_(κ(|b|)) ⊗ E(b))`. The factors commute up to the braiding
because conjugation by `K_(κ(ν))` scales an element of `U⁺` of degree `μ` by `q^⟨μ, κ(ν)⟩`, which is
the value of the Cartan bicharacter at `(ν, μ)`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §3.1.
* K. McGerty, *Hall algebras and quantum Frobenius*, Duke Math. J. 154 (2010), §2.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

open BraidedTensorProduct FreeAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) (q : K)

local notation "χ" => cartanBraiding D q
local notation "hχ" => cartanBraiding_symm D q
local notation "ℋ" => halfGradedPiece χ hχ
local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "castDegree" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

omit [DecidableEq ι] in
/-- The toral direction `κ(ν) = Σ νᵢ dᵢ hᵢ` of a positive degree `ν`. -/
def degreeTorus (ν : ι →₀ ℕ) : Y :=
  Finsupp.linearCombination ℕ D.simpleTorus ν

omit [DecidableEq ι] in
@[simp]
theorem degreeTorus_zero : degreeTorus D 0 = 0 :=
  map_zero _

omit [DecidableEq ι] in
@[simp]
theorem degreeTorus_add (μ ν : ι →₀ ℕ) :
    degreeTorus D (μ + ν) = degreeTorus D μ + degreeTorus D ν :=
  map_add _ _ _

omit [DecidableEq ι] in
@[simp]
theorem degreeTorus_single (i : ι) (n : ℕ) :
    degreeTorus D (Finsupp.single i n) = n • D.simpleTorus i :=
  Finsupp.linearCombination_single _ _ _

omit [DecidableEq ι] in
/-- **The Cartan bicharacter as a conjugation scalar.** A bicharacter on positive degrees with the
Cartan braiding on simple degrees has value `q^⟨μ, κ(ν)⟩` at `(ν, μ)`. -/
theorem bicharacter_eq_zpow_pairing (hq : q ≠ 0)
    (ψ : AddChar (ι →₀ ℕ) (AddChar (ι →₀ ℕ) K))
    (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = cartanBraiding D q i j)
    (ν μ : ι →₀ ℕ) :
    ψ ν μ =
      q ^ D.pairing (Finsupp.linearCombination ℤ D.root (castDegree μ)) (degreeTorus D ν) := by
  have hs (i : ι) (k : ℕ) : Finsupp.single i k = k • Finsupp.single i 1 := by simp
  induction ν using Finsupp.induction_linear with
  | zero => simp [AddChar.map_zero_eq_one]
  | add ν ν' hν hν' =>
    rw [AddChar.map_add_eq_mul, mul_apply, hν, hν', degreeTorus_add, map_add, zpow_add₀ hq]
  | single i k =>
    induction μ using Finsupp.induction_linear with
    | zero => simp [AddChar.map_zero_eq_one]
    | add μ μ' hμ hμ' =>
      rw [AddChar.map_add_eq_mul, hμ, hμ']
      simp only [map_add, LinearMap.add_apply, zpow_add₀ hq]
    | single j l =>
      rw [hs i k, hs j l]
      simp only [AddChar.map_nsmul_eq_pow, pow_apply, hψ]
      rw [cartanBraiding_symm, cartanBraiding_apply, ← hs, ← hs, degreeTorus_single]
      simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        Nat.coe_castAddMonoidHom, Finsupp.linearCombination_single, map_nsmul, map_zsmul,
        LinearMap.smul_apply, D.pairing_root_simpleTorus, ← zpow_natCast, ← zpow_mul, smul_eq_mul,
        nsmul_eq_mul]
      ring_nf

private theorem radical_twist {x : FreeAlgebra K ι} (hx : x ∈ halfRadical χ) :
    FreeAlgebra.lift K (fun i => simpleK D q i ⊗ₜ[K] e D q i) x = 0 := by
  simpa using lift_mul_eq_zero_of_mem_halfRadical
    (κ := fun i => simpleK D q i ⊗ₜ[K] (1 : U)) (a := fun i => (1 : U) ⊗ₜ[K] e D q i)
    (c := 1) (fun _ _ => rfl)
    (fun i j => by simp [commute_iff_eq, (commute_simpleK_simpleK D q i j).eq])
    (fun i j => by simp) (fun x hx => by
      simpa [FreeAlgebra.hom_map_lift, Function.comp_def] using
        congrArg (Algebra.TensorProduct.includeRight : U →ₐ[K] U ⊗[K] U)
          (freeAlgebraLift_e_eq_zero_of_mem_halfRadical hx)) hx

/-- The algebra map `f → U ⊗ U`, `θᵢ ↦ Kᵢ ⊗ Eᵢ`. On degree `ν` it is `b ↦ K_(κ(ν)) ⊗ E(b)`. -/
def positiveTwist : Half χ hχ →ₐ[K] U ⊗[K] U :=
  halfLift _ _ (FreeAlgebra.lift K fun i => simpleK D q i ⊗ₜ[K] e D q i) fun _ =>
    radical_twist D q

private theorem lift_twist_word (l : List ι) :
    FreeAlgebra.lift K (fun i => simpleK D q i ⊗ₜ[K] e D q i) (l.map (FreeAlgebra.ι K)).prod =
      k D q (degreeTorus D (l.map fun i => Finsupp.single i 1).sum) ⊗ₜ[K]
        FreeAlgebra.lift K (e D q) (l.map (FreeAlgebra.ι K)).prod := by
  induction l with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, ih, lift_ι_apply,
      Algebra.TensorProduct.tmul_mul_tmul, degreeTorus_add, degreeTorus_single, one_smul]
    rw [simpleK_def, k_mul_k]

/-- On the piece of degree `ν`, the twist is `b ↦ K_(κ(ν)) ⊗ E(b)`. -/
theorem positiveTwist_of_mem {ν : ι →₀ ℕ} {b : Half χ hχ} (hb : b ∈ ℋ ν) :
    positiveTwist D q b = k D q (degreeTorus D ν) ⊗ₜ[K] positiveHalf D q b := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff _ _).mp hb
  clear hb
  rw [positiveTwist, halfLift_halfMk, positiveHalf_halfMk]
  induction ha using GradedAlgebra.wordSpan_induction with
  | word l hl => rw [lift_twist_word, hl]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, TensorProduct.tmul_add]
  | smul r x _ hx => simp only [map_smul, hx, TensorProduct.tmul_smul]

variable (ψ : AddChar (ι →₀ ℕ) (AddChar (ι →₀ ℕ) K))
variable (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = cartanBraiding D q i j)

include hψ in
private theorem twist_commute (hq : q ≠ 0) ⦃μ ν : ι →₀ ℕ⦄ {a : Half χ hχ} (ha : a ∈ ℋ μ)
    {b : Half χ hχ} (hb : b ∈ ℋ ν) :
    positiveTwist D q b * (positiveHalf D q a ⊗ₜ[K] (1 : U)) =
      ψ ν μ • ((positiveHalf D q a ⊗ₜ[K] (1 : U)) * positiveTwist D q b) := by
  rw [positiveTwist_of_mem D q hb, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    k_mul_of_mem_gradedPiece _ (positiveHalf_mem_gradedPiece ha),
    bicharacter_eq_zpow_pairing D q hq ψ hψ]
  exact (TensorProduct.smul_tmul' _ _ _).symm

include hψ in
/-- **The positive Borel coproduct on the braided tensor square of `f`.** The algebra map
`a ⊗ b ↦ (E(a) ⊗ 1)(K_(κ(|b|)) ⊗ E(b))`. -/
def positiveBorelComul (hq : q ≠ 0) :
    BraidedTensorProduct K ℋ ℋ ψ →ₐ[K] U ⊗[K] U :=
  BraidedTensorProduct.lift ℋ ℋ ψ (Algebra.TensorProduct.includeLeft.comp (positiveHalf D q))
    (positiveTwist D q)
    fun _ _ _ ha _ hb => by simpa using twist_commute D q ψ hψ hq ha hb

/-- On a pure tensor with homogeneous right factor, the Borel coproduct is
`a ⊗ b ↦ E(a) K_(κ(|b|)) ⊗ E(b)`. -/
theorem positiveBorelComul_tmul_of_mem (hq : q ≠ 0) (a : Half χ hχ) {ν : ι →₀ ℕ}
    {b : Half χ hχ} (hb : b ∈ ℋ ν) :
    positiveBorelComul D q ψ hψ hq (tmul ℋ ℋ ψ a b) =
      (positiveHalf D q a * k D q (degreeTorus D ν)) ⊗ₜ[K] positiveHalf D q b := by
  rw [positiveBorelComul, lift_tmul, AlgHom.comp_apply, positiveTwist_of_mem D q hb,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- **The coproduct on `U⁺` is reconstructed from the braided coproduct of `f`.**
`Δ(E(x)) = Σ E(x₁) K_(κ(|x₂|)) ⊗ E(x₂)` where `r₊(x) = Σ x₁ ⊗ x₂`. -/
theorem comulAlgHom_positiveHalf (hq : q ≠ 0) (x : Half χ hχ) :
    comulAlgHom D q (positiveHalf D q x) =
      positiveBorelComul D q ψ hψ hq (halfComul χ hχ ψ hψ x) := by
  have h : (comulAlgHom D q).comp (positiveHalf D q) =
      (positiveBorelComul D q ψ hψ hq).comp (GradedAlgHom.toAlgHom (halfComul χ hχ ψ hψ)) := by
    ext i
    simp [positiveBorelComul_tmul_of_mem D q ψ hψ hq _
      (halfGenerator_mem_halfGradedPiece _ _ i), positiveBorelComul_tmul_of_mem D q ψ hψ hq _
      (SetLike.one_mem_graded ℋ), simpleK_def]
  exact DFunLike.congr_fun h x

end QuantizedEnvelopingAlgebra

end TauCeti
