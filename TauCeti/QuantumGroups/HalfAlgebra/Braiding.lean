/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator
public import TauCeti.LinearAlgebra.Matrix.Cartan.RootForm
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic

import TauCeti.Algebra.Group.AddChar.Bilinear

/-!
# The Cartan bicharacter on multidegrees

The symmetrized Cartan form exponentiates to the bicharacter for the braided tensor square
of Lusztig's half. Its values on simple degrees recover the scalars used for the skew derivatives.
Any bicharacter with the Cartan braiding on simple degrees is, for `q ≠ 0`, the scalar
`q^⟨μ, κ(ν)⟩` by which `K_(κ(ν))` conjugates elements of degree `μ`
(`TauCeti.bicharacter_eq_zpow_pairing`). The product of the values `χ(i, j)` of the Cartan braiding
over a multidegree `ν` is `q^⟨αᵢ, κ(ν)⟩` (`TauCeti.prod_cartanBraiding_pow`). For the parameter `v`
of a `ℤ[v, v⁻¹]`-algebra the bicharacter is `TauCeti.laurentBicharacter`. See G. Lusztig,
*Introduction to Quantum Groups*, §§1.1–1.2.
-/

public section

namespace TauCeti

variable {I R : Type*} [CommMonoid R]
variable (A : SymmetrizableDatum I) (q : Rˣ)

local notation "castDegree" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
local notation "B" => A.symmetrizedMatrix.finsuppBilinForm

/-- The bicharacter on positive multidegrees given by the symmetrized Cartan form: the
bicharacter `AddChar.zpowBichar` of the form on the casts of the degrees to `I →₀ ℤ`. -/
noncomputable def cartanBicharacter : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R) :=
  AddChar.zpowBichar
    (((LinearMap.toAddMonoidHom'.comp (LinearMap.toAddMonoidHom B)).comp castDegree).compl₂
      castDegree) q

/-- The exponent of the Cartan bicharacter is the symmetrized root pairing. -/
theorem cartanBicharacter_apply (μ ν : I →₀ ℕ) :
    cartanBicharacter A q μ ν = ↑(q ^ B (castDegree μ) (castDegree ν)) := by
  simp [cartanBicharacter]

/-- Values of the Cartan bicharacter on the two simple degrees. -/
@[simp]
theorem cartanBicharacter_single_single (i j : I) :
    cartanBicharacter A q (Finsupp.single i 1) (Finsupp.single j 1) =
      ↑((q ^ A.symmetrizer i) ^ A.cartan i j) := by
  classical
  rw [cartanBicharacter_apply]
  simp [Finsupp.mapRange.addMonoidHom_apply, SymmetrizableDatum.symmetrizedMatrix_apply,
    ← zpow_natCast, ← zpow_mul]

/-- The Cartan bicharacter is symmetric. -/
theorem cartanBicharacter_comm (μ ν : I →₀ ℕ) :
    cartanBicharacter A q μ ν = cartanBicharacter A q ν μ :=
  AddChar.zpowBichar_comm q (fun _ _ => A.isSymm_symmetrizedMatrix.finsuppBilinForm.eq _ _) μ ν

/-- The Cartan bicharacter is compatible with homomorphisms of the monoid of values. -/
theorem cartanBicharacter_map {S : Type*} [CommMonoid S] (f : R →* S) (μ ν : I →₀ ℕ) :
    cartanBicharacter A (Units.map f q) μ ν = f (cartanBicharacter A q μ ν) := by
  rw [cartanBicharacter_apply, cartanBicharacter_apply, ← map_zpow, Units.coe_map]

/-- Over a field, the simple-degree values are the Cartan braiding scalars. -/
theorem cartanBicharacter_mk0_single_single {X Y K : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Field K] (D : CartanDatum I X Y) (q : K) (hq : q ≠ 0) (i j : I) :
    cartanBicharacter D.toSymmetrizableDatum (Units.mk0 q hq)
      (Finsupp.single i 1) (Finsupp.single j 1) = cartanBraiding D q i j := by
  simp

section LaurentBicharacter

open LaurentPolynomial

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The bicharacter `v^(μ, ν)` on multidegrees with values in a `ℤ[v, v⁻¹]`-algebra. -/
noncomputable def laurentBicharacter (R : Type*) [CommSemiring R] [Algebra ℤ[T;T⁻¹] R] :
    AddChar (ι →₀ ℕ) (AddChar (ι →₀ ℕ) R) :=
  cartanBicharacter D.toSymmetrizableDatum
    (Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) (isUnit_T 1).unit)

theorem laurentBicharacter_def (R : Type*) [CommSemiring R] [Algebra ℤ[T;T⁻¹] R] :
    laurentBicharacter D R = cartanBicharacter D.toSymmetrizableDatum
      (Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) (isUnit_T 1).unit) := (rfl)

/-- The bicharacter with values in `R` is the image of the one with values in `ℤ[v, v⁻¹]`. -/
theorem laurentBicharacter_apply_eq_algebraMap (R : Type*) [CommSemiring R] [Algebra ℤ[T;T⁻¹] R]
    (μ ν : ι →₀ ℕ) : laurentBicharacter D R μ ν =
      algebraMap ℤ[T;T⁻¹] R (laurentBicharacter D ℤ[T;T⁻¹] μ ν) := by
  rw [laurentBicharacter_def, laurentBicharacter_def, cartanBicharacter_map, cartanBicharacter_map]
  simp

/-- Over a field, the values on simple degrees are the Cartan braiding scalars. -/
theorem laurentBicharacter_single_single (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K] (i j : ι) :
    laurentBicharacter D K (Finsupp.single i 1) (Finsupp.single j 1) =
      cartanBraiding D (laurentParameter K) i j := by
  have h : Units.map (algebraMap ℤ[T;T⁻¹] K : ℤ[T;T⁻¹] →* K) (isUnit_T 1).unit =
      Units.mk0 (laurentParameter K) (laurentParameter_ne_zero K) :=
    Units.ext (laurentParameter_def K).symm
  rw [laurentBicharacter_def, h, cartanBicharacter_mk0_single_single]

end LaurentBicharacter

section ConjugationScalar

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  (D : CartanDatum ι X Y) (q : K)

/-- On simple multiples, `q^⟨l αⱼ, κ(k αᵢ)⟩ = χ(i, j)^(k l)`. -/
private theorem zpow_pairing_single_single (i j : ι) (k l : ℕ) :
    q ^ D.pairing (Finsupp.linearCombination ℤ D.root (castDegree (Finsupp.single j l)))
      (D.degreeTorus (Finsupp.single i k)) = cartanBraiding D q i j ^ (k * l) := by
  rw [cartanBraiding_symm]
  simp [cartanBraiding_apply, D.pairing_root_simpleTorus, ← zpow_natCast, ← zpow_mul]
  ring_nf

/-- **The Cartan bicharacter as a conjugation scalar.** For `q ≠ 0`, a bicharacter on positive
degrees with the Cartan braiding on simple degrees has value `q^⟨μ, κ(ν)⟩` at `(ν, μ)`. -/
theorem bicharacter_eq_zpow_pairing (hq : q ≠ 0)
    (ψ : AddChar (ι →₀ ℕ) (AddChar (ι →₀ ℕ) K))
    (hψ : ∀ i j, ψ (Finsupp.single i 1) (Finsupp.single j 1) = cartanBraiding D q i j)
    (ν μ : ι →₀ ℕ) :
    ψ ν μ =
      q ^ D.pairing (Finsupp.linearCombination ℤ D.root (castDegree μ)) (D.degreeTorus ν) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp [AddChar.map_zero_eq_one]
  | add ν ν' hν hν' =>
    rw [AddChar.map_add_eq_mul, mul_apply, hν, hν', CartanDatum.degreeTorus_add, map_add,
      zpow_add₀ hq]
  | single i k =>
    induction μ using Finsupp.induction_linear with
    | zero => simp [AddChar.map_zero_eq_one]
    | add μ μ' hμ hμ' =>
      rw [AddChar.map_add_eq_mul, hμ, hμ']
      simp only [map_add, LinearMap.add_apply, zpow_add₀ hq]
    | single j l =>
      rw [zpow_pairing_single_single, ← Finsupp.smul_single_one i k, ← Finsupp.smul_single_one j l]
      simp only [AddChar.map_nsmul_eq_pow, pow_apply, hψ, ← pow_mul, mul_comm l k]

/-- For `q ≠ 0`, the Cartan braiding of `αᵢ` with the degree `ν = ∑ⱼ νⱼ αⱼ`, computed factor by
factor, is `∏ⱼ χ(i, j)^νⱼ = q^⟨αᵢ, κ(ν)⟩`. -/
theorem prod_cartanBraiding_pow (hq : q ≠ 0) (i : ι) (ν : ι →₀ ℕ) :
    (ν.prod fun j m => cartanBraiding D q i j ^ m) =
      q ^ D.pairing (D.root i) (D.degreeTorus ν) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _, hμ, hν,
      D.degreeTorus_add, map_add, zpow_add₀ hq]
  | single j m =>
    rw [Finsupp.prod_single_index (h := fun j m => cartanBraiding D q i j ^ m) (pow_zero _),
      D.degreeTorus_single, map_nsmul, D.pairing_root_simpleTorus, cartanBraiding_apply]
    simp [← zpow_natCast, ← zpow_mul, mul_comm]

end ConjugationScalar

end TauCeti
