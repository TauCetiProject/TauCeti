/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Wakimoto.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.TraceForm
public import TauCeti.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.Vertex.Center
public import TauCeti.RingTheory.Flat.HasUniqueDiv
import TauCeti.Algebra.Lie.Heisenberg.ZeroForm
import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# The Wakimoto homomorphism of `sl₂`

Let `M` be the beta-gamma system with one pair of fields `β(z)`, `γ(z)`
(`TauCeti.BetaGamma.formalVertexAxioms`), and let `π` be the Heisenberg vertex algebra of one boson
`b(z)` with `b(z) b(w) ∼ 2 (k + 2) / (z - w)²`, the Heisenberg vertex algebra of the form
`TauCeti.CurrentAlgebra.slTwoWakimotoForm k`. The **Wakimoto realization** of `sl₂` at level `k`
is given by the fields

`e(z) = β(z)`, `h(z) = -2 :γ(z)β(z): + b(z)`, `f(z) = -:γ(z)²β(z): + k ∂γ(z) + γ(z) b(z)`

of `M ⊗ π` (`TauCeti.CurrentAlgebra.slTwoWakimotoAlgebra`). Their states
(`TauCeti.CurrentAlgebra.slTwoWakimotoCurrent`) satisfy the operator product expansion of the
affine currents of `sl₂` at level `κ = k tr`
(`TauCeti.CurrentAlgebra.isAffineCurrentMap_slTwoWakimotoCurrent`). By the universal property of
the affine vertex algebra they therefore define a morphism of formal vertex algebras
`V_κ(sl₂) → M ⊗ π`, the **Wakimoto homomorphism** (`TauCeti.CurrentAlgebra.slTwoWakimotoHom`).
The level is encoded, as in `TauCeti.CurrentAlgebra.IsAffineCurrentMap`, by an invariant form `Φ`
and a central value `a` with `a • Φ = -k tr`.

The level enters twice. The double pole of `h(z) h(w)` is the self-contraction `-4` of the
Cartan field `-2 :γβ:` plus the boson contraction `2 (k + 2)`, which is `2 k = k tr(h h)`; at the
critical level `k = -2` the boson is commutative. The derivative correction `k ∂γ` supplies the
double pole `k = k tr(e f)` of `e(z) f(w)`.

The products are those of the general Wakimoto states
(`TauCeti.CurrentAlgebra.ncoeff_zero_field_wakimotoState`) for the vector fields `∂`, `-2y∂` and
`-y²∂` on the line, the one-form `k dy` and the functions `1` and `y` with values in the boson, so
the operator product expansion becomes a computation with polynomial derivations and one-forms. It
is checked on the pairs `(b i, b j)`, `i ≤ j`, of the standard basis; the remaining pairs follow by
skew symmetry (`TauCeti.CurrentAlgebra.IsAffineCurrentMap.of_basis`).

**The center.** When the additive group of `R` is torsion-free, the Heisenberg factor `1 ⊗ π` of
`M ⊗ π` consists of the states annihilated by the nonnegative modes of `e(z)` and by the zero mode
of `h(z)`, see
`TauCeti.CurrentAlgebra.exists_eq_one_tmul_iff_ncoeff_field_slTwoWakimotoCurrent_apply_eq_zero`.
A central state of `V_κ(sl₂)` is annihilated by all nonnegative modes of all currents, so the
Wakimoto homomorphism sends the center of `V_κ(sl₂)` into `1 ⊗ π`
(`TauCeti.CurrentAlgebra.exists_slTwoWakimotoHom_eq_one_tmul_of_mem_center`). At the critical
level `k = -2` the boson is commutative, and the center, with its `(-1)` product and translation,
maps to the polynomial algebra `π₀` by a homomorphism of differential algebras
(`TauCeti.CurrentAlgebra.slTwoWakimotoCenterHom`). The Wakimoto homomorphism and its restriction to
the critical center are injective, see `TauCeti.Algebra.Lie.Current.Wakimoto.SlTwo.Injective`; the
description of the image of the center is not treated here.

## Main definitions

* `TauCeti.CurrentAlgebra.slTwoWakimotoForm`: the form `2 (k + 2) x y` of the Wakimoto boson.
* `TauCeti.CurrentAlgebra.slTwoWakimotoAlgebra`: the free field algebra `M ⊗ π`.
* `TauCeti.CurrentAlgebra.slTwoWakimotoCurrent`: the Wakimoto states of `e`, `f` and `h`.
* `TauCeti.CurrentAlgebra.slTwoWakimotoHom`: the Wakimoto homomorphism `V_κ(sl₂) → M ⊗ π`.
* `TauCeti.CurrentAlgebra.slTwoWakimotoCenterHom`: the homomorphism of algebras from the center of
  `V_κ(sl₂)` at the critical level to the Fock space `π₀`.

## Main results

* `TauCeti.CurrentAlgebra.isAffineCurrentMap_slTwoWakimotoCurrent`: the Wakimoto states satisfy
  the affine operator product expansion at level `k`.
* `TauCeti.CurrentAlgebra.slTwoWakimotoHom_vacuumCurrentState`: the Wakimoto homomorphism sends
  the generating state `x₋₁|0⟩` to the Wakimoto state of `x`.
* `TauCeti.CurrentAlgebra.slTwoWakimotoHom_envelopingι_single_smul`: it intertwines the current
  modes with the modes of the fields of the Wakimoto states.
* `TauCeti.CurrentAlgebra.slTwoWakimotoAlgebra_field_slTwoWakimotoCurrent_single_zero_one` and its
  two companions: the fields of the Wakimoto states of `e`, `f` and `h`.
* `TauCeti.CurrentAlgebra.slTwoWakimotoAlgebra_field_tmul_one`,
  `TauCeti.CurrentAlgebra.slTwoWakimotoAlgebra_field_one_tmul` and
  `TauCeti.CurrentAlgebra.slTwoWakimotoAlgebra_field_tmul`: the fields of pure tensors of
  `M ⊗ π`.
* `TauCeti.CurrentAlgebra.exists_eq_one_tmul_iff_ncoeff_field_slTwoWakimotoCurrent_apply_eq_zero`:
  the Heisenberg factor is cut out by the nonnegative modes of `e(z)` and the zero mode of `h(z)`.
* `TauCeti.CurrentAlgebra.exists_slTwoWakimotoHom_eq_one_tmul_of_mem_center`: the Wakimoto
  homomorphism sends the center into the Heisenberg factor.
* `TauCeti.CurrentAlgebra.slTwoWakimotoCenterHom_eq_iff`,
  `TauCeti.CurrentAlgebra.slTwoWakimotoCenterHom_centerDerivation`: the homomorphism on the
  critical center is the Heisenberg component of the Wakimoto homomorphism, and it commutes with
  translation.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §6.2, formula (6.2-3) and
  Theorem 6.2.1, for the Wakimoto realization of `sl₂`, and Lemma 7.1.2 for the image of the
  center.
-/

public section

noncomputable section

open scoped VertexOperator TensorProduct LaurentSeries
open MvPolynomial VertexOperator TauCeti.BetaGamma
open LieAlgebra.ofTwoCocycle (envelopingι)

attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R : Type*} [CommRing R]

local notation "𝔐" => MvPolynomial (Unit × (ℕ ⊕ ℕ)) R
local notation "γF" => gammaField (R := R) ()
local notation "JF" => normalOrder (gammaField (R := R) ()) (betaField (R := R) ())
local notation "J2F" => normalOrder (gammaField (R := R) ())
  (normalOrder (gammaField (R := R) ()) (betaField (R := R) ()))

/-- The beta variable `β₋₁₋ⱼ` of the beta-gamma system with one pair. -/
private abbrev xβ (j : ℕ) : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R := X ((), Sum.inl j)

/-- The gamma variable `γ₋ⱼ` of the beta-gamma system with one pair. -/
private abbrev xγ (j : ℕ) : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R := X ((), Sum.inr j)

/-! ### The free field states -/

section Fields

variable [HasUniqueDiv R]

private theorem field_γγβ :
    (BetaGamma.formalVertexAxioms (R := R) (ι := Unit)).field (xγ 0 ^ 2 * xβ 0) = J2F := by
  rw [pow_two, mul_assoc, formalVertexAxioms_field_X_inr_zero_mul,
    formalVertexAxioms_field_X_inr_zero_mul_X_inl_zero]

end Fields

/-! ### The Wakimoto realization of `sl₂` -/

/-- The bilinear form `(x, y) ↦ 2 (k + 2) x y` on `R`. Its Heisenberg vertex algebra carries the
boson `b(z)` of the Wakimoto realization of `sl₂` at level `k`, with operator product expansion
`b(z) b(w) ∼ 2 (k + 2) / (z - w)²`. At the critical level `k = -2` it vanishes. -/
def slTwoWakimotoForm (k : R) : LinearMap.BilinForm R R := (2 * (k + 2)) • LinearMap.mul R R

@[simp]
theorem slTwoWakimotoForm_apply (k x y : R) : slTwoWakimotoForm k x y = 2 * (k + 2) * (x * y) := by
  simp [slTwoWakimotoForm]

theorem slTwoWakimotoForm_isSymm (k : R) : (slTwoWakimotoForm k).IsSymm :=
  ⟨fun x y ↦ by simp [mul_comm x y]⟩

/-- The form of the Wakimoto boson vanishes at the critical level `k = -2`, where the Heisenberg
factor is commutative. -/
@[simp]
theorem slTwoWakimotoForm_neg_two : slTwoWakimotoForm (-2 : R) = 0 := by
  simp [slTwoWakimotoForm]

/-- The boson state `b₋₁|0⟩`. -/
private abbrev bos : HeisenbergFockSpace R R := SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1)

/-- **The Wakimoto currents of `sl₂` at level `k`**: the linear map from `sl₂` to the beta-gamma
system tensored with a Heisenberg vertex algebra sending
`e ↦ β₋₁|0⟩`, `h ↦ -2 γ₀β₋₁|0⟩ + b₋₁|0⟩` and `f ↦ -γ₀²β₋₁|0⟩ + k γ₋₁|0⟩ + γ₀b₋₁|0⟩`, the
states of the fields `β(z)`, `-2 :γ(z)β(z): + b(z)` and
`-:γ(z)²β(z): + k ∂γ(z) + γ(z)b(z)`. Here `β₋₁|0⟩` and `γ₋ⱼ|0⟩` are the variables
`X ((), Sum.inl 0)` and `X ((), Sum.inr j)` of the beta-gamma system. -/
def slTwoWakimotoCurrent (k : R) :
    LieAlgebra.SpecialLinear.sl (Fin 2) R →ₗ[R]
      MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R :=
  (slFinTwoBasis R).constr R ![X ((), Sum.inl 0) ⊗ₜ 1,
    -((X ((), Sum.inr 0) ^ 2 * X ((), Sum.inl 0)) ⊗ₜ 1) + k • (X ((), Sum.inr 1) ⊗ₜ 1) +
      X ((), Sum.inr 0) ⊗ₜ SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1),
    (-2 : R) • ((X ((), Sum.inr 0) * X ((), Sum.inl 0)) ⊗ₜ 1) +
      1 ⊗ₜ SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1)]

/-- The Wakimoto currents on the standard basis `e, f, h` of `sl₂`. -/
theorem slTwoWakimotoCurrent_slFinTwoBasis (k : R) (i : Fin 3) :
    slTwoWakimotoCurrent k (slFinTwoBasis R i) = ![X ((), Sum.inl 0) ⊗ₜ 1,
      -((X ((), Sum.inr 0) ^ 2 * X ((), Sum.inl 0)) ⊗ₜ 1) + k • (X ((), Sum.inr 1) ⊗ₜ 1) +
        X ((), Sum.inr 0) ⊗ₜ SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1),
      (-2 : R) • ((X ((), Sum.inr 0) * X ((), Sum.inl 0)) ⊗ₜ 1) +
        1 ⊗ₜ SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1)] i :=
  (slFinTwoBasis R).constr_basis R _ i

/-- The Wakimoto current of `e = E₀₁` is `β₋₁|0⟩`. -/
@[simp]
theorem slTwoWakimotoCurrent_single_zero_one (k : R) :
    slTwoWakimotoCurrent k (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1) =
      X ((), Sum.inl 0) ⊗ₜ 1 := by
  rw [← slFinTwoBasis_zero]
  exact slTwoWakimotoCurrent_slFinTwoBasis k 0

/-- The Wakimoto current of `f = E₁₀` is `-γ₀²β₋₁|0⟩ + k γ₋₁|0⟩ + γ₀b₋₁|0⟩`. -/
@[simp]
theorem slTwoWakimotoCurrent_single_one_zero (k : R) :
    slTwoWakimotoCurrent k (LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1) =
      -((X ((), Sum.inr 0) ^ 2 * X ((), Sum.inl 0)) ⊗ₜ 1) + k • (X ((), Sum.inr 1) ⊗ₜ 1) +
        X ((), Sum.inr 0) ⊗ₜ SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1) := by
  rw [← slFinTwoBasis_one]
  exact slTwoWakimotoCurrent_slFinTwoBasis k 1

/-- The Wakimoto current of `h = E₀₀ - E₁₁` is `-2 γ₀β₋₁|0⟩ + b₋₁|0⟩`. -/
@[simp]
theorem slTwoWakimotoCurrent_singleSubSingle (k : R) :
    slTwoWakimotoCurrent k (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1) =
      (-2 : R) • ((X ((), Sum.inr 0) * X ((), Sum.inl 0)) ⊗ₜ 1) +
        1 ⊗ₜ SymmetricAlgebra.ι R (ℕ →₀ R) (Finsupp.single 0 1) := by
  rw [← slFinTwoBasis_two]
  exact slTwoWakimotoCurrent_slFinTwoBasis k 2

variable [HasUniqueDiv R]

/-- **The Wakimoto free field algebra of `sl₂` at level `k`**: the tensor product of the
beta-gamma system with one pair and the Heisenberg vertex algebra of
`TauCeti.CurrentAlgebra.slTwoWakimotoForm k`. -/
def slTwoWakimotoAlgebra (k : R) :
    FormalVertexAxioms R (MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R) :=
  BetaGamma.formalVertexAxioms.tensorProduct
    (HeisenbergFockSpace.formalVertexAxioms (slTwoWakimotoForm k) (slTwoWakimotoForm_isSymm k))

/-- The Wakimoto free field algebra is the tensor product of the beta-gamma system with the
Heisenberg vertex algebra of `TauCeti.CurrentAlgebra.slTwoWakimotoForm k`. -/
theorem slTwoWakimotoAlgebra_def (k : R) :
    slTwoWakimotoAlgebra k = BetaGamma.formalVertexAxioms.tensorProduct
      (HeisenbergFockSpace.formalVertexAxioms (slTwoWakimotoForm k) (slTwoWakimotoForm_isSymm k)) :=
  (rfl)

/-- The vacuum of the Wakimoto free field algebra is `1 ⊗ 1`. -/
@[simp]
theorem slTwoWakimotoAlgebra_vacuum (k : R) : (slTwoWakimotoAlgebra k).vacuum = 1 ⊗ₜ 1 := by
  simp [slTwoWakimotoAlgebra_def, FormalVertexAxioms.tensorProduct_vacuum]

/-- The translation of the Wakimoto free field algebra is the sum of the translations of the
beta-gamma system and of the Fock space. -/
@[simp]
theorem slTwoWakimotoAlgebra_translation (k : R) :
    (slTwoWakimotoAlgebra k).translation =
      (BetaGamma.translation (R := R) (ι := Unit)).toLinearMap.rTensor _ +
        (HeisenbergFockSpace.translation (R := R) (H := R)).toLinearMap.lTensor _ := by
  simp [slTwoWakimotoAlgebra_def, FormalVertexAxioms.tensorProduct_translation]

/-! ### Products of the Wakimoto states -/

section Products

variable (k : R)

local notation "bF" => HeisenbergFockSpace.bosonField (slTwoWakimotoForm k) (1 : R)

/-- A state `p ⊗ 1` of the Wakimoto free field algebra has the beta-gamma field of `p`, acting on
the first factor. -/
@[simp]
theorem slTwoWakimotoAlgebra_field_tmul_one (p : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R) :
    (slTwoWakimotoAlgebra k).field (p ⊗ₜ 1) =
      ((BetaGamma.formalVertexAxioms (R := R) (ι := Unit)).field p).rTensor _ := by
  simpa [slTwoWakimotoAlgebra_def] using
    FormalVertexAxioms.tensorProduct_field_left (BetaGamma.formalVertexAxioms (R := R) (ι := Unit))
    (HeisenbergFockSpace.formalVertexAxioms (slTwoWakimotoForm k) (slTwoWakimotoForm_isSymm k)) p

/-- A state `1 ⊗ w` of the Wakimoto free field algebra has the Heisenberg field of `w`, acting on
the second factor. -/
@[simp]
theorem slTwoWakimotoAlgebra_field_one_tmul (w : HeisenbergFockSpace R R) :
    (slTwoWakimotoAlgebra k).field (1 ⊗ₜ w) =
      ((HeisenbergFockSpace.formalVertexAxioms (slTwoWakimotoForm k)
        (slTwoWakimotoForm_isSymm k)).field w).lTensor _ := by
  simpa [slTwoWakimotoAlgebra_def] using
    FormalVertexAxioms.tensorProduct_field_right (BetaGamma.formalVertexAxioms (R := R) (ι := Unit))
    (HeisenbergFockSpace.formalVertexAxioms (slTwoWakimotoForm k) (slTwoWakimotoForm_isSymm k)) w

/-- A pure tensor `p ⊗ w` of the Wakimoto free field algebra has the normal-ordered product of the
beta-gamma field of `p` and the Heisenberg field of `w`. -/
theorem slTwoWakimotoAlgebra_field_tmul (p : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R)
    (w : HeisenbergFockSpace R R) :
    (slTwoWakimotoAlgebra k).field (p ⊗ₜ w) =
      normalOrder (((BetaGamma.formalVertexAxioms (R := R) (ι := Unit)).field p).rTensor _)
        (((HeisenbergFockSpace.formalVertexAxioms (slTwoWakimotoForm k)
          (slTwoWakimotoForm_isSymm k)).field w).lTensor _) :=
  FormalVertexAxioms.tensorProduct_field_tmul _ _ p w

private theorem field_one_tmul_bos :
    (slTwoWakimotoAlgebra k).field (1 ⊗ₜ bos) = (bF).lTensor _ := by
  simp

private theorem field_γ_tmul_bos :
    (slTwoWakimotoAlgebra k).field (xγ 0 ⊗ₜ bos) =
      normalOrder ((gammaField (R := R) ()).rTensor _) ((bF).lTensor _) := by
  simp [slTwoWakimotoAlgebra_field_tmul]

/-- The field of the Wakimoto current of `e` is the beta field `β(z)`. -/
theorem slTwoWakimotoAlgebra_field_slTwoWakimotoCurrent_single_zero_one :
    (slTwoWakimotoAlgebra k).field
        (slTwoWakimotoCurrent k (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)) =
      (betaField (R := R) ()).rTensor _ := by
  rw [slTwoWakimotoCurrent_single_zero_one, slTwoWakimotoAlgebra_field_tmul_one,
    formalVertexAxioms_field_X_inl_zero]

/-- The field of the Wakimoto current of `f` is `-:γ(z)²β(z): + k ∂γ(z) + :γ(z) b(z):`. -/
theorem slTwoWakimotoAlgebra_field_slTwoWakimotoCurrent_single_one_zero :
    (slTwoWakimotoAlgebra k).field
        (slTwoWakimotoCurrent k (LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1)) =
      -(J2F).rTensor _ + k • (derivative γF).rTensor _ +
        normalOrder ((γF).rTensor _) ((bF).lTensor _) := by
  rw [slTwoWakimotoCurrent_single_one_zero, map_add, map_add, map_neg, map_smul,
    slTwoWakimotoAlgebra_field_tmul_one, slTwoWakimotoAlgebra_field_tmul_one, field_γγβ,
    formalVertexAxioms_field_X_inr_one, field_γ_tmul_bos]

/-- The field of the Wakimoto current of `h` is `-2 :γ(z)β(z): + b(z)`. -/
theorem slTwoWakimotoAlgebra_field_slTwoWakimotoCurrent_singleSubSingle :
    (slTwoWakimotoAlgebra k).field
        (slTwoWakimotoCurrent k (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1)) =
      (-2 : R) • (JF).rTensor _ + (bF).lTensor _ := by
  rw [slTwoWakimotoCurrent_singleSubSingle, map_add, map_smul,
    slTwoWakimotoAlgebra_field_tmul_one,
    formalVertexAxioms_field_X_inr_zero_mul_X_inl_zero, field_one_tmul_bos]

end Products

/-! ### The Wakimoto homomorphism -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The free field data of the Wakimoto currents of `sl₂` at level `k`: the vector field on the
line, the one-form and the function with values in the boson of each of `e`, `f` and `h`. -/
private def slTwoWakimotoData (k : R) : LieAlgebra.SpecialLinear.sl (Fin 2) R →ₗ[R]
    (Derivation R (MvPolynomial Unit R) (MvPolynomial Unit R) × Ω[MvPolynomial Unit R⁄R]) ×
      MvPolynomial Unit R ⊗[R] R :=
  (slFinTwoBasis R).constr R ![((pderiv (), 0), 0),
    ((-(X () ^ 2 : MvPolynomial Unit R) • pderiv (), k • KaehlerDifferential.D R _ (X ())),
      X () ⊗ₜ 1),
    ((((-2 : R) • X () : MvPolynomial Unit R) • pderiv (), 0), 1 ⊗ₜ 1)]

omit [HasUniqueDiv R] in
private theorem slTwoWakimotoData_slFinTwoBasis (k : R) (i : Fin 3) :
    slTwoWakimotoData k (slFinTwoBasis R i) = ![((pderiv (), 0), 0),
      ((-(X () ^ 2 : MvPolynomial Unit R) • pderiv (), k • KaehlerDifferential.D R _ (X ())),
        X () ⊗ₜ 1),
      ((((-2 : R) • X () : MvPolynomial Unit R) • pderiv (), 0), 1 ⊗ₜ 1)] i :=
  (slFinTwoBasis R).constr_basis R _ i

/-- The Wakimoto currents are the states of the free field data. -/
private theorem slTwoWakimotoCurrent_eq_wakimotoState (k : R)
    (x : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    slTwoWakimotoCurrent k x = wakimotoState
      (HeisenbergFockSpace.formalVertexAxioms (slTwoWakimotoForm k) (slTwoWakimotoForm_isSymm k))
      (SymmetricAlgebra.ι R (ℕ →₀ R) ∘ₗ Finsupp.lsingle (R := R) 0) (slTwoWakimotoData k x) := by
  rw [← LinearMap.comp_apply]
  refine LinearMap.congr_fun ((slFinTwoBasis R).ext fun i ↦ ?_) x
  rw [LinearMap.comp_apply, slTwoWakimotoCurrent_slFinTwoBasis, slTwoWakimotoData_slFinTwoBasis]
  have h (p : MvPolynomial Unit R) := derivationState_smul_pderiv () p
  have h1 := h 1
  rw [one_smul, vectorFieldState_apply, map_one, one_mul] at h1
  fin_cases i
  · simp [wakimotoState_apply, h1]
  · simp [wakimotoState_apply, h, vectorFieldState_apply, TensorProduct.add_tmul,
      TensorProduct.neg_tmul, TensorProduct.smul_tmul', -neg_smul, neg_mul]
  · simp [wakimotoState_apply, h, vectorFieldState_apply, TensorProduct.smul_tmul']

omit [HasUniqueDiv R] in
private theorem mul_apply_slFinTwoBasis
    {Φ : LinearMap.BilinForm R (LieAlgebra.SpecialLinear.sl (Fin 2) R)} {a k : R}
    (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2))) (i j : Fin 3) :
    -(a * Φ (slFinTwoBasis R i) (slFinTwoBasis R j)) =
      k * ![![0, 1, 0], ![1, 0, 0], ![0, 0, 2] ] i j := by
  have h := LinearMap.congr_fun₂ hk (slFinTwoBasis R i) (slFinTwoBasis R j)
  rw [neg_eq_iff_eq_neg]
  simpa only [LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul,
    TauCeti.traceForm_slFinTwoBasis] using h

/-- **The Wakimoto currents of `sl₂` satisfy the affine operator product expansion** at level `k`,
for any form `Φ` and central value `a` with `a • Φ = -k tr`: with `κ(x, y) = k tr(x y)`,
`J^x(z) J^y(w) ∼ κ(x, y) / (z - w)² + J^{[x, y]}(w) / (z - w)`. -/
theorem isAffineCurrentMap_slTwoWakimotoCurrent
    {Φ : LinearMap.BilinForm R (LieAlgebra.SpecialLinear.sl (Fin 2) R)} {a k : R}
    (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2))) :
    IsAffineCurrentMap Φ a (slTwoWakimotoAlgebra k) (slTwoWakimotoCurrent k) := by
  have hs : (a • Φ).IsSymm := by
    rw [hk]
    exact ((LieAlgebra.SpecialLinear.traceForm_isSymm R (Fin 2)).smul k).neg
  have : IsLieAbelian R := isMulCommutative_iff_isLieAbelian.mp inferInstance
  have hj := isAffineCurrentMap_ι_single_zero (slTwoWakimotoForm k)
    (slTwoWakimotoForm_isSymm k)
  have heh : ⁅slFinTwoBasis R 0, slFinTwoBasis R 2⁆ = -((2 : R) • slFinTwoBasis R 0) := by
    rw [← lie_skew, lie_slFinTwoBasis_two_zero]
  have hfh : ⁅slFinTwoBasis R 1, slFinTwoBasis R 2⁆ = (2 : R) • slFinTwoBasis R 1 := by
    rw [← lie_skew, lie_slFinTwoBasis_two_one, neg_neg]
  have h2 : (C 2 : MvPolynomial Unit R) = 2 := map_ofNat C 2
  -- `simp` cannot use `zero_lie` itself: over a polynomial ring it does not identify the zero
  -- of the tensor product with the zero of the Lie ring, which it has yet to infer.
  have h0 (t : MvPolynomial Unit R ⊗[R] R) : ⁅(0 : MvPolynomial Unit R ⊗[R] R), t⁆ = 0 :=
    zero_lie t
  rw [slTwoWakimotoAlgebra_def]
  refine IsAffineCurrentMap.of_basis (slFinTwoBasis R) hs
    (fun i j hij ↦ ?_) (fun i j _ ↦ ?_) (fun i j _ n hn ↦ ?_)
  · simp only [slTwoWakimotoCurrent_eq_wakimotoState]
    rw [ncoeff_zero_field_wakimotoState hj]
    refine congrArg _ ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceLE, Fin.isValue] at hij ⊢
    all_goals simp only [lie_self, lie_slFinTwoBasis_zero_one, heh, hfh, map_neg, map_smul,
      map_zero, slTwoWakimotoData_slFinTwoBasis]
    all_goals refine Prod.ext (Prod.ext (MvPolynomial.derivation_ext fun _ ↦ ?_)
      ((KaehlerDifferential.mvPolynomialBasis R Unit).ext_elem fun _ ↦ ?_)) ?_
    all_goals simp [Derivation.commutator_apply, Derivation.doubleContractionForm_eq_sum, pderiv_X,
      Derivation.kaehlerLieDeriv_D, Algebra.smul_def, h2, TensorProduct.smul_tmul',
      TensorProduct.neg_tmul, h0, LinearMapClass.map_smul_of_tower (S := MvPolynomial Unit R)]
    all_goals ring
  · simp only [slTwoWakimotoCurrent_eq_wakimotoState]
    rw [mul_apply_slFinTwoBasis hk, ncoeff_one_field_wakimotoState_eq_smul_vacuum hj]
    simp only [slTwoWakimotoData_slFinTwoBasis]
    fin_cases i <;> fin_cases j <;> simp [Derivation.doubleContraction_eq_sum, pderiv_X,
      Algebra.smul_def, h2] <;> ring
  · simp only [slTwoWakimotoCurrent_eq_wakimotoState]
    exact ncoeff_field_wakimotoState_of_two_le hj _ _ _ _ _ _ hn

section Hom

variable {Φ : LinearMap.BilinForm R (LieAlgebra.SpecialLinear.sl (Fin 2) R)}
  {hΦ : Φ.lieInvariant (LieAlgebra.SpecialLinear.sl (Fin 2) R)} {hΦs : Φ.IsSymm} {a : R}
  [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

variable (hΦ hΦs) in
/-- **The Wakimoto homomorphism of `sl₂`** (Frenkel, Theorem 6.2.1 for `sl₂`): the morphism of
formal vertex algebras from the affine vertex algebra of `sl₂` at level `k`, given by a form `Φ`
and central value `a` with `a • Φ = -k tr`, to the Wakimoto free field algebra, sending each
generating state `x₋₁|0⟩` to its Wakimoto current. -/
def slTwoWakimotoHom (k : R) (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2))) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).Hom (slTwoWakimotoAlgebra k) :=
  vacuumVertexLift (isAffineCurrentMap_slTwoWakimotoCurrent hk) hΦ hΦs

/-- The Wakimoto homomorphism sends `x₋₁|0⟩` to the Wakimoto current of `x`. -/
@[simp]
theorem slTwoWakimotoHom_vacuumCurrentState (k : R)
    (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2)))
    (x : LieAlgebra.SpecialLinear.sl (Fin 2) R) :
    slTwoWakimotoHom hΦ hΦs k hk (vacuumCurrentState Φ hΦ hΦs a x) = slTwoWakimotoCurrent k x :=
  vacuumVertexLift_vacuumCurrentState _ x

/-- The Wakimoto homomorphism intertwines the mode `xₙ`, which acts on the vacuum module by the
current `x ⊗ tⁿ`, with the mode `n` of the field of the Wakimoto current of `x`. -/
@[simp]
theorem slTwoWakimotoHom_envelopingι_single_smul (k : R)
    (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2)))
    (x : LieAlgebra.SpecialLinear.sl (Fin 2) R) (n : ℤ) (v : VacuumModule Φ hΦ hΦs a) :
    slTwoWakimotoHom hΦ hΦs k hk
        (envelopingι (twoCocycleOfBilinear R (LieAlgebra.SpecialLinear.sl (Fin 2) R) Φ hΦ hΦs) a
          (HahnSeries.single n 1 ⊗ₜ x) • v) =
      (((slTwoWakimotoAlgebra k).field (slTwoWakimotoCurrent k x))[[n]])
        (slTwoWakimotoHom hΦ hΦs k hk v) :=
  vacuumVertexLift_envelopingι_single_smul _ x n v

end Hom

/-! ### The image of the center -/

section Center

/-- **The Heisenberg factor of the Wakimoto free field algebra of `sl₂`.** A state lies in the
Heisenberg factor `1 ⊗ π` exactly when it is annihilated by the nonnegative modes of the field
`e(z) = β(z)` and by the zero mode of the field `h(z) = -2 :γ(z)β(z): + b(z)`. The nonnegative
modes of `β` differentiate in the gamma variables, and on states without gamma variables the zero
mode of `h` is twice the Euler operator of the beta variables, since the zero mode of the boson
vanishes on the Fock space. -/
theorem exists_eq_one_tmul_iff_ncoeff_field_slTwoWakimotoCurrent_apply_eq_zero (k : R)
    (w : MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R) :
    (∃ b : HeisenbergFockSpace R R, w = 1 ⊗ₜ[R] b) ↔
      (∀ n : ℕ, (((slTwoWakimotoAlgebra k).field (slTwoWakimotoCurrent k
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)))[[(n : ℤ)]]) w = 0) ∧
        (((slTwoWakimotoAlgebra k).field (slTwoWakimotoCurrent k
          (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1)))[[(0 : ℤ)]]) w = 0 := by
  have hb : ((HeisenbergFockSpace.bosonField (slTwoWakimotoForm k) (1 : R)).lTensor 𝔐)[[(0 : ℤ)]] =
      0 := by
    rw [ncoeff_lTensor, HeisenbergFockSpace.ncoeff_bosonField,
      HeisenbergFockSpace.modeOperator_zero, LinearMap.zero_apply, LinearMap.lTensor_zero]
  simp only [slTwoWakimotoAlgebra_field_slTwoWakimotoCurrent_single_zero_one,
    slTwoWakimotoAlgebra_field_slTwoWakimotoCurrent_singleSubSingle, map_add, map_smul,
    Pi.add_apply, Pi.smul_apply, hb, add_zero, ncoeff_rTensor, LinearMap.smul_apply]
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨hβ, hJ⟩ := (exists_eq_C_iff_forall_ncoeff_apply_eq_zero (p := (1 : 𝔐))).mp ⟨1, C_1.symm⟩
    exact ⟨fun n ↦ by rw [LinearMap.rTensor_tmul, hβ () n, TensorProduct.zero_tmul],
      by rw [LinearMap.rTensor_tmul, hJ (), TensorProduct.zero_tmul, smul_zero]⟩
  · rintro ⟨he, hh⟩
    have hJ : (JF[[(0 : ℤ)]]).rTensor (HeisenbergFockSpace R R) w = 0 := by
      rw [neg_smul, neg_eq_zero, ofNat_smul_eq_nsmul] at hh
      exact two_nsmul_eq_zero.mp hh
    -- Every contraction of `w` against a functional on the Fock space is killed by the same
    -- modes of the beta-gamma system, hence is a scalar.
    have hmem : w ∈ LinearMap.range (TensorProduct.map
        (LinearMap.range (Algebra.linearMap R 𝔐)).subtype
        (LinearMap.id : HeisenbergFockSpace R R →ₗ[R] HeisenbergFockSpace R R)) := by
      rw [Submodule.tensor_mem_range_iff_forall_tensorComponent_mem]
      intro φ
      obtain ⟨c, hc⟩ := (exists_eq_C_iff_forall_ncoeff_apply_eq_zero
        (p := LinearMap.tensorComponent φ w)).mpr
          ⟨fun _ n ↦ by rw [← LinearMap.tensorComponent_rTensor, he, map_zero],
            fun _ ↦ by rw [← LinearMap.tensorComponent_rTensor, hJ, map_zero]⟩
      exact ⟨c, by rw [Algebra.linearMap_apply, MvPolynomial.algebraMap_eq, hc]⟩
    rw [← LinearMap.rTensor_def, ← LinearMap.rTensor_range,
      ← LinearEquiv.range_comp (TensorProduct.lid R (HeisenbergFockSpace R R)).symm,
      ← TensorProduct.mk_one_eq_rTensor_comp_lid_symm] at hmem
    obtain ⟨b, hb⟩ := hmem
    exact ⟨b, by rw [← hb, TensorProduct.mk_apply]⟩

/-- The component in the Heisenberg factor of a state of the Wakimoto free field algebra: its
constant coefficient in the beta-gamma variables. -/
private def heisenbergComponent :
    MvPolynomial (Unit × (ℕ ⊕ ℕ)) R ⊗[R] HeisenbergFockSpace R R →ₗ[R] HeisenbergFockSpace R R :=
  (TensorProduct.lid R (HeisenbergFockSpace R R)).toLinearMap ∘ₗ
    (lcoeff R (0 : Unit × (ℕ ⊕ ℕ) →₀ ℕ)).rTensor (HeisenbergFockSpace R R)

omit [HasUniqueDiv R] in
private theorem heisenbergComponent_one_tmul (b : HeisenbergFockSpace R R) :
    heisenbergComponent (1 ⊗ₜ[R] b) = b := by
  simp [heisenbergComponent]

variable {Φ : LinearMap.BilinForm R (LieAlgebra.SpecialLinear.sl (Fin 2) R)}
  {hΦ : Φ.lieInvariant (LieAlgebra.SpecialLinear.sl (Fin 2) R)} {hΦs : Φ.IsSymm} {a : R}
  [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

/-- The Wakimoto homomorphism of `sl₂` sends every state annihilated by the nonnegative modes of
`e` and by the zero mode of `h` into the Heisenberg factor `1 ⊗ π`. -/
theorem exists_slTwoWakimotoHom_eq_one_tmul (k : R)
    (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2)))
    {v : VacuumModule Φ hΦ hΦs a}
    (he : ∀ n : ℕ, (((vacuumFormalVertexAxioms Φ hΦ hΦs a).field (vacuumCurrentState Φ hΦ hΦs a
      (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)))[[(n : ℤ)]]) v = 0)
    (hh : (((vacuumFormalVertexAxioms Φ hΦ hΦs a).field (vacuumCurrentState Φ hΦ hΦs a
      (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1)))[[(0 : ℤ)]]) v = 0) :
    ∃ b : HeisenbergFockSpace R R, slTwoWakimotoHom hΦ hΦs k hk v = 1 ⊗ₜ[R] b := by
  refine (exists_eq_one_tmul_iff_ncoeff_field_slTwoWakimotoCurrent_apply_eq_zero k _).mpr
    ⟨fun n ↦ ?_, ?_⟩
  · rw [← slTwoWakimotoHom_vacuumCurrentState k hk,
      ← FormalVertexAxioms.Hom.map_ncoeff_field_apply, he, map_zero]
  · rw [← slTwoWakimotoHom_vacuumCurrentState k hk,
      ← FormalVertexAxioms.Hom.map_ncoeff_field_apply, hh, map_zero]

/-- **The Wakimoto homomorphism of `sl₂` sends the center of the affine vertex algebra into the
Heisenberg factor** `1 ⊗ π` (Frenkel, Lemma 7.1.2 for `sl₂`), at every level `k`. -/
theorem exists_slTwoWakimotoHom_eq_one_tmul_of_mem_center (k : R)
    (hk : a • Φ = -(k • LieAlgebra.SpecialLinear.traceForm R (Fin 2)))
    {v : VacuumModule Φ hΦ hΦs a} (hv : v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    ∃ b : HeisenbergFockSpace R R, slTwoWakimotoHom hΦ hΦs k hk v = 1 ⊗ₜ[R] b := by
  rw [FormalVertexAxioms.mem_center] at hv
  exact exists_slTwoWakimotoHom_eq_one_tmul k hk (fun n ↦ hv _ _ n.cast_nonneg) (hv _ _ le_rfl)

private theorem one_tmul_heisenbergComponent_slTwoWakimotoHom
    (hk : a • Φ = -((-2 : R) • LieAlgebra.SpecialLinear.traceForm R (Fin 2)))
    (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    1 ⊗ₜ[R] heisenbergComponent (slTwoWakimotoHom hΦ hΦs (-2) hk z) =
      slTwoWakimotoHom hΦ hΦs (-2) hk z := by
  obtain ⟨b, hb⟩ := exists_slTwoWakimotoHom_eq_one_tmul_of_mem_center (-2) hk z.property
  rw [hb, heisenbergComponent_one_tmul]

variable (hΦ hΦs) in
/-- **The Wakimoto homomorphism on the critical center of `sl₂`**: the homomorphism of algebras
from the center of the affine vertex algebra of `sl₂` at the critical level `k = -2`, with the
`(-1)` product, to the Fock space `π₀` of the Wakimoto boson, whose vertex algebra is commutative
at this level. It sends a central state `z` to the state `ψ(z)` with
`slTwoWakimotoHom z = 1 ⊗ ψ(z)`. -/
def slTwoWakimotoCenterHom
    (hk : a • Φ = -((-2 : R) • LieAlgebra.SpecialLinear.traceForm R (Fin 2))) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).center →ₐ[R] HeisenbergFockSpace R R :=
  AlgHom.ofLinearMap
    (heisenbergComponent ∘ₗ (slTwoWakimotoHom hΦ hΦs (-2) hk).toLinearMap ∘ₗ
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).center.subtype)
    (by simp [heisenbergComponent_one_tmul])
    (fun u v ↦ by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, FormalVertexAxioms.coe_center_mul,
        FormalVertexAxioms.Hom.coe_toLinearMap, FormalVertexAxioms.Hom.map_ncoeff_field_apply]
      rw [← one_tmul_heisenbergComponent_slTwoWakimotoHom hk u,
        ← one_tmul_heisenbergComponent_slTwoWakimotoHom hk v]
      simp only [slTwoWakimotoAlgebra_field_one_tmul, ncoeff_lTensor, LinearMap.lTensor_tmul,
        heisenbergComponent_one_tmul, slTwoWakimotoForm_neg_two,
        HeisenbergFockSpace.ncoeff_neg_one_formalVertexAxioms_zero_apply])

private theorem slTwoWakimotoCenterHom_apply
    (hk : a • Φ = -((-2 : R) • LieAlgebra.SpecialLinear.traceForm R (Fin 2)))
    (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    slTwoWakimotoCenterHom hΦ hΦs hk z =
      heisenbergComponent (slTwoWakimotoHom hΦ hΦs (-2) hk z) := by
  unfold slTwoWakimotoCenterHom
  rw [AlgHom.ofLinearMap_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, FormalVertexAxioms.Hom.coe_toLinearMap]

/-- The Wakimoto homomorphism on the critical center takes the value `b` at a central state `z`
exactly when the Wakimoto homomorphism sends `z` to `1 ⊗ b`. -/
theorem slTwoWakimotoCenterHom_eq_iff
    (hk : a • Φ = -((-2 : R) • LieAlgebra.SpecialLinear.traceForm R (Fin 2)))
    (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) (b : HeisenbergFockSpace R R) :
    slTwoWakimotoCenterHom hΦ hΦs hk z = b ↔ slTwoWakimotoHom hΦ hΦs (-2) hk z = 1 ⊗ₜ[R] b := by
  rw [slTwoWakimotoCenterHom_apply]
  refine ⟨?_, fun h ↦ by rw [h, heisenbergComponent_one_tmul]⟩
  rintro rfl
  exact (one_tmul_heisenbergComponent_slTwoWakimotoHom hk z).symm

/-- The Wakimoto homomorphism sends a state `z` of the critical center to `1 ⊗ ψ(z)`, where `ψ`
is `TauCeti.CurrentAlgebra.slTwoWakimotoCenterHom`. -/
@[simp]
theorem one_tmul_slTwoWakimotoCenterHom
    (hk : a • Φ = -((-2 : R) • LieAlgebra.SpecialLinear.traceForm R (Fin 2)))
    (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    1 ⊗ₜ[R] slTwoWakimotoCenterHom hΦ hΦs hk z = slTwoWakimotoHom hΦ hΦs (-2) hk z :=
  ((slTwoWakimotoCenterHom_eq_iff hk z _).mp rfl).symm

/-- The Wakimoto homomorphism on the critical center intertwines the translation of the center
with the translation of the Fock space, so it is a homomorphism of differential algebras. -/
@[simp]
theorem slTwoWakimotoCenterHom_centerDerivation
    (hk : a • Φ = -((-2 : R) • LieAlgebra.SpecialLinear.traceForm R (Fin 2)))
    (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    slTwoWakimotoCenterHom hΦ hΦs hk ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation z) =
      HeisenbergFockSpace.translation (slTwoWakimotoCenterHom hΦ hΦs hk z) := by
  rw [slTwoWakimotoCenterHom_eq_iff, FormalVertexAxioms.coe_centerDerivation_apply,
    FormalVertexAxioms.Hom.map_translation, ← one_tmul_slTwoWakimotoCenterHom hk z,
    slTwoWakimotoAlgebra_translation]
  simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    Derivation.coeFn_coe, Derivation.map_one_eq_zero, TensorProduct.zero_tmul, zero_add]

end Center

end TauCeti.CurrentAlgebra
