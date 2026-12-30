/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Invariant
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.FieldTheory.Galois.IsometricAction
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
public import TauCeti.Topology.Algebra.UniformMulAction

public import TauCeti.NumberTheory.Padics.Complex.Basic

import TauCeti.Topology.Algebra.Valued.NormedValued
import TauCeti.Algebra.GroupAction.Equiv
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.NumberTheory.Cyclotomic.UniformAction
import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
import TauCeti.RingTheory.Valuation.Integral.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Topology.Algebra.UniformRing

/-!
# The Galois action on `ℂ_p`

Let `K` be a field between `ℚ_p` and its algebraic closure `PadicAlgCl p`, for instance a finite
extension of `ℚ_p` inside `PadicAlgCl p`, and let `G_K = Gal(PadicAlgCl p / K)` carry its Krull
topology. Every element of `G_K` fixes `ℚ_p`, so it preserves the spectral norm of
`PadicAlgCl p` (`AlgEquiv.norm_apply`): `G_K` acts on `PadicAlgCl p` by isometries
(`PadicAlgCl.instIsIsometricSMul`, in `TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic`).
This file records the consequences for the completion `ℂ_p = PadicComplex p`, on which
`σ ∈ G_K` acts by the extension `UniformSpace.Completion.map σ` of `σ` by continuity
(`UniformSpace.Completion.algEquiv_smul_def`).

All of the following structure is then inferred from instances.

* `ℂ_p` is a `G_K`-module by ring automorphisms (`MulSemiringAction`) commuting with `ℚ_p`
  (`SMulCommClass`), so `MulSemiringAction.toAlgAut G_K ℚ_[p] ℂ_[p]` is a group homomorphism
  from `G_K` to the `ℚ_p`-algebra automorphisms of `ℂ_p`, and `smul_algebraMap` says that every
  `σ` fixes `ℚ_p`.
* Every `σ` acts by an isometry (`IsIsometricSMul`), so it preserves the norm
  (`IsIsometricSMul.norm_smul`), and the action is faithful (`FaithfulSMul`).
* The action map `G_K × ℂ_p → ℂ_p` is jointly continuous (`ContinuousSMul`), by
  `AlgEquiv.continuousSMul_of_isIsometricSMul` on `PadicAlgCl p` and
  `UniformSpace.Completion.continuousSMul_of_isIsometricSMul` on its completion. Continuity of
  each map `x ↦ σ • x` alone does not give this; it uses the isometries together with the
  openness of the stabilizer of each algebraic element.

The general completion lemmas characterize the action: on `PadicAlgCl p` it is `σ` itself
(`UniformSpace.Completion.algEquiv_smul_coe`), and `x ↦ σ • x` is the unique continuous extension
of `σ` to `ℂ_p` (`UniformSpace.Completion.eq_smul_of_continuous`). Importing this file makes
the whole structure above available on `ℂ_p`.

The action `σ • x` that instance search finds on `ℂ_p` is `UniformSpace.Completion.instSMul`,
while generic lemmas such as `smul_add`, `smul_mul'` or `smul_one` reach the action through
`MulSemiringAction`. The two agree only after unfolding past instance transparency, so `rw` and
`simp` cannot use the generic lemmas on `σ • x`. The lemmas `PadicComplex.algEquiv_smul_add` and
its siblings restate them for the action instance search finds.

## Main results

* `UniformSpace.Completion.algEquiv_smul_def`: `σ` acts on `ℂ_p` by
  `UniformSpace.Completion.map σ`.
* `UniformSpace.Completion.algEquiv_smul_coe`: the action on `ℂ_p` extends the action on
  `PadicAlgCl p`.
* `UniformSpace.Completion.eq_smul_of_continuous`: the action of `σ` on `ℂ_p` is the unique
  continuous extension of `σ`.
* `PadicComplex.algEquiv_smul_add`, `PadicComplex.algEquiv_smul_mul` and their siblings: the
  ring-automorphism identities for the action of `σ` on `ℂ_p`, in a form `rw` and `simp` can use.
* `PadicComplex.algEquiv_smul_coe_intermediateField`: every `g ∈ G_L` fixes the image of `L` in
  `ℂ_p`.
* `PadicComplex.coeHom`: the inclusion `PadicAlgCl p → ℂ_p` as a map of `G_K`-modules, with
  dense range (`PadicComplex.denseRange_coeHom`) and preserving norms (`PadicComplex.norm_coeHom`).
* `PadicComplex.intermediateFieldEmbedding`: the inclusion of an intermediate field into `ℂ_p`.
* `PadicComplex.restrictScalarsHom_smul_intermediateFieldEmbedding`: the Galois group over
  the intermediate field fixes this inclusion pointwise.
* `TauCeti.PadicComplexInt.galoisEquiv`,
  `TauCeti.PadicComplexInt.galoisEquiv_symm_sub_pow_mem_maximalIdeal`: the
  induced ring automorphism of `𝓞_ℂ_[p]` and extension of a Frobenius congruence from
  `PadicAlgCl p`.
* `TauCeti.PadicComplexInt.galoisEquiv_apply_eq_pow_of_pow_eq_one`: on the `p^k`-th roots of
  unity in `𝓞_ℂ_[p]`, the action is exponentiation by the reduction of the cyclotomic character.
* `TauCeti.PadicComplexInt.instMulSemiringAction`, `TauCeti.PadicComplexInt.smul_eq_galoisEquiv`,
  `TauCeti.PadicComplexInt.toRingHom_eq_galoisEquiv`: `G_K` acts on `𝓞_ℂ_[p]` by ring
  automorphisms, `σ` acting by `galoisEquiv σ`.
* `PadicComplex.cyclotomicCharacter_integer`: the actions of `G_K` on `𝓞_ℂ_[p]` and
  `PadicAlgCl p` have the same cyclotomic character.
* `TauCeti.PadicComplexInt.eventually_smul_sub_mem_span`: for `c ≠ 0`, each element of `𝓞_ℂ_[p]`
  is fixed modulo `c` by all `σ` near `1`.
* `PadicComplexInt.integerEquiv_smul`, `PadicComplexInt.integerEquiv_symm_smul`: the identity
  isomorphism `PadicComplexInt.integerEquiv` from `𝓞_ℂ_[p]` to the valuation ring of the norm
  valuation is `G_K`-equivariant.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §2.1.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §4.1.2.
-/

public section

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
  (σ τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)

/-- The action of `σ` on `ℂ_p` is the ring homomorphism `MulSemiringAction.toRingHom` of `σ`;
rewriting with this exposes `map_mul`, `map_prod` and the other ring-homomorphism lemmas. -/
theorem algEquiv_smul_eq_toRingHom (x : ℂ_[p]) :
    σ • x = MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℂ_[p] σ x :=
  rfl

@[simp]
theorem algEquiv_one_smul (x : ℂ_[p]) : (1 : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) • x = x :=
  one_smul (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) x

@[simp]
theorem algEquiv_smul_zero : σ • (0 : ℂ_[p]) = 0 :=
  smul_zero (A := ℂ_[p]) σ

@[simp]
theorem algEquiv_smul_one : σ • (1 : ℂ_[p]) = 1 :=
  map_one (MulDistribMulAction.toMonoidHom ℂ_[p] σ)

theorem algEquiv_smul_add (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y :=
  smul_add σ x y

theorem algEquiv_smul_sub (x y : ℂ_[p]) : σ • (x - y) = σ • x - σ • y :=
  smul_sub σ x y

theorem algEquiv_smul_mul (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  smul_mul' σ x y

@[simp]
theorem algEquiv_smul_inv (x : ℂ_[p]) : σ • x⁻¹ = (σ • x)⁻¹ :=
  smul_inv'' σ x

theorem algEquiv_smul_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) :
    σ • ∑ i ∈ s, f i = ∑ i ∈ s, σ • f i :=
  Finset.smul_sum (r := σ) (f := f) (s := s)

@[simp]
theorem algEquiv_smul_eq_zero_iff (x : ℂ_[p]) : σ • x = 0 ↔ x = 0 :=
  smul_eq_zero_iff_eq (β := ℂ_[p]) σ (x := x)

theorem algEquiv_mul_smul (x : ℂ_[p]) : (σ * τ) • x = σ • τ • x :=
  mul_smul σ τ x

@[simp]
theorem algEquiv_smul_inv_smul (x : ℂ_[p]) : σ • σ⁻¹ • x = x :=
  smul_inv_smul σ x

@[simp]
theorem algEquiv_inv_smul_smul (x : ℂ_[p]) : σ⁻¹ • σ • x = x :=
  inv_smul_smul σ x

/-- Every `g : Gal(PadicAlgCl p / L)` fixes the image of `a : L` inside `ℂ_p`. -/
-- Not `@[simp]` because `UniformSpace.Completion.algEquiv_smul_coe` already simplifies the LHS.
theorem algEquiv_smul_coe_intermediateField {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (a : L) :
    g • ((a : PadicAlgCl p) : ℂ_[p]) = ((a : PadicAlgCl p) : ℂ_[p]) := by
  rw [UniformSpace.Completion.algEquiv_smul_coe]
  simpa [IntermediateField.algebraMap_apply] using
    congrArg ((↑) : PadicAlgCl p → ℂ_[p]) (g.commutes a)

variable (K) in
/-- The inclusion of `PadicAlgCl p` into its completion `ℂ_p`, as a map of
`Gal(PadicAlgCl p / K)`-modules. -/
noncomputable def coeHom : PadicAlgCl p →+[PadicAlgCl p ≃ₐ[K] PadicAlgCl p] ℂ_[p] where
  toFun x := x
  map_smul' σ x := (UniformSpace.Completion.algEquiv_smul_coe σ x).symm
  map_zero' := UniformSpace.Completion.coe_zero
  map_add' := UniformSpace.Completion.coe_add

@[simp]
theorem coeHom_apply (x : PadicAlgCl p) : coeHom K x = x :=
  (rfl)

variable (K) in
/-- The inclusion `PadicAlgCl p → ℂ_p` has dense range. -/
theorem denseRange_coeHom : DenseRange (coeHom K (p := p)) := by
  rw [show ⇑(coeHom K) = ((↑) : PadicAlgCl p → ℂ_[p]) from funext coeHom_apply]
  exact UniformSpace.Completion.denseRange_coe

variable (K) in
/-- The inclusion `PadicAlgCl p → ℂ_p` preserves norms. -/
theorem norm_coeHom (x : PadicAlgCl p) : ‖coeHom K x‖ = ‖x‖ := by
  rw [coeHom_apply]
  exact UniformSpace.Completion.norm_coe x

section IntermediateField

variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The embedding of an intermediate field into the completion of the algebraic closure. -/
noncomputable def intermediateFieldEmbedding : K →+* ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap K (PadicAlgCl p))

/-- The embedding first includes the scalar in the algebraic closure. -/
@[simp] theorem intermediateFieldEmbedding_apply (x : K) :
    intermediateFieldEmbedding K x = ((x : PadicAlgCl p) : ℂ_[p]) := by
  rw [intermediateFieldEmbedding, RingHom.comp_apply, IntermediateField.algebraMap_apply,
    PadicComplex.coe_eq]

variable {K}

/-- The restricted Galois action fixes the embedded intermediate field pointwise. -/
theorem restrictScalarsHom_smul_intermediateFieldEmbedding
    (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : K) :
    AlgEquiv.restrictScalarsHom ℚ_[p] g • intermediateFieldEmbedding K x =
      intermediateFieldEmbedding K x := by
  rw [intermediateFieldEmbedding_apply, AlgEquiv.restrictScalarsHom_apply,
    UniformSpace.Completion.algEquiv_restrictScalars_smul,
    algEquiv_smul_coe_intermediateField]

end IntermediateField

end PadicComplex

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- The ring automorphism of `𝓞_ℂ_[p]` induced by `σ ∈ Gal(PadicAlgCl p / K)` via isometries on
`ℂ_[p]`. -/
noncomputable def galoisEquiv (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    𝓞_ℂ_[p] ≃+* 𝓞_ℂ_[p] :=
  (MulSemiringAction.toRingEquiv (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℂ_[p] σ).restrict
    𝓞_ℂ_[p].toSubring 𝓞_ℂ_[p].toSubring fun x ↦ by
      simp only [ValuationSubring.mem_toSubring, PadicComplexInt.mem_iff_norm_le_one,
        MulSemiringAction.toRingEquiv_apply_apply, IsIsometricSMul.norm_smul]

@[simp]
theorem galoisEquiv_apply_coe (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (a : 𝓞_ℂ_[p]) :
    ((galoisEquiv σ a : 𝓞_ℂ_[p]) : ℂ_[p]) = σ • (a : ℂ_[p]) := by
  rfl

/-- Restricting the scalars of `g ∈ Gal(PadicAlgCl p / L)` to a smaller base field `K` does not
change the induced automorphism of `𝓞_ℂ_[p]`. -/
@[simp]
theorem _root_.AlgEquiv.galoisEquiv_restrictScalars {L : Type*} [Field L] [Algebra ℚ_[p] L]
    [Algebra K L] [Algebra L (PadicAlgCl p)] [IsScalarTower ℚ_[p] L (PadicAlgCl p)]
    [IsScalarTower K L (PadicAlgCl p)] (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) :
    galoisEquiv (g.restrictScalars K) = galoisEquiv g :=
  RingEquiv.ext fun a ↦ Subtype.ext <| by
    rw [galoisEquiv_apply_coe, galoisEquiv_apply_coe]
    exact UniformSpace.Completion.algEquiv_restrictScalars_smul g (a : ℂ_[p])

/-- On each `p^k`-th root of unity in the integers of `ℂ_p`, the extended Galois action is
exponentiation by the reduction of the cyclotomic character of the algebraic closure. -/
theorem galoisEquiv_apply_eq_pow_of_pow_eq_one (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    {k : ℕ} {z : 𝓞_ℂ_[p]} (hz : z ^ (p ^ k) = 1) :
    galoisEquiv σ z =
      z ^ ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val.toZModPow k).val := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ k)
  let j : PadicAlgCl p →+* ℂ_[p] := UniformSpace.Completion.coeRingHom
  have hζ' : IsPrimitiveRoot (j ζ) (p ^ k) :=
    hζ.map_of_injective (f := j) (fun _ _ h ↦ UniformSpace.Completion.coe_inj.mp h)
  have hz' : (z : ℂ_[p]) ^ (p ^ k) = 1 := by
    exact_mod_cast congrArg ((↑) : 𝓞_ℂ_[p] → ℂ_[p]) hz
  obtain ⟨a, _, ha⟩ := hζ'.eq_pow_of_pow_eq_one hz'
  have hzj : (z : ℂ_[p]) = j (ζ ^ a) := by rw [map_pow, ha]
  have hza : (ζ ^ a) ^ (p ^ k) = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  apply Subtype.ext
  rw [galoisEquiv_apply_coe, SubmonoidClass.coe_pow, hzj, ← map_pow]
  simpa only [j, UniformSpace.Completion.coeRingHom_apply,
    UniformSpace.Completion.algEquiv_smul_coe, AlgEquiv.coe_toRingEquiv] using
    congrArg j (cyclotomicCharacter.spec p σ.toRingEquiv (ζ ^ a) hza)

/-- If `a : 𝓞_ℂ_[p]` has the same image in `ℂ_[p]` as `x : PadicAlgCl p`, then `galoisEquiv σ`
fixes `a` if and only if `σ` fixes `x`. -/
theorem galoisEquiv_eq_self_iff_apply_eq_of_coe_eq {a : 𝓞_ℂ_[p]} {x : PadicAlgCl p}
    (h : (a : ℂ_[p]) = (x : ℂ_[p])) (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    galoisEquiv σ a = a ↔ σ x = x :=
  ⟨fun hσ ↦ UniformSpace.Completion.coe_inj.mp (by
    have h1 : σ • (a : ℂ_[p]) = (a : ℂ_[p]) := by
      simpa only [← galoisEquiv_apply_coe] using congrArg Subtype.val hσ
    rwa [h, UniformSpace.Completion.algEquiv_smul_coe] at h1),
   fun hσ ↦ Subtype.ext (by
    rw [galoisEquiv_apply_coe, h, UniformSpace.Completion.algEquiv_smul_coe, hσ])⟩

theorem galoisEquiv_symm_apply_coe (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (a : 𝓞_ℂ_[p]) :
    (((galoisEquiv σ).symm a : 𝓞_ℂ_[p]) : ℂ_[p]) = σ⁻¹ • (a : ℂ_[p]) := by
  rfl

@[simp]
theorem galoisEquiv_one :
    galoisEquiv (1 : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) = RingEquiv.refl _ := by
  ext a
  simp

@[simp]
theorem galoisEquiv_mul (σ τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    galoisEquiv (σ * τ) = (galoisEquiv τ).trans (galoisEquiv σ) := by
  ext a
  simp [PadicComplex.algEquiv_mul_smul]

/-- The underlying ring homomorphisms of the integral Galois action compose in
the order of multiplication in the Galois group. -/
theorem galoisEquiv_mul_toRingHom (σ τ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    (galoisEquiv (σ * τ)).toRingHom =
      (galoisEquiv σ).toRingHom.comp (galoisEquiv τ).toRingHom := by
  rw [galoisEquiv_mul, RingEquiv.toRingHom_trans']

/-- `Gal(PadicAlgCl p / K)` preserves `𝓞_ℂ_[p]`, as it acts on `ℂ_p` by isometries. -/
instance isInvariantSubring :
    IsInvariantSubring (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) 𝓞_ℂ_[p].toSubring where
  smul_mem σ x hx := (galoisEquiv σ ⟨x, hx⟩).property

/-- `Gal(PadicAlgCl p / K)` acts on `𝓞_ℂ_[p]` by ring automorphisms, restricting its action on
`ℂ_p`; `σ` acts by `galoisEquiv σ` (`TauCeti.PadicComplexInt.smul_eq_galoisEquiv`). -/
noncomputable instance instMulSemiringAction :
    MulSemiringAction (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) 𝓞_ℂ_[p] :=
  inferInstanceAs (MulSemiringAction _ 𝓞_ℂ_[p].toSubring)

variable (p) in
/-- The action of `Gal(PadicAlgCl p / K)` on the integers of `ℂ_p` has the same cyclotomic
character as its action on the algebraic closure. -/
@[simp]
theorem _root_.PadicComplex.cyclotomicCharacter_integer (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    cyclotomicCharacter 𝓞_ℂ_[p] p
        (MulSemiringAction.toRingEquiv (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) 𝓞_ℂ_[p] g) =
      cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv := by
  have : IsIntegrallyClosedIn 𝓞_ℂ_[p].toSubring ℂ_[p] :=
    Valuation.integer.isIntegrallyClosedIn (PadicComplex.valued p).v
  exact (Subring.cyclotomicCharacter_eq 𝓞_ℂ_[p].toSubring g).trans
    (UniformSpace.Completion.cyclotomicCharacter_eq (A := PadicAlgCl p) g)

/-- `σ ∈ Gal(PadicAlgCl p / K)` acts on `𝓞_ℂ_[p]` by `galoisEquiv σ`, so by the restriction of
its action on `ℂ_p` (`TauCeti.PadicComplexInt.galoisEquiv_apply_coe`). -/
theorem smul_eq_galoisEquiv (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (a : 𝓞_ℂ_[p]) :
    σ • a = galoisEquiv σ a :=
  (rfl)

/-- `σ ∈ Gal(PadicAlgCl p / K)` acts on `𝓞_ℂ_[p]` by the ring endomorphism of `galoisEquiv σ`. -/
theorem toRingHom_eq_galoisEquiv (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) 𝓞_ℂ_[p] σ =
      (galoisEquiv σ).toRingHom :=
  RingHom.ext (smul_eq_galoisEquiv σ)

open scoped Topology in
/-- For `c ≠ 0`, each element `a` of `𝓞_ℂ_[p]` is fixed modulo `c` by all `σ` near `1`: by the
continuity of the Galois action on `ℂ_p`, `‖σ a - a‖ < ‖c‖` for `σ` near `1`. -/
theorem eventually_smul_sub_mem_span (a : 𝓞_ℂ_[p]) {c : 𝓞_ℂ_[p]} (hc : c ≠ 0) :
    ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[K] PadicAlgCl p), σ • a - a ∈ Ideal.span {c} := by
  have hc0 : (c : ℂ_[p]) ≠ 0 := fun h ↦ hc (Subtype.ext h)
  have hcont : Continuous fun σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p ↦ σ • (a : ℂ_[p]) :=
    continuous_smul.comp (continuous_id.prodMk continuous_const)
  have hlim := hcont.tendsto' 1 (a : ℂ_[p]) (by simp)
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds _ (norm_pos_iff.mpr hc0))] with σ hσ
  rw [← pow_one (Ideal.span {c}),
    (PadicComplexInt.integers_normedFieldValuation p).mem_span_singleton_pow_iff_norm_le, pow_one,
    map_sub]
  simpa only [Algebra.algebraMap_ofSubsemiring_apply, AddSubgroupClass.coe_sub, smul_eq_galoisEquiv,
    galoisEquiv_apply_coe, dist_eq_norm] using
    (Metric.mem_ball.mp hσ).le

section NormValuation

-- Below, `𝒪[ℂ_[p]]` is the valuation ring of the norm valuation `NormedField.valuation`, on which
-- `Gal(PadicAlgCl p / K)` acts by `Valued.integer.isInvariantSubring`.
open scoped _root_.NormedField in
attribute [local instance high] _root_.NormedField.toValued

open scoped _root_.Valued

/-- The identity isomorphism `PadicComplexInt.integerEquiv` from `𝓞_ℂ_[p]` to the valuation ring
`𝒪[ℂ_[p]]` of the norm valuation is `Gal(PadicAlgCl p / K)`-equivariant. -/
@[simp]
theorem _root_.PadicComplexInt.integerEquiv_smul (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (a : 𝓞_ℂ_[p]) :
    PadicComplexInt.integerEquiv p (σ • a) = σ • PadicComplexInt.integerEquiv p a := by
  have h := map_smul (IsInvariantSubring.subtypeHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) 𝒪[ℂ_[p]]) σ
    (PadicComplexInt.integerEquiv p a)
  rw [IsInvariantSubring.coe_subtypeHom, PadicComplexInt.coe_integerEquiv] at h
  exact Subtype.ext (by
    rw [h, PadicComplexInt.coe_integerEquiv, smul_eq_galoisEquiv, galoisEquiv_apply_coe])

/-- The inverse of `PadicComplexInt.integerEquiv` is `Gal(PadicAlgCl p / K)`-equivariant. -/
@[simp]
theorem _root_.PadicComplexInt.integerEquiv_symm_smul (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (a : 𝒪[ℂ_[p]]) :
    (PadicComplexInt.integerEquiv p).symm (σ • a) = σ • (PadicComplexInt.integerEquiv p).symm a :=
  (PadicComplexInt.integerEquiv p).toAddEquiv.symm_map_smul_of_map_smul
    PadicComplexInt.integerEquiv_smul σ a

end NormValuation

@[simp]
theorem galoisEquiv_symm (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    (galoisEquiv σ).symm = galoisEquiv σ⁻¹ := by
  ext a
  simp [galoisEquiv_symm_apply_coe]

/-- If `σ⁻¹` is a Frobenius for `p ^ n` on the valuation ring of `PadicAlgCl p`, then
`σ⁻¹(a) - a ^ p ^ n ∈ maximalIdeal 𝓞_ℂ_[p]` for every `a : 𝓞_ℂ_[p]`. -/
theorem galoisEquiv_symm_sub_pow_mem_maximalIdeal {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    {n : ℕ} (hσ : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring.IsFrob
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ n) σ⁻¹) (a : 𝓞_ℂ_[p]) :
    (galoisEquiv σ).symm a - a ^ p ^ n ∈ IsLocalRing.maximalIdeal 𝓞_ℂ_[p] := by
  have hclosed : ∀ y : ℂ_[p], ‖y‖ ≤ 1 → ‖σ⁻¹ • y - y ^ p ^ n‖ < 1 := fun y ↦ by
    induction y using UniformSpace.Completion.induction_on with
    | hp =>
      exact IsUltrametricDist.isClosed_setOf_norm_le_imp_norm_lt
        ((continuous_const_smul σ⁻¹).sub (continuous_pow (p ^ n))) one_ne_zero 1
    | ih x =>
      intro hx
      have hx' : x ∈ (NormedField.valuation (K := PadicAlgCl p)).valuationSubring :=
        Valued.integer.mem_iff_norm_le_one.mpr
          (by rwa [← UniformSpace.Completion.norm_coe])
      have hnu := ValuationSubring.IsFrob.sub_pow_mem_nonunits _ _ hσ hx'
      have hv : ‖σ⁻¹ x - x ^ p ^ n‖ < 1 := by
        have hlt :=
          (Valuation.valuationSubring.integers NormedField.valuation).norm_algebraMap_lt_one_iff.mpr
            ((ValuationSubring.coe_mem_nonunits_iff
              (a := ⟨_, ValuationSubring.nonunits_subset hnu⟩)).mp hnu)
        simpa [AlgEquiv.smul_def] using hlt
      have hcoe : σ⁻¹ • (x : ℂ_[p]) - (x : ℂ_[p]) ^ p ^ n =
          ((σ⁻¹ x - x ^ p ^ n : PadicAlgCl p) : ℂ_[p]) := by
        rw [UniformSpace.Completion.algEquiv_smul_coe]
        simp [PadicComplex.coe_eq]
      rwa [hcoe, UniformSpace.Completion.norm_coe]
  rw [TauCeti.PadicComplexInt.mem_maximalIdeal_iff_norm_lt_one]
  simpa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow] using
    hclosed (a : ℂ_[p]) (PadicComplexInt.mem_iff_norm_le_one.mp a.property)

end TauCeti.PadicComplexInt
