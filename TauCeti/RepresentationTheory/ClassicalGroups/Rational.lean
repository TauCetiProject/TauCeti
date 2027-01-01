/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
-- The two subalgebras of functions on `GL n k` the definitions below are stated against; this
-- module also supplies `MvPolynomial.eval`, in which their coordinate form is written.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic
-- The subalgebra-generic behaviour of matrix coefficients under change of basis, quotients,
-- tensor products and tensor powers; this module also supplies `Basis.piTensorProduct`, the basis
-- the tensor-power results below are stated against.
public import TauCeti.RepresentationTheory.MatrixCoefficients
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Comp

/-!
# Rational and polynomial representations of the general linear group

A representation of `GL n ℂ` is **polynomial** when, in some basis of the carrier, every matrix
entry of `ρ g` is a polynomial in the entries `gᵢⱼ`, and **rational** when every entry is such a
polynomial divided by a power of `det g`.  The distinction is the one that separates the
representations arising inside tensor powers of the standard representation from those needing a
determinant twist: `TauCeti.stdRep` and its tensor, symmetric and exterior powers are polynomial, as
is `det ^ m` for `m ≥ 0`, whereas `det ^ (-1)` is rational.

The two definitions quantify existentially over a basis, and the content of this file is that this
costs nothing: the condition holds in *one* basis exactly when it holds in *every* basis
(`TauCeti.isRationalRep_iff_forall_mem_rationalFunctions` and its polynomial companion), because a
change of basis rewrites each entry as a fixed linear combination of the old entries, with
coefficients independent of `g`.  So the existential form is a genuinely basis-independent property
of `ρ`, and the coordinate-entry form is available against whatever basis a computation has in hand.

The bookkeeping is carried by two algebras of functions on the group rather than by the
representations.  `TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions k n` collects the
`f : GL (Fin n) k → k` that evaluate some polynomial in the matrix entries, and
`TauCeti.Matrix.GeneralLinearGroup.rationalFunctions k n` those `f` for which some determinant power
`det ^ m` makes `det ^ m * f` polynomial.  Both are `k`-subalgebras of the functions on the group,
and closure under sums, products and scalars is what reduces every argument below to a single entry
computation: the change-of-basis formula is a sum of scalar multiples, the entries of a tensor
product are products of entries, and a determinant power is one generator.  Those entry computations
are themselves subalgebra-generic, and live in `TauCeti.RepresentationTheory.MatrixCoefficients`.

The two function algebras carry an arbitrary base ring, but the two *representation-level* notions
are stated over `ℂ`. The restriction is not cosmetic: over a finite
field `k` the group `GL n k` is a finite set and every function on it is the evaluation of a
polynomial in the matrix entries, so `TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions k n` is
then the whole function algebra and every finite-dimensional representation would count as
polynomial.  The coordinate-entry condition is faithful to the intended notion only over an infinite
field; here the base field is `ℂ`.

That the negative determinant powers are rational is
`TauCeti.Matrix.GeneralLinearGroup.det_zpow_mem_rationalFunctions`.  Whether a *given*
representation fails to be polynomial is a separate question, not addressed here; so is complete
reducibility of rational representations, which requires the theory of reductive groups.

## Main definitions

* `TauCeti.IsPolynomialRep`, `TauCeti.IsRationalRep`: a representation is polynomial, respectively
  rational, in coordinates.

## Main results

* `TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions` and
  `TauCeti.isRationalRep_iff_forall_mem_rationalFunctions`: **basis independence**, the entry
  condition against an arbitrary basis characterises the property.
* `TauCeti.IsRationalRep.dual_apply_mem_rationalFunctions`: the matrix coefficients
  `g ↦ f (ρ g w)` of a rational representation are rational functions, and
  `TauCeti.isRationalRep_iff_forall_dual_apply_mem_rationalFunctions`: this characterises
  rationality of a finite-dimensional representation.
* `TauCeti.IsRationalRep.dual`: the contragredient of a rational representation is rational.
* `TauCeti.IsRationalRep.directSum`: a finite direct sum of rational representations is rational.
* `TauCeti.IsPolynomialRep.isRationalRep`: a polynomial representation is rational.
* `TauCeti.isPolynomialRep_stdRep`: the standard representation is polynomial.
* `TauCeti.isPolynomialRep_trivial` and `TauCeti.isRationalRep_trivial`: the trivial action on a
  finite-dimensional space is polynomial, hence rational.
* `TauCeti.isRationalRep_detPowerRep` and `TauCeti.isPolynomialRep_detPowerRep_of_nonneg`:
  `det ^ m` is rational, and polynomial when `0 ≤ m`.
* `TauCeti.IsPolynomialRep.tprod` and `TauCeti.IsRationalRep.tprod`: both properties pass to tensor
  products.
* `TauCeti.IsPolynomialRep.comp_of_forall_mem_polynomialFunctions` and
  `TauCeti.IsRationalRep.comp_of_forall_mem_rationalFunctions`: both properties pass to restrictions
  along homomorphisms of general linear groups with polynomial, respectively rational, entries.
* `TauCeti.IsPolynomialRep.of_surjective` and `TauCeti.IsRationalRep.of_surjective`: both
  properties pass to quotients.
* `TauCeti.IsPolynomialRep.tensorPower`, `TauCeti.IsPolynomialRep.symmetricPower` and
  `TauCeti.IsPolynomialRep.exteriorPower`, together with `TauCeti.IsRationalRep.tensorPower`,
  `TauCeti.IsRationalRep.symmetricPower` and `TauCeti.IsRationalRep.exteriorPower`: both properties
  pass to the functorial powers, whence `TauCeti.isPolynomialRep_tensorPowerRep`,
  `TauCeti.isPolynomialRep_symPowerRep` and `TauCeti.isPolynomialRep_extPowerRep` for the standard
  representation.

-/

public section

open Matrix MvPolynomial TauCeti.Matrix.GeneralLinearGroup

universe u v w x y z

namespace TauCeti

/-! ### Rationality and polynomiality of a representation -/

section Defs

variable {n : ℕ} {W : Type v} [AddCommMonoid W] [Module ℂ W]

/-- **A polynomial representation** of `GL n ℂ`: in some basis of the carrier, every matrix entry of
`ρ g` is a polynomial in the entries of `g`.  The carrier is forced to be finite-dimensional, since
no basis indexed by `Fin (Module.finrank ℂ W)` exists otherwise
(`TauCeti.IsPolynomialRep.finite`).  The condition does not depend on the basis: see
`TauCeti.isPolynomialRep_iff_forall_mem_polynomialFunctions`.

The base field is `ℂ` rather than a general field because the coordinate-entry
condition is faithful only over an infinite field: over a finite `k` the group `GL n k` is finite,
so every function on it — hence every matrix entry of every representation — is polynomial in the
entries of `g`. -/
def IsPolynomialRep (ρ : Representation ℂ (GL (Fin n) ℂ) W) : Prop :=
  ∃ (b : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W)
    (P : Fin (Module.finrank ℂ W) → Fin (Module.finrank ℂ W) → MvPolynomial (Fin n × Fin n) ℂ),
    ∀ (g : GL (Fin n) ℂ) (i j : Fin (Module.finrank ℂ W)),
      LinearMap.toMatrix b b (ρ g) i j
        = MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) ℂ) p.1 p.2) (P i j)

/-- The coordinate-entry form of `TauCeti.IsPolynomialRep`, as a lemma. -/
theorem isPolynomialRep_iff (ρ : Representation ℂ (GL (Fin n) ℂ) W) :
    IsPolynomialRep ρ ↔ ∃ (b : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W)
      (P : Fin (Module.finrank ℂ W) → Fin (Module.finrank ℂ W) → MvPolynomial (Fin n × Fin n) ℂ),
      ∀ (g : GL (Fin n) ℂ) (i j : Fin (Module.finrank ℂ W)),
        LinearMap.toMatrix b b (ρ g) i j
          = MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) ℂ) p.1 p.2) (P i j) :=
  (Iff.rfl)

/-- **A rational representation** of `GL n ℂ`: in some basis of the carrier, every matrix entry of
`ρ g` is a polynomial in the entries of `g` divided by a fixed power of `det g`.  The carrier is
forced to be finite-dimensional (`TauCeti.IsRationalRep.finite`), and the condition does not depend
on the basis: see `TauCeti.isRationalRep_iff_forall_mem_rationalFunctions`.  The base field is `ℂ`
for the reason recorded on `TauCeti.IsPolynomialRep`. -/
def IsRationalRep (ρ : Representation ℂ (GL (Fin n) ℂ) W) : Prop :=
  ∃ (b : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W)
    (P : Fin (Module.finrank ℂ W) → Fin (Module.finrank ℂ W) → MvPolynomial (Fin n × Fin n) ℂ)
    (m : ℕ), ∀ (g : GL (Fin n) ℂ) (i j : Fin (Module.finrank ℂ W)),
      LinearMap.toMatrix b b (ρ g) i j
        = ((g : Matrix (Fin n) (Fin n) ℂ).det ^ m)⁻¹ *
          MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) ℂ) p.1 p.2) (P i j)

/-- The coordinate-entry form of `TauCeti.IsRationalRep`, as a lemma. -/
theorem isRationalRep_iff (ρ : Representation ℂ (GL (Fin n) ℂ) W) :
    IsRationalRep ρ ↔ ∃ (b : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W)
      (P : Fin (Module.finrank ℂ W) → Fin (Module.finrank ℂ W) → MvPolynomial (Fin n × Fin n) ℂ)
      (m : ℕ), ∀ (g : GL (Fin n) ℂ) (i j : Fin (Module.finrank ℂ W)),
        LinearMap.toMatrix b b (ρ g) i j
          = ((g : Matrix (Fin n) (Fin n) ℂ).det ^ m)⁻¹ *
            MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) ℂ) p.1 p.2) (P i j) :=
  (Iff.rfl)

variable {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- The carrier of a polynomial representation is finite-dimensional. -/
theorem IsPolynomialRep.finite (h : IsPolynomialRep ρ) : Module.Finite ℂ W := by
  obtain ⟨b, -⟩ := h
  exact Module.Finite.of_basis b

/-- The carrier of a rational representation is finite-dimensional. -/
theorem IsRationalRep.finite (h : IsRationalRep ρ) : Module.Finite ℂ W := by
  obtain ⟨b, -⟩ := h
  exact Module.Finite.of_basis b

end Defs

section BasisIndependence

variable {n : ℕ} {W : Type v} [AddCommMonoid W] [Module ℂ W]
variable {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- **Polynomiality is basis independent.**  A representation is polynomial exactly when, against
*any* chosen basis, each matrix entry is a polynomial function of the entries of `g`. -/
theorem isPolynomialRep_iff_forall_mem_polynomialFunctions {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ W) :
    IsPolynomialRep ρ ↔
      ∀ i j, (fun g => LinearMap.toMatrix b b (ρ g) i j) ∈ polynomialFunctions ℂ n := by
  have hcard : Module.finrank ℂ W = Fintype.card ι := Module.finrank_eq_card_basis b
  constructor
  · rintro ⟨b₀, P, hP⟩
    exact fun i j => Representation.toMatrix_mem_of_toMatrix_mem (polynomialFunctions ℂ n) b₀ b ρ
      (fun p l => mem_polynomialFunctions.mpr ⟨P p l, fun g => hP g p l⟩) i j
  · intro h
    let e : ι ≃ Fin (Module.finrank ℂ W) := Fintype.equivFinOfCardEq hcard.symm
    have hb : ∀ i j, (fun g => LinearMap.toMatrix (b.reindex e) (b.reindex e) (ρ g) i j)
        ∈ polynomialFunctions ℂ n :=
      fun i j => Representation.toMatrix_mem_of_toMatrix_mem _ b (b.reindex e) ρ h i j
    choose P hP using fun q : Fin (Module.finrank ℂ W) × Fin (Module.finrank ℂ W) =>
      mem_polynomialFunctions.mp (hb q.1 q.2)
    exact ⟨b.reindex e, fun i j => P (i, j), fun g i j => hP (i, j) g⟩

/-- **Rationality is basis independent.**  A representation is rational exactly when, against *any*
chosen basis, each matrix entry is a rational function of the entries of `g`. -/
theorem isRationalRep_iff_forall_mem_rationalFunctions {ι : Type w} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ W) :
    IsRationalRep ρ ↔
      ∀ i j, (fun g => LinearMap.toMatrix b b (ρ g) i j) ∈ rationalFunctions ℂ n := by
  have hcard : Module.finrank ℂ W = Fintype.card ι := Module.finrank_eq_card_basis b
  constructor
  · rintro ⟨b₀, P, m, hP⟩
    refine fun i j => Representation.toMatrix_mem_of_toMatrix_mem _ b₀ b ρ (fun p l => ?_) i j
    exact mem_rationalFunctions_iff_inv.mpr ⟨P p l, m, fun g => hP g p l⟩
  · intro h
    let e : ι ≃ Fin (Module.finrank ℂ W) := Fintype.equivFinOfCardEq hcard.symm
    have hb : ∀ i j, (fun g => LinearMap.toMatrix (b.reindex e) (b.reindex e) (ρ g) i j)
        ∈ rationalFunctions ℂ n :=
      fun i j => Representation.toMatrix_mem_of_toMatrix_mem _ b (b.reindex e) ρ h i j
    obtain ⟨P, m, hPm⟩ := exists_forall_eq_inv_mul_of_forall_mem_rationalFunctions
      (f := fun q : Fin (Module.finrank ℂ W) × Fin (Module.finrank ℂ W) => fun g =>
        LinearMap.toMatrix (b.reindex e) (b.reindex e) (ρ g) q.1 q.2)
      (fun q => hb q.1 q.2)
    exact ⟨b.reindex e, fun i j => P (i, j), m, fun g i j => hPm (i, j) g⟩

/-- A polynomial representation is rational. -/
theorem IsPolynomialRep.isRationalRep (h : IsPolynomialRep ρ) : IsRationalRep ρ := by
  obtain ⟨b, P, hP⟩ := h
  exact (isRationalRep_iff_forall_mem_rationalFunctions b).mpr fun i j =>
    polynomialFunctions_le_rationalFunctions
      (mem_polynomialFunctions.mpr ⟨P i j, fun g => hP g i j⟩)

/-- **A quotient of a polynomial representation is polynomial.**  This is the form in which the
functorial powers below inherit polynomiality from the tensor power. -/
theorem IsPolynomialRep.of_surjective {V : Type y} [AddCommMonoid V] [Module ℂ V]
    {σ : Representation ℂ (GL (Fin n) ℂ) V} (h : IsPolynomialRep ρ)
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Surjective f) : IsPolynomialRep σ := by
  -- `Module.finBasis` needs an additive group; over the field `ℂ` one is recovered from the module
  -- structure, with negation `(-1) • ·`, extending the given `AddCommMonoid`.
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨b, P, hP⟩ := h
  have : Module.Finite ℂ W := Module.Finite.of_basis b
  have : Module.Finite ℂ V := Module.Finite.of_surjective f.toLinearMap hf
  exact (isPolynomialRep_iff_forall_mem_polynomialFunctions (Module.finBasis ℂ V)).mpr fun i j =>
    Representation.toMatrix_mem_of_toMatrix_mem_of_surjective (polynomialFunctions ℂ n) b
      (Module.finBasis ℂ V) f hf
      (fun p l => mem_polynomialFunctions.mpr ⟨P p l, fun g => hP g p l⟩) i j

/-- **A quotient of a rational representation is rational.** -/
theorem IsRationalRep.of_surjective {V : Type y} [AddCommMonoid V] [Module ℂ V]
    {σ : Representation ℂ (GL (Fin n) ℂ) V} (h : IsRationalRep ρ)
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Surjective f) : IsRationalRep σ := by
  -- `Module.finBasis` needs an additive group; over the field `ℂ` one is recovered from the module
  -- structure, with negation `(-1) • ·`, extending the given `AddCommMonoid`.
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨b, P, m, hP⟩ := h
  have : Module.Finite ℂ W := Module.Finite.of_basis b
  have : Module.Finite ℂ V := Module.Finite.of_surjective f.toLinearMap hf
  exact (isRationalRep_iff_forall_mem_rationalFunctions (Module.finBasis ℂ V)).mpr fun i j =>
    Representation.toMatrix_mem_of_toMatrix_mem_of_surjective (rationalFunctions ℂ n) b
      (Module.finBasis ℂ V) f hf
      (fun p l => mem_rationalFunctions_iff_inv.mpr ⟨P p l, m, fun g => hP g p l⟩) i j

/-- **Restriction along a homomorphism with polynomial entries preserves polynomiality**: if `ψ` is
a polynomial representation of `GL m ℂ` and the matrix entries of `φ : GL n ℂ →* GL m ℂ` are
polynomial functions, then `ψ.comp φ` is polynomial. -/
theorem IsPolynomialRep.comp_of_forall_mem_polynomialFunctions {m : ℕ}
    {ψ : Representation ℂ (GL (Fin m) ℂ) W} (hψ : IsPolynomialRep ψ)
    {φ : GL (Fin n) ℂ →* GL (Fin m) ℂ}
    (hφ : ∀ i j, (fun g ↦ (φ g : Matrix (Fin m) (Fin m) ℂ) i j) ∈ polynomialFunctions ℂ n) :
    IsPolynomialRep (ψ.comp φ) := by
  obtain ⟨b, -⟩ := (isPolynomialRep_iff ψ).mp hψ
  rw [isPolynomialRep_iff_forall_mem_polynomialFunctions b] at hψ ⊢
  exact fun i j ↦ comp_mem_of_mem_polynomialFunctions (hψ i j) hφ

/-- **Restriction along a homomorphism with rational entries preserves rationality**: if `ψ` is a
rational representation of `GL m ℂ` and the matrix entries of `φ : GL n ℂ →* GL m ℂ` are rational
functions, then `ψ.comp φ` is rational. -/
theorem IsRationalRep.comp_of_forall_mem_rationalFunctions {m : ℕ}
    {ψ : Representation ℂ (GL (Fin m) ℂ) W} (hψ : IsRationalRep ψ)
    {φ : GL (Fin n) ℂ →* GL (Fin m) ℂ}
    (hφ : ∀ i j, (fun g ↦ (φ g : Matrix (Fin m) (Fin m) ℂ) i j) ∈ rationalFunctions ℂ n) :
    IsRationalRep (ψ.comp φ) := by
  obtain ⟨b, -⟩ := (isRationalRep_iff ψ).mp hψ
  rw [isRationalRep_iff_forall_mem_rationalFunctions b] at hψ ⊢
  exact fun i j ↦ comp_mem_rationalFunctions (hψ i j) hφ

end BasisIndependence

/-! ### Matrix coefficients of a rational representation -/

section MatrixCoefficients

variable {n : ℕ} {W : Type v} [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- **The matrix coefficients of a rational representation are rational functions.** For a linear
functional `f` and a vector `w`, the function `g ↦ f (ρ g w)` is a polynomial in the entries of
`g` divided by a power of `det g`. -/
theorem IsRationalRep.dual_apply_mem_rationalFunctions (h : IsRationalRep ρ)
    (f : Module.Dual ℂ W) (w : W) : (fun g => f (ρ g w)) ∈ rationalFunctions ℂ n := by
  have := h.finite
  let b := Module.finBasis ℂ W
  have hb := (isRationalRep_iff_forall_mem_rationalFunctions b).mp h
  have heq : (fun g => f (ρ g w)) = ∑ i, ∑ j, (b.repr w j * f (b i)) •
      fun g => LinearMap.toMatrix b b (ρ g) i j := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply]
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← b.sum_repr (ρ g (b j))]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ =>
    Subalgebra.smul_mem _ (hb i j) _

/-- **Rationality from matrix coefficients.** A finite-dimensional representation is rational
exactly when all its matrix coefficients `g ↦ f (ρ g w)` are rational functions. -/
theorem isRationalRep_iff_forall_dual_apply_mem_rationalFunctions [Module.Finite ℂ W] :
    IsRationalRep ρ ↔
      ∀ (f : Module.Dual ℂ W) (w : W), (fun g => f (ρ g w)) ∈ rationalFunctions ℂ n := by
  refine ⟨fun h => h.dual_apply_mem_rationalFunctions, fun h => ?_⟩
  let b := Module.finBasis ℂ W
  refine (isRationalRep_iff_forall_mem_rationalFunctions b).mpr fun i j => ?_
  simpa only [LinearMap.toMatrix_apply, Module.Basis.coord_apply] using h (b.coord i) (b j)

/-- **The contragredient of a rational representation is rational.** A matrix coefficient of
`ρ.dual` is `g ↦ φ (ρ g⁻¹ w)`, a matrix coefficient of `ρ` composed with inversion, which preserves
rational functions (`TauCeti.Matrix.GeneralLinearGroup.comp_inv_mem_rationalFunctions`). -/
theorem IsRationalRep.dual {V : Type y} [AddCommMonoid V] [Module ℂ V]
    {σ : Representation ℂ (GL (Fin n) ℂ) V} (h : IsRationalRep σ) : IsRationalRep σ.dual := by
  -- The carrier is a `ℂ`-module, so its additive monoid is a group; this structure is
  -- recovered from the module structure, with negation `(-1) • ·`, extending the given monoid.
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  have := h.finite
  refine isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr fun F φ ↦ ?_
  obtain ⟨w, rfl⟩ := (Module.evalEquiv ℂ V).surjective F
  simpa [Representation.dual_apply, Module.Dual.transpose_apply] using
    comp_inv_mem_rationalFunctions (h.dual_apply_mem_rationalFunctions φ w)

/-- **A finite direct sum of rational representations is rational.** A matrix coefficient of the
direct sum is a sum of matrix coefficients of the summands. -/
theorem IsRationalRep.directSum {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {σ : ∀ i, Representation ℂ (GL (Fin n) ℂ) (V i)} (h : ∀ i, IsRationalRep (σ i)) :
    IsRationalRep (Representation.directSum σ) := by
  classical
  have := Fintype.ofFinite ι
  have (i : ι) : Module.Finite ℂ (V i) := (h i).finite
  refine isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr fun f w => ?_
  have heq : (fun g => f (Representation.directSum σ g w)) =
      ∑ i, fun g => (f ∘ₗ DirectSum.lof ℂ ι V i) (σ i g (w i)) := by
    funext g
    conv_lhs => rw [← DirectSum.sum_univ_of w]
    simp [Representation.directSum_apply, ← DirectSum.lof_eq_of ℂ]
  rw [heq]
  exact Subalgebra.sum_mem _ fun i _ => (h i).dual_apply_mem_rationalFunctions _ _

end MatrixCoefficients

/-! ### The basic examples -/

section Examples

variable (n : ℕ)

/-- **The standard representation is polynomial**: in the standard basis its matrix is `g`
itself. -/
@[simp]
theorem isPolynomialRep_stdRep : IsPolynomialRep (stdRep ℂ n) := by
  refine (isPolynomialRep_iff_forall_mem_polynomialFunctions
    (Pi.basisFun ℂ (Fin n))).mpr fun i j => ?_
  have hentry : (fun g : GL (Fin n) ℂ =>
      LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) (stdRep ℂ n g) i j)
      = fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ) i j := by
    funext g
    simp [Matrix.mulVec_single]
  rw [hentry]
  exact entry_mem_polynomialFunctions i j

/-- **The trivial action on a finite-dimensional space is polynomial**: all its matrix entries
are constant. -/
theorem isPolynomialRep_trivial (V : Type*) [AddCommMonoid V] [Module ℂ V] [Module.Finite ℂ V] :
    IsPolynomialRep (Representation.trivial ℂ (GL (Fin n) ℂ) V) := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let b := Module.finBasis ℂ V
  refine (isPolynomialRep_iff_forall_mem_polynomialFunctions b).mpr fun i j ↦ ?_
  refine mem_polynomialFunctions.mpr ⟨MvPolynomial.C (b.repr (b j) i), fun g ↦ ?_⟩
  simp [LinearMap.toMatrix_apply]

/-- **The trivial action on a finite-dimensional space is rational.** -/
theorem isRationalRep_trivial (V : Type*) [AddCommMonoid V] [Module ℂ V] [Module.Finite ℂ V] :
    IsRationalRep (Representation.trivial ℂ (GL (Fin n) ℂ) V) :=
  (isPolynomialRep_trivial n V).isRationalRep

variable {n}

/-- **The determinant powers are rational representations.** -/
@[simp]
theorem isRationalRep_detPowerRep (m : ℤ) : IsRationalRep (detPowerRep ℂ n m) := by
  refine (isRationalRep_iff_forall_mem_rationalFunctions
    (Module.Basis.singleton Unit ℂ)).mpr fun i j => ?_
  have hentry : (fun g : GL (Fin n) ℂ =>
      LinearMap.toMatrix (Module.Basis.singleton Unit ℂ) (Module.Basis.singleton Unit ℂ)
        (detPowerRep ℂ n m g) i j)
      = fun g : GL (Fin n) ℂ => ((Matrix.GeneralLinearGroup.det g ^ m : ℂˣ) : ℂ) := by
    funext g
    rw [LinearMap.toMatrix_singleton]
    simp
  rw [hentry]
  exact det_zpow_mem_rationalFunctions m

/-- **The nonnegative determinant powers are polynomial representations.** -/
@[simp]
theorem isPolynomialRep_detPowerRep_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    IsPolynomialRep (detPowerRep ℂ n m) := by
  lift m to ℕ using hm
  refine (isPolynomialRep_iff_forall_mem_polynomialFunctions
    (Module.Basis.singleton Unit ℂ)).mpr fun i j => ?_
  have hentry : (fun g : GL (Fin n) ℂ =>
      LinearMap.toMatrix (Module.Basis.singleton Unit ℂ) (Module.Basis.singleton Unit ℂ)
        (detPowerRep ℂ n (m : ℤ) g) i j)
      = fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ).det ^ m := by
    funext g
    rw [LinearMap.toMatrix_singleton]
    simp [zpow_natCast, Units.val_pow_eq_pow_val]
  rw [hentry]
  exact pow_mem det_mem_polynomialFunctions m

end Examples

section TensorProduct

variable {n : ℕ}
variable {W : Type v} [AddCommMonoid W] [Module ℂ W]
  {W' : Type x} [AddCommMonoid W'] [Module ℂ W']
variable {ρ : Representation ℂ (GL (Fin n) ℂ) W} {σ : Representation ℂ (GL (Fin n) ℂ) W'}

/-- **A tensor product of polynomial representations is polynomial.** -/
theorem IsPolynomialRep.tprod (hρ : IsPolynomialRep ρ) (hσ : IsPolynomialRep σ) :
    IsPolynomialRep (ρ.tprod σ) := by
  -- `Representation.toMatrix_tprod_mem` is stated for additive groups; over the field `ℂ` they are
  -- recovered from the module structures, with negation `(-1) • ·`, extending the given monoids.
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  let _ : AddCommGroup W' := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨b, P, hP⟩ := hρ
  obtain ⟨c, Q, hQ⟩ := hσ
  refine (isPolynomialRep_iff_forall_mem_polynomialFunctions (b.tensorProduct c)).mpr fun i j => ?_
  exact Representation.toMatrix_tprod_mem _ b c
    (fun p l => mem_polynomialFunctions.mpr ⟨P p l, fun g => hP g p l⟩)
    (fun p l => mem_polynomialFunctions.mpr ⟨Q p l, fun g => hQ g p l⟩) i j

/-- **A tensor product of rational representations is rational.** -/
theorem IsRationalRep.tprod (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ) :
    IsRationalRep (ρ.tprod σ) := by
  -- `Representation.toMatrix_tprod_mem` is stated for additive groups; over the field `ℂ` they are
  -- recovered from the module structures, with negation `(-1) • ·`, extending the given monoids.
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  let _ : AddCommGroup W' := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨b, P, mP, hP⟩ := hρ
  obtain ⟨c, Q, mQ, hQ⟩ := hσ
  refine (isRationalRep_iff_forall_mem_rationalFunctions (b.tensorProduct c)).mpr fun i j => ?_
  exact Representation.toMatrix_tprod_mem _ b c
    (fun p l => mem_rationalFunctions_iff_inv.mpr ⟨P p l, mP, fun g => hP g p l⟩)
    (fun p l => mem_rationalFunctions_iff_inv.mpr ⟨Q p l, mQ, fun g => hQ g p l⟩) i j

end TensorProduct

/-! ### The functorial powers -/

section FunctorialPowers

variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
variable {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- **A tensor power of a polynomial representation is polynomial.** -/
theorem IsPolynomialRep.tensorPower (h : IsPolynomialRep ρ) (d : ℕ) :
    IsPolynomialRep (ρ.tensorPower d) := by
  obtain ⟨b, P, hP⟩ := h
  refine (isPolynomialRep_iff_forall_mem_polynomialFunctions
    (Basis.piTensorProduct fun _ : Fin d => b)).mpr fun i j => ?_
  exact Representation.toMatrix_tensorPower_mem _ b
    (fun p l => mem_polynomialFunctions.mpr ⟨P p l, fun g => hP g p l⟩) i j

/-- **A tensor power of a rational representation is rational.** -/
theorem IsRationalRep.tensorPower (h : IsRationalRep ρ) (d : ℕ) :
    IsRationalRep (ρ.tensorPower d) := by
  obtain ⟨b, P, m, hP⟩ := h
  refine (isRationalRep_iff_forall_mem_rationalFunctions
    (Basis.piTensorProduct fun _ : Fin d => b)).mpr fun i j => ?_
  exact Representation.toMatrix_tensorPower_mem _ b
    (fun p l => mem_rationalFunctions_iff_inv.mpr ⟨P p l, m, fun g => hP g p l⟩) i j

/-- The canonical map onto the symmetric power, as a surjective intertwining map out of the tensor
power.  It is what makes the symmetric power inherit polynomiality and rationality. -/
private noncomputable def symmetricPowerIntertwiningMap (ρ : Representation ℂ (GL (Fin n) ℂ) W)
    (d : ℕ) : Representation.IntertwiningMap (ρ.tensorPower d) (ρ.symmetricPower d) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (SymmetricPower.mk ℂ (Fin d) W) fun g x => by
    simp

private theorem symmetricPowerIntertwiningMap_surjective (ρ : Representation ℂ (GL (Fin n) ℂ) W)
    (d : ℕ) : Function.Surjective (symmetricPowerIntertwiningMap ρ d) :=
  LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin d) W)

/-- The canonical map onto the exterior power, as a surjective intertwining map out of the tensor
power.  It is what makes the exterior power inherit polynomiality and rationality. -/
private noncomputable def exteriorPowerIntertwiningMap (ρ : Representation ℂ (GL (Fin n) ℂ) W)
    (d : ℕ) : Representation.IntertwiningMap (ρ.tensorPower d) (ρ.exteriorPower d) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (exteriorPower.fromTensorPower ℂ W d)
    fun g x => by
      simpa using (LinearMap.congr_fun (exteriorPower.map_comp_fromTensorPower d (ρ g)) x).symm

private theorem exteriorPowerIntertwiningMap_surjective (ρ : Representation ℂ (GL (Fin n) ℂ) W)
    (d : ℕ) : Function.Surjective (exteriorPowerIntertwiningMap ρ d) :=
  exteriorPower.fromTensorPower_surjective d

/-- **A symmetric power of a polynomial representation is polynomial.** -/
theorem IsPolynomialRep.symmetricPower (h : IsPolynomialRep ρ) (d : ℕ) :
    IsPolynomialRep (ρ.symmetricPower d) :=
  (h.tensorPower d).of_surjective (symmetricPowerIntertwiningMap ρ d)
    (symmetricPowerIntertwiningMap_surjective ρ d)

/-- **A symmetric power of a rational representation is rational.** -/
theorem IsRationalRep.symmetricPower (h : IsRationalRep ρ) (d : ℕ) :
    IsRationalRep (ρ.symmetricPower d) :=
  (h.tensorPower d).of_surjective (symmetricPowerIntertwiningMap ρ d)
    (symmetricPowerIntertwiningMap_surjective ρ d)

/-- **An exterior power of a polynomial representation is polynomial.** -/
theorem IsPolynomialRep.exteriorPower (h : IsPolynomialRep ρ) (d : ℕ) :
    IsPolynomialRep (ρ.exteriorPower d) :=
  (h.tensorPower d).of_surjective (exteriorPowerIntertwiningMap ρ d)
    (exteriorPowerIntertwiningMap_surjective ρ d)

/-- **An exterior power of a rational representation is rational.** -/
theorem IsRationalRep.exteriorPower (h : IsRationalRep ρ) (d : ℕ) :
    IsRationalRep (ρ.exteriorPower d) :=
  (h.tensorPower d).of_surjective (exteriorPowerIntertwiningMap ρ d)
    (exteriorPowerIntertwiningMap_surjective ρ d)

variable (n d : ℕ)

/-- **The tensor powers of the standard representation are polynomial.** -/
@[simp]
theorem isPolynomialRep_tensorPowerRep : IsPolynomialRep (tensorPowerRep ℂ n d) :=
  (isPolynomialRep_stdRep n).tensorPower d

/-- **The symmetric powers of the standard representation are polynomial.** -/
@[simp]
theorem isPolynomialRep_symPowerRep : IsPolynomialRep (symPowerRep ℂ n d) :=
  (isPolynomialRep_stdRep n).symmetricPower d

/-- **The exterior powers of the standard representation are polynomial.** -/
@[simp]
theorem isPolynomialRep_extPowerRep : IsPolynomialRep (extPowerRep ℂ n d) :=
  (isPolynomialRep_stdRep n).exteriorPower d

end FunctorialPowers

end TauCeti
