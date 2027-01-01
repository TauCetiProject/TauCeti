/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.Algebra.HopfAlgebra.Milnor.Basic
public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.Algebra.Module.GradedModule.KoszulTwist.Algebra
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# The odd-primary Milnor Hopf algebra: the underlying graded algebra

Let `p` be an odd prime. Milnor showed that the dual of the Steenrod algebra at `p` is, as an
algebra, `Λ(τ₀, τ₁, …) ⊗ 𝔽_p[ξ₁, ξ₂, …]`, with `τₙ` in degree `2 pⁿ - 1` and `ξₙ` in degree
`2 (pⁿ - 1)`. This file constructs this graded algebra over any commutative ring `R`, for any
natural number `p`. The coproduct is the subject of
`TauCeti.Algebra.HopfAlgebra.Milnor.OddPrime.Coalgebra`; it gives a coalgebra structure when `p` is
the exponential characteristic of `R`.

The elements `ξₙ` have even degree, so they commute with everything, and the graded tensor product
of the two factors is the ordinary one. The polynomial factor is the Milnor Hopf algebra
`TauCeti.MilnorHopfAlgebra R p`, which is the dual of the algebra of reduced powers.

## Main definitions

* `TauCeti.OddPrimeMilnorHopfAlgebra R p`: the algebra `Λ(τ₀, τ₁, …) ⊗ R[ξ₁, ξ₂, …]`.
* `TauCeti.OddPrimeMilnorHopfAlgebra.tau`: the exterior generators `τₙ`.
* `TauCeti.OddPrimeMilnorHopfAlgebra.ofMilnor`: the inclusion of `R[ξ₁, ξ₂, …]`.
* `TauCeti.OddPrimeMilnorHopfAlgebra.lift`: the universal property.
* `TauCeti.OddPrimeMilnorHopfAlgebra.toMilnor`: the projection to `R[ξ₁, ξ₂, …]` which annihilates
  the `τₙ`.
* `TauCeti.OddPrimeMilnorHopfAlgebra.basis`: the monomial basis `τ_{s₁} ⋯ τ_{sₘ} ∏ ξₛ₊₁ ^ c s`.
* `TauCeti.OddPrimeMilnorHopfAlgebra.grading`: the grading, with the instance that it makes the
  algebra a graded algebra.

The sign involution of this graded algebra, which is `(-1) ^ n` in degree `n`, is
`TauCeti.InternalGrading.koszulTwistAlgEquiv (grading R p) 1`. Its values on the generators are
`TauCeti.OddPrimeMilnorHopfAlgebra.koszulTwist_tau` and
`TauCeti.OddPrimeMilnorHopfAlgebra.koszulTwist_ofMilnor`, stated for the underlying linear map.

## References

* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171, §5.
-/

public section

open Finset
open scoped TensorProduct

namespace TauCeti

universe u

/-- **The odd-primary Milnor Hopf algebra** `Λ(τ₀, τ₁, …) ⊗ R[ξ₁, ξ₂, …]`, as an algebra. The
number `p` only enters the degrees of the generators and the coproduct. -/
def OddPrimeMilnorHopfAlgebra (R : Type u) [CommRing R] (p : ℕ) : Type u :=
  ExteriorAlgebra R (ℕ →₀ R) ⊗[R] MilnorHopfAlgebra R p

namespace OddPrimeMilnorHopfAlgebra

variable (R : Type u) [CommRing R] (p : ℕ)

/-- The ring structure of the tensor product `Λ(τ₀, τ₁, …) ⊗ R[ξ₁, ξ₂, …]`. -/
noncomputable instance : Ring (OddPrimeMilnorHopfAlgebra R p) :=
  inferInstanceAs (Ring (ExteriorAlgebra R (ℕ →₀ R) ⊗[R] MilnorHopfAlgebra R p))

/-- The algebra structure of the tensor product `Λ(τ₀, τ₁, …) ⊗ R[ξ₁, ξ₂, …]`. -/
noncomputable instance : Algebra R (OddPrimeMilnorHopfAlgebra R p) :=
  inferInstanceAs (Algebra R (ExteriorAlgebra R (ℕ →₀ R) ⊗[R] MilnorHopfAlgebra R p))

/-- The identification with the tensor product `Λ(τ₀, τ₁, …) ⊗ R[ξ₁, ξ₂, …]`. -/
noncomputable def tensorEquiv : OddPrimeMilnorHopfAlgebra R p ≃ₐ[R]
    ExteriorAlgebra R (ℕ →₀ R) ⊗[R] MilnorHopfAlgebra R p :=
  .refl

/-- The inclusion of the polynomial algebra `R[ξ₁, ξ₂, …]`. -/
noncomputable def ofMilnor : MilnorHopfAlgebra R p →ₐ[R] OddPrimeMilnorHopfAlgebra R p :=
  (tensorEquiv R p).symm.toAlgHom.comp Algebra.TensorProduct.includeRight

/-- The inclusion of the exterior algebra `Λ(τ₀, τ₁, …)`, on the free module with basis `ℕ`. -/
noncomputable def ofExterior :
    ExteriorAlgebra R (ℕ →₀ R) →ₐ[R] OddPrimeMilnorHopfAlgebra R p :=
  (tensorEquiv R p).symm.toAlgHom.comp Algebra.TensorProduct.includeLeft

variable {R p}

/-- The exterior generator `τₙ`. -/
noncomputable def tau (n : ℕ) : OddPrimeMilnorHopfAlgebra R p :=
  ofExterior R p (ExteriorAlgebra.ι R (Finsupp.single n 1))

/-- The generator `τₙ` comes from the basis vector `single n 1`. -/
theorem ofExterior_ι_single (n : ℕ) :
    ofExterior R p (ExteriorAlgebra.ι R (Finsupp.single n 1)) = tau n := (rfl)

@[simp]
theorem tensorEquiv_ofMilnor (s : MilnorHopfAlgebra R p) :
    tensorEquiv R p (ofMilnor R p s) = 1 ⊗ₜ s := (rfl)

@[simp]
theorem tensorEquiv_ofExterior (x : ExteriorAlgebra R (ℕ →₀ R)) :
    tensorEquiv R p (ofExterior R p x) = x ⊗ₜ 1 := (rfl)

@[simp]
theorem tensorEquiv_symm_tmul (x : ExteriorAlgebra R (ℕ →₀ R)) (s : MilnorHopfAlgebra R p) :
    (tensorEquiv R p).symm (x ⊗ₜ s) = ofExterior R p x * ofMilnor R p s := by
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- The elements of `R[ξ₁, ξ₂, …]` are central. -/
theorem commute_ofMilnor (s : MilnorHopfAlgebra R p) (x : OddPrimeMilnorHopfAlgebra R p) :
    Commute (ofMilnor R p s) x := by
  refine (tensorEquiv R p).injective ?_
  rw [map_mul, map_mul, tensorEquiv_ofMilnor]
  induction tensorEquiv R p x with
  | add y z hy hz => rw [mul_add, hy, hz, add_mul]
  | tmul y s' => simp [mul_comm]

@[simp]
theorem tau_mul_self (n : ℕ) : (tau n * tau n : OddPrimeMilnorHopfAlgebra R p) = 0 := by
  rw [tau, ← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]

/-- The generators `τₙ` anticommute. -/
theorem tau_add_mul_swap (m n : ℕ) :
    (tau m * tau n + tau n * tau m : OddPrimeMilnorHopfAlgebra R p) = 0 := by
  simpa only [map_add, map_mul, map_zero, ofExterior_ι_single] using congrArg (ofExterior R p)
    (ExteriorAlgebra.ι_add_mul_swap (Finsupp.single m (1 : R)) (Finsupp.single n 1))

/-- Induction on elements, as sums of products `y s` with `y` in `Λ(τ₀, τ₁, …)` and `s` in
`R[ξ₁, ξ₂, …]`. -/
@[elab_as_elim]
theorem inductionOn_tmul {P : OddPrimeMilnorHopfAlgebra R p → Prop}
    (x : OddPrimeMilnorHopfAlgebra R p) (tmul : ∀ y s, P (ofExterior R p y * ofMilnor R p s))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨z, rfl⟩ := (tensorEquiv R p).symm.surjective x
  induction z with
  | add y z hy hz => exact map_add (tensorEquiv R p).symm y z ▸ add _ _ hy hz
  | tmul y s => exact tensorEquiv_symm_tmul y s ▸ tmul y s

/-- Induction on elements, as sums of products `τ_{i₁} ⋯ τ_{iₘ} s` with `s` in
`R[ξ₁, ξ₂, …]`. -/
@[elab_as_elim]
theorem induction {P : OddPrimeMilnorHopfAlgebra R p → Prop}
    (ofMilnor : ∀ s, P (ofMilnor R p s)) (tau_mul : ∀ n x, P x → P (tau n * x))
    (add : ∀ x y, P x → P y → P (x + y)) (x : OddPrimeMilnorHopfAlgebra R p) : P x := by
  induction x using inductionOn_tmul with
  | add x y hx hy => exact add _ _ hx hy
  | tmul y s =>
    induction y using CliffordAlgebra.left_induction generalizing s with
    | algebraMap r => simpa [Algebra.algebraMap_eq_smul_one] using ofMilnor (r • s)
    | add y z hy hz => simpa only [map_add, add_mul] using add _ _ (hy s) (hz s)
    | ι_mul y m hy =>
      have h (m : ℕ →₀ R) : P (ofExterior R p (ExteriorAlgebra.ι R m) *
          (ofExterior R p y * OddPrimeMilnorHopfAlgebra.ofMilnor R p s)) := by
        induction m using Finsupp.induction_linear with
        | zero => simpa using ofMilnor 0
        | add m m' hm hm' => simpa only [map_add, add_mul] using add _ _ hm hm'
        | single n r =>
          rw [← Finsupp.smul_single_one, map_smul, map_smul, smul_mul_assoc, ofExterior_ι_single,
            ← mul_smul_comm, ← mul_smul_comm, ← map_smul]
          exact tau_mul n _ (hy _)
      simpa only [map_mul, mul_assoc] using h m

/-- Two algebra homomorphisms agree once they agree on the generators `τₙ` and on
`R[ξ₁, ξ₂, …]`. -/
@[ext]
theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B]
    {f g : OddPrimeMilnorHopfAlgebra R p →ₐ[R] B} (hτ : ∀ n, f (tau n) = g (tau n))
    (hξ : f.comp (ofMilnor R p) = g.comp (ofMilnor R p)) : f = g := by
  refine AlgHom.ext fun x ↦ ?_
  induction x using induction with
  | ofMilnor s => exact AlgHom.congr_fun hξ s
  | tau_mul n x hx => rw [map_mul, map_mul, hτ, hx]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

section Lift

variable {B : Type*} [Semiring B] [Algebra R B] (f : MilnorHopfAlgebra R p →ₐ[R] B)
  (t : (ℕ →₀ R) →ₗ[R] B) (ht : ∀ m, t m * t m = 0) (hc : ∀ m s, Commute (t m) (f s))

/-- **The universal property**: an algebra homomorphism `f` out of `R[ξ₁, ξ₂, …]` and a linear map
`t` whose values square to zero and commute with those of `f` extend to an algebra homomorphism
which sends `τₙ` to `t (single n 1)`. -/
noncomputable def lift : OddPrimeMilnorHopfAlgebra R p →ₐ[R] B :=
  (Algebra.TensorProduct.lift (ExteriorAlgebra.lift R ⟨t, ht⟩) f fun x s ↦ by
    induction x using ExteriorAlgebra.induction with
    | algebraMap r => simpa using Algebra.commute_algebraMap_left r (f s)
    | ι m => simpa using hc m s
    | mul x y hx hy => simpa using hx.mul_left hy
    | add x y hx hy => simpa using hx.add_left hy).comp (tensorEquiv R p).toAlgHom

@[simp]
theorem lift_ofMilnor (s : MilnorHopfAlgebra R p) :
    lift f t ht hc (ofMilnor R p s) = f s := by
  simp [lift]

@[simp]
theorem lift_ofExterior (x : ExteriorAlgebra R (ℕ →₀ R)) :
    lift f t ht hc (ofExterior R p x) = ExteriorAlgebra.lift R ⟨t, ht⟩ x := by
  simp [lift]

@[simp]
theorem lift_tau (n : ℕ) : lift f t ht hc (tau n) = t (Finsupp.single n 1) := by
  rw [← ofExterior_ι_single, lift_ofExterior, ExteriorAlgebra.lift_ι_apply]

end Lift

/-! ### The projection to the polynomial algebra -/

variable (R p) in
/-- The projection to `R[ξ₁, ξ₂, …]` which annihilates the exterior generators `τₙ`. -/
noncomputable def toMilnor : OddPrimeMilnorHopfAlgebra R p →ₐ[R] MilnorHopfAlgebra R p :=
  lift (.id R _) 0 (fun _ ↦ mul_zero _) fun _ _ ↦ .zero_left _

@[simp]
theorem toMilnor_tau (n : ℕ) : toMilnor R p (tau n) = 0 := by
  rw [toMilnor, lift_tau, LinearMap.zero_apply]

@[simp]
theorem toMilnor_ofMilnor (s : MilnorHopfAlgebra R p) : toMilnor R p (ofMilnor R p s) = s := by
  rw [toMilnor, lift_ofMilnor, AlgHom.id_apply]

/-! ### The monomial basis -/

variable (R p) in
/-- The monomial basis, whose vector for `s = {s₁ < ⋯ < sₘ}` and `c` is
`τ_{s₁} ⋯ τ_{sₘ} ∏ ξₛ₊₁ ^ c s`. -/
noncomputable def basis :
    Module.Basis (Finset ℕ × (ℕ →₀ ℕ)) R (OddPrimeMilnorHopfAlgebra R p) :=
  ((Finsupp.basisSingleOne (R := R)).ExteriorAlgebra.tensorProduct
    (MilnorHopfAlgebra.monomialBasis R p)).map (tensorEquiv R p).symm.toLinearEquiv

/-- The vector of the monomial basis for `s = {s₁ < ⋯ < sₘ}` and `c` is
`τ_{s₁} ⋯ τ_{sₘ} ∏ ξₛ₊₁ ^ c s`. -/
theorem basis_apply (x : Finset ℕ × (ℕ →₀ ℕ)) : basis R p x = (x.1.sort.map tau).prod *
    ofMilnor R p (x.2.prod fun s k ↦ MilnorHopfAlgebra.xi (s + 1) ^ k) := by
  simp [basis, Module.Basis.tensorProduct_apply', Module.Basis.exteriorAlgebra_eq_prod_map_sort,
    map_list_prod, Function.comp_def, ofExterior_ι_single]

/-- A product `τ_{l₁} ⋯ τ_{lₘ} ∏ ξₛ₊₁ ^ c s` is a vector of the basis up to sign if the indices `l`
are distinct, and zero otherwise. -/
theorem exists_prod_tau_mul_eq_smul_basis (l : List ℕ) (c : ℕ →₀ ℕ) : ∃ u : ℤˣ,
    (l.map tau).prod * ofMilnor R p (c.prod fun s k ↦ MilnorHopfAlgebra.xi (s + 1) ^ k) =
      if l.Nodup then u • basis R p (l.toFinset, c) else 0 := by
  obtain ⟨u, hu⟩ :=
    (Finsupp.basisSingleOne (R := R)).exists_prod_map_ι_eq_smul_exteriorAlgebra l
  refine ⟨u, ?_⟩
  have h : (l.map tau).prod = ofExterior R p
      (l.map fun i ↦ ExteriorAlgebra.ι R (Finsupp.basisSingleOne (R := R) i)).prod := by
    simp [map_list_prod, Function.comp_def, ofExterior_ι_single]
  rw [h, hu]
  split_ifs
  · simp [basis, Units.smul_def, mul_assoc]
  · simp

/-- The projection annihilates the monomials in which some `τₙ` occurs. -/
theorem toMilnor_basis (a : Finset ℕ × (ℕ →₀ ℕ)) : toMilnor R p (basis R p a) =
    if a.1 = ∅ then MilnorHopfAlgebra.monomialBasis R p a.2 else 0 := by
  split_ifs with h
  · simp [basis_apply, h]
  · obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.1 h
    rw [basis_apply, map_mul, map_list_prod, List.prod_eq_zero, zero_mul]
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem ((mem_sort _).2 hk), toMilnor_tau k⟩

/-! ### The grading -/

/-- The degree of the monomial `τ_{s₁} ⋯ τ_{sₘ} ∏ ξₛ₊₁ ^ c s`, where `τₖ` has degree `2 p ^ k - 1`
and `ξₙ` has degree `2 (p ^ n - 1)`. -/
def degree (p : ℕ) (x : Finset ℕ × (ℕ →₀ ℕ)) : ℤ :=
  ∑ k ∈ x.1, (2 * (p : ℤ) ^ k - 1) + x.2.sum fun s k ↦ k * (2 * ((p : ℤ) ^ (s + 1) - 1))

/-- The definition of the degree of a monomial. -/
theorem degree_def (p : ℕ) (x : Finset ℕ × (ℕ →₀ ℕ)) : degree p x =
    ∑ k ∈ x.1, (2 * (p : ℤ) ^ k - 1) +
      x.2.sum fun s k ↦ k * (2 * ((p : ℤ) ^ (s + 1) - 1)) := (rfl)

variable (R p) in
/-- The grading with `τₖ` in degree `2 p ^ k - 1` and `ξₙ` in degree `2 (p ^ n - 1)`. The part of
degree `n` is spanned by the monomials of this degree. -/
noncomputable def grading : ℤ → Submodule R (OddPrimeMilnorHopfAlgebra R p) :=
  (InternalGrading.ofBasis (basis R p) (degree p)).piece

/-- The algebra is the direct sum of its homogeneous parts. -/
theorem isInternal_grading : DirectSum.IsInternal (grading R p) :=
  (InternalGrading.ofBasis (basis R p) (degree p)).isInternal

/-- An element is homogeneous of degree `n` if and only if only monomials of degree `n` occur in
it. -/
theorem mem_grading_iff {n : ℤ} {x : OddPrimeMilnorHopfAlgebra R p} :
    x ∈ grading R p n ↔ ∀ a, (basis R p).repr x a ≠ 0 → degree p a = n :=
  InternalGrading.mem_ofBasis_piece_iff

/-- The monomials are homogeneous. -/
theorem basis_mem_grading (a : Finset ℕ × (ℕ →₀ ℕ)) :
    basis R p a ∈ grading R p (degree p a) :=
  InternalGrading.basis_mem_ofBasis_piece _ _ a

/-- The part of degree `n` is spanned by the monomials of degree `n`. -/
theorem grading_eq_span (n : ℤ) :
    grading R p n = Submodule.span R (basis R p '' {a | degree p a = n}) :=
  (basis R p).eq_span_image_fiber_of_mem
    (ℳ := (InternalGrading.ofBasis (basis R p) (degree p)).piece)
    (InternalGrading.basis_mem_ofBasis_piece _ _) n

private theorem basis_mul_basis_mem (a b : Finset ℕ × (ℕ →₀ ℕ)) :
    basis R p a * basis R p b ∈ grading R p (degree p a + degree p b) := by
  obtain ⟨u, hu⟩ := exists_prod_tau_mul_eq_smul_basis (R := R) (p := p)
    (a.1.sort ++ b.1.sort) (a.2 + b.2)
  have h : basis R p a * basis R p b =
      ((a.1.sort ++ b.1.sort).map tau).prod *
        ofMilnor R p ((a.2 + b.2).prod fun s k ↦ MilnorHopfAlgebra.xi (s + 1) ^ k) := by
    rw [basis_apply, basis_apply, (commute_ofMilnor _ _).mul_mul_mul_comm, List.map_append,
      List.prod_append, Finsupp.prod_add_index' (by simp) (by simp [pow_add]), map_mul]
  rw [h, hu]
  split_ifs with hnd
  · rw [Units.smul_def]
    refine zsmul_mem ?_ _
    convert basis_mem_grading (R := R) _ using 2
    have hd : Disjoint a.1 b.1 := by
      simpa [List.disjoint_left, Finset.disjoint_left] using (List.nodup_append'.1 hnd).2.2
    rw [degree_def, degree_def, degree_def, List.toFinset_append, sort_toFinset, sort_toFinset,
      sum_union hd, Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]
    ring
  · exact zero_mem _

/-- The grading is multiplicative. -/
noncomputable instance : GradedAlgebra (grading R p) :=
  have : SetLike.GradedMonoid (grading R p) :=
    { one_mem := by simpa [basis_apply, degree_def] using
        basis_mem_grading (R := R) (p := p) (∅, 0)
      mul_mem := fun m n x y hx hy ↦ by
        rw [grading_eq_span] at hx hy
        have := Submodule.mul_mem_mul hx hy
        rw [Submodule.span_mul_span] at this
        refine Submodule.span_le.2 ?_ this
        rintro _ ⟨_, ⟨a, rfl, rfl⟩, _, ⟨b, rfl, rfl⟩, rfl⟩
        exact basis_mul_basis_mem a b }
  isInternal_grading.gradedAlgebra

/-- The generator `τₙ` has degree `2 p ^ n - 1`. -/
theorem tau_mem_grading (n : ℕ) : tau n ∈ grading R p (2 * p ^ n - 1) := by
  simpa [basis_apply, degree_def] using basis_mem_grading (R := R) (p := p) ({n}, 0)

/-- The generator `ξₙ` has degree `2 (p ^ n - 1)`. -/
theorem ofMilnor_xi_mem_grading (n : ℕ) :
    ofMilnor R p (MilnorHopfAlgebra.xi n) ∈ grading R p (2 * (p ^ n - 1)) := by
  cases n with
  | zero => simpa using SetLike.one_mem_graded (grading R p)
  | succ n =>
    simpa [basis_apply, degree_def] using
      basis_mem_grading (R := R) (p := p) (∅, Finsupp.single n 1)

/-! ### The sign involution -/

/-- The sign automorphisms of the grading fix `R[ξ₁, ξ₂, …]`, which is in even degrees. -/
@[simp]
theorem koszulTwist_ofMilnor (n : ℤ) (s : MilnorHopfAlgebra R p) :
    (InternalGrading.ofDecomposition (grading R p)).koszulTwist n (ofMilnor R p s) =
      ofMilnor R p s := by
  have h : (InternalGrading.koszulTwistAlgEquiv (grading R p) n).toAlgHom.comp (ofMilnor R p) =
      ofMilnor R p := MilnorHopfAlgebra.algHom_ext fun k ↦ by
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      InternalGrading.koszulTwistAlgEquiv_apply_of_mem _ n (ofMilnor_xi_mem_grading _),
      mul_left_comm, Int.negOnePow_two_mul, one_smul]
  simpa using AlgHom.congr_fun h s

/-- The sign automorphisms of the grading act on `τₖ`, which has odd degree, by `(-1) ^ n`. -/
@[simp]
theorem koszulTwist_tau (n : ℤ) (k : ℕ) :
    (InternalGrading.ofDecomposition (grading R p)).koszulTwist n (tau k) =
      n.negOnePow • (tau k : OddPrimeMilnorHopfAlgebra R p) := by
  rw [← InternalGrading.koszulTwistAlgEquiv_apply,
    InternalGrading.koszulTwistAlgEquiv_apply_of_mem _ n (tau_mem_grading k), mul_sub, mul_one,
    mul_left_comm, Int.negOnePow_sub, Int.negOnePow_two_mul, one_mul]

/-- The projection to `R[ξ₁, ξ₂, …]` is invariant under the sign automorphisms. -/
@[simp]
theorem toMilnor_koszulTwist (n : ℤ) (x : OddPrimeMilnorHopfAlgebra R p) :
    toMilnor R p ((InternalGrading.ofDecomposition (grading R p)).koszulTwist n x) =
      toMilnor R p x := by
  induction x using induction with
  | ofMilnor s => rw [koszulTwist_ofMilnor]
  | tau_mul k x _ =>
    rw [← InternalGrading.koszulTwistAlgEquiv_apply, map_mul, map_mul, map_mul,
      InternalGrading.koszulTwistAlgEquiv_apply, koszulTwist_tau, Units.smul_def, map_zsmul,
      toMilnor_tau, smul_zero, zero_mul, zero_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

end OddPrimeMilnorHopfAlgebra

end TauCeti
