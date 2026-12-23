/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Ring.Equiv
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Restriction and transport of incidence functions

Restriction to an order-connected subset preserves convolution because every intermediate
point between two elements of the subset still belongs to it. Thus one can compute powers
and inverses on a single finite interval even when the ambient order is infinite.

* `IncidenceAlgebra.restrictRingHom` and `IncidenceAlgebra.restrictAlgHom` bundle restriction.
* `OrderIso.incidenceAlgebraCongr` transports incidence functions along an order isomorphism.
* `OrderIso.inv_apply_eq_of_Icc` and `OrderIso.pow_apply_eq_of_Icc` compare inverse and power
  entries on isomorphic intervals. For the Möbius function, see `OrderIso.mu_eq_mu_of_Icc`.

## References

* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  §3, Proposition 4.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Proposition 3.6.2.
-/

public section

open IncidenceAlgebra

variable {R α β : Type*}

namespace IncidenceAlgebra

section LE

variable [LE α]

/-- Restriction of an incidence function to the induced order on a subset. -/
def restrict [Zero R] (f : IncidenceAlgebra R α) (s : Set α) : IncidenceAlgebra R s :=
  ⟨fun a b => f a b, fun _ _ h => apply_eq_zero_of_not_le (mt Subtype.coe_le_coe.mp h) f⟩

@[simp]
theorem restrict_apply [Zero R] (f : IncidenceAlgebra R α) (s : Set α) (a b : s) :
    f.restrict s a b = f a b := (rfl)

@[simp]
theorem restrict_zero [Zero R] (s : Set α) : (0 : IncidenceAlgebra R α).restrict s = 0 := (rfl)

@[simp]
theorem restrict_add [AddZeroClass R] (f g : IncidenceAlgebra R α) (s : Set α) :
    (f + g).restrict s = f.restrict s + g.restrict s := (rfl)

@[simp]
theorem restrict_neg [AddGroup R] (f : IncidenceAlgebra R α) (s : Set α) :
    (-f).restrict s = -f.restrict s := (rfl)

@[simp]
theorem restrict_sub [AddGroup R] (f g : IncidenceAlgebra R α) (s : Set α) :
    (f - g).restrict s = f.restrict s - g.restrict s := (rfl)

@[simp]
theorem restrict_smul {M : Type*} [Zero R] [SMulZeroClass M R] (c : M)
    (f : IncidenceAlgebra R α) (s : Set α) :
    (c • f).restrict s = c • f.restrict s := (rfl)

/-- Restriction preserves the zeta function on every subset. -/
@[simp]
theorem restrict_zeta [Zero R] [One R] [DecidableLE α] (s : Set α) [DecidableLE s] :
    (zeta R : IncidenceAlgebra R α).restrict s = zeta R := by
  ext a b hab
  rw [restrict_apply, zeta_of_le (Subtype.coe_le_coe.mpr hab), zeta_of_le hab]

end LE

section Preorder

variable [Preorder α]

@[simp]
theorem restrict_one [Zero R] [One R] [DecidableEq α] (s : Set α) [DecidableEq s] :
    (1 : IncidenceAlgebra R α).restrict s = 1 := by
  ext a b
  simp [Subtype.val_inj]

variable [LocallyFiniteOrder α] (s : Set α) [s.OrdConnected] [LocallyFiniteOrder s]

/-- Restriction to an order-connected subset preserves convolution. -/
@[simp]
theorem restrict_mul [AddCommMonoid R] [Mul R] (f g : IncidenceAlgebra R α) :
    (f * g).restrict s = f.restrict s * g.restrict s := by
  ext a b
  rw [restrict_apply, mul_apply, mul_apply]
  symm
  refine Finset.sum_nbij Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn ?_
    (fun _ _ => rfl)
  · simpa using hx
  · simp [Set.SurjOn]

variable [DecidableEq α] [DecidableEq s]

/-- Restriction to an order-connected subset preserves the Möbius function. -/
@[simp]
theorem restrict_mu [AddCommGroup R] [One R] :
    (mu R : IncidenceAlgebra R α).restrict s = mu R := by
  ext a b
  rw [restrict_apply, mu_subtype]

variable (R) in
/-- Restriction to an order-connected subset as a ring homomorphism. -/
def restrictRingHom [NonAssocSemiring R] :
    IncidenceAlgebra R α →+* IncidenceAlgebra R s where
  toFun f := f.restrict s
  map_zero' := restrict_zero s
  map_add' f g := f.restrict_add g s
  map_one' := restrict_one s
  map_mul' := restrict_mul s

@[simp]
theorem restrictRingHom_apply [NonAssocSemiring R] (f : IncidenceAlgebra R α) :
    restrictRingHom R s f = f.restrict s := (rfl)

/-- Powers can be computed after restricting to any order-connected subset. -/
@[simp]
theorem restrict_pow [Semiring R] (f : IncidenceAlgebra R α) (n : ℕ) :
    (f ^ n).restrict s = f.restrict s ^ n :=
  map_pow (restrictRingHom R s) f n

end Preorder

section PartialOrder

variable [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
  (s : Set α) [s.OrdConnected] [LocallyFiniteOrder s] [DecidableEq s]

variable (R) in
/-- Restriction as an algebra homomorphism for commutative coefficients. -/
def restrictAlgHom [CommSemiring R] : IncidenceAlgebra R α →ₐ[R] IncidenceAlgebra R s :=
  AlgHom.mk' (restrictRingHom R s) fun c f => restrict_smul c f s

@[simp]
theorem restrictAlgHom_apply [CommSemiring R] (f : IncidenceAlgebra R α) :
    restrictAlgHom R s f = f.restrict s := (rfl)

end PartialOrder

end IncidenceAlgebra

namespace OrderIso

section Transport

variable [Preorder α] [LocallyFiniteOrder α] [Preorder β] [LocallyFiniteOrder β]
  (e : α ≃o β)

variable (R) in
/-- Relabel the two endpoints of every interval along an order isomorphism. -/
def incidenceAlgebraCongr [AddCommMonoid R] [Mul R] :
    IncidenceAlgebra R α ≃+* IncidenceAlgebra R β where
  toFun f := ⟨fun a b => f (e.symm a) (e.symm b),
    fun _ _ h => apply_eq_zero_of_not_le (mt e.symm.le_iff_le.mp h) f⟩
  invFun g := ⟨fun a b => g (e a) (e b),
    fun _ _ h => apply_eq_zero_of_not_le (mt e.le_iff_le.mp h) g⟩
  left_inv f := by ext; simp
  right_inv g := by ext; simp
  map_add' _ _ := rfl
  map_mul' f g := by
    ext a b
    simp only [coe_mk, IncidenceAlgebra.mul_apply]
    exact Finset.sum_equiv e.toEquiv (by simp [e.symm_apply_le, e.le_symm_apply]) (by simp)

@[simp]
theorem incidenceAlgebraCongr_apply [AddCommMonoid R] [Mul R] (f : IncidenceAlgebra R α)
    (a b : β) : e.incidenceAlgebraCongr R f a b = f (e.symm a) (e.symm b) := (rfl)

@[simp]
theorem incidenceAlgebraCongr_symm [AddCommMonoid R] [Mul R] :
    (e.incidenceAlgebraCongr R).symm = e.symm.incidenceAlgebraCongr R := (rfl)

@[simp]
theorem incidenceAlgebraCongr_refl [AddCommMonoid R] [Mul R] :
    (OrderIso.refl α).incidenceAlgebraCongr R = RingEquiv.refl _ := by
  ext
  simp

/-- Successive relabellings act by the composite order isomorphism. -/
@[simp]
theorem incidenceAlgebraCongr_incidenceAlgebraCongr {γ : Type*} [Preorder γ]
    [LocallyFiniteOrder γ] [AddCommMonoid R] [Mul R] (e' : β ≃o γ)
    (f : IncidenceAlgebra R α) :
    e'.incidenceAlgebraCongr R (e.incidenceAlgebraCongr R f) =
      (e.trans e').incidenceAlgebraCongr R f := by
  ext
  simp [symm_trans_apply]

/-- Relabelling preserves the zeta function. -/
@[simp]
theorem incidenceAlgebraCongr_zeta [AddCommMonoid R] [Mul R] [One R]
    [DecidableLE α] [DecidableLE β] :
    e.incidenceAlgebraCongr R (zeta R) = zeta R := by
  ext a b
  simp

/-- Relabelling preserves the Möbius function. -/
@[simp]
theorem incidenceAlgebraCongr_mu [AddCommGroup R] [Mul R] [One R]
    [DecidableEq α] [DecidableEq β] :
    e.incidenceAlgebraCongr R (mu R) = mu R := by
  ext a b
  simp

end Transport

section Locality

variable [PartialOrder α] [LocallyFiniteOrder α] [PartialOrder β] [LocallyFiniteOrder β]
  {a b : α} {c d : β}
  (e : Set.Icc a b ≃o Set.Icc c d)

open scoped Classical in
private theorem apply_eq_of_restrict_eq [AddCommMonoid R] [Mul R]
    {f : IncidenceAlgebra R α} {g : IncidenceAlgebra R β}
    (h : f.restrict (Set.Icc a b) =
      e.symm.incidenceAlgebraCongr R (g.restrict (Set.Icc c d))) :
    f a b = g c d := by
  by_cases hab : a ≤ b
  · have : Fact (a ≤ b) := ⟨hab⟩
    have : Fact (c ≤ d) := ⟨(e ⊥).prop.1.trans (e ⊥).prop.2⟩
    simpa using congrArg (fun p : IncidenceAlgebra R (Set.Icc a b) => p ⊥ ⊤) h
  · have hcd : ¬c ≤ d := fun hcd =>
      let x := e.symm ⟨c, le_rfl, hcd⟩
      hab (x.prop.1.trans x.prop.2)
    rw [apply_eq_zero_of_not_le hab, apply_eq_zero_of_not_le hcd]

variable [Semiring R] [DecidableEq α] [DecidableEq β]
  {f f' : IncidenceAlgebra R α} {g g' : IncidenceAlgebra R β}

/-- Powers have equal entries on isomorphic intervals whenever the original functions
agree on corresponding subintervals. -/
theorem pow_apply_eq_of_Icc
    (h : ∀ x y : Set.Icc a b, x ≤ y → f x y = g (e x) (e y)) (n : ℕ) :
    (f ^ n) a b = (g ^ n) c d := by
  classical
  apply e.apply_eq_of_restrict_eq
  rw [restrict_pow, restrict_pow, map_pow]
  congr 1
  ext x y hxy
  simpa using h x y hxy

/-- Inverse entries agree on isomorphic intervals with matching subinterval values.
It suffices to have a left inverse on one side and a right inverse on the other. -/
theorem inv_apply_eq_of_Icc (hf : f' * f = 1) (hg : g * g' = 1)
    (h : ∀ x y : Set.Icc a b, x ≤ y → f x y = g (e x) (e y)) :
    f' a b = g' c d := by
  classical
  apply e.apply_eq_of_restrict_eq
  have he : f.restrict (Set.Icc a b) =
      e.symm.incidenceAlgebraCongr R (g.restrict (Set.Icc c d)) := by
    ext x y hxy
    simpa using h x y hxy
  apply left_inv_eq_right_inv (a := f.restrict (Set.Icc a b))
  · rw [← restrict_mul, hf, restrict_one]
  · rw [he]
    apply map_mul_eq_one
    rw [← restrict_mul, hg, restrict_one]

end Locality

end OrderIso

namespace IncidenceAlgebra

/-- The value of an inverse at `(a, b)` depends only on the original function's values
on subintervals of `[a, b]`. The two inverse equations may be taken on opposite sides. -/
theorem inv_apply_eq_of_eqOn_Icc [Semiring R] [Preorder α] [LocallyFiniteOrder α]
    [DecidableEq α] {f g f' g' : IncidenceAlgebra R α} (hf : f' * f = 1) (hg : g * g' = 1)
    {a b : α} (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f x y = g x y) :
    f' a b = g' a b := by
  classical
  by_cases hab : a ≤ b
  · let ρ := restrictRingHom R (Set.Icc a b)
    have he : ρ f = ρ g := by
      ext x y hxy
      simpa [ρ] using h x y x.prop.1 hxy y.prop.2
    have hinv : ρ f' = ρ g' := left_inv_eq_right_inv (map_mul_eq_one ρ hf)
      (by rw [he]; exact map_mul_eq_one ρ hg)
    simpa [ρ] using congrArg (fun p : IncidenceAlgebra R (Set.Icc a b) =>
      p ⟨a, le_rfl, hab⟩ ⟨b, hab, le_rfl⟩) hinv
  · rw [apply_eq_zero_of_not_le hab, apply_eq_zero_of_not_le hab]

end IncidenceAlgebra
