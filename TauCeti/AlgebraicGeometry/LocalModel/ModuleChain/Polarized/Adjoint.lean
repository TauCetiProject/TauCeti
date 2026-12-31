/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Similitude
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Hom
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.Polarization

import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The adjoint of an endomorphism of a polarized periodic system

Let `Λ ↦ M_Λ` be a periodic system of `R`-modules for a PEL datum, with a polarization
`(·, ·) : M_Λ × M_{Λ*} → L`. The pairings are perfect, so every endomorphism `f` of the system has
an adjoint `f*`, the endomorphism with `(f* m, n) = (m, f n)` for `m ∈ M_Λ` and `n ∈ M_{Λ*}`. It
commutes with the action of `O_B` and with the maps lying over the elements `b`, because the
adjoints of these maps are maps of the same kind. By antisymmetry `f** = f`, so `f ↦ f*` is an
involution of the algebra of endomorphisms.

An automorphism `u` of the system satisfies `(u m, u n) = c (m, n)` for a unit `c` of `R` if and
only if `u* u = c`. So the similitudes of the polarized system are those of its algebra of
endomorphisms with this involution, in the sense of `AlgEquiv.similitudes`.

## Main definitions

* `TauCeti.PELDatum.Polarization.adjoint`: the adjoint of an endomorphism.
* `TauCeti.PELDatum.Polarization.adjointAlgEquiv`: the adjoint, as an isomorphism of the algebra of
  endomorphisms with its opposite.

## Main results

* `TauCeti.PELDatum.Polarization.eq_adjoint_iff`: the characterization of the adjoint.
* `TauCeti.PELDatum.Polarization.adjoint_adjoint`: `f** = f`.
* `TauCeti.PELDatum.Polarization.mem_similitudes_adjointAlgEquiv_iff`: `u* u = c` if and only if
  `(u m, u n) = c (m, n)`.
* `TauCeti.PELDatum.Polarization.adjoint_baseChange`: the adjoint commutes with extension of
  scalars.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Chapter 3.
-/

public section

noncomputable section

universe u w x

namespace TauCeti.PELDatum.Polarization

open ELDatum ELDatum.PeriodicSystem

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V} {R : Type u} [CommRing R]
  [Algebra O R] {P : ELDatum.PeriodicSystem.{u, w} D.toELDatum R} {L : Type x} [AddCommGroup L]
  [Module R L] (ψ : D.Polarization P L)

/-- The component at `Λ` of the adjoint: `m ↦ (m, f ·)`, read in `M_Λ` through the duality
isomorphism. -/
private def adjointComponent (f : P.Hom P) (Λ : D.Lattice) : P.obj Λ →ₗ[R] P.obj Λ :=
  (ψ.duality Λ).symm.toLinearMap ∘ₗ
    (ψ.pairing Λ).compl₂ (f.hom (D.dual Λ)).toLinearMap

private theorem pairing_adjointComponent (f : P.Hom P) (Λ : D.Lattice) (m : P.obj Λ)
    (n : P.obj (D.dual Λ)) :
    ψ.pairing Λ (ψ.adjointComponent f Λ m) n = ψ.pairing Λ m (f.hom (D.dual Λ) n) := by
  simp [adjointComponent]

/-- The **adjoint** `f*` of an endomorphism `f` of a polarized periodic system: the endomorphism
with `(f* m, n) = (m, f n)`. -/
def adjoint (f : P.Hom P) : P.Hom P where
  hom Λ :=
    { toLinearMap := ψ.adjointComponent f Λ
      isIntertwining' a := LinearMap.ext fun m ↦ ψ.pairing_ext fun n ↦ by
        simp [pairing_adjointComponent, ψ.pairing_action] }
  hom_map b Λ Λ' h m := ψ.pairing_ext fun n ↦ by
    refine (ψ.pairing_adjointComponent f Λ' _ n).trans ?_
    rw [ψ.pairing_map, ψ.pairing_map, ← f.hom_map]
    exact (ψ.pairing_adjointComponent f Λ m _).symm

/-- The defining property of the adjoint: `(f* m, n) = (m, f n)`. -/
@[simp]
theorem pairing_adjoint_hom_left (f : P.Hom P) (Λ : D.Lattice) (m : P.obj Λ)
    (n : P.obj (D.dual Λ)) :
    ψ.pairing Λ ((ψ.adjoint f).hom Λ m) n = ψ.pairing Λ m (f.hom (D.dual Λ) n) :=
  ψ.pairing_adjointComponent f Λ m n

/-- The adjoint can also be moved from the second argument to the first: `(m, f* n) = (f m, n)`. -/
theorem pairing_adjoint_hom_right (f : P.Hom P) (Λ : D.Lattice) (m : P.obj Λ)
    (n : P.obj (D.dual Λ)) :
    ψ.pairing Λ m ((ψ.adjoint f).hom (D.dual Λ) n) = ψ.pairing Λ (f.hom Λ m) n := by
  rw [← neg_inj, ← ψ.pairing_dual_transition_eq_neg, ← ψ.pairing_dual_transition_eq_neg,
    pairing_adjoint_hom_left, f.hom_transition]

/-- The adjoint of `f` is the only endomorphism `g` with `(g m, n) = (m, f n)`. -/
theorem eq_adjoint_iff {f g : P.Hom P} : g = ψ.adjoint f ↔ ∀ (Λ : D.Lattice) (m : P.obj Λ)
    (n : P.obj (D.dual Λ)), ψ.pairing Λ (g.hom Λ m) n = ψ.pairing Λ m (f.hom (D.dual Λ) n) := by
  refine ⟨fun h Λ m n ↦ by simp [h], fun h ↦ ?_⟩
  ext Λ m
  exact ψ.pairing_ext fun n ↦ by simp [h]

/-- The adjoint of the adjoint of `f` is `f`. -/
@[simp]
theorem adjoint_adjoint (f : P.Hom P) : ψ.adjoint (ψ.adjoint f) = f :=
  (ψ.eq_adjoint_iff.2 fun Λ m n ↦ (ψ.pairing_adjoint_hom_right f Λ m n).symm).symm

/-- The adjoint for a polarization, as an isomorphism of the algebra of endomorphisms of a periodic
system with its opposite. It is an involution by `adjoint_adjoint`. -/
def adjointAlgEquiv : P.Hom P ≃ₐ[R] (P.Hom P)ᵐᵒᵖ where
  toFun f := .op (ψ.adjoint f)
  invFun f := ψ.adjoint f.unop
  left_inv := ψ.adjoint_adjoint
  right_inv f := MulOpposite.unop_injective (ψ.adjoint_adjoint f.unop)
  map_mul' f g := MulOpposite.unop_injective <| Eq.symm <| ψ.eq_adjoint_iff.2 fun Λ m n ↦ by simp
  map_add' f g := MulOpposite.unop_injective <| Eq.symm <| ψ.eq_adjoint_iff.2 fun Λ m n ↦ by simp
  map_smul' r f := MulOpposite.unop_injective <| Eq.symm <| ψ.eq_adjoint_iff.2 fun Λ m n ↦ by simp

@[simp]
theorem adjointAlgEquiv_apply (f : P.Hom P) : ψ.adjointAlgEquiv f = .op (ψ.adjoint f) :=
  (rfl)

@[simp]
theorem adjointAlgEquiv_symm_apply (f : (P.Hom P)ᵐᵒᵖ) :
    ψ.adjointAlgEquiv.symm f = ψ.adjoint f.unop :=
  (rfl)

@[simp]
theorem adjoint_one : ψ.adjoint 1 = 1 := by
  simpa only [adjointAlgEquiv_apply, MulOpposite.unop_one, MulOpposite.unop_op] using
    congrArg MulOpposite.unop (map_one ψ.adjointAlgEquiv)

/-- The adjoint reverses products. -/
@[simp]
theorem adjoint_mul (f g : P.Hom P) : ψ.adjoint (f * g) = ψ.adjoint g * ψ.adjoint f := by
  simpa only [adjointAlgEquiv_apply, MulOpposite.unop_mul, MulOpposite.unop_op] using
    congrArg MulOpposite.unop (map_mul ψ.adjointAlgEquiv f g)

@[simp]
theorem adjoint_zero : ψ.adjoint 0 = 0 := by
  simpa only [adjointAlgEquiv_apply, MulOpposite.unop_zero, MulOpposite.unop_op] using
    congrArg MulOpposite.unop (map_zero ψ.adjointAlgEquiv)

@[simp]
theorem adjoint_add (f g : P.Hom P) : ψ.adjoint (f + g) = ψ.adjoint f + ψ.adjoint g := by
  simpa only [adjointAlgEquiv_apply, MulOpposite.unop_add, MulOpposite.unop_op] using
    congrArg MulOpposite.unop (map_add ψ.adjointAlgEquiv f g)

@[simp]
theorem adjoint_neg (f : P.Hom P) : ψ.adjoint (-f) = -ψ.adjoint f := by
  simpa only [adjointAlgEquiv_apply, MulOpposite.unop_neg, MulOpposite.unop_op] using
    congrArg MulOpposite.unop (map_neg ψ.adjointAlgEquiv f)

@[simp]
theorem adjoint_sub (f g : P.Hom P) : ψ.adjoint (f - g) = ψ.adjoint f - ψ.adjoint g := by
  simpa only [adjointAlgEquiv_apply, MulOpposite.unop_sub, MulOpposite.unop_op] using
    congrArg MulOpposite.unop (map_sub ψ.adjointAlgEquiv f g)

@[simp]
theorem adjoint_smul (r : R) (f : P.Hom P) : ψ.adjoint (r • f) = r • ψ.adjoint f := by
  simpa only [adjointAlgEquiv_apply, MulOpposite.unop_smul, MulOpposite.unop_op] using
    congrArg MulOpposite.unop (map_smul ψ.adjointAlgEquiv r f)

open Polynomial in
/-- The adjoint of a polynomial in `f` is the same polynomial in `f*`. -/
@[simp]
theorem adjoint_aeval (f : P.Hom P) (q : R[X]) :
    ψ.adjoint (aeval f q) = aeval (ψ.adjoint f) q := by
  have h := aeval_algHom_apply ψ.adjointAlgEquiv f q
  rw [adjointAlgEquiv_apply, adjointAlgEquiv_apply, aeval_op_apply] at h
  exact (MulOpposite.op_injective h).symm

/-- An automorphism `u` of a periodic system and a unit `c` form a similitude for the adjoint, that
is `u* u = c`, if and only if `(u m, u n) = c (m, n)` for all `m` and `n`. -/
theorem mem_similitudes_adjointAlgEquiv_iff {x : (P.Hom P)ˣ × Rˣ} :
    x ∈ ψ.adjointAlgEquiv.similitudes ↔ ∀ (Λ : D.Lattice) (m : P.obj Λ) (n : P.obj (D.dual Λ)),
      ψ.pairing Λ (x.1.val.hom Λ m) (x.1.val.hom (D.dual Λ) n) = (x.2 : R) • ψ.pairing Λ m n := by
  rw [AlgEquiv.mem_similitudes_iff, adjointAlgEquiv_apply, MulOpposite.unop_op]
  refine ⟨fun h Λ m n ↦ ?_, fun h ↦ ?_⟩
  · rw [← pairing_adjoint_hom_left, ← Hom.mul_hom_apply, h]
    simp
  · ext Λ m
    refine ψ.pairing_ext fun n ↦ ?_
    simp [h]

/-- The adjoint does not change when the module of values is replaced by an isomorphic one. -/
@[simp]
theorem adjoint_congrLine {L' : Type*} [AddCommGroup L'] [Module R L'] (e : L ≃ₗ[R] L')
    (f : P.Hom P) : (ψ.congrLine e).adjoint f = ψ.adjoint f :=
  ((ψ.congrLine e).eq_adjoint_iff.2 fun Λ m n ↦ by simp).symm

/-- The adjoint of an extension of scalars `1 ⊗ f` is `1 ⊗ f*`. -/
@[simp]
theorem adjoint_baseChange [∀ Λ, Module.Finite R (P.obj Λ)] [∀ Λ, Module.Projective R (P.obj Λ)]
    (S : Type*) [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S] (f : P.Hom P) :
    (ψ.baseChange S).adjoint (f.baseChange S) = (ψ.adjoint f).baseChange S :=
  -- By definition the pairing of `ψ.baseChange S` is `(ψ.pairing Λ).baseChange₂ S`, and the
  -- component of `f.baseChange S` is `(f.hom Λ).baseChange S` (`Hom.baseChange_hom`).
  ((ψ.baseChange S).eq_adjoint_iff (f := f.baseChange S) (g := (ψ.adjoint f).baseChange S) |>.2
    fun Λ m n ↦ by
      have h := LinearMap.baseChange₂_baseChange_adjoint S (ψ.pairing_adjoint_hom_left f Λ) m n
      rw [← Representation.IntertwiningMap.coe_baseChange,
        ← Representation.IntertwiningMap.coe_baseChange] at h
      exact h).symm

end TauCeti.PELDatum.Polarization
