/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.ModuliSpace
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix.Family

/-!
# The moduli space of continuation cylinders of a family of data

Let `(V, ω)` be a finite-dimensional symplectic vector space, let `(J_p, K_{s,p}, K_{t,p})` be Floer
data on the cylinder that depend on a parameter `p` in a space `P`, let `C ⊆ P` and `B ⊆ V`. The
solutions of the family from a loop `x₋` to a loop `x₊` are the pairs `(p, u)` of a parameter
`p ∈ C` and a Floer cylinder `u` in `B` from `x₋` to `x₊` for the data at `p`.

The space `TauCeti.SymplecticForm.connectingCylinderFamilySpace` of these pairs is a subspace of
`P × C(ℝ × ℝ, V)`, where `C(ℝ × ℝ, V)` has the compact-open topology. Its elements are those of
`TauCeti.SymplecticForm.connectingCylinderFamilySet`
(`TauCeti.SymplecticForm.connectingCylinderFamilySpaceEquiv`). A solution determines its ends
(`TauCeti.SymplecticForm.eq_and_eq_of_mem_connectingCylinderFamilySpace`).

For a regular path of data, `P = ℝ` and `C = [0, 1]`, and nondegenerate orbits `x₋`, `x₊` of the
same degree, these spaces are one-manifolds whose boundary points are the solutions for the data at
`0` and at `1`, if `B` is a neighbourhood of compact sets that contain the solutions. This is proved
in `TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family.Chart`, under the assumptions
on the data stated there. These boundary points, together with the ends of the space (the
once-broken solutions), are what `TauCeti.Geometry.Symplectic.Floer.Continuation.ChainMap.Homotopy`
counts. The evenness of that count, under an a priori bound on `B`, would make the continuation maps
of the data at `0` and at `1` chain homotopic.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on the chain homotopy between two continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
-/

public section

open Set

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **moduli space of the Floer cylinders of a family of data** from `x₋` to `x₊`: the pairs
`(p, u)` of a parameter `p ∈ C` and a Floer cylinder `u` with values in `B` for the data
`(J_p, K_{s,p}, K_{t,p})`, as a subset of `P × C(ℝ × ℝ, V)`. -/
def connectingCylinderFamilySpace (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (C : Set P)
    (B : Set V) (xm xp : ℝ → V) : Set (P × C(ℝ × ℝ, V)) :=
  {q | q.1 ∈ C ∧ q.2 ∈ ω.connectingCylinderSpace (J q.1) (Ks q.1) (Kt q.1) B xm xp}

variable {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : P → ℝ × ℝ → V → ℝ} {C : Set P} {B : Set V} {xm xp : ℝ → V}

/-- Membership in the moduli space of the Floer cylinders of a family of data. -/
@[simp]
theorem mem_connectingCylinderFamilySpace {q : P × C(ℝ × ℝ, V)} :
    q ∈ ω.connectingCylinderFamilySpace J Ks Kt C B xm xp ↔
      q.1 ∈ C ∧ q.2 ∈ ω.connectingCylinderSpace (J q.1) (Ks q.1) (Kt q.1) B xm xp :=
  .rfl

/-- The elements of the moduli space of a family of data are the pairs of a parameter in `C` and a
Floer cylinder from `x₋` to `x₊` for the data at this parameter. -/
def connectingCylinderFamilySpaceEquiv :
    ω.connectingCylinderFamilySpace J Ks Kt C B xm xp ≃
      ω.connectingCylinderFamilySet J Ks Kt C B xm xp where
  toFun q := ⟨(q.val.1, q.val.2), mem_connectingCylinderFamilySet.2
    ⟨(mem_connectingCylinderFamilySpace.1 q.property).1,
      mem_connectingCylinderSpace.1 (mem_connectingCylinderFamilySpace.1 q.property).2⟩⟩
  invFun q := ⟨(q.val.1, (connectingCylinderSpaceEquiv.symm
      ⟨q.val.2, (mem_connectingCylinderFamilySet.1 q.property).2⟩).val),
    mem_connectingCylinderFamilySpace.2
      ⟨(mem_connectingCylinderFamilySet.1 q.property).1, Subtype.property _⟩⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (DFunLike.coe_injective
    (coe_connectingCylinderSpaceEquiv_symm _)))
  right_inv _ := Subtype.ext (Prod.ext rfl (coe_connectingCylinderSpaceEquiv_symm _))

@[simp]
theorem coe_connectingCylinderFamilySpaceEquiv
    (q : ω.connectingCylinderFamilySpace J Ks Kt C B xm xp) :
    (connectingCylinderFamilySpaceEquiv q : P × (ℝ × ℝ → V)) = (q.val.1, ⇑q.val.2) :=
  (rfl)

@[simp]
theorem fst_connectingCylinderFamilySpaceEquiv_symm
    (q : ω.connectingCylinderFamilySet J Ks Kt C B xm xp) :
    (connectingCylinderFamilySpaceEquiv.symm q).val.1 = q.val.1 :=
  (rfl)

@[simp]
theorem coe_snd_connectingCylinderFamilySpaceEquiv_symm
    (q : ω.connectingCylinderFamilySet J Ks Kt C B xm xp) :
    ⇑(connectingCylinderFamilySpaceEquiv.symm q).val.2 = q.val.2 :=
  coe_connectingCylinderSpaceEquiv_symm _

/-- **A solution of a family determines its ends.** If `(p, u)` is a solution from `x₋` to `x₊` and
from `x₋'` to `x₊'`, then `x₋ = x₋'` and `x₊ = x₊'`. -/
theorem eq_and_eq_of_mem_connectingCylinderFamilySpace {xm' xp' : ℝ → V} {q : P × C(ℝ × ℝ, V)}
    (h : q ∈ ω.connectingCylinderFamilySpace J Ks Kt C B xm xp)
    (h' : q ∈ ω.connectingCylinderFamilySpace J Ks Kt C B xm' xp') : xm = xm' ∧ xp = xp' :=
  eq_and_eq_of_mem_connectingCylinderSet (mem_connectingCylinderSpace.1 h.2)
    (mem_connectingCylinderSpace.1 h'.2)

end TauCeti.SymplecticForm
